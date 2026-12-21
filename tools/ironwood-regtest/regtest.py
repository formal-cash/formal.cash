"""Run only against a new, network-isolated Zebra Regtest node."""
import argparse
import http.client
import io
import json
from pathlib import Path
import subprocess
import tempfile
import time
import uuid

HERE = Path(__file__).resolve().parent
GENESIS = "029f11d80ef9765602235e1bc9727e3eb6ba20839319f761fee920d63401e327"


# Approved public fixture authorities. A transaction cannot select its own seal.
SEALS = {
    "opret": "54311f803732ef103f8d2532f1f7cdddf3684023c938f907dfcc75816b51b61d",
    "memo": "ab875b8db343aa46064d43be2260523c19a994801f3508958d6c4c3fc33d5b0d",
}


class RpcError(Exception):
    pass


class ResponseStream:
    def __init__(self, data):
        self.data = data

    def makefile(self, mode):
        return io.BytesIO(self.data)


def call(node, method, *params):
    body = json.dumps(dict(id=1, jsonrpc="2.0", method=method, params=params)).encode()
    header = ("POST / HTTP/1.1\r\nHost: 127.0.0.1:18232\r\nConnection: close\r\n"
              f"Content-Type: application/json\r\nContent-Length: {len(body)}\r\n\r\n")
    data = subprocess.check_output([
        "docker", "exec", "-i", node, "bash", "-ec",
        "exec 3<>/dev/tcp/127.0.0.1/18232; cat >&3; cat <&3"
    ], input=header.encode() + body, timeout=180)
    response = http.client.HTTPResponse(ResponseStream(data))
    response.begin()
    result = json.loads(response.read())
    if result.get("error"):
        raise RpcError(result["error"])
    return result["result"]


def exercise(node, worker, folder, marginal, fri):
    def rpc(*args):
        return call(node, *args)

    def run(*args, raw=None):
        return subprocess.check_output([worker, *args], cwd=folder, text=True, input=raw).strip()

    time.sleep(1)
    for _ in range(60):
        try:
            genesis = rpc("getblockhash", 0)
            break
        except (subprocess.CalledProcessError, RpcError, http.client.HTTPException):
            time.sleep(1)
    else:
        raise RuntimeError("Zebra did not start")
    if genesis != GENESIS or rpc("getblockcount") != 0:
        raise RuntimeError("expected fresh Regtest")
    rpc("generate", 8)
    rpc("generatetoaddress", 3, run("address"))
    for height in range(9, 12):
        coinbase = rpc("getblock", str(height), 1)["tx"][0]
        (folder / f"{height}.hex").write_text(rpc("getrawtransaction", coinbase, 0))
    rpc("generate", 101)
    print("Funded at 9–11, building at", rpc("getblockcount"), flush=True)
    def mine(label, txid, size):
        raw = (folder / f"{label}.hex").read_text().strip()
        if len(bytes.fromhex(raw)) != int(size):
            raise RuntimeError("wrong transaction size")
        try:
            sent = rpc("sendrawtransaction", raw)
        except RpcError as exc:
            error = exc.args[0]
            if (label != "duplicate" or error["code"] != -25
                    or "ironwood double-spend: duplicate nullifier" not in error["message"].lower()):
                raise
            print("Zebra rejected duplicate Ironwood seal with fresh fee input")
            return None
        if label == "duplicate" or sent != txid:
            raise RuntimeError("unexpected mempool acceptance")
        for _ in range(40):
            if txid in rpc("getrawmempool"):
                break
            time.sleep(0.25)
        else:
            raise RuntimeError("transaction missing from mempool")
        block_hash = rpc("generate", 1)[0]
        block = rpc("getblock", block_hash, 1)
        index = block["tx"].index(txid)
        mined = rpc("getrawtransaction", block["tx"][index], 0)
        if rpc("getblockhash", block["height"]) != block_hash:
            raise RuntimeError("block detached")
        return (str(block["height"]), block_hash, str(index)), mined

    if fri:
        seals = run("seals").splitlines()
        history = []
        previous = []
        with subprocess.Popen([fri], cwd=folder, text=True, stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as prover:
            try:
                for i in range(3):
                    tag, genesis, expected, digest = prover.stdout.readline().split()
                    if tag != "commit" or expected != seals[i]:
                        raise RuntimeError("unexpected FRI seal")
                    label, txid, seal, size, fee, payer = run(
                        "step", str(marginal), str(i), digest).split()
                    if label != "opret" or seal != expected or int(fee) != marginal * 4:
                        raise RuntimeError("unexpected native transaction")
                    location, mined = mine(label, txid, size)
                    receipt = run("verify", label, *location, txid, expected, payer, fee,
                                  digest, genesis, *previous, raw=mined)
                    previous = receipt.split()[:4]
                    history.append(location)
                    for height, block, _ in history:
                        if rpc("getblockhash", int(height)) != block:
                            raise RuntimeError("detached native ancestor")
                    print(f"mined depth={i} txid={txid} digest={digest}", flush=True)
                    print(receipt, file=prover.stdin, flush=True)
                if prover.wait(timeout=180):
                    raise RuntimeError("proof or receipt verification failed")
            finally:
                if prover.poll() is None:
                    prover.kill()
        return

    records = [line.split() for line in run("build", str(marginal)).splitlines()]
    if ([r[0] for r in records] != ["opret", "memo", "duplicate"]
            or records[0][2] != records[2][2] or records[0][2] == records[1][2]
            or len({r[5] for r in records}) != 3):
        raise RuntimeError("wrong seal reuse or fee inputs")
    for label, txid, seal, size, fee, payer in records:
        expected = SEALS["opret" if label == "duplicate" else label]
        if seal != expected or int(fee) != marginal * (2 if label == "memo" else 4):
            raise RuntimeError("unexpected authority or fee")
        result = mine(label, txid, size)
        if result is None:
            return
        location, mined = result
        print(run("verify", label, *location, txid, expected, payer, fee, raw=mined), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zebrad", type=Path, required=True)
    parser.add_argument("--worker", type=Path, default=HERE / "target/release/fc-ironwood-regtest")
    parser.add_argument("--marginal", type=int, choices=(1000, 5000), default=5000)
    parser.add_argument("--fri", type=Path, help="ironwood_fri executable for a funded mint and two payments")
    args = parser.parse_args()
    worker = args.worker.resolve(strict=True)
    zebra = args.zebrad.resolve(strict=True)
    name = "fc-ironwood-" + uuid.uuid4().hex
    subprocess.run(["docker", "run", "-d", "--network", "none", "--cpus", "2",
                    "--name", name, "-v", f"{zebra}:/probe/zebrad:ro",
                    "-v", f"{HERE}/zebra.toml:/probe/zebra.toml:ro",
                    "debian:trixie-slim", "/probe/zebrad", "-c", "/probe/zebra.toml",
                    "start"], check=True)
    try:
        with tempfile.TemporaryDirectory() as directory:
            exercise(name, worker, Path(directory), args.marginal,
                     args.fri.resolve(strict=True) if args.fri else None)
    finally:
        subprocess.run(["docker", "rm", "-f", name], check=True)


if __name__ == "__main__":
    main()
