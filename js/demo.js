import { fourierMarkSvg } from "../js/brand.js";
import { fetchProofBytes, flipByteCopy } from "../js/wasm-verifier.js";

const WASM_URL = new URL("../assets/wasm/fc_wasm_verifier.opt.wasm?v=2", import.meta.url).href;
const WORKER_URL = new URL("../js/prover-worker.js?v=2", import.meta.url).href;

// Feature flag: real live in-browser 120-bit WHIR proving is ON by default.
// Can be toggled in the UI or via `?realProve=0` / `?realProve=1`.
const urlParams = new URLSearchParams(window.location.search);
let realProveFlag = urlParams.get("realProve") !== "0";

const ASSETS = [
  { id: "black", tag: 1, ticker: "ƒBLACK", issuerName: "Black Reserve", hex: "#111111", cap: 100 },
  { id: "blue", tag: 2, ticker: "ƒBLUE", issuerName: "Blue Cash", hex: "#1D4ED8", cap: 100 },
  { id: "pink", tag: 3, ticker: "ƒPINK", issuerName: "Pink Equity", hex: "#DB2777", cap: 100 },
];

const PEOPLE = ["Alice", "Bob", "Carol"];
const PERSON_TAG = { Alice: 1, Bob: 2, Carol: 3 };
const ISSUE_AMOUNTS = [1, 5, 10, 50];

const PROOF_CATALOG = {
  mint: {
    url: "../assets/proofs/mint.bin",
    circuit: "MintAir (512 × 99)",
    theorem: "mint_air_refines_cap_and_nonce",
    opret: "327c241a4414f1168adc64421c3d41335c8a991b965a9d427562061d7ee53429",
    tamperOffset: 120,
    isFolded: false,
  },
  transfer: {
    url: "../assets/proofs/transfer.bin",
    circuit: "TransferAir (512 × 156)",
    theorem: "transfer_air_refines_conservation",
    opret: "d7a42102640886446c2cef23d38ac479476f711ecb39395f1aff70097059636f",
    tamperOffset: 48,
    isFolded: false,
  },
  vesting: {
    url: "../assets/proofs/policy_vesting.bin",
    circuit: "PolicyAir · Vesting (1024 × 362)",
    theorem: "policy_air_vesting_before_cliff_no_drain",
    opret: "526c4a741e2ac27aedb28e2fa88aa316bb63f52d26cdf52a29acc368331b2876",
    tamperOffset: 160,
    isFolded: false,
  },
  htlc: {
    url: "../assets/proofs/policy_htlc.bin",
    circuit: "PolicyAir · HTLC (1024 × 362)",
    theorem: "policy_air_htlc_soundness",
    opret: "25ac676ab37f9b5d68f2a5470b434067f872b02d6d1d64430692c3391bf05a13",
    tamperOffset: 160,
    isFolded: false,
  },
  fold: {
    url: "../assets/proofs/fold_dag8.bin",
    circuit: "FoldAir · 8-Hop DAG (512 × 203)",
    theorem: "fold_air_refines_dag_invariants",
    opret: "0c974e49bcbe310950dee54f6419633a0db4422ac65ee42603c2f54a36b5b871",
    tamperOffset: 140,
    isFolded: true,
  },
};

// Dedicated Web Worker client for non-blocking WASM proving & verifying
let worker = null;
let workerReqId = 1;
const pendingWorkerReqs = new Map();

function getWorker() {
  if (!worker) {
    worker = new Worker(WORKER_URL);
    worker.onmessage = (ev) => {
      const msg = ev.data;
      const entry = pendingWorkerReqs.get(msg.id);
      if (!entry) return;
      pendingWorkerReqs.delete(msg.id);
      if (msg.wasmBytesLen) {
        const pill = document.getElementById("wasm-status-pill");
        if (pill) {
          pill.textContent = `fc_wasm_verifier.opt.wasm · ${(msg.wasmBytesLen / 1024).toFixed(1)} KB · ${realProveFlag ? "Real WASM Prover ON" : "Fast Pre-Baked"}`;
        }
      }
      if (msg.ok) entry.resolve(msg);
      else entry.reject(new Error(msg.error || "WASM worker error"));
    };
    worker.onerror = (err) => {
      for (const entry of pendingWorkerReqs.values()) {
        entry.reject(new Error(err.message || "Worker crashed"));
      }
      pendingWorkerReqs.clear();
    };
  }
  return worker;
}

function callWorker(cmd, params = {}) {
  return new Promise((resolve, reject) => {
    const id = workerReqId++;
    pendingWorkerReqs.set(id, { resolve, reject });
    getWorker().postMessage({ id, cmd, wasmUrl: WASM_URL, params });
  });
}

// Interactive Sandbox State
let chainHeight = 490;
let nextNoteId = 1;
let nextTxId = 1;
let isBusy = false;
let mintedByAsset = { black: 0, blue: 0, pink: 0 };
let notes = [];
let l1Feed = []; // { txId, height, opret, proofKind, summary, assetId, bytes, bundleBytes, proveMs, realProved }
let openSendNoteId = null;
let sendForm = { to: "Bob", amount: 5, mode: "transfer" };
let selectedTxId = null;
let inspectorTampered = false;
let inspectorOverrideFold = false;
let lastVerifyResult = null;

const issuerForm = {
  black: { recipient: "Alice", amount: 10 },
  blue: { recipient: "Bob", amount: 10 },
  pink: { recipient: "Carol", amount: 10 },
};

function assetById(id) {
  return ASSETS.find((a) => a.id === id) || ASSETS[0];
}

function fmt(n) {
  return Number(n).toLocaleString("en-US");
}

// Auto-dismissing contextual notifications
const feedbackTimers = new Map();

function setFeedback(elId, kind, message, sticky = false) {
  const el = document.getElementById(elId);
  if (!el) return;
  if (feedbackTimers.has(elId)) {
    clearTimeout(feedbackTimers.get(elId));
    feedbackTimers.delete(elId);
  }
  el.style.display = "block";
  el.className = kind === "err" ? "callout-err" : "callout";
  el.style.padding = "10px 14px";
  el.style.fontSize = "12.5px";
  el.innerHTML = message;

  if (!sticky) {
    const ttlMs = kind === "err" ? 6500 : 4500;
    const tid = setTimeout(() => {
      el.style.display = "none";
      feedbackTimers.delete(elId);
    }, ttlMs);
    feedbackTimers.set(elId, tid);
  }
}

function showBanner(kind, message, sticky = false) {
  setFeedback("demo-banner", kind, message, sticky);
}
function showIssuerFeedback(kind, message, sticky = false) {
  setFeedback("issuer-feedback", kind, message, sticky);
}
function showWalletFeedback(kind, message, sticky = false) {
  setFeedback("wallet-feedback", kind, message, sticky);
}
function clearFeedback(elId) {
  if (feedbackTimers.has(elId)) {
    clearTimeout(feedbackTimers.get(elId));
    feedbackTimers.delete(elId);
  }
  const el = document.getElementById(elId);
  if (el) el.style.display = "none";
}
function clearAllFeedback() {
  clearFeedback("demo-banner");
  clearFeedback("issuer-feedback");
  clearFeedback("wallet-feedback");
}

async function verifyBundleInWorker(bundleBytes, isFolded, tamperOffset = null) {
  const buf = tamperOffset != null ? flipByteCopy(bundleBytes, tamperOffset) : bundleBytes;
  const res = await callWorker("verify", { bundle: buf, isFolded });
  return { ok: Boolean(res.verifyOk) && res.code === 1, code: res.code, ms: res.ms, bytes: buf.length };
}

async function proveOrLoadMint(asset, oldTotal, mintAmount, nonce, recipient) {
  if (realProveFlag) {
    const res = await callWorker("prove_mint", {
      assetTag: asset.tag,
      cap: asset.cap,
      oldTotal,
      mintAmount,
      nonce,
      recipientTag: PERSON_TAG[recipient] || 1,
    });
    return {
      bundleBytes: res.bundle,
      opret: res.opret,
      proveMs: res.proveMs,
      verifyRes: { ok: res.verifyOk, code: res.code, ms: res.verifyMs, bytes: res.bundle.length },
      realProved: true,
    };
  }
  const raw = await fetchProofBytes(PROOF_CATALOG.mint.url);
  const v = await verifyBundleInWorker(raw, false);
  return {
    bundleBytes: raw,
    opret: PROOF_CATALOG.mint.opret,
    proveMs: null,
    verifyRes: v,
    realProved: false,
  };
}

async function proveOrLoadTransfer(asset, inAmount, outAmount, changeAmount, nonce, sender, recipient) {
  if (realProveFlag) {
    const res = await callWorker("prove_transfer", {
      assetTag: asset.tag,
      inAmount,
      outAmount,
      changeAmount,
      nonce,
      senderTag: PERSON_TAG[sender] || 1,
      recipientTag: PERSON_TAG[recipient] || 2,
    });
    return {
      bundleBytes: res.bundle,
      opret: res.opret,
      proveMs: res.proveMs,
      verifyRes: { ok: res.verifyOk, code: res.code, ms: res.verifyMs, bytes: res.bundle.length },
      realProved: true,
    };
  }
  const raw = await fetchProofBytes(PROOF_CATALOG.transfer.url);
  const v = await verifyBundleInWorker(raw, false);
  return {
    bundleBytes: raw,
    opret: PROOF_CATALOG.transfer.opret,
    proveMs: null,
    verifyRes: v,
    realProved: false,
  };
}

async function proveOrLoadPolicy(asset, modeName, amount, blockHeight, cliffOrTimeout, nonce, recipient) {
  if (realProveFlag) {
    const res = await callWorker("prove_policy", {
      assetTag: asset.tag,
      mode: modeName === "vesting" ? 0 : 1,
      amount,
      blockHeight,
      cliffOrTimeout,
      nonce,
      recipientTag: PERSON_TAG[recipient] || 3,
    });
    return {
      bundleBytes: res.bundle,
      opret: res.opret,
      proveMs: res.proveMs,
      verifyRes: { ok: res.verifyOk, code: res.code, ms: res.verifyMs, bytes: res.bundle.length },
      realProved: true,
    };
  }
  const meta = PROOF_CATALOG[modeName];
  const raw = await fetchProofBytes(meta.url);
  const v = await verifyBundleInWorker(raw, false);
  return {
    bundleBytes: raw,
    opret: meta.opret,
    proveMs: null,
    verifyRes: v,
    realProved: false,
  };
}

async function issueAsset(assetId, recipient, amount, { silent = false } = {}) {
  if (isBusy) return;
  clearFeedback("issuer-feedback");
  const asset = assetById(assetId);
  const amt = Math.floor(Number(amount));
  if (!Number.isFinite(amt) || amt <= 0) return;

  if (mintedByAsset[assetId] + amt > asset.cap) {
    showIssuerFeedback(
      "err",
      `<b>MintAir Cap Violation Blocked:</b> Issuing ${fmt(amt)} ${asset.ticker} would reach ${fmt(mintedByAsset[assetId] + amt)}, exceeding the hard cap of ${fmt(asset.cap)} (Lean theorem <code>mint_air_refines_cap_and_nonce</code>).`
    );
    return;
  }

  isBusy = true;
  if (realProveFlag && !silent) {
    showIssuerFeedback("ok", `<b>Proving real <code>MintAir</code> 120-bit WHIR proof in WASM…</b> (${fmt(amt)} ${asset.ticker} → ${recipient})`, true);
  }

  try {
    const txId = nextTxId++;
    const proved = await proveOrLoadMint(asset, mintedByAsset[assetId], amt, txId, recipient);
    chainHeight += 1;
    mintedByAsset[assetId] += amt;

    notes.unshift({
      id: nextNoteId++,
      assetId,
      owner: recipient,
      amount: amt,
      policy: "none",
      cliffHeight: 0,
      timeoutHeight: 0,
      proofKind: "mint",
      txId,
    });
    l1Feed.unshift({
      txId,
      height: chainHeight,
      opret: proved.opret,
      proofKind: "mint",
      assetId,
      bytes: 250,
      bundleBytes: proved.bundleBytes,
      proveMs: proved.proveMs,
      realProved: proved.realProved,
      summary: `Issued ${fmt(amt)} ${asset.ticker} → ${recipient}`,
    });

    selectedTxId = txId;
    inspectorTampered = false;
    inspectorOverrideFold = false;
    lastVerifyResult = proved.verifyRes;

    if (!silent) {
      const timing = proved.realProved
        ? `proved in <b>${proved.proveMs.toFixed(0)} ms</b> &amp; verified in <b>${proved.verifyRes.ms.toFixed(1)} ms</b> (real WASM)`
        : `verified pre-baked proof in <b>${proved.verifyRes.ms.toFixed(1)} ms</b> (WASM)`;
      showIssuerFeedback(
        "ok",
        `<b>Issued ${fmt(amt)} ${asset.ticker} to ${recipient}</b> — <code>MintAir</code> ${timing}. Unique 32B OP_RETURN <code>${proved.opret.slice(0, 12)}…</code> posted to block #${chainHeight}.`
      );
    }
  } catch (err) {
    showIssuerFeedback("err", `<b>MintAir Prover Error:</b> ${err instanceof Error ? err.message : String(err)}`);
  } finally {
    isBusy = false;
    renderAll();
  }
}

async function sendNote(noteId, recipient, amount, mode, { silent = false } = {}) {
  if (isBusy) return;
  clearFeedback("wallet-feedback");
  const idx = notes.findIndex((n) => n.id === noteId);
  if (idx === -1) return;
  const note = notes[idx];
  const asset = assetById(note.assetId);
  const amt = Math.min(note.amount, Math.floor(Number(amount)));

  if (note.policy === "vesting" && chainHeight < note.cliffHeight) {
    showWalletFeedback(
      "err",
      `<b>PolicyAir Vesting Cliff Enforced:</b> Zcash height <b>${chainHeight}</b> &lt; cliff <b>${note.cliffHeight}</b>. Click <b>+10 Blocks</b> at top right to unlock this ${asset.ticker} note (<code>policy_air_vesting_before_cliff_no_drain</code>).`
    );
    return;
  }

  if (recipient === note.owner || !Number.isFinite(amt) || amt <= 0) return;

  const proofKind = mode === "vesting" ? "vesting" : mode === "htlc" ? "htlc" : "transfer";
  const change = note.amount - amt;
  const nextHeight = chainHeight + 1;
  const cliff = nextHeight + 20;
  const timeout = nextHeight + 30;

  isBusy = true;
  if (realProveFlag && !silent) {
    showWalletFeedback(
      "ok",
      `<b>Proving real <code>${PROOF_CATALOG[proofKind].circuit}</code> 120-bit WHIR proof in WASM…</b> (${note.owner} → ${recipient})`,
      true
    );
  }

  try {
    const txId = nextTxId++;
    const proved =
      proofKind === "transfer"
        ? await proveOrLoadTransfer(asset, note.amount, amt, change, txId, note.owner, recipient)
        : await proveOrLoadPolicy(
            asset,
            proofKind,
            amt,
            nextHeight,
            proofKind === "vesting" ? cliff : timeout,
            txId,
            recipient
          );

    chainHeight = nextHeight;
    notes.splice(idx, 1);

    if (change > 0) {
      notes.unshift({
        id: nextNoteId++,
        assetId: note.assetId,
        owner: note.owner,
        amount: change,
        policy: "none",
        cliffHeight: 0,
        timeoutHeight: 0,
        proofKind,
        txId,
      });
    }

    notes.unshift({
      id: nextNoteId++,
      assetId: note.assetId,
      owner: recipient,
      amount: amt,
      policy: mode === "vesting" ? "vesting" : mode === "htlc" ? "htlc" : "none",
      cliffHeight: mode === "vesting" ? cliff : 0,
      timeoutHeight: mode === "htlc" ? timeout : 0,
      proofKind,
      txId,
    });

    const modeLabel =
      mode === "vesting"
        ? `Vesting (cliff h=${cliff})`
        : mode === "htlc"
          ? `HTLC (timeout h=${timeout})`
          : "Shielded Pay";

    l1Feed.unshift({
      txId,
      height: chainHeight,
      opret: proved.opret,
      proofKind,
      assetId: note.assetId,
      bytes: 250,
      bundleBytes: proved.bundleBytes,
      proveMs: proved.proveMs,
      realProved: proved.realProved,
      summary: `${note.owner} → ${recipient}: ${fmt(amt)} ${asset.ticker} (${modeLabel})${change > 0 ? ` + ${fmt(change)} change` : ""}`,
    });

    openSendNoteId = null;
    selectedTxId = txId;
    inspectorTampered = false;
    inspectorOverrideFold = false;
    lastVerifyResult = proved.verifyRes;

    if (!silent) {
      const timing = proved.realProved
        ? `proved in <b>${proved.proveMs.toFixed(0)} ms</b> &amp; verified in <b>${proved.verifyRes.ms.toFixed(1)} ms</b> (real WASM)`
        : `verified pre-baked proof in <b>${proved.verifyRes.ms.toFixed(1)} ms</b> (WASM)`;
      showWalletFeedback(
        "ok",
        `<b>${note.owner} → ${recipient} (${fmt(amt)} ${asset.ticker}, ${modeLabel})</b> — <code>${PROOF_CATALOG[proofKind].circuit}</code> ${timing}.`
      );
    }
  } catch (err) {
    showWalletFeedback("err", `<b>Prover Error:</b> ${err instanceof Error ? err.message : String(err)}`);
  } finally {
    isBusy = false;
    renderAll();
  }
}

async function runSampleStory() {
  if (isBusy) return;
  resetState(false);
  if (realProveFlag) {
    showBanner("ok", `<b>Running Sample Story with real WASM prover…</b> (generating 5 fresh 120-bit WHIR proofs in browser)`, true);
  }
  await issueAsset("black", "Alice", 10, { silent: true });
  await issueAsset("blue", "Bob", 10, { silent: true });
  await issueAsset("pink", "Carol", 10, { silent: true });
  const aliceBlack = notes.find((n) => n.owner === "Alice" && n.assetId === "black");
  if (aliceBlack) {
    await sendNote(aliceBlack.id, "Bob", 5, "transfer", { silent: true });
  }
  const bobBlue = notes.find((n) => n.owner === "Bob" && n.assetId === "blue");
  if (bobBlue) {
    await sendNote(bobBlue.id, "Carol", 5, "vesting", { silent: true });
  }
  showBanner(
    "ok",
    `<b>Sample Story Complete${realProveFlag ? " (5 Fresh Real WHIR Proofs Generated in Browser)" : ""}:</b> 10 ƒBLACK → Alice, 10 ƒBLUE → Bob, 10 ƒPINK → Carol. Alice sent 5 ƒBLACK to Bob; Bob locked 5 ƒBLUE in Vesting for Carol.`
  );
  renderAll();
}

function resetState(seedInitial = true) {
  chainHeight = 490;
  nextNoteId = 1;
  nextTxId = 1;
  mintedByAsset = { black: 0, blue: 0, pink: 0 };
  notes = [];
  l1Feed = [];
  openSendNoteId = null;
  selectedTxId = null;
  inspectorTampered = false;
  inspectorOverrideFold = false;
  lastVerifyResult = null;
  clearAllFeedback();
  if (seedInitial) {
    issueAsset("black", "Alice", 10);
  } else {
    renderAll();
  }
}

function renderFlagButton() {
  const btn = document.getElementById("btn-real-prove-flag");
  if (!btn) return;
  btn.className = realProveFlag ? "btn btn-primary btn-sm" : "btn btn-secondary btn-sm";
  btn.textContent = realProveFlag ? "Prover: Real WASM" : "Prover: Fast Pre-Baked";
}

function renderIssuers() {
  const grid = document.getElementById("issuers-grid");
  grid.innerHTML = "";
  for (const asset of ASSETS) {
    const minted = mintedByAsset[asset.id];
    const pct = Math.min(100, (minted / asset.cap) * 100);
    const form = issuerForm[asset.id];

    const card = document.createElement("div");
    card.className = "issuer-card";
    card.style.setProperty("--card-accent", asset.hex);

    card.innerHTML = `
      <div class="issuer-head">
        <div class="issuer-title">
          ${fourierMarkSvg({ size: 26, color: asset.hex, style: "solid" })}
          <div>
            <div class="issuer-ticker">${asset.ticker}</div>
            <div class="issuer-sub">${asset.issuerName}</div>
          </div>
        </div>
        <div class="mono" style="font-size:11px;color:var(--ink-muted);text-align:right">
          <b style="color:var(--ink)">${fmt(minted)}</b> / ${fmt(asset.cap)}
        </div>
      </div>

      <div class="cap-bar-track"><div class="cap-bar-fill" style="width:${pct}%"></div></div>

      <div class="seg-group">
        <span class="seg-label">Recipient</span>
        <div class="seg-row" data-group="recipient">
          ${PEOPLE.map(
            (p) => `<button type="button" class="seg-btn${form.recipient === p ? " active" : ""}" data-val="${p}">${p}</button>`
          ).join("")}
        </div>
      </div>

      <div class="seg-group">
        <span class="seg-label">Amount</span>
        <div class="seg-row" data-group="amount">
          ${ISSUE_AMOUNTS.map(
            (amt) => `<button type="button" class="seg-btn${form.amount === amt ? " active" : ""}" data-val="${amt}">${amt}</button>`
          ).join("")}
        </div>
      </div>

      <button type="button" class="btn btn-primary btn-sm" style="width:100%;background:${asset.hex}" data-role="issue-btn">
        Issue ${form.amount} ${asset.ticker} → ${form.recipient}
      </button>
    `;

    card.querySelectorAll('[data-group="recipient"] .seg-btn').forEach((b) => {
      b.addEventListener("click", () => {
        form.recipient = b.dataset.val;
        renderIssuers();
      });
    });

    card.querySelectorAll('[data-group="amount"] .seg-btn').forEach((b) => {
      b.addEventListener("click", () => {
        form.amount = Number(b.dataset.val);
        renderIssuers();
      });
    });

    card.querySelector('[data-role="issue-btn"]').addEventListener("click", () => {
      issueAsset(asset.id, form.recipient, form.amount);
    });

    grid.appendChild(card);
  }
}

function renderWallets() {
  const grid = document.getElementById("wallets-grid");
  grid.innerHTML = "";

  for (const person of PEOPLE) {
    const pNotes = notes.filter((n) => n.owner === person);
    const totals = { black: 0, blue: 0, pink: 0 };
    for (const n of pNotes) totals[n.assetId] += n.amount;

    const col = document.createElement("div");
    col.className = "wallet-col";

    const chipsHtml = ASSETS.filter((a) => totals[a.id] > 0)
      .map(
        (a) =>
          `<span class="bal-chip" style="color:${a.hex};border-color:${a.hex}">${fmt(totals[a.id])} ${a.ticker}</span>`
      )
      .join("");

    col.innerHTML = `
      <div class="wallet-head">
        <span class="wallet-name">${person}</span>
        <span class="mono" style="font-size:11px;color:var(--ink-muted)">${pNotes.length} ${pNotes.length === 1 ? "note" : "notes"}</span>
      </div>
      <div class="wallet-totals">
        ${chipsHtml || `<span style="color:var(--ink-faint)">Empty wallet</span>`}
      </div>
      <div class="wallet-notes"></div>
    `;

    const notesWrap = col.querySelector(".wallet-notes");
    if (pNotes.length === 0) {
      notesWrap.innerHTML = `<div class="empty-wallet">Issue ƒBLACK, ƒBLUE, or ƒPINK to ${person} above, or send from another wallet.</div>`;
    } else {
      for (const n of pNotes) {
        const asset = assetById(n.assetId);
        const isLockedVesting = n.policy === "vesting" && chainHeight < n.cliffHeight;
        const isUnlockedVesting = n.policy === "vesting" && chainHeight >= n.cliffHeight;
        const policyBadge =
          n.policy === "vesting"
            ? isLockedVesting
              ? `Locked until block ${n.cliffHeight}`
              : `Vested (block ≥ ${n.cliffHeight})`
            : n.policy === "htlc"
              ? `HTLC (block ${n.timeoutHeight})`
              : `NOTE #${n.id}`;

        const card = document.createElement("div");
        card.className = `mini-note${selectedTxId === n.txId ? " is-selected" : ""}`;
        card.style.setProperty("--note-accent", asset.hex);

        const otherPeople = PEOPLE.filter((p) => p !== person);
        const isSendOpen = openSendNoteId === n.id;

        const sendAmtOptions = [1, 5, 10].filter((v) => v < n.amount);
        sendAmtOptions.push(n.amount);
        if (isSendOpen) {
          if (!otherPeople.includes(sendForm.to)) sendForm.to = otherPeople[0];
          if (!sendAmtOptions.includes(sendForm.amount)) {
            sendForm.amount = sendAmtOptions[Math.min(1, sendAmtOptions.length - 1)];
          }
        }

        card.innerHTML = `
          <div class="mini-note-top">
            <div style="display:flex;align-items:center;gap:6px;min-width:0">
              ${fourierMarkSvg({ size: 17, color: asset.hex, style: "solid" })}
              <span class="mini-note-amt" style="color:${asset.hex}">${fmt(n.amount)} ${asset.ticker}</span>
            </div>
            <span class="mini-note-tag" style="${isLockedVesting ? "color:var(--err);border-color:var(--err-border);background:var(--err-bg)" : isUnlockedVesting ? "color:var(--ok);border-color:var(--ok-border);background:var(--ok-bg)" : ""}">${policyBadge}</span>
          </div>

          <div class="mini-note-actions">
            <button type="button" class="btn btn-primary btn-sm" style="padding:4px 9px;font-size:11px" data-act="toggle-send">${isSendOpen ? "Cancel" : "Send →"}</button>
            <button type="button" class="btn btn-secondary btn-sm" style="padding:4px 9px;font-size:11px" data-act="inspect">Proof</button>
          </div>

          ${
            isSendOpen
              ? `
            <div class="send-drawer">
              <div class="seg-group">
                <span class="seg-label">To</span>
                <div class="seg-row" data-sg="to">
                  ${otherPeople
                    .map(
                      (p) => `<button type="button" class="seg-btn${sendForm.to === p ? " active" : ""}" data-val="${p}">${p}</button>`
                    )
                    .join("")}
                </div>
              </div>

              <div class="seg-group">
                <span class="seg-label">Amount</span>
                <div class="seg-row" data-sg="amt">
                  ${sendAmtOptions
                    .map(
                      (v) =>
                        `<button type="button" class="seg-btn${sendForm.amount === v ? " active" : ""}" data-val="${v}">${v === n.amount ? `All (${v})` : v}</button>`
                    )
                    .join("")}
                </div>
              </div>

              <div class="seg-group">
                <span class="seg-label">Rule</span>
                <div class="seg-row" data-sg="mode">
                  <button type="button" class="seg-btn${sendForm.mode === "transfer" ? " active" : ""}" data-val="transfer">Pay</button>
                  <button type="button" class="seg-btn${sendForm.mode === "vesting" ? " active" : ""}" data-val="vesting">Vesting</button>
                  <button type="button" class="seg-btn${sendForm.mode === "htlc" ? " active" : ""}" data-val="htlc">HTLC</button>
                </div>
              </div>

              <button type="button" class="btn btn-primary btn-sm" style="width:100%;background:${asset.hex}" data-act="confirm-send">
                Send ${sendForm.amount} ${asset.ticker} → ${sendForm.to}
              </button>
            </div>
          `
              : ""
          }
        `;

        card.querySelector('[data-act="toggle-send"]').addEventListener("click", () => {
          if (isSendOpen) {
            openSendNoteId = null;
          } else {
            openSendNoteId = n.id;
            sendForm = {
              to: otherPeople[0],
              amount: sendAmtOptions[0],
              mode: "transfer",
            };
          }
          renderWallets();
        });

        card.querySelector('[data-act="inspect"]').addEventListener("click", async () => {
          selectedTxId = n.txId;
          inspectorTampered = false;
          inspectorOverrideFold = false;
          const feedItem = l1Feed.find((f) => f.txId === n.txId);
          if (feedItem && feedItem.bundleBytes) {
            const res = await verifyBundleInWorker(feedItem.bundleBytes, false);
            lastVerifyResult = res;
            const meta = PROOF_CATALOG[feedItem.proofKind];
            showWalletFeedback(
              res.ok ? "ok" : "err",
              `<b>Proof Verified for ${person}'s ${fmt(n.amount)} ${asset.ticker} (Note #${n.id})</b> — <code>${meta.circuit}</code> · <b>${res.ms.toFixed(1)} ms</b> (WASM) · 32B OP_RETURN <code>${feedItem.opret.slice(0, 14)}…${feedItem.opret.slice(-8)}</code> · Lean: <code>${meta.theorem}</code>`
            );
          }
          renderAll();
        });

        if (isSendOpen) {
          card.querySelectorAll('[data-sg="to"] .seg-btn').forEach((b) => {
            b.addEventListener("click", () => {
              sendForm.to = b.dataset.val;
              renderWallets();
            });
          });
          card.querySelectorAll('[data-sg="amt"] .seg-btn').forEach((b) => {
            b.addEventListener("click", () => {
              sendForm.amount = Number(b.dataset.val);
              renderWallets();
            });
          });
          card.querySelectorAll('[data-sg="mode"] .seg-btn').forEach((b) => {
            b.addEventListener("click", () => {
              sendForm.mode = b.dataset.val;
              renderWallets();
            });
          });
          card.querySelector('[data-act="confirm-send"]').addEventListener("click", () => {
            sendNote(n.id, sendForm.to, sendForm.amount, sendForm.mode);
          });
        }

        notesWrap.appendChild(card);
      }
    }

    grid.appendChild(col);
  }
}

function renderL1Feed() {
  const feedEl = document.getElementById("l1-feed");
  if (l1Feed.length === 0) {
    feedEl.innerHTML = `<div class="empty-wallet" style="border:none">No Zcash L1 anchors yet. Issue a note above.</div>`;
    return;
  }
  feedEl.innerHTML = "";
  for (const item of l1Feed) {
    const row = document.createElement("div");
    row.className = `feed-row${item.txId === selectedTxId ? " active" : ""}`;
    row.innerHTML = `
      <div style="display:flex;justify-content:space-between;color:var(--ink)">
        <b>Block #${item.height} · Tx #${item.txId}</b>
        <span style="color:var(--ink-muted)">${item.bytes} B · 1 OP_RETURN${item.realProved ? " · Live Proved" : ""}</span>
      </div>
      <div style="color:var(--ink-muted)">OP_RETURN: <span style="color:var(--ink)">${item.opret}</span></div>
      <div style="color:var(--ink-faint)">L1 hides note color, amount, and Alice/Bob/Carol</div>
    `;
    row.addEventListener("click", async () => {
      selectedTxId = item.txId;
      inspectorTampered = false;
      inspectorOverrideFold = false;
      if (item.bundleBytes) {
        lastVerifyResult = await verifyBundleInWorker(item.bundleBytes, false);
      }
      renderAll();
    });
    feedEl.appendChild(row);
  }
}

function renderInspector() {
  const card = document.getElementById("inspector-card");
  const markEl = document.getElementById("insp-mark");
  const titleEl = document.getElementById("insp-title");
  const subEl = document.getElementById("insp-sub");
  const badgeEl = document.getElementById("insp-badge");
  const kvEl = document.getElementById("insp-kv");
  const errEl = document.getElementById("insp-err");
  const tamperBtn = document.getElementById("insp-tamper-btn");

  const activeItem = l1Feed.find((f) => f.txId === selectedTxId) || l1Feed[0];
  if (!activeItem) {
    markEl.innerHTML = fourierMarkSvg({ size: 28, color: "#111111", style: "solid" });
    titleEl.textContent = "NO PROOF SELECTED";
    subEl.textContent = "Issue a note above to run live WASM proving & verification.";
    badgeEl.className = "note-status";
    badgeEl.textContent = "IDLE";
    kvEl.textContent = "Waiting for first transaction…";
    errEl.style.display = "none";
    return;
  }

  const kind = inspectorOverrideFold ? "fold" : activeItem.proofKind;
  const meta = PROOF_CATALOG[kind];
  const opret = inspectorOverrideFold ? meta.opret : activeItem.opret;
  const asset = assetById(activeItem.assetId);
  const accent = inspectorTampered ? "#B91C1C" : asset.hex;

  card.style.setProperty("--asset-accent", accent);
  card.classList.toggle("is-invalid", inspectorTampered);
  markEl.innerHTML = fourierMarkSvg({ size: 28, color: accent, style: "solid" });
  titleEl.textContent = meta.circuit.toUpperCase();
  subEl.textContent = inspectorOverrideFold
    ? "8-Hop Merged DAG → Constant-Size 448 KB Proof"
    : `${activeItem.summary}${activeItem.realProved ? ` · Proved live in ${activeItem.proveMs.toFixed(0)} ms` : ""}`;

  if (lastVerifyResult) {
    if (lastVerifyResult.ok) {
      badgeEl.className = "note-status ok";
      badgeEl.textContent = `VALID · ${lastVerifyResult.ms.toFixed(1)} ms`;
      errEl.style.display = "none";
    } else {
      badgeEl.className = "note-status err";
      badgeEl.textContent = `REJECTED · ${lastVerifyResult.ms.toFixed(1)} ms`;
      errEl.style.display = "block";
      errEl.innerHTML = `<b>WASM Verifier Rejected (code ${lastVerifyResult.code}):</b> Flipped 1 byte at offset @${meta.tamperOffset} inside the serialized ${meta.circuit} proof bundle; <code>fc_wasm_verifier.opt.wasm</code> caught the forgery immediately.`;
    }
  }

  const kb = lastVerifyResult ? `${(lastVerifyResult.bytes / 1024).toFixed(1)} KB` : "—";
  kvEl.innerHTML = `
    <div><span class="kv-label">Off-Chain Note:</span> ${inspectorOverrideFold ? "8-hop merged DAG consignment" : activeItem.summary}</div>
    <div><span class="kv-label">Proof Bundle:  </span> ${kb} (120-bit KoalaBear WHIR${activeItem.realProved && !inspectorOverrideFold ? " · generated in your browser" : ""})</div>
    <div><span class="kv-label">32B OP_RETURN: </span> ${inspectorTampered ? `<span style="color:var(--err)">${opret} [mutated @${meta.tamperOffset}]</span>` : opret}</div>
    <div><span class="kv-label">Lean Theorem:  </span> ${meta.theorem}</div>
  `;

  tamperBtn.className = inspectorTampered ? "btn btn-primary btn-sm" : "btn btn-danger btn-sm";
  tamperBtn.textContent = inspectorTampered ? "Restore Honest Proof" : "Tamper 1 Byte";
}

function renderAll() {
  document.getElementById("chain-height").textContent = String(chainHeight);
  renderFlagButton();
  renderIssuers();
  renderWallets();
  renderL1Feed();
  renderInspector();
}

// Global Controls
document.getElementById("btn-real-prove-flag").addEventListener("click", () => {
  realProveFlag = !realProveFlag;
  renderFlagButton();
  const pill = document.getElementById("wasm-status-pill");
  if (pill) {
    pill.textContent = `fc_wasm_verifier.opt.wasm · ${realProveFlag ? "Real WASM Prover ON" : "Fast Pre-Baked"}`;
  }
  showBanner(
    "ok",
    realProveFlag
      ? `<b>Real WASM Prover ON:</b> Every Issue &amp; Send now generates a brand-new 120-bit WHIR proof and unique 32B OP_RETURN in your browser.`
      : `<b>Fast Pre-Baked Mode:</b> Instant verification of pre-generated 120-bit WHIR bundles.`
  );
});

document.getElementById("btn-mine-block").addEventListener("click", () => {
  chainHeight += 10;
  clearFeedback("wallet-feedback");
  renderAll();
});

document.getElementById("btn-run-story").addEventListener("click", () => {
  runSampleStory();
});

document.getElementById("btn-reset").addEventListener("click", () => {
  resetState(true);
});

document.getElementById("insp-tamper-btn").addEventListener("click", async () => {
  const activeItem = l1Feed.find((f) => f.txId === selectedTxId) || l1Feed[0];
  if (!activeItem) return;
  inspectorTampered = !inspectorTampered;
  const kind = inspectorOverrideFold ? "fold" : activeItem.proofKind;
  const meta = PROOF_CATALOG[kind];
  const bundle = inspectorOverrideFold
    ? await fetchProofBytes(PROOF_CATALOG.fold.url)
    : activeItem.bundleBytes;
  lastVerifyResult = await verifyBundleInWorker(
    bundle,
    inspectorOverrideFold,
    inspectorTampered ? meta.tamperOffset : null
  );
  renderInspector();
});

document.getElementById("insp-fold-btn").addEventListener("click", async () => {
  inspectorOverrideFold = true;
  inspectorTampered = false;
  const foldBytes = await fetchProofBytes(PROOF_CATALOG.fold.url);
  lastVerifyResult = await verifyBundleInWorker(foldBytes, true);
  renderInspector();
});

document.getElementById("insp-reverify-btn").addEventListener("click", async () => {
  const activeItem = l1Feed.find((f) => f.txId === selectedTxId) || l1Feed[0];
  if (!activeItem) return;
  const kind = inspectorOverrideFold ? "fold" : activeItem.proofKind;
  const meta = PROOF_CATALOG[kind];
  const bundle = inspectorOverrideFold
    ? await fetchProofBytes(PROOF_CATALOG.fold.url)
    : activeItem.bundleBytes;
  lastVerifyResult = await verifyBundleInWorker(
    bundle,
    inspectorOverrideFold,
    inspectorTampered ? meta.tamperOffset : null
  );
  renderInspector();
});

// Boot with an initial real 10 ƒBLACK note proved in browser for Alice
renderAll();
resetState(true);
