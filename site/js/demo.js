import { ASSET_COLORS, applyAssetColor, florinMarkSvg } from "../js/brand.js";
import { fetchProofBytes, flipByteCopy, loadWasmVerifier } from "../js/wasm-verifier.js";

const WASM_URL = "../assets/wasm/fc_wasm_verifier.opt.wasm";

const STEPS = [
  {
    id: "mint",
    tab: "1. Issue",
    circuit: "MintAir (512 × 99)",
    mode: "Single-Hop WHIR",
    actors: "Issuer → Alice",
    amount: "ƒ 1,000,000",
    desc: "Creates a genesis bearer note with an enforced supply cap and rolling MintSeal nonce. Its 32-byte packed Poseidon2 OP_RETURN matches our live mined Zcash NU8 testnet block 4,766,028.",
    proofUrl: "../assets/proofs/mint.bin",
    isFolded: false,
    opret: "327c241a4414f1168adc64421c3d41335c8a991b965a9d427562061d7ee53429",
    theorem: "mint_air_refines_cap_and_nonce",
    balances: [
      { name: "Alice", role: "Issuer / Holder", bal: "1,000,000", active: true },
      { name: "Bob", role: "Recipient", bal: "0", active: false },
      { name: "Carol", role: "Beneficiary", bal: "0", active: false },
    ],
    tamperLabel: "Tamper Proof Byte (Simulate Cap Forgery)",
    tamperOffset: 120,
    tamperDesc: "Flipped 1 byte inside the serialized MintAir WHIR proof. Real fc_wasm_verify_bundle rejected the consignment immediately.",
  },
  {
    id: "transfer",
    tab: "2. Alice → Bob",
    circuit: "TransferAir (512 × 156)",
    mode: "Single-Hop WHIR",
    actors: "Alice → Bob",
    amount: "ƒ 250,000",
    desc: "Alice splits her bearer note: 250,000 sealed to Bob, 750,000 change back to Alice. Enforces exact 64-bit limb conservation and distinct input seals (no duplicate-input inflation).",
    proofUrl: "../assets/proofs/transfer.bin",
    isFolded: false,
    opret: "d7a42102640886446c2cef23d38ac479476f711ecb39395f1aff70097059636f",
    theorem: "transfer_air_refines_conservation",
    balances: [
      { name: "Alice", role: "Sender (Change)", bal: "750,000", active: false },
      { name: "Bob", role: "Recipient", bal: "250,000", active: true },
      { name: "Carol", role: "Beneficiary", bal: "0", active: false },
    ],
    tamperLabel: "Tamper Public Input (Simulate +1 Inflation)",
    tamperOffset: 48,
    tamperDesc: "Mutated 1 byte in TransferAir's public-input / commitment header. Real fc_wasm_verify_bundle rejected the forged transfer.",
  },
  {
    id: "policy",
    tab: "3. Bob → Carol",
    circuit: "PolicyAir (1024 × 362)",
    mode: "Programmable Covenant",
    actors: "Bob → Carol",
    amount: "ƒ 100,000",
    descVesting: "Bob locks 100,000 in a linear vesting bearer note for Carol (cliff height 500 → end 1,000) with aggregated multi-input grant_id protection.",
    descHtlc: "Bob locks 100,000 in a Poseidon2 hash-timelock note for Carol: claimable with preimage, or refundable to Bob only after timeout height.",
    proofUrlVesting: "../assets/proofs/policy_vesting.bin",
    proofUrlHtlc: "../assets/proofs/policy_htlc.bin",
    isFolded: false,
    opretVesting: "526c4a741e2ac27aedb28e2fa88aa316bb63f52d26cdf52a29acc368331b2876",
    opretHtlc: "25ac676ab37f9b5d68f2a5470b434067f872b02d6d1d64430692c3391bf05a13",
    theoremVesting: "policy_air_vesting_before_cliff_no_drain",
    theoremHtlc: "policy_air_htlc_soundness",
    balances: [
      { name: "Alice", role: "Issuer", bal: "750,000", active: false },
      { name: "Bob", role: "Sender (Change)", bal: "150,000", active: false },
      { name: "Carol", role: "Policy Holder", bal: "100,000 (locked)", active: true },
    ],
    tamperLabel: "Tamper Witness Byte (Simulate Cliff Drain)",
    tamperOffset: 160,
    tamperDesc: "Mutated 1 byte inside the PolicyAir proof bundle. Real fc_wasm_verify_bundle rejected the unauthorized policy spend.",
  },
  {
    id: "fold",
    tab: "4. 8-Hop Fold",
    circuit: "FoldAir (512 × 203)",
    mode: "Constant-Size 8-Hop DAG",
    actors: "3×Mint + 3×Transfer + 2×Policy",
    amount: "448 KB Constant",
    desc: "Folds an 8-hop merged DAG (depth 4, including 2-to-1 merges) into a single constant-size WHIR proof verified in ~13 ms without revealing intermediate hops.",
    proofUrl: "../assets/proofs/fold_dag8.bin",
    isFolded: true,
    opret: "0c974e49bcbe310950dee54f6419633a0db4422ac65ee42603c2f54a36b5b871",
    theorem: "fold_air_refines_dag_invariants",
    balances: [
      { name: "Alice", role: "Originator", bal: "750,000", active: false },
      { name: "Bob", role: "Intermediary", bal: "150,000", active: false },
      { name: "Carol", role: "Final Verifier", bal: "8 hops → 1 proof", active: true },
    ],
    tamperLabel: "Tamper Folded Proof Byte",
    tamperOffset: 140,
    tamperDesc: "Flipped 1 byte in the 8-hop FoldAir bundle. Real fc_wasm_verify_folded_bundle rejected the tampered DAG proof.",
  },
];

let stepIndex = 0;
let policyKind = "vesting"; // "vesting" | "htlc"
let tampered = false;
let selectedColor = ASSET_COLORS[0];

function currentProofUrl(step) {
  if (step.id === "policy") {
    return policyKind === "vesting" ? step.proofUrlVesting : step.proofUrlHtlc;
  }
  return step.proofUrl;
}

function currentOpret(step) {
  if (step.id === "policy") {
    return policyKind === "vesting" ? step.opretVesting : step.opretHtlc;
  }
  return step.opret;
}

function currentTheorem(step) {
  if (step.id === "policy") {
    return policyKind === "vesting" ? step.theoremVesting : step.theoremHtlc;
  }
  return step.theorem;
}

function currentDesc(step) {
  if (step.id === "policy") {
    return policyKind === "vesting" ? step.descVesting : step.descHtlc;
  }
  return step.desc;
}

function renderStaticChrome() {
  applyAssetColor(selectedColor);

  // Step tabs
  const tabsEl = document.getElementById("step-tabs");
  tabsEl.innerHTML = "";
  STEPS.forEach((s, idx) => {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = `step-tab${idx === stepIndex ? " active" : ""}`;
    btn.textContent = s.tab;
    btn.addEventListener("click", () => {
      stepIndex = idx;
      tampered = false;
      renderAll();
    });
    tabsEl.appendChild(btn);
  });

  // Swatches
  const swEl = document.getElementById("demo-swatches");
  swEl.innerHTML = "";
  for (const col of ASSET_COLORS) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = `swatch-btn${col.id === selectedColor.id ? " active" : ""}`;
    btn.style.background = col.hex;
    btn.title = `${col.name} (${col.ticker})`;
    btn.addEventListener("click", () => {
      selectedColor = col;
      renderAll();
    });
    swEl.appendChild(btn);
  }
  document.getElementById("demo-asset-meta").textContent =
    `${selectedColor.ticker} · ${selectedColor.name} (${selectedColor.hex})`;
}

async function runLiveVerification() {
  const step = STEPS[stepIndex];
  const card = document.getElementById("demo-note-card");
  const badge = document.getElementById("demo-badge");
  const banner = document.getElementById("demo-tamper-banner");
  const kvBox = document.getElementById("demo-kv-box");
  const runtimeInfo = document.getElementById("wasm-runtime-info");

  badge.className = "note-status";
  badge.textContent = "VERIFYING IN WASM…";
  card.classList.toggle("is-invalid", tampered);

  try {
    const [verifier, rawBytes] = await Promise.all([
      loadWasmVerifier(WASM_URL),
      fetchProofBytes(currentProofUrl(step)),
    ]);

    runtimeInfo.textContent =
      `fc_wasm_verifier.opt.wasm · ${(verifier.wasmBytes / 1024).toFixed(1)} KB raw · ready (${verifier.instantiateMs.toFixed(1)} ms)`;

    const inputBytes = tampered ? flipByteCopy(rawBytes, step.tamperOffset) : rawBytes;
    const res = step.isFolded
      ? verifier.verifyFoldedBundle(inputBytes)
      : verifier.verifyBundle(inputBytes);

    const opret = currentOpret(step);
    const theorem = currentTheorem(step);
    const kb = (inputBytes.length / 1024).toFixed(1);

    kvBox.innerHTML = `
      <div><span class="kv-label">Proof Bundle: </span>${kb} KB (${step.isFolded ? "FoldedProofBundle" : "ProofBundle"})</div>
      <div><span class="kv-label">32B OP_RETURN:</span> ${tampered ? `<span style="color:var(--err)">${opret} [bundle byte @${step.tamperOffset} flipped]</span>` : opret}</div>
      <div><span class="kv-label">Lean Theorem: </span>${theorem}</div>
    `;

    if (res.ok) {
      badge.className = "note-status ok";
      badge.textContent = `VALID · ${res.ms.toFixed(2)} ms`;
      banner.style.display = "none";
    } else {
      badge.className = "note-status err";
      badge.textContent = `REJECTED · ${res.ms.toFixed(2)} ms`;
      banner.style.display = "block";
      banner.innerHTML = `<b>WASM Verifier Rejected (code ${res.code}):</b> ${step.tamperDesc}`;
    }
  } catch (err) {
    badge.className = "note-status err";
    badge.textContent = "LOAD ERROR";
    banner.style.display = "block";
    banner.textContent = err instanceof Error ? err.message : String(err);
  }
}

function renderAll() {
  renderStaticChrome();
  const step = STEPS[stepIndex];

  // Ledger table
  const ledgerEl = document.getElementById("ledger-table");
  ledgerEl.innerHTML = step.balances
    .map(
      (b) => `
      <div class="ledger-row${b.active ? " active" : ""}">
        <div class="ledger-actor">
          <span class="ledger-dot"></span>
          <div>
            <div>${b.name}</div>
            <div class="ledger-role">${b.role}</div>
          </div>
        </div>
        <div class="ledger-bal">${b.bal} ${b.bal.includes("hops") ? "" : selectedColor.ticker}</div>
      </div>`
    )
    .join("");

  // Note header & copy
  const markColor = tampered ? "#B91C1C" : selectedColor.hex;
  document.getElementById("demo-note-mark").innerHTML = florinMarkSvg({
    size: 30,
    color: markColor,
    style: "solid",
  });
  document.getElementById("demo-note-circuit").textContent = step.circuit.toUpperCase();
  document.getElementById("demo-note-actors").textContent = step.actors;
  document.getElementById("demo-note-amount").textContent =
    step.amount.startsWith("ƒ") ? `${step.amount} (${selectedColor.ticker})` : step.amount;
  document.getElementById("demo-note-mode").textContent = step.mode;
  document.getElementById("demo-note-desc").textContent = currentDesc(step);

  // Policy toggle visibility
  const polRow = document.getElementById("policy-toggle-row");
  if (step.id === "policy") {
    polRow.style.display = "flex";
    const vBtn = document.getElementById("pol-vesting");
    const hBtn = document.getElementById("pol-htlc");
    vBtn.className = `btn btn-sm ${policyKind === "vesting" ? "btn-primary" : "btn-secondary"}`;
    hBtn.className = `btn btn-sm ${policyKind === "htlc" ? "btn-primary" : "btn-secondary"}`;
  } else {
    polRow.style.display = "none";
  }

  // Tamper & next buttons
  const tamperBtn = document.getElementById("demo-tamper-btn");
  tamperBtn.className = tampered ? "btn btn-primary btn-sm" : "btn btn-danger btn-sm";
  tamperBtn.textContent = tampered ? "Restore Valid Proof" : step.tamperLabel;

  const nextBtn = document.getElementById("demo-next-btn");
  nextBtn.textContent = stepIndex < STEPS.length - 1 ? "Next Step →" : "Restart →";

  runLiveVerification();
}

document.getElementById("pol-vesting").addEventListener("click", () => {
  policyKind = "vesting";
  tampered = false;
  renderAll();
});
document.getElementById("pol-htlc").addEventListener("click", () => {
  policyKind = "htlc";
  tampered = false;
  renderAll();
});
document.getElementById("demo-tamper-btn").addEventListener("click", () => {
  tampered = !tampered;
  renderAll();
});
document.getElementById("demo-reverify-btn").addEventListener("click", () => {
  runLiveVerification();
});
document.getElementById("demo-next-btn").addEventListener("click", () => {
  stepIndex = (stepIndex + 1) % STEPS.length;
  tampered = false;
  renderAll();
});

renderAll();
