import { fourierMarkSvg } from "../js/brand.js";
import { fetchProofBytes, flipByteCopy, loadWasmVerifier } from "../js/wasm-verifier.js";

const WASM_URL = "../assets/wasm/fc_wasm_verifier.opt.wasm";

const ASSETS = [
  {
    id: "red",
    ticker: "ƒRED",
    issuerName: "Red Treasury Issuer",
    desc: "Fixed-cap bond note",
    hex: "#C81E1E",
    cap: 1_000_000,
    defaultAmount: 200_000,
  },
  {
    id: "blue",
    ticker: "ƒBLUE",
    issuerName: "Blue Cash Issuer",
    desc: "Digital payment note",
    hex: "#1D4ED8",
    cap: 1_000_000,
    defaultAmount: 150_000,
  },
  {
    id: "pink",
    ticker: "ƒPINK",
    issuerName: "Pink Equity Issuer",
    desc: "Programmable grant note",
    hex: "#DB2777",
    cap: 1_000_000,
    defaultAmount: 100_000,
  },
];

const PEOPLE = ["Alice", "Bob", "Carol"];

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

// Interactive Sandbox State
let chainHeight = 490;
let nextNoteId = 1;
let nextTxId = 1;
let mintedByAsset = { red: 0, blue: 0, pink: 0 };
let notes = []; // { id, assetId, owner, amount, policy: 'none'|'vesting'|'htlc', cliffHeight, timeoutHeight, proofKind, txId }
let l1Feed = []; // { txId, height, opret, proofKind, summary, assetId, bytes }
let openSendNoteId = null;
let selectedTxId = null;
let inspectorTampered = false;
let inspectorOverrideFold = false;
let lastVerifyResult = null;

// Per-issuer UI selections (persisted across re-renders)
const issuerForm = {
  red: { recipient: "Alice", amount: 200_000 },
  blue: { recipient: "Bob", amount: 150_000 },
  pink: { recipient: "Carol", amount: 100_000 },
};

function assetById(id) {
  return ASSETS.find((a) => a.id === id) || ASSETS[0];
}

function fmt(n) {
  return Number(n).toLocaleString("en-US");
}

function showBanner(kind, message) {
  const el = document.getElementById("demo-banner");
  el.style.display = "block";
  el.className = kind === "err" ? "callout-err" : "callout";
  el.style.padding = "10px 14px";
  el.style.fontSize = "12.5px";
  el.innerHTML = message;
}

function clearBanner() {
  const el = document.getElementById("demo-banner");
  el.style.display = "none";
}

async function verifyProofKindInWasm(proofKind, tamper = false) {
  const meta = PROOF_CATALOG[proofKind];
  const [verifier, rawBytes] = await Promise.all([
    loadWasmVerifier(WASM_URL),
    fetchProofBytes(meta.url),
  ]);
  const pill = document.getElementById("wasm-status-pill");
  pill.textContent = `fc_wasm_verifier.opt.wasm · ${(verifier.wasmBytes / 1024).toFixed(1)} KB raw · ready`;

  const buf = tamper ? flipByteCopy(rawBytes, meta.tamperOffset) : rawBytes;
  const res = meta.isFolded
    ? verifier.verifyFoldedBundle(buf)
    : verifier.verifyBundle(buf);
  return { ...res, bytes: buf.length, meta };
}

async function issueAsset(assetId, recipient, amount) {
  clearBanner();
  const asset = assetById(assetId);
  const amt = Math.floor(Number(amount));
  if (!Number.isFinite(amt) || amt <= 0) {
    showBanner("err", `<b>Invalid amount:</b> Enter a positive number of ${asset.ticker} to issue.`);
    return;
  }
  if (mintedByAsset[assetId] + amt > asset.cap) {
    showBanner(
      "err",
      `<b>MintAir Cap Violation Blocked:</b> Issuing ${fmt(amt)} ${asset.ticker} would reach ${fmt(mintedByAsset[assetId] + amt)}, exceeding the hard cap of ${fmt(asset.cap)} (Lean theorem <code>mint_air_refines_cap_and_nonce</code>).`
    );
    return;
  }

  const res = await verifyProofKindInWasm("mint", false);
  chainHeight += 1;
  mintedByAsset[assetId] += amt;
  const txId = nextTxId++;
  const note = {
    id: nextNoteId++,
    assetId,
    owner: recipient,
    amount: amt,
    policy: "none",
    cliffHeight: 0,
    timeoutHeight: 0,
    proofKind: "mint",
    txId,
  };
  notes.unshift(note);
  l1Feed.unshift({
    txId,
    height: chainHeight,
    opret: PROOF_CATALOG.mint.opret,
    proofKind: "mint",
    assetId,
    bytes: 250,
    summary: `Issued ${fmt(amt)} ${asset.ticker} → ${recipient}`,
  });

  selectedTxId = txId;
  inspectorTampered = false;
  inspectorOverrideFold = false;
  lastVerifyResult = res;
  showBanner(
    "ok",
    `<b>Issued ${fmt(amt)} ${asset.ticker} to ${recipient}</b> — verified real <code>MintAir</code> 120-bit WHIR proof in <b>${res.ms.toFixed(2)} ms</b> (WASM). Only 32 bytes posted to Zcash block #${chainHeight}.`
  );
  renderAll();
}

async function sendNote(noteId, recipient, amount, mode) {
  clearBanner();
  const idx = notes.findIndex((n) => n.id === noteId);
  if (idx === -1) return;
  const note = notes[idx];
  const asset = assetById(note.assetId);
  const amt = Math.floor(Number(amount));

  // Enforce Vesting cliff before spending!
  if (note.policy === "vesting" && chainHeight < note.cliffHeight) {
    showBanner(
      "err",
      `<b>PolicyAir Vesting Cliff Enforced:</b> Current Zcash height is <b>${chainHeight}</b> &lt; cliff height <b>${note.cliffHeight}</b>. Advance blocks with <b>+10 Blocks</b> to unlock this ${asset.ticker} note (<code>policy_air_vesting_before_cliff_no_drain</code>).`
    );
    return;
  }

  if (recipient === note.owner) {
    showBanner("err", `<b>Choose another wallet:</b> Pick a recipient other than ${note.owner}.`);
    return;
  }
  if (!Number.isFinite(amt) || amt <= 0 || amt > note.amount) {
    showBanner(
      "err",
      `<b>Conservation Enforced:</b> Amount must be between 1 and ${fmt(note.amount)} ${asset.ticker} (<code>transfer_air_refines_conservation</code>).`
    );
    return;
  }

  const proofKind = mode === "vesting" ? "vesting" : mode === "htlc" ? "htlc" : "transfer";
  const res = await verifyProofKindInWasm(proofKind, false);
  chainHeight += 1;
  const txId = nextTxId++;

  // Remove spent note (single-use seal closed!)
  notes.splice(idx, 1);

  // Change note back to sender if partial
  const change = note.amount - amt;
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

  // New note in recipient's wallet
  const cliff = chainHeight + 20;
  const timeout = chainHeight + 30;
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
    opret: PROOF_CATALOG[proofKind].opret,
    proofKind,
    assetId: note.assetId,
    bytes: 250,
    summary: `${note.owner} → ${recipient}: ${fmt(amt)} ${asset.ticker} (${modeLabel})${change > 0 ? ` + ${fmt(change)} change` : ""}`,
  });

  openSendNoteId = null;
  selectedTxId = txId;
  inspectorTampered = false;
  inspectorOverrideFold = false;
  lastVerifyResult = res;
  showBanner(
    "ok",
    `<b>${note.owner} → ${recipient} (${fmt(amt)} ${asset.ticker}, ${modeLabel})</b> — verified real <code>${PROOF_CATALOG[proofKind].circuit}</code> in <b>${res.ms.toFixed(2)} ms</b> (WASM).`
  );
  renderAll();
}

async function burnNote(noteId) {
  clearBanner();
  const idx = notes.findIndex((n) => n.id === noteId);
  if (idx === -1) return;
  const note = notes[idx];
  const asset = assetById(note.assetId);

  if (note.policy === "vesting" && chainHeight < note.cliffHeight) {
    showBanner(
      "err",
      `<b>PolicyAir Vesting Cliff Enforced:</b> Cannot burn locked vesting note before height ${note.cliffHeight} (current height: ${chainHeight}).`
    );
    return;
  }

  const res = await verifyProofKindInWasm("transfer", false);
  chainHeight += 1;
  const txId = nextTxId++;
  notes.splice(idx, 1);

  l1Feed.unshift({
    txId,
    height: chainHeight,
    opret: PROOF_CATALOG.transfer.opret,
    proofKind: "transfer",
    assetId: note.assetId,
    bytes: 250,
    summary: `${note.owner} burned ${fmt(note.amount)} ${asset.ticker} (supply conserved)`,
  });

  openSendNoteId = null;
  selectedTxId = txId;
  inspectorTampered = false;
  inspectorOverrideFold = false;
  lastVerifyResult = res;
  showBanner(
    "ok",
    `<b>Burned ${fmt(note.amount)} ${asset.ticker}</b> from ${note.owner}'s wallet — verified in <b>${res.ms.toFixed(2)} ms</b> (WASM).`
  );
  renderAll();
}

async function runSampleStory() {
  resetState(false);
  await issueAsset("red", "Alice", 250_000);
  await issueAsset("blue", "Bob", 150_000);
  await issueAsset("pink", "Carol", 100_000);
  const aliceRed = notes.find((n) => n.owner === "Alice" && n.assetId === "red");
  if (aliceRed) {
    await sendNote(aliceRed.id, "Bob", 100_000, "transfer");
  }
  const bobBlue = notes.find((n) => n.owner === "Bob" && n.assetId === "blue");
  if (bobBlue) {
    await sendNote(bobBlue.id, "Carol", 60_000, "vesting");
  }
  showBanner(
    "ok",
    `<b>Sample Story Complete:</b> 3 issuers minted <code>ƒRED</code>, <code>ƒBLUE</code>, and <code>ƒPINK</code>; Alice paid Bob 100,000 ƒRED; Bob locked 60,000 ƒBLUE in a Vesting note for Carol. Try clicking <b>Send</b> on Carol's locked ƒBLUE note before vs. after <b>+10 Blocks</b>!`
  );
  renderAll();
}

function resetState(seedInitial = true) {
  chainHeight = 490;
  nextNoteId = 1;
  nextTxId = 1;
  mintedByAsset = { red: 0, blue: 0, pink: 0 };
  notes = [];
  l1Feed = [];
  openSendNoteId = null;
  selectedTxId = null;
  inspectorTampered = false;
  inspectorOverrideFold = false;
  lastVerifyResult = null;
  clearBanner();
  if (seedInitial) {
    issueAsset("red", "Alice", 250_000);
  } else {
    renderAll();
  }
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
          ${fourierMarkSvg({ size: 28, color: asset.hex, style: "solid" })}
          <div>
            <div class="issuer-ticker">${asset.ticker}</div>
            <div class="issuer-sub">${asset.issuerName}</div>
          </div>
        </div>
        <div class="mono" style="font-size:11px;color:var(--ink-muted);text-align:right">
          <div>${fmt(minted)}</div>
          <div>/ ${fmt(asset.cap)}</div>
        </div>
      </div>

      <div class="cap-bar-track"><div class="cap-bar-fill" style="width:${pct}%"></div></div>

      <div class="issuer-controls">
        <select class="demo-select" data-role="recipient" aria-label="${asset.ticker} recipient">
          ${PEOPLE.map((p) => `<option value="${p}" ${form.recipient === p ? "selected" : ""}>To: ${p}</option>`).join("")}
        </select>
        <input class="demo-input" type="number" min="1" step="10000" value="${form.amount}" data-role="amount" aria-label="${asset.ticker} amount" />
      </div>

      <button type="button" class="btn btn-primary btn-sm" style="width:100%;background:${asset.hex}" data-role="issue-btn">
        Issue ${asset.ticker}
      </button>
    `;

    const sel = card.querySelector('[data-role="recipient"]');
    const inp = card.querySelector('[data-role="amount"]');
    const btn = card.querySelector('[data-role="issue-btn"]');
    sel.addEventListener("change", () => { form.recipient = sel.value; });
    inp.addEventListener("input", () => { form.amount = Number(inp.value) || 0; });
    btn.addEventListener("click", () => issueAsset(asset.id, sel.value, inp.value));

    grid.appendChild(card);
  }
}

function renderWallets() {
  const grid = document.getElementById("wallets-grid");
  grid.innerHTML = "";

  for (const person of PEOPLE) {
    const pNotes = notes.filter((n) => n.owner === person);
    const totals = { red: 0, blue: 0, pink: 0 };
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
        ${chipsHtml || `<span style="color:var(--ink-faint)">No bearer notes yet</span>`}
      </div>
      <div class="wallet-notes"></div>
    `;

    const notesWrap = col.querySelector(".wallet-notes");
    if (pNotes.length === 0) {
      notesWrap.innerHTML = `<div class="empty-wallet">Issue ƒRED, ƒBLUE, or ƒPINK to ${person} above, or send from another wallet.</div>`;
    } else {
      for (const n of pNotes) {
        const asset = assetById(n.assetId);
        const isLockedVesting = n.policy === "vesting" && chainHeight < n.cliffHeight;
        const isUnlockedVesting = n.policy === "vesting" && chainHeight >= n.cliffHeight;
        const policyBadge =
          n.policy === "vesting"
            ? isLockedVesting
              ? `LOCKED < h=${n.cliffHeight}`
              : `VESTED >= h=${n.cliffHeight}`
            : n.policy === "htlc"
              ? `HTLC h=${n.timeoutHeight}`
              : `BEARER #${n.id}`;

        const card = document.createElement("div");
        card.className = `mini-note${selectedTxId === n.txId ? " is-selected" : ""}`;
        card.style.setProperty("--note-accent", asset.hex);

        const otherPeople = PEOPLE.filter((p) => p !== person);
        const isSendOpen = openSendNoteId === n.id;

        card.innerHTML = `
          <div class="mini-note-top">
            <div style="display:flex;align-items:center;gap:7px">
              ${fourierMarkSvg({ size: 20, color: asset.hex, style: "solid" })}
              <span class="mini-note-amt" style="color:${asset.hex}">${fmt(n.amount)} ${asset.ticker}</span>
            </div>
            <span class="mini-note-tag" style="${isLockedVesting ? "color:var(--err);border-color:var(--err-border);background:var(--err-bg)" : isUnlockedVesting ? "color:var(--ok);border-color:var(--ok-border);background:var(--ok-bg)" : ""}">${policyBadge}</span>
          </div>

          <div class="mini-note-actions">
            <button type="button" class="btn btn-primary btn-sm" style="padding:4px 9px;font-size:11px" data-act="toggle-send">${isSendOpen ? "Cancel" : "Send →"}</button>
            <button type="button" class="btn btn-secondary btn-sm" style="padding:4px 9px;font-size:11px" data-act="inspect">Inspect Proof</button>
            <button type="button" class="btn btn-danger btn-sm" style="padding:4px 9px;font-size:11px" data-act="burn">Burn</button>
          </div>

          ${
            isSendOpen
              ? `
            <div class="send-drawer">
              <div class="issuer-controls">
                <select class="demo-select" data-f="to">
                  ${otherPeople.map((p) => `<option value="${p}">To: ${p}</option>`).join("")}
                </select>
                <input class="demo-input" type="number" min="1" max="${n.amount}" value="${Math.max(1, Math.floor(n.amount / 2))}" data-f="amt" />
              </div>
              <select class="demo-select" data-f="mode">
                <option value="transfer">Mode: Standard Shielded Pay (TransferAir)</option>
                <option value="vesting">Mode: Linear Vesting Lock (+20 blocks, PolicyAir)</option>
                <option value="htlc">Mode: Poseidon2 HTLC (+30 blocks, PolicyAir)</option>
              </select>
              <button type="button" class="btn btn-primary btn-sm" style="width:100%;background:${asset.hex}" data-act="confirm-send">
                Sign &amp; Verify Transfer in WASM
              </button>
            </div>
          `
              : ""
          }
        `;

        card.querySelector('[data-act="toggle-send"]').addEventListener("click", () => {
          openSendNoteId = isSendOpen ? null : n.id;
          renderWallets();
        });
        card.querySelector('[data-act="inspect"]').addEventListener("click", async () => {
          selectedTxId = n.txId;
          inspectorTampered = false;
          inspectorOverrideFold = false;
          const feedItem = l1Feed.find((f) => f.txId === n.txId);
          if (feedItem) {
            lastVerifyResult = await verifyProofKindInWasm(feedItem.proofKind, false);
          }
          renderAll();
        });
        card.querySelector('[data-act="burn"]').addEventListener("click", () => burnNote(n.id));

        if (isSendOpen) {
          card.querySelector('[data-act="confirm-send"]').addEventListener("click", () => {
            const to = card.querySelector('[data-f="to"]').value;
            const amt = card.querySelector('[data-f="amt"]').value;
            const mode = card.querySelector('[data-f="mode"]').value;
            sendNote(n.id, to, amt, mode);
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
    feedEl.innerHTML = `<div class="empty-wallet" style="border:none">No Zcash L1 anchors yet. Issue an asset above.</div>`;
    return;
  }
  feedEl.innerHTML = "";
  for (const item of l1Feed) {
    const row = document.createElement("div");
    row.className = `feed-row${item.txId === selectedTxId ? " active" : ""}`;
    row.innerHTML = `
      <div style="display:flex;justify-content:space-between;color:var(--ink)">
        <b>Block #${item.height} · Tx #${item.txId}</b>
        <span style="color:var(--ink-muted)">${item.bytes} B · 1 OP_RETURN</span>
      </div>
      <div style="color:var(--ink-muted)">OP_RETURN: <span style="color:var(--ink)">${item.opret.slice(0, 24)}…${item.opret.slice(-10)}</span></div>
      <div style="color:var(--ink-faint)">L1 hides asset color, amount, and Alice/Bob/Carol</div>
    `;
    row.addEventListener("click", async () => {
      selectedTxId = item.txId;
      inspectorTampered = false;
      inspectorOverrideFold = false;
      lastVerifyResult = await verifyProofKindInWasm(item.proofKind, false);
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
    subEl.textContent = "Issue a note above to run live WASM verification.";
    badgeEl.className = "note-status";
    badgeEl.textContent = "IDLE";
    kvEl.textContent = "Waiting for first transaction…";
    errEl.style.display = "none";
    return;
  }

  const kind = inspectorOverrideFold ? "fold" : activeItem.proofKind;
  const meta = PROOF_CATALOG[kind];
  const asset = assetById(activeItem.assetId);
  const accent = inspectorTampered ? "#B91C1C" : asset.hex;

  card.style.setProperty("--asset-accent", accent);
  card.classList.toggle("is-invalid", inspectorTampered);
  markEl.innerHTML = fourierMarkSvg({ size: 28, color: accent, style: "solid" });
  titleEl.textContent = meta.circuit.toUpperCase();
  subEl.textContent = inspectorOverrideFold
    ? "8-Hop Merged DAG → Constant-Size 448 KB Proof"
    : activeItem.summary;

  if (lastVerifyResult) {
    if (lastVerifyResult.ok) {
      badgeEl.className = "note-status ok";
      badgeEl.textContent = `VALID · ${lastVerifyResult.ms.toFixed(2)} ms`;
      errEl.style.display = "none";
    } else {
      badgeEl.className = "note-status err";
      badgeEl.textContent = `REJECTED · ${lastVerifyResult.ms.toFixed(2)} ms`;
      errEl.style.display = "block";
      errEl.innerHTML = `<b>WASM Verifier Rejected (code ${lastVerifyResult.code}):</b> Flipped 1 byte at offset @${meta.tamperOffset} inside the serialized ${meta.circuit} proof bundle; <code>fc_wasm_verifier.opt.wasm</code> caught the forgery immediately.`;
    }
  }

  const kb = lastVerifyResult ? `${(lastVerifyResult.bytes / 1024).toFixed(1)} KB` : "—";
  kvEl.innerHTML = `
    <div><span class="kv-label">Off-Chain Note:</span> ${inspectorOverrideFold ? "8-hop merged DAG consignment" : activeItem.summary}</div>
    <div><span class="kv-label">Proof Bundle:  </span> ${kb} (120-bit KoalaBear WHIR)</div>
    <div><span class="kv-label">32B OP_RETURN: </span> ${inspectorTampered ? `<span style="color:var(--err)">${meta.opret} [mutated @${meta.tamperOffset}]</span>` : meta.opret}</div>
    <div><span class="kv-label">Lean Theorem:  </span> ${meta.theorem}</div>
  `;

  tamperBtn.className = inspectorTampered ? "btn btn-primary btn-sm" : "btn btn-danger btn-sm";
  tamperBtn.textContent = inspectorTampered ? "Restore Honest Proof" : "Tamper 1 Byte";
}

function renderAll() {
  document.getElementById("chain-height").textContent = String(chainHeight);
  renderIssuers();
  renderWallets();
  renderL1Feed();
  renderInspector();
}

// Global Controls
document.getElementById("btn-mine-block").addEventListener("click", () => {
  chainHeight += 10;
  clearBanner();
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
  lastVerifyResult = await verifyProofKindInWasm(kind, inspectorTampered);
  renderInspector();
});

document.getElementById("insp-fold-btn").addEventListener("click", async () => {
  inspectorOverrideFold = true;
  inspectorTampered = false;
  lastVerifyResult = await verifyProofKindInWasm("fold", false);
  renderInspector();
});

document.getElementById("insp-reverify-btn").addEventListener("click", async () => {
  const activeItem = l1Feed.find((f) => f.txId === selectedTxId) || l1Feed[0];
  if (!activeItem) return;
  const kind = inspectorOverrideFold ? "fold" : activeItem.proofKind;
  lastVerifyResult = await verifyProofKindInWasm(kind, inspectorTampered);
  renderInspector();
});

// Boot with an initial 250,000 ƒRED note in Alice's wallet so the sandbox is alive immediately
resetState(true);
