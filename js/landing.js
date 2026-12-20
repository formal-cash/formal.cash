import { ASSET_COLORS, applyAssetColor, florinMarkSvg } from "./brand.js?v=2";
import { fetchProofBytes, loadWasmVerifier } from "./wasm-verifier.js";

const WASM_URL = "./assets/wasm/fc_wasm_verifier.opt.wasm";
const MINT_PROOF_URL = "./assets/proofs/mint.bin";

let selectedColor = ASSET_COLORS[0];

function renderHeroNote() {
  applyAssetColor(selectedColor);
  const markEl = document.getElementById("hero-note-mark");
  const seriesEl = document.getElementById("hero-note-series");
  const colorNameEl = document.getElementById("hero-color-name");
  const swatchesEl = document.getElementById("hero-swatches");

  markEl.innerHTML = florinMarkSvg({ size: 32, color: selectedColor.hex, style: "solid" });
  seriesEl.textContent = `${selectedColor.ticker} · SERIES 01`;
  colorNameEl.textContent = selectedColor.name;

  swatchesEl.innerHTML = "";
  for (const col of ASSET_COLORS) {
    const btn = document.createElement("button");
    btn.type = "button";
    btn.className = `swatch-btn${col.id === selectedColor.id ? " active" : ""}`;
    btn.style.background = col.hex;
    btn.title = `${col.name} (${col.ticker})`;
    btn.setAttribute("aria-label", `Preview ${col.name}`);
    btn.addEventListener("click", () => {
      selectedColor = col;
      renderHeroNote();
    });
    swatchesEl.appendChild(btn);
  }
}

async function handleVerifyClick() {
  const btn = document.getElementById("hero-verify-btn");
  const status = document.getElementById("hero-verify-status");

  btn.disabled = true;
  btn.textContent = "Verifying…";
  status.className = "note-status";
  status.textContent = "Loading fc_wasm_verifier.opt.wasm…";

  try {
    const [verifier, proofBytes] = await Promise.all([
      loadWasmVerifier(WASM_URL),
      fetchProofBytes(MINT_PROOF_URL),
    ]);
    const res = verifier.verifyBundle(proofBytes);
    if (res.ok) {
      status.className = "note-status ok";
      status.textContent = `Valid 120-bit WHIR proof · ${res.ms.toFixed(2)} ms (WASM)`;
      btn.className = "btn btn-ok btn-sm";
      btn.textContent = "Verified Authentic";
    } else {
      status.className = "note-status err";
      status.textContent = `Rejected (code ${res.code})`;
      btn.className = "btn btn-danger btn-sm";
      btn.textContent = "Verification Failed";
    }
  } catch (err) {
    status.className = "note-status err";
    status.textContent = err instanceof Error ? err.message : String(err);
    btn.className = "btn btn-secondary btn-sm";
    btn.textContent = "Retry Verify";
  } finally {
    btn.disabled = false;
  }
}

renderHeroNote();
document.getElementById("hero-verify-btn").addEventListener("click", handleVerifyClick);

// 3-Step Animated Strip ("01 Seal -> 02 Hand Off -> 03 Verify")
const flowSteps = Array.from(document.querySelectorAll("#flow-strip .flow-step"));
let activeFlowStep = 0;
let flowPaused = false;

function setFlowStep(idx) {
  activeFlowStep = idx;
  flowSteps.forEach((el, i) => el.classList.toggle("active", i === idx));
}

flowSteps.forEach((el, i) => {
  el.addEventListener("click", () => {
    flowPaused = true;
    setFlowStep(i);
  });
  el.addEventListener("mouseenter", () => {
    flowPaused = true;
    setFlowStep(i);
  });
  el.addEventListener("mouseleave", () => {
    flowPaused = false;
  });
});

if (flowSteps.length > 0) {
  setInterval(() => {
    if (!flowPaused) {
      setFlowStep((activeFlowStep + 1) % flowSteps.length);
    }
  }, 3200);
}
