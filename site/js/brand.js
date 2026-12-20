/**
 * formal_cash Brand System:
 * - Brand mark / seal: Encircled Fourier (ℱ, U+2131) — referencing the Reed-Solomon /
 *   Fourier transform at the core of WHIR STARKs.
 * - Unit notation: Florin (ƒ, U+0192) — native currency prefix for numbers & tickers (ƒ 1,000,000, ƒUSD).
 * - Palette: Primary Black (#111111) + Colored Coins asset tints.
 */

export const ASSET_COLORS = [
  { id: "ink", name: "Primary Black", hex: "#111111", tint: "#F6F5F2", ticker: "ƒUSD" },
  { id: "cobalt", name: "Cobalt Note", hex: "#1D4ED8", tint: "#EFF6FF", ticker: "ƒEUR" },
  { id: "forest", name: "Treasury Green", hex: "#15803D", tint: "#F0FDF4", ticker: "ƒTBILL" },
  { id: "ochre", name: "Zcash Ochre", hex: "#B45309", tint: "#FFFBEB", ticker: "ƒGOLD" },
  { id: "vermilion", name: "Vermilion", hex: "#B91C1C", tint: "#FEF2F2", ticker: "ƒBOND" },
  { id: "plum", name: "Plum Equity", hex: "#6D28D9", tint: "#F5F3FF", ticker: "ƒEQTY" },
];

/**
 * Polished optical Encircled Fourier (ℱ) SVG mark.
 * Supports `style = "solid"` (mint coin badge) or `"outline"` (hairline ring).
 */
export function fourierMarkSvg({ size = 24, color = "#111111", style = "solid" } = {}) {
  const isSolid = style === "solid";
  const fg = isSolid ? "#FFFFFF" : color;
  const bg = isSolid ? color : "none";
  const stroke = isSolid ? "none" : color;
  const sw = isSolid ? "0" : "2.3";

  return `<svg width="${size}" height="${size}" viewBox="0 0 48 48" fill="none" aria-hidden="true">
    <circle cx="24" cy="24" r="21" fill="${bg}" stroke="${stroke}" stroke-width="${sw}"/>
    <path d="M13.8 16.4C16.2 13.4 20.8 12.4 25.8 13.3C30.2 14.1 33 13.5 34.8 11.7" stroke="${fg}" stroke-width="2.85" stroke-linecap="round"/>
    <path d="M24.2 13.6L19.4 33.8C18.6 36.7 16.6 37.7 13.8 36.6" stroke="${fg}" stroke-width="2.85" stroke-linecap="round"/>
    <path d="M17.2 24.4H29.8" stroke="${fg}" stroke-width="2.65" stroke-linecap="round"/>
  </svg>`;
}

// Alias preserved for any existing callers
export const florinMarkSvg = fourierMarkSvg;

export function applyAssetColor(colorObj) {
  document.documentElement.style.setProperty("--asset-accent", colorObj.hex);
  document.documentElement.style.setProperty("--asset-tint", colorObj.tint);
}
