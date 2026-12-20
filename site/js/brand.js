/**
 * formal_cash Brand System — Encircled Florin / Function (ƒ, U+0192)
 * Primary Black (#111111) + Colored Coins asset tints.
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
 * Polished optical Encircled Florin (ƒ) SVG mark.
 * Supports `style = "solid"` (mint coin badge) or `"outline"` (hairline ring).
 */
export function florinMarkSvg({ size = 24, color = "#111111", style = "solid" } = {}) {
  const isSolid = style === "solid";
  const fg = isSolid ? "#FFFFFF" : color;
  const bg = isSolid ? color : "none";
  const stroke = isSolid ? "none" : color;
  const sw = isSolid ? "0" : "2.2";

  return `<svg width="${size}" height="${size}" viewBox="0 0 48 48" fill="none" aria-hidden="true">
    <circle cx="24" cy="24" r="21" fill="${bg}" stroke="${stroke}" stroke-width="${sw}"/>
    <path d="M31.6 14.2C30.4 11.9 28.2 11.1 25.9 11.7C23.3 12.4 22.1 14.9 21.1 19.8L18.9 30.8C18.1 34.7 16.5 36.7 14.1 36.7C13 36.7 12.1 36.2 11.6 35.4" stroke="${fg}" stroke-width="3.05" stroke-linecap="round"/>
    <path d="M15.4 22.7H29.2" stroke="${fg}" stroke-width="2.85" stroke-linecap="round"/>
  </svg>`;
}

export function applyAssetColor(colorObj) {
  document.documentElement.style.setProperty("--asset-accent", colorObj.hex);
  document.documentElement.style.setProperty("--asset-tint", colorObj.tint);
}
