"""Generate editorial-grade publication figures (PDF + 300-DPI PNG) and GitHub hero banner
for 'Power-Saving Exceptional Sets for Forced-Three Chen Prime Pairs under GRH'.

Aesthetic standard: AMS / Nature / Quanta Magazine editorial typography
- STIX mathematical fontset paired with clean serif/sans hierarchy
- Despined plots, hairline grids, restrained Oxford-editorial palette
- True cumulative waterfall with magnified inset loupe for the 0.00125 Chen margin
"""
from pathlib import Path
import math
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Polygon, Rectangle, Circle
from matplotlib.lines import Line2D
from mpl_toolkits.axes_grid1.inset_locator import inset_axes, mark_inset

FIG_DIR = Path(__file__).resolve().parent
REPO_DIR = FIG_DIR.parent.parent
ASSETS_DIR = REPO_DIR / "assets"
ASSETS_DIR.mkdir(parents=True, exist_ok=True)

# Editorial publication rcParams (STIX math + clean sans/serif)
mpl.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Segoe UI", "Noto Sans", "DejaVu Sans", "Arial"],
    "mathtext.fontset": "stix",
    "axes.edgecolor": "#94A3B8",
    "axes.linewidth": 0.75,
    "axes.titlesize": 10.5,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.0,
    "axes.labelcolor": "#1E293B",
    "xtick.color": "#475569",
    "ytick.color": "#475569",
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "xtick.major.width": 0.7,
    "ytick.major.width": 0.7,
    "xtick.major.size": 3.5,
    "ytick.major.size": 3.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "figure.facecolor": "white",
    "axes.facecolor": "white",
})

# Restrained Swiss / Oxford Editorial Palette
INK       = "#0F172A"
NAVY      = "#1B3A5C"
SLATE     = "#4A6FA5"
TEAL      = "#1B6B63"
CRIMSON   = "#A6323B"
AMBER     = "#B8731E"
MUTED     = "#64748B"
GRID_COL  = "#E2E8F0"
CARD_BG   = "#FFFFFF"
SOFT_BG   = "#F8FAFC"
SHADOW    = "#E2E8F0"


def despine(ax, left=False, bottom=False):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    if left:
        ax.spines["left"].set_visible(False)
    if bottom:
        ax.spines["bottom"].set_visible(False)


def save_both(fig, stem: str):
    fig.savefig(FIG_DIR / f"{stem}.pdf", bbox_inches="tight", pad_inches=0.08, facecolor="white")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300, bbox_inches="tight", pad_inches=0.08, facecolor="white")
    plt.close(fig)


# =============================================================================
# GitHub Hero Banner (assets/hero_banner.png)
# =============================================================================
def make_hero_banner():
    fig, ax = plt.subplots(figsize=(12.0, 3.6))
    ax.set_xlim(0, 12.0)
    ax.set_ylim(0, 3.6)
    ax.axis("off")
    fig.patch.set_facecolor("#0C192C")
    ax.set_facecolor("#0C192C")

    # Subtle horizontal depth gradient via image mesh
    grad = np.linspace(0, 1, 256).reshape(1, -1)
    grad_rgb = np.zeros((2, 256, 3))
    c0 = np.array([11, 24, 43]) / 255.0   # #0B182B
    c1 = np.array([22, 46, 77]) / 255.0   # #162E4D
    for k in range(3):
        grad_rgb[:, :, k] = c0[k] * (1 - grad) + c1[k] * grad
    ax.imshow(grad_rgb, extent=[0, 12.0, 0, 3.6], aspect="auto", zorder=0)

    # Subtle geometric circle-method arcs on the right background
    theta = np.linspace(-0.4, 2.2, 300)
    cx, cy = 10.65, 1.55
    for r, alp, lw, col in [
        (1.15, 0.16, 1.0, "#60A5FA"),
        (1.65, 0.13, 0.9, "#38BDF8"),
        (2.15, 0.10, 0.8, "#5EEAD4"),
        (2.65, 0.08, 0.7, "#94A3B8"),
    ]:
        ax.plot(cx + r * np.cos(theta), cy + r * np.sin(theta), color=col, alpha=alp, lw=lw, zorder=1)
    # Subtle prime-arc ticks along one circle
    for ang in np.linspace(0.15, 2.0, 14):
        ax.plot([cx + 1.58 * np.cos(ang), cx + 1.72 * np.cos(ang)],
                [cy + 1.58 * np.sin(ang), cy + 1.72 * np.sin(ang)],
                color="#5EEAD4", alpha=0.22, lw=1.0, zorder=1)

    # Crisp left gold/teal vertical accent bar
    ax.add_patch(Rectangle((0.55, 0.55), 0.06, 2.50, facecolor="#2DD4BF", edgecolor="none", zorder=2))

    # Kicker
    ax.text(0.85, 2.95, "ANALYTIC NUMBER THEORY   ·   LEAN 4.36 FORMALIZATION",
            fontsize=8.6, fontweight="bold", color="#5EEAD4", va="center", ha="left", zorder=3)

    # Main Title (serif for high-journal dignity)
    ax.text(0.85, 2.38, "Power-Saving Exceptional Sets for",
            fontsize=19.5, fontweight="bold", fontfamily="serif", color="#F8FAFC", va="center", ha="left", zorder=3)
    ax.text(0.85, 1.88, "Forced-Three Chen Prime Pairs under GRH",
            fontsize=19.5, fontweight="bold", fontfamily="serif", color="#E2E8F0", va="center", ha="left", zorder=3)

    # Translucent theorem formula pill
    pill = FancyBboxPatch(
        (0.85, 0.94), 7.35, 0.56,
        boxstyle="round,pad=0.04,rounding_size=0.08",
        facecolor=(1.0, 1.0, 1.0, 0.07), edgecolor=(94/255, 234/255, 212/255, 0.35),
        linewidth=0.9, zorder=3
    )
    ax.add_patch(pill)
    ax.text(
        1.08, 1.22,
        r"$\#\left\{\, n \in [4, X] \cap 2\mathbb{Z} : n \notin \mathcal{C}^* + \mathcal{C}^* \,\right\} \;\leq\; C\, X^{\,1 - 10^{-4}}$",
        fontsize=12.2, color="#F8FAFC", va="center", ha="left", zorder=4
    )
    ax.text(
        7.95, 1.22,
        r"all $9$ even classes mod $18$",
        fontsize=8.6, color="#94A3B8", va="center", ha="right", style="italic", zorder=4
    )

    # Bottom metadata strip
    ax.text(
        0.85, 0.52,
        "Author: dreamfarer   |   18 Lean Modules   |   0 sorry   |   4,928 Kernel Constants   |   Conditional on GRH",
        fontsize=8.3, color="#CBD5E1", va="center", ha="left", zorder=3
    )

    fig.savefig(ASSETS_DIR / "hero_banner.png", dpi=240, bbox_inches="tight", pad_inches=0.0, facecolor="#0C192C")
    plt.close(fig)


# =============================================================================
# Figure 1: Distill / Editorial Modular Proof Architecture DAG
# =============================================================================
def make_fig1():
    fig, ax = plt.subplots(figsize=(11.6, 6.2))
    ax.set_xlim(0, 11.6)
    ax.set_ylim(0, 6.2)
    ax.axis("off")

    def card(x, y, w, h, tag, title, items, accent, bg="#FFFFFF", footer=None):
        # Soft drop shadow
        ax.add_patch(FancyBboxPatch(
            (x + 0.045, y - 0.045), w, h,
            boxstyle="round,pad=0.02,rounding_size=0.09",
            facecolor="#E2E8F0", edgecolor="none", alpha=0.75, zorder=1
        ))
        # Main card surface
        ax.add_patch(FancyBboxPatch(
            (x, y), w, h,
            boxstyle="round,pad=0.02,rounding_size=0.09",
            facecolor=bg, edgecolor="#CBD5E1", linewidth=0.85, zorder=2
        ))
        # Crisp left accent strip
        ax.add_patch(FancyBboxPatch(
            (x, y + 0.04), 0.075, h - 0.08,
            boxstyle="round,pad=0.0,rounding_size=0.03",
            facecolor=accent, edgecolor="none", zorder=3
        ))
        # Pill tag
        tw = max(0.92, len(tag) * 0.085 + 0.18)
        ax.add_patch(FancyBboxPatch(
            (x + 0.20, y + h - 0.34), tw, 0.22,
            boxstyle="round,pad=0.02,rounding_size=0.05",
            facecolor=accent, edgecolor="none", alpha=0.13, zorder=3
        ))
        ax.text(x + 0.20 + tw / 2, y + h - 0.23, tag,
                fontsize=7.0, fontweight="bold", color=accent, va="center", ha="center", zorder=4)

        # Title
        ax.text(x + 0.20, y + h - 0.56, title,
                fontsize=9.4, fontweight="bold", fontfamily="serif", color=INK, va="center", ha="left", zorder=4)

        # Hairline divider under title
        ax.plot([x + 0.20, x + w - 0.18], [y + h - 0.71, y + h - 0.71],
                color="#E2E8F0", lw=0.75, zorder=3)

        # Body items
        cy = y + h - 0.90
        for item in items:
            ax.text(x + 0.22, cy, item, fontsize=8.0, color="#334155", va="center", ha="left", zorder=4)
            cy -= 0.255

        # Optional subtle footer strip
        if footer:
            ax.text(x + 0.20, y + 0.16, footer, fontsize=7.2, color=MUTED, va="center", ha="left", zorder=4)

    def connector(x1, y1, x2, y2, color=SLATE, rad=0.0, label=None, lx=None, ly=None):
        ax.add_patch(FancyArrowPatch(
            (x1, y1), (x2, y2),
            connectionstyle=f"arc3,rad={rad}",
            arrowstyle="-|>,head_length=5.2,head_width=3.0",
            linewidth=1.25, color=color, alpha=0.85, zorder=2
        ))
        if label:
            tx = (x1 + x2) / 2 if lx is None else lx
            ty = (y1 + y2) / 2 if ly is None else ly
            ax.text(tx, ty, label, fontsize=7.2, fontweight="bold", color=color,
                    ha="center", va="center", zorder=5,
                    bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=color, lw=0.65, alpha=0.96))

    # Top foundation bar
    ax.add_patch(FancyBboxPatch(
        (0.245, 5.135), 11.12, 0.86,
        boxstyle="round,pad=0.02,rounding_size=0.09",
        facecolor="#E2E8F0", edgecolor="none", alpha=0.7, zorder=1
    ))
    ax.add_patch(FancyBboxPatch(
        (0.20, 5.18), 11.12, 0.86,
        boxstyle="round,pad=0.02,rounding_size=0.09",
        facecolor="#F8FAFC", edgecolor="#CBD5E1", linewidth=0.9, zorder=2
    ))
    ax.add_patch(FancyBboxPatch(
        (0.20, 5.22), 0.08, 0.78,
        boxstyle="round,pad=0.0,rounding_size=0.03",
        facecolor=INK, edgecolor="none", zorder=3
    ))
    ax.text(0.42, 5.79, "ANALYTIC & FORMAL FOUNDATIONS   (GRH + Mathlib v4.36 + 7 Direct / 1 Transitive Community Modules)",
            fontsize=8.4, fontweight="bold", color=INK, va="center", ha="left", zorder=4)
    ax.text(0.42, 5.44,
            r"Dirichlet GRH $\Rightarrow$ $|\psi(X;q,a) - X/\varphi(q)| \leq C\sqrt{X}\log^2(2qX)$    $\cdot$    "
            r"Weyl / Fejér Dispersion & Parseval    $\cdot$    Rosser & Brun Sieves    $\cdot$    Mod-$18$ Arithmetic",
            fontsize=8.0, color="#334155", va="center", ha="left", zorder=4)

    # Three mid-tier modular cards
    w_c = 3.44
    xs = [0.20, 4.04, 7.88]

    card(
        xs[0], 2.52, w_c, 2.20,
        "BLOCK A1  ·  UNCONDITIONAL",
        "Minor-Arc Rosser Dispersion",
        [
            r"2-stage Vaughan + Rosser Type-I/II ($D_{\mathrm{ros}} \approx x^{0.496}$)",
            r"Case A, Case B2 (strip), & switched Case A$(-2)$",
            r"Sieved primes:  $O(X^{1 - 52\times 10^{-6}})$ on $\mathfrak{m}$",
            r"Switched $S_2$ ($A_2$ tail), $S_3$:  $O(X^{1 - 56\times 10^{-6}})$",
        ],
        accent=NAVY,
        footer="Lean: 1 module  ·  0.963 MiB pruned  ·  222 decls"
    )

    card(
        xs[1], 2.52, w_c, 2.20,
        "BLOCK A2  ·  TRANSFERENCE",
        "Compact Cramér & Stage 1–2",
        [
            r"Forced-three weight $F_{\mathrm{chen}}$ on $I_N = (x^{0.99}, x]$",
            r"Two-scale model $\mu_{N,c}, \tilde{\mu}_{N,c}$ ($Z = x^{0.002}$)",
            r"Frozen-test Bessel/Markov:  $|E| \leq N^{1 - 10^{-4}}$",
            r"Stage 1 ($A_1$) & $G_2$ Fourier:  $(2N)^{1 - 515\times 10^{-7}}$",
        ],
        accent=TEAL,
        footer="Lean: 7 modules  ·  1.483 MiB pruned  ·  429 decls"
    )

    card(
        xs[2], 2.52, w_c, 2.20,
        "BLOCK A3  ·  GRH MAJOR ARCS",
        "Stage-2 GRH & Tail/M3 Closure",
        [
            r"Right-frozen major arcs ($q_0 \leq X^{0.0017}$)",
            r"Non-coprime fiber bounds $(d, q_0) > 1$ ($Y_{\mathrm{mid}}^{-1}$)",
            r"$A_2, M_3$, tail & $S_{\mathrm{cram}}$:  $(2N)^{1 - 514\times 10^{-7}}$",
            r"Total $W_{\mathrm{sieved}} - \mathrm{Surr}_{\mathrm{total}}$:  $(2N)^{1 - 513\times 10^{-7}}$",
        ],
        accent=SLATE,
        footer="Lean: 4 modules  ·  1.134 MiB pruned  ·  193 decls"
    )

    # Bottom synthesis card (Block A4)
    card(
        0.55, 0.22, 10.42, 1.82,
        "BLOCK A4  ·  SYNTHESIS & MAIN THEOREM",
        "Interface Instantiation, Sharp Sieve Margin, and Dyadic Chaining",
        [
            r"Instantiate $\mathtt{ChenGrhInputs}$ & $\mathtt{Step4ExtraInputs}$; middle-prime $L^\infty$ Fourier ($[Y_{\mathrm{mid}}, P_{\mathrm{two}})$) + $F_{\mathrm{chen}} \leq 32000\mu_{N,c}$",
            r"Certified sieve margin ($s_0 = 496/125$):  exact $+0.00125$, Lean rational $+0.001108 > \frac{11}{10000}$; transfer $\kappa = \frac{109}{100000}$",
            r"Conv. margin $+1.23\times 10^{-8} N\mathfrak{S}_5(m) > 0$, $|E| \leq 6 N^{1-10^{-4}}$ $\Longrightarrow$ all $9$ even classes mod $18$: $\#\mathrm{Exc} \leq C X^{1 - 10^{-4}}$",
        ],
        accent=CRIMSON,
        bg="#FFFDFD",
        footer="Lean: 6 modules · 0.935 MiB pruned · 168 decls  |  Closure: 4.515 MiB · 4,928 constants  |  Conditional on GRH (discharged via pinned Main)"
    )

    # Arrows from Foundations
    for idx, col in enumerate([NAVY, TEAL, SLATE]):
        cx = xs[idx] + w_c / 2
        connector(cx, 5.16, cx, 4.74, color=col)

    # Horizontal A2 -> A3 arrow
    connector(xs[1] + w_c + 0.03, 3.62, xs[2] - 0.03, 3.62, color=TEAL, label="A2", lx=7.68, ly=3.86)

    # Arrows into A4
    connector(xs[0] + w_c / 2, 2.50, 2.55, 2.06, color=NAVY, rad=0.06, label="minor arcs", lx=1.78, ly=2.28)
    connector(xs[1] + w_c / 2, 2.50, xs[1] + w_c / 2, 2.06, color=TEAL, label="Cramér transfer", lx=6.62, ly=2.28)
    connector(xs[2] + w_c / 2, 2.50, 8.95, 2.06, color=SLATE, rad=-0.06, label="Stage-2 Fourier", lx=9.86, ly=2.28)

    save_both(fig, "fig1_proof_architecture")


# =============================================================================
# Figure 2: Quanta-Style Dual-Track Multiscale Exponent Spectrum
# =============================================================================
def make_fig2():
    fig, (ax1, ax2) = plt.subplots(
        2, 1, figsize=(10.8, 5.6),
        gridspec_kw={"height_ratios": [1.3, 1.05], "hspace": 0.48}
    )

    # --- Panel (a): Macroscopic spectrum in [0, 1] ---
    ax1.set_xlim(-0.03, 1.05)
    ax1.set_ylim(-1.12, 1.48)

    # Sleek regime bands
    ax1.add_patch(Rectangle((0.0, -0.10), 0.015, 0.20, fc="#CCFBF1", ec="none", zorder=1))
    ax1.add_patch(Rectangle((0.125, -0.10), 0.371, 0.20, fc="#DBEAFE", ec="none", zorder=1))
    ax1.add_patch(Rectangle((0.990, -0.10), 0.010, 0.20, fc="#FEE2E2", ec="none", zorder=1))

    # Central spine bar
    ax1.plot([0, 1.0], [0, 0], color=INK, lw=2.0, solid_capstyle="round", zorder=2)

    # Regime band caption
    ax1.text(0.3105, 1.24, r"Linear-Sieve & Bilinear Band   ($s_0 = 0.496 / 0.125 = 3.968$)",
             fontsize=8.2, fontweight="bold", color=NAVY, ha="center", va="center",
             bbox=dict(boxstyle="round,pad=0.28", fc="#EFF6FF", ec="#BFDBFE", lw=0.8))

    macro = [
        (0.0020, r"$Z_{\mathrm{cram}}$", "0.0020", +0.58, TEAL, 0.004),
        (0.0160, r"$P_{\mathrm{two}}$", "0.0160", -0.58, TEAL, 0.055),
        (0.1250, r"$z_{\mathrm{chen}}=(2N)^{1/8}$", "0.1250", +0.58, NAVY, 0.125),
        (0.1800, r"$V_{\mathrm{v2}}$", "0.1800", -0.58, SLATE, 0.185),
        (0.2400, r"$U_{\mathrm{v}}$", "0.2400", +0.58, SLATE, 0.255),
        (0.3327, r"$P_{\mathrm{cut}}, w_{M_3}$", "0.3307–0.3327", -0.58, AMBER, 0.340),
        (0.4650, r"$D_{\mathrm{mid}}, D'_{M_3}$", "0.465–0.490", +0.58, CRIMSON, 0.455),
        (0.4960, r"$D_{\mathrm{ros}}$", "0.4960", -0.58, NAVY, 0.545),
        (0.9900, r"$L_{\mathrm{cut}}$", "0.9900", +0.58, TEAL, 0.920),
        (1.0000, r"$2N$", "1.0000", -0.58, INK, 1.005),
    ]

    for x, sym, val, dy, col, tx in macro:
        ax1.scatter([x], [0], s=42, color=col, edgecolor="white", linewidth=1.1, zorder=5)
        ax1.annotate(
            f"{sym}\n{val}",
            xy=(x, 0.05 * np.sign(dy)), xytext=(tx, dy),
            fontsize=8.1, color=col, ha="center",
            va="bottom" if dy > 0 else "top",
            linespacing=1.15,
            arrowprops=dict(arrowstyle="-", color=col, lw=0.85, alpha=0.65)
        )

    despine(ax1, left=True)
    ax1.set_yticks([])
    ax1.set_xticks([0.0, 0.2, 0.4, 0.6, 0.8, 1.0])
    ax1.set_xlabel(r"Macroscopic exponent $\theta = \log_{2N}(\cdot)$", labelpad=5)
    ax1.set_title("(a) Macroscopic Sieve, Vaughan, and Dyadic Window Exponents", loc="left", color=INK, pad=8)

    # --- Panel (b): Microscopic log-scale zoom [10^-5, 3*10^-3] ---
    ax2.set_xscale("log")
    ax2.set_xlim(6.5e-6, 4.2e-3)
    ax2.set_ylim(-1.12, 1.25)
    ax2.plot([8e-6, 3.2e-3], [0, 0], color=INK, lw=2.0, solid_capstyle="round", zorder=2)

    micro = [
        (1.0e-5,  r"$P_1^{\mathrm{A1}}$",  r"$10^{-5}$",           +0.55, NAVY,    1.0e-5,  "o"),
        (5.14e-5, r"$\delta_{\mathrm{St2}}$", r"$5.14\times 10^{-5}$", -0.55, CRIMSON, 2.7e-5,  "D"),
        (5.5e-5,  r"$Y_{\mathrm{mid}}$", r"$5.5\times 10^{-5}$",  +0.55, TEAL,    5.5e-5,  "o"),
        (8.0e-5,  r"$Y_{\mathrm{cram}}$", r"$8.0\times 10^{-5}$",  -0.55, SLATE,   1.05e-4, "o"),
        (1.0e-4,  r"$\delta_{\mathrm{exc}}$", r"$10^{-4}$",           +0.55, CRIMSON, 1.65e-4, "D"),
        (5.0e-4,  r"$D_b^{\mathrm{A1}}$",  r"$5.0\times 10^{-4}$",  -0.55, AMBER,   5.0e-4,  "o"),
        (1.6e-3,  r"$D_b^{\mathrm{A2}}$",  r"$1.6\times 10^{-3}$",  +0.55, AMBER,   1.12e-3, "o"),
        (1.7e-3,  r"$Q_{\mathrm{arc}}, Q_w$", r"$1.7\times 10^{-3}$", -0.55, NAVY, 1.75e-3, "o"),
        (2.0e-3,  r"$Z_{\mathrm{cram}}$", r"$2.0\times 10^{-3}$", +0.55, TEAL,    2.90e-3, "o"),
    ]

    for x, sym, val, dy, col, tx, mk in micro:
        ax2.scatter([x], [0], s=44, marker=mk, color=col, edgecolor="white", linewidth=1.1, zorder=5)
        ax2.annotate(
            f"{sym}\n{val}",
            xy=(x, 0.05 * np.sign(dy)), xytext=(tx, dy),
            fontsize=8.0, color=col, ha="center",
            va="bottom" if dy > 0 else "top",
            linespacing=1.15,
            arrowprops=dict(arrowstyle="-", color=col, lw=0.85, alpha=0.65)
        )

    # Compact marker legend in top-right corner
    handles = [
        Line2D([0], [0], marker="o", color="none", markerfacecolor=NAVY, markeredgecolor="white", markersize=6.5, label="Sieve / arc cutoff"),
        Line2D([0], [0], marker="D", color="none", markerfacecolor=CRIMSON, markeredgecolor="white", markersize=6.0, label="Power-saving exponent"),
    ]
    ax2.legend(handles=handles, loc="upper right", bbox_to_anchor=(1.0, 1.18), ncol=2,
               frameon=False, fontsize=7.8, handletextpad=0.3, columnspacing=1.2)

    despine(ax2, left=True)
    ax2.set_yticks([])
    ax2.set_xlabel(r"Microscopic exponent $\theta$ (logarithmic scale, $10^{-5}$ to $3\times 10^{-3}$)", labelpad=5)
    ax2.set_title("(b) Microscopic Cutoff Hierarchy & Power-Saving Exponents", loc="left", color=INK, pad=8)

    save_both(fig, "fig2_parameter_scales")


# =============================================================================
# Figure 3: Nature-Style Circle Method & Bilinear Phase Geometry
# =============================================================================
def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.7), gridspec_kw={"wspace": 0.26})

    # --- Panel (a): Smooth Circle-Method Dispersion Profile (direct annotations, no clunky box!) ---
    ax1.axvspan(0.0, 0.09, color="#EFF6FF", alpha=0.95, zorder=0)
    ax1.axvspan(0.09, 0.91, color="#FAF8F5", alpha=0.95, zorder=0)
    ax1.axvspan(0.91, 1.0, color="#F1F5F9", alpha=0.85, zorder=0)

    # Smooth analytic dispersion envelope on minor arcs
    x_m = np.linspace(0.09, 0.91, 400)
    # Smooth C^2 arch mimicking min(q/2, (1-q)/2) capped smoothly at 3.2
    u = np.minimum(x_m - 0.09, 0.91 - x_m)
    disp = 0.52 + 2.68 * (1.0 - np.exp(-16.0 * u))
    ax1.plot(x_m, disp, color=NAVY, lw=2.1, zorder=4)
    ax1.fill_between(x_m, 0.52, disp, color=SLATE, alpha=0.14, zorder=2)

    # Horizontal saving threshold rules with clean direct right/inside labels
    ax1.axhline(0.56, color=TEAL, ls="--", lw=1.15, zorder=3)
    ax1.axhline(0.52, color=CRIMSON, ls="-.", lw=1.15, zorder=3)
    ax1.axhline(0.514, color=AMBER, ls=":", lw=1.25, zorder=3)

    # Direct clean labels (explicitly marked schematic!)
    ax1.text(0.50, 2.50, "Schematic dispersion envelope\n(proved uniform floors below)",
             fontsize=8.0, fontweight="bold", color=NAVY, ha="center", va="center")
    ax1.text(0.50, 3.45, r"Minor arcs $\mathfrak{m}$  ($X^{17/10^4} < q_0 \leq X/Q_w$)",
             fontsize=8.0, color="#475569", ha="center", va="center",
             bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#CBD5E1", lw=0.65))

    # Major arc GRH indicator
    ax1.plot([0.015, 0.075], [3.55, 3.55], color=NAVY, lw=2.6, solid_capstyle="round", zorder=4)
    ax1.text(0.045, 3.68, "GRH\n" + r"$\sqrt{X}$", fontsize=7.8, fontweight="bold", color=NAVY, ha="center", va="bottom")
    ax1.text(0.045, 1.95, r"$\mathfrak{M}$", fontsize=11.0, color=SLATE, ha="center", va="center", fontweight="bold")

    # Clean direct callouts for the three horizontal thresholds (zero crossing!)
    ax1.annotate(r"Switched $S_2, S_3$: $\delta = 56\times 10^{-6}$",
                 xy=(0.74, 0.56), xytext=(0.57, 1.44),
                 fontsize=7.6, color=TEAL, ha="center", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.85, connectionstyle="arc3,rad=-0.16"))
    ax1.annotate(r"Sieved primes: $\delta = 52\times 10^{-6}$",
                 xy=(0.27, 0.52), xytext=(0.41, 0.96),
                 fontsize=7.6, color=CRIMSON, ha="center", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.85, connectionstyle="arc3,rad=0.14"))
    ax1.annotate(r"Stage-2 transfer: $\delta = 51.4\times 10^{-6}$",
                 xy=(0.50, 0.514), xytext=(0.50, 0.14),
                 fontsize=7.6, color=AMBER, ha="center", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.8))

    despine(ax1)
    ax1.grid(axis="y", color=GRID_COL, lw=0.65, zorder=1)
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(0.0, 4.25)
    ax1.set_xticks([0.0, 0.11, 0.50, 0.89, 1.0])
    ax1.set_xticklabels([r"$0$", r"$0.0017$", r"$0.50$", r"$0.9983$", r"$1$"])
    ax1.set_xlabel(r"Dirichlet denominator scale $\log_X q_0$ (schematic, expanded at ends)", labelpad=5)
    ax1.set_ylabel(r"Power-saving exponent $\delta$ (units of $10^{-4}$)", labelpad=5)
    ax1.set_title("(a) Circle-Method Saving Floors (Schematic)", loc="left", color=INK, pad=10)

    # --- Panel (b): Clean Schematic Bilinear & E_3 Switching Geometry ---
    ax2.set_xlim(0.0, 0.55)
    ax2.set_ylim(0.0, 0.55)

    poly_t1 = Polygon([(0, 0), (0.494, 0), (0.494, 0.12), (0, 0.12)], closed=True,
                      facecolor="#DBEAFE", edgecolor=NAVY, lw=1.0, alpha=0.82, zorder=2)
    poly_t2 = Polygon([(0.12, 0.12), (0.376, 0.12), (0.12, 0.376)], closed=True,
                      facecolor="#CCFBF1", edgecolor=TEAL, lw=1.1, alpha=0.85, zorder=3)
    # Actual E_3 / M_3 prime-factor region: 1/8 <= log(p_1) <= 1/3 < log(p_2) <= (1 - log(p_1))/2
    poly_m3 = Polygon([(0.125, 1.0/3.0), (1.0/3.0, 1.0/3.0), (0.125, 0.4375)], closed=True,
                      facecolor="#FEF3C7", edgecolor=AMBER, lw=1.1, alpha=0.85, hatch="///", zorder=4)
    ax2.add_patch(poly_t1)
    ax2.add_patch(poly_t2)
    ax2.add_patch(poly_m3)

    xs = np.linspace(0.0, 0.496, 120)
    ax2.plot(xs, 0.496 - xs, color=CRIMSON, ls="--", lw=1.6, zorder=5)
    ax2.axvline(0.125, color=NAVY, ls=":", lw=0.9, alpha=0.75, zorder=2)
    ax2.axhline(1.0/3.0, color=AMBER, ls=":", lw=0.9, alpha=0.75, zorder=2)

    # Crisp direct region labels
    ax2.text(0.36, 0.055, "Type-I  (linear)", fontsize=8.0, fontweight="bold", color=NAVY, ha="center", va="center", zorder=6)
    ax2.text(0.215, 0.210, "Type-II\n(Case A / B2)", fontsize=7.6, fontweight="bold", color=TEAL, ha="center", va="center", zorder=6)
    ax2.text(0.195, 0.365, r"$E_3$ / $M_3$", fontsize=8.3, fontweight="bold", color="#92400E", ha="center", va="center", zorder=6,
             bbox=dict(boxstyle="round,pad=0.14", fc="#FFFBEB", ec="none", alpha=0.88))

    ax2.annotate(r"$z = (2X)^{1/8}$", xy=(0.125, 0.465), xytext=(0.012, 0.505),
                 fontsize=7.8, color=NAVY, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.75))
    ax2.annotate(r"Rosser level $d\cdot p_1 = (2X)^{0.496}$", xy=(0.355, 0.141), xytext=(0.35, 0.445),
                 fontsize=7.5, color=CRIMSON, fontweight="bold", ha="center",
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.8, connectionstyle="arc3,rad=-0.12"))
    ax2.annotate(r"$y = (2X)^{1/3}$", xy=(0.38, 1.0/3.0), xytext=(0.45, 0.30),
                 fontsize=7.4, color="#92400E", fontweight="bold", ha="center",
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.75))

    # Top clean legend strip (never inside data!)
    leg_handles = [
        Rectangle((0, 0), 1, 1, fc="#DBEAFE", ec=NAVY, lw=0.8, label=r"Type-I ($d \leq x^{0.494}$)"),
        Rectangle((0, 0), 1, 1, fc="#CCFBF1", ec=TEAL, lw=0.8, label="Rosser Type-II"),
        Rectangle((0, 0), 1, 1, fc="#FEF3C7", ec=AMBER, lw=0.8, hatch="///", label=r"$E_3$ ($p_1 \leq y < p_2$)"),
    ]
    ax2.legend(handles=leg_handles, loc="upper center", bbox_to_anchor=(0.50, 1.03),
               ncol=3, frameon=False, fontsize=7.2, handlelength=1.2, columnspacing=0.85)

    despine(ax2)
    ax2.grid(color=GRID_COL, lw=0.65, zorder=0)
    ax2.set_xlabel(r"Divisor / first-factor scale $\alpha = \log_{2X}(\cdot)$", labelpad=5)
    ax2.set_ylabel(r"Complementary / second-factor scale $\beta = \log_{2X}(\cdot)$", labelpad=5)
    ax2.set_title("(b) Bilinear & $E_3$ Support Regions (Schematic)", loc="left", color=INK, pad=18)

    save_both(fig, "fig3_circle_bilinear")


# =============================================================================
# Figure 4: Cumulative Waterfall with Zoom Inset Loupe + Sleek Modularity Chart
# =============================================================================
def make_fig4():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.8), gridspec_kw={"wspace": 0.42})

    # --- Panel (a): TRUE Cumulative Waterfall Chart + Magnified Inset Loupe ---
    e_gamma = math.exp(0.5772156649015329)
    s0 = 496.0 / 125.0
    a1 = 2.0 * e_gamma * math.log(s0 - 1.0) / s0
    a2 = 2.0 * e_gamma * math.log((8.0 / 3.0) * (s0 - 1.0) / (s0 - 8.0 / 3.0)) / s0

    t_A1 = (1.0 - 31.0 / 100000.0) * a1                                      # +0.97631
    t_A2 = 0.5 * (a2 - 2.0 * e_gamma * (135.0 / 100000.0))                   # -0.80793
    t_M3 = 0.5 * (2.0 * e_gamma * (2501.0 / 9800.0)) * (0.3632 + 0.0045)     # -0.16713
    rem1 = t_A1 - t_A2                                                        # +0.16838
    net  = rem1 - t_M3                                                        # +0.00125
    floor_val = 11.0 / 10000.0                                                # +0.00110

    xs = [0, 1, 2, 3]
    w = 0.52
    # Waterfall bars: (bottom, height, color)
    bars_spec = [
        (0.0,  t_A1, NAVY),
        (rem1, t_A2, SLATE),
        (net,  t_M3, AMBER),
        (0.0,  net,  TEAL),
    ]
    for xi, (bot, ht, col) in zip(xs, bars_spec):
        ax1.bar(xi, ht, bottom=bot, width=w, color=col, edgecolor="none", alpha=0.92, zorder=3)

    # Dashed waterfall step connectors
    ax1.plot([0 + w / 2, 1 - w / 2], [t_A1, t_A1], color="#94A3B8", ls="--", lw=0.85, zorder=2)
    ax1.plot([1 + w / 2, 2 - w / 2], [rem1, rem1], color="#94A3B8", ls="--", lw=0.85, zorder=2)
    ax1.plot([2 + w / 2, 3 - w / 2], [net,  net],  color=TEAL,      ls="--", lw=0.85, zorder=2)

    # Crisp value labels
    ax1.text(0, t_A1 + 0.024, f"+{t_A1:.5f}", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=NAVY)
    ax1.text(1, t_A1 + 0.024, f"−{t_A2:.5f}", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=SLATE)
    ax1.text(2, rem1 + 0.024, f"−{t_M3:.5f}", ha="center", va="bottom", fontsize=8.0, fontweight="bold", color=AMBER)
    ax1.text(3, 0.032, f"+{net:.5f}", ha="center", va="bottom", fontsize=7.8, fontweight="bold", color=TEAL)

    ax1.set_xticks(xs)
    ax1.set_xticklabels([
        r"$A_1$" + "\n(main)",
        r"$-\frac{1}{2}A_{2,\mathrm{cut}}$" + "\n(semiprime)",
        r"$-\frac{1}{2}(M_3\!+\!\mathrm{tail})$" + "\n(triple+tail)",
        "Net\nmargin",
    ], fontsize=8.0)
    ax1.set_xlim(-0.55, 3.68)
    ax1.set_ylim(0, 1.12)
    despine(ax1)
    ax1.grid(axis="y", color=GRID_COL, lw=0.65, zorder=0)
    ax1.set_ylabel(r"Cumulative coefficient / $W_5(Y_{\mathrm{mid}}-1)$", labelpad=5)
    ax1.set_title(r"(a) Linear-Sieve Margin Waterfall  ($s_0 = 3.968$)", loc="left", color=INK, pad=10)

    # Magnified Inset Loupe showing BOTH exact real margin (+12.48) and Lean rational cert (+11.08) vs floor 11
    lean_rat = 11.0785
    axins = ax1.inset_axes([0.54, 0.45, 0.43, 0.45])
    axins.set_facecolor("#F8FAFC")
    axins.bar([0, 1], [net * 1e4, lean_rat], width=0.52, color=[TEAL, SLATE], edgecolor="none", alpha=0.92, zorder=3)
    axins.axhline(floor_val * 1e4, color=CRIMSON, ls="--", lw=1.25, zorder=4)
    axins.text(0, net * 1e4 + 0.6, f"+{net*1e4:.2f}", ha="center", va="bottom", fontsize=7.0, fontweight="bold", color=TEAL)
    axins.text(1, lean_rat + 0.6, f"+{lean_rat:.2f}", ha="center", va="bottom", fontsize=7.0, fontweight="bold", color=SLATE)
    axins.text(0.50, 9.2, r"floor $11$", ha="center", va="top", fontsize=6.8, fontweight="bold", color=CRIMSON,
               bbox=dict(boxstyle="round,pad=0.14", fc="#F8FAFC", ec="none", alpha=0.92), zorder=5)
    axins.set_xlim(-0.56, 1.54)
    axins.set_ylim(0, 16.8)
    axins.set_xticks([0, 1])
    axins.set_xticklabels(["Exact", "Lean cert."], fontsize=6.9)
    axins.set_ylabel(r"$\times 10^{-4}$", fontsize=7.0, labelpad=1)
    axins.tick_params(axis="y", labelsize=6.8)
    axins.set_title("Zoom: surviving margin", fontsize=7.4, fontweight="bold", color=INK, pad=3)
    for sp in ["top", "right"]:
        axins.spines[sp].set_visible(False)
    for sp in ["left", "bottom"]:
        axins.spines[sp].set_color("#94A3B8")
    # Clean leader arrow terminating above the +0.00125 label
    ax1.annotate("", xy=(3.0, 0.11), xytext=(2.82, 0.44),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95, ls=":", connectionstyle="arc3,rad=0.14"))

    # --- Panel (b): Sleek Despined Modularity Footprint ---
    blocks = [
        "Block A1 · Minor Arcs\n1 module · 222 decls",
        "Block A2 · Cramér & St. 1–2\n7 modules · 429 decls",
        "Block A3 · Stage-2 GRH/M3\n4 modules · 193 decls",
        "Block A4 · Bridge & Chain\n6 modules · 168 decls",
    ]
    mib_pruned = [0.963, 1.483, 1.134, 0.935]
    mib_raw    = [1.787, 2.331, 1.362, 0.985]
    y = np.arange(len(blocks))
    bh = 0.30

    ax2.barh(y + bh / 2 + 0.02, mib_raw, height=bh, color="#CBD5E1", edgecolor="none", label="Readable source (6.465 MiB)", zorder=3)
    ax2.barh(y - bh / 2 - 0.02, mib_pruned, height=bh, color=NAVY, edgecolor="none", label="Kernel closure (4.515 MiB)", zorder=3)
    ax2.axvline(2.0, color=CRIMSON, ls="--", lw=1.25, zorder=4)
    ax2.text(2.02, -0.52, "2.00 MiB single-file cap", fontsize=7.4, fontweight="bold", color=CRIMSON, va="center", ha="left")

    for yi, rp, rr in zip(y, mib_pruned, mib_raw):
        ax2.text(rp + 0.04, yi - bh / 2 - 0.02, f"{rp:.3f}", va="center", ha="left", fontsize=7.8, fontweight="bold", color=NAVY)
        ax2.text(rr + 0.04, yi + bh / 2 + 0.02, f"{rr:.3f}", va="center", ha="left", fontsize=7.6, color=MUTED)

    ax2.set_yticks(y)
    ax2.set_yticklabels(blocks, fontsize=7.8, color=INK)
    ax2.set_ylim(-0.78, 3.62)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 2.82)
    despine(ax2)
    ax2.grid(axis="x", color=GRID_COL, lw=0.65, zorder=0)
    ax2.set_xlabel("Size (MiB)", labelpad=5)
    ax2.set_title("(b) Modular Lean 4 Verification Footprint", loc="left", color=INK, pad=18)
    ax2.legend(loc="upper center", bbox_to_anchor=(0.45, 1.07), ncol=2, frameon=False, fontsize=7.5, handlelength=1.2)

    save_both(fig, "fig4_sieve_margin_footprint")


if __name__ == "__main__":
    make_hero_banner()
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print("Generated hero banner + 4 editorial figures successfully.")
