"""Generate publication-grade vector figures (PDF + 300-DPI PNG) for the paper:
'Power-Saving Exceptional Sets for Forced-Three Chen Prime Pairs under GRH:
 A Modular Analytic Transference and Machine-Checked Formalization in Lean 4'
"""
from pathlib import Path
import math
import numpy as np
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Polygon

OUT = Path(__file__).resolve().parent

# Classic AMS / Computer Modern journal styling
mpl.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Times New Roman", "Georgia"],
    "mathtext.fontset": "cm",
    "axes.edgecolor": "#333333",
    "axes.linewidth": 0.8,
    "xtick.direction": "out",
    "ytick.direction": "out",
    "xtick.major.width": 0.8,
    "ytick.major.width": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "figure.dpi": 150,
})

NAVY = "#1B365D"
SLATE = "#3B6E8C"
TEAL = "#2A6F68"
CRIMSON = "#9E2A2B"
OCHRE = "#B87A24"
CHARCOAL = "#262B30"
BORDER = "#5A6778"


def save_both(fig, stem: str):
    fig.savefig(OUT / f"{stem}.pdf", bbox_inches="tight", pad_inches=0.06)
    fig.savefig(OUT / f"{stem}.png", dpi=300, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


# =============================================================================
# Figure 1: Global Proof Architecture & 4-Block Modular Dependency DAG
# =============================================================================
def make_fig1():
    fig, ax = plt.subplots(figsize=(11.8, 6.2))
    ax.set_xlim(0, 11.8)
    ax.set_ylim(0, 6.2)
    ax.axis("off")

    def draw_box(x, y, w, h, title, lines, edge_color, fill_color, title_color=NAVY, line_step=0.25):
        box = FancyBboxPatch(
            (x, y), w, h,
            boxstyle="round,pad=0.06,rounding_size=0.10",
            linewidth=1.15, edgecolor=edge_color, facecolor=fill_color, zorder=3
        )
        ax.add_patch(box)
        ax.text(x + 0.16, y + h - 0.20, title, fontsize=8.3, fontweight="bold",
                color=title_color, va="top", ha="left", zorder=4)
        body_y = y + h - 0.48
        for line in lines:
            ax.text(x + 0.16, body_y, line, fontsize=7.6, color=CHARCOAL,
                    va="top", ha="left", zorder=4)
            body_y -= line_step

    def arrow(x1, y1, x2, y2, color=BORDER, rad=0.0, ls="-"):
        arr = FancyArrowPatch(
            (x1, y1), (x2, y2),
            connectionstyle=f"arc3,rad={rad}",
            arrowstyle="-|>,head_length=5.5,head_width=3.2",
            linewidth=1.15, linestyle=ls, color=color, zorder=2
        )
        ax.add_patch(arr)

    # Top foundation banner
    draw_box(
        0.25, 5.10, 11.30, 0.88,
        "Shared Analytic & Formal Foundations  (GRH + Mathlib + 7 Verified Community Modules)",
        [
            r"GRH for Dirichlet $L$-functions $\Rightarrow$ $|\psi(X;q,a) - X/\varphi(q)| \leq C\sqrt{X}\log^2(2qX)$   |   Analytic Large Sieve   |   Rosser & Brun Sieves   |   Mod-$18$ Reduction",
        ],
        edge_color="#6C7A89", fill_color="#EEF2F6", title_color=CHARCOAL
    )

    # Three middle blocks with generous padding (3.45 wide, 0.475 gaps)
    w_mid = 3.45
    x1, x2, x3 = 0.25, 4.18, 8.10

    draw_box(
        x1, 2.72, w_mid, 1.92,
        "Block A1: Unconditional Minor Arcs",
        [
            r"$\bullet$ Rosser Type-I/II bilinear strips",
            r"$\bullet$ Mod-$18$ Case A, Case A$(-2)$, B2",
            r"$\bullet$ Sieved prime sum: $O(X^{1 - 52\cdot 10^{-6}})$",
            r"$\bullet$ Switched $S_2, S_3$: $O(X^{1 - 56\cdot 10^{-6}})$",
            r"Lean: 1 module (0.963 MiB, 222 decls)",
        ],
        edge_color=NAVY, fill_color="#F2F6FA", title_color=NAVY
    )

    draw_box(
        x2, 2.72, w_mid, 1.92,
        "Block A2: Compact Cramér & Stage 1–2",
        [
            r"$\bullet$ Forced-three weight $F_{\mathrm{chen}}$ on $I_N$",
            r"$\bullet$ Dense model $\nu_Z(p)\nu_Z(p+2)$ ($Z = (2N)^{0.002}$)",
            r"$\bullet$ Frozen-test transfer: $E \leq N^{1-10^{-4}}$",
            r"$\bullet$ Stage 1 ($A_1$) & $G_2$ Fourier: $(2N)^{1-515\cdot 10^{-7}}$",
            r"Lean: 7 modules (1.483 MiB, 429 decls)",
        ],
        edge_color=TEAL, fill_color="#F1F8F6", title_color=TEAL
    )

    draw_box(
        x3, 2.72, w_mid, 1.92,
        "Block A3: Stage-2 GRH & Tail/M3",
        [
            r"$\bullet$ $A_2$ block & surrogate minor bounds",
            r"$\bullet$ GRH twisted major-arc reduction",
            r"$\bullet$ $M_3$ & tail Fourier: $(2N)^{1-514\cdot 10^{-7}}$",
            r"$\bullet$ Lower bound $R_{\mathrm{main}} \geq \frac{9}{20}W_5(Y_{\mathrm{mid}})/W_5(z)$",
            r"Lean: 4 modules (1.134 MiB, 193 decls)",
        ],
        edge_color=SLATE, fill_color="#F3F7FB", title_color=SLATE
    )

    # Bottom wide assembly block
    draw_box(
        0.55, 0.28, 10.70, 1.84,
        "Block A4: Interface Instantiation, Sharp Brun Margin, and Dyadic Chaining  (Main Theorem)",
        [
            r"$\bullet$ Instantiate ChenGrhInputs & Step4ExtraInputs from GRH + Block A1   |   Middle-prime Bessel/Markov Fourier error",
            r"$\bullet$ Sharp net sieve margin: $W_5(z-1)(R_{\mathrm{main}} - \frac{1}{2}R_{A_2}) - \frac{1}{2}W_5(z-1)R_{M_3}(0.3632+0.0045) \geq \frac{11}{10000}W_5(Y_{\mathrm{mid}}-1) > 0$",
            r"$\bullet$ Cover all 9 even classes mod $18$ via $R_{18}+R_{18}$ ($1{+}17,\,1{+}1,\,11{+}11,\,1{+}5,\,13{+}13,\,5{+}5,\,1{+}11,\,1{+}13,\,5{+}11$)",
            r"$\bullet$ Dyadic chaining over $(N,2N]$ $\Rightarrow$ $|\mathcal{E}_{\mathcal{C}^*}(X)| \leq C\,X^{1 - 10^{-4}}$   |   Lean: 6 modules (0.935 MiB, 168 decls)",
        ],
        edge_color=CRIMSON, fill_color="#FDF6F6", title_color=CRIMSON, line_step=0.28
    )

    # Arrows from Foundations
    arrow(x1 + w_mid / 2, 5.10, x1 + w_mid / 2, 4.68, color=NAVY)
    arrow(x2 + w_mid / 2, 5.10, x2 + w_mid / 2, 4.68, color=TEAL)
    arrow(x3 + w_mid / 2, 5.10, x3 + w_mid / 2, 4.68, color=SLATE)

    # Horizontal dependency A2 -> A3
    arrow(x2 + w_mid + 0.04, 3.68, x3 - 0.04, 3.68, color=TEAL)
    ax.text((x2 + w_mid + x3) / 2, 3.84, "A2", fontsize=7.6, color=TEAL, ha="center", fontweight="bold")

    # Arrows into A4
    arrow(x1 + w_mid / 2, 2.68, 2.65, 2.16, color=NAVY)
    arrow(x2 + w_mid / 2, 2.68, x2 + w_mid / 2, 2.16, color=TEAL)
    arrow(x3 + w_mid / 2, 2.68, 9.15, 2.16, color=SLATE)

    ax.text(1.72, 2.40, "minor arcs", fontsize=7.5, color=NAVY, ha="center", style="italic")
    ax.text(6.55, 2.40, "Cramér transfer", fontsize=7.5, color=TEAL, ha="center", style="italic")
    ax.text(10.08, 2.40, "Stage-2 Fourier", fontsize=7.5, color=SLATE, ha="center", style="italic")

    save_both(fig, "fig1_proof_architecture")


# =============================================================================
# Figure 2: Multiscale Parameter Hierarchy on the Logarithmic Scale (log_{2N})
# =============================================================================
def make_fig2():
    fig, (ax1, ax2) = plt.subplots(
        2, 1, figsize=(10.6, 5.8),
        gridspec_kw={"height_ratios": [1.45, 1.05], "hspace": 0.46}
    )

    # --- Top panel: Macroscopic scales in [0, 1] ---
    ax1.set_xlim(-0.04, 1.06)
    ax1.set_ylim(-1.18, 1.62)
    ax1.axhline(0, color=CHARCOAL, lw=1.4, zorder=2)

    macro = [
        (0.0020, r"$Z_{\mathrm{cram}}$" + "\n" + r"$0.0020$", +0.58, TEAL, 0.008),
        (0.1250, r"$z_{\mathrm{chen}} = (2N)^{1/8}$" + "\n" + r"$0.1250$", +0.58, NAVY, 0.130),
        (0.1800, r"$V_{\mathrm{v2}}$" + "\n" + r"$0.1800$", -0.58, SLATE, 0.180),
        (0.2400, r"$U_{\mathrm{v}}$" + "\n" + r"$0.2400$", +0.58, SLATE, 0.265),
        (0.3307, r"$w_{M_3} \approx D_{\mathrm{ros}}^{2/3}$" + "\n" + r"$0.3307$", -0.58, OCHRE, 0.335),
        (0.4900, r"$D'_{M_3}$" + "\n" + r"$0.4900$", +0.58, CRIMSON, 0.455),
        (0.4960, r"$D_{\mathrm{ros}}$" + "\n" + r"$0.4960$", -0.58, NAVY, 0.545),
        (0.9900, r"$L_{\mathrm{cut}}=\mathrm{winLo}$" + "\n" + r"$0.9900$", +0.58, TEAL, 0.925),
        (1.0000, r"$2N$" + "\n" + r"$1.0000$", -0.58, CHARCOAL, 1.010),
    ]

    ax1.axvspan(0, 0.015, color="#E8EFF7", alpha=0.8, zorder=1)
    ax1.axvspan(0.99, 1.0, color="#FDECEC", alpha=0.9, zorder=1)
    ax1.axvspan(0.125, 0.496, color="#F3F7FB", alpha=0.7, zorder=0)

    # Place banner well above top annotations
    ax1.text(0.31, 1.38, r"Linear-sieve & bilinear range  ($s_0 = 0.496 / 0.125 = 496/125 = 3.968$)",
             fontsize=8.3, color=NAVY, ha="center", va="center",
             bbox=dict(boxstyle="round,pad=0.24", fc="white", ec=SLATE, lw=0.75))

    for x, lbl, dy, col, tx in macro:
        ax1.plot(x, 0, "o", color=col, markersize=5.2, zorder=4)
        ax1.annotate(
            lbl, xy=(x, 0.06 * np.sign(dy)), xytext=(tx, dy),
            fontsize=8.0, color=col, ha="center",
            va="bottom" if dy > 0 else "top",
            arrowprops=dict(arrowstyle="-", color=col, lw=0.8, alpha=0.8)
        )

    ax1.set_yticks([])
    ax1.spines["left"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.spines["top"].set_visible(False)
    ax1.set_xlabel(r"Macroscopic exponent $\theta = \log_{2N}(\cdot)$ across $[0, 1]$", fontsize=9.0, labelpad=4)
    ax1.set_title("(a) Macroscopic Sieve, Vaughan, and Window Exponents", fontsize=9.8, fontweight="bold", color=NAVY, loc="left", pad=6)

    # --- Bottom panel: Zoom into [10^-5, 3*10^-3] on log10 scale ---
    ax2.set_xscale("log")
    ax2.set_xlim(6e-6, 4.2e-3)
    ax2.set_ylim(-1.15, 1.25)
    ax2.axhline(0, color=CHARCOAL, lw=1.4, zorder=2)

    micro = [
        (1.0e-5, r"$P_1$" + "\n" + r"$10^{-5}$", +0.58, NAVY, 1.0e-5),
        (5.14e-5, r"$\delta_{\mathrm{St2}}$" + "\n" + r"$5.14{\times}10^{-5}$", -0.58, CRIMSON, 3.0e-5),
        (5.5e-5, r"$Y_{\mathrm{mid}}$" + "\n" + r"$5.5{\times}10^{-5}$", +0.58, TEAL, 5.5e-5),
        (8.0e-5, r"$Y_{\mathrm{cram}}$" + "\n" + r"$8{\times}10^{-5}$", -0.58, SLATE, 1.05e-4),
        (1.0e-4, r"$\delta_{\mathrm{exc}}$" + "\n" + r"$10^{-4}$", +0.58, CRIMSON, 1.55e-4),
        (5.0e-4, r"$D_b$" + "\n" + r"$5{\times}10^{-4}$", -0.58, OCHRE, 5.0e-4),
        (1.6e-3, r"$D_b^{\max}$" + "\n" + r"$1.6{\times}10^{-3}$", +0.58, OCHRE, 1.15e-3),
        (1.7e-3, r"$Q_{\mathrm{arc}}, Q_w$" + "\n" + r"$1.7{\times}10^{-3}$", -0.58, NAVY, 1.75e-3),
        (2.0e-3, r"$Z_{\mathrm{cram}}$" + "\n" + r"$2.0{\times}10^{-3}$", +0.58, TEAL, 2.85e-3),
    ]

    for x, lbl, dy, col, tx in micro:
        ax2.plot(x, 0, "s" if "delta" in lbl else "o", color=col, markersize=5.2, zorder=4)
        ax2.annotate(
            lbl, xy=(x, 0.08 * np.sign(dy)), xytext=(tx, dy),
            fontsize=7.9, color=col, ha="center",
            va="bottom" if dy > 0 else "top",
            arrowprops=dict(arrowstyle="-", color=col, lw=0.8, alpha=0.8)
        )

    ax2.set_yticks([])
    ax2.spines["left"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.spines["top"].set_visible(False)
    ax2.set_xlabel(r"Microscopic exponent $\theta$ (logarithmic axis, $10^{-5}$ to $3\times 10^{-3}$): circles = cutoffs, squares = saving exponents", fontsize=8.8, labelpad=4)
    ax2.set_title("(b) Microscopic Cutoff Hierarchy & Power-Saving Exponents (Log Zoom)", fontsize=9.8, fontweight="bold", color=NAVY, loc="left", pad=6)

    save_both(fig, "fig2_parameter_scales")


# =============================================================================
# Figure 3: Circle-Method Arcs & Bilinear Type-I/Type-II Support Regions
# =============================================================================
def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.5), gridspec_kw={"wspace": 0.28})

    # --- Panel (a): Major/Minor Arc Decomposition & Fourier Saving Profile ---
    ax1.axvspan(0.0, 0.08, color="#DCE8F2", alpha=0.85, label=r"Major arcs $\mathfrak{M}$ ($q_0 \leq X^{17/10^4}$, GRH)")
    ax1.axvspan(0.08, 0.92, color="#F7F4EC", alpha=0.85, label=r"Minor arcs $\mathfrak{m}$ ($X^{17/10^4} < q_0 \leq X/Q_w$)")
    ax1.axvspan(0.92, 1.0, color="#EEF2F6", alpha=0.7)

    x_m = np.linspace(0.08, 0.92, 300)
    disp_env = 0.52 + 2.75 * np.minimum((x_m - 0.08) / 0.18, np.minimum(1.0, (0.92 - x_m) / 0.18))
    ax1.plot(x_m, disp_env, color=NAVY, lw=1.8, label=r"Type-I/II & Vaughan dispersion envelope")
    ax1.fill_between(x_m, 0.52, disp_env, color=SLATE, alpha=0.14)

    ax1.axhline(0.56, color=TEAL, ls="--", lw=1.2, label=r"Switched $S_2, S_3$ bound ($\delta = 56\times 10^{-6}$)")
    ax1.axhline(0.52, color=CRIMSON, ls="-.", lw=1.2, label=r"Sieved prime minor bound ($\delta = 52\times 10^{-6}$)")
    ax1.axhline(0.514, color=OCHRE, ls=":", lw=1.3, label=r"Stage-2 transfer bound ($\delta = 51.4\times 10^{-6}$)")

    ax1.plot([0.012, 0.068], [3.55, 3.55], color=NAVY, lw=2.2)
    ax1.text(0.04, 3.68, "GRH\n" + r"$\sqrt{X}$", fontsize=7.6, color=NAVY, ha="center", va="bottom", fontweight="bold")

    ax1.set_xlim(0, 1.0)
    ax1.set_ylim(0, 4.35)
    ax1.set_xticks([0.0, 0.10, 0.50, 0.90, 1.0])
    ax1.set_xticklabels([r"$0$", r"$0.0017$", r"$0.50$", r"$0.9983$", r"$1$"], fontsize=8.0)
    ax1.set_xlabel(r"Dirichlet denominator scale $\log_X q_0$ (schematic near endpoints)", fontsize=8.6)
    ax1.set_ylabel(r"Power-saving exponent $\delta$ (units of $10^{-4}$)", fontsize=8.6)
    ax1.set_title("(a) Major/Minor Arc Split & Uniform Fourier Saving", fontsize=9.4, fontweight="bold", color=NAVY, loc="left")
    ax1.legend(loc="lower center", fontsize=7.1, frameon=True, facecolor="white", framealpha=0.96)
    ax1.grid(axis="y", ls=":", alpha=0.45)

    # --- Panel (b): Bilinear Support Plane ---
    ax2.set_xlim(0.0, 0.56)
    ax2.set_ylim(0.0, 0.58)

    poly_t1 = Polygon([(0, 0), (0.494, 0), (0.494, 0.12), (0, 0.12)], closed=True,
                      facecolor="#DCE8F2", edgecolor=NAVY, lw=0.9, alpha=0.75, label=r"Type-I bilinear ($d \leq (2X)^{0.494}$)")
    ax2.add_patch(poly_t1)

    poly_t2 = Polygon([(0.12, 0.12), (0.376, 0.12), (0.12, 0.376)], closed=True,
                      facecolor="#D8EFEA", edgecolor=TEAL, lw=1.0, alpha=0.80, label=r"Rosser Type-II strip ($d \cdot p_1 \leq D_{\mathrm{ros}}=(2X)^{0.496}$)")
    ax2.add_patch(poly_t2)

    poly_m3 = Polygon([(0.125, 0.125), (0.3307, 0.125), (0.3307, 0.3307)], closed=True,
                      facecolor="#F9E5D8", edgecolor=OCHRE, lw=1.0, alpha=0.82, label=r"$M_3$ triple-prime switch ($z \leq p_1 \leq p_2 \leq w_{M_3}$)")
    ax2.add_patch(poly_m3)

    xs = np.linspace(0.0, 0.496, 100)
    ax2.plot(xs, 0.496 - xs, color=CRIMSON, ls="--", lw=1.35, label=r"Rosser level $d \cdot p_1 = (2X)^{0.496}$")
    ax2.axvline(0.125, color=NAVY, ls=":", lw=1.0)
    ax2.axhline(0.125, color=NAVY, ls=":", lw=1.0)

    # Clean non-overlapping internal labels
    ax2.annotate(r"$z = (2X)^{1/8}$", xy=(0.125, 0.485), xytext=(0.012, 0.525),
                 fontsize=7.8, color=NAVY,
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.7))
    ax2.text(0.39, 0.045, "Type-I\n(linear)", fontsize=7.8, color=NAVY, ha="center", fontweight="bold")
    ax2.text(0.175, 0.255, "Type-II\n(Case A/B2)", fontsize=7.3, color=TEAL, ha="center", fontweight="bold")
    ax2.text(0.275, 0.175, r"$M_3$", fontsize=8.4, color=OCHRE, ha="center", fontweight="bold")

    ax2.set_xlabel(r"Divisor / first-factor scale $\alpha = \log_{2X}(d)$", fontsize=8.6)
    ax2.set_ylabel(r"Complementary / second-factor scale $\beta = \log_{2X}(p_1)$", fontsize=8.6)
    ax2.set_title("(b) Rosser Type-I/II & Triple-Switching Support Plane", fontsize=9.4, fontweight="bold", color=NAVY, loc="left")
    ax2.legend(loc="upper right", fontsize=6.9, frameon=True, facecolor="white", framealpha=0.96)
    ax2.grid(ls=":", alpha=0.4)

    save_both(fig, "fig3_circle_bilinear")


# =============================================================================
# Figure 4: Exact Sieve Net Margin Budget & Kernel-Closure Modularity Footprint
# =============================================================================
def make_fig4():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.6), gridspec_kw={"wspace": 0.48})

    # --- Panel (a): Exact Chen Linear-Sieve Margin Waterfall ---
    e_gamma = math.exp(0.5772156649015329)
    s0 = 496.0 / 125.0
    a1 = 2.0 * e_gamma * math.log(s0 - 1.0) / s0
    a2 = 2.0 * e_gamma * math.log((8.0 / 3.0) * (s0 - 1.0) / (s0 - 8.0 / 3.0)) / s0

    term_A1 = (1.0 - 31.0 / 100000.0) * a1
    term_A2 = 0.5 * (a2 - 2.0 * e_gamma * (135.0 / 100000.0))
    term_M3 = 0.5 * (2.0 * e_gamma * (2501.0 / 9800.0)) * (0.3632 + 0.0045)
    net_exact = term_A1 - term_A2 - term_M3
    net_formal = 11.0 / 10000.0

    cats = [
        r"$A_1$ lower" + "\n" + r"(main term)",
        r"$-\frac{1}{2}A_2$" + "\n" + r"(semiprime)",
        r"$-\frac{1}{2}M_3$" + "\n" + r"(triple switch)",
        r"Net margin" + "\n" + r"($\times 100$)",
    ]
    vals = [term_A1, term_A2, term_M3, net_exact * 100.0]
    cols = [NAVY, SLATE, OCHRE, TEAL]

    bars = ax1.bar(range(len(cats)), vals, width=0.54, color=cols, edgecolor=CHARCOAL, lw=0.8, zorder=3)
    ax1.set_xticks(range(len(cats)))
    ax1.set_xticklabels(cats, fontsize=7.9)
    ax1.set_xlim(-0.55, 3.65)
    ax1.set_ylim(0, 1.18)
    ax1.set_ylabel(r"Coefficient relative to $W_5(Y_{\mathrm{mid}}-1)$", fontsize=8.6)
    ax1.set_title("(a) Sharp Linear-Sieve Margin Budget  ($s_0 = 3.968$)", fontsize=9.3, fontweight="bold", color=NAVY, loc="left")
    ax1.grid(axis="y", ls=":", alpha=0.45, zorder=0)

    ann = [
        f"+{term_A1:.5f}",
        f"-{term_A2:.5f}",
        f"-{term_M3:.5f}",
        f"+{net_exact:.5f}\n(proved >= {net_formal:.4f})",
    ]
    for bar, txt, i in zip(bars, ann, range(4)):
        h = bar.get_height()
        x_pos = bar.get_x() + bar.get_width() / 2.0
        if i == 3:
            x_pos -= 0.05  # keep well inside panel right edge
        ax1.text(x_pos, h + 0.025, txt,
                 ha="center", va="bottom", fontsize=7.3,
                 fontweight="bold" if i == 3 else "normal",
                 color=TEAL if i == 3 else CHARCOAL)

    ax1.text(
        0.46, 0.85,
        f"$A_1 - \\frac{{1}}{{2}}A_2 - \\frac{{1}}{{2}}M_3 \\approx +{net_exact:.5f}$\n"
        + r"Formalized lower bound: $+\frac{11}{10000}$",
        transform=ax1.transAxes, fontsize=7.6, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.3", fc="#F4F8FB", ec=SLATE, lw=0.75)
    )

    # --- Panel (b): Lean 4 Kernel-Closure Footprint ---
    blocks = [
        "A1: Minor Arcs\n(1 file, 222 decls)",
        "A2: Cramér & St1-2\n(7 files, 429 decls)",
        "A3: Stage-2 GRH/M3\n(4 files, 193 decls)",
        "A4: Bridge & Chain\n(6 files, 168 decls)",
    ]
    mib_pruned = [0.963, 1.483, 1.134, 0.935]
    mib_raw = [1.787, 2.331, 1.362, 0.985]
    y = np.arange(len(blocks))
    h = 0.34

    ax2.barh(y + h / 2, mib_raw, height=h, color="#D4DFE8", edgecolor=BORDER, lw=0.75, label="Readable source (6.465 MiB total)", zorder=3)
    ax2.barh(y - h / 2, mib_pruned, height=h, color=NAVY, edgecolor=CHARCOAL, lw=0.75, label="Kernel closure (4.515 MiB / 4,928 consts)", zorder=3)
    ax2.axvline(2.0, color=CRIMSON, ls="--", lw=1.2, label="2.00 MiB single-file cap", zorder=4)

    for yi, rp, rr in zip(y, mib_pruned, mib_raw):
        ax2.text(rp + 0.04, yi - h / 2, f"{rp:.3f}", va="center", ha="left", fontsize=7.6, color=NAVY, fontweight="bold")
        ax2.text(rr + 0.04, yi + h / 2, f"{rr:.3f}", va="center", ha="left", fontsize=7.4, color=BORDER)

    ax2.set_yticks(y)
    ax2.set_yticklabels(blocks, fontsize=7.8)
    ax2.set_ylim(-0.6, 4.35)  # extra breathing room at bottom for legend
    ax2.invert_yaxis()
    ax2.set_xlim(0, 2.72)
    ax2.set_xlabel("Size (MiB)", fontsize=8.6)
    ax2.set_title("(b) Modular Lean 4 Verification Footprint", fontsize=9.3, fontweight="bold", color=NAVY, loc="left")
    ax2.legend(loc="lower right", fontsize=6.9, frameon=True, facecolor="white", framealpha=0.96)
    ax2.grid(axis="x", ls=":", alpha=0.45, zorder=0)

    save_both(fig, "fig4_sieve_margin_footprint")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print("Generated 4 figures (PDF + PNG) in:", OUT)
