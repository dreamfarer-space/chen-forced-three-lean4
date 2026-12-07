# Power-Saving Exceptional Sets for Forced-Three Chen Prime Pairs under GRH

**Author / 作者：** 择梦舟 (`dreamfarer-space`)  
**Paper / 论文 PDF：** [`paper/main.pdf`](paper/main.pdf) (AMS `amsart`, 17 pages, 4 vector figures, BibTeX references)  
**Formal Verification / 机器形式化：** Lean `4.36.0` · `18` readable modules · `0 sorry` · `0` guard issues · Axioms: `[propext, Classical.choice, Quot.sound]`

---

## English Overview

### Main Theorem

Define the set $\mathcal{C}^*$ of **forced-three Chen primes** by
$$\mathcal{C}^* = \left\{ p \in \mathbb{N} : p > 3,\ p \text{ prime},\ 9 \nmid (p+2),\ \Omega\!\left(\frac{p+2}{\gcd(3,\, p+2)}\right) \le 2 \right\}.$$
Whereas classical Chen primes ($p > 3$, $\Omega(p+2) \le 2$) are forced modulo $6$ into $p \equiv 5 \pmod 6$—covering only $n \equiv 4 \pmod 6$ as pairwise sums—the admissible residue class set $R_{18} = \{1, 5, 11, 13, 17\}$ for $\mathcal{C}^*$ satisfies $R_{18} + R_{18} \equiv 2\mathbb{Z}/18\mathbb{Z}$, covering **all nine even residue classes modulo 18**.

> **Theorem 1.1 (Main Theorem).** *Assuming the Generalized Riemann Hypothesis (GRH) for Dirichlet $L$-functions, there exists a constant $C > 0$ such that for every integer $X \ge 2$,*
> $$\#\bigl\{ n \in [4, X] \cap 2\mathbb{Z} : n \notin \mathcal{C}^* + \mathcal{C}^* \bigr\} \;\le\; C\, X^{1 - 10^{-4}}.$$

Equivalently, on the left-half interval $[4, \lfloor X/2 \rfloor]$ directly formalized in Lean 4 as `Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf`, the exceptional count is bounded by $C' X^{1 - 10^{-4}}$.

### Key Mathematical & Architectural Highlights

1. **Unconditional Minor-Arc Dispersion (Block A1, `0.963 MiB` pruned):** Rosser Type-I/II bilinear strips and mod-$18$ dispersion (Case A, Case A$(-2)$, Case B2) achieving uniform minor-arc bounds $O(X^{1 - 52\cdot 10^{-6}})$ for sieved prime sums and $O(X^{1 - 56\cdot 10^{-6}})$ for switched triple-factor weights $S_2, S_3$ up to $D_{\mathrm{ros}} = \lfloor (2X)^{0.496} \rfloor$.
2. **Compact Cramér Pair Model & Frozen-Test Transference (Block A2, `1.483 MiB` pruned):** Two-scale compact Cramér models $\mu_{N,c}$ ($Z_{\mathrm{cram}} = (2N)^{0.002}$) and $\tilde{\mu}_{N,c}$ ($Y_{\mathrm{cram}} = (2N)^{8\cdot 10^{-5}}$), proving convolution transference within $10^{-10}(K+1) N \mathfrak{S}_5(m)$ outside at most $N^{1 - 10^{-4}}$ exceptions.
3. **GRH Major-Arc Phase Freezing & Stage-2 Fourier Closure (Block A3, `1.134 MiB` pruned):** Explicit phase-frozen block reduction and non-coprime divisor fiber bounds on $\mathfrak{M}(Q_{\mathrm{arc}}, Q_{\mathrm{width}})$ ($Q_{\mathrm{arc}} = X^{17/10000}$), delivering uniform $L^\infty(\mathbb{T})$ Fourier approximation $(2N)^{1 - 514\cdot 10^{-7}}$ across $A_1, G_2, M_3$, and tail-split terms.
4. **Razor-Sharp Linear-Sieve Margin & Dyadic Chaining (Block A4, `0.935 MiB` pruned):** At sifting ratio $s_0 = \frac{496}{125} = 3.968$, the explicit margin balance $+0.97631 - 0.80793 - 0.16713 = +0.00125 > \frac{11}{10000}$ closes all nine even residue classes mod $18$ via dyadic chaining.

### Publication Figures

| Proof Architecture & 4-Block DAG | Multiscale Parameter Hierarchy |
| :---: | :---: |
| ![Proof Architecture](paper/figures/fig1_proof_architecture.png) | ![Parameter Scales](paper/figures/fig2_parameter_scales.png) |

| Circle-Method Arcs & Bilinear Support Plane | Sharp Sieve Margin & Lean 4 Footprint |
| :---: | :---: |
| ![Circle & Bilinear](paper/figures/fig3_circle_bilinear.png) | ![Margin & Footprint](paper/figures/fig4_sieve_margin_footprint.png) |

---

## 中文简介

本项目给出在广义黎曼猜想（GRH）下**全偶数类强迫三因子陈素数对（forced-three Chen prime pairs）哥德巴赫例外集幂节省上界**的完整解析数论论文与独立 **Lean 4.36** 机器形式化证明：

- **主定理**：定义强迫三因子陈素数集合 $\mathcal{C}^* = \{ p > 3 \text{ 素数} : 9 \nmid (p+2),\ \Omega((p+2)/\gcd(3,p+2)) \le 2 \}$。在 Dirichlet $L$-函数 GRH 下，存在常数 $C > 0$ 使对任意 $X \ge 2$，
  $$\#\bigl\{ n \in [4, X] \cap 2\mathbb{Z} : n \notin \mathcal{C}^* + \mathcal{C}^* \bigr\} \le C\, X^{1 - 10^{-4}}.$$
- **完整学术论文**：[`paper/main.pdf`](paper/main.pdf)（AMS `amsart` 国际期刊标准排版，含 4 幅矢量配图、完整参数字典、精确筛法余量推导与 BibTeX 文献表）。
- **独立 Lean 4 形式化**：[`lean/Conjectures/Cuts/`](lean/Conjectures/Cuts/) 收录全部 **18 个可读模块**（原始体积 `6.465 MiB`，内核可达闭包 `4.515 MiB` / `4,928` 条常量 / `1,012` 条顶层声明），**0 `sorry`、0 守卫告警**，经 `lake build`（19,907 jobs）验证通过，且 `#print axioms` 严格仅依赖 `[propext, Classical.choice, Quot.sound]`。

---

## Repository Structure

```text
.
├── paper/
│   ├── main.tex                       # Full AMS journal LaTeX manuscript (XeLaTeX + BibTeX)
│   ├── main.pdf                       # Compiled 17-page publication-ready PDF
│   ├── references.bib                 # Analytic number theory & formalization bibliography
│   └── figures/
│       ├── generate_figures.py        # Reproducible matplotlib vector figure generator
│       ├── fig1_proof_architecture.{pdf,png}
│       ├── fig2_parameter_scales.{pdf,png}
│       ├── fig3_circle_bilinear.{pdf,png}
│       └── fig4_sieve_margin_footprint.{pdf,png}
├── lean/
│   ├── README.md                      # Lean 4.36 reproduction, module DAG, and axiom audit
│   ├── Conjectures/Cuts/              # All 18 clean 0-sorry formalization modules
│   └── metadata/
│       ├── ARCHIVE_MANIFEST.md        # SHA256 & byte-size inventory of all 18 modules
│       ├── SchemeA_Prerequisite_Statements.md  # 4-block natural interface declarations
│       └── ScratchKernelClosure.tsv   # Exact 4,928-constant kernel closure dump
├── LICENSE                            # Apache-2.0
└── README.md
```

## Reproducing the Paper & Figures

```bash
# 1. Regenerate all 4 vector figures (PDF + 300-DPI PNG)
python paper/figures/generate_figures.py

# 2. Compile the AMS journal paper (requires XeLaTeX + BibTeX)
cd paper
xelatex main.tex
bibtex main
xelatex main.tex
xelatex main.tex
```

For reproducing the Lean 4.36 verification on top of the pinned `goldbach-proofs` toolchain, see [`lean/README.md`](lean/README.md).

## License & Attribution

Licensed under the [Apache License 2.0](LICENSE). The Lean 4 formalization builds on `Mathlib` (`v4.36.0`) and seven foundational modules from `CGandGameEngineLearner/goldbach-proofs` (see Section 9 of [`paper/main.pdf`](paper/main.pdf) and [`lean/README.md`](lean/README.md) for full credits).
