<p align="center">
  <img src="assets/hero_banner.png" alt="Power-Saving Exceptional Sets for Forced-Three Chen Prime Pairs under GRH" width="100%"/>
</p>

<p align="center">
  <a href="paper/main.pdf"><img src="https://img.shields.io/badge/English%20Paper-PDF%20(dreamfarer)-1B3A5C?style=flat-square" alt="English Paper PDF"/></a>
  <a href="paper/main_zh.pdf"><img src="https://img.shields.io/badge/%E4%B8%AD%E6%96%87%E7%89%88%E8%AE%BA%E6%96%87-PDF%20(%E6%8B%A9%E6%A2%A6%E8%88%9F)-9E2A2B?style=flat-square" alt="Chinese Paper PDF"/></a>
  <img src="https://img.shields.io/badge/Lean-4.36.0-1B6B63?style=flat-square" alt="Lean 4.36.0"/>
  <img src="https://img.shields.io/badge/sorry-0-1B6B63?style=flat-square" alt="0 sorry"/>
  <img src="https://img.shields.io/badge/Axioms-propext%20%C2%B7%20choice%20%C2%B7%20quot-0F172A?style=flat-square" alt="Standard Axioms"/>
  <img src="https://img.shields.io/badge/Modules-18%20(4.515%20MiB%20closure)-4A6FA5?style=flat-square" alt="18 Modules"/>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-Apache--2.0-64748B?style=flat-square" alt="Apache-2.0"/></a>
</p>

<p align="center">
  <strong>Author: dreamfarer</strong> &nbsp;·&nbsp; <strong>中文版作者：择梦舟</strong> (<a href="https://github.com/dreamfarer-space"><code>dreamfarer-space</code></a>)
</p>

<p align="center">
  <a href="paper/main.pdf"><strong>English Paper (PDF)</strong></a> &nbsp;·&nbsp;
  <a href="paper/main_zh.pdf"><strong>中文版论文 (PDF)</strong></a> &nbsp;·&nbsp;
  <a href="#main-theorem">Main Theorem</a> &nbsp;·&nbsp;
  <a href="#visual-blueprint">Visual Blueprint</a> &nbsp;·&nbsp;
  <a href="#modular-architecture">Modular Architecture</a> &nbsp;·&nbsp;
  <a href="#lean-4-verification">Lean 4 Audit</a> &nbsp;·&nbsp;
  <a href="#中文学术导读">中文导读</a>
</p>

---

## Main Theorem

Define the set $\mathcal{C}^*$ of **forced-three Chen primes** by

```math
\mathcal{C}^* \;=\; \left\lbrace\, p \in \mathbb{N} \;:\; p > 3,\;\; p \text{ prime},\;\; 9 \nmid (p+2),\;\; \Omega\!\left(\frac{p+2}{\gcd(3,\, p+2)}\right) \le 2 \,\right\rbrace.
```

Classical Chen primes ($p$ prime, $\Omega(p+2) \le 2$) are **not** arithmetically restricted to $p \equiv 5 \pmod{6}$—for instance, $p = 13 \equiv 1 \pmod{6}$ has $p+2 = 15 = 3\cdot 5$ and is a classical Chen prime. However, Grimmelt and Teräväinen (`arXiv:2508.16400`) proved their unconditional power-saving exceptional-set bound only for $n \equiv 4 \pmod{6}$ via $p \equiv 5 \pmod{6}$, because detecting positive density of classical Chen primes in $p \equiv 1 \pmod{6}$ requires $p$ and $(p+2)/3$ to be simultaneously prime (an open twin-prime-type problem). Stripping the single forced factor of $3$ in $p+2$ while excluding $9 \mid (p+2)$ makes all five classes $R_{18} = \lbrace 1, 5, 11, 13, 17 \rbrace$ accessible to linear-sieve switching, and $R_{18} + R_{18}$ covers **all nine even residue classes modulo $18$**:

```math
\begin{aligned}
0 &\equiv 1 + 17, & 2 &\equiv 1 + 1, & 4 &\equiv 11 + 11, & 6 &\equiv 1 + 5, & 8 &\equiv 13 + 13, \\
10 &\equiv 5 + 5, & 12 &\equiv 1 + 11, & 14 &\equiv 1 + 13, & 16 &\equiv 5 + 11 && \pmod{18}.
\end{aligned}
```

> **Theorem 1.2 (Main Theorem).** Assume the Generalized Riemann Hypothesis (GRH) for all Dirichlet $L$-functions. Then there exists an absolute constant $C > 0$ such that for every integer $X \ge 2$,
>
> ```math
> \#\bigl\lbrace\, n \in [4, X] \cap 2\mathbb{Z} \;:\; n \notin \mathcal{C}^* + \mathcal{C}^* \,\bigr\rbrace \;\le\; C\, X^{1 - 10^{-4}}.
> ```

Equivalently, on the left-half interval $[4, \lfloor X/2 \rfloor]$ formalized directly in Lean 4 as `Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf`, the exceptional count is at most $C' X^{1 - 10^{-4}}$.

> **Scope of GRH & Formalization Status.** Mathematically, Theorem 1.2 is strictly **conditional on GRH** for Dirichlet $L$-functions (used solely via `GrhProgressionError` on major arcs $q_0 \le \lceil X^{17/10000}\rceil$). In the Lean 4 package, `Task73ba2e7b574babbaab3c31cf` carries no explicit GRH parameter because `Task73ba2e7b574_base.lean:L24938` discharges `GrhProgressionError`'s explicit GRH hypothesis via the pinned upstream `lsernau/grh-lean` (`grh_show_term`) library bundled in `goldbach-proofs` (`23bf681c`). Because that external GRH artifact has not undergone independent community peer audit, we state Theorem 1.2 conditionally on GRH. See [`audit/MATHEMATICAL_AUDIT_REPORT.md`](audit/MATHEMATICAL_AUDIT_REPORT.md) for the complete mathematical & formal audit.

---

## Modular Architecture

The proof isolates its single GRH dependency in `ChenGrhInputs` and decomposes naturally into **four self-contained mathematical blocks**, each comfortably below $1.50\ \text{MiB}$ after kernel pruning:

| Block | Mathematical Role | Key Quantitative Output | Lean 4 Footprint |
| :--- | :--- | :--- | :--- |
| **A1** | Unconditional 2-stage Vaughan + Weyl/Fejér dispersion (mod $18$) | $O(X^{1 - 52\cdot 10^{-6}})$ sieved primes; $O(X^{1 - 56\cdot 10^{-6}})$ switched $S_2$ ($A_2$ tail), $S_3$ | `1` module · `0.963 MiB` pruned · `222` decls |
| **A2** | Two-scale compact Cramér model & Stage 1–2 ($G_2$) transfer | Frozen-test transfer $\lvert E \rvert \le N^{1 - 10^{-4}}$; Fourier $(2N)^{1 - 515\cdot 10^{-7}}$ | `7` modules · `1.483 MiB` pruned · `429` decls |
| **A3** | GRH right-frozen major arcs & Stage-2 ($A_2, M_3$, tail, $S_{\mathrm{cram}}$) | Uniform $L^\infty(\mathbb{T})$ approximation $(2N)^{1 - 514\cdot 10^{-7}}$ (total $513\cdot 10^{-7}$) | `4` modules · `1.134 MiB` pruned · `193` decls |
| **A4** | Interface instantiation, sharp sieve margin & ascending chaining | Exact margin $+0.00125$ (Lean rational $+0.001108 > \frac{11}{10000}$); conv. surplus $+1.23\times 10^{-8} N\mathfrak{S}_5(m)$ | `6` modules · `0.935 MiB` pruned · `168` decls |

---

## Visual Blueprint

### 1. Proof Architecture & Four-Block Dependency DAG
<p align="center">
  <img src="paper/figures/fig1_proof_architecture.png" alt="Global proof architecture and four-block dependency DAG" width="96%"/>
</p>

### 2. Multiscale Parameter & Power-Saving Spectrum
<p align="center">
  <img src="paper/figures/fig2_parameter_scales.png" alt="Multiscale exponent spectrum across macroscopic and microscopic scales" width="96%"/>
</p>

### 3. Circle-Method Arcs & Rosser Type-I/II Bilinear Geometry
<p align="center">
  <img src="paper/figures/fig3_circle_bilinear.png" alt="Circle-method decomposition and bilinear support plane" width="96%"/>
</p>

### 4. Linear-Sieve Margin Waterfall ($s_0 = 3.968$) & Verification Footprint
<p align="center">
  <img src="paper/figures/fig4_sieve_margin_footprint.png" alt="Cumulative linear-sieve margin waterfall with inset zoom and Lean 4 footprint" width="96%"/>
</p>

---

## Lean 4 Verification

| Metric | Verified Result |
| :--- | :--- |
| **Lean / Mathlib** | Lean `4.36.0` · Mathlib `fc4f59e577feb1a495` (`goldbach-proofs` baseline `23bf681c`) |
| **Target Theorem** | `Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf` (`CompactCramer.chen_goldbach_final`) |
| **Build Status** | `lake build Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf` → `EXIT=0` (`19,907` jobs) |
| **Kernel Axioms** | `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 admit`, `0` custom `axiom`) |
| **Static Guard Audit** | `0` guard issues across all `18` modules (`6.465 MiB` raw / `4.515 MiB` pruned / `4,928` constants) |

<details>
<summary><strong>Reproduce Figures & Bilingual Paper PDFs (XeLaTeX + BibTeX)</strong></summary>

```bash
# 1. Regenerate hero banner + all 4 editorial figures (PDF + 300-DPI PNG)
python paper/figures/generate_figures.py

# 2. Compile English Edition (paper/main.pdf, Author: dreamfarer)
cd paper
xelatex main.tex && bibtex main && xelatex main.tex && xelatex main.tex

# 3. Compile Chinese Edition (paper/main_zh.pdf, 作者：择梦舟)
xelatex main_zh.tex && bibtex main_zh && xelatex main_zh.tex && xelatex main_zh.tex
```

</details>

<details>
<summary><strong>Reproduce Lean 4.36 Verification & Axiom Audit</strong></summary>

```bash
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git
cd goldbach-proofs
git checkout 23bf681cc35a73951b23e4b2a6fa753f536b5881

# Copy the 18 clean proof modules
cp /path/to/chen-forced-three-lean4/lean/Conjectures/Cuts/*.lean lean/Conjectures/Cuts/

cd lean
LEAN_NUM_THREADS=2 lake build Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf
lake env lean --stdin <<'EOF'
import Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf
#print axioms Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf
EOF
```

See [`lean/README.md`](lean/README.md) and [`lean/metadata/ARCHIVE_MANIFEST.md`](lean/metadata/ARCHIVE_MANIFEST.md) for SHA256 checksums and reusable Block A1–A4 interface declarations.

</details>

<details>
<summary><strong>Citation (BibTeX)</strong></summary>

```bibtex
@misc{dreamfarer2026ChenForcedThree,
  author       = {dreamfarer},
  title        = {Power-Saving Exceptional Sets for Forced-Three Chen Prime Pairs under GRH: Compact Cram{\'e}r Transference, Modular Rosser Dispersion, and a Complete Lean 4 Formalization},
  year         = {2026},
  howpublished = {\url{https://github.com/dreamfarer-space/chen-forced-three-lean4}}
}
```

</details>

---

## 中文学术导读

本仓库完整收录了**在广义黎曼猜想（GRH）下全偶数类强迫三因子陈素数对（forced-three Chen prime pairs）哥德巴赫例外集幂节省上界**的中英双语期刊级学术论文——**中文版** [`paper/main_zh.pdf`](paper/main_zh.pdf)（作者：**择梦舟**）与**英文版** [`paper/main.pdf`](paper/main.pdf)（Author: **dreamfarer**）——以及从零独立完成的 **Lean 4.36** 形式化证明代码库（[`lean/Conjectures/Cuts/`](lean/Conjectures/Cuts/)）。

- **数学动机与主结果**：经典陈素数（ $\Omega(p+2) \le 2$ ）在算术上**并非**只能满足 $p \equiv 5 \pmod 6$（反例：$p = 13 \equiv 1 \pmod 6$ 时 $p+2 = 15 = 3\times 5$ 为经典陈素数）；但 Grimmelt–Teräväinen（`arXiv:2508.16400`）仅在 $n \equiv 4 \pmod 6$（取 $p \equiv 5 \pmod 6$）建立了无条件幂节省例外集界，因为在 $p \equiv 1 \pmod 6$ 中要求 $\Omega(p+2) \le 2$ 会强迫 $p$ 与 $(p+2)/3$ 同时为素数（属于尚未解决的孪生素数型解析难题）。定义强迫三因子陈素数 $\mathcal{C}^*$（当 $3 \mid p+2$ 时剥去恰好一个因子 $3$ 且禁止 $9 \mid p+2$）后，全部五个类 $R_{18} = \lbrace 1, 5, 11, 13, 17 \rbrace$ 均落入线性筛切换可达范围，且 $R_{18} + R_{18}$ 完整覆盖模 $18$ 全部 9 个偶数剩余类。在 Dirichlet $L$-函数 GRH 下，我们严格证明全偶数区间 $[4, X]$ 内的例外数满足 $O(X^{1 - 10^{-4}})$。
- **核心证明结构（四大解耦模块）**：
  1. **Block A1（无条件次弧色散）**：两阶段 Vaughan + Weyl/Fejér 模 18 双线性色散，筛化素数与切换权重 $S_2$（$A_2$ 尾项）、$S_3$（三素数）分别省出 $X^{-52\times 10^{-6}}$ 与 $X^{-56\times 10^{-6}}$；
  2. **Block A2（紧致 Cramér 转移）**：两尺度紧致模型（ $Y_{\mathrm{cram}} = (2N)^{8\times 10^{-5}}$ 与 $Z_{\mathrm{cram}} = (2N)^{2\times 10^{-3}}$ ）、$[5, Y_{\mathrm{cram}}]$ 分块 Brun 预筛与 Bessel–Markov 转移定理；
  3. **Block A3（GRH 右端点冻结主弧与 Stage-2 闭环）**：右端点 $U_t$ 相位冻结、非互素除数纤维 $O(Y_{\mathrm{mid}}^{-1}\log^{O(1)} N)$ 控制与四层总权 $(2N)^{1 - 513\times 10^{-7}}$ 一致 $L^\infty$ Fourier 逼近；
  4. **Block A4（精确线性筛余量与递增二进拼接）**：通过 $P_{\mathrm{cut,chen}} = \lfloor(2N)^{0.33268}\rfloor$ 切分，在 $s_0 = 496/125 = 3.968$ 处严格认证净余量（精确值 $+0.00125$、Lean 有理认证 $+0.001108 > \frac{11}{10000}$）、纯 Mertens 界 $F_{\mathrm{chen}} \le 32000\mu_{N,c}$ 与最终卷积正余量 $+1.232\times 10^{-8} N\mathfrak{S}_5(m)$（二进块例外数 $\le 6 N^{1-10^{-4}}$）。
- **GRH 依赖与审计报告**：数学上主定理严格为 GRH 下的条件性定理；Lean 工程中经由固定上游 `lsernau/grh-lean`（`grh_show_term`）库消去 `GrhProgressionError` 的显式 GRH 参数。完整数学审计、Paper–Lean 对照表与洁净构建日志见 [`audit/MATHEMATICAL_AUDIT_REPORT.md`](audit/MATHEMATICAL_AUDIT_REPORT.md)。

---

## License & Attribution

Licensed under the [Apache License 2.0](LICENSE). The Lean 4 formalization builds upon `Mathlib` (`v4.36.0`), the pinned upstream `lsernau/grh-lean` (`grh_show_term`) library, and eight community modules (7 direct + 1 transitive `RoughFifthMass`) from `CGandGameEngineLearner/goldbach-proofs` (see Section 9 of [`paper/main.pdf`](paper/main.pdf), [`lean/README.md`](lean/README.md), and [`audit/MATHEMATICAL_AUDIT_REPORT.md`](audit/MATHEMATICAL_AUDIT_REPORT.md)).
