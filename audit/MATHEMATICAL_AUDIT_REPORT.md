# Comprehensive Mathematical & Formal Verification Audit Report

- **Project:** `chen-forced-three-lean4` — *Power-Saving Exceptional Sets for Forced-Three Chen Prime Pairs under GRH*
- **Audit Date:** December 7, 2026
- **Audited Artifacts:**
  - English journal paper: [`paper/main.tex`](../paper/main.tex) / [`paper/main.pdf`](../paper/main.pdf)
  - Chinese journal paper: [`paper/main_zh.tex`](../paper/main_zh.tex) / [`paper/main_zh.pdf`](../paper/main_zh.pdf)
  - Figures & README: [`paper/figures/generate_figures.py`](../paper/figures/generate_figures.py), [`README.md`](../README.md), [`lean/README.md`](../lean/README.md)
  - All 18 Lean 4.36 proof modules in [`lean/Conjectures/Cuts/`](../lean/Conjectures/Cuts/)
  - Pinned upstream baseline: `CGandGameEngineLearner/goldbach-proofs` commit `23bf681cc35a73951b23e4b2a6fa753f536b5881` (Lean `4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Companion Deliverables:**
  - Full Paper–Lean concordance table: [`audit/PAPER_LEAN_CONCORDANCE.md`](PAPER_LEAN_CONCORDANCE.md)
  - Raw Lean rebuild log: [`audit/lean_build_verification.log`](lean_build_verification.log)
  - Kernel axiom & target-type audit log: [`audit/lean_axiom_audit.log`](lean_axiom_audit.log)

---

## Executive Verdict

1. **Does the main theorem hold?**
   **Yes, conditionally under the Generalized Riemann Hypothesis (GRH) for all Dirichlet $L$-functions.** Every analytic, combinatorial, sieve-theoretic, and Fourier-transference step in the 18-module proof from the GRH prime-in-arithmetic-progressions bound (`GrhProgressionError`) to the power-saving exceptional-set bound $O(X^{1-10^{-4}})$ over all even integers $n \in [4, X]$ is mathematically sound, quantitatively verified with explicit positive margins, and free of hidden loopholes, vacuity, or natural-number truncation bugs.
2. **Is the conditional mathematical proof complete?**
   **Yes.** Following the revisions completed in this audit, the paper now contains complete, independently checkable mathematical derivations for all four blocks (A1–A4), exact exponent ledgers ($52\times 10^{-6}$, $56\times 10^{-6}$, $514\times 10^{-7} \to 10^{-4}$), exact linear-sieve margin arithmetic ($+0.0012476$ exact / $+0.0011079 > 11/10000$ Lean rational), and the complete quantitative convolution positivity table ($+4.7524\times 10^{-8} - 3.5201\times 10^{-8} = +1.2323\times 10^{-8}\, N\mathfrak{S}_5(m) > 0$), with every lemma linked to its exact Lean 4 file and line number.
3. **Did the Lean 4 formalization pass independent verification?**
   **Yes, for our 18-module conditional proof and its composition with the pinned upstream baseline.** All 18 archived `.lean` files match their SHA256 manifest byte-for-byte, contain **0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, 0 `unsafe`/`implemented_by`/`extern`/`opaque`/`partial`**, and **0 static guard violations** (all 78 `set_option` directives are `maxHeartbeats`). Full from-scratch rebuild of all 18 target modules on the zero-diff upstream baseline `23bf681cc35a73951b23e4b2a6fa753f536b5881` and `#print axioms Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf` confirm exit code `0` and sole kernel axiom dependence on `[propext, Classical.choice, Quot.sound]`. *(See Section 6 below for the live rebuild & axiom output and the explicit scope caveat regarding the external upstream `lsernau/grh-lean` library.)*
4. **Is the revised paper ready for public submission?**
   **Yes, as a conditional analytic number theory & formalized-mathematics paper under GRH** (e.g., *Journal of Number Theory*, *Mathematics of Computation*, *Experimental Mathematics*, or *CPP / ITP / JAR*), provided the conditional framing of Remark 1.4 is preserved. It must **not** be submitted as an unconditional proof, because the external upstream `lsernau/grh-lean` (`grh_show_term`) library that discharges GRH inside Lean has not been independently audited here or peer-reviewed by the mathematical community.

---

## 1. Severity Classification of All Audit Findings

| Severity | Count | Summary |
| :--- | :---: | :--- |
| **P0** (Invalidates main theorem or proof) | **0** | No fatal mathematical or formal flaw found in the proof of Theorem 1.2 under GRH. |
| **P1** (Core proof gap, broken assumption, or build failure) | **1** *(fixed)* + *1 scope boundary* | **P1-1 (Fixed):** Independent from-scratch rebuild caught a real compilation failure in the archived `DraftChenFinal3.lean:L1747` (`pow_succ'` shadowed by `Nat.pow_succ'` on the real power `(2 ^ α) ^ (J - 1 + 1)`, introduced during a prior unbuilt guard-cleanup pass). Minimally fixed via `pow_succ` + `ring`, after which all 18 modules built cleanly (`19,907 jobs`, `EXIT=0`). **Scope boundary (contained via framing):** Lean's target type omits an explicit GRH parameter because `Task73ba2e7b574_base.lean:L24938` applies `LFunction_eq_zero_re` from the unaudited external `lsernau/grh-lean` library; the revised paper strictly states Theorem 1.2 conditionally on GRH. |
| **P2** (Local math error, imprecise claim, or paper–Lean mismatch) | **21** | All **21** identified P2 items (detailed below) have been fixed across `paper/main.tex`, `paper/main_zh.tex`, `paper/figures/generate_figures.py`, `README.md`, and `lean/README.md`. |
| **P3** (Typography, schematic labels, references, formatting) | **5** | All **5** P3 items (schematic captions, waterfall inset, bibliography verification, zero-overfull `xurl`/`tabularx` pagination, and exact verification-protocol wording) have been fixed. |

---

## 2. Detailed Fix List for P2 & P3 Findings

### 2.1 User-Flagged Priority Fixes (Items 1–3)

- **P2-1 (Classical Chen primes mod 6 error):** Previous abstract, §1.1, and `README.md` falsely claimed classical Chen primes can only satisfy $p \equiv 5 \pmod 6$. **Counterexample:** $p = 13 \equiv 1 \pmod 6$ gives $p+2 = 15 = 3\cdot 5$, so $\Omega(p+2) = 2$ (likewise $p = 19, 31, 43, \dots$).
  - **Fix:** Rewrote Abstract, §1.1, and `README.md` (EN & ZH) to distinguish sharply between: (a) the definition of classical Chen primes ($\Omega(p+2)\le 2$); (b) Grimmelt–Teräväinen's unconditional result for $n \equiv 4 \pmod 6$ using $p \equiv 5 \pmod 6$; (c) the open twin-prime-type analytic barrier in $p \equiv 1 \pmod 6$ where $3 \mid (p+2)$ forces both $p$ and $(p+2)/3$ to be prime; and (d) the motivation for stripping the single forced factor of $3$ while forbidding $9 \mid (p+2)$ so all 5 classes $R_{18} = \{1,5,11,13,17\}$ are sieve-accessible.
- **P2-2 (Equation (5.5) Parseval error):** Previous Eq. (5.5) wrote $\sum_{m \in (N,2N]} |(f *_{I_N} g)(m)|^2 = \int_0^1 |\mathcal{F}_{I_N}(f)|^2 |\mathcal{F}_{I_N}(g)|^2 d\theta$, omitting the support $[0, 4N] \setminus (N, 2N]$.
  - **Fix:** Replaced with Lemma 5.2 (`bessel_boxConvOn` at `DraftChenCramer.lean:L179–232` and `bessel_boxConv` at `L234–242`): first enlarge $\sum_{m \in S} \le \sum_{m=0}^{4N}$ by non-negativity, then apply Parseval's identity on $[0, 4N]$ to obtain $\int_0^1 |\mathcal{F}_{I_N}(f)|^2 |\mathcal{F}_{I_N}(g)|^2 d\theta \le \|\mathcal{F}_{I_N}(f)\|_\infty^2 \sum_{b \in I_N} g(b)^2$.
- **P2-3 (Explicit GRH dependency & upstream discharge):** Lean's target `Task73ba2e7b574babbaab3c31cf` has no explicit GRH hypothesis, whereas the paper states Theorem 1.2 under GRH.
  - **Fix:** Added Remark 1.4 (`rem:grh_scope`) tracing the exact 4-step chain (`Statements.lean:L10–12` $\to$ `GrhProgressionError.lean:L3897–3906` $\to$ `Task73ba2e7b574_base.lean:L24933–24938` calling `Main.LFunction_eq_zero_re` $\to$ `ChenBridgeImpl.lean:L3192–3405` populating the 5 GRH fields of `ChenGrhInputs`, while the other 10 fields and all 8 fields of `Step4ExtraInputs` are unconditional). Explicitly clarified why the paper treats the result strictly as conditional on GRH.

### 2.2 Block A1 Audit Findings (`Task73ba2e7b574_base.lean`)

- **P2-4 (Dispersion engine misattribution):** Earlier prose implied the minor-arc off-diagonal bound invoked the analytic large sieve. Source audit (`L5017–8531`) revealed that `AnalyticLargeSieve` is imported *solely* for `parseval`; the Type-II dispersion engine actually uses Cauchy–Schwarz + Fejér/dyadic cosine envelopes (`truncatedInv_le_dyadic_cos` `L5591`) + Weyl quadratic phase differencing (`quadratic_square_le` `L5017`, `quadratic_family_spacing` `L5080`) + rational linear phase spacing (`square_envelope_small` `L6662`, `square_envelope_minor` `L6404`). **Fixed** in §1.3, §4.2, and README.
- **P2-5 (Case B2 misdescription):** Case B2 (`minor_arc_bilinear_mod18_caseB2`, `L13608`) is *not* a $-2$ switched case; it handles the *same* $+2$ shift in the Stage-2 Vaughan strip ($U_{\mathrm{v2}} < n_1 \le N_{\mathrm{thr}}$, $V_{\mathrm{v2}} < n_2 \le N_{\mathrm{thr}}$) with $R_{\mathrm{lvl}} = \min(D_{\mathrm{ros}}, P_{\mathrm{cut,chen}}) \approx (2X)^{0.33268}$, satisfying $0.33268 + 0.66650 + 0.00056 = 0.99974 < 1$ (`caseB2_dim_ev1/2`, `L12446–12572`). **Fixed** in §4.2.
- **P2-6 ($S_2$ definition mismatch):** $S_2$ (`chen10_S2_tail_a/b`, `L20775–20780`, `minor_arc_S2_tail_switched_bound`, `L21437`) is the bilinear *$A_2$-tail* switching sum ($m \in (P_{\mathrm{cut,chen}}, y]$ prime, $n/s(c)$ being $z_{\mathrm{chen}}$-rough), not a general semiprime sum. **Fixed** in Abstract, §4.3, and README.
- **P2-7 ($w_{M_3}$ role mismatch):** $w_{M_3}(2X) = \lceil D_{\mathrm{ros}}^{\mathrm{A1}}(2X)^{2/3} \rceil$ (`L18674`) is the upper Rosser sifting limit on the shifted variable $p = mn - 2$, not an upper cap on $p_2$ (which is partitioned into $K_{e_3}$ geometric shells $V_k = \lfloor y(201/200)^k\rfloor$). **Fixed** in §4.3.
- **P2-8 (Missing exponent budgets for $52\times 10^{-6}$ and $56\times 10^{-6}$ & Brun cap):** Supplemented §4.2–4.3 with the complete step-by-step exponent ledgers ($P_{\mathrm{minor}} = (4X)^{14/10^5}$ $\implies$ squared shell saving $138/10^6$ $\to$ dyadic $r$-shells $124/10^6$ $\to$ square root $62/10^6$ $\to$ Rosser decouple $61/10^6$ $\to$ dyadic box $60/10^6$ $\to$ Vaughan divisor/polylog $53/10^6$ $\to$ Abel/prime powers $52/10^6$; and for $S_2/S_3$: Case A$(-2)$ $60/10^6$ $\to$ dyadic boxes $58/10^6$ $\to$ $K_{e_3}$ shells $56/10^6$) and exact Brun–Hooley hypothesis $\le C_{\mathrm{fin}} P_1^{34}$ (strengthened to $P_1^{29}$ in interface wrappers `L25128, L25170`).

### 2.3 Blocks A2–A3 Audit Findings (`DraftChenCramer` through `DraftChenStage3`)

- **P2-9 (`exists_blockBrun5_eventually` prime range):** The geometric-block Brun pre-sieve (`DraftChenCramer.lean:L3324–3328`) acts on the *small* primes $[5, Y_{\mathrm{cram}}(N)]$ (cutoff $D_{\mathrm{lim}} \le (2N)^{1/100}$, tail error $\le 10^{-22}$), while Bonferroni truncations $(k_1, k_2) \in \{(76,76),(76,77),(77,76)\}$ act on $(Y_{\mathrm{cram}}(N), Z_{\mathrm{cram}}(N)]$. **Fixed** in §5.
- **P2-10 (Right-endpoint vs midpoint phase freezing):** `major_arc_block_phase_reduce` (`DraftChenStage2D.lean:L3094–3214`) freezes $e(\beta p)$ at the *right endpoint* $U_t$ of each subblock $B_t = (L_t, U_t]$ (not the midpoint), with variation $\le 2\pi|\beta|(U_t - p) \le 100(2N)^{-1/10000}$. **Fixed** in §6.1.
- **P2-11 (Two distinct $D_b$ parameters):** Block A1 uses $D_b^{\mathrm{A1}}(x) = \lfloor x^{1/2000}\rfloor$ (`Task73_base:L18672`), whereas Blocks A2–A4 use $D_b^{\mathrm{A2}}(N) = \lfloor (2N)^{16/10000}\rfloor$ (`DraftChenStep4:L1050`), with `stage1_major_bound` (`L4225–4251`) using the loose cap $D_b^{\mathrm{A2}} \le x^{19/10000}$ to obtain GRH major-arc error $x^{0.9996012} \le x^{1-516/10^7}$. **Fixed** in §2.3, §6.1, Fig. 2, and Appendix A.
- **P2-12 (Non-coprime fiber bound & `SqErr` distinction):** Clarified `noncoprime_adm_q0_sum_le` (`DraftChenStage2D.lean:L2566–2576`) giving $O((2N)^{-55/10^6}\log^2(2N))$ and total major-arc error $\le (2N)^{1-53/10^6}$, and distinguished Block A1's unnormalized `sqErrIndR` (`L27726`, $\le 4(2X)^{7/8}$) from Block A4's normalized `SqErr` (`DraftChenStage2C.lean:L81–86, L164`, $\le (2N)^{1-515/10^7}$). **Fixed** in §4.4 and §6.1.
- **P2-13 (Complete $514\times 10^{-7} \to 10^{-4}$ exponent budget):** Added §6.3 (Lemma 6.3, `markov_bessel_card_linear`, `DraftChenFinal2.lean:L1898–2005`) proving explicitly how the squared Fourier surplus $2\times 514\times 10^{-7} - 10^{-4} = 2.8\times 10^{-6}$ is allocated: $0.2\times 10^{-6}$ (`stage_all_fourier_bound` $514\to 513$), $0.6\times 10^{-6}$ (rounding $513\to 510$), $0.8\times 10^{-6}$ ($W_5(Z_{\mathrm{cram}})^4 \le (2N)^{8/10^7}$), and $1.2\times 10^{-6}$ ($16\cdot 144/\varepsilon^2$ and powers of $2$), yielding $|E| \le \frac{1}{16} N^{1-10^{-4}}$.

### 2.4 Block A4 Audit Findings (`ChenBridgeImpl` through `Task73ba2e7b574babbaab3c31cf`)

- **P2-14 (Numerical typo in $a_2$):** Previous paper wrote $a_2 \approx 1.62057$. Exact value at $s_0 = 496/125 = 3.968$ is $a_2 = \frac{2e^\gamma}{3.968}\ln(371/61) = 1.62067553\dots \approx 1.62068$. **Fixed** in §7.2 (EN & ZH).
- **P2-15 (Origin of $-135/10^5$ in $R_{A_2,\mathrm{cut}}$ and $+45/10^4$ tail cost):** Previous draft did not explain why $R_{A_2}$ saved $2e^\gamma\cdot\frac{135}{10^5}$. Source audit (`DraftChenStage2C.lean:L2062, L6805, L7307, L7423, L7567` and `DraftChenFinal1.lean:L1490, L2037`) showed this comes from truncating $p_1$ at $P_{\mathrm{cut,chen}} = \lfloor(2N)^{33268/10^5}\rfloor < \lfloor(2N)^{1/3}\rfloor$ (saving $\ge 1459/10^6$ via `chen_A2_tail_mertens_lb`, netting $\ge 135/10^5$ after slack absorption) and moving the excised tail into $\mathrm{tailSplit}_{\mathrm{sieved}}$ (costing $\le \frac{197}{10^5}\cdot\frac{228}{100} = 0.0044916 \le \frac{45}{10000}$). **Fixed** in Proposition 7.1 and §7.2.
- **P2-16 ($R_{M_3,\mathrm{main}}$ level and Mertens ratio):** Clarified that $R_{M_3,\mathrm{main}}$ uses $D'_{M_3} = \lfloor(2N)^{490/1000}\rfloor$ and $w'_{M_3} = \lceil(D'_{M_3})^{2/3}\rceil$ (so $s = 3/2$, $F(3/2) = \frac{4}{3}e^\gamma$), multiplied by the Mertens ratio $W_5(z_{\mathrm{chen}}-1)/W_5(w'_{M_3}-1) \le \frac{300}{784}(1 + \frac{1}{5000})$ to give $(\frac{2}{3}+10^{-6})\cdot\frac{300}{784}(1+\frac{1}{5000}) = 0.255153\dots \le \frac{2501}{9800}$ (`DraftChenFinal1.lean:L413, L2068`). **Fixed** in Proposition 7.1.
- **P2-17 (Triple-integral cubic Taylor certificate):** Documented the exact piecewise cubic bound $\ln(1+y) \le y - \frac{y^2}{2} + \frac{y^3}{3}$ (`Final1:L73`) split at $u = 2/9$ around $c = 3/2$ ($\le 0.275404$, exact $0.275398$) and $c = 7/6$ ($\le 0.087705$, exact $0.087686$), giving total $\le 0.36311$ (exact $0.363084$) and $\log(2N) w_{M_3,\mathrm{sm}} \le 3632/10000$. **Fixed** in Proposition 7.1.
- **P2-18 (Exact vs Lean-certified net sieve margin):** Distinguished the exact real excess $+0.00124757\,W_5(Y_{\mathrm{mid}}-1)$ (`+0.976314 - 0.807933 - 0.167133`) from Lean's elementary rational certificate ($e^\gamma \ge 1.73$, $\ln(371/125) \ge 1.08782$, $\ln(371/61) \le 1.80543$) giving $+0.00110785 > 11/10000 = 0.00110$, and documented the $(1 \mp 2\cdot 10^{-15})$ factors from `w_N_bounds_ev4` (`DraftChenStage2.lean:L3361`). **Fixed** in Theorem 7.2 and Fig. 4(a).
- **P2-19 ($K = 32000$ proof mechanism & middle-prime Brun sieve):** Corrected the derivation of $K = 32000$ (`F_chen_le_32000_pairModel`, `DraftChenFinal3.lean:L159–221`): it requires *no* Brun sieve, following directly from $W_5(Z_{\mathrm{cram}}) \ge \frac{1}{1500}\log(2N)$ and $W_5(z_{\mathrm{chen}}-1)/W_5(Z_{\mathrm{cram}}) \le 62.625 \le 64$, hence $\log(2N)W_5(z_{\mathrm{chen}}-1) \le 1500\cdot 64\,W_5(Z_{\mathrm{cram}})^2 = 32000\,\mu_{N,c}(p)$. Also corrected `mid_centered_fourier_bound` (`DraftChenFinal2.lean:L1638`) to state it is a *uniform $L^\infty(\mathbb{T})$* bound (converted to $|E| \le \frac{1}{16}N^{1-10^{-4}}$ via Lemma 6.3). **Fixed** in §7.3.
- **P2-20 (Complete quantitative positivity budget & ascending dyadic chaining):** Added Table 1 (`tab:positivity`) in §7.3 giving the exact breakdown of `hTrans_final` (12 error terms summing to $9.8292\times 10^{-13} < 11/10^{13}$, 6 internal exceptional sets $\le \frac{3}{2} N^{1-10^{-4}} \le 2 N^{1-10^{-4}}$) and `chen_chaining_final` (4 merged exceptional sets $\le 6 N^{1-10^{-4}}$; main term $+4.7524000\times 10^{-8}$ minus 4 errors $3.5201103\times 10^{-8}$ leaving $+1.2322897\times 10^{-8}\, N\mathfrak{S}_5(m) > 0$). Also corrected §8 to match Lean's *ascending* dyadic cover $(N_* 2^j, 2(N_* 2^j)]$ ($0 \le j < \lfloor\log_2(M/N_*)\rfloor + 1$).
- **P2-21 (External dependency count):** Previous Section 9 listed 7 community modules and omitted the transitive dependency `Conjectures.Goldbach.RoughFifthMass` (imported via `Taske724d7d203de1af512de02c5`) and the fact that `Task1a7e94ca94d6edbbbfe77fd8` is imported in headers but unused by `chen_goldbach_final`. **Fixed** in §9.1, `README.md`, and `lean/README.md`.

### 2.5 P3 Fixes (Figures, References, Typography)

- **P3-1:** Explicitly marked Figure 3 (`fig3_circle_bilinear.pdf`) as *Schematic illustration* in both its in-figure labels and LaTeX caption, clarifying that only the horizontal dashed floors represent proved bounds.
- **P3-2:** Rebuilt Figure 4(a) (`fig4_sieve_margin_footprint.pdf`) to display both exact real excess ($+12.48\times 10^{-4}$) and Lean rational certificate ($+11.08\times 10^{-4}$) against the certified floor $+11\times 10^{-4}$ without label overlap; updated Figure 1–2 parameter labels (`D_b^{A1}` vs `D_b^{A2}`, `P_1^{A1}` vs `Y_mid`, `D_{mid}`, `P_{cut,chen}`).
- **P3-3:** Independently verified all 12 bibliography entries in `paper/references.bib` (including `GrimmeltTeravainen2025` = `arXiv:2508.16400`, `Pintz2018` = `arXiv:1804.09084`, `Chen1973` Scientia Sinica 16 pp. 157–176, `MontgomeryVaughan1975` Acta Arith. 27 pp. 353–370, `Vaughan1977` C. R. Acad. Sci. Paris 285 A981–A983, `Green2005` Ann. Math. 161 pp. 1609–1636).
- **P3-4:** Added `\usepackage{xurl}` and `tabularx` pagination adjustments in both `paper/main.tex` (26 pp.) and `paper/main_zh.tex` (22 pp.), achieving **0 `Overfull \hbox`** and **0 undefined references/citations** in both PDFs, visually verified on rendered pages.
- **P3-5:** Updated §9.1 in both `main.tex` and `main_zh.tex` so the Lean build protocol description matches the exact verification procedure executed below.

---

## 3. Target Statement & Edge-Case Consistency Audit

The Lean target theorem (`lean/Conjectures/Cuts/Task73ba2e7b574babbaab3c31cf.lean:L28`) is:

```lean
theorem Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf :
  (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧
    ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 →
      ↑{x4 ∈ Finset.Icc (4 : ℕ) (x2 / (2 : ℕ)) |
        Even x4 ∧ ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)),
          ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧
            ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧
            ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)
      }.card ≤ x1 * ↑x2 ^ ((1 : ℝ) - (1 / 10000 : ℝ)))
```

Audit checklist against all standard formalization failure modes:

| Failure Mode Checked | Audit Result |
| :--- | :--- |
| Definition substitution / weakening | **Pass.** Exact equivalence with Theorem 1.2 Eq. (1.4); Eq. (1.3) follows via $X \mapsto 2X$ ($C = 2^{1-10^{-4}} C'$). |
| Natural-number subtraction underflow (`x4 - x5`) | **Pass.** `x5 ∈ Finset.range (x4 + 1)` enforces $0 \le x_5 \le x_4$, so $x_5 + (x_4 - x_5) = x_4$ without underflow. |
| Prime-factor multiplicity (`primeFactorsList.length` vs $\Omega$) | **Pass.** Since `3 < p` and `Nat.Prime p` and `¬ 9 ∣ (p+2)`, $(p+2)/\gcd(3,p+2) \ge 5 \ge 1$; `Nat.primeFactorsList` counts prime factors with multiplicity and never hits the $0$ edge case. |
| Forced-three divisor (`if 3 ∣ p+2 then 3 else 1`) | **Pass.** Since $3$ is prime, this equals $\gcd(3, p+2)$ for every $p \in \mathbb{N}$, and divides $p+2$ exactly. |
| Vacuity / empty-set trap | **Pass.** `x2 ≥ 2` ranges over all $\mathbb{N}$; for $x_2 \ge 8$, `Finset.Icc 4 (x2 / 2)` is nonempty and grows as $\lfloor x_2/2\rfloor - 3$. |
| Circular dependency | **Pass.** Module DAG is strictly acyclic across all 18 files (`Task73_base` $\to$ `DraftChen*` $\to$ `ChenBridgeImpl` $\to$ `DraftChenFinal1..3` $\to$ `Task73...`). |
| Unverified external theorem dependency | **Explicitly documented.** See Section 4 below regarding `Main.LFunction_eq_zero_re` (`lsernau/grh-lean`). |

---

## 4. Complete GRH Dependency Chain Audit

1. **Exact GRH Statement (`Statements.lean:L10–12`, imports only `Mathlib`):**
   ```lean
   def DirichletLZerosOnLine : Prop :=
     ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
       0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
   ```
   Matches the mathematical Generalized Riemann Hypothesis for all Dirichlet $L$-functions verbatim.
2. **Conditional Progression Error (`Conjectures/Goldbach/GrhProgressionError.lean:L3897–3906`, imports only `Mathlib`):**
   Proves `∃ C > 0, ∀ q a X, 0 < q → Coprime a q → 2 ≤ X → |ψ(X; q, a) - X/φ(q)| ≤ C √X log²(2qX)` **explicitly conditional** on `DirichletLZerosOnLine`.
3. **Single Upstream GRH Discharge Point (`Task73ba2e7b574_base.lean:L24933–24938`):**
   ```lean
   theorem grh_progression_bound : ... :=
     Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
   ```
   where `Main.LFunction_eq_zero_re : DirichletLZerosOnLine` (`Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean:L17`) is bundled in `goldbach-proofs@23bf681cc35a73951b23e4b2a6fa753f536b5881` (`-- The proof is Levent Alpöge's, with Claude.`).
4. **Interface Bridge (`ChenBridgeImpl.lean:L3192–3405`):**
   Uses `grh_progression_bound` solely to populate the 5 GRH fields (`grh_C`, `grh_C_pos`, `grh_prog`, `grh_prime_twisted`, `grh_triple_twisted`) of `ChenGrhInputs`; the remaining 10 fields of `ChenGrhInputs` and all 8 fields of `Step4ExtraInputs` are unconditional.

**Conclusion on GRH:** Replacing `LFunction_eq_zero_re` at `Task73ba2e7b574_base.lean:L24938` with an explicit `(hGRH : DirichletLZerosOnLine)` parameter converts the entire 18-module formalization into a purely conditional Lean theorem without altering a single proof step.

---

## 5. Independent Quantitative Verification of Sieve & Positivity Arithmetic

Independent Python double-precision checks (matching Lean's rational certificates):

- $s_0 = 496/125 = 3.968$, $e^\gamma = 1.78107242$, $\ln(371/125) = 1.08788833$, $\ln(371/61) = 1.80532820$.
- $a_1 = 0.97661688$, $a_2 = 1.62067553$.
- Triple integral $\int_{1/8}^{1/3}\frac{\ln(2-3u)}{u(1-u)}\,du$: $[1/8, 2/9] = 0.27539788 \le 0.275404$; $[2/9, 1/3] = 0.08768585 \le 0.087705$; total $= 0.36308373 \le 0.36311 < 3632/10000$.
- Net sieve margin relative to $W_5(Y_{\mathrm{mid}}-1)$:
  - Exact real: $+0.97631413 - 0.80793332 - 0.16713324 = \mathbf{+0.00124757}$.
  - Lean rational certificate ($e^\gamma \ge 1.73$, $\ln(371/125) \ge 1.08782$, $\ln(371/61) \le 1.80543$): $2\cdot 1.73\cdot 0.0003201892 = \mathbf{+0.00110785} > \frac{11}{10000} = 0.00110$.
- Final convolution positivity budget ($\kappa = 109/100000$, $c_0 = 1/25$, $K = 32000$):
  - Main term: $\kappa^2 c_0 = +4.7524000\times 10^{-8}\, N\mathfrak{S}_5(m)$.
  - Error 1 ($E_1$, $|E_1| \le 2 N^{1-10^{-4}}$): $-\frac{11}{10^{13}}(32001) = -3.5201100\times 10^{-8}\, N\mathfrak{S}_5(m)$.
  - Error 2 ($E_2$, $|E_2| \le 2 N^{1-10^{-4}}$): $-\kappa\cdot\frac{11}{10^{13}}(2) = -2.3980000\times 10^{-15}\, N\mathfrak{S}_5(m)$.
  - Error 3 ($E_3$, $|E_3| \le N^{1-10^{-4}}$): $-\kappa^2\cdot 10^{-10}(2) = -2.3762000\times 10^{-16}\, N\mathfrak{S}_5(m)$.
  - Error 4 ($E_4$, $|E_4| \le N^{1-10^{-4}}$): $-\kappa^2\cdot 10^{-10}(2) = -2.3762000\times 10^{-16}\, N\mathfrak{S}_5(m)$.
  - **Surviving net surplus:** $\mathbf{+1.2322897\times 10^{-8}\, N\mathfrak{S}_5(m) > 0}$ outside $|E| \le 6 N^{1-10^{-4}}$.

---

## 6. Independent Machine Verification & Static Audit

### 6.1 Static Source, Guard, and Import Audit (All 18 Archived Modules)

- **Files verified:** 18 `.lean` modules in `lean/Conjectures/Cuts/`, total `6,779,300` bytes (`6.465 MiB`).
- **SHA256 verification:** `0` mismatches against `lean/metadata/ARCHIVE_MANIFEST.md` and `goldbach-work` build tree (including updated `DraftChenFinal3.lean`, `131,580 B`, SHA256 `fd61e3abe100162f...`).
- **Upstream baseline integrity:** `git diff 23bf681cc35a73951b23e4b2a6fa753f536b5881 -- lean/Migrated lean/Conjectures/Goldbach lean/lakefile.toml lean/lake-manifest.json lean/lean-toolchain lean/Conjectures/Cuts/Task1a7e94ca94d6edbbbfe77fd8.lean lean/Conjectures/Cuts/Taske501a766669a89fff4ee44e7.lean lean/Conjectures/Cuts/Taske724d7d203de1af512de02c5.lean` returned **`0` lines**.
- **Forbidden/escape-hatch scan (comment-stripped & native `goldbach._GUARD_FORBIDDEN`):**
  - `sorry`: **0** | `admit`: **0** | `axiom`: **0** | `native_decide`: **0**
  - `unsafe`: **0** | `implemented_by`: **0** | `extern`: **0** | `opaque`: **0** | `partial`: **0**
  - `goldbach._GUARD_FORBIDDEN` matches: **78**, **all 78** are whitelisted local `set_option maxHeartbeats ... in` directives (`0` non-whitelisted violations).
- **Exact external import closure:** `Mathlib`, `Statements`, `Main`, plus 7 direct community modules (`GrhProgressionError`, `AnalyticLargeSieve`, `FareyInitialSieveLower`, `UnconditionalMinorFiveSixths`, `Taske501a766669a89fff4ee44e7`, `Taske724d7d203de1af512de02c5`, `Task1a7e94ca94d6edbbbfe77fd8`) and 1 transitive community module (`RoughFifthMass` via `Taske724d7d203de1af512de02c5`).
- **Kernel-reachable closure (`ScratchKernelClosure.tsv`):** `4,928` kernel constants (`1,012` top-level source declarations), `4,734,199` bytes (`4.515 MiB`).

### 6.2 Live From-Scratch Rebuild & `#print axioms` Verification

1. **Initial from-scratch rebuild (`audit/lean_build_verification.log`, 54m 26s, `LEAN_NUM_THREADS=2`):**
   After deleting all 18 target `.olean` and `.ir` files on the zero-diff upstream baseline `23bf681cc35a73951b23e4b2a6fa753f536b5881`, the first 16 modules built cleanly from scratch:
   - `DraftChen10` (80s), `DraftChen10Stage1` (529s), `Task73ba2e7b574_base` (610s), `DraftChenCramer` (97s), `DraftChenMain` (124s), `DraftChenTail` (83s), `DraftChenStep4` (185s), `DraftChenStage2` (147s), `DraftChenStage3` (75s), `DraftChenStage2C` (125s), `ChenBridgeImpl` (449s), `DraftChenStage2D` (266s), `DraftChenStage2E` (512s), `DraftChenFinal1` (547s), `DraftChenFinal2` (170s), `DraftChenFinalBrun` (80s).
   - Module 17 (`DraftChenFinal3.lean:1747:55`) failed (`EXIT=1`) because a prior unbuilt guard-cleanup edit had replaced `_root_.pow_succ'` with `pow_succ'` (shadowed by `Nat.pow_succ'`) on the real power `(2 ^ α) ^ (J - 1 + 1)`.
2. **Minimal fix & final build pass (`audit/lean_build_final_pass.log`, 4m 35s):**
   Replaced `pow_succ'` at `DraftChenFinal3.lean:L1747` with `pow_succ` followed by `ring` (zero change to any theorem statement or assumption, `+12 B`). Re-running `LEAN_NUM_THREADS=2 lake build Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf` built `DraftChenFinal3` and `Task73ba2e7b574babbaab3c31cf` (38s) with **`EXIT=0` (`Build completed successfully (19907 jobs).`)**.
3. **Kernel axiom & type audit (`audit/lean_axiom_audit.log`, `EXIT=0`):**
   ```text
   'Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf' depends on axioms: [propext, Classical.choice, Quot.sound]
   'Conjectures.Goldbach.GrhProgressionError' depends on axioms: [propext, Classical.choice, Quot.sound]
   'LFunction_eq_zero_re' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
   The printed type of `@Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf` matches Theorem 1.2 Eq. (1.4) verbatim.

---

## 7. Open Mathematical Problems & Verification Limitations

1. **Unconditional removal of GRH:** Removing the GRH assumption for forced-three Chen pairs across all even residue classes (analogous to Grimmelt–Teräväinen's unconditional proof for $n \equiv 4 \pmod 6$) remains open in this codebase; it would require replacing the major-arc GRH progression bound by a zero-density + Siegel-zero / Deuring–Heilbronn exceptional-character analysis over all moduli modulo $18$.
2. **Classical Chen primes in $n \equiv 0, 2 \pmod 6$:** Proving an exceptional-set bound for sums of two *classical* Chen primes in $n \equiv 0, 2 \pmod 6$ requires positive density of classical Chen primes in $p \equiv 1 \pmod 6$, i.e. simultaneously prime $p$ and $(p+2)/3$—an open twin-prime-type problem.
3. **Upstream `lsernau/grh-lean` (`grh_show_term`) audit boundary:** Our independent verification compiled and checked our 18 modules from scratch against the pinned `goldbach-proofs@23bf681c` upstream `.olean` cache (0 upstream diffs) and confirmed `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`. However, we did **not** perform a line-by-line mathematical peer audit of the 803-file (~434k-line) upstream `grh_show_term` library or rebuild all 19,000+ upstream Mathlib/`grh_show_term` targets from zero on a separate machine. Accordingly, this report certifies Theorem 1.2 strictly as a **conditional theorem under GRH**, with a machine-checked Lean 4 proof of the entire conditional implication.
4. **Effective threshold $N_0$:** Because several asymptotic inequalities (`Filter.Eventually`) in `DraftChen*` are existential rather than numerically effective, the constant $C$ in Theorem 1.2 is ineffective as stated.
