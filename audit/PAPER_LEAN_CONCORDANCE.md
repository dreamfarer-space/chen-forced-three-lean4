# Paper–Lean 4 Exact Theorem, Equation, and Parameter Concordance

- **Repository:** `dreamfarer-space/chen-forced-three-lean4`
- **Lean / Mathlib Toolchain:** Lean `4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Pinned Upstream Baseline:** `CGandGameEngineLearner/goldbach-proofs` commit `23bf681cc35a73951b23e4b2a6fa753f536b5881`
- **Target Theorem:** `Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf` (`lean/Conjectures/Cuts/Task73ba2e7b574babbaab3c31cf.lean:L28`)

All line numbers below were machine-checked directly against the 18 archived `.lean` files in `lean/Conjectures/Cuts/` and the pinned upstream files in `goldbach-proofs@23bf681c`.

---

## 1. Theorem, Proposition, Lemma, and Key Equation Concordance

| Paper Result / Formula | Lean 4 Identifier | Source File & Line | Key Preconditions / Interfaces | Verification Status |
| :--- | :--- | :--- | :--- | :--- |
| Def. 1.1 (`\mathcal{C}^*`), Eq. (1.1) | inline predicate in `Task73ba2e7b574babbaab3c31cf` | `Task73ba2e7b574babbaab3c31cf.lean:L28` | `3 < p`, `Nat.Prime p`, `¬ 9 ∣ p+2`, `((p+2)/(if 3∣p+2 then 3 else 1)).primeFactorsList.length ≤ 2` | Verified (exact match; quotient $\ge 5$) |
| Def. of GRH (§1.2, Rem. 1.4) | `DirichletLZerosOnLine` | `Migrated/lsernau/grh-lean/grh_show_term/src/Statements.lean` | Mathlib `DirichletCharacter.LFunction`, $N \ge 1$, $0 < \operatorname{Re}(s) < 1$ | Verified (upstream definition; exact GRH) |
| Eq. (1.5) (GRH progression bound) | `GrhProgressionError` | `Conjectures/Goldbach/GrhProgressionError.lean:L3897` | Explicitly parameterized by `DirichletLZerosOnLine` | Verified (upstream, conditional on GRH) |
| Upstream GRH discharge (§1.2, Rem. 1.4) | `grh_progression_bound` | `Task73ba2e7b574_base.lean:L24933` | Calls `Main.LFunction_eq_zero_re` (`grh_show_term`) at `L24938` | Verified in Lean (discharged via external unaudited GRH; treated conditionally in paper) |
| Eq. (2.2) (`\mathfrak{S}_5(m) \ge 1`) | `singSeries5_ge_one` | `DraftChenCramer.lean:L3716` | All $m \in \mathbb{N}$ | Verified (unconditional) |
| Lem. 2.1 (mod 18 arithmetic & 9 pairings) | `Taske501a766669a89fff4ee44e7` / `chen_goldbach_final` | `DraftChenFinal3.lean:L1546–1782` | $c \in R_{18} = \{1,5,11,13,17\}$ | Verified (unconditional) |
| Eq. (2.5)–(2.6) (`\mathfrak{M}(X)`, `\mathfrak{m}(X)`) | `Q_arc`, `Q_width`, `IsMajorArc` | `Task73ba2e7b574_base.lean:L4848–4852` | $Q_{\mathrm{arc}} = Q_{\mathrm{width}} = \lceil X^{17/10000}\rceil$ | Verified (unconditional) |
| §3 Interface 1 (15 fields) | `ChenGrhInputs` | `DraftChenMain.lean:L5395–5557` | 5 GRH fields + 10 unconditional analytic/sieve fields | Verified (interface structure) |
| §3 Interface 2 (8 fields) | `Step4ExtraInputs` | `DraftChenStep4.lean:L14–223` | All 8 fields unconditional | Verified (interface structure) |
| §3 Interface instantiation | `chenGrhInputs_impl`, `step4ExtraInputs_impl` | `ChenBridgeImpl.lean:L3192, L3524` | Discharges 5 GRH fields from `grh_progression_bound`; 18 others unconditional | Verified (cond. GRH in paper) |
| Eq. (4.1) (Dirichlet approx on `\mathfrak{m}`) | `minor_arc_dirichlet` | `Task73ba2e7b574_base.lean:L4856` | $\alpha \in \mathfrak{m}(X)$, $1 \le Q_w \le X$ | Verified (unconditional) |
| §4.2 Rosser capacity & well-factorability | `capacity`, `partition_factors`, `greedySplit` | `Task73ba2e7b574_base.lean:L6831, L6835, L9549` | Alternating Rosser admissibility (`L6862, L11882, L11926`) | Verified (unconditional) |
| §4.2 Type-I linear bound | `minor_arc_factored_typeI`, `minor_arc_rosser_typeI` | `Task73ba2e7b574_base.lean:L9076, L13995` | $A \le A_I = \lfloor (2X)^{0.494}\rfloor$, $D_{\mathrm{ros}} \le 2(2X)^{0.496}$ | Verified (unconditional) |
| §4.2 Type-II Case A / Case B2 | `minor_arc_bilinear_mod18_caseA`, `minor_arc_bilinear_mod18_caseB2` | `Task73ba2e7b574_base.lean:L13481, L13608` | Weyl/Fejér dispersion (`L5017–8531`), $+2$ shift mod $18$ | Verified (unconditional) |
| Thm. 4.1, Eq. (4.2) (sieved primes minor arc) | `minor_arc_sieved_prime_sum` | `Task73ba2e7b574_base.lean:L17502` | $K_{\max}$, `capacity`, $D_{\mathrm{ros}} \le 2(2X)^{0.496}$, $D_b \le (2X)^{16/10^4}$ | Verified (unconditional; saving $52\times 10^{-6}$) |
| §4.3 Switched Case A($-2$) | `minor_arc_bilinear_mod18_caseA_minusTwo` | `Task73ba2e7b574_base.lean:L18176` | $-2$ shift mod $18$, saving $60\times 10^{-6}$ per dyadic box | Verified (unconditional) |
| Thm. 4.2, Eq. (4.3) ($S_2$ switched bound) | `minor_arc_S2_tail_switched_bound` | `Task73ba2e7b574_base.lean:L21437` | Brun–Hooley product $\le C_{\mathrm{fin}} P_1^{34}$ | Verified (unconditional; saving $56\times 10^{-6}$) |
| Thm. 4.2, Eq. (4.3) ($S_3$ switched bound) | `minor_arc_S3_switched_bound` | `Task73ba2e7b574_base.lean:L21570` | Brun–Hooley product $\le C_{\mathrm{fin}} P_1^{34}$, $K_{e_3}$ shells | Verified (unconditional; saving $56\times 10^{-6}$) |
| Lem. 4.3 (rough non-squarefree count) | `card_rough_not_squarefree_le` | `Task73ba2e7b574_base.lean:L23922` | $2 \le z \le M$ | Verified (unconditional) |
| Lem. 4.3(i) (unnormalized `sqErrIndR`) | `norm_expSum_sqErrIndR_le` | `Task73ba2e7b574_base.lean:L27726` | $q+2 \le 2X$ on $(L, U]$ | Verified (unconditional; $\le 4(2X)^{7/8}$) |
| Lem. 4.3(ii), Eq. (4.4) (normalized `SqErr`) | `sqErr_fourier_bound` | `DraftChenStage2C.lean:L164` | Large $N$, $c \in R_{18}$ | Verified (unconditional; $\le (2N)^{1 - 515/10^7}$) |
| Def. 5.1, Eq. (5.1)–(5.2) (Cramér models) | `pairModel`, `smallPairModel` | `DraftChenCramer.lean:L258, L263` | $Z_{\mathrm{cram}} = \lceil (2N)^{20/10^4}\rceil$, $Y_{\mathrm{cram}} = \lceil (2N)^{8/10^5}\rceil$ | Verified (unconditional) |
| Eq. (5.4) (coarse convolution lower bound) | `smallPairModel_conv_lower` | `DraftChenMain.lean:L3257` | Large $N$, $m \in (N,2N]$, $m \equiv c_1+c_2 \pmod{18}$ | Verified (unconditional; $c_0 = 1/25$) |
| Lem. 5.2, Eq. (5.5) (Bessel inequality) | `bessel_boxConvOn`, `bessel_boxConv` | `DraftChenCramer.lean:L179, L234` | $S \subseteq (N, 2N]$, $\|\mathcal{F}_{I_N}(f)\|_\infty \le B$ | Verified (unconditional; fixed `=` $\to$ `\le`) |
| §5 Small-prime Brun pre-sieve | `exists_blockBrun5_eventually` | `DraftChenCramer.lean:L3324` | Primes $[5, Y_{\mathrm{cram}}(N)]$, $D_{\mathrm{lim}} \le (2N)^{1/100}$ | Verified (unconditional) |
| §5 Pre-sieved middle Fourier bound | `presieved_middle_fourier_bound` | `DraftChenMain.lean:L570` | $(k_1, k_2) \in \{(76,76),(76,77),(77,76)\}$ | Verified (unconditional; $\le (2N)^{1-75/10^6}$) |
| Thm. 5.3, Eq. (5.6) (frozen-test transfer) | `cramer_on_frozen_test` | `DraftChenMain.lean:L1827` | $0 \le h \le K \mu_{N,c_2}$ on $I_N$ | Verified (unconditional; $|E| \le N^{1-10^{-4}}$) |
| §6.1 Right-endpoint phase freezing | `major_arc_block_phase_reduce` | `DraftChenStage2D.lean:L3094` | $\alpha \in \mathfrak{M}(N)$, right-frozen $U_t$ | Verified (unconditional) |
| §6.1 Non-coprime divisor fibers | `card_fiber_lcm_le`, `noncoprime_adm_q0_sum_le` | `DraftChenStage2D.lean:L2351, L2566` | $1 \le q_0 \le Q_{\mathrm{arc}}(N)$, $p \ge Y_{\mathrm{mid}}(N)$ | Verified (unconditional; $O(Y_{\mathrm{mid}}^{-1}\log^2 N)$) |
| §6.1 Stage-1 GRH major-arc bound | `stage1_major_bound` | `DraftChenStep4.lean:L2892` (used `L4225–4251`) | `ChenGrhInputs`, $D_b^{\mathrm{A2}} \le (2N)^{19/10^4}$ | Verified (cond. GRH; $x^{0.9996012}$) |
| Prop. 6.1, Eq. (6.1) (Stage 1 $A_1$) | `stage1_fourier_bound` | `DraftChenStep4.lean:L4273` | `ChenGrhInputs`, `Step4ExtraInputs` | Verified (cond. GRH; $515\times 10^{-7}$) |
| Prop. 6.1, Eq. (6.2) (Stage 2 $G_2$) | `stage2_G2_fourier_bound` | `DraftChenStage2.lean:L6881` | $|w_b| \le C_b$, both interfaces | Verified (cond. GRH; $515\times 10^{-7}$) |
| Prop. 6.1, Eq. (6.3) (Stage 2 $A_2$) | `stage2_A2_fourier_bound` | `DraftChenStage2C.lean:L6167` | `ChenGrhInputs`, `Step4ExtraInputs` | Verified (cond. GRH; $5148\times 10^{-8}$) |
| Thm. 6.2, Eq. (6.4) (Stage 2 $M_3$) | `stage2_M3_fourier_bound` | `DraftChenStage2E.lean:L5405` | `ChenGrhInputs`, `Step4ExtraInputs` | Verified (cond. GRH; $514\times 10^{-7}$) |
| Thm. 6.2, Eq. (6.5) (Stage 2 tail) | `stage2_tail_fourier_bound` | `DraftChenStage2E.lean:L6455` | `ChenGrhInputs`, `Step4ExtraInputs` | Verified (cond. GRH; $514\times 10^{-7}$) |
| Thm. 6.2, Eq. (6.6) ($A_1 - S_{\mathrm{cram}}$) | `stage12_cram_fourier_bound` | `DraftChenStage3.lean:L155` | `ChenGrhInputs`, `Step4ExtraInputs` | Verified (cond. GRH; $514\times 10^{-7}$) |
| Thm. 6.2, Eq. (6.7) (total switching) | `stage_all_fourier_bound` | `DraftChenFinal1.lean:L23` | `ChenBridgeImpl` | Verified (cond. GRH; $513\times 10^{-7}$) |
| Lem. 6.3 ($514\times 10^{-7} \to 10^{-4}$ budget) | `markov_bessel_card_linear` | `DraftChenFinal2.lean:L1898` | $\|\mathcal{F}_{I_N}(f)\|_\infty \le (2N)^{1-51/10^6}$, $\varepsilon > 0$ | Verified (unconditional; $|E| \le \frac{1}{16}N^{1-10^{-4}}$) |
| Eq. (7.1) (pointwise 4-layer switch) | `W_sieved_le_F_chen` | `DraftChenStage2C.lean:L1844` | Large $N$, $c \in R_{18}$ | Verified (unconditional) |
| Prop. 7.1, Eq. (7.4) ($R_{\mathrm{main}}$ lower) | `R_main_sharp_lower` | `DraftChenFinal1.lean:L1962` | Uses `chen_A1_density_lower` (`Base:L2067`) & Euler prod. | Verified (unconditional) |
| Prop. 7.1, Eq. (7.5) ($R_{A_2,\mathrm{cut}}$ upper) | `chen_A2_cut_upper`, `R_A2_cut_sharp_upper` | `DraftChenStage2C.lean:L7567`, `Final1.lean:L2037` | Uses `chen_A2_tail_mertens_lb` (`Stage2C:L6805, L7470`) | Verified (unconditional) |
| Prop. 7.1, Eq. (7.6) ($R_{M_3,\mathrm{main}}$ upper) | `R_M3_main_sharp_upper` | `DraftChenFinal1.lean:L2068` | $D'_{M_3} = \lfloor(2N)^{0.49}\rfloor$, $s=3/2$, Mertens ratio | Verified (unconditional) |
| Prop. 7.1, Eq. (7.7) (triple integral & tail) | `I3_exact_integral_upper`, `w_M3_sm_sharp_upper`, `w_tail_sm_sharp_upper` | `DraftChenFinal1.lean:L612, L746, L1490` | $p \in I_N^{\mathrm{hi}}$, cubic log bound (`L73`) | Verified (unconditional; $\frac{3632}{10^4}, \frac{45}{10^4}$) |
| Thm. 7.2, Eq. (7.8) (positive net margin) | `chen_net_margin_ev` | `DraftChenFinal1.lean:L2249` | `w_N_bounds_ev4` (`Stage2:L3361`), rational certificate | Verified (unconditional; $\ge \frac{11}{10000}W_5(Y_{\mathrm{mid}}-1)$) |
| §7.3 Middle-prime uniform Fourier | `mid_centered_fourier_bound` | `DraftChenFinal2.lean:L1638` | $D_{\mathrm{mid}} = \lfloor(2N)^{0.465}\rfloor$, $D_1, D_2 \le (2N)^{45/10^4}$ | Verified (unconditional; $\le C_w^2(2N)^{1-52/10^6}$) |
| Eq. (7.9) ($K = 32000$ Mertens bound) | `F_chen_le_32000_pairModel` | `DraftChenFinal3.lean:L159` | Pure Mertens ratio $1500 \times 64 / 3 = 32000$ | Verified (unconditional) |
| Eq. (7.10) (single-factor transference) | `hTrans_final` | `DraftChenFinal3.lean:L763` | $0 \le h \le K \mu_{N,c_2}$, $\kappa = \frac{109}{10^5}$, err $\frac{11}{10^{13}}$ | Verified (cond. GRH; $|E| \le 2 N^{1-10^{-4}}$) |
| Thm. 3.1, Table 1 (fixed-residue dyadic) | `chen_chaining_final` | `DraftChenFinal3.lean:L1467` | $c_1, c_2 \in R_{18}$; net surplus $+1.232\times 10^{-8} N \mathfrak{S}_5(m)$ | Verified (cond. GRH; $|E| \le 6 N^{1-10^{-4}}$) |
| Thm. 1.2, Eq. (1.4) (Main Theorem) | `chen_goldbach_final` / `Task73ba2e7b574babbaab3c31cf` | `DraftChenFinal3.lean:L1546`, `Task73...lean:L28` | Discharged via `Main` in Lean; conditional on GRH in paper | Verified in Lean (`0 sorry`, standard 3 axioms) |
