import Conjectures.Cuts.DraftChenStage2

namespace CompactCramer

open scoped BigOperators
open Filter Finset Nat Real
open Conjectures.Goldbach AnalyticLargeSieve_aux
open MathlibNt.SieveTheory.LinearSieve

/-! ## Stage 3: Closing `chen_chaining_theorem` and the final Goldbach-Chen bound -/

section Stage3Part1

private lemma rpow_ev_ge (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (2 * (N : ℝ)) ^ δ := by
  let M : ℕ := Nat.ceil (Real.exp ((max C 1) / δ)) + 1
  refine Filter.eventually_atTop.mpr ⟨M, fun N hN => ?_⟩
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hexp_le : Real.exp ((max C 1) / δ) ≤ 2 * (N : ℝ) := by
    have h1 : Real.exp ((max C 1) / δ) ≤ (M : ℝ) := by
      have hc := Nat.le_ceil (Real.exp ((max C 1) / δ))
      have hcast : (Nat.ceil (Real.exp ((max C 1) / δ)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp ((max C 1) / δ)) ≤ M)
      linarith
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog : (max C 1) / δ ≤ Real.log (2 * (N : ℝ)) := by
    rw [← Real.log_exp ((max C 1) / δ)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hmul : max C 1 ≤ δ * Real.log (2 * (N : ℝ)) := (div_le_iff₀' hδ).mp hlog
  have hle_exp : 1 + δ * Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ δ := by
    rw [Real.rpow_def_of_pos h2N_pos, mul_comm (Real.log _)]
    linarith [Real.add_one_le_exp (δ * Real.log (2 * (N : ℝ)))]
  linarith [le_max_left C 1, hmul, hle_exp]

private lemma harmonic_ge_one_sub_log_two (n : ℕ) (hn : 1 ≤ n) :
    1 - Real.log 2 ≤ (harmonic n : ℝ) - Real.log n := by
  -- Use `log(k+1) - log k ≤ 1/k` (`k = 2..n`)? Actually `1/(k+1)` vs `log(k+1) - log k`:
  -- Wait: for `k ≥ 1`, `log ((k+1)/k) ≤ (k+1)/k - 1 = 1/k`.
  -- Summing `k = 2..n` gives `log(n+1) - log 2 ≤ ∑_{k=2}^n 1/k = harmonic n - 1`!
  -- Wait: `harmonic n ≥ harmonic 1 = 1`; for `n = 1`: `1 - log 2 ≤ 1 - 0`.
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have hexp : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.factorial_succ, Nat.cast_mul] at this
      linarith
    rw [← Real.log_exp (7 / 10 : ℝ)]
    exact Real.log_lt_log (by norm_num) hexp
  have hsum : ∑ k ∈ Finset.Ico 2 (n + 1), (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) ≤
      ∑ k ∈ Finset.Ico 2 (n + 1), (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_sub : Real.log ((k + 1 : ℝ) / (k : ℝ)) = Real.log (k + 1 : ℝ) - Real.log (k : ℝ) :=
      Real.log_div (by positivity) hk_pos.ne'
    have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < k + 1) hk_pos)
    have hdiv_sub : (k + 1 : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp; ring
    linarith
  have htel : ∑ k ∈ Finset.Ico 2 (n + 1), (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) =
      Real.log (n + 1 : ℝ) - Real.log 2 := by
    clear hsum
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ihm =>
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 1), ihm]
      push_cast; ring
  have hharm : ∑ k ∈ Finset.Ico 2 (n + 1), (1 : ℝ) / (k : ℝ) = (harmonic n : ℝ) - 1 := by
    clear hsum htel
    induction n, hn using Nat.le_induction with
    | base => simp [harmonic]
    | succ m hm ihm =>
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 1), ihm, harmonic_succ]
      push_cast; ring
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
  linarith

private lemma eulerMascheroniConstant_nonneg : 0 ≤ Real.eulerMascheroniConstant := by
  have hlog2_lt : Real.log 2 < 7 / 10 := by
    have hexp : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.factorial_succ, Nat.cast_mul] at this
      linarith
    rw [← Real.log_exp (7 / 10 : ℝ)]
    exact Real.log_lt_log (by norm_num) hexp
  have hev : ∀ᶠ n : ℕ in atTop, 1 - Real.log 2 ≤ (harmonic n : ℝ) - Real.log n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact harmonic_ge_one_sub_log_two n hn
  have hle : 1 - Real.log 2 ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto Real.tendsto_harmonic_sub_log hev
  linarith

private lemma log_2968_gt_one : (1 : ℝ) < Real.log (2968 / 1000 : ℝ) := by
  have hexp : Real.exp 1 < (2968 / 1000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp

lemma Z_cram_ge_five_and_le_z :
    ∀ᶠ N : ℕ in atTop,
      5 ≤ Z_cram N ∧ Z_cram N + 1 ≤ z_chen N ∧ Y_mid N ≤ Z_cram N := by
  filter_upwards [rpow_ev_ge (16 : ℝ) (by norm_num : (0 : ℝ) < 20 / 10000),
      eventually_ge_atTop 2] with N h16 hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h5_r : (5 : ℝ) ≤ (Z_cram N : ℝ) := by
    dsimp only [Z_cram]
    exact le_trans (by norm_num) (h16.trans (Nat.le_ceil _))
  have hZ5 : 5 ≤ Z_cram N := by exact_mod_cast h5_r
  have hY_le_Z : Y_mid N ≤ Z_cram N :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (55 / 1000000 : ℝ) ≤ 20 / 10000))
  have hZ1_le_z : Z_cram N + 1 ≤ z_chen N := by
    have h2le : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := le_trans (by norm_num) h16
    have hpow2 : 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      calc 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (2 * (N : ℝ)) ^ ((20 / 10000 : ℝ) + (20 / 10000 : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]
        _ ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hZ_lt : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 := by
      dsimp only [Z_cram]
      exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ))).le
    have hZ_real : ((Z_cram N + 1 : ℕ) : ℝ) ≤ (z_chen N : ℝ) := by
      push_cast
      calc (Z_cram N : ℝ) + 1 ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by linarith
        _ ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := hpow2
        _ ≤ (z_chen N : ℝ) := Nat.le_ceil _
    exact_mod_cast hZ_real
  exact ⟨hZ5, hZ1_le_z, hY_le_Z⟩

noncomputable def S_cram (N c p : ℕ) : ℝ :=
  modelNorm5 (z_chen N - 1) * ((R_main N - 1) * G₂_w N c (w_U N) p + G₂_w N c (w_L N) p)

lemma S_cram_eq_ite (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c p : ℕ,
      S_cram N c p = if p ∈ hiI N ∧ p ≡ c [MOD 18] then
        modelNorm5 (z_chen N - 1) * (R_main N * B_U N (p + 2) + (B_L N (p + 2) - B_U N (p + 2))) *
          (w_N N p * 3 * cramer5 (P_two N - 1) p) else 0 := by
  filter_upwards [B_U_eq_Bset exps, B_L_eq_Bset exps] with N hBU hBL c p
  rw [S_cram, G₂_w, G₂_w]
  by_cases hp : p ∈ hiI N ∧ p ≡ c [MOD 18]
  · simp only [hp, and_self, ↓reduceIte, B_fn]
    rw [← hBU (q := p + 2) (by omega), ← hBL (q := p + 2) (by omega)]
    ring
  · simp [hp]

lemma stage12_cram_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => A1_only N c p - S_cram N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ) := by
  obtain ⟨Cm, hCm_pos, hm_bd⟩ := modelNorm5_le_of_mertens
  let C_tot : ℝ := 1 + Cm * (7 + 2 * (bpS_K0 : ℝ) + 13)
  filter_upwards [stage1_fourier_bound inps exps, stage2_G2_fourier_bound inps exps,
      B_U_eq_Bset exps, B_L_eq_Bset exps, R_main_abs_le, card_bpS_ι_le,
      Y_mid_eventually, Z_cram_ge_five_and_le_z,
      log_le_rpow_ev C_tot 2 (1 / 10000000 : ℝ) (by norm_num),
      eventually_ge_atTop 100] with
      N h1 h2 hBU hBL hRm hcard hYm ⟨_, hZz1, hYZ⟩ hlog_tot hN100 c hc θ
  have hSurr_eq : ∀ p, Surr_A1_lam N c p =
      modelNorm5 (z_chen N - 1) * ((R_main N - 1) * G₂_U N c (w_U N) p + G₂_U N c (w_L N) p) := by
    intro p
    rw [Surr_A1_lam, G₂_U, G₂_U]
    by_cases hp : p ∈ hiI N ∧ p ≡ c [MOD 18]
    · simp only [hp, and_self, ↓reduceIte, B_fn]
      rw [← hBU (q := p + 2) (by omega), ← hBL (q := p + 2) (by omega)]
      ring
    · simp [hp]
  have hdiff_eq : (fun p => A1_only N c p - S_cram N c p) =
      fun p => (A1_only N c p - Surr_A1_lam N c p) +
        (modelNorm5 (z_chen N - 1) * (R_main N - 1)) * (G₂_U N c (w_U N) p - G₂_w N c (w_U N) p) +
        modelNorm5 (z_chen N - 1) * (G₂_U N c (w_L N) p - G₂_w N c (w_L N) p) := by
    ext p; rw [hSurr_eq p, S_cram]; ring
  rw [hdiff_eq]
  have hf_add := realFourier_add (winI N)
    (fun p => (A1_only N c p - Surr_A1_lam N c p) +
      (modelNorm5 (z_chen N - 1) * (R_main N - 1)) * (G₂_U N c (w_U N) p - G₂_w N c (w_U N) p))
    (fun p => modelNorm5 (z_chen N - 1) * (G₂_U N c (w_L N) p - G₂_w N c (w_L N) p)) θ
  have hf_add1 := realFourier_add (winI N)
    (fun p => A1_only N c p - Surr_A1_lam N c p)
    (fun p => (modelNorm5 (z_chen N - 1) * (R_main N - 1)) * (G₂_U N c (w_U N) p - G₂_w N c (w_U N) p)) θ
  have hf_sc1 := realFourier_scale (winI N) (modelNorm5 (z_chen N - 1) * (R_main N - 1))
    (fun p => G₂_U N c (w_U N) p - G₂_w N c (w_U N) p) θ
  have hf_sc2 := realFourier_scale (winI N) (modelNorm5 (z_chen N - 1))
    (fun p => G₂_U N c (w_L N) p - G₂_w N c (w_L N) p) θ
  have hwU_bd : ∀ d ∈ B_set N, |w_U N d| ≤ (1 : ℝ) := fun d _ => by
    rw [w_U]; exact abs_brunWeights_le_one (bpS N).P
      (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj _ d
  let C_L : ℝ := 2 * ((bpS N).ι |> Fintype.card : ℝ) + 1
  have hCL_pos : 0 < C_L := by positivity
  have hwL_bd : ∀ d ∈ B_set N, |w_L N d| ≤ C_L := fun d _ => by
    rw [w_L]; exact abs_brunLowerWeights_le (bpS N).P
      (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj _ d
  have hb1 := h1 c hc θ
  have hb2U := h2 c hc (w_U N) 1 zero_lt_one hwU_bd θ
  have hb2L := h2 c hc (w_L N) C_L hCL_pos hwL_bd θ
  have hnorm_sum : ‖realFourier (winI N)
        (fun p => (A1_only N c p - Surr_A1_lam N c p) +
          (modelNorm5 (z_chen N - 1) * (R_main N - 1)) * (G₂_U N c (w_U N) p - G₂_w N c (w_U N) p) +
          modelNorm5 (z_chen N - 1) * (G₂_U N c (w_L N) p - G₂_w N c (w_L N) p)) θ‖ ≤
      (1 + modelNorm5 (z_chen N - 1) * |R_main N - 1| + modelNorm5 (z_chen N - 1) * C_L) *
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
    have htri : ‖realFourier (winI N) (fun n => A1_only N c n - Surr_A1_lam N c n +
          modelNorm5 (z_chen N - 1) * (R_main N - 1) * (G₂_U N c (w_U N) n - G₂_w N c (w_U N) n) +
          modelNorm5 (z_chen N - 1) * (G₂_U N c (w_L N) n - G₂_w N c (w_L N) n)) θ‖ ≤
        ‖realFourier (winI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖ +
        ‖(↑(modelNorm5 (z_chen N - 1) * (R_main N - 1)) : ℂ) *
            realFourier (winI N) (fun p => G₂_U N c (w_U N) p - G₂_w N c (w_U N) p) θ‖ +
        ‖(↑(modelNorm5 (z_chen N - 1)) : ℂ) *
            realFourier (winI N) (fun p => G₂_U N c (w_L N) p - G₂_w N c (w_L N) p) θ‖ := by
      rw [hf_add, hf_add1, hf_sc1, hf_sc2]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    have hpart1 : |modelNorm5 (z_chen N - 1) * (R_main N - 1)| *
        ‖realFourier (winI N) (fun p => G₂_U N c (w_U N) p - G₂_w N c (w_U N) p) θ‖ ≤
        (modelNorm5 (z_chen N - 1) * |R_main N - 1|) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
      rw [abs_mul, abs_of_pos (modelNorm5_pos _)]
      simpa [mul_one] using mul_le_mul_of_nonneg_left hb2U (mul_nonneg (modelNorm5_pos _).le (abs_nonneg _))
    have hpart2 : |modelNorm5 (z_chen N - 1)| *
        ‖realFourier (winI N) (fun p => G₂_U N c (w_L N) p - G₂_w N c (w_L N) p) θ‖ ≤
        (modelNorm5 (z_chen N - 1) * C_L) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
      rw [abs_of_pos (modelNorm5_pos _)]
      exact (mul_le_mul_of_nonneg_left hb2L (modelNorm5_pos _).le).trans_eq (by ring)
    linarith [htri, hb1, hpart1, hpart2]
  have h2N200 : (200 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 200 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hlog2N_pos : 1 ≤ Real.log (2 * (N : ℝ)) := by
    have hexp : Real.exp 1 ≤ 2 * (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
  have hz2 : 2 ≤ z_chen N - 1 := by
    have : 3 ≤ Y_mid N := hYm.2.1
    omega
  have hz_le_2N : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hp : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hc : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := by
      dsimp only [z_chen]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hsub1 : ((z_chen N - 1 : ℕ) : ℝ) = (z_chen N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp
    linarith
  have hmn_log : modelNorm5 (z_chen N - 1) ≤ Cm * Real.log (2 * (N : ℝ)) :=
    (hm_bd (z_chen N - 1) hz2).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hz_le_2N) hCm_pos.le)
  have hRm1 : |R_main N - 1| ≤ 7 * Real.log (2 * (N : ℝ)) := by
    have hsub : |R_main N - 1| ≤ |R_main N| + 1 := by
      simpa using abs_sub (R_main N) 1
    linarith [hRm, hlog2N_pos]
  have hCL_log : C_L ≤ (2 * (bpS_K0 : ℝ) + 13) * Real.log (2 * (N : ℝ)) := by
    dsimp only [C_L]
    nlinarith [hcard, hlog2N_pos]
  have hCf_log : 1 + modelNorm5 (z_chen N - 1) * |R_main N - 1| + modelNorm5 (z_chen N - 1) * C_L ≤
      C_tot * Real.log (2 * (N : ℝ)) ^ 2 := by
    have h1 : modelNorm5 (z_chen N - 1) * |R_main N - 1| ≤ Cm * 7 * Real.log (2 * (N : ℝ)) ^ 2 := by
      calc modelNorm5 (z_chen N - 1) * |R_main N - 1|
          ≤ (Cm * Real.log (2 * (N : ℝ))) * (7 * Real.log (2 * (N : ℝ))) :=
            mul_le_mul hmn_log hRm1 (abs_nonneg _) (by positivity)
        _ = Cm * 7 * Real.log (2 * (N : ℝ)) ^ 2 := by ring
    have h2' : modelNorm5 (z_chen N - 1) * C_L ≤ Cm * (2 * (bpS_K0 : ℝ) + 13) * Real.log (2 * (N : ℝ)) ^ 2 := by
      calc modelNorm5 (z_chen N - 1) * C_L
          ≤ (Cm * Real.log (2 * (N : ℝ))) * ((2 * (bpS_K0 : ℝ) + 13) * Real.log (2 * (N : ℝ))) :=
            mul_le_mul hmn_log hCL_log hCL_pos.le (by positivity)
        _ = Cm * (2 * (bpS_K0 : ℝ) + 13) * Real.log (2 * (N : ℝ)) ^ 2 := by ring
    have hsq1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) ^ 2 := one_le_pow₀ hlog2N_pos
    dsimp only [C_tot]; linarith
  have hlog_sq : Real.log (2 * (N : ℝ)) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    have : 0 ≤ Real.log (2 * (N : ℝ)) := by linarith
    exact pow_le_pow_left₀ this (by linarith) 2
  have hCtot_nn : 0 ≤ C_tot := by positivity
  have hCf_rpow : 1 + modelNorm5 (z_chen N - 1) * |R_main N - 1| + modelNorm5 (z_chen N - 1) * C_L ≤
      (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) :=
    hCf_log.trans ((mul_le_mul_of_nonneg_left hlog_sq hCtot_nn).trans hlog_tot)
  calc _ ≤ (1 + modelNorm5 (z_chen N - 1) * |R_main N - 1| + modelNorm5 (z_chen N - 1) * C_L) *
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := hnorm_sum
    _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
        mul_le_mul_of_nonneg_right hCf_rpow (by positivity)
    _ = (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ) := by
        rw [← Real.rpow_add h2N_pos]; congr 1; ring

lemma R_main_lower_ev (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop,
      (9 / 20 : ℝ) * modelNorm5 (Y_mid N) ≤ R_main N * modelNorm5 (z_chen N - 1) := by
  rcases Filter.eventually_atTop.mp inps.chen_A1_lower with ⟨N₀, hN₀⟩
  filter_upwards [eventually_ge_atTop N₀, Y_mid_eventually, Z_cram_ge_five_and_le_z,
      rpow_ev_ge (5000 : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000)] with
      N hN0 hYm ⟨_, hZz1, hYZ⟩ h5000
  have hA1N := hN₀ (2 * N) (by omega)
  have hY5000 : 5000 ≤ Y_mid N := by
    have : (5000 : ℝ) ≤ (Y_mid N : ℝ) := h5000.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right (by omega)
  have hYz : Y_mid N ≤ z_chen N := by omega
  have hz_eq : Taske724d7d203de1af512de02c5_z (2 * N) = z_chen N := by
    dsimp [Taske724d7d203de1af512de02c5_z, z_chen]; push_cast; rfl
  have hD_eq : ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊ = D_ros N := rfl
  have hA1_pt := hA1N (max 5 (Y_mid N)) (le_max_left _ _) (hz_eq ▸ max_le (by omega) hYz)
  simp only [hz_eq] at hA1_pt
  rw [hD_eq] at hA1_pt
  change (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 *
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
        (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) ≤ R_main N at hA1_pt
  have hprod_eq :
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
          (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) *
        modelNorm5 (z_chen N - 1) =
      modelNorm5 (Y_mid N - 1) *
        ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime,
          (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    have hsf_eq :
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
            (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) =
          ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime,
            (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [AnalyticNumberTheory.Sieve.sieveProductPrimeFactors]
      refine Finset.prod_congr ?_ fun p hp => ?_
      · ext p
        simp only [Nat.mem_primeFactors, ne_eq, ChenBridge.totientSieve, hmax]
        constructor
        · rintro ⟨hp_pr, hpd, _⟩
          have hm := mem_primeFactors_prodPrimesIco.mp (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, prodPrimesIco_ne_zero _ _⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm.2.1, hm.2.2⟩, hm.1⟩
        · intro hp_f
          have hm := Finset.mem_filter.mp hp_f
          have hi := Finset.mem_Ico.mp hm.1
          refine ⟨hm.2, ?_, prodPrimesIco_ne_zero _ _⟩
          rw [ChenBridge.prodPrimesIco]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi, hm.2⟩)
      · have hp_pr := (Finset.mem_filter.mp hp).2
        change 1 - (ChenBridge.totientNu p : ℝ) = _
        simp only [ChenBridge.totientNu, ArithmeticFunction.coe_mk, hp_pr.ne_zero, ↓reduceIte,
          Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_lt.le, Nat.cast_one, one_div]
    rw [hsf_eq]
    have hmn_split : modelNorm5 (z_chen N - 1) = modelNorm5 (Y_mid N - 1) *
        (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹ := by
      have hsub_u : primes5 (z_chen N - 1) =
          primes5 (Y_mid N - 1) ∪ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime := by
        ext p
        simp only [primes5, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h5, hz⟩, hp⟩
          by_cases hlt : p < Y_mid N
          · exact Or.inl ⟨⟨h5, by omega⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
        · rintro (⟨⟨h5, hy⟩, hp⟩ | ⟨⟨hy, hz⟩, hp⟩)
          · exact ⟨⟨h5, by omega⟩, hp⟩
          · exact ⟨⟨by omega, by omega⟩, hp⟩
      have hdisj : Disjoint (primes5 (Y_mid N - 1)) ((Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
        omega
      rw [modelNorm5, modelNorm5, hsub_u, Finset.prod_union hdisj, mul_inv]
    rw [hmn_split]
    have hprod_inv :
        (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹ =
        ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_ge : 5000 ≤ p := le_trans hY5000 (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hp_r : (5000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    calc (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
          (modelNorm5 (Y_mid N - 1) *
            (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹)
        = modelNorm5 (Y_mid N - 1) *
            ((∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
              (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹) := by ring
      _ = modelNorm5 (Y_mid N - 1) *
            ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
          rw [hprod_inv]
  have hprod_ge : 999 / 1000 ≤ ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime,
      (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    have heul := euler_product_lower_tight ((Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime)
      (fun p => (1 : ℝ) / ((p : ℝ) - 1) ^ 2) (fun p hp => by
        have hp_ge : 5000 ≤ p := le_trans hY5000 (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        have hp_r : (5000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        refine ⟨by positivity, ?_⟩
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
    have hsum_sq : ∑ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
        1 / 2000 := by
      have hsub_iq : (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime ⊆ Finset.Ioc 4999 (max 4999 (z_chen N)) := by
        intro p hp
        have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨by omega, le_trans hi.2.le (le_max_right _ _)⟩
      have h1 : (∑ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
          ∑ k ∈ Finset.Ioc 4999 (max 4999 (z_chen N)), (1 : ℝ) / ((k : ℝ) - 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_iq (fun _ _ _ => by positivity)
      have htel : ∀ M : ℕ, 4999 ≤ M →
          ∑ k ∈ Finset.Ioc 4999 M, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 4998 := by
        intro M hM
        have hstrong : ∀ m : ℕ, 4999 ≤ m →
            ∑ k ∈ Finset.Ioc 4999 m, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 4998 - 1 / ((m : ℝ) - 1) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp [Finset.Ioc_self]; norm_num
          | succ r hr ihr =>
            rw [Finset.sum_Ioc_succ_top (by omega : 4999 ≤ r)]
            have hr_r : (4999 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) - 1) ^ 2 ≤ 1 / ((r : ℝ) - 1) - 1 / (((r + 1 : ℕ) : ℝ) - 1) := by
              have hr1 : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
              rw [hr1]
              rw [div_sub_div _ _ (by linarith) (by linarith)]
              rw [show (1 : ℝ) * (r : ℝ) - ((r : ℝ) - 1) * 1 = 1 by ring]
              exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) (by linarith))
                (by nlinarith only [hr_r])
            linarith [ihr, hstep]
        have hnn : 0 ≤ (1 : ℝ) / ((M : ℝ) - 1) := by
          have : (4999 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          exact div_nonneg zero_le_one (by linarith)
        linarith [hstrong M hM]
      exact h1.trans ((htel (max 4999 (z_chen N)) (le_max_left _ _)).trans (by norm_num))
    have hexp_bdd : (999 / 1000 : ℝ) ≤ Real.exp (-(10001 / 10000 : ℝ) * (1 / 2000)) := by
      linarith [Real.add_one_le_exp (-(10001 / 10000 : ℝ) * (1 / 2000))]
    have hexp_ge := heul (1 / 2000) hsum_sq
    linarith
  have hY_ratio : (999 / 1000 : ℝ) * modelNorm5 (Y_mid N) ≤ modelNorm5 (Y_mid N - 1) := by
    have hsplit_Y : modelNorm5 (Y_mid N) = modelNorm5 (Y_mid N - 1) *
        (if Nat.Prime (Y_mid N) then (1 - ((Y_mid N : ℝ))⁻¹)⁻¹ else 1) := by
      rw [modelNorm5, modelNorm5]
      by_cases hYp : Nat.Prime (Y_mid N)
      · have hpe : primes5 (Y_mid N) = insert (Y_mid N) (primes5 (Y_mid N - 1)) := by
          ext p
          simp only [primes5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h5, hy⟩, hp⟩
            by_cases heq : p = Y_mid N
            · exact Or.inl heq
            · exact Or.inr ⟨⟨h5, by omega⟩, hp⟩
          · rintro (rfl | ⟨⟨h5, hy⟩, hp⟩)
            · exact ⟨⟨by omega, le_rfl⟩, hYp⟩
            · exact ⟨⟨h5, by omega⟩, hp⟩
        have hnot : Y_mid N ∉ primes5 (Y_mid N - 1) := by
          intro hmem
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
          omega
        rw [hpe, Finset.prod_insert hnot, mul_inv, if_pos hYp]
        ring
      · have hpe : primes5 (Y_mid N) = primes5 (Y_mid N - 1) := by
          ext p
          simp only [primes5, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h5, hy⟩, hp⟩
            refine ⟨⟨h5, ?_⟩, hp⟩
            by_contra! hgt
            have : p = Y_mid N := by omega
            subst this; exact hYp hp
          · rintro ⟨⟨h5, hy⟩, hp⟩
            exact ⟨⟨h5, by omega⟩, hp⟩
        rw [hpe, if_neg hYp, mul_one]
    have hfac : (if Nat.Prime (Y_mid N) then (1 - ((Y_mid N : ℝ))⁻¹)⁻¹ else 1) ≤ 1000 / 999 := by
      split_ifs
      · have hYr : (5000 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY5000
        have hinv : ((Y_mid N : ℝ))⁻¹ ≤ 1 / 5000 := by
          simpa only [one_div] using (inv_le_inv₀ (by positivity) (by norm_num)).mpr hYr
        have hpos : (0 : ℝ) < 1 - ((Y_mid N : ℝ))⁻¹ := by linarith
        rw [inv_le_iff_one_le_mul₀' hpos]
        nlinarith
      · norm_num
    rw [hsplit_Y]
    have h1 := mul_le_mul_of_nonneg_left hfac (modelNorm5_pos (Y_mid N - 1)).le
    linarith
  have ha1_ge : (125 / 248 : ℝ) ≤ ChenBridge.chen_a1 := by
    rw [ChenBridge.chen_a1]
    have hs0 : ChenBridge.chen_s0 = 496 / 125 := rfl
    rw [hs0]
    have hexp1 : (1 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant :=
      Real.one_le_exp eulerMascheroniConstant_nonneg
    have hlog_ge : (1 : ℝ) ≤ Real.log (496 / 125 - 1 : ℝ) := by
      have heq : (496 / 125 - 1 : ℝ) = 2968 / 1000 := by norm_num
      rw [heq]; exact log_2968_gt_one.le
    have hnum : (2 : ℝ) ≤ 2 * Real.exp Real.eulerMascheroniConstant * Real.log (496 / 125 - 1 : ℝ) := by
      nlinarith
    calc (125 / 248 : ℝ) = 2 / (496 / 125) := by norm_num
      _ ≤ (2 * Real.exp Real.eulerMascheroniConstant * Real.log (496 / 125 - 1 : ℝ)) / (496 / 125) :=
          div_le_div_of_nonneg_right hnum (by norm_num)
  have hca_ge : (9 / 20 : ℝ) ≤ (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 * (999 / 1000) * (999 / 1000) := by
    have hsl : ChenBridge.chen_slack = 1 / 10000 := rfl
    rw [hsl]
    calc (9 / 20 : ℝ)
        ≤ (1 - 1 / 10000 : ℝ) ^ 3 * (125 / 248) * (999 / 1000) * (999 / 1000) := by norm_num
      _ ≤ (1 - 1 / 10000 : ℝ) ^ 3 * ChenBridge.chen_a1 * (999 / 1000) * (999 / 1000) := by gcongr
  have h1 := mul_le_mul_of_nonneg_right hA1_pt (modelNorm5_pos (z_chen N - 1)).le
  rw [mul_assoc, hprod_eq] at h1
  have hcoeff_nn : 0 ≤ (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 := by
    have hsl : ChenBridge.chen_slack = 1 / 10000 := rfl
    rw [hsl]; linarith [ha1_ge]
  have h2 : (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 *
      (modelNorm5 (Y_mid N - 1) * (999 / 1000)) ≤
      (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 *
        (modelNorm5 (Y_mid N - 1) *
          ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ge (modelNorm5_pos _).le) hcoeff_nn
  have h3 : (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 *
      ((999 / 1000 : ℝ) * modelNorm5 (Y_mid N) * (999 / 1000)) ≤
      (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 * (modelNorm5 (Y_mid N - 1) * (999 / 1000)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY_ratio (by norm_num)) hcoeff_nn
  have h4 : (9 / 20 : ℝ) * modelNorm5 (Y_mid N) ≤
      (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 * ((999 / 1000 : ℝ) * modelNorm5 (Y_mid N) * (999 / 1000)) := by
    have hmn_nn := (modelNorm5_pos (Y_mid N)).le
    calc (9 / 20 : ℝ) * modelNorm5 (Y_mid N)
        ≤ ((1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 * (999 / 1000) * (999 / 1000)) * modelNorm5 (Y_mid N) :=
          mul_le_mul_of_nonneg_right hca_ge hmn_nn
      _ = (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 * ((999 / 1000 : ℝ) * modelNorm5 (Y_mid N) * (999 / 1000)) := by
          ring
  linarith

lemma modelNorm5_z_sub_div_Y_mid_le :
    ∀ᶠ N : ℕ in atTop, modelNorm5 (z_chen N - 1) ≤ 8104 * modelNorm5 (Y_mid N) := by
  obtain ⟨K₀, hK₀100, hMK⟩ := DraftStage1.mertensSecond_K0_quarter
  filter_upwards [Y_mid_eventually, Z_cram_ge_five_and_le_z,
      rpow_ev_ge (max (K₀ : ℝ) 4096) (by norm_num : (0 : ℝ) < 55 / 1000000),
      rpow_ev_ge (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000)] with N hYm ⟨_, hZz1, _⟩ hbig h2r
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hKY : K₀ ≤ Y_mid N := by
    dsimp only [Y_mid]; exact_mod_cast ((le_max_left _ _).trans hbig).trans (Nat.le_ceil _)
  have hYz : Y_mid N ≤ z_chen N - 1 := by omega
  have hpow : ((z_chen N - 1 : ℕ) : ℝ) ≤ (Y_mid N : ℝ) ^ (5 / 4 : ℝ) ^ (35 : ℕ) := by
    have hz_lt : ((z_chen N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hc : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := by
        dsimp only [z_chen]; exact Nat.ceil_lt_add_one (by positivity)
      have hsub1 : ((z_chen N - 1 : ℕ) : ℝ) = (z_chen N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp
      linarith
    have hY_ge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := Nat.le_ceil _
    have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ^ ((5 / 4 : ℝ) ^ (35 : ℕ)) := by
      have hexp : (((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ^ ((5 / 4 : ℝ) ^ (35 : ℕ))) =
          (2 * (N : ℝ)) ^ ((55 / 1000000 : ℝ) * (5 / 4 : ℝ) ^ (35 : ℕ)) := by
        rw [← Real.rpow_mul h2N_pos.le]
      rw [hexp]
      exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    exact hz_lt.trans (h1.trans (Real.rpow_le_rpow (by positivity) hY_ge (by positivity)))
  have hmr := midScale5_ratio_le_of_rpow K₀ 35 hK₀100 hKY hYz hMK hpow
  have hexp9 : Real.exp (102 / 100 * ((35 : ℕ) / 4 : ℝ)) ≤ 8104 := by
    have hle9 : 102 / 100 * ((35 : ℕ) / 4 : ℝ) ≤ (9 : ℝ) := by norm_num
    have h1 : Real.exp (102 / 100 * ((35 : ℕ) / 4 : ℝ)) ≤ Real.exp (9 : ℝ) := Real.exp_le_exp.mpr hle9
    have he9 : Real.exp (9 : ℝ) = Real.exp 1 ^ 9 := by
      have : (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 := by norm_num
      rw [this, Real.exp_nat_mul]
    have h9 : Real.exp 1 ^ 9 ≤ (2.7182818286 : ℝ) ^ 9 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 9
    have hnum : (2.7182818286 : ℝ) ^ 9 ≤ 8104 := by norm_num
    linarith [h1, h9, hnum, he9]
  have hdiv : modelNorm5 (z_chen N - 1) / modelNorm5 (Y_mid N) ≤ 8104 := hmr.trans hexp9
  exact (div_le_iff₀ (modelNorm5_pos _)).mp hdiv

end Stage3Part1

end CompactCramer
