import Conjectures.Cuts.DraftChenFinalBrun

noncomputable section

namespace CompactCramer

open scoped BigOperators Classical
open Filter Finset Nat Real
open Conjectures.Goldbach AnalyticLargeSieve_aux
open MathlibNt.SieveTheory.LinearSieve AnalyticNumberTheory.Sieve
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

/-! ## Part 1: Sharp Ratio Bounds, `F_chen ≤ 32000 * pairModel`, Sieve Expectations, and `bpY` Divisor Expansion -/

section Final3Helpers

private lemma one_le_singSeries5_f3 (m : ℕ) : 1 ≤ singSeries5 m := by
  dsimp [singSeries5]
  refine Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl fun p hp => ?_
  have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2
  have hp4 : (0 : ℝ) < (p : ℝ) - 4 := by exact_mod_cast (by omega : 0 < (p : ℤ) - 4)
  split_ifs <;> rw [le_div_iff₀ hp4] <;> linarith

lemma modelNorm5_ratio_bounds_ev :
    ∀ᶠ N : ℕ in atTop,
      modelNorm5 (z_chen N - 1) / modelNorm5 (Z_cram N) ≤ 64 ∧
      modelNorm5 (z_chen N - 1) / modelNorm5 (Y_mid N) ≤ 2280 ∧
      modelNorm5 (P_two N - 1) / modelNorm5 (Y_mid N) ≤ 300 ∧
      (1 - 1 / 10000 : ℝ) * modelNorm5 (Y_mid N) ≤ modelNorm5 (Y_mid N - 1) ∧
      modelNorm5 (Y_mid N - 1) ≤ modelNorm5 (Y_mid N) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := modelNorm5_ratio_mertens_upper
  have hlog_big : ∀ᶠ N : ℕ in atTop, (10 ^ 8 : ℝ) * (Cm + 1) ≤ Real.log (2 * (N : ℝ)) := by
    have h1 := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 ^ 8 : ℝ) * (Cm + 1))
    filter_upwards [h1, eventually_ge_atTop 10] with N hN hN10
    exact hN.trans (Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]))
  filter_upwards [Y_mid_ge_five_and_le_z, Y_mid_eventually, P_two_bounds_ev, hlog_big,
      rpow_ev_ge_2c (10 ^ 5 : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000),
      eventually_ge_atTop 1000] with N ⟨hY5, hYz1, hz16⟩ hYm hP2 hLbig hY105 hN1000
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  set L : ℝ := Real.log (2 * (N : ℝ))
  have hL_pos : 0 < L := by linarith [hCm_pos]
  have hY_ge105 : 10 ^ 5 ≤ Y_mid N := by
    have : (10 ^ 5 : ℝ) ≤ (Y_mid N : ℝ) := hY105.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hY_le_Z : Y_mid N ≤ Z_cram N :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (55 / 1000000 : ℝ) ≤ 20 / 10000))
  have hZ_le_z1 : Z_cram N ≤ z_chen N - 1 := by
    have hZ_ub : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hz_lb : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
    have hgap : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 2 ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have h1 : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add h2N_pos]; exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      nlinarith
    have hZz : (Z_cram N : ℝ) + 1 ≤ (z_chen N : ℝ) := by linarith
    have : Z_cram N + 1 ≤ z_chen N := by exact_mod_cast hZz
    omega
  have hY_le_P1 : Y_mid N ≤ P_two N - 1 := by
    have := (le_max_right 5 (Y_mid N)).trans_lt hP2.2.2.2.2.1; omega
  have hlog_Y_lb : (55 / 1000000 : ℝ) * L ≤ Real.log (Y_mid N : ℝ) := by
    have h := Real.log_le_log (by positivity) (Nat.le_ceil ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)))
    rwa [Real.log_rpow h2N_pos] at h
  have hlog_Z_lb : (20 / 10000 : ℝ) * L ≤ Real.log (Z_cram N : ℝ) := by
    have h := Real.log_le_log (by positivity) (Nat.le_ceil ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)))
    rwa [Real.log_rpow h2N_pos] at h
  have hlog_z1_ub : Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * L := by
    have hle : ((z_chen N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hz : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ))).le
      rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith only [hz]
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hle
    rwa [Real.log_rpow h2N_pos] at h
  have hlog_P1_ub : Real.log ((P_two N - 1 : ℕ) : ℝ) ≤ (16 / 1000 : ℝ) * L + 1 := by
    have hle : ((P_two N - 1 : ℕ) : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := by
      have h1 : ((P_two N - 1 : ℕ) : ℝ) ≤ (P_two N : ℝ) := by exact_mod_cast Nat.sub_le _ 1
      exact h1.trans hP2.2.2.2.2.2.2.2.2.1
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < P_two N - 1)) hle
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at h
    linarith [Real.log_two_lt_d9]
  have hexp_small : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 1000 → Real.exp x ≤ 1002 / 1000 := fun {x} hx0 hx1 => by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    exact (inv_anti₀ (by linarith) h1).trans
      ((inv_anti₀ (by norm_num) (by linarith : (1 - (1 / 1000 : ℝ)) ≤ 1 - x)).trans (by norm_num))
  have hCmY : Cm / Real.log (Y_mid N : ℝ) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hCmZ : Cm / Real.log (Z_cram N : ℝ) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hr := hCm (Z_cram N) (z_chen N - 1) (by omega) hZ_le_z1
    have hlog_r : Real.log ((z_chen N - 1 : ℕ) : ℝ) / Real.log (Z_cram N : ℝ) ≤ (1 / 8) / (20 / 10000) := by
      have h1 : Real.log ((z_chen N - 1 : ℕ) : ℝ) / Real.log (Z_cram N : ℝ) ≤ ((1 / 8 : ℝ) * L) / ((20 / 10000 : ℝ) * L) :=
        div_le_div₀ (by positivity) hlog_z1_ub (by positivity) hlog_Z_lb
      exact h1.trans_eq (by field_simp [hL_pos.ne'])
    exact hr.trans ((mul_le_mul hlog_r (hexp_small (by positivity) hCmZ) (Real.exp_pos _).le (by norm_num)).trans (by norm_num))
  · have hr := hCm (Y_mid N) (z_chen N - 1) (by omega) (hY_le_Z.trans hZ_le_z1)
    have hlog_r : Real.log ((z_chen N - 1 : ℕ) : ℝ) / Real.log (Y_mid N : ℝ) ≤ (1 / 8) / (55 / 1000000) := by
      have h1 : Real.log ((z_chen N - 1 : ℕ) : ℝ) / Real.log (Y_mid N : ℝ) ≤ ((1 / 8 : ℝ) * L) / ((55 / 1000000 : ℝ) * L) :=
        div_le_div₀ (by positivity) hlog_z1_ub (by positivity) hlog_Y_lb
      exact h1.trans_eq (by field_simp [hL_pos.ne'])
    exact hr.trans ((mul_le_mul hlog_r (hexp_small (by positivity) hCmY) (Real.exp_pos _).le (by norm_num)).trans (by norm_num))
  · have hr := hCm (Y_mid N) (P_two N - 1) (by omega) hY_le_P1
    have hlog_r : Real.log ((P_two N - 1 : ℕ) : ℝ) / Real.log (Y_mid N : ℝ) ≤ 295 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact hr.trans ((mul_le_mul hlog_r (hexp_small (by positivity) hCmY) (Real.exp_pos _).le (by norm_num)).trans (by norm_num))
  · -- `(1 - 1/10000) * modelNorm5 (Y_mid N) ≤ modelNorm5 (Y_mid N - 1)`
    by_cases hYp : Nat.Prime (Y_mid N)
    · have hsub : primes5 (Y_mid N) = insert (Y_mid N) (primes5 (Y_mid N - 1)) := by
        ext p; simp only [primes5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨hY5, le_rfl⟩, hYp⟩
          · exact ⟨⟨h1, by omega⟩, hp⟩
      have hnot : Y_mid N ∉ primes5 (Y_mid N - 1) := fun h => by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega
      have heq : modelNorm5 (Y_mid N - 1) = (1 - ((Y_mid N : ℝ))⁻¹) * modelNorm5 (Y_mid N) := by
        unfold modelNorm5; rw [hsub, Finset.prod_insert hnot, mul_inv]
        have hne : (1 - ((Y_mid N : ℝ))⁻¹) ≠ 0 := by
          have hY105R : (10 ^ 5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY_ge105
          have hinv : ((Y_mid N : ℝ))⁻¹ ≤ (10 ^ 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hY105R
          linarith only [hinv]
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (modelNorm5_pos _).le
      have hY105R : (10 ^ 5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY_ge105
      have hinv : ((Y_mid N : ℝ))⁻¹ ≤ (10 ^ 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hY105R
      linarith only [hinv]
    · have hsub : primes5 (Y_mid N) = primes5 (Y_mid N - 1) := by
        ext p; simp only [primes5, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩; rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact absurd hp hYp
          · exact ⟨⟨h1, by omega⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
      have heq : modelNorm5 (Y_mid N - 1) = modelNorm5 (Y_mid N) := by unfold modelNorm5; rw [hsub]
      rw [heq]; linarith [modelNorm5_pos (Y_mid N)]
  · -- `modelNorm5 (Y_mid N - 1) ≤ modelNorm5 (Y_mid N)`
    unfold modelNorm5
    refine inv_anti₀ (Finset.prod_pos fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      rw [sub_pos, inv_lt_one_iff₀]; right; linarith) ?_
    have hsub : primes5 (Y_mid N - 1) ⊆ primes5 (Y_mid N) := fun p hp => by
      simp only [primes5, Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    rw [← Finset.prod_sdiff hsub]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith)) ?_
    exact (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
      ⟨zero_le_one, le_rfl⟩ fun p hp => ⟨by
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
        rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith),
      by linarith [show (0 : ℝ) ≤ ((p : ℝ))⁻¹ by positivity]⟩).2

lemma F_chen_le_32000_pairModel :
    ∀ᶠ N : ℕ in atTop, ∀ c p : ℕ,
      0 ≤ F_chen N c p ∧ F_chen N c p ≤ 32000 * pairModel N c p := by
  filter_upwards [modelNorm5_ratio_bounds_ev,
      rpow_ev_ge_2c (100 : ℝ) (by norm_num : (0 : ℝ) < 20 / 10000),
      Filter.eventually_ge_atTop (10 ^ 8 : ℕ)]
    with N ⟨hZz_ratio, _, _, _, _⟩ hx100 hN8 c p
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog2N : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hmZ_pos : 0 < modelNorm5 (Z_cram N) := modelNorm5_pos _
  have hmz_pos : 0 < modelNorm5 (z_chen N - 1) := modelNorm5_pos _
  refine ⟨?_, ?_⟩
  · unfold F_chen; split_ifs; exact mul_nonneg hlog2N hmz_pos.le; exact le_rfl
  · unfold F_chen pairModel
    split_ifs with hF hP
    · obtain ⟨hpI, _, hchen, hp2_rough⟩ := hF
      have hp_lo : winLo N < p := (Finset.mem_Ioc.mp hpI).1
      have hp_pr : Nat.Prime p := hchen.2.1
      have hZ_lt_winLo : Z_cram N < winLo N := by
        have hx : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 2 < (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by
          have hN_real : (200000000 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 200000000 ≤ 2 * N)
          have hy1 : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := hx100
          have h10 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 - 20 / 10000 : ℝ) := by
            have : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 - 20 / 10000 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            have hsq : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
            exact hsq.trans this
          have hmul : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) =
              (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (99 / 100 - 20 / 10000 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; ring_nf
          nlinarith
        have hZ_le : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have hwin_ge : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) < (winLo N : ℝ) + 1 := Nat.lt_floor_add_one _
        exact_mod_cast (by linarith : (Z_cram N : ℝ) < (winLo N : ℝ))
      have hp_rough : ∀ q ∈ primes5 (Z_cram N), ¬ q ∣ p := by
        intro q hq hd
        have hqp := primes5_prime hq
        rcases (Nat.dvd_prime hp_pr).mp hd with rfl | rfl <;> omega
      have hc1 : cramer5 (Z_cram N) p = modelNorm5 (Z_cram N) := by
        unfold cramer5; rw [ite_eq_left_of_eq_true _ _ (eq_true hp_rough)]
      have hc2 : cramer5 (Z_cram N) (p + 2) = modelNorm5 (Z_cram N) := by
        unfold cramer5; rw [ite_eq_left_of_eq_true _ _ (eq_true hp2_rough)]
      rw [hc1, hc2]
      have hmZ_lower : Real.log (2 * (N : ℝ)) / 1500 ≤ modelNorm5 (Z_cram N) := by
        have h3 := real_log_div_three_le_modelNorm5 (Z_cram N)
        have hlogZ : (20 / 10000 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log ((Z_cram N : ℝ) + 1) := by
          have h1 : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (Z_cram N : ℝ) + 1 := by
            have hZ : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (Z_cram N : ℝ) := Nat.le_ceil _
            linarith
          have h2 := Real.log_le_log (by positivity) h1
          rwa [Real.log_rpow (by positivity)] at h2
        linarith
      have hmz_upper : modelNorm5 (z_chen N - 1) ≤ 64 * modelNorm5 (Z_cram N) := by
        rwa [div_le_iff₀ hmZ_pos] at hZz_ratio
      have hlog_upper : Real.log (2 * (N : ℝ)) ≤ 1500 * modelNorm5 (Z_cram N) := by linarith
      calc Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
          ≤ (1500 * modelNorm5 (Z_cram N)) * (64 * modelNorm5 (Z_cram N)) :=
            mul_le_mul hlog_upper hmz_upper hmz_pos.le (by positivity)
        _ = 32000 * (3 * modelNorm5 (Z_cram N) * modelNorm5 (Z_cram N)) := by ring
    · exact absurd ⟨hF.1, hF.2.1⟩ hP
    · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds _ _).1) (cramer5_bounds _ _).1)
    · norm_num

private lemma totientSieve_mainSum_eq_prob_expectation (P₁ y : ℕ) (hP1 : 5 ≤ P₁) (w : ℕ → ℝ) :
    let P_prime := (Finset.Ico P₁ y).filter Nat.Prime
    @BoundingSieve.mainSum (ChenBridge.totientSieve P₁ y hP1) w =
      ∑ S ∈ P_prime.powerset,
        ((∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1)) * ∏ p ∈ P_prime \ S, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
          ∑ T ∈ S.powerset, w (T.prod id) := by
  classical
  intro P_prime
  let f : ℕ → ℝ := fun p => (1 : ℝ) / ((p : ℝ) - 1)
  have hP0 : ChenBridge.prodPrimesIco P₁ y ≠ 0 := prodPrimesIco_ne_zero P₁ y
  have hdiv_img : (ChenBridge.prodPrimesIco P₁ y).divisors = P_prime.powerset.image (fun T => T.prod id) :=
    divisors_prodPrimesIco_eq_image P₁ y
  have hinj : Set.InjOn (fun T : Finset ℕ => T.prod id) (P_prime.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 : ∀ q ∈ T₁, Nat.Prime q := fun q hq => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₁ hq)).2
    have h2 : ∀ q ∈ T₂, Nat.Prime q := fun q hq => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₂ hq)).2
    have hpf : ∀ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) → (T.prod id).primeFactors = T := fun T hT => by
      ext q; rw [Nat.mem_primeFactors]
      have hpos : 0 < T.prod id := Finset.prod_pos fun r hr => (hT r hr).pos
      refine ⟨fun ⟨hq, hqd, _⟩ => ?_, fun hq => ⟨hT q hq, Finset.dvd_prod_of_mem id hq, hpos.ne'⟩⟩
      obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hqd
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hT r hr)).mp hqr]
    dsimp only at heq
    rw [← hpf T₁ h1, ← hpf T₂ h2, heq]
  have hnu_T : ∀ T ∈ P_prime.powerset,
      (ChenBridge.totientSieve P₁ y hP1).nu (T.prod id) = ∏ p ∈ T, f p := by
    intro T hT
    have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
    have hpos : 0 < T.prod id := Finset.prod_pos fun p hp => (hT_pr p hp).pos
    change ChenBridge.totientNu (T.prod id) = _
    rw [ChenBridge.totientNu]; simp only [ArithmeticFunction.coe_mk, hpos.ne', ↓reduceIte]
    have htot : (T.prod id).totient = ∏ p ∈ T, (p - 1) := by
      have h1 : ∀ U : Finset ℕ, (∀ q ∈ U, Nat.Prime q) → (U.prod id).totient = U.prod (fun p => p.totient) := by
        intro U
        induction U using Finset.induction with
        | empty => intro _; simp
        | @insert p s hp ih =>
          intro hU_pr
          have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hU_pr q (Finset.mem_insert_of_mem hq)
          have hp_pr : Nat.Prime p := hU_pr p (Finset.mem_insert_self p s)
          have hcp : Nat.Coprime p (s.prod id) := Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr (fun h => hp (h ▸ hq))
          rw [Finset.prod_insert hp, id_eq, Nat.totient_mul hcp, Finset.prod_insert hp, ih hs_pr]
      rw [h1 T hT_pr]; exact Finset.prod_congr rfl fun p hp => Nat.totient_prime (hT_pr p hp)
    rw [htot, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hT_pr p hp).one_lt.le
    dsimp [f]; rw [one_div, Nat.cast_sub hp1, Nat.cast_one]
  have hLHS : @BoundingSieve.mainSum (ChenBridge.totientSieve P₁ y hP1) w =
      ∑ T ∈ P_prime.powerset, w (T.prod id) * ∏ p ∈ T, f p := by
    rw [BoundingSieve.mainSum]
    change ∑ d ∈ (ChenBridge.prodPrimesIco P₁ y).divisors, w d * (ChenBridge.totientSieve P₁ y hP1).nu d = _
    rw [hdiv_img, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun T hT => by rw [hnu_T T hT]
  rw [hLHS]
  -- Swap sums on RHS: `∑ S ⊆ P_prime, prob(S) * ∑ T ⊆ S, w(T) = ∑ T ⊆ P_prime, w(T) * ∑_{T ⊆ S ⊆ P_prime} prob(S)`.
  have hswap : ∑ S ∈ P_prime.powerset,
        ((∏ p ∈ S, f p) * ∏ p ∈ P_prime \ S, (1 - f p)) * ∑ T ∈ S.powerset, w (T.prod id) =
      ∑ T ∈ P_prime.powerset, w (T.prod id) *
        ∑ S ∈ P_prime.powerset.filter (fun S => T ⊆ S), (∏ p ∈ S, f p) * ∏ p ∈ P_prime \ S, (1 - f p) := by
    calc _ = ∑ S ∈ P_prime.powerset, ∑ T ∈ P_prime.powerset,
            if T ⊆ S then ((∏ p ∈ S, f p) * ∏ p ∈ P_prime \ S, (1 - f p)) * w (T.prod id) else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hS), h⟩, fun h => h.2⟩
      _ = ∑ T ∈ P_prime.powerset, ∑ S ∈ P_prime.powerset,
            if T ⊆ S then ((∏ p ∈ S, f p) * ∏ p ∈ P_prime \ S, (1 - f p)) * w (T.prod id) else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
  rw [hswap]
  refine Finset.sum_congr rfl fun T hT => ?_
  congr 1
  have hT_sub : T ⊆ P_prime := Finset.mem_powerset.mp hT
  have hbij : ∑ S ∈ P_prime.powerset.filter (fun S => T ⊆ S), (∏ p ∈ S, f p) * ∏ p ∈ P_prime \ S, (1 - f p) =
      (∏ p ∈ T, f p) * ∑ U ∈ (P_prime \ T).powerset, (∏ p ∈ U, f p) * ∏ p ∈ (P_prime \ T) \ U, (1 - f p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact Finset.sdiff_subset_sdiff hS.1 le_rfl
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro U hU
      have hU_sub : U ⊆ P_prime \ T := Finset.mem_powerset.mp hU
      have hdisj : Disjoint U T := Finset.disjoint_of_subset_left hU_sub Finset.sdiff_disjoint
      refine ⟨U ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hU_sub.trans Finset.sdiff_subset) hT_sub), Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right hdisj⟩
    · intro S hS
      have h1 := (Finset.mem_filter.mp hS).2
      have hprod1 : ∏ p ∈ S, f p = (∏ p ∈ S \ T, f p) * ∏ p ∈ T, f p := (Finset.prod_sdiff h1).symm
      have hsd : (P_prime \ T) \ (S \ T) = P_prime \ S := by
        ext p; simp only [Finset.mem_sdiff]; constructor
        · rintro ⟨⟨hpP, hpT⟩, hnot⟩; exact ⟨hpP, fun hpS => hnot ⟨hpS, hpT⟩⟩
        · rintro ⟨hpP, hpS⟩; exact ⟨⟨hpP, fun hpT => hpS (h1 hpT)⟩, fun h => hpS h.1⟩
      rw [hprod1, hsd]; ring
  rw [hbij]
  have hsum1 : ∑ U ∈ (P_prime \ T).powerset, (∏ p ∈ U, f p) * ∏ p ∈ (P_prime \ T) \ U, (1 - f p) = 1 := by
    have h1 := Finset.prod_add (f := f) (g := fun p => 1 - f p) (P_prime \ T)
    have h2 : ∏ p ∈ P_prime \ T, (f p + (1 - f p)) = 1 := Finset.prod_eq_one fun p _ => by ring
    rw [h2] at h1; exact h1.symm
  rw [hsum1, mul_one]

private lemma chen10_z_eq_z_chen_f3 (N : ℕ) : ChenBridge.chen10_z (2 * N) = z_chen N := by
  simp only [ChenBridge.chen10_z, z_chen, Nat.cast_mul, Nat.cast_ofNat]

private lemma task_z_eq_z_chen_f3 (N : ℕ) : Taske724d7d203de1af512de02c5_z (2 * N) = z_chen N := by
  simp only [Taske724d7d203de1af512de02c5_z, z_chen, Nat.cast_mul, Nat.cast_ofNat]

private lemma Dp_a2_bounds_ev_f3 :
    ∀ᶠ N : ℕ in atTop, ∀ p₁ ∈ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
      ChenBridge.chen10_z (2 * N) < ChenBridge.Dp_a2 (2 * N) p₁ ∧ 1 < ChenBridge.Dp_a2 (2 * N) p₁ := by
  filter_upwards [rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 3832 / 100000),
      rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_ge_atTop 10] with N hgap h16 hN10 p₁ hp₁
  rw [Finset.mem_filter, Finset.mem_Icc] at hp₁
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hp1_le : (p₁ : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
    refine (Nat.cast_le.mpr hp₁.1.2).trans ?_
    dsimp only [ChenBridge.P_cut_chen]
    rw [← hcast2N]
    exact Nat.floor_le (by positivity)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by
    have hz16r : (16 : ℝ) ≤ (ChenBridge.chen10_z (2 * N) : ℝ) := by
      rw [chen10_z_eq_z_chen_f3]; exact h16.trans (Nat.le_ceil _)
    have : 16 ≤ p₁ := (by exact_mod_cast hz16r : 16 ≤ ChenBridge.chen10_z (2 * N)).trans hp₁.1.1
    exact_mod_cast (by omega : 0 < p₁)
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) := by
    rw [task_z_eq_z_chen_f3]; exact Nat.le_ceil _
  have hz_s0 : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ≤
      (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 := by
    calc (2 * (N : ℝ)) ^ (496 / 1000 : ℝ)
        = ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ ChenBridge.chen_s0 := by
          rw [← Real.rpow_mul h2N_pos.le]; congr 1; norm_num [ChenBridge.chen_s0]
      _ ≤ (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 :=
          Real.rpow_le_rpow (by positivity) hz_ge (by norm_num [ChenBridge.chen_s0])
  have hdiv_ge : (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) ≤
      (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) := by
    have hexp_eq : (496 / 1000 : ℝ) + -(33268 / 100000 : ℝ) = 16332 / 100000 := by norm_num
    calc (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ)
        = (2 * (N : ℝ)) ^ ((496 / 1000 : ℝ) + -(33268 / 100000 : ℝ)) := by rw [hexp_eq]
      _ = (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) * ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))⁻¹ := by
          rw [Real.rpow_add h2N_pos, Real.rpow_neg h2N_pos.le]
      _ = (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
          (div_eq_mul_inv _ _).symm
      _ ≤ (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) :=
          div_le_div₀ (by positivity) hz_s0 hp1_pos hp1_le
  have hz_lt : (ChenBridge.chen10_z (2 * N) : ℝ) + 2 < (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) := by
    have hc : (ChenBridge.chen10_z (2 * N) : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := by
      rw [chen10_z_eq_z_chen_f3]; exact Nat.ceil_lt_add_one (by positivity)
    have hmul : 4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) := by
      have hexp_eq : (3832 / 100000 : ℝ) + (1 / 8 : ℝ) = 16332 / 100000 := by norm_num
      calc 4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (3832 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) := by rw [← Real.rpow_add h2N_pos, hexp_eq]
    linarith
  have hz_lt_Dp : (ChenBridge.chen10_z (2 * N) : ℝ) < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
    dsimp only [ChenBridge.Dp_a2]
    have hfl := Nat.lt_floor_add_one ((Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ))
    linarith
  have hz_n : ChenBridge.chen10_z (2 * N) < ChenBridge.Dp_a2 (2 * N) p₁ := by exact_mod_cast hz_lt_Dp
  have hz16 : 16 ≤ ChenBridge.chen10_z (2 * N) := by
    rw [chen10_z_eq_z_chen_f3]; exact_mod_cast (h16.trans (Nat.le_ceil _) : (16 : ℝ) ≤ z_chen N)
  exact ⟨hz_n, by omega⟩

lemma R_main_upper_and_A2_nonneg_ev :
    ∀ᶠ N : ℕ in atTop,
      R_main N * modelNorm5 (z_chen N - 1) ≤ modelNorm5 (Y_mid N - 1) ∧
      0 ≤ R_A2_cut N := by
  filter_upwards [Y_mid_ge_five_and_le_z, D_ros_bounds_ev, Dp_a2_bounds_ev_f3,
      eventually_ge_atTop 100] with N ⟨hY5, hYz1, hz16⟩ ⟨_, hDros1, _, _⟩ hDp hN100
  have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right hY5
  refine ⟨?_, ?_⟩
  · -- `R_main N ≤ sieveProductPrimeFactors (totientSieve (Y_mid N) (z_chen N))`
    let P_prime := (Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime
    let P := ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)
    have hP0 : P ≠ 0 := prodPrimesIco_ne_zero _ _
    have hsq : Squarefree P := (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)).prodPrimes_squarefree
    have hz_lt_D : z_chen N < D_ros N := by
      have hz_pos : (2 : ℝ) ≤ (z_chen N : ℝ) := by exact_mod_cast (by omega : 2 ≤ z_chen N)
      have h1 : (z_chen N : ℝ) < (z_chen N : ℝ) ^ ChenBridge.chen_s0 := by
        conv_lhs => rw [← Real.rpow_one (z_chen N : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by unfold ChenBridge.chen_s0; norm_num)
      exact_mod_cast h1.trans_le (Nat.le_ceil _)
    have hP_lt_D : ∀ p ∈ P.primeFactors, p < D_ros N := fun p hp =>
      (mem_primeFactors_prodPrimesIco.mp hp).2.2.trans hz_lt_D
    have hcert := MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight_certificate hsq hP0 hP_lt_D
    have hexp := totientSieve_mainSum_eq_prob_expectation (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)
      (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight P (D_ros N))
    have hprob_nn : ∀ S ∈ P_prime.powerset,
        0 ≤ (∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1)) * ∏ p ∈ P_prime \ S, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := fun S _ => by
      refine mul_nonneg (Finset.prod_nonneg fun p hp => ?_) (Finset.prod_nonneg fun p hp => ?_)
      · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp (by assumption) hp)).1).1
          exact_mod_cast (le_max_left 5 (Y_mid N)).trans this
        exact div_nonneg zero_le_one (by linarith)
      · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
          exact_mod_cast (le_max_left 5 (Y_mid N)).trans this
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hR_le_sf : R_main N ≤
        ∏ p ∈ P_prime, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
      rw [R_main, hexp]
      calc _ ≤ ∑ S ∈ P_prime.powerset,
              ((∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1)) * ∏ p ∈ P_prime \ S, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
                (if S = ∅ then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hprob_nn S hS)
            have hS_sub : S ⊆ P_prime := Finset.mem_powerset.mp hS
            have hS_pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hS_sub hp)).2
            have hS_dvd : S.prod id ∣ P := by
              rw [show P = P_prime.prod id from rfl]
              exact Finset.prod_dvd_prod_of_subset _ _ id hS_sub
            have hdiv_S : (S.prod id).divisors = S.powerset.image (fun T => T.prod id) := by
              have hS_sq : Squarefree (S.prod id) := hsq.squarefree_of_dvd hS_dvd
              ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
              have hpos : 0 < S.prod id := Finset.prod_pos fun p hp => (hS_pr p hp).pos
              constructor
              · rintro ⟨hd, _⟩
                refine ⟨d.primeFactors, fun q hq => ?_, ?_⟩
                · have hq' := Nat.mem_primeFactors.mp hq
                  obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq'.1.prime (hq'.2.1.trans hd)
                  rwa [(Nat.prime_dvd_prime_iff_eq hq'.1 (hS_pr r hr)).mp hqr]
                · have hd_sq : Squarefree d := hS_sq.squarefree_of_dvd hd
                  exact Nat.prod_primeFactors_of_squarefree hd_sq
              · rintro ⟨T, hTS, rfl⟩
                exact ⟨Finset.prod_dvd_prod_of_subset _ _ id hTS, hpos.ne'⟩
            have hinjS : Set.InjOn (fun T : Finset ℕ => T.prod id) (S.powerset : Set (Finset ℕ)) := by
              intro T₁ hT₁ T₂ hT₂ heq
              have hpf : ∀ T : Finset ℕ, T ⊆ S → (T.prod id).primeFactors = T := fun T hT => by
                ext q; rw [Nat.mem_primeFactors]
                have hpos : 0 < T.prod id := Finset.prod_pos fun r hr => (hS_pr r (hT hr)).pos
                refine ⟨fun ⟨hq, hqd, _⟩ => ?_, fun hq => ⟨hS_pr q (hT hq), Finset.dvd_prod_of_mem id hq, hpos.ne'⟩⟩
                obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hqd
                rwa [(Nat.prime_dvd_prime_iff_eq hq (hS_pr r (hT hr))).mp hqr]
              dsimp only at heq
              rw [← hpf T₁ (Finset.mem_powerset.mp hT₁), ← hpf T₂ (Finset.mem_powerset.mp hT₂), heq]
            have hsum_eq : ∑ T ∈ S.powerset, MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight P (D_ros N) (T.prod id) =
                ∑ d ∈ (S.prod id).divisors, MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight P (D_ros N) d := by
              rw [hdiv_S, Finset.sum_image hinjS]
            rw [hsum_eq]
            have hros := MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight_divisor_sum hcert hS_dvd
            have h1_iff : S.prod id = 1 ↔ S = ∅ := by
              constructor
              · intro h1; by_contra hne
                obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
                have hle : p ≤ 1 := Nat.le_of_dvd one_pos (h1 ▸ Finset.dvd_prod_of_mem id hp)
                have := (hS_pr p hp).two_le; omega
              · rintro rfl; simp
            by_cases hSe : S = ∅
            · rw [if_pos hSe]; rw [if_pos (h1_iff.mpr hSe)] at hros; exact hros
            · rw [if_neg hSe]; rw [if_neg (mt h1_iff.mp hSe)] at hros; exact hros
        _ = ∏ p ∈ P_prime, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
            rw [Finset.sum_eq_single ∅]
            · simp
            · intro S _ hne; simp [hne]
            · intro h; exact absurd (Finset.empty_mem_powerset _) h
    have hmul := mul_le_mul_of_nonneg_right hR_le_sf (modelNorm5_pos (z_chen N - 1)).le
    have hmn_split : (∏ p ∈ P_prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) * modelNorm5 (z_chen N - 1) ≤
        modelNorm5 (Y_mid N - 1) := by
      have hsub_u : primes5 (z_chen N - 1) = primes5 (Y_mid N - 1) ∪ P_prime := by
        ext p; simp only [primes5, P_prime, hmax, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨h5, hz⟩, hp⟩; by_cases hlt : p < Y_mid N
          · exact Or.inl ⟨⟨h5, by omega⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
        · rintro (⟨⟨h5, hy⟩, hp⟩ | ⟨⟨hy, hz⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
      have hdisj : Disjoint (primes5 (Y_mid N - 1)) P_prime := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; rw [hmax] at this; omega
      have hmn : modelNorm5 (z_chen N - 1) = modelNorm5 (Y_mid N - 1) * (∏ p ∈ P_prime, (1 - ((p : ℝ))⁻¹))⁻¹ := by
        rw [modelNorm5, modelNorm5, hsub_u, Finset.prod_union hdisj, mul_inv]
      rw [hmn, mul_left_comm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine mul_le_of_le_one_right (modelNorm5_pos _).le (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩)
        ⟨zero_le_one, le_rfl⟩ fun p hp => ⟨?_, ?_⟩).2
      · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (le_max_left 5 (Y_mid N)).trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        exact mul_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
          (inv_nonneg.mpr (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith)))
      · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (le_max_left 5 (Y_mid N)).trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        have hpos : 0 < 1 - ((p : ℝ))⁻¹ := by rw [sub_pos, inv_lt_one_iff₀]; right; linarith
        rw [← div_eq_mul_inv, div_le_one hpos]
        have : ((p : ℝ))⁻¹ ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
          rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
        linarith
    exact hmul.trans hmn_split
  · -- `0 ≤ R_A2_cut N`
    unfold R_A2_cut
    refine Finset.sum_nonneg fun j hj => ?_
    unfold R_A2_blk
    refine Finset.sum_nonneg fun p₁ hp₁ => mul_nonneg ?_ ?_
    · have hp1_f := Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1
      have hp1_pr : Nat.Prime p₁ := hp1_f.2
      have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_pr.two_le
      exact div_nonneg zero_le_one (by linarith)
    · have hp1_mem := (Finset.mem_filter.mp hp₁).1
      obtain ⟨hzD, hD1⟩ := hDp p₁ hp1_mem
      have hy_le : A2_y_blk N j ≤ ChenBridge.Dp_a2 (2 * N) p₁ :=
        (A2_y_blk_le_z N j (by omega)).trans hzD.le
      let P_prime := (Finset.Ico (max 5 (Y_mid N)) (A2_y_blk N j)).filter Nat.Prime
      let P := ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j)
      have hP0 : P ≠ 0 := prodPrimesIco_ne_zero _ _
      have hsq : Squarefree P := (ChenBridge.totientSieve (max 5 (Y_mid N)) (A2_y_blk N j) (le_max_left _ _)).prodPrimes_squarefree
      have hP_lt_D : ∀ p ∈ P.primeFactors, p < ChenBridge.Dp_a2 (2 * N) p₁ := fun p hp =>
        lt_of_lt_of_le (mem_primeFactors_prodPrimesIco.mp hp).2.2 hy_le
      have hcert := MathlibNt.SieveTheory.LinearSieve.upperRosserWeight_certificate hsq hP0 hD1 hP_lt_D
      rw [totientSieve_mainSum_eq_prob_expectation]
      refine Finset.sum_nonneg fun S hS => mul_nonneg ?_ ?_
      · refine mul_nonneg (Finset.prod_nonneg fun p hp => ?_) (Finset.prod_nonneg fun p hp => ?_)
        · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (le_max_left 5 (Y_mid N)).trans (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).1).1
          exact div_nonneg zero_le_one (by linarith)
        · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (le_max_left 5 (Y_mid N)).trans (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · have hS_sub : S ⊆ P_prime := Finset.mem_powerset.mp hS
        have hS_pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hS_sub hp)).2
        have hS_dvd : S.prod id ∣ P := Finset.prod_dvd_prod_of_subset _ _ id hS_sub
        have hdiv_S : (S.prod id).divisors = S.powerset.image (fun T => T.prod id) := by
          have hS_sq : Squarefree (S.prod id) := hsq.squarefree_of_dvd hS_dvd
          ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
          have hpos : 0 < S.prod id := Finset.prod_pos fun p hp => (hS_pr p hp).pos
          constructor
          · rintro ⟨hd, _⟩
            refine ⟨d.primeFactors, fun q hq => ?_, Nat.prod_primeFactors_of_squarefree (hS_sq.squarefree_of_dvd hd)⟩
            have hq' := Nat.mem_primeFactors.mp hq
            obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq'.1.prime (hq'.2.1.trans hd)
            rwa [(Nat.prime_dvd_prime_iff_eq hq'.1 (hS_pr r hr)).mp hqr]
          · rintro ⟨T, hTS, rfl⟩; exact ⟨Finset.prod_dvd_prod_of_subset _ _ id hTS, hpos.ne'⟩
        have hinjS : Set.InjOn (fun T : Finset ℕ => T.prod id) (S.powerset : Set (Finset ℕ)) := by
          intro T₁ hT₁ T₂ hT₂ heq
          have hpf : ∀ T : Finset ℕ, T ⊆ S → (T.prod id).primeFactors = T := fun T hT => by
            ext q; rw [Nat.mem_primeFactors]
            have hpos : 0 < T.prod id := Finset.prod_pos fun r hr => (hS_pr r (hT hr)).pos
            refine ⟨fun ⟨hq, hqd, _⟩ => ?_, fun hq => ⟨hS_pr q (hT hq), Finset.dvd_prod_of_mem id hq, hpos.ne'⟩⟩
            obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hqd
            rwa [(Nat.prime_dvd_prime_iff_eq hq (hS_pr r (hT hr))).mp hqr]
          dsimp only at heq
          rw [← hpf T₁ (Finset.mem_powerset.mp hT₁), ← hpf T₂ (Finset.mem_powerset.mp hT₂), heq]
        have hsum_eq : ∑ T ∈ S.powerset, upperRosserWeight P (ChenBridge.Dp_a2 (2 * N) p₁) (T.prod id) =
            ∑ d ∈ (S.prod id).divisors, upperRosserWeight P (ChenBridge.Dp_a2 (2 * N) p₁) d := by
          rw [hdiv_S, Finset.sum_image hinjS]
        rw [hsum_eq]
        exact le_trans (by split_ifs <;> norm_num) (upperRosserWeight_divisor_sum hcert hS_dvd)

noncomputable def D_Y_set (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor ((2 * (N : ℝ)) ^ (45 / 10000 : ℝ)))).filter
    (fun d => d ∣ ChenBridge.prodPrimesIco 5 (Y_mid N))

noncomputable def w_Y_wt (N : ℕ) (h5Y : 5 ≤ Y_mid N) (d : ℕ) : ℝ :=
  ChenBridge.brunWeights (bpY_N N h5Y).P (fun i => 2 * (bpY_N N h5Y).r i) d

lemma bpY_eq_DY_sum (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∃ h5Y : 5 ≤ Y_mid N,
      (∀ q : ℕ, 0 < q → brunU_part (bpY_N N h5Y) q = ∑ d ∈ D_Y_set N, if d ∣ q then w_Y_wt N h5Y d else 0) ∧
      (∀ d ∈ D_Y_set N, 1 ≤ d ∧ (d : ℝ) ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) ∧ Nat.Coprime d 6 ∧
        (∀ p, p ∣ d → Nat.Prime p → p < Y_mid N) ∧ |w_Y_wt N h5Y d| ≤ 1) := by
  let C23 := (chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK 5 5 le_rfl le_rfl).Cfin
  have hC23_pos : 0 < C23 := (chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK 5 5 le_rfl le_rfl).hCfin_pos
  filter_upwards [Y_mid_ge_five_and_le_z, Y_mid_eventually,
      rpow_ev_ge_2c (4 * C23 * 2 ^ 74 + 4) (by norm_num : (0 : ℝ) < 43 / 100000),
      eventually_ge_atTop 100] with N ⟨h5Y, _, _⟩ hYm hgap hN100
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let bp := bpY_N N h5Y
  have hprod_le_D : bp.Cfin * (Y_mid N : ℝ) ^ 74 ≤ (Nat.floor ((2 * (N : ℝ)) ^ (45 / 10000 : ℝ)) : ℝ) := by
    have hCeq : bp.Cfin = C23 := rfl
    rw [hCeq]
    have hY74 : (Y_mid N : ℝ) ^ 74 ≤ 2 ^ 74 * (2 * (N : ℝ)) ^ (407 / 100000 : ℝ) := by
      calc (Y_mid N : ℝ) ^ 74 ≤ (2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ^ 74 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hYm.2.2.2.2.2.2 74
        _ = 2 ^ 74 * ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ^ 74 := by ring
        _ = 2 ^ 74 * (2 * (N : ℝ)) ^ (407 / 100000 : ℝ) := by
            rw [← Real.rpow_mul_natCast h2N_pos.le]; congr 2; norm_num
    have hfl : (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) - 1 < (Nat.floor ((2 * (N : ℝ)) ^ (45 / 10000 : ℝ)) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (45 / 10000 : ℝ))]
    have hmul : C23 * (2 ^ 74 * (2 * (N : ℝ)) ^ (407 / 100000 : ℝ)) + 1 ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (407 / 100000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      have hprod : (2 * (N : ℝ)) ^ (407 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (43 / 100000 : ℝ) =
          (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      have hstep : (2 * (N : ℝ)) ^ (407 / 100000 : ℝ) * (4 * C23 * 2 ^ 74 + 4) ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) := by
        rw [← hprod]; exact mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg h2N_pos.le _)
      have hC1 : C23 * (2 ^ 74 * (2 * (N : ℝ)) ^ (407 / 100000 : ℝ)) + 1 ≤
          (2 * (N : ℝ)) ^ (407 / 100000 : ℝ) * (C23 * 2 ^ 74 + 1) := by
        have hrew : C23 * (2 ^ 74 * (2 * (N : ℝ)) ^ (407 / 100000 : ℝ)) + (2 * (N : ℝ)) ^ (407 / 100000 : ℝ) =
            (2 * (N : ℝ)) ^ (407 / 100000 : ℝ) * (C23 * 2 ^ 74 + 1) := by ring
        linarith only [hr1, hrew]
      have hC2 : C23 * 2 ^ 74 + 1 ≤ 4 * C23 * 2 ^ 74 + 4 := by
        have hpos : 0 ≤ C23 * (2 : ℝ) ^ 74 := by positivity
        linarith only [hpos]
      exact hC1.trans ((mul_le_mul_of_nonneg_left hC2 (Real.rpow_nonneg h2N_pos.le _)).trans hstep)
    have hmul2 : C23 * (Y_mid N : ℝ) ^ 74 ≤ C23 * (2 ^ 74 * (2 * (N : ℝ)) ^ (407 / 100000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hY74 hC23_pos.le
    linarith only [hmul2, hmul, hfl]
  refine ⟨h5Y, ?_, ?_⟩
  · intro q hq
    have hP_elem : ∀ i, ∀ p ∈ bp.P i, Nat.Prime p ∧ 5 ≤ p ∧ p < Y_mid N ∧ 5 ≤ p :=
      fun i p hp => let h := bp.hprime i p hp; ⟨h.1, h.2.2.2, h.2.2.1, h.2.2.2⟩
    have hchoices : ∀ f ∈ @ErdosStraus.BrunHooley.choices bp.ι ℕ bp.fintype_ι bp.decEq_ι
        bp.P (fun i => 2 * bp.r i + 1), ErdosStraus.BrunHooley.selectedProduct f ≤ Nat.floor ((2 * (N : ℝ)) ^ (45 / 10000 : ℝ)) := by
      intro f hf
      have hexp : bp.exp_bd = 74 := rfl
      have hpr := (hexp ▸ bp.hprod_le f hf : (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ bp.Cfin * (Y_mid N : ℝ) ^ 74)
      exact_mod_cast hpr.trans hprod_le_D
    exact @Step4ExtraInputs.brun_upper_Bset_gen exps bp.ι bp.fintype_ι bp.decEq_ι
      bp.P bp.r (Y_mid N) (Nat.floor ((2 * (N : ℝ)) ^ (45 / 10000 : ℝ))) hP_elem bp.hdisj hchoices q hq
  · intro d hd
    have hd_f := Finset.mem_filter.mp hd
    have hd_icc := Finset.mem_Icc.mp hd_f.1
    have hp_info : ∀ p, p ∣ d → Nat.Prime p → 5 ≤ p ∧ p < Y_mid N := fun p hpd hp =>
      (mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono hd_f.2 (prodPrimesIco_ne_zero _ _)
        (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))).2
    refine ⟨hd_icc.1, (by exact_mod_cast hd_icc.2 : (d : ℝ) ≤ _).trans (Nat.floor_le (by positivity)), ?_, fun p hpd hp => (hp_info p hpd hp).2, ?_⟩
    · refine Nat.coprime_of_dvd fun p hp hpd hp6 => ?_
      have hp5 := (hp_info p hpd hp).1
      rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hp6) with h2 | h3
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
    · exact abs_brunWeights_le_one bp.P (fun i p hp => (bp.hprime i p hp).1) bp.hdisj (fun i => 2 * bp.r i) d

/-- Pointwise bound on `boxConv` restricted to `winI N \ hiI N`: `≤ (1 / 10^15) * (K + 1) * N * singSeries5 m`. -/
lemma boxConv_tinyPairModel_cut_le :
    ∀ᶠ N : ℕ in atTop, ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
      ∀ (h : ℕ → ℝ), (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
        ∀ m ∈ Finset.Ioc N (2 * N),
          boxConv N (fun p => if p ∈ winI N \ hiI N then tinyPairModel N c₁ p else 0) h m ≤
            (1 / 10 ^ 15 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  have hlog_big : ∀ᶠ N : ℕ in atTop, 18 * (10 ^ 15 : ℝ) * Cm ^ 4 + 10 ≤ (Real.log (2 * (N : ℝ))) ^ 6 := by
    have h1 := ((tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop
      (18 * (10 ^ 15 : ℝ) * Cm ^ 4 + 10)
    filter_upwards [h1, eventually_ge_atTop 10] with N hN hN10
    have hl : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N])
    exact hN.trans (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hl 6)
  filter_upwards [Y_mid_eventually, hiI_bounds_ev, hlog_big, eventually_ge_atTop 1000] with N hYm hhi hL6 hN1000
  intro c₁ c₂ K hK h hh m hm
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hY_le2N : (Y_mid N : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 := hYm.2.2.2.2.2.2
    have h2 : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h3 : 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ 2 * N))
      calc 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 : ℝ) := by rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
        _ = 2 * (N : ℝ) := Real.rpow_one _
    linarith
  have hZ_le2N : (Z_cram N : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h3 : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ 2 * N))
      have hsq : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) = 2 * (N : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      nlinarith
    linarith
  have hZ_ge2 : 2 ≤ Z_cram N := by
    have hlt : (1 : ℝ) < (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < 2 * N)) (by norm_num)
    have h1 : (1 : ℝ) < (Z_cram N : ℝ) := hlt.trans_le (Nat.le_ceil _)
    exact Nat.succ_le_of_lt (by exact_mod_cast h1 : 1 < Z_cram N)
  have hmY_le : modelNorm5 (Y_mid N) ≤ Cm * Real.log (2 * (N : ℝ)) :=
    (hCm (Y_mid N) (by omega)).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y_mid N)) hY_le2N) hCm_pos.le)
  have hmZ_le : modelNorm5 (Z_cram N) ≤ Cm * Real.log (2 * (N : ℝ)) :=
    (hCm (Z_cram N) hZ_ge2).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < Z_cram N)) hZ_le2N) hCm_pos.le)
  have hcard_cut : ((winI N \ hiI N).card : ℝ) ≤ 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 := by
    have hsub : winI N \ hiI N ⊆ Finset.Icc 1 (N_cut N) := fun a ha => by
      simp only [Finset.mem_sdiff, winI, hiI, Finset.mem_Ioc, Finset.mem_Icc] at ha ⊢
      exact ⟨by omega, by omega⟩
    have hc : (winI N \ hiI N).card ≤ N_cut N := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    exact (by exact_mod_cast hc : ((winI N \ hiI N).card : ℝ) ≤ (N_cut N : ℝ)).trans (Nat.floor_le (by positivity))
  have hpt : ∀ a ∈ winI N,
      (if a < m ∧ m - a ∈ winI N then (if a ∈ winI N \ hiI N then tinyPairModel N c₁ a else 0) * h (m - a) else 0) ≤
      if a ∈ winI N \ hiI N then 9 * K * (Cm * Real.log (2 * (N : ℝ))) ^ 4 else 0 := fun a ha => by
    by_cases hcut : a ∈ winI N \ hiI N
    · rw [if_pos hcut, if_pos hcut]
      by_cases hcond : a < m ∧ m - a ∈ winI N
      · rw [if_pos hcond]
        have ht_le : tinyPairModel N c₁ a ≤ 3 * (modelNorm5 (Y_mid N)) ^ 2 := by
          unfold tinyPairModel; split_ifs
          · have h1 := (cramer5_bounds (Y_mid N) a).2; have h2 := (cramer5_bounds (Y_mid N) (a + 2)).2
            nlinarith [(cramer5_bounds (Y_mid N) a).1, (cramer5_bounds (Y_mid N) (a + 2)).1]
          · positivity
        have hp_le : pairModel N c₂ (m - a) ≤ 3 * (modelNorm5 (Z_cram N)) ^ 2 := by
          unfold pairModel; split_ifs
          · have h1 := (cramer5_bounds (Z_cram N) (m - a)).2; have h2 := (cramer5_bounds (Z_cram N) (m - a + 2)).2
            nlinarith [(cramer5_bounds (Z_cram N) (m - a)).1, (cramer5_bounds (Z_cram N) (m - a + 2)).1]
          · positivity
        have hh_le : h (m - a) ≤ 3 * K * (modelNorm5 (Z_cram N)) ^ 2 :=
          (hh (m - a) hcond.2).2.trans ((mul_le_mul_of_nonneg_left hp_le hK).trans_eq (by ring))
        have hmY0 : 0 ≤ modelNorm5 (Y_mid N) := (modelNorm5_pos _).le
        have hmZ0 : 0 ≤ modelNorm5 (Z_cram N) := (modelNorm5_pos _).le
        calc tinyPairModel N c₁ a * h (m - a)
            ≤ (3 * (modelNorm5 (Y_mid N)) ^ 2) * (3 * K * (modelNorm5 (Z_cram N)) ^ 2) :=
              mul_le_mul ht_le hh_le (hh (m - a) hcond.2).1 (by positivity)
          _ = 9 * K * ((modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2) := by ring
          _ ≤ 9 * K * ((Cm * Real.log (2 * (N : ℝ))) ^ 2 * (Cm * Real.log (2 * (N : ℝ))) ^ 2) := by
              gcongr
          _ = 9 * K * (Cm * Real.log (2 * (N : ℝ))) ^ 4 := by ring
      · rw [if_neg hcond]; positivity
    · simp [hcut]
  unfold boxConv boxConvOn
  calc ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then (if a ∈ winI N \ hiI N then tinyPairModel N c₁ a else 0) * h (m - a) else 0)
      ≤ ∑ a ∈ winI N, if a ∈ winI N \ hiI N then 9 * K * (Cm * Real.log (2 * (N : ℝ))) ^ 4 else 0 := Finset.sum_le_sum hpt
    _ = ((winI N \ hiI N).card : ℝ) * (9 * K * (Cm * Real.log (2 * (N : ℝ))) ^ 4) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.sdiff_subset]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10) * (9 * K * (Cm * Real.log (2 * (N : ℝ))) ^ 4) := by gcongr
    _ = (18 * Cm ^ 4 / (Real.log (2 * (N : ℝ))) ^ 6) * K * (N : ℝ) := by
        have hne : Real.log (2 * (N : ℝ)) ≠ 0 := hlog_pos.ne'
        field_simp [hne]; ring
    _ ≤ (1 / 10 ^ 15 : ℝ) * K * (N : ℝ) := by
        have hrat : 18 * Cm ^ 4 / (Real.log (2 * (N : ℝ))) ^ 6 ≤ 1 / 10 ^ 15 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat hK) (Nat.cast_nonneg _)
    _ ≤ (1 / 10 ^ 15 : ℝ) * (K + 1) * (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ (1 / 10 ^ 15 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m :=
        le_mul_of_one_le_right (by positivity) (one_le_singSeries5_f3 m)

end Final3Helpers

/-! ## Part 2: Final Transfer Inequality `hTrans_final` -/

section Final3Transfer

set_option maxHeartbeats 1200000 in
/-- Final transfer inequality: `κ = 109 / 100000`, exceptional set `≤ 2 * N^(1 - 1/10000)`,
error `≤ (11 / 10^13) * (K + 1) * N * singSeries5 m`. -/
lemma hTrans_final :
    ∀ᶠ N : ℕ in atTop, ∀ (c₁ c₂ : ℕ), c₁ ∈ R18 → c₂ ∈ R18 →
      ∀ {K : ℝ}, 0 ≤ K → ∀ (h : ℕ → ℝ),
        (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
        ∃ E ⊆ Finset.Ioc N (2 * N), (E.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) ∧
          ∀ m ∈ Finset.Ioc N (2 * N), m ∉ E → Nat.ModEq 18 m (c₁ + c₂) →
            (109 / 100000 : ℝ) * boxConv N (pairModel N c₁) h m -
              (11 / 10 ^ 13 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m ≤
              boxConv N (F_chen N c₁) h m := by
  let inps := ChenBridgeImpl.chenGrhInputs_impl
  let exps := ChenBridgeImpl.step4ExtraInputs_impl
  obtain ⟨_, _, hRM3_pb⟩ := R_M3_main_pos_and_bound
  have hCscale_ev : ∀ᶠ N : ℕ in atTop,
      (10 ^ 7 : ℝ) * ((2 * (bpS_K0 : ℝ) + 14 + 4 * Real.log (2 * (N : ℝ))) + 2) ^ 2 *
        (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    have hlog := log_le_rpow_ev (10 ^ 7 * (4 * (bpS_K0 : ℝ) + 20) ^ 2) 2 (8 / 10000000 : ℝ) (by norm_num)
    filter_upwards [hlog, eventually_ge_atTop 100] with N hl hN100
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith [Real.log_nonneg h2N1]
    have h1 : (2 * (bpS_K0 : ℝ) + 14 + 4 * Real.log (2 * (N : ℝ))) + 2 ≤
        (4 * (bpS_K0 : ℝ) + 20) * (Real.log (2 * (N : ℝ)) + 1) := by
      have : (0 : ℝ) ≤ (bpS_K0 : ℝ) := Nat.cast_nonneg _
      nlinarith [Real.log_nonneg h2N1]
    have hsq : ((2 * (bpS_K0 : ℝ) + 14 + 4 * Real.log (2 * (N : ℝ))) + 2) ^ 2 ≤
        (4 * (bpS_K0 : ℝ) + 20) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      have hnn : 0 ≤ (2 * (bpS_K0 : ℝ) + 14 + 4 * Real.log (2 * (N : ℝ))) + 2 := by
        linarith [Real.log_nonneg h2N1, show (0 : ℝ) ≤ (bpS_K0 : ℝ) from Nat.cast_nonneg _]
      have := pow_le_pow_left₀ hnn h1 2
      simpa [mul_pow] using this
    calc _ ≤ (10 ^ 7 * (4 * (bpS_K0 : ℝ) + 20) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
              (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by nlinarith [hsq, Real.rpow_nonneg h2N_pos.le (2 / 10000000 : ℝ)]
      _ ≤ (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  filter_upwards [W_sieved_le_F_chen exps, stage_all_fourier_bound,
      S_cram_eq_ite exps, B_U_eq_Bset exps, B_L_eq_Bset exps, Db_bounds_ev, card_bpS_ι_le,
      w_N_bounds_ev4 inps, w_M3_sm_sharp_upper, w_tail_sm_sharp_upper,
      chen_net_margin_ev, R_M3_main_sharp_upper, R_main_upper_and_A2_nonneg_ev, hRM3_pb,
      midBrunMean_bounds_ev, mid_centered_fourier_bound exps, bpY_eq_DY_sum exps,
      markov_bessel_card_linear (1 / 10 ^ 14) (by norm_num),
      boxConv_bpS_BU_sub_ind_le, boxConv_bpS_BU_sub_ind_swap_le, boxConv_bpS_ind_sub_BL_le,
      boxConv_bpY_BU_sub_ind_le, boxConv_bpY_BU_sub_ind_swap_le,
      boxConv_tinyPairModel_cut_le, tinyPairModel_smallPairModel_diff, cramer_on_frozen_test,
      modelNorm5_ratio_bounds_ev, modelNorm5_tight_eventually,
      hiI_subset_winI, hiI_bounds_ev, hCscale_ev, eventually_ge_atTop 1000] with
      N hWleF hFourAll hScram hBU_eq hBL_eq hDb hcardS
      ⟨hw4_pt, _, _⟩ hwM3 hwTail hMargin hRM3_up ⟨hRmain_up, hRA2_nn⟩ hRM3_info
      hMidMean hMidFour hbpY_exp hMarkov
      hBrun1 hBrun2 hBrun3 hBrunY1 hBrunY2 hCut hTiny hFroz
      ⟨_, hmzY, hmPY, hmY1_lo, hmY1_hi⟩ ⟨hmY_tight, _, _, _⟩ hhi_sub ⟨hNcut1, hNcut2N, _⟩ hCscale hN1000
  obtain ⟨h5Y, hYP, hMeanBd⟩ := hMidMean
  obtain ⟨h5Y', hYP', hMidFour'⟩ := hMidFour
  obtain ⟨h5Y'', hbpY_eq, hDY_prop⟩ := hbpY_exp
  obtain ⟨_, hBrun1'⟩ := hBrun1
  obtain ⟨_, hBrun2'⟩ := hBrun2
  obtain ⟨_, hBrun3'⟩ := hBrun3
  obtain ⟨_, hBrunY1'⟩ := hBrunY1
  obtain ⟨_, hBrunY2'⟩ := hBrunY2
  intro c₁ c₂ hc₁ hc₂ K hK h hh
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hmax5 : max 5 (Y_mid N) = Y_mid N := max_eq_right h5Y
  -- Scalar constants:
  let C_pos : ℝ := modelNorm5 (z_chen N - 1) * (R_main N - (1 / 2 : ℝ) * R_A2_cut N)
  let C_neg : ℝ := (1 / 2 : ℝ) * modelNorm5 (z_chen N - 1) * R_M3_main N * ((3632 / 10000 : ℝ) + 45 / 10000)
  have hCneg_nn : 0 ≤ C_neg := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (modelNorm5_pos _).le) hRM3_info.2.1) (by norm_num)
  have hCneg_ub : C_neg ≤ modelNorm5 (Y_mid N - 1) := by
    have he3 : Real.exp Real.eulerMascheroniConstant ≤ 3 := by
      have hev : ∀ᶠ n : ℕ in atTop, (harmonic n : ℝ) - Real.log (n : ℝ) ≤ 1 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hstep : ∀ k : ℕ, 2 ≤ k → (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := fun k hk => by
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
          rw [hsub, ← Real.log_div (by linarith) (by linarith)]
          have h1 : 1 - (1 : ℝ) / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
          have h2 : Real.log (((k : ℝ) - 1) / (k : ℝ)) ≤ -(1 / (k : ℝ)) := by
            have heq : ((k : ℝ) - 1) / (k : ℝ) = 1 - 1 / (k : ℝ) := by field_simp [show (k : ℝ) ≠ 0 by linarith]
            rw [heq]; exact (Real.log_le_log (by rw [sub_pos, div_lt_one (by linarith)]; linarith) h1).trans (Real.log_exp _).le
          have h3 : Real.log ((k : ℝ) / ((k : ℝ) - 1)) = -Real.log (((k : ℝ) - 1) / (k : ℝ)) := by
            rw [← Real.log_inv, inv_div]
          linarith
        have hind : ∀ m : ℕ, 1 ≤ m → (harmonic m : ℝ) - Real.log (m : ℝ) ≤ 1 := fun m hm => by
          induction m, hm using Nat.le_induction with
          | base => simp [harmonic]
          | succ r hr ihr =>
            have hhar : (harmonic (r + 1) : ℝ) = (harmonic r : ℝ) + (1 : ℝ) / ((r + 1 : ℕ) : ℝ) := by
              rw [harmonic_succ]; push_cast; ring
            have hst := hstep (r + 1) (by omega)
            simp only [Nat.add_sub_cancel] at hst
            linarith
        exact hind n hn
      have hγ1 : Real.eulerMascheroniConstant ≤ 1 := le_of_tendsto Real.tendsto_harmonic_sub_log hev
      exact (Real.exp_le_exp.mpr hγ1).trans (by linarith [Real.exp_one_lt_d9])
    have h1 := mul_le_mul_of_nonneg_right hRM3_up (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000))
    have h2 : C_neg = R_M3_main N * modelNorm5 (z_chen N - 1) * ((1 / 2 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000)) := by
      dsimp [C_neg]; ring
    rw [h2]; refine h1.trans ?_
    have hnum : 2 * Real.exp Real.eulerMascheroniConstant * (2501 / 9800 : ℝ) * ((1 / 2 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000)) ≤ 1 := by
      linarith only [he3]
    calc (2 * Real.exp Real.eulerMascheroniConstant * (2501 / 9800 : ℝ) * modelNorm5 (Y_mid N - 1)) *
          ((1 / 2 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000))
        = (2 * Real.exp Real.eulerMascheroniConstant * (2501 / 9800 : ℝ) * ((1 / 2 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000))) *
            modelNorm5 (Y_mid N - 1) := by ring
      _ ≤ 1 * modelNorm5 (Y_mid N - 1) := mul_le_mul_of_nonneg_right hnum (modelNorm5_pos _).le
      _ = modelNorm5 (Y_mid N - 1) := one_mul _
  have hCpos_ub : C_pos ≤ modelNorm5 (Y_mid N - 1) := by
    have hexp : C_pos = R_main N * modelNorm5 (z_chen N - 1) - (1 / 2 : ℝ) * R_A2_cut N * modelNorm5 (z_chen N - 1) := by
      dsimp [C_pos]; ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * R_A2_cut N * modelNorm5 (z_chen N - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) hRA2_nn) (modelNorm5_pos _).le
    linarith only [hexp, hRmain_up, hnn]
  have hCpos_pos : 0 < C_pos := by
    have h1 : (11 / 10000 : ℝ) * modelNorm5 (Y_mid N - 1) ≤ C_pos * (1 - 2 / 10 ^ 15 : ℝ) - C_neg * (1 + 2 / 10 ^ 15 : ℝ) := hMargin
    have hpos : 0 < (11 / 10000 : ℝ) * modelNorm5 (Y_mid N - 1) := mul_pos (by norm_num) (modelNorm5_pos _)
    linarith only [h1, hpos, hCneg_nn]
  have hmP_nn : 0 ≤ modelNorm5 (P_two N - 1) := (modelNorm5_pos _).le
  have hmz_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  have hmY_nn : 0 ≤ modelNorm5 (Y_mid N) := (modelNorm5_pos _).le
  have hmY1_nn : 0 ≤ modelNorm5 (Y_mid N - 1) := (modelNorm5_pos _).le
  let μ_U : ℝ := midBrunMean N true h5Y hYP
  let μ_L : ℝ := midBrunMean N false h5Y hYP
  let V_mid : ℝ := ∏ p ∈ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))
  have hV_mul : V_mid * modelNorm5 (P_two N - 1) = modelNorm5 (Y_mid N - 1) := by
    have hsub : primes5 (P_two N - 1) = primes5 (Y_mid N - 1) ∪ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime := by
      ext p; simp only [primes5, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h5, hp2⟩, hp⟩; by_cases hlt : p < Y_mid N
        · exact Or.inl ⟨⟨h5, by omega⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
      · rintro (⟨⟨h5, hy⟩, hp⟩ | ⟨⟨hy, hp2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint (primes5 (Y_mid N - 1)) ((Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega
    have hV_pos : 0 < V_mid := Finset.prod_pos fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5Y.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [modelNorm5, modelNorm5, hsub, Finset.prod_union hdisj, mul_inv]
    have hV_eq : V_mid = ∏ p ∈ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹) :=
      Finset.prod_congr rfl fun p _ => by rw [one_div]
    rw [← hV_eq]; field_simp [hV_pos.ne']
  have hμU_mul : μ_U * modelNorm5 (P_two N - 1) ≤ (1 + 1 / 10 ^ 14 : ℝ) * modelNorm5 (Y_mid N - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hMeanBd.2.1 (modelNorm5_pos (P_two N - 1)).le
    calc μ_U * modelNorm5 (P_two N - 1) ≤ V_mid * (1 + 1 / 10 ^ 14 : ℝ) * modelNorm5 (P_two N - 1) := h1
      _ = (1 + 1 / 10 ^ 14 : ℝ) * (V_mid * modelNorm5 (P_two N - 1)) := by ring
      _ = _ := by rw [hV_mul]
  have hμL_mul : (1 - 1 / 10 ^ 14 : ℝ) * modelNorm5 (Y_mid N - 1) ≤ μ_L * modelNorm5 (P_two N - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hMeanBd.2.2.1 (modelNorm5_pos (P_two N - 1)).le
    calc (1 - 1 / 10 ^ 14 : ℝ) * modelNorm5 (Y_mid N - 1)
        = (1 - 1 / 10 ^ 14 : ℝ) * (V_mid * modelNorm5 (P_two N - 1)) := by rw [hV_mul]
      _ = V_mid * (1 - 1 / 10 ^ 14 : ℝ) * modelNorm5 (P_two N - 1) := by ring
      _ ≤ μ_L * modelNorm5 (P_two N - 1) := h1
  have hμL_nn : 0 ≤ μ_L := le_trans (mul_nonneg hMeanBd.2.2.2.2 (by norm_num)) hMeanBd.2.2.1
  -- Define the 3 scaled centered middle-prime error functions on `winI N`:
  let S₁ : ℝ := C_pos * (1 - 2 / 10 ^ 15 : ℝ) * (3 * modelNorm5 (P_two N - 1))
  let S₂ : ℝ := C_neg * (1 + 2 / 10 ^ 15 : ℝ) * (3 * modelNorm5 (P_two N - 1))
  let S₃ : ℝ := modelNorm5 (z_chen N - 1) * (1 + 2 / 10 ^ 15 : ℝ) * (3 * modelNorm5 (P_two N - 1))
  have hS1_nn : 0 ≤ S₁ := mul_nonneg (mul_nonneg hCpos_pos.le (by norm_num)) (mul_nonneg (by norm_num) hmP_nn)
  have hS2_nn : 0 ≤ S₂ := mul_nonneg (mul_nonneg hCneg_nn (by norm_num)) (mul_nonneg (by norm_num) hmP_nn)
  have hS3_nn : 0 ≤ S₃ := mul_nonneg (mul_nonneg hmz_nn (by norm_num)) (mul_nonneg (by norm_num) hmP_nn)
  let f_mid1 : ℕ → ℝ := fun p => if p ∈ hiI N ∧ p ≡ c₁ [MOD 18] then
    S₁ * (brunU_part (bpY_N N h5Y) p * brunU_part (bpY_N N h5Y) (p + 2) * (midBrunVal N false h5Y hYP p - μ_L)) else 0
  let f_mid2 : ℕ → ℝ := fun p => if p ∈ hiI N ∧ p ≡ c₁ [MOD 18] then
    S₂ * (B_U N p * brunU_part (bpY_N N h5Y) (p + 2) * (midBrunVal N true h5Y hYP (p + 2) - μ_U)) else 0
  let f_mid3 : ℕ → ℝ := fun p => if p ∈ hiI N ∧ p ≡ c₁ [MOD 18] then
    S₃ * (brunU_part (bpY_N N h5Y) p * (B_U N (p + 2) - B_L N (p + 2)) * (midBrunVal N true h5Y hYP p - μ_U)) else 0
  -- Verify Fourier bounds `≤ (2N)^(1 - 51/10^6)` for `W_sieved - Surr_total`, `f_mid1`, `f_mid2`, `f_mid3`!
  have hBset_prop : ∀ d ∈ B_set N, 1 ≤ d ∧ (d : ℝ) ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) ∧ Nat.Coprime d 6 ∧
      (∀ p, p ∣ d → Nat.Prime p → p < Y_mid N) := fun d hd => by
    have hd_f := Finset.mem_filter.mp hd
    have hd_icc := Finset.mem_Icc.mp hd_f.1
    have hp_info : ∀ p, p ∣ d → Nat.Prime p → 5 ≤ p ∧ p < Y_mid N := fun p hpd hp => by
      have h := (mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono hd_f.2 (prodPrimesIco_ne_zero _ _)
        (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))).2
      rw [hmax5] at h; exact h
    refine ⟨hd_icc.1, (by exact_mod_cast hd_icc.2 : (d : ℝ) ≤ (D_b N : ℝ)).trans
      (hDb.2.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))), ?_, fun p hpd hp => (hp_info p hpd hp).2⟩
    refine Nat.coprime_of_dvd fun p hp hpd hp6 => ?_
    have hp5 := (hp_info p hpd hp).1
    rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hp6) with h2 | h3
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
  have hS_bound : ∀ S : ℝ, 0 ≤ S → S ≤ 10 ^ 7 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) →
      ∀ (C_w : ℝ), 0 ≤ C_w → C_w ≤ (2 * (bpS_K0 : ℝ) + 14 + 4 * Real.log (2 * (N : ℝ))) + 2 →
      S * (C_w ^ 2 * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ) := by
    intro S hS0 hS C_w hCw0 hCw
    have hCw2 : C_w ^ 2 ≤ ((2 * (bpS_K0 : ℝ) + 14 + 4 * Real.log (2 * (N : ℝ))) + 2) ^ 2 :=
      pow_le_pow_left₀ hCw0 hCw 2
    calc S * (C_w ^ 2 * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ))
        = (S * C_w ^ 2) * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := by ring
      _ ≤ (10 ^ 7 * ((2 * (bpS_K0 : ℝ) + 14 + 4 * Real.log (2 * (N : ℝ))) + 2) ^ 2 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) *
            (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 := mul_le_mul hS hCw2 (sq_nonneg _) (by positivity)
          linarith only [h1]
      _ ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hmY_sq_tight : (modelNorm5 (Y_mid N)) ^ 2 ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
    have h1 := pow_le_pow_left₀ (modelNorm5_pos _).le hmY_tight 2
    rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le] at h1
    exact h1.trans_eq (by congr 1; norm_num)
  have hmP_le : modelNorm5 (P_two N - 1) ≤ 300 * modelNorm5 (Y_mid N) := (div_le_iff₀ (modelNorm5_pos _)).mp hmPY
  have hmz_le : modelNorm5 (z_chen N - 1) ≤ 2280 * modelNorm5 (Y_mid N) := (div_le_iff₀ (modelNorm5_pos _)).mp hmzY
  have hS1_le : S₁ ≤ 10 ^ 7 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
    have h1 : S₁ ≤ modelNorm5 (Y_mid N) * 1 * (3 * (300 * modelNorm5 (Y_mid N))) := by
      dsimp [S₁]
      refine mul_le_mul (mul_le_mul (hCpos_ub.trans hmY1_hi) (by norm_num) (by norm_num) hmY_nn)
        (by linarith only [hmP_le]) (by positivity) (by positivity)
    have h2 : modelNorm5 (Y_mid N) * 1 * (3 * (300 * modelNorm5 (Y_mid N))) = 900 * (modelNorm5 (Y_mid N)) ^ 2 := by ring
    linarith only [h1, h2, hmY_sq_tight, sq_nonneg (modelNorm5 (Y_mid N))]
  have hS2_le : S₂ ≤ 10 ^ 7 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
    have h1 : S₂ ≤ modelNorm5 (Y_mid N) * 2 * (3 * (300 * modelNorm5 (Y_mid N))) := by
      dsimp [S₂]
      refine mul_le_mul (mul_le_mul (hCneg_ub.trans hmY1_hi) (by norm_num) (by norm_num) hmY_nn)
        (by linarith only [hmP_le]) (by positivity) (by positivity)
    have h2 : modelNorm5 (Y_mid N) * 2 * (3 * (300 * modelNorm5 (Y_mid N))) = 1800 * (modelNorm5 (Y_mid N)) ^ 2 := by ring
    linarith only [h1, h2, hmY_sq_tight, sq_nonneg (modelNorm5 (Y_mid N))]
  have hS3_le : S₃ ≤ 10 ^ 7 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
    have h1 : S₃ ≤ (2280 * modelNorm5 (Y_mid N)) * 2 * (3 * (300 * modelNorm5 (Y_mid N))) := by
      dsimp [S₃]
      refine mul_le_mul (mul_le_mul hmz_le (by norm_num) (by norm_num) (by positivity))
        (by linarith only [hmP_le]) (by positivity) (by positivity)
    have h2 : (2280 * modelNorm5 (Y_mid N)) * 2 * (3 * (300 * modelNorm5 (Y_mid N))) = 4104000 * (modelNorm5 (Y_mid N)) ^ 2 := by ring
    linarith only [h1, h2, hmY_sq_tight, sq_nonneg (modelNorm5 (Y_mid N))]
  have hF_stage : ∀ θ : ℝ, ‖realFourier (winI N) (fun p => W_sieved N c₁ p - Surr_total N c₁ p) θ‖ ≤
      (2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ) := fun θ =>
    (hFourAll c₁ hc₁ θ).trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  have hF_mid1 : ∀ θ : ℝ, ‖realFourier (winI N) f_mid1 θ‖ ≤ (2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ) := fun θ => by
    have heq : realFourier (winI N) f_mid1 θ =
        (S₁ : ℂ) * realFourier (winI N) (fun p => if p ∈ hiI N ∧ p ≡ c₁ [MOD 18] then
          (∑ d₁ ∈ D_Y_set N, if d₁ ∣ p then w_Y_wt N h5Y d₁ else 0) *
          (∑ d₂ ∈ D_Y_set N, if d₂ ∣ p + 2 then w_Y_wt N h5Y d₂ else 0) *
          (midBrunVal N false h5Y hYP p - μ_L) else 0) θ := by
      rw [← realFourier_scale]; unfold realFourier
      refine Finset.sum_congr rfl fun p _ => ?_; congr 1; congr 1
      by_cases hcond : p ∈ hiI N ∧ p ≡ c₁ [MOD 18]
      · simp only [f_mid1, hcond, and_self, ↓reduceIte]
        have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hcond.1).1; omega
        rw [hbpY_eq p hp_pos, hbpY_eq (p + 2) (by omega)]
      · simp [f_mid1, hcond]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS1_nn]
    have hb := hMidFour' c₁ hc₁ (D_Y_set N) (D_Y_set N) (w_Y_wt N h5Y) (w_Y_wt N h5Y) 1 (by norm_num)
      hDY_prop hDY_prop false false θ
    refine (mul_le_mul_of_nonneg_left hb hS1_nn).trans ?_
    exact hS_bound S₁ hS1_nn hS1_le 1 (by norm_num)
      (by have : (0 : ℝ) ≤ (bpS_K0 : ℝ) := Nat.cast_nonneg _; linarith only [this, Real.log_nonneg h2N1])
  have hF_mid2 : ∀ θ : ℝ, ‖realFourier (winI N) f_mid2 θ‖ ≤ (2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ) := fun θ => by
    have heq : realFourier (winI N) f_mid2 θ =
        (S₂ : ℂ) * realFourier (winI N) (fun p => if p ∈ hiI N ∧ p ≡ c₁ [MOD 18] then
          (∑ d₁ ∈ B_set N, if d₁ ∣ p then w_U N d₁ else 0) *
          (∑ d₂ ∈ D_Y_set N, if d₂ ∣ p + 2 then w_Y_wt N h5Y d₂ else 0) *
          (midBrunVal N true h5Y hYP (p + 2) - μ_U) else 0) θ := by
      rw [← realFourier_scale]; unfold realFourier
      refine Finset.sum_congr rfl fun p _ => ?_; congr 1; congr 1
      by_cases hcond : p ∈ hiI N ∧ p ≡ c₁ [MOD 18]
      · simp only [f_mid2, hcond, and_self, ↓reduceIte]
        have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hcond.1).1; omega
        rw [hBU_eq hp_pos, hbpY_eq (p + 2) (by omega)]
      · simp [f_mid2, hcond]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS2_nn]
    have hb := hMidFour' c₁ hc₁ (B_set N) (D_Y_set N) (w_U N) (w_Y_wt N h5Y) 1 (by norm_num)
      (fun d hd => let h := hBset_prop d hd; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, abs_w_U_le_one N d⟩)
      hDY_prop true true θ
    refine (mul_le_mul_of_nonneg_left hb hS2_nn).trans ?_
    exact hS_bound S₂ hS2_nn hS2_le 1 (by norm_num)
      (by have : (0 : ℝ) ≤ (bpS_K0 : ℝ) := Nat.cast_nonneg _; linarith only [this, Real.log_nonneg h2N1])
  have hF_mid3 : ∀ θ : ℝ, ‖realFourier (winI N) f_mid3 θ‖ ≤ (2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ) := fun θ => by
    let Cw3 : ℝ := (2 * (bpS_K0 : ℝ) + 14 + 4 * Real.log (2 * (N : ℝ))) + 2
    have hCw3_nn : 0 ≤ Cw3 := by dsimp [Cw3]; have : (0 : ℝ) ≤ (bpS_K0 : ℝ) := Nat.cast_nonneg _; linarith only [this, Real.log_nonneg h2N1]
    have hwUL_bd : ∀ d ∈ B_set N, |w_U N d - w_L N d| ≤ Cw3 := fun d _ => by
      have h1 := abs_w_U_le_one N d
      have h2 : |w_L N d| ≤ 2 * (Fintype.card (bpS N).ι : ℝ) + 1 :=
        abs_brunLowerWeights_le (bpS N).P (fun i p hp => ((bpS N).hprime i p hp).1) (bpS N).hdisj (bpS N).r d
      have htri : |w_U N d - w_L N d| ≤ |w_U N d| + |w_L N d| := abs_sub _ _
      dsimp [Cw3]; linarith only [h1, h2, htri, hcardS]
    have heq : realFourier (winI N) f_mid3 θ =
        (S₃ : ℂ) * realFourier (winI N) (fun p => if p ∈ hiI N ∧ p ≡ c₁ [MOD 18] then
          (∑ d₁ ∈ D_Y_set N, if d₁ ∣ p then w_Y_wt N h5Y d₁ else 0) *
          (∑ d₂ ∈ B_set N, if d₂ ∣ p + 2 then (w_U N d₂ - w_L N d₂) else 0) *
          (midBrunVal N true h5Y hYP p - μ_U) else 0) θ := by
      rw [← realFourier_scale]; unfold realFourier
      refine Finset.sum_congr rfl fun p _ => ?_; congr 1; congr 1
      by_cases hcond : p ∈ hiI N ∧ p ≡ c₁ [MOD 18]
      · simp only [f_mid3, hcond, and_self, ↓reduceIte]
        have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hcond.1).1; omega
        rw [hbpY_eq p hp_pos, hBU_eq (q := p + 2) (by omega), hBL_eq (q := p + 2) (by omega), ← Finset.sum_sub_distrib]
        congr 1; congr 1; congr 1; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      · simp [f_mid3, hcond]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS3_nn]
    have hb := hMidFour' c₁ hc₁ (D_Y_set N) (B_set N) (w_Y_wt N h5Y) (fun d => w_U N d - w_L N d) Cw3 hCw3_nn
      (fun d hd => let h := hDY_prop d hd; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (by dsimp [Cw3]; have : (0 : ℝ) ≤ (bpS_K0 : ℝ) := Nat.cast_nonneg _; linarith only [this, Real.log_nonneg h2N1])⟩)
      (fun d hd => let h := hBset_prop d hd; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hwUL_bd d hd⟩)
      true false θ
    refine (mul_le_mul_of_nonneg_left hb hS3_nn).trans ?_
    exact hS_bound S₃ hS3_nn hS3_le Cw3 hCw3_nn le_rfl
  -- Apply `markov_bessel_card_linear`, `tinyPairModel_smallPairModel_diff`, and `cramer_on_frozen_test`!
  let E_stage := (Finset.Ioc N (2 * N)).filter (fun m => (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) ≤ |boxConv N (fun p => W_sieved N c₁ p - Surr_total N c₁ p) h m|)
  let E_m1 := (Finset.Ioc N (2 * N)).filter (fun m => (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) ≤ |boxConv N f_mid1 h m|)
  let E_m2 := (Finset.Ioc N (2 * N)).filter (fun m => (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) ≤ |boxConv N f_mid2 h m|)
  let E_m3 := (Finset.Ioc N (2 * N)).filter (fun m => (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) ≤ |boxConv N f_mid3 h m|)
  have hE_stage : (E_stage.card : ℝ) ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) :=
    hMarkov c₂ hK (fun p => W_sieved N c₁ p - Surr_total N c₁ p) h hh hF_stage
  have hE_m1 : (E_m1.card : ℝ) ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) :=
    hMarkov c₂ hK f_mid1 h hh hF_mid1
  have hE_m2 : (E_m2.card : ℝ) ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) :=
    hMarkov c₂ hK f_mid2 h hh hF_mid2
  have hE_m3 : (E_m3.card : ℝ) ≤ (1 / 16 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) :=
    hMarkov c₂ hK f_mid3 h hh hF_mid3
  obtain ⟨E_tiny, hEt_sub, hEt_card, hEt_bd⟩ := hTiny c₁ c₂ hc₁ hc₂ hK h hh
  obtain ⟨E_froz, hEf_sub, hEf_card, hEf_bd⟩ := hFroz c₁ c₂ hc₁ hc₂ hK h hh
  let E := E_stage ∪ E_m1 ∪ E_m2 ∪ E_m3 ∪ E_tiny ∪ E_froz
  refine ⟨E, ?_, ?_, ?_⟩
  · exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _)) hEt_sub) hEf_sub
  · have hcu : E.card ≤ E_stage.card + E_m1.card + E_m2.card + E_m3.card + E_tiny.card + E_froz.card := by
      have h1 := Finset.card_union_le E_stage E_m1
      have h2 := Finset.card_union_le (E_stage ∪ E_m1) E_m2
      have h3 := Finset.card_union_le (E_stage ∪ E_m1 ∪ E_m2) E_m3
      have h4 := Finset.card_union_le (E_stage ∪ E_m1 ∪ E_m2 ∪ E_m3) E_tiny
      have h5 := Finset.card_union_le (E_stage ∪ E_m1 ∪ E_m2 ∪ E_m3 ∪ E_tiny) E_froz
      dsimp [E]; omega
    have hcast : (E.card : ℝ) ≤ (E_stage.card : ℝ) + (E_m1.card : ℝ) + (E_m2.card : ℝ) + (E_m3.card : ℝ) + (E_tiny.card : ℝ) + (E_froz.card : ℝ) := by
      exact_mod_cast hcu
    have hNpow_nn : 0 ≤ (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by positivity
    linarith only [hcast, hE_stage, hE_m1, hE_m2, hE_m3, hEt_card, hEf_card, hNpow_nn]
  · -- Pointwise lower bound on `Surr_total N c₁ p` for every `p ∈ winI N`, then take `boxConv`!
    intro m hm hmE hm_mod
    have hnot_stage : |boxConv N (fun p => W_sieved N c₁ p - Surr_total N c₁ p) h m| ≤ (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
      have hlt : |boxConv N (fun p => W_sieved N c₁ p - Surr_total N c₁ p) h m| < (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) := by
        by_contra hge; push Not at hge
        exact hmE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hge⟩))))))
      exact hlt.le.trans (le_mul_of_one_le_right (by positivity) (one_le_singSeries5_f3 m))
    have hnot_m1 : |boxConv N f_mid1 h m| ≤ (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
      have hlt : |boxConv N f_mid1 h m| < (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) := by
        by_contra hge; push Not at hge
        exact hmE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hge⟩))))))
      exact hlt.le.trans (le_mul_of_one_le_right (by positivity) (one_le_singSeries5_f3 m))
    have hnot_m2 : |boxConv N f_mid2 h m| ≤ (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
      have hlt : |boxConv N f_mid2 h m| < (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) := by
        by_contra hge; push Not at hge
        exact hmE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hge⟩)))))
      exact hlt.le.trans (le_mul_of_one_le_right (by positivity) (one_le_singSeries5_f3 m))
    have hnot_m3 : |boxConv N f_mid3 h m| ≤ (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
      have hlt : |boxConv N f_mid3 h m| < (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) := by
        by_contra hge; push Not at hge
        exact hmE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hge⟩))))
      exact hlt.le.trans (le_mul_of_one_le_right (by positivity) (one_le_singSeries5_f3 m))
    have hnot_tiny : |boxConv N (smallPairModel N c₁) h m - boxConv N (tinyPairModel N c₁) h m| ≤
        (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m :=
      hEt_bd m hm (fun h => hmE (by simp [E, h])) hm_mod
    have hnot_froz : |boxConv N (pairModel N c₁) h m - boxConv N (smallPairModel N c₁) h m| ≤
        (1 / 10 ^ 10 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m :=
      hEf_bd m hm (fun h => hmE (by simp [E, h])) hm_mod
    -- Define the 5 nonnegative Brun error functions (matching `boxConv_bpS_*` and `boxConv_bpY_*`):
    let gS1 : ℕ → ℝ := fun p => (if p ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      brunU_part (bpY_N N h5Y) p * (B_U N (p + 2) - ind_lt 5 (Y_mid N) (p + 2))
    let gS2 : ℕ → ℝ := fun p => (if p ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      (B_U N p - ind_lt 5 (Y_mid N) p) * brunU_part (bpY_N N h5Y) (p + 2)
    let gS3 : ℕ → ℝ := fun p => (if p ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      brunU_part (bpY_N N h5Y) p * (ind_lt 5 (Y_mid N) (p + 2) - B_L N (p + 2))
    let gY1 : ℕ → ℝ := fun p => (if p ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      brunU_part (bpY_N N h5Y) p * (brunU_part (bpY_N N h5Y) (p + 2) - ind_lt 5 (Y_mid N) (p + 2))
    let gY2 : ℕ → ℝ := fun p => (if p ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      (brunU_part (bpY_N N h5Y) p - ind_lt 5 (Y_mid N) p) * brunU_part (bpY_N N h5Y) (p + 2)
    let gCut : ℕ → ℝ := fun p => if p ∈ winI N \ hiI N then tinyPairModel N c₁ p else 0
    -- Pointwise inequality for EVERY `p ∈ winI N`:
    have hpt_surr : ∀ p ∈ winI N,
        (109 / 100000 : ℝ) * (tinyPairModel N c₁ p - gCut p) +
          f_mid1 p - f_mid2 p - f_mid3 p -
          (2285 : ℝ) * (gS1 p + gS3 p) -
          (2 : ℝ) * (gS2 p + gY1 p) -
          (301 : ℝ) * (gY2 p + gY1 p) ≤ Surr_total N c₁ p := by
      intro p hp_win
      have hBU_ge : ∀ q, ind_lt 5 (Y_mid N) q ≤ B_U N q := fun q => by
        rw [B_U_eq_bpS_Y h5Y]; linarith [(brunU_part_sub_ind_lt_le (bpS_Y N h5Y) q).1]
      have hBL_le : ∀ q, B_L N q ≤ ind_lt 5 (Y_mid N) q := fun q => by
        rw [B_L_eq_bpS_Y h5Y]; linarith [(ind_lt_sub_brunL_part_le (bpS_Y N h5Y) q).1]
      have hUY_ge : ∀ q, ind_lt 5 (Y_mid N) q ≤ brunU_part (bpY_N N h5Y) q := fun q => by
        linarith [(brunU_part_sub_ind_lt_le (bpY_N N h5Y) q).1]
      have hind_01 : ∀ lo hi q, 0 ≤ ind_lt lo hi q ∧ ind_lt lo hi q ≤ 1 := fun lo hi q => by
        dsimp [ind_lt]; split_ifs <;> norm_num
      have hmidU_ge : ∀ q, ind_lt (Y_mid N) (P_two N) q ≤ midBrunVal N true h5Y hYP q := fun q => by
        dsimp [midBrunVal]
        linarith [(brunU_part_sub_ind_lt_le (bp_mid N h5Y hYP) q).1]
      have hmidL_le : ∀ q, midBrunVal N false h5Y hYP q ≤ ind_lt (Y_mid N) (P_two N) q := fun q => by
        dsimp [midBrunVal]
        linarith [(ind_lt_sub_brunL_part_le (bp_mid N h5Y hYP) q).1]
      have hg_nn : 0 ≤ gS1 p ∧ 0 ≤ gS2 p ∧ 0 ≤ gS3 p ∧ 0 ≤ gY1 p ∧ 0 ≤ gY2 p := by
        have hU_nn : ∀ q, 0 ≤ brunU_part (bpY_N N h5Y) q := fun q => le_trans (hind_01 _ _ q).1 (hUY_ge q)
        have hpre : 0 ≤ (if p ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) :=
          mul_nonneg (by split_ifs <;> norm_num) (by positivity)
        refine ⟨mul_nonneg (mul_nonneg hpre (hU_nn p)) (by linarith [hBU_ge (p + 2)]),
          mul_nonneg (mul_nonneg hpre (by linarith [hBU_ge p])) (hU_nn (p + 2)),
          mul_nonneg (mul_nonneg hpre (hU_nn p)) (by linarith [hBL_le (p + 2)]),
          mul_nonneg (mul_nonneg hpre (hU_nn p)) (by linarith [hUY_ge (p + 2)]),
          mul_nonneg (mul_nonneg hpre (by linarith [hUY_ge p])) (hU_nn (p + 2))⟩
      by_cases hcond : p ∈ hiI N ∧ p ≡ c₁ [MOD 18]
      · have hcut0 : gCut p = 0 := if_neg (fun h => (Finset.mem_sdiff.mp h).2 hcond.1)
        rw [hcut0, sub_zero]
        have hp_icc4 : p ∈ Finset.Icc (N_cut4 N) (2 * N) := by
          have hp_hi := Finset.mem_Ioc.mp hcond.1
          have : N_cut4 N ≤ N_cut N := Nat.div_le_self _ _
          exact Finset.mem_Icc.mpr ⟨by omega, hp_hi.2⟩
        have hps_icc4 : min (2 * N) ((p + 2) / sOf c₁) ∈ Finset.Icc (N_cut4 N) (2 * N) := by
          have hp_hi := Finset.mem_Ioc.mp hcond.1
          have hs3 : sOf c₁ = 1 ∨ sOf c₁ = 3 := by
            dsimp [sOf]; rcases Nat.mod_lt c₁ (by decide : 0 < 3) with _; split_ifs <;> simp
          refine Finset.mem_Icc.mpr ⟨le_min (by have : N_cut4 N ≤ N_cut N := Nat.div_le_self _ _; omega) ?_, min_le_left _ _⟩
          dsimp [N_cut4]; rcases hs3 with hs | hs <;> rw [hs] <;> omega
        have hw_p := hw4_pt p hp_icc4
        have hw_ps := hw4_pt (min (2 * N) ((p + 2) / sOf c₁)) hps_icc4
        -- Expand `Surr_total N c₁ p` on `p ∈ hiI N ∧ p ≡ c₁ [MOD 18]`.
        have hSurr_eq : Surr_total N c₁ p =
            (C_pos * B_U N (p + 2) - modelNorm5 (z_chen N - 1) * (B_U N (p + 2) - B_L N (p + 2))) *
              (w_N N p * 3 * cramer5 (P_two N - 1) p) -
            (1 / 2 : ℝ) * Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N *
              (w_tail_sm N c₁ p + w_M3_sm N c₁ p) *
              B_U N p * (w_N N (min (2 * N) ((p + 2) / sOf c₁)) * 3 * cramer5 (P_two N - 1) (p + 2)) := by
          unfold Surr_total Surr_A2 Surr_tail Surr_M3
          rw [hScram c₁ p, G₂_w]
          simp only [hcond, and_self, ↓reduceIte, B_fn]
          have hp2_pos : 0 < p + 2 := by omega
          rw [← hBU_eq (q := p + 2) hp2_pos]
          dsimp [C_pos]; ring
        rw [hSurr_eq]
        -- Factor `cramer5 (P_two N - 1) q = modelNorm5 (P_two N - 1) * ind_lt 5 (Y_mid N) q * ind_lt (Y_mid N) (P_two N) q`!
        have hcram_split : ∀ q, cramer5 (P_two N - 1) q =
            modelNorm5 (P_two N - 1) * (ind_lt 5 (Y_mid N) q * ind_lt (Y_mid N) (P_two N) q) := fun q => by
          rw [cramer5_Ptwo_eq_ind_lt]; congr 1
          dsimp [ind_lt]
          have hP_eq : (Finset.Ico 5 (P_two N)).filter Nat.Prime =
              (Finset.Ico 5 (Y_mid N)).filter Nat.Prime ∪ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime := by
            ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
            constructor
            · rintro ⟨⟨h1, h2⟩, hr⟩; by_cases hlt : r < Y_mid N
              · exact Or.inl ⟨⟨h1, hlt⟩, hr⟩
              · exact Or.inr ⟨⟨by omega, h2⟩, hr⟩
            · rintro (⟨⟨h1, h2⟩, hr⟩ | ⟨⟨h1, h2⟩, hr⟩) <;> exact ⟨⟨by omega, by omega⟩, hr⟩
          rw [hP_eq]
          have hiff : (∀ r ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime ∪ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, ¬ r ∣ q) ↔
              (∀ r ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime, ¬ r ∣ q) ∧
              (∀ r ∈ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, ¬ r ∣ q) := by
            simp only [Finset.mem_union, or_imp, forall_and]
          by_cases h1 : ∀ r ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime, ¬ r ∣ q <;>
            by_cases h2 : ∀ r ∈ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, ¬ r ∣ q
          · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
          · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
          · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
        set A := ind_lt 5 (Y_mid N) p
        set B := ind_lt 5 (Y_mid N) (p + 2)
        set C₀ := ind_lt (Y_mid N) (P_two N) p
        set C₂ := ind_lt (Y_mid N) (P_two N) (p + 2)
        set U_A := brunU_part (bpY_N N h5Y) p
        set U_B := brunU_part (bpY_N N h5Y) (p + 2)
        set U_C₀ := midBrunVal N true h5Y hYP p
        set L_C₀ := midBrunVal N false h5Y hYP p
        set U_C₂ := midBrunVal N true h5Y hYP (p + 2)
        have hA01 := hind_01 5 (Y_mid N) p
        have hB01 := hind_01 5 (Y_mid N) (p + 2)
        have hC001 := hind_01 (Y_mid N) (P_two N) p
        have hC201 := hind_01 (Y_mid N) (P_two N) (p + 2)
        have hUA_ge : A ≤ U_A := hUY_ge p
        have hUB_ge : B ≤ U_B := hUY_ge (p + 2)
        have hBU_p_ge : A ≤ B_U N p := hBU_ge p
        have hBU_p2_ge : B ≤ B_U N (p + 2) := hBU_ge (p + 2)
        have hBL_p2_le : B_L N (p + 2) ≤ B := hBL_le (p + 2)
        have hLC0_le : L_C₀ ≤ C₀ := hmidL_le p
        have hUC0_ge : C₀ ≤ U_C₀ := hmidU_ge p
        have hUC2_ge : C₂ ≤ U_C₂ := hmidU_ge (p + 2)
        have hUA_nn : 0 ≤ U_A := hA01.1.trans hUA_ge
        have hUB_nn : 0 ≤ U_B := hB01.1.trans hUB_ge
        -- Bound 1: positive main term
        have hPos_ge :
            C_pos * (1 - 2 / 10 ^ 15 : ℝ) * (3 * modelNorm5 (P_two N - 1)) * (A * B * C₀) ≤
            C_pos * B_U N (p + 2) * (w_N N p * 3 * cramer5 (P_two N - 1) p) := by
          rw [hcram_split p]
          have h1 : B * (1 - 2 / 10 ^ 15 : ℝ) ≤ B_U N (p + 2) * w_N N p :=
            mul_le_mul hBU_p2_ge hw_p.1 (by norm_num) (hB01.1.trans hBU_p2_ge)
          have h2 : 0 ≤ C_pos * (3 * modelNorm5 (P_two N - 1) * (A * C₀)) := by
            exact mul_nonneg hCpos_pos.le (mul_nonneg (by positivity) (mul_nonneg hA01.1 hC001.1))
          have h3 := mul_le_mul_of_nonneg_left h1 h2
          linarith
        -- Pointwise identity on `A * B * C₀`:
        have hABC_ge :
            μ_L * (A * B) + U_A * U_B * (L_C₀ - μ_L) - ((U_A - A) * U_B + U_A * (U_B - B)) ≤ A * B * C₀ := by
          have hdiff : A * B * C₀ - (μ_L * (A * B) + U_A * U_B * (L_C₀ - μ_L) - (U_A * U_B - A * B)) =
              U_A * U_B * (C₀ - L_C₀) + (U_A * U_B - A * B) * (1 - C₀ + μ_L) := by ring
          have h1 : 0 ≤ U_A * U_B * (C₀ - L_C₀) := mul_nonneg (mul_nonneg hUA_nn hUB_nn) (by linarith only [hLC0_le])
          have h2 : 0 ≤ U_A * U_B - A * B := by nlinarith only [hUA_ge, hUB_ge, hA01.1, hB01.1]
          have h3 : 0 ≤ 1 - C₀ + μ_L := by linarith only [hC001.2, hμL_nn]
          have h4 : U_A * U_B - A * B ≤ (U_A - A) * U_B + U_A * (U_B - B) := by nlinarith only [hUA_ge, hUB_ge, hA01.1, hB01.1]
          nlinarith only [hdiff, h1, h2, h3, h4]
        have hPos_decomp :
            C_pos * (1 - 2 / 10 ^ 15 : ℝ) * (1 - 1 / 10 ^ 14 : ℝ) * (3 * modelNorm5 (Y_mid N - 1)) * (A * B) +
              f_mid1 p - 301 * (gY2 p + gY1 p) ≤
            C_pos * B_U N (p + 2) * (w_N N p * 3 * cramer5 (P_two N - 1) p) := by
          have hf1_eq : f_mid1 p = S₁ * (U_A * U_B * (L_C₀ - μ_L)) := by simp [f_mid1, hcond, U_A, U_B, L_C₀]
          have hmain1 : C_pos * (1 - 2 / 10 ^ 15 : ℝ) * (1 - 1 / 10 ^ 14 : ℝ) * (3 * modelNorm5 (Y_mid N - 1)) * (A * B) ≤
              S₁ * (μ_L * (A * B)) := by
            have hfac : 0 ≤ C_pos * (1 - 2 / 10 ^ 15 : ℝ) * 3 * (A * B) :=
              mul_nonneg (mul_nonneg (mul_nonneg hCpos_pos.le (by norm_num)) (by norm_num)) (mul_nonneg hA01.1 hB01.1)
            have h1 := mul_le_mul_of_nonneg_left hμL_mul hfac
            dsimp [S₁]; linarith only [h1]
          have herrY : S₁ * ((U_A - A) * U_B + U_A * (U_B - B)) ≤ 301 * (gY2 p + gY1 p) := by
            have hg_eq : gY2 p + gY1 p = (3 * (modelNorm5 (Y_mid N)) ^ 2) * ((U_A - A) * U_B + U_A * (U_B - B)) := by
              simp [gY1, gY2, hcond.2, A, B, U_A, U_B]; ring
            rw [hg_eq]
            have hS1_rat : S₁ ≤ 301 * (3 * (modelNorm5 (Y_mid N)) ^ 2) := by
              dsimp [S₁]
              have h1 := mul_le_mul (hCpos_ub.trans hmY1_hi) (by norm_num : (1 - 2 / 10 ^ 15 : ℝ) ≤ 1) (by norm_num) hmY_nn
              have h2 := mul_le_mul h1 (by linarith only [hmP_le] : 3 * modelNorm5 (P_two N - 1) ≤ 3 * (300 * modelNorm5 (Y_mid N))) (by positivity) (by positivity)
              nlinarith only [h2, sq_nonneg (modelNorm5 (Y_mid N))]
            have hnn_d : 0 ≤ (U_A - A) * U_B + U_A * (U_B - B) := by nlinarith only [hUA_ge, hUB_ge, hUA_nn, hUB_nn]
            exact (mul_le_mul_of_nonneg_right hS1_rat hnn_d).trans_eq (by ring)
          have hstep := mul_le_mul_of_nonneg_left hABC_ge hS1_nn
          rw [mul_sub, mul_add] at hstep
          have hPos_ge' : S₁ * (A * B * C₀) ≤ C_pos * B_U N (p + 2) * (w_N N p * 3 * cramer5 (P_two N - 1) p) := hPos_ge
          rw [hf1_eq]; linarith only [hPos_ge', hstep, hmain1, herrY]
        -- Bound 2: `S_cram` Brun error term
        have hBrun_err :
            modelNorm5 (z_chen N - 1) * (B_U N (p + 2) - B_L N (p + 2)) * (w_N N p * 3 * cramer5 (P_two N - 1) p) ≤
            f_mid3 p + 2285 * (gS1 p + gS3 p) := by
          rw [hcram_split p]
          have h1 : (B_U N (p + 2) - B_L N (p + 2)) * (w_N N p * (A * C₀)) ≤
              (1 + 2 / 10 ^ 15 : ℝ) * (U_A * (B_U N (p + 2) - B_L N (p + 2)) * U_C₀) := by
            have ha : A * C₀ ≤ U_A * U_C₀ := mul_le_mul hUA_ge hUC0_ge hC001.1 hUA_nn
            have hb : w_N N p * (A * C₀) ≤ (1 + 2 / 10 ^ 15 : ℝ) * (U_A * U_C₀) :=
              mul_le_mul hw_p.2.1 ha (mul_nonneg hA01.1 hC001.1) (by norm_num)
            have hc := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ B_U N (p + 2) - B_L N (p + 2))
            linarith
          have h2 : modelNorm5 (z_chen N - 1) * (B_U N (p + 2) - B_L N (p + 2)) *
                (w_N N p * 3 * (modelNorm5 (P_two N - 1) * (A * C₀))) ≤
              S₃ * (U_A * (B_U N (p + 2) - B_L N (p + 2)) * U_C₀) := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ modelNorm5 (z_chen N - 1) * 3 * modelNorm5 (P_two N - 1))
            dsimp [S₃]; linarith
          have hf3_eq : f_mid3 p = S₃ * (U_A * (B_U N (p + 2) - B_L N (p + 2)) * (U_C₀ - μ_U)) := by
            simp [f_mid3, hcond, U_A, U_C₀]
          have hg13_eq : gS1 p + gS3 p = (3 * (modelNorm5 (Y_mid N)) ^ 2) * (U_A * (B_U N (p + 2) - B_L N (p + 2))) := by
            simp [gS1, gS3, hcond.2, B, U_A]; ring
          have hmean3 : S₃ * μ_U ≤ 2285 * (3 * (modelNorm5 (Y_mid N)) ^ 2) := by
            dsimp [S₃]
            have h1 : modelNorm5 (z_chen N - 1) * (1 + 2 / 10 ^ 15 : ℝ) * (3 * (μ_U * modelNorm5 (P_two N - 1))) ≤
                (2280 * modelNorm5 (Y_mid N)) * (1 + 2 / 10 ^ 15 : ℝ) * (3 * ((1 + 1 / 10 ^ 14 : ℝ) * modelNorm5 (Y_mid N))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hmz_le (by norm_num))
                (mul_le_mul_of_nonneg_left (hμU_mul.trans (mul_le_mul_of_nonneg_left hmY1_hi (by norm_num))) (by norm_num))
                (mul_nonneg (by norm_num) (mul_nonneg (hMeanBd.2.2.2.2.trans hMeanBd.1) (modelNorm5_pos _).le)) (by positivity)
            nlinarith only [h1, sq_nonneg (modelNorm5 (Y_mid N))]
          have hnn3 : 0 ≤ U_A * (B_U N (p + 2) - B_L N (p + 2)) := mul_nonneg hUA_nn (by linarith only [hBU_p2_ge, hBL_p2_le])
          rw [hf3_eq, hg13_eq]
          have h4 := mul_le_mul_of_nonneg_right hmean3 hnn3
          linarith only [h2, h4]
        -- Bound 3: negative main term `(1/2) * (Surr_tail + Surr_M3)`
        have hNeg_ub :
            (1 / 2 : ℝ) * Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N *
              (w_tail_sm N c₁ p + w_M3_sm N c₁ p) *
              B_U N p * (w_N N (min (2 * N) ((p + 2) / sOf c₁)) * 3 * cramer5 (P_two N - 1) (p + 2)) ≤
            C_neg * (1 + 2 / 10 ^ 15 : ℝ) * (1 + 1 / 10 ^ 14 : ℝ) * (3 * modelNorm5 (Y_mid N - 1)) * (A * B) +
              f_mid2 p + 2 * (gS2 p + gY1 p) := by
          rw [hcram_split (p + 2)]
          have hw_sum : Real.log (2 * (N : ℝ)) * (w_tail_sm N c₁ p + w_M3_sm N c₁ p) ≤ 3632 / 10000 + 45 / 10000 := by
            have h1 := hwM3 c₁ hc₁ p hcond.1; have h2 := hwTail c₁ hc₁ p hcond.1; linarith
          have hstep1 :
              (1 / 2 : ℝ) * Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N *
                (w_tail_sm N c₁ p + w_M3_sm N c₁ p) *
                B_U N p * (w_N N (min (2 * N) ((p + 2) / sOf c₁)) * 3 * (modelNorm5 (P_two N - 1) * (B * C₂))) ≤
              S₂ * (B_U N p * U_B * U_C₂) := by
            have ha : B * C₂ ≤ U_B * U_C₂ := mul_le_mul hUB_ge hUC2_ge hC201.1 hUB_nn
            have hb : w_N N (min (2 * N) ((p + 2) / sOf c₁)) * (B * C₂) ≤ (1 + 2 / 10 ^ 15 : ℝ) * (U_B * U_C₂) :=
              mul_le_mul hw_ps.2.1 ha (mul_nonneg hB01.1 hC201.1) (by norm_num)
            have hfac_nn : 0 ≤ B_U N p * (3 * modelNorm5 (P_two N - 1)) :=
              mul_nonneg (hA01.1.trans hBU_p_ge) (by positivity)
            have hc1 : (1 / 2 : ℝ) * modelNorm5 (z_chen N - 1) * R_M3_main N * (Real.log (2 * (N : ℝ)) * (w_tail_sm N c₁ p + w_M3_sm N c₁ p)) ≤ C_neg := by
              dsimp [C_neg]; exact mul_le_mul_of_nonneg_left hw_sum (mul_nonneg (mul_nonneg (by norm_num) (modelNorm5_pos _).le) hRM3_info.2.1)
            have hc2 := mul_le_mul hc1 (mul_le_mul_of_nonneg_left hb hfac_nn)
              (mul_nonneg hfac_nn (mul_nonneg (by linarith [hw_ps.1]) (mul_nonneg hB01.1 hC201.1))) hCneg_nn
            dsimp [S₂]; linarith
          have hf2_eq : f_mid2 p = S₂ * (B_U N p * U_B * (U_C₂ - μ_U)) := by
            simp [f_mid2, hcond, U_B, U_C₂]
          have hg21_eq : gS2 p + gY1 p = (3 * (modelNorm5 (Y_mid N)) ^ 2) * ((B_U N p - A) * U_B + U_A * (U_B - B)) := by
            simp [gS2, gY1, hcond.2, A, B, U_A, U_B]; ring
          have hBU_UB : B_U N p * U_B ≤ A * B + ((B_U N p - A) * U_B + U_A * (U_B - B)) := by nlinarith only [hUA_ge, hUB_ge, hBU_p_ge, hA01.1, hB01.1]
          have hS2_μ : S₂ * μ_U ≤ C_neg * (1 + 2 / 10 ^ 15 : ℝ) * (1 + 1 / 10 ^ 14 : ℝ) * (3 * modelNorm5 (Y_mid N - 1)) := by
            dsimp [S₂]
            have h1 := mul_le_mul_of_nonneg_left hμU_mul (mul_nonneg (mul_nonneg hCneg_nn (by norm_num)) (by norm_num) : 0 ≤ C_neg * (1 + 2 / 10 ^ 15 : ℝ) * 3)
            linarith only [h1]
          have hS2_μ2 : S₂ * μ_U ≤ 2 * (3 * (modelNorm5 (Y_mid N)) ^ 2) := by
            refine hS2_μ.trans ?_
            have h1 : C_neg * (1 + 2 / 10 ^ 15 : ℝ) * (1 + 1 / 10 ^ 14 : ℝ) ≤ 2 * modelNorm5 (Y_mid N) := by
              have hle := hCneg_ub.trans hmY1_hi; linarith only [hle, hmY_nn]
            have h2 := mul_le_mul h1 (by linarith only [hmY1_hi] : 3 * modelNorm5 (Y_mid N - 1) ≤ 3 * modelNorm5 (Y_mid N))
              (by positivity) (by positivity)
            nlinarith only [h2, sq_nonneg (modelNorm5 (Y_mid N))]
          have hnn2 : 0 ≤ (B_U N p - A) * U_B + U_A * (U_B - B) := by nlinarith only [hBU_p_ge, hUB_ge, hUA_nn, hUB_nn]
          have hS2_μ_nn : 0 ≤ S₂ * μ_U := mul_nonneg hS2_nn (hMeanBd.2.2.2.2.trans hMeanBd.1)
          rw [hf2_eq, hg21_eq]
          have ha := mul_le_mul_of_nonneg_left hBU_UB hS2_μ_nn
          have hb := mul_le_mul_of_nonneg_right hS2_μ (mul_nonneg hA01.1 hB01.1)
          have hc := mul_le_mul_of_nonneg_right hS2_μ2 hnn2
          linarith only [hstep1, ha, hb, hc]
        -- Combine main positive and negative coefficients on `A * B`!
        have hMain_comb :
            (109 / 100000 : ℝ) * tinyPairModel N c₁ p ≤
            (C_pos * (1 - 2 / 10 ^ 15 : ℝ) * (1 - 1 / 10 ^ 14 : ℝ) -
              C_neg * (1 + 2 / 10 ^ 15 : ℝ) * (1 + 1 / 10 ^ 14 : ℝ)) * (3 * modelNorm5 (Y_mid N - 1)) * (A * B) := by
          have htiny_le : tinyPairModel N c₁ p ≤ 3 * (modelNorm5 (Y_mid N)) ^ 2 * (A * B) := by
            unfold tinyPairModel; simp only [hp_win, hcond.2, and_self, ↓reduceIte]
            have hcr : ∀ q, cramer5 (Y_mid N) q ≤ modelNorm5 (Y_mid N) * ind_lt 5 (Y_mid N) q := fun q => by
              unfold cramer5 ind_lt
              by_cases h1 : ∀ r ∈ primes5 (Y_mid N), ¬ r ∣ q
              · have h2 : ∀ r ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime, ¬ r ∣ q := fun r hr =>
                  h1 r (by simp only [primes5, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hr ⊢; exact ⟨⟨hr.1.1, hr.1.2.le⟩, hr.2⟩)
                rw [if_pos h1, if_pos h2, mul_one]
              · rw [if_neg h1]; split_ifs; simp [(modelNorm5_pos _).le]; simp
            have hm := mul_le_mul (hcr p) (hcr (p + 2)) (cramer5_bounds _ _).1 (mul_nonneg hmY_nn hA01.1)
            nlinarith only [hm]
          have hcoeff : (109 / 100000 : ℝ) * (modelNorm5 (Y_mid N)) ^ 2 ≤
              (C_pos * (1 - 2 / 10 ^ 15 : ℝ) * (1 - 1 / 10 ^ 14 : ℝ) -
                C_neg * (1 + 2 / 10 ^ 15 : ℝ) * (1 + 1 / 10 ^ 14 : ℝ)) * modelNorm5 (Y_mid N - 1) := by
            have hdiff1 : (1099 / 1000000 : ℝ) * modelNorm5 (Y_mid N - 1) ≤
                C_pos * (1 - 2 / 10 ^ 15 : ℝ) * (1 - 1 / 10 ^ 14 : ℝ) -
                C_neg * (1 + 2 / 10 ^ 15 : ℝ) * (1 + 1 / 10 ^ 14 : ℝ) := by
              have hsp : C_pos * (1 - 2 / 10 ^ 15 : ℝ) * (1 - 1 / 10 ^ 14 : ℝ) -
                  C_neg * (1 + 2 / 10 ^ 15 : ℝ) * (1 + 1 / 10 ^ 14 : ℝ) =
                  (C_pos * (1 - 2 / 10 ^ 15 : ℝ) - C_neg * (1 + 2 / 10 ^ 15 : ℝ)) -
                  (1 / 10 ^ 14 : ℝ) * (C_pos * (1 - 2 / 10 ^ 15 : ℝ) + C_neg * (1 + 2 / 10 ^ 15 : ℝ)) := by ring
              rw [hsp]
              have hsum_ub : C_pos * (1 - 2 / 10 ^ 15 : ℝ) + C_neg * (1 + 2 / 10 ^ 15 : ℝ) ≤ 3 * modelNorm5 (Y_mid N - 1) := by
                linarith only [hCpos_ub, hCneg_ub, hmY1_nn]
              have hMargin' : (11 / 10000 : ℝ) * modelNorm5 (Y_mid N - 1) ≤
                  C_pos * (1 - 2 / 10 ^ 15 : ℝ) - C_neg * (1 + 2 / 10 ^ 15 : ℝ) := hMargin
              linarith only [hMargin', hsum_ub, hmY1_nn]
            have hsq_lo : (1 - 1 / 10000 : ℝ) ^ 2 * (modelNorm5 (Y_mid N)) ^ 2 ≤ (modelNorm5 (Y_mid N - 1)) ^ 2 := by
              have h1 := pow_le_pow_left₀ (mul_nonneg (by norm_num) hmY_nn) hmY1_lo 2
              simpa [mul_pow] using h1
            have h1 := mul_le_mul_of_nonneg_right hdiff1 hmY1_nn
            nlinarith only [h1, hsq_lo, sq_nonneg (modelNorm5 (Y_mid N))]
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0 : ℝ) ≤ 3)) (mul_nonneg hA01.1 hB01.1)
          linarith only [htiny_le, h3]
        linarith only [hPos_decomp, hBrun_err, hNeg_ub, hMain_comb]
      · -- `p ∉ hiI N ∨ ¬ p ≡ c₁ [MOD 18]`: `Surr_total = 0`, `f_mid = 0`, `tinyPairModel - gCut = 0`!
        have hSurr0 : Surr_total N c₁ p = 0 := by
          unfold Surr_total Surr_A2 Surr_tail Surr_M3
          rw [hScram c₁ p, G₂_w]; simp [hcond]
        have hf10 : f_mid1 p = 0 := if_neg hcond
        have hf20 : f_mid2 p = 0 := if_neg hcond
        have hf30 : f_mid3 p = 0 := if_neg hcond
        have htc0 : tinyPairModel N c₁ p - gCut p = 0 := by
          dsimp [gCut]
          by_cases hhi : p ∈ hiI N
          · have hnc : ¬ p ≡ c₁ [MOD 18] := fun h => hcond ⟨hhi, h⟩
            have : p ∉ winI N \ hiI N := fun h => (Finset.mem_sdiff.mp h).2 hhi
            simp [this, tinyPairModel, hnc]
          · have hmem : p ∈ winI N \ hiI N := Finset.mem_sdiff.mpr ⟨hp_win, hhi⟩
            simp [hmem]
        rw [hSurr0, hf10, hf20, hf30, htc0]
        linarith [hg_nn.1, hg_nn.2.1, hg_nn.2.2.1, hg_nn.2.2.2.1, hg_nn.2.2.2.2]
    -- Integrate the pointwise bound against `h ≥ 0` via `boxConv`!
    have hbox_mono : ∀ f₁ f₂ : ℕ → ℝ, (∀ p ∈ winI N, f₁ p ≤ f₂ p) → boxConv N f₁ h m ≤ boxConv N f₂ h m := by
      intro f₁ f₂ hle; unfold boxConv boxConvOn
      refine Finset.sum_le_sum fun p hp => ?_
      split_ifs with hc
      · exact mul_le_mul_of_nonneg_right (hle p hp) (hh (m - p) hc.2).1
      · exact le_rfl
    have hbox_add : ∀ f₁ f₂ : ℕ → ℝ, boxConv N (fun p => f₁ p + f₂ p) h m = boxConv N f₁ h m + boxConv N f₂ h m := by
      intro f₁ f₂; unfold boxConv boxConvOn; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have hbox_sub : ∀ f₁ f₂ : ℕ → ℝ, boxConv N (fun p => f₁ p - f₂ p) h m = boxConv N f₁ h m - boxConv N f₂ h m := by
      intro f₁ f₂; unfold boxConv boxConvOn; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have hbox_smul : ∀ (a : ℝ) (f₁ : ℕ → ℝ), boxConv N (fun p => a * f₁ p) h m = a * boxConv N f₁ h m := by
      intro a f₁; unfold boxConv boxConvOn; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have hW_F : boxConv N (W_sieved N c₁) h m ≤ boxConv N (F_chen N c₁) h m :=
      hbox_mono _ _ fun p _ => hWleF c₁ hc₁ p
    have hSurr_W : boxConv N (Surr_total N c₁) h m - (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m ≤
        boxConv N (W_sieved N c₁) h m := by
      have h1 := (abs_le.mp hnot_stage).1
      rw [hbox_sub] at h1; linarith
    have hSurr_lo := hbox_mono _ _ hpt_surr
    simp only [hbox_sub, hbox_add, hbox_smul] at hSurr_lo
    -- Plug in all 9 error bounds!
    have hbS1 := hBrun1' c₁ c₂ hK h hh m hm
    have hbS2 := hBrun2' c₁ c₂ hK h hh m hm
    have hbS3 := hBrun3' c₁ c₂ hK h hh m hm
    have hbY1 := hBrunY1' c₁ c₂ hK h hh m hm
    have hbY2 := hBrunY2' c₁ c₂ hK h hh m hm
    have hbCut := hCut c₁ c₂ hK h hh m hm
    have hm1_lo := (abs_le.mp hnot_m1).1
    have hm2_hi := (abs_le.mp hnot_m2).2
    have hm3_hi := (abs_le.mp hnot_m3).2
    have htiny_lo := (abs_le.mp hnot_tiny).2
    have hfroz_lo := (abs_le.mp hnot_froz).2
    have hKNs_nn : 0 ≤ (K + 1) * (N : ℝ) * singSeries5 m :=
      mul_nonneg (mul_nonneg (by linarith only [hK]) (Nat.cast_nonneg _)) (le_trans zero_le_one (one_le_singSeries5_f3 m))
    linarith only [hW_F, hSurr_W, hSurr_lo, hbS1, hbS2, hbS3, hbY1, hbY2, hbCut, hm1_lo, hm2_hi, hm3_hi, htiny_lo, hfroz_lo, hKNs_nn]

end Final3Transfer

/-! ## Part 3: Final Chaining Theorem and Dyadic Reduction to `Task73ba2e7b574babbaab3c31cf` -/

section Final3ChainingAndGoldbach

theorem chen_chaining_final :
    ∀ c₁ ∈ R18, ∀ c₂ ∈ R18, ∃ C₁ : ℝ, ∃ N₀ : ℕ, 0 < C₁ ∧
      ∀ N ≥ N₀,
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (c₁ + c₂) ∧
          ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) ≤
          C₁ * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
  intro c₁ hc₁ c₂ hc₂
  have hev : ∀ᶠ N : ℕ in atTop,
      (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (c₁ + c₂) ∧
        ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) ≤
        6 * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
    filter_upwards [hTrans_final, F_chen_le_32000_pairModel, cramer_on_frozen_test,
        cramer_on_small_pairModel, smallPairModel_conv_lower, Filter.eventually_ge_atTop 1] with
      N hT hFC hFroz hSmall hLow hN1
    have hF2 : ∀ b ∈ winI N, 0 ≤ F_chen N c₂ b ∧ F_chen N c₂ b ≤ (32000 : ℝ) * pairModel N c₂ b :=
      fun b _ => hFC c₂ b
    have hP1 : ∀ b ∈ winI N, 0 ≤ pairModel N c₁ b ∧ pairModel N c₁ b ≤ (1 : ℝ) * pairModel N c₁ b :=
      fun b _ => ⟨by
        unfold pairModel; split_ifs
        · exact mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds _ _).1) (cramer5_bounds _ _).1
        · exact le_rfl, by simp⟩
    obtain ⟨E₁, _, hE1c, hE1m⟩ := hT c₁ c₂ hc₁ hc₂ (by norm_num : (0 : ℝ) ≤ 32000) (F_chen N c₂) hF2
    obtain ⟨E₂, _, hE2c, hE2m⟩ := hT c₂ c₁ hc₂ hc₁ (by norm_num : (0 : ℝ) ≤ 1) (pairModel N c₁) hP1
    obtain ⟨E₃, _, hE3c, hE3m⟩ := hFroz c₂ c₁ hc₂ hc₁ (by norm_num : (0 : ℝ) ≤ 1) (pairModel N c₁) hP1
    obtain ⟨E₄, _, hE4c, hE4m⟩ := hSmall c₁ c₂ hc₁ hc₂
    let E := E₁ ∪ E₂ ∪ E₃ ∪ E₄
    have hsub : (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (c₁ + c₂) ∧
        ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ⊆ E := by
      intro m hm
      have hm_f := Finset.mem_filter.mp hm
      by_contra hmE
      have hm1 : m ∉ E₁ := fun h => hmE (by simp [E, h])
      have hm2 : m ∉ E₂ := fun h => hmE (by simp [E, h])
      have hm3 : m ∉ E₃ := fun h => hmE (by simp [E, h])
      have hm4 : m ∉ E₄ := fun h => hmE (by simp [E, h])
      have hm_mod21 : Nat.ModEq 18 m (c₂ + c₁) := by simpa [add_comm] using hm_f.2.1
      have hs1 := hE1m m hm_f.1 hm1 hm_f.2.1
      have hs2 := hE2m m hm_f.1 hm2 hm_mod21
      have hs3 := (abs_le.mp (hE3m m hm_f.1 hm3 hm_mod21)).1
      have hs4 := (abs_le.mp (hE4m m hm_f.1 hm4 hm_f.2.1)).1
      have hs5 := hLow c₁ c₂ m hm_f.1 hm_f.2.1
      have hcomm1 : boxConv N (pairModel N c₁) (F_chen N c₂) m = boxConv N (F_chen N c₂) (pairModel N c₁) m :=
        boxConv_comm _ _ _ _
      have hcomm2 : boxConv N (smallPairModel N c₂) (pairModel N c₁) m = boxConv N (pairModel N c₁) (smallPairModel N c₂) m :=
        boxConv_comm _ _ _ _
      have hNs : 0 < (N : ℝ) * singSeries5 m :=
        mul_pos (by exact_mod_cast hN1) (lt_of_lt_of_le zero_lt_one (singSeries5_ge_one m))
      have hpos_conv : 0 < boxConv N (F_chen N c₁) (F_chen N c₂) m := by
        rw [hcomm1] at hs1; rw [hcomm2] at hs3
        nlinarith [hs1, hs2, hs3, hs4, hs5, hNs]
      unfold boxConv at hpos_conv
      obtain ⟨p, _, hp_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_conv.ne'
      split_ifs at hp_pos with hcond
      · have hF1_ne : F_chen N c₁ p ≠ 0 := fun h => hp_pos (by simp [h])
        have hF2_ne : F_chen N c₂ (m - p) ≠ 0 := fun h => hp_pos (by simp [h])
        have hch1 : chenStar p := by
          unfold F_chen at hF1_ne; split_ifs at hF1_ne with h1
          · exact h1.2.2.1
          · exact absurd rfl hF1_ne
        have hch2 : chenStar (m - p) := by
          unfold F_chen at hF2_ne; split_ifs at hF2_ne with h2
          · exact h2.2.2.1
          · exact absurd rfl hF2_ne
        exact hm_f.2.2 ⟨p, Finset.mem_range.mpr (by omega), hch1, hch2⟩
      · exact absurd rfl hp_pos
    have hcard_E : (E.card : ℝ) ≤ 6 * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
      have h12 := Finset.card_union_le E₁ E₂
      have h123 := Finset.card_union_le (E₁ ∪ E₂) E₃
      have h1234 := Finset.card_union_le (E₁ ∪ E₂ ∪ E₃) E₄
      have hE_nat : E.card ≤ E₁.card + E₂.card + E₃.card + E₄.card := by dsimp [E]; omega
      have hcast : (E.card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) + (E₄.card : ℝ) := by
        exact_mod_cast hE_nat
      linarith
    exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans hcard_E
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  exact ⟨6, N₀, by norm_num, hN₀⟩

/-- Dyadic reduction covering all 9 even residue classes mod 18 via `R18 + R18`, proving the target theorem! -/
theorem chen_goldbach_final :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 →
      ({x4 ∈ Finset.Icc (4 : ℕ) (x2 / (2 : ℕ)) | Even x4 ∧
        ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)),
          ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧
            ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧
            ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card : ℝ) ≤
        x1 * (x2 : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) := by
  -- Extract the 9 even-residue dyadic bounds from `chen_chaining_final`:
  have h0 := chen_chaining_final 1 (by decide) 17 (by decide)
  have h2 := chen_chaining_final 1 (by decide) 1 (by decide)
  have h4 := chen_chaining_final 11 (by decide) 11 (by decide)
  have h6 := chen_chaining_final 1 (by decide) 5 (by decide)
  have h8 := chen_chaining_final 13 (by decide) 13 (by decide)
  have h10 := chen_chaining_final 5 (by decide) 5 (by decide)
  have h12 := chen_chaining_final 1 (by decide) 11 (by decide)
  have h14 := chen_chaining_final 1 (by decide) 13 (by decide)
  have h16 := chen_chaining_final 5 (by decide) 11 (by decide)
  rcases h0 with ⟨C0, N0, hC0, hb0⟩
  rcases h2 with ⟨C2, N2, hC2, hb2⟩
  rcases h4 with ⟨C4, N4, hC4, hb4⟩
  rcases h6 with ⟨C6, N6, hC6, hb6⟩
  rcases h8 with ⟨C8, N8, hC8, hb8⟩
  rcases h10 with ⟨C10, N10, hC10, hb10⟩
  rcases h12 with ⟨C12, N12, hC12, hb12⟩
  rcases h14 with ⟨C14, N14, hC14, hb14⟩
  rcases h16 with ⟨C16, N16, hC16, hb16⟩
  let N_star : ℕ := max 4 (max N0 (max N2 (max N4 (max N6 (max N8 (max N10 (max N12 (max N14 N16))))))))
  let C_dyad : ℝ := C0 + C2 + C4 + C6 + C8 + C10 + C12 + C14 + C16
  have hCdyad_pos : 0 < C_dyad := by dsimp [C_dyad]; linarith
  -- Single dyadic block bound for all `N ≥ N_star`:
  let Bad (m : ℕ) : Prop := Even m ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)
  have hdyad_all : ∀ N ≥ N_star, (((Finset.Ioc N (2 * N)).filter Bad).card : ℝ) ≤
      C_dyad * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
    intro N hN
    let pairs : List (ℕ × ℕ) := [(1, 17), (1, 1), (11, 11), (1, 5), (13, 13), (5, 5), (1, 11), (1, 13), (5, 11)]
    have hcov : (Finset.Ioc N (2 * N)).filter Bad ⊆
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 17) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ∪
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 1) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ∪
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (11 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ∪
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 5) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ∪
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (13 + 13) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ∪
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (5 + 5) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ∪
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ∪
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 13) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) ∪
        (Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (5 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p)) := by
      intro m hm
      have hm_f := Finset.mem_filter.mp hm
      obtain ⟨k, hk⟩ := hm_f.2.1
      have hmod18 : m % 18 = 0 ∨ m % 18 = 2 ∨ m % 18 = 4 ∨ m % 18 = 6 ∨ m % 18 = 8 ∨
          m % 18 = 10 ∨ m % 18 = 12 ∨ m % 18 = 14 ∨ m % 18 = 16 := by omega
      simp only [Finset.mem_union, Nat.ModEq]
      rcases hmod18 with h | h | h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩))))
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩)))
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩))
      · exact Or.inr (Finset.mem_filter.mpr ⟨hm_f.1, by omega, hm_f.2.2⟩)
    have hcard : (((Finset.Ioc N (2 * N)).filter Bad).card : ℝ) ≤
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 17) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) +
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 1) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) +
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (11 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) +
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 5) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) +
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (13 + 13) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) +
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (5 + 5) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) +
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) +
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 13) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) +
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (5 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) := by
      have hnat := Finset.card_le_card hcov
      have htot : ((Finset.Ioc N (2 * N)).filter Bad).card ≤
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 17) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card +
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 1) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card +
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (11 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card +
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 5) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card +
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (13 + 13) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card +
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (5 + 5) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card +
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card +
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (1 + 13) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card +
          ((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (5 + 11) ∧ ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card := by
        exact hnat.trans (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right
          (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right
          (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right
          (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right
          (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right
          (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right
          (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right
          (Finset.card_union_le _ _) _)) _)) _)) _)) _)) _)) _))
      exact_mod_cast htot
    have hN0 : N0 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN2 : N2 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have hN4 : N4 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
    have hN6 : N6 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
    have hN8 : N8 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))
    have hN10 : N10 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))))
    have hN12 : N12 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))))
    have hN14 : N14 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))))))
    have hN16 : N16 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))))))
    dsimp [C_dyad]
    linarith [hcard, hb0 N hN0, hb2 N hN2, hb4 N hN4, hb6 N hN6, hb8 N hN8, hb10 N hN10, hb12 N hN12, hb14 N hN14, hb16 N hN16]
  -- Choose `x1 := (N_star : ℝ) + 4 * C_dyad + 1`!
  refine ⟨(N_star : ℝ) + 4 * C_dyad + 1, by positivity, fun x2 hx2 => ?_⟩
  let X := x2 / 2
  -- Cover `Icc 4 X` by `Icc 1 N_star` plus dyadic intervals `Ioc (N_star * 2^j) (2 * (N_star * 2^j))` for `j < J`!
  have hx2_pos : (0 : ℝ) < (x2 : ℝ) := by exact_mod_cast (by omega : 0 < x2)
  have hx2_rpow1 : (1 : ℝ) ≤ (x2 : ℝ) ^ (1 - 1 / 10000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x2)) (by norm_num)
  have hset_eq :
      ({x4 ∈ Finset.Icc (4 : ℕ) (x2 / (2 : ℕ)) | Even x4 ∧
        ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)),
          ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧
            ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧
            ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}) =
      (Finset.Icc 4 X).filter Bad := by
    ext m; dsimp only [Bad, X]; rw [Finset.mem_filter, Finset.mem_filter]; simp only [chenStar]
  have hcard_goal_eq : _ = (((Finset.Icc 4 X).filter Bad).card : ℝ) :=
    congrArg (fun s : Finset ℕ => (s.card : ℝ)) hset_eq
  rw [hcard_goal_eq]
  by_cases hX_le : X ≤ N_star
  · have hsub : (Finset.Icc 4 X).filter Bad ⊆ Finset.Icc 1 N_star := fun m hm => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2.trans hX_le⟩
    have hc : (((Finset.Icc 4 X).filter Bad).card : ℝ) ≤ (N_star : ℝ) := by
      have hnat : ((Finset.Icc 4 X).filter Bad).card ≤ N_star :=
        (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      exact_mod_cast hnat
    nlinarith only [hc, hx2_rpow1, hCdyad_pos]
  · push Not at hX_le
    -- Let `J := Nat.log 2 (X / N_star) + 1`, so `N_star * 2^J > X` and `N_star * 2^(J - 1) ≤ X`!
    let J := Nat.log 2 (X / N_star) + 1
    have hNstar_pos : 0 < N_star := lt_of_lt_of_le (by decide) (le_max_left 4 _)
    have hX_div_pos : 1 ≤ X / N_star := Nat.div_pos hX_le.le hNstar_pos
    have hpow_gt : X < N_star * 2 ^ J := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X / N_star)
      have hmul := Nat.mul_le_mul_left N_star hlt
      have hdm := Nat.lt_mul_div_succ X hNstar_pos
      have : N_star * (X / N_star + 1) ≤ N_star * 2 ^ J := Nat.mul_le_mul_left N_star hlt
      omega
    have hpow_le : N_star * 2 ^ (J - 1) ≤ X := by
      have h1 : 2 ^ Nat.log 2 (X / N_star) ≤ X / N_star := Nat.pow_log_le_self 2 (by omega)
      have h2 := Nat.mul_le_mul_left N_star h1
      have h3 := Nat.mul_div_le X N_star
      rw [show J - 1 = Nat.log 2 (X / N_star) by omega]
      exact h2.trans h3
    have hcov : (Finset.Icc 4 X).filter Bad ⊆
        Finset.Icc 1 N_star ∪ (Finset.range J).biUnion (fun j => (Finset.Ioc (N_star * 2 ^ j) (2 * (N_star * 2 ^ j))).filter Bad) := by
      intro m hm
      have hm_f := Finset.mem_filter.mp hm
      have hm_icc := Finset.mem_Icc.mp hm_f.1
      by_cases hle : m ≤ N_star
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
      · push Not at hle
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        -- Find largest `j < J` with `N_star * 2 ^ j < m`: namely `j = Nat.log 2 ((m - 1) / N_star)`!
        let j := Nat.log 2 ((m - 1) / N_star)
        have hm1_div : 1 ≤ (m - 1) / N_star := Nat.div_pos (by omega) hNstar_pos
        have hj_lt : j < J := by
          have h1 : (m - 1) / N_star ≤ X / N_star := Nat.div_le_div_right (by omega)
          have h2 : Nat.log 2 ((m - 1) / N_star) ≤ Nat.log 2 (X / N_star) := Nat.log_mono_right h1
          omega
        have hlo : N_star * 2 ^ j < m := by
          have h1 : 2 ^ j ≤ (m - 1) / N_star := Nat.pow_log_le_self 2 (by omega)
          have h2 := (Nat.mul_le_mul_left N_star h1).trans (Nat.mul_div_le (m - 1) N_star)
          omega
        have hhi : m ≤ 2 * (N_star * 2 ^ j) := by
          have h1 : (m - 1) / N_star + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((m - 1) / N_star)
          have h2 := Nat.lt_mul_div_succ (m - 1) hNstar_pos
          have h3 := Nat.mul_le_mul_left N_star h1
          have h4 : m - 1 < 2 * (N_star * 2 ^ j) := lt_of_lt_of_le h2 (h3.trans_eq (by rw [Nat.pow_succ']; ring))
          omega
        exact ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hm_f.2⟩⟩
    have hcard_le : (((Finset.Icc 4 X).filter Bad).card : ℝ) ≤
        (N_star : ℝ) + ∑ j ∈ Finset.range J, C_dyad * ((N_star * 2 ^ j : ℕ) : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
      have h1 : ((Finset.Icc 4 X).filter Bad).card ≤
          (Finset.Icc 1 N_star).card + ∑ j ∈ Finset.range J, ((Finset.Ioc (N_star * 2 ^ j) (2 * (N_star * 2 ^ j))).filter Bad).card :=
        (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      have h2 : (((Finset.Icc 4 X).filter Bad).card : ℝ) ≤
          (N_star : ℝ) + ∑ j ∈ Finset.range J, (((Finset.Ioc (N_star * 2 ^ j) (2 * (N_star * 2 ^ j))).filter Bad).card : ℝ) := by
        have hcast : (((Finset.Icc 4 X).filter Bad).card : ℝ) ≤
            ((Finset.Icc 1 N_star).card : ℝ) + ∑ j ∈ Finset.range J, (((Finset.Ioc (N_star * 2 ^ j) (2 * (N_star * 2 ^ j))).filter Bad).card : ℝ) := by
          exact_mod_cast h1
        simpa [Nat.card_Icc] using hcast
      refine h2.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
      exact hdyad_all (N_star * 2 ^ j) (Nat.le_mul_of_pos_right N_star (by positivity))
    -- Geometric series sum: `∑ j < J, (2^j)^α = (2^α)^J / (2^α - 1) ≤ 4 * (2^(J-1))^α` (since `α = 1 - 1/10000 ≥ 1/2`, `2^α ≥ √2 ≥ 4/3`, `2^α / (2^α - 1) ≤ 4`)!
    set α : ℝ := 1 - 1 / 10000
    have h2α_ge : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ α := by
      have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [α]; norm_num)
      have h2 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by norm_num)
      exact h2.trans h1
    have hgeom : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ α) ^ j ≤ 4 * ((2 : ℝ) ^ α) ^ (J - 1) := by
      have hgt1 : (1 : ℝ) < (2 : ℝ) ^ α := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4 / 3) h2α_ge
      rw [geom_sum_eq hgt1.ne']
      have hden_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr hgt1
      rw [div_le_iff₀ hden_pos]
      have hJ : ((2 : ℝ) ^ α) ^ J = (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ (J - 1) := by
        conv_lhs => rw [show J = (J - 1) + 1 by omega, pow_succ]
        ring
      rw [hJ]
      have hpow_nn : 0 ≤ ((2 : ℝ) ^ α) ^ (J - 1) := by positivity
      have h34_ge : (4 : ℝ) ≤ 3 * (2 : ℝ) ^ α := by
        calc (4 : ℝ) = 3 * (4 / 3 : ℝ) := by norm_num
          _ ≤ 3 * (2 : ℝ) ^ α := mul_le_mul_of_nonneg_left h2α_ge (by norm_num)
      have hprod_nn : 0 ≤ (3 * (2 : ℝ) ^ α - 4) * ((2 : ℝ) ^ α) ^ (J - 1) :=
        mul_nonneg (sub_nonneg.mpr h34_ge) hpow_nn
      have hring : 4 * ((2 : ℝ) ^ α) ^ (J - 1) * ((2 : ℝ) ^ α - 1) - ((2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ (J - 1) - 1) =
          (3 * (2 : ℝ) ^ α - 4) * ((2 : ℝ) ^ α) ^ (J - 1) + 1 := by ring
      linarith only [hprod_nn, hring]
    have hsum_bd : ∑ j ∈ Finset.range J, C_dyad * ((N_star * 2 ^ j : ℕ) : ℝ) ^ α ≤
        4 * C_dyad * (x2 : ℝ) ^ α := by
      have hrew : ∑ j ∈ Finset.range J, C_dyad * ((N_star * 2 ^ j : ℕ) : ℝ) ^ α =
          C_dyad * (N_star : ℝ) ^ α * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ α) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ) α,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
        ring
      rw [hrew]
      have hlast : (N_star : ℝ) ^ α * ((2 : ℝ) ^ α) ^ (J - 1) ≤ (x2 : ℝ) ^ α := by
        have h1 : (N_star : ℝ) ^ α * ((2 : ℝ) ^ α) ^ (J - 1) = ((N_star * 2 ^ (J - 1) : ℕ) : ℝ) ^ α := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
            ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm ((J - 1 : ℕ) : ℝ) α,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [h1]
        have hle : N_star * 2 ^ (J - 1) ≤ x2 := hpow_le.trans (Nat.div_le_self x2 2)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) (by dsimp [α]; norm_num)
      calc _ ≤ C_dyad * (N_star : ℝ) ^ α * (4 * ((2 : ℝ) ^ α) ^ (J - 1)) := by gcongr
        _ = 4 * C_dyad * ((N_star : ℝ) ^ α * ((2 : ℝ) ^ α) ^ (J - 1)) := by ring
        _ ≤ 4 * C_dyad * (x2 : ℝ) ^ α := by gcongr
    calc _ ≤ (N_star : ℝ) + ∑ j ∈ Finset.range J, C_dyad * ((N_star * 2 ^ j : ℕ) : ℝ) ^ α := hcard_le
      _ ≤ (N_star : ℝ) + 4 * C_dyad * (x2 : ℝ) ^ α := add_le_add le_rfl hsum_bd
      _ ≤ ((N_star : ℝ) + 4 * C_dyad + 1) * (x2 : ℝ) ^ α := by nlinarith only [hx2_rpow1, hCdyad_pos, show (0 : ℝ) ≤ (N_star : ℝ) from Nat.cast_nonneg _]

end Final3ChainingAndGoldbach

end CompactCramer
