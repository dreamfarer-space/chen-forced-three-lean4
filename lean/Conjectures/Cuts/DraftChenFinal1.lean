import Conjectures.Cuts.DraftChenStage2E
import Conjectures.Cuts.DraftChenStage3
import Conjectures.Cuts.ChenBridgeImpl

noncomputable section

namespace CompactCramer

open scoped BigOperators Classical
open Filter Finset Nat Real
open Conjectures.Goldbach AnalyticLargeSieve_aux
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple AnalyticNumberTheory.Sieve
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

/-! ## Part 1: Total Surrogate and Combined All-Frequency Fourier Bound -/

section FinalPart1

noncomputable def Surr_total (N c p : ℕ) : ℝ :=
  S_cram N c p - (1 / 2 : ℝ) * Surr_A2 N c p -
    (1 / 2 : ℝ) * Surr_tail N c p - (1 / 2 : ℝ) * Surr_M3 N c p

lemma stage_all_fourier_bound :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => W_sieved N c p - Surr_total N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 513 / 10000000 : ℝ) := by
  let inps := ChenBridgeImpl.chenGrhInputs_impl
  let exps := ChenBridgeImpl.step4ExtraInputs_impl
  filter_upwards [stage12_cram_fourier_bound inps exps, stage2_A2_fourier_bound inps exps,
      stage2_tail_fourier_bound inps exps, stage2_M3_fourier_bound inps exps, sqErr_fourier_bound,
      rpow_ev_ge_2c (8 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10000000),
      eventually_ge_atTop 10] with N h1 hA2 htail hM3 hsq h8 hN10 c hc θ
  set X : ℝ := 2 * (N : ℝ)
  have hX1 : (1 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hX0 : (0 : ℝ) < X := by positivity
  have hfn : (fun p => W_sieved N c p - Surr_total N c p) =
      fun p => (A1_only N c p - S_cram N c p) - (1 / 2 : ℝ) * (A2_sieved N c p - Surr_A2 N c p) -
        (1 / 2 : ℝ) * (tailSplit_sieved N c p - Surr_tail N c p) -
        (1 / 2 : ℝ) * (M3_sieved N c p - Surr_M3 N c p) - SqErr N c p := by
    ext p; unfold W_sieved Surr_total; ring
  rw [hfn, realFourier_sub, realFourier_sub, realFourier_sub, realFourier_sub,
    realFourier_scale, realFourier_scale, realFourier_scale]
  have htri : ∀ z1 z2 z3 z4 z5 : ℂ, ‖z1 - z2 - z3 - z4 - z5‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ :=
    fun z1 z2 z3 z4 z5 => by
      linarith only [norm_sub_le z1 z2, norm_sub_le (z1 - z2) z3,
        norm_sub_le (z1 - z2 - z3) z4, norm_sub_le (z1 - z2 - z3 - z4) z5]
  have hnh : ∀ z : ℂ, ‖((1 / 2 : ℝ) : ℂ) * z‖ = (1 / 2 : ℝ) * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have he1 : X ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ) = X ^ (1 - 514 / 10000000 : ℝ) := by
    congr 1; norm_num
  have hsum : ‖realFourier (winI N) (fun p => A1_only N c p - S_cram N c p) θ -
      ((1 / 2 : ℝ) : ℂ) * realFourier (winI N) (fun p => A2_sieved N c p - Surr_A2 N c p) θ -
      ((1 / 2 : ℝ) : ℂ) * realFourier (winI N) (fun p => tailSplit_sieved N c p - Surr_tail N c p) θ -
      ((1 / 2 : ℝ) : ℂ) * realFourier (winI N) (fun p => M3_sieved N c p - Surr_M3 N c p) θ -
      realFourier (winI N) (SqErr N c) θ‖ ≤ 4 * X ^ (1 - 514 / 10000000 : ℝ) := by
    refine (htri _ _ _ _ _).trans ?_
    rw [hnh, hnh, hnh]
    linarith only [(h1 c hc θ).trans_eq he1,
      (hA2 c hc θ).trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 - 5148 / 100000000 : ℝ) ≤ 1 - 514 / 10000000)),
      (htail c hc θ).trans_eq he1, (hM3 c hc θ).trans_eq he1,
      (hsq c hc θ).trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 - 515 / 10000000 : ℝ) ≤ 1 - 514 / 10000000)),
      show (0 : ℝ) ≤ X ^ (1 - 514 / 10000000 : ℝ) by positivity]
  calc _ ≤ 4 * X ^ (1 - 514 / 10000000 : ℝ) := hsum
    _ ≤ X ^ (1 / 10000000 : ℝ) * X ^ (1 - 514 / 10000000 : ℝ) := by gcongr; linarith only [h8]
    _ = X ^ (1 - 513 / 10000000 : ℝ) := by rw [← Real.rpow_add hX0]; congr 1; norm_num

end FinalPart1

/-! ## Part 2: Certified Rational Logarithm and Euler Constant Bounds -/

section FinalPart2Logs

lemma log_one_add_le_cubic {y : ℝ} (hy : -1 < y) :
    Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hg_deriv : ∀ t ∈ Set.Ioi (-1 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := fun t ht => by
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hd1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h1 := hasDerivAt_id t
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      convert ((h1.fun_sub h2).fun_add h3) using 1; norm_num; ring
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((1 + t)⁻¹) t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1t
    convert hd1.fun_sub hd2 using 1
    field_simp [h1t]; ring
  have hg0 : g 0 = 0 := by simp [g]
  have hge0 : 0 ≤ g y := by
    rcases le_or_gt 0 y with hy0 | hy0
    · have hmono : MonotoneOn g (Set.Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · exact fun t ht => (hg_deriv t (Set.mem_Ioi.mpr (by linarith [ht.1]))).continuousAt.continuousWithinAt
        · exact fun t ht => (hg_deriv t (Set.mem_Ioi.mpr (by linarith [(interior_subset ht).1]))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hg_deriv t (Set.mem_Ioi.mpr (by linarith [ht'.1]))).deriv]
          exact div_nonneg (pow_nonneg ht'.1 3) (by linarith [ht'.1])
      simpa [hg0] using hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
    · have hanti : AntitoneOn g (Set.Icc y 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc y 0)
        · exact fun t ht => (hg_deriv t (Set.mem_Ioi.mpr (by linarith [ht.1]))).continuousAt.continuousWithinAt
        · exact fun t ht => (hg_deriv t (Set.mem_Ioi.mpr (by linarith [(interior_subset ht).1]))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hg_deriv t (Set.mem_Ioi.mpr (by linarith [ht'.1]))).deriv]
          have ht3 : t ^ 3 ≤ 0 := by
            have : 0 ≤ t ^ 2 := sq_nonneg t
            nlinarith [ht'.2]
          exact div_nonpos_of_nonpos_of_nonneg ht3 (by linarith [ht'.1])
      simpa [hg0] using hanti ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0.le
  dsimp [g] at hge0; linarith

lemma log_div_atanh_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (m : ℕ) :
    2 * ∑ k ∈ Finset.range m, x ^ (2 * k + 1) / (2 * k + 1 : ℝ) ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      2 * ∑ k ∈ Finset.range m, x ^ (2 * k + 1) / (2 * k + 1 : ℝ) +
        2 * x ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - x ^ 2)) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t))
  let P : ℝ → ℝ := fun t => 2 * ∑ k ∈ Finset.range m, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (2 / (1 - t ^ 2)) t := fun t ht => by
    have h1p : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1m : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hdiv : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1p h1m
    have hq : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - t) ^ 2) t := by
      have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert hnum.div hden h1m using 1; field_simp [h1m]; ring
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
    convert hq.log hdiv using 1; field_simp [h1p, h1m, h1t2]; ring
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (2 * ∑ k ∈ Finset.range m, t ^ (2 * k)) t := fun t => by
    have hsum : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range m, t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        (∑ k ∈ Finset.range m, t ^ (2 * k)) t := by
      have hterm : ∀ k ∈ Finset.range m,
          HasDerivAt (fun t : ℝ => t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (t ^ (2 * k)) t := fun k _ => by
        have hpos : (2 * k + 1 : ℝ) ≠ 0 := by positivity
        convert (hasDerivAt_pow (2 * k + 1) t).div_const (2 * k + 1 : ℝ) using 1
        push_cast; field_simp [hpos]
      exact HasDerivAt.fun_sum hterm
    simpa [P] using hsum.const_mul 2
  have hgeom : ∀ t : ℝ, 1 - t ^ 2 ≠ 0 →
      2 / (1 - t ^ 2) - 2 * ∑ k ∈ Finset.range m, t ^ (2 * k) = 2 * t ^ (2 * m) / (1 - t ^ 2) := fun t ht => by
    have hs : (1 - t ^ 2) * ∑ k ∈ Finset.range m, t ^ (2 * k) = 1 - t ^ (2 * m) := by
      clear f P hf_deriv hP_deriv
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have : t ^ (2 * (n + 1)) = t ^ (2 * n) * t ^ 2 := by rw [← pow_add, mul_add, mul_one]
        rw [this]; ring
    field_simp [ht]; linarith [hs]
  have hf0 : f 0 = 0 := by simp [f]
  have hP0 : P 0 = 0 := by simp [P]
  constructor
  · have hmono : MonotoneOn (fun t => f t - P t) (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t ht => ((hf_deriv t ht).fun_sub (hP_deriv t)).continuousAt.continuousWithinAt
      · exact fun t ht => ((hf_deriv t (interior_subset ht)).fun_sub (hP_deriv t)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have ht0 : 0 ≤ t := ht'.1
        have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht'.1, ht'.2, hx1]
        rw [((hf_deriv t ht').fun_sub (hP_deriv t)).deriv, hgeom t h1t]
        exact div_nonneg (by positivity) (by nlinarith [ht'.1, ht'.2, hx1])
    have h0x := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    simp only [hf0, hP0, sub_zero] at h0x; linarith
  · let Q : ℝ → ℝ := fun t => P t + 2 * t ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - x ^ 2)) - f t
    have hQ0 : Q 0 = 0 := by
      simp [Q, hf0, hP0, zero_pow (by omega : 2 * m + 1 ≠ 0)]
    have hQ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt Q (2 * t ^ (2 * m) / (1 - x ^ 2) - 2 * t ^ (2 * m) / (1 - t ^ 2)) t := fun t ht => by
      have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith [hx0, hx1]
      have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hx1]
      have hpos : (2 * m + 1 : ℝ) ≠ 0 := by positivity
      have hd_rem : HasDerivAt (fun t : ℝ => 2 * t ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - x ^ 2)))
          (2 * t ^ (2 * m) / (1 - x ^ 2)) t := by
        convert ((hasDerivAt_pow (2 * m + 1) t).const_mul 2).div_const ((2 * m + 1 : ℝ) * (1 - x ^ 2)) using 1
        push_cast; field_simp [hpos, h1x]
      convert ((hP_deriv t).fun_add hd_rem).fun_sub (hf_deriv t ht) using 1
      have hg := hgeom t h1t
      linarith
    have hmonoQ : MonotoneOn Q (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t ht => (hQ_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hQ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have ht0 : 0 ≤ t := ht'.1
        rw [(hQ_deriv t ht').deriv, sub_nonneg]
        exact div_le_div_of_nonneg_left (by positivity) (by nlinarith [hx0, hx1]) (by nlinarith [ht'.1, ht'.2])
    have h0x := hmonoQ ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    rw [hQ0] at h0x; dsimp [Q] at h0x; linarith

lemma log_three_halves_bounds :
    (4054649 / 10000000 : ℝ) ≤ Real.log (3 / 2 : ℝ) ∧ Real.log (3 / 2 : ℝ) ≤ (4054652 / 10000000 : ℝ) := by
  have hb := log_div_atanh_bounds (x := 1 / 5) (by norm_num) (by norm_num) 4
  have heq : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 := by norm_num
  rw [heq] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

lemma log_nine_eighths_bounds :
    (1177827 / 10000000 : ℝ) ≤ Real.log (9 / 8 : ℝ) ∧ Real.log (9 / 8 : ℝ) ≤ (1177831 / 10000000 : ℝ) := by
  have hb := log_div_atanh_bounds (x := 1 / 17) (by norm_num) (by norm_num) 2
  have heq : (1 + (1 / 17 : ℝ)) / (1 - (1 / 17 : ℝ)) = 9 / 8 := by norm_num
  rw [heq] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

lemma log_seven_sixths_bounds :
    (1541495 / 10000000 : ℝ) ≤ Real.log (7 / 6 : ℝ) ∧ Real.log (7 / 6 : ℝ) ≤ (1541507 / 10000000 : ℝ) := by
  have hb := log_div_atanh_bounds (x := 1 / 13) (by norm_num) (by norm_num) 2
  have heq : (1 + (1 / 13 : ℝ)) / (1 - (1 / 13 : ℝ)) = 7 / 6 := by norm_num
  rw [heq] at hb
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
  norm_num at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

lemma log_two_eq_three_halves : Real.log (2 : ℝ) = 2 * Real.log (3 / 2 : ℝ) - Real.log (9 / 8 : ℝ) := by
  have h1 : Real.log ((3 / 2 : ℝ) ^ 2 / (9 / 8 : ℝ)) = Real.log (2 : ℝ) := by congr 1; norm_num
  rw [← h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring

lemma log_three_eq_three_halves : Real.log (3 : ℝ) = 3 * Real.log (3 / 2 : ℝ) - Real.log (9 / 8 : ℝ) := by
  have h1 : Real.log ((3 / 2 : ℝ) * 2) = Real.log (3 : ℝ) := by congr 1; norm_num
  rw [← h1, Real.log_mul (by norm_num) (by norm_num), log_two_eq_three_halves]; ring

lemma log_371_div_125_ge : (108782 / 100000 : ℝ) ≤ Real.log (371 / 125 : ℝ) := by
  have h1 : (371 / 125 : ℝ) = 3 / (375 / 371 : ℝ) := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num)]
  have h2 : Real.log (375 / 371 : ℝ) ≤ 4 / 371 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 375 / 371)
    linarith
  rw [log_three_eq_three_halves]
  linarith [log_three_halves_bounds.1, log_nine_eighths_bounds.2, h2]

lemma log_371_div_61_le : Real.log (371 / 61 : ℝ) ≤ (180543 / 100000 : ℝ) := by
  have h1 : (371 / 61 : ℝ) = (2 * 3) * (371 / 366 : ℝ) := by norm_num
  rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h2 : Real.log (371 / 366 : ℝ) ≤ 5 / 366 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 371 / 366)
    linarith
  rw [log_two_eq_three_halves, log_three_eq_three_halves]
  linarith [log_three_halves_bounds.2, log_nine_eighths_bounds.1, h2]

lemma exp_eulerMascheroniConstant_ge : (173 / 100 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
  have hev : ∀ᶠ n : ℕ in atTop, (harmonic 17 : ℝ) - Real.log 18 ≤ (harmonic n : ℝ) - Real.log n := by
    filter_upwards [eventually_ge_atTop 17] with n hn
    have hsum : ∑ k ∈ Finset.Ico 18 (n + 1), (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) ≤
        ∑ k ∈ Finset.Ico 18 (n + 1), (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk18 : 18 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlog_sub : Real.log ((k + 1 : ℝ) / (k : ℝ)) = Real.log (k + 1 : ℝ) - Real.log (k : ℝ) :=
        Real.log_div (by positivity) hk_pos.ne'
      have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < k + 1) hk_pos)
      have hdiv_sub : (k + 1 : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp; ring
      linarith
    have htel : ∑ k ∈ Finset.Ico 18 (n + 1), (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) =
        Real.log (n + 1 : ℝ) - Real.log 18 := by
      clear hsum
      induction n, hn using Nat.le_induction with
      | base => simp; norm_num
      | succ m hm ihm =>
        rw [Finset.sum_Ico_succ_top (by omega : 18 ≤ m + 1), ihm]; push_cast; ring
    have hharm : ∑ k ∈ Finset.Ico 18 (n + 1), (1 : ℝ) / (k : ℝ) = (harmonic n : ℝ) - (harmonic 17 : ℝ) := by
      clear hsum htel
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ihm =>
        rw [Finset.sum_Ico_succ_top (by omega : 18 ≤ m + 1), ihm, harmonic_succ m]; push_cast; ring
    have hlog_mono : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
    linarith
  have hγ : (harmonic 17 : ℝ) - Real.log 18 ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto Real.tendsto_harmonic_sub_log hev
  have h17 : (34395 / 10000 : ℝ) ≤ (harmonic 17 : ℝ) := by
    have hq : (34395 / 10000 : ℚ) ≤ harmonic 17 := by
      simp only [harmonic, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num
    have hcast : ((34395 / 10000 : ℚ) : ℝ) ≤ (harmonic 17 : ℝ) := Rat.cast_le.mpr hq
    push_cast at hcast
    exact hcast
  have hlog18 : Real.log (18 : ℝ) ≤ 28904 / 10000 := by
    have : Real.log (18 : ℝ) = Real.log (2 : ℝ) + 2 * Real.log (3 : ℝ) := by
      rw [show (18 : ℝ) = 2 * (3 : ℝ) ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    rw [this, log_two_eq_three_halves, log_three_eq_three_halves]
    linarith [log_three_halves_bounds.2, log_nine_eighths_bounds.1]
  have hγ549 : (549 / 1000 : ℝ) ≤ Real.eulerMascheroniConstant := by linarith
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 549 / 1000) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hexp
  have hmono : Real.exp (549 / 1000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := Real.exp_le_exp.mpr hγ549
  norm_num [Nat.factorial] at hexp
  linarith

end FinalPart2Logs

/-! ## Part 3: Mertens Ratio, 1D Abel Summation, and Sharp `w_M3_sm` / `w_tail_sm` Bounds -/

section FinalPart3Integrals

private lemma final1_prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hs0 hsg)
      (Finset.prod_nonneg hs0) (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma final1_prod_le_one_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using final1_prod_le_prod_nn s f (fun _ => 1) (fun i hi => (hf i hi).1) (fun i hi => (hf i hi).2)

private lemma modelNorm5_div_eq_prod (A B : ℕ) (hA16 : 16 ≤ A) (hAB : A ≤ B) :
    modelNorm5 B / modelNorm5 A = ∏ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹ := by
  have hsplit : primes5 B = primes5 A ∪ (Finset.Ioc A B).filter Nat.Prime := by
    ext p; simp only [primes5, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hp : Nat.Prime p <;> simp [hp] <;> omega
  have hdisj : Disjoint (primes5 A) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega
  rw [modelNorm5, modelNorm5, hsplit, Finset.prod_union hdisj, mul_inv, div_eq_mul_inv, inv_inv]
  have hpos : (∏ p ∈ primes5 A, (1 - ((p : ℝ))⁻¹)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (primes5_prime hp).2.1
    have : ((p : ℝ))⁻¹ ≤ 1 / 5 := by simpa only [one_div] using (inv_le_inv₀ (by positivity) (by norm_num)).mpr hp5
    linarith only [this]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul, Finset.prod_inv_distrib]

private lemma sum_Ioc_primes_inv_eq (A B : ℕ) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) = primeReciprocalSum B - primeReciprocalSum A := by
  unfold primeReciprocalSum primesUpTo
  have hsub : (Finset.range (A + 1)).filter Nat.Prime ⊆ (Finset.range (B + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  have hsdiff : ((Finset.range (B + 1)).filter Nat.Prime) \ ((Finset.range (A + 1)).filter Nat.Prime) =
      (Finset.Ioc A B).filter Nat.Prime := by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    by_cases hp : Nat.Prime p <;> simp [hp] <;> omega
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

private lemma mertens_Ioc_abs_diff (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ x : ℝ, 2 ≤ x → |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    (A B : ℕ) (hA2 : 2 ≤ A) (hAB : A ≤ B) :
    |∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))| ≤ 2 * C / Real.log (A : ℝ) := by
  have hCa := hC (A : ℝ) (by exact_mod_cast hA2)
  have hCb := hC (B : ℝ) (by exact_mod_cast (hA2.trans hAB))
  rw [Nat.floor_natCast] at hCa hCb
  have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hCB : C / Real.log (B : ℝ) ≤ C / Real.log (A : ℝ) :=
    div_le_div_of_nonneg_left hC0.le hlogA (Real.log_le_log (by positivity) (by exact_mod_cast hAB))
  rw [sum_Ioc_primes_inv_eq A B hAB,
    show primeReciprocalSum B - primeReciprocalSum A - (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))) =
      (primeReciprocalSum B - (Real.log (Real.log (B : ℝ)) + mertensSecondConstant)) -
      (primeReciprocalSum A - (Real.log (Real.log (A : ℝ)) + mertensSecondConstant)) by ring]
  exact (abs_sub _ _).trans (by
    linarith only [hCa, hCb, hCB, show C / Real.log (A : ℝ) + C / Real.log (A : ℝ) = 2 * C / Real.log (A : ℝ) by ring])

lemma modelNorm5_ratio_mertens_upper :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ A B : ℕ, 16 ≤ A → A ≤ B →
      modelNorm5 B / modelNorm5 A ≤
        (Real.log (B : ℝ) / Real.log (A : ℝ)) * Real.exp (C_m / Real.log (A : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := mertensSecond
  refine ⟨2 * C + 4, by positivity, fun A B hA16 hAB => ?_⟩
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 2 ≤ A)
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith only [hA2])
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  rw [modelNorm5_div_eq_prod A B hA16 hAB]
  have hp_pos : ∀ p ∈ (Finset.Ioc A B).filter Nat.Prime, (0 : ℝ) < 1 - ((p : ℝ))⁻¹ := fun p hp => by
    have hpr : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hA16 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
    have : ((p : ℝ))⁻¹ ≤ 1 / 16 := by simpa only [one_div] using (inv_le_inv₀ (by positivity) (by norm_num)).mpr hpr
    linarith only [this]
  have hprod_exp : (∏ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹) ≤
      Real.exp ((∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2) := by
    rw [← Finset.sum_add_distrib, Real.exp_sum]
    refine final1_prod_le_prod_nn _ _ _ (fun p hp => inv_nonneg.mpr (hp_pos p hp).le) fun p hp => ?_
    have hpr : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hA16 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
    rw [inv_le_iff_one_le_mul₀' (hp_pos p hp)]
    have he1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at he1
    have hmul : 1 ≤ (1 - ((p : ℝ))⁻¹) * (1 + ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2)) := by
      rw [← sub_nonneg, show (1 - ((p : ℝ))⁻¹) * (1 + ((1 : ℝ) / (p : ℝ) + 2 / (p : ℝ) ^ 2)) - 1 =
          ((p : ℝ) - 2) / (p : ℝ) ^ 3 by field_simp [(by linarith only [hpr] : (p : ℝ) ≠ 0)]; ring]
      exact div_nonneg (by linarith only [hpr]) (by positivity)
    exact hmul.trans (mul_le_mul_of_nonneg_left he1 (hp_pos p hp).le)
  have hsum1 := (abs_le.mp (mertens_Ioc_abs_diff C hC0 hC A B (by omega) hAB)).2
  have hsum2 : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 4 / Real.log (A : ℝ) := by
    have h1 : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (2 : ℝ) / (p : ℝ) ^ 2 ≤
        2 * ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans_eq
        (Finset.sum_congr rfl fun _ _ => by ring)
    have htel : ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
      simpa only [one_div] using inv_sq_sum_Ioc_le_inv (Y := A) (Z := B) (by omega)
    have hlogA_le : Real.log (A : ℝ) ≤ (A : ℝ) := (Real.log_le_sub_one_of_pos (by linarith only [hA2])).trans (by linarith only [hA2])
    calc _ ≤ 2 * (1 / (A : ℝ)) := h1.trans (mul_le_mul_of_nonneg_left htel (by norm_num))
      _ = 2 / (A : ℝ) := by ring
      _ ≤ 2 / Real.log (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) hlogA_pos hlogA_le
      _ ≤ 4 / Real.log (A : ℝ) := div_le_div_of_nonneg_right (by norm_num) hlogA_pos.le
  calc _ ≤ Real.exp (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) + (2 * C + 4) / Real.log (A : ℝ)) :=
        hprod_exp.trans (Real.exp_le_exp.mpr (by
          linarith only [hsum1, hsum2, show 2 * C / Real.log (A : ℝ) + 4 / Real.log (A : ℝ) = (2 * C + 4) / Real.log (A : ℝ) by ring]))
    _ = (Real.log (B : ℝ) / Real.log (A : ℝ)) * Real.exp ((2 * C + 4) / Real.log (A : ℝ)) := by
        rw [Real.exp_add, ← Real.log_div hlogB_pos.ne' hlogA_pos.ne', Real.exp_log (div_pos hlogB_pos hlogA_pos)]

lemma modelNorm5_ratio_mertens_lower :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ A B : ℕ, 16 ≤ A → A ≤ B →
      (Real.log (B : ℝ) / Real.log (A : ℝ)) * Real.exp (-(C_m / Real.log (A : ℝ))) ≤
        modelNorm5 B / modelNorm5 A := by
  obtain ⟨C, hC0, hC⟩ := mertensSecond
  refine ⟨2 * C, by positivity, fun A B hA16 hAB => ?_⟩
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  rw [modelNorm5_div_eq_prod A B hA16 hAB]
  have hprod_ge : Real.exp (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      ∏ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹ := by
    rw [Real.exp_sum]
    refine final1_prod_le_prod_nn _ _ _ (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
    have hpr : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans hA16 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
    have hpos : (0 : ℝ) < 1 - ((p : ℝ))⁻¹ := by
      have : ((p : ℝ))⁻¹ ≤ 1 / 16 := by simpa only [one_div] using (inv_le_inv₀ (by positivity) (by norm_num)).mpr hpr
      linarith only [this]
    rw [le_inv_comm₀ (Real.exp_pos _) hpos, ← Real.exp_neg, one_div]
    linarith only [Real.add_one_le_exp (-((p : ℝ))⁻¹)]
  have hsum1 := (abs_le.mp (mertens_Ioc_abs_diff C hC0 hC A B (by omega) hAB)).1
  calc (Real.log (B : ℝ) / Real.log (A : ℝ)) * Real.exp (-(2 * C / Real.log (A : ℝ)))
      = Real.exp (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)) - 2 * C / Real.log (A : ℝ)) := by
        rw [← Real.exp_log (div_pos hlogB_pos hlogA_pos), ← Real.exp_add, Real.log_div hlogB_pos.ne' hlogA_pos.ne']; ring_nf
    _ ≤ Real.exp (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hsum1])
    _ ≤ _ := hprod_ge

private lemma sum_Ioc_abel_eq (A B : ℕ) (hAB : A ≤ B) (S F_val : ℕ → ℝ) :
    ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * F_val n =
      S B * F_val B - S A * F_val A - ∑ n ∈ Finset.Ico A B, S n * (F_val (n + 1) - F_val n) := by
  induction B, hAB using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, Finset.sum_Ico_succ_top hm, ih]
    simp only [Nat.add_sub_cancel]; ring

lemma mertens_abel_upper_mono
    (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ x : ℝ, 2 ≤ x → |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ C / Real.log x)
    (A B : ℕ) (hA16 : 16 ≤ A) (hAB : A ≤ B)
    (F_val F_der : ℝ → ℝ)
    (hφ_deriv : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt F_val (F_der t) t)
    (hφ'_cont : ContinuousOn F_der (Set.Icc (A : ℝ) (B : ℝ)))
    (hφ_nn : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), 0 ≤ F_val t)
    (hmono : (∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), 0 ≤ F_der t) ∨ (∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), F_der t ≤ 0)) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)) * F_val (p : ℝ) ≤
      (∫ t in (A : ℝ)..(B : ℝ), F_val t / (t * Real.log t)) +
        (2 * C / Real.log (A : ℝ) + 1 / ((A : ℝ) * Real.log (A : ℝ))) *
          (F_val (B : ℝ) + |F_val (B : ℝ) - F_val (A : ℝ)|) := by
  let S : ℕ → ℝ := fun n => primeReciprocalSum n - primeReciprocalSum A
  let M : ℝ → ℝ := fun t => Real.log (Real.log t) - Real.log (Real.log (A : ℝ))
  set E : ℝ := 2 * C / Real.log (A : ℝ) + 1 / ((A : ℝ) * Real.log (A : ℝ))
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 2 ≤ A)
  have hAB_r : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith only [hA2])
  have hE : ∀ n : ℕ, A ≤ n → |S n - M (n : ℝ)| ≤ 2 * C / Real.log (A : ℝ) := fun n hn => by
    simpa only [S, M, sum_Ioc_primes_inv_eq A n hn] using mertens_Ioc_abs_diff C hC0 hC A n (by omega) hn
  have hsum_rew : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 / (p : ℝ)) * F_val (p : ℝ) =
      ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * F_val (n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hstep : S n - S (n - 1) = if Nat.Prime n then (1 : ℝ) / (n : ℝ) else 0 := by
      dsimp [S]; rw [sub_sub_sub_cancel_right]; unfold primeReciprocalSum primesUpTo
      rw [show n - 1 + 1 = n by omega, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hpr
      · rw [Finset.sum_insert (by simp)]; ring
      · ring
    rw [hstep]; split_ifs <;> ring
  rw [hsum_rew, sum_Ioc_abel_eq A B hAB S (fun n => F_val (n : ℝ)), show S A = 0 from sub_self _, zero_mul, sub_zero]
  have hM_deriv : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt M (1 / (t * Real.log t)) t := fun t ht => by
    have ht_pos : 0 < t := by linarith only [ht.1, hA2]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith only [ht.1, hA2])
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (Real.log t)) (t⁻¹ * (Real.log t)⁻¹) t := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht_pos.ne').log hlt_pos.ne'
    convert hd2.sub_const (Real.log (Real.log (A : ℝ))) using 1; field_simp [ht_pos.ne', hlt_pos.ne']
  have hM_cont : ContinuousOn M (Set.Icc (A : ℝ) (B : ℝ)) :=
    fun t ht => (hM_deriv t ht).continuousAt.continuousWithinAt
  have hM_lip : ∀ (n : ℕ) (t : ℝ), A ≤ n → (n : ℝ) ≤ t → t ≤ (n : ℝ) + 1 →
      0 ≤ M t - M (n : ℝ) ∧ M t - M (n : ℝ) ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) := fun n t hn hnt htn1 => by
    have hAn : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hA2, hAn])
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith only [hA2, hAn, hnt])
    refine ⟨sub_nonneg.mpr (sub_le_sub_right (Real.log_le_log hlogn_pos (Real.log_le_log (by linarith only [hA2, hAn]) hnt)) _), ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hA2, hAn]
    have hlogt : Real.log t - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      have h1 := Real.log_div (by linarith only [hn_pos, hnt] : t ≠ 0) hn_pos.ne'
      have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith only [hn_pos, hnt] : 0 < t) hn_pos)
      have h3 : t / (n : ℝ) - 1 ≤ 1 / (n : ℝ) := by
        rw [div_sub_one hn_pos.ne']; exact div_le_div_of_nonneg_right (by linarith only [htn1]) hn_pos.le
      linarith only [h1, h2, h3]
    have h1 : Real.log (Real.log t / Real.log (n : ℝ)) = M t - M (n : ℝ) := by
      dsimp [M]; rw [Real.log_div hlogt_pos.ne' hlogn_pos.ne']; ring
    have h2 := Real.log_le_sub_one_of_pos (div_pos hlogt_pos hlogn_pos)
    have h3 : Real.log t / Real.log (n : ℝ) - 1 ≤ (1 / (n : ℝ)) / Real.log (n : ℝ) := by
      rw [div_sub_one hlogn_pos.ne']; exact div_le_div_of_nonneg_right hlogt hlogn_pos.le
    have h4 : (1 / (n : ℝ)) / Real.log (n : ℝ) ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul hAn (Real.log_le_log (by linarith only [hA2]) hAn) hlogA_pos.le (by linarith only [hA2, hAn]))
    linarith only [h1, h2, h3, h4]
  have hintM : IntervalIntegrable (fun t => M t * F_der t) MeasureTheory.volume (A : ℝ) (B : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hAB_r]; exact hM_cont.mul hφ'_cont
  have hintφ' : IntervalIntegrable F_der MeasureTheory.volume (A : ℝ) (B : ℝ) := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hAB_r]; exact hφ'_cont
  have hIBP : M (B : ℝ) * F_val (B : ℝ) - ∫ t in (A : ℝ)..(B : ℝ), M t * F_der t =
      ∫ t in (A : ℝ)..(B : ℝ), F_val t / (t * Real.log t) := by
    have hφ_cont : ContinuousOn F_val (Set.Icc (A : ℝ) (B : ℝ)) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    have hint1 : IntervalIntegrable (fun t => F_val t / (t * Real.log t)) MeasureTheory.volume (A : ℝ) (B : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hAB_r]
      exact hφ_cont.div (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.mpr (by linarith only [ht.1, hA2])))
        fun t ht => mul_ne_zero (by linarith only [ht.1, hA2]) (Real.log_pos (by linarith only [ht.1, hA2])).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by rw [Set.uIcc_of_le hAB_r] at ht; convert (hM_deriv t ht).mul (hφ_deriv t ht) using 1; ring)
      (hint1.add hintM)
    rw [intervalIntegral.integral_add hint1 hintM, Pi.mul_apply, Pi.mul_apply,
      show M (A : ℝ) = 0 from sub_self _, zero_mul, sub_zero] at hftc
    linarith only [hftc]
  have hsub_u : ∀ n ∈ Finset.Ico A B, Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.uIcc (A : ℝ) (B : ℝ) := fun n hn => by
    have h1 := (Finset.mem_Ico.mp hn).1; have h2 := (Finset.mem_Ico.mp hn).2
    refine Set.uIcc_subset_uIcc ?_ ?_ <;> rw [Set.uIcc_of_le hAB_r] <;> exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_le.mpr (by omega)⟩
  have hsub_icc : ∀ n ∈ Finset.Ico A B, Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) ⊆ Set.Icc (A : ℝ) (B : ℝ) := fun n hn t ht => by
    have h1 := (Finset.mem_Ico.mp hn).1; have h2 := (Finset.mem_Ico.mp hn).2
    exact ⟨(by exact_mod_cast h1 : (A : ℝ) ≤ n).trans ht.1, ht.2.trans (by exact_mod_cast h2)⟩
  have hftc_n : ∀ n ∈ Finset.Ico A B, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), F_der t = F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ) :=
    fun n hn => intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hφ_deriv t (hsub_icc n hn (by rwa [Set.uIcc_of_le (by push_cast; linarith)] at ht)))
      (hintφ'.mono_set (hsub_u n hn))
  have hsum_int : ∑ n ∈ Finset.Ico A B, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), M t * F_der t =
      ∫ t in (A : ℝ)..(B : ℝ), M t * F_der t := by
    suffices ∀ k : ℕ, A ≤ k → k ≤ B →
        ∑ n ∈ Finset.Ico A k, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), M t * F_der t = ∫ t in (A : ℝ)..(k : ℝ), M t * F_der t from
      this B hAB le_rfl
    intro k hkA hkB
    induction k, hkA using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih (by omega)]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hintM.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le hAB_r]; exact ⟨by exact_mod_cast hm, by exact_mod_cast (by omega : m ≤ B)⟩)))
        (hintM.mono_set (hsub_u m (Finset.mem_Ico.mpr ⟨hm, hkB⟩)))
  have hstep_bd : ∀ n ∈ Finset.Ico A B,
      - (S n * (F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ))) ≤
        - (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), M t * F_der t) + E * |F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ)| := fun n hn => by
    have hnA := (Finset.mem_Ico.mp hn).1
    have hSn := abs_le.mp (hE n hnA)
    have hintMn := hintM.mono_set (hsub_u n hn)
    have hintφ'n := hintφ'.mono_set (hsub_u n hn)
    have hint_diff : IntervalIntegrable (fun t => (M t - S n) * F_der t) MeasureTheory.volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (by push_cast; linarith)]
      exact ((hM_cont.mono (hsub_icc n hn)).sub continuousOn_const).mul (hφ'_cont.mono (hsub_icc n hn))
    have hdiff_eq : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), M t * F_der t) - S n * (F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ)) =
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (M t - S n) * F_der t := by
      rw [← hftc_n n hn, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hintMn (hintφ'n.const_mul (S n))]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have hbound_int : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (M t - S n) * F_der t) ≤
        E * |F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ)| := by
      rcases hmono with hinc | hdec
      · have hnn : 0 ≤ F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ) :=
          (hftc_n n hn).symm ▸ intervalIntegral.integral_nonneg (by push_cast; linarith) fun t ht => hinc t (hsub_icc n hn ht)
        rw [abs_of_nonneg hnn, ← hftc_n n hn, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by push_cast; linarith) hint_diff (hintφ'n.const_mul _) fun t ht =>
          mul_le_mul_of_nonneg_right (by dsimp only [E]; linarith only [hSn.1, (hM_lip n t hnA ht.1 (by push_cast at ht; exact ht.2)).2])
            (hinc t (hsub_icc n hn ht))
      · have hnp : F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ) ≤ 0 := by
          have hneg : 0 ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), -F_der t :=
            intervalIntegral.integral_nonneg (by push_cast; linarith) fun t ht => neg_nonneg.mpr (hdec t (hsub_icc n hn ht))
          rw [intervalIntegral.integral_neg, hftc_n n hn] at hneg; linarith only [hneg]
        rw [abs_of_nonpos hnp, ← hftc_n n hn, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by push_cast; linarith) hint_diff (hintφ'n.neg.const_mul _) fun t ht => ?_
        have hSM : S n - M t ≤ E := by
          have : (0 : ℝ) ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) := by positivity
          dsimp only [E]; linarith only [hSn.2, (hM_lip n t hnA ht.1 (by push_cast at ht; exact ht.2)).1, this]
        have hφ'np := hdec t (hsub_icc n hn ht)
        nlinarith only [hSM, hφ'np]
    linarith only [hdiff_eq, hbound_int]
  have hsum_abs : ∑ n ∈ Finset.Ico A B, |F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ)| = |F_val (B : ℝ) - F_val (A : ℝ)| := by
    have htel : ∀ k : ℕ, A ≤ k → ∑ n ∈ Finset.Ico A k, (F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ)) = F_val (k : ℝ) - F_val (A : ℝ) := by
      intro k hkA; induction k, hkA using Nat.le_induction with
      | base => simp
      | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
    rcases hmono with hinc | hdec
    · have hsign : ∀ n ∈ Finset.Ico A B, 0 ≤ F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ) := fun n hn =>
        (hftc_n n hn).symm ▸ intervalIntegral.integral_nonneg (by push_cast; linarith) fun t ht => hinc t (hsub_icc n hn ht)
      rw [Finset.sum_congr rfl fun n hn => abs_of_nonneg (hsign n hn), htel B hAB,
        abs_of_nonneg (by rw [← htel B hAB]; exact Finset.sum_nonneg hsign)]
    · have hsign : ∀ n ∈ Finset.Ico A B, F_val ((n + 1 : ℕ) : ℝ) - F_val (n : ℝ) ≤ 0 := fun n hn => by
        have hneg : 0 ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), -F_der t :=
          intervalIntegral.integral_nonneg (by push_cast; linarith) fun t ht => neg_nonneg.mpr (hdec t (hsub_icc n hn ht))
        rw [intervalIntegral.integral_neg, hftc_n n hn] at hneg; linarith only [hneg]
      rw [Finset.sum_congr rfl fun n hn => abs_of_nonpos (hsign n hn), Finset.sum_neg_distrib, htel B hAB,
        abs_of_nonpos (by rw [← htel B hAB]; exact Finset.sum_nonpos hsign)]
  have hSB : S B * F_val (B : ℝ) ≤ M (B : ℝ) * F_val (B : ℝ) + E * F_val (B : ℝ) := by
    have hnn1 : 0 ≤ 1 / ((A : ℝ) * Real.log (A : ℝ)) := by positivity
    dsimp only [E]; nlinarith only [(abs_le.mp (hE B hAB)).2, hφ_nn (B : ℝ) ⟨hAB_r, le_rfl⟩, hnn1]
  have hsum_all := Finset.sum_le_sum hstep_bd
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum_int, hsum_abs] at hsum_all
  linarith only [hIBP, hSB, hsum_all]

lemma I3_exact_integral_upper :
    (∫ u in (1 / 8 : ℝ)..(1 / 3 : ℝ), Real.log (2 - 3 * u) / (u * (1 - u))) ≤ 36311 / 100000 := by
  have hsplit : (∫ u in (1 / 8 : ℝ)..(1 / 3 : ℝ), Real.log (2 - 3 * u) / (u * (1 - u))) =
      (∫ u in (1 / 8 : ℝ)..(2 / 9 : ℝ), Real.log (2 - 3 * u) / (u * (1 - u))) +
      (∫ u in (2 / 9 : ℝ)..(1 / 3 : ℝ), Real.log (2 - 3 * u) / (u * (1 - u))) := by
    have hcont : ContinuousOn (fun u : ℝ => Real.log (2 - 3 * u) / (u * (1 - u))) (Set.Icc (1 / 8 : ℝ) (1 / 3)) :=
      (ContinuousOn.log (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun u hu => show (2 : ℝ) - 3 * u ≠ 0 by linarith [hu.2]).div
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun u hu => mul_ne_zero (show u ≠ 0 by linarith [hu.1]) (show (1 : ℝ) - u ≠ 0 by linarith [hu.2])
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.mono (fun u hu => by rw [Set.uIcc_of_le (by norm_num)] at hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
      (hcont.mono (fun u hu => by rw [Set.uIcc_of_le (by norm_num)] at hu; exact ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable).symm
  have hpiece : ∀ (a b c d0 c1 c2 c3 : ℝ), 0 < a → a < b → b ≤ 1 / 3 → 0 < c →
      (∀ u : ℝ, let y := (2 - 3 * u) / c - 1; y - y ^ 2 / 2 + y ^ 3 / 3 = d0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) →
      (∫ u in a..b, Real.log (2 - 3 * u) / (u * (1 - u))) ≤
        (Real.log c + d0) * Real.log (b / a) + (Real.log c + d0 + c1 + c2 + c3) * Real.log ((1 - a) / (1 - b)) -
          (c2 + c3) * (b - a) - (c3 / 2) * (b ^ 2 - a ^ 2) := by
    intro a b c d0 c1 c2 c3 ha hab hb hc hpoly
    let c0 := Real.log c + d0
    let S := c0 + c1 + c2 + c3
    let G : ℝ → ℝ := fun u => c0 * Real.log u - S * Real.log (1 - u) - (c2 + c3) * u - (c3 / 2) * u ^ 2
    have hG_deriv : ∀ u ∈ Set.uIcc a b,
        HasDerivAt G ((Real.log c + d0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / (u * (1 - u))) u := fun u hu => by
      rw [Set.uIcc_of_le hab.le] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
      have hd1 : HasDerivAt (fun u : ℝ => c0 * Real.log u) (c0 / u) u := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hu0).const_mul c0
      have hd2 : HasDerivAt (fun u : ℝ => S * Real.log (1 - u)) (-S / (1 - u)) u := by
        have h1u : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
        convert (h1u.log hu1).const_mul S using 1; field_simp [hu1]
      have hd3 : HasDerivAt (fun u : ℝ => (c2 + c3) * u) (c2 + c3) u := by
        simpa using (hasDerivAt_id u).const_mul (c2 + c3)
      have hd4 : HasDerivAt (fun u : ℝ => (c3 / 2) * u ^ 2) (c3 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul (c3 / 2) using 1; ring
      convert ((hd1.fun_sub hd2).fun_sub hd3).fun_sub hd4 using 1
      dsimp [c0, S]; field_simp [hu0, hu1]; ring
    have hcontL : ContinuousOn (fun u : ℝ => Real.log (2 - 3 * u) / (u * (1 - u))) (Set.Icc a b) :=
      (ContinuousOn.log (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun u hu => show (2 : ℝ) - 3 * u ≠ 0 by linarith [hu.2]).div
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun u hu => mul_ne_zero (show u ≠ 0 by linarith [hu.1]) (show (1 : ℝ) - u ≠ 0 by linarith [hu.2])
    have hcontR : ContinuousOn (fun u : ℝ => (Real.log c + d0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / (u * (1 - u))) (Set.Icc a b) :=
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.pow 2))).add (continuousOn_const.mul (continuousOn_id.pow 3)) |>.div
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun u hu => mul_ne_zero (show u ≠ 0 by linarith [hu.1]) (show (1 : ℝ) - u ≠ 0 by linarith [hu.2])
    have hle : (∫ u in a..b, Real.log (2 - 3 * u) / (u * (1 - u))) ≤
        ∫ u in a..b, (Real.log c + d0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) / (u * (1 - u)) := by
      refine intervalIntegral.integral_mono_on hab.le
        (hcontL.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
        (hcontR.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable fun u hu => ?_
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2]))
      have hpos_v : 0 < 2 - 3 * u := by linarith [hu.2]
      have hpos_div : 0 < (2 - 3 * u) / c := div_pos hpos_v hc
      have hrew : Real.log (2 - 3 * u) = Real.log c + Real.log (1 + ((2 - 3 * u) / c - 1)) := by
        rw [← Real.log_mul hc.ne' (by linarith)]; congr 1; field_simp [hc.ne']; ring
      rw [hrew]
      have hcub := log_one_add_le_cubic (y := (2 - 3 * u) / c - 1) (by
        have : 0 < (2 - 3 * u) / c := div_pos hpos_v hc; linarith)
      have hp := hpoly u
      dsimp only at hp
      linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
      (hcontR.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
    rw [hftc] at hle
    have hGb_Ga : G b - G a =
        (Real.log c + d0) * Real.log (b / a) + (Real.log c + d0 + c1 + c2 + c3) * Real.log ((1 - a) / (1 - b)) -
          (c2 + c3) * (b - a) - (c3 / 2) * (b ^ 2 - a ^ 2) := by
      dsimp [G, c0, S]
      rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
      ring
    linarith
  have hp1 := hpiece (1 / 8) (2 / 9) (3 / 2) (47 / 162) (-14 / 9) (-2 / 3) (-8 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun u => by dsimp only; ring)
  have hp2 := hpiece (2 / 9) (1 / 3) (7 / 6) (1195 / 2058) (-702 / 343) (486 / 343) (-1944 / 343)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun u => by dsimp only; ring)
  have hrat1 : (2 / 9 : ℝ) / (1 / 8) = (3 / 2) ^ 2 / (9 / 8) ^ 2 := by norm_num
  have hrat2 : (1 - (1 / 8 : ℝ)) / (1 - 2 / 9) = 9 / 8 := by norm_num
  have hrat3 : (1 / 3 : ℝ) / (2 / 9) = 3 / 2 := by norm_num
  have hrat4 : (1 - (2 / 9 : ℝ)) / (1 - 1 / 3) = 7 / 6 := by norm_num
  have hlog_rat1 : Real.log ((2 / 9 : ℝ) / (1 / 8)) = 2 * Real.log (3 / 2 : ℝ) - 2 * Real.log (9 / 8 : ℝ) := by
    rw [hrat1, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  rw [hlog_rat1, hrat2] at hp1
  rw [hrat3, hrat4] at hp2
  push_cast at hp1 hp2
  obtain ⟨h32_lo, h32_hi⟩ := log_three_halves_bounds
  obtain ⟨h98_lo, h98_hi⟩ := log_nine_eighths_bounds
  obtain ⟨h76_lo, h76_hi⟩ := log_seven_sixths_bounds
  have hb1 : (∫ u in (1 / 8 : ℝ)..(2 / 9 : ℝ), Real.log (2 - 3 * u) / (u * (1 - u))) ≤ 275404 / 1000000 := by
    nlinarith [hp1, h32_lo, h32_hi, h98_lo, h98_hi]
  have hb2 : (∫ u in (2 / 9 : ℝ)..(1 / 3 : ℝ), Real.log (2 - 3 * u) / (u * (1 - u))) ≤ 87705 / 1000000 := by
    nlinarith [hp2, h32_lo, h32_hi, h76_lo, h76_hi]
  linarith [hsplit, hb1, hb2]

private lemma inner_log_integral_eq (L A B c : ℝ) (hL : 0 < L) (hA1 : 1 < A) (hAB : A ≤ B)
    (hc : Real.log B / L < c) :
    ∫ t in A..B, (1 / (c - Real.log t / L)) / (t * Real.log t) =
      (1 / c) * (Real.log ((Real.log B / L) / (c - Real.log B / L)) -
        Real.log ((Real.log A / L) / (c - Real.log A / L))) := by
  let F : ℝ → ℝ := fun t => (1 / c) * Real.log ((Real.log t / L) / (c - Real.log t / L))
  have hc_pos : 0 < c := by
    have : 0 < Real.log B / L := div_pos (Real.log_pos (lt_of_lt_of_le hA1 hAB)) hL
    linarith
  have hderiv : ∀ t ∈ Set.uIcc A B, HasDerivAt F ((1 / (c - Real.log t / L)) / (t * Real.log t)) t := fun t ht => by
    rw [Set.uIcc_of_le hAB] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hv_pos : 0 < Real.log t / L := div_pos hlt_pos hL
    have hv_lt : Real.log t / L < c :=
      (div_le_div_of_nonneg_right (Real.log_le_log ht_pos ht.2) hL.le).trans_lt hc
    have hcv_pos : 0 < c - Real.log t / L := by linarith
    have hd_v : HasDerivAt (fun t : ℝ => Real.log t / L) (1 / (t * L)) t := by
      convert (Real.hasDerivAt_log ht_pos.ne').div_const L using 1; field_simp [ht_pos.ne', hL.ne']
    have hd_num : HasDerivAt (fun t : ℝ => (Real.log t / L) / (c - Real.log t / L))
        (c * (1 / (t * L)) / (c - Real.log t / L) ^ 2) t := by
      have hd_den : HasDerivAt (fun t : ℝ => c - Real.log t / L) (-(1 / (t * L))) t := by
        simpa using hd_v.const_sub c
      convert hd_v.div hd_den hcv_pos.ne' using 1; field_simp [hcv_pos.ne']; ring
    convert (hd_num.log (div_pos hv_pos hcv_pos).ne').const_mul (1 / c) using 1
    field_simp [hc_pos.ne', ht_pos.ne', hlt_pos.ne', hL.ne', hcv_pos.ne']
  have hcont : ContinuousOn (fun t : ℝ => (1 / (c - Real.log t / L)) / (t * Real.log t)) (Set.Icc A B) := by
    refine (continuousOn_const.div (continuousOn_const.sub ((Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.mpr (by linarith [ht.1])).div_const L))
      fun t ht => by
        have hv_lt : Real.log t / L < c :=
          (div_le_div_of_nonneg_right (Real.log_le_log (by linarith [ht.1]) ht.2) hL.le).trans_lt hc
        exact show c - Real.log t / L ≠ 0 by linarith).div
      (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.mpr (by linarith [ht.1])))
      fun t ht => mul_ne_zero (show t ≠ 0 by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.mono (by rw [Set.uIcc_of_le hAB])).intervalIntegrable).trans (by dsimp [F]; ring)

set_option maxHeartbeats 1600000 in
lemma w_M3_sm_sharp_upper :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ p ∈ hiI N,
      Real.log (2 * (N : ℝ)) * w_M3_sm N c p ≤ 3632 / 10000 := by
  obtain ⟨CM, hCM_pos, hCM⟩ := mertensSecond
  have hlog_big : ∀ᶠ N : ℕ in atTop,
      (10 ^ 11 : ℝ) * (CM + 1) ≤ Real.log (2 * (N : ℝ)) ∧
      (10 ^ 9 : ℝ) * Real.log (Real.log (2 * (N : ℝ))) ≤ Real.log (2 * (N : ℝ)) := by
    have h1 := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 ^ 11 : ℝ) * (CM + 1)))
    have h2 : ∀ᶠ N : ℕ in atTop, (10 ^ 9 : ℝ) * Real.log (Real.log (2 * (N : ℝ))) ≤ Real.log (2 * (N : ℝ)) := by
      have ht := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (10 ^ 19 : ℝ))
      filter_upwards [ht, eventually_ge_atTop 10] with N hN hN10
      have hL : (10 ^ 19 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        hN.trans (Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]))
      have hsq : Real.log (Real.log (2 * (N : ℝ))) ≤ 2 * Real.sqrt (Real.log (2 * (N : ℝ))) := by
        have hpos : 0 < Real.sqrt (Real.log (2 * (N : ℝ))) := Real.sqrt_pos.mpr (by linarith)
        have h := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_sqrt (by linarith)] at h; linarith
      have hrt : (2 * (10 ^ 9 : ℝ)) ≤ Real.sqrt (Real.log (2 * (N : ℝ))) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith [Real.sq_sqrt (show 0 ≤ Real.log (2 * (N : ℝ)) by linarith)]
    filter_upwards [h1, h2, eventually_ge_atTop 10] with N h1N h2N hN10
    exact ⟨h1N.trans (Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N])), h2N⟩
  filter_upwards [hlog_big, DM3_wM3_bounds_ev, hiI_bounds_ev,
      rpow_ev_ge_2c (10 ^ 6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 24),
      eventually_ge_atTop 1000] with N ⟨hL_big, hLL_big⟩ hDM3 ⟨_, hNcut2N, _⟩ hrp6 hN1000 c hc p hp
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  set L : ℝ := Real.log (2 * (N : ℝ))
  have hL_pos : 0 < L := by linarith [hCM_pos]
  have hs_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with h0; split_ifs <;> simp
  have hs_pos : 0 < sOf c := by rcases hs_cases with h | h <;> omega
  have hs_le3 : (sOf c : ℝ) ≤ 3 := by rcases hs_cases with h | h <;> rw [h] <;> norm_num
  set y : ℕ := ChenBridge.chen10_root (2 * N)
  have hz16 : 16 ≤ z_chen N := by
    have : (10 ^ 6 : ℝ) ≤ (z_chen N : ℝ) :=
      (hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 8))).trans (Nat.le_ceil _)
    exact_mod_cast (by linarith : (16 : ℝ) ≤ (z_chen N : ℝ))
  have hz_lt_y : z_chen N < y := by
    have h1 := hDM3.2.2.2.2.1; have h2 := hDM3.2.2.2.2.2.1
    rw [show ChenBridge.chen10_z (2 * N) = z_chen N from by dsimp [ChenBridge.chen10_z, z_chen]; push_cast; rfl] at h1
    omega
  have hy_ge16 : 16 ≤ y := by omega
  have hp_hi := Finset.mem_Ioc.mp hp
  have hp_lo_r : (2 * (N : ℝ)) / L ^ 10 - 1 ≤ (p + 2 : ℝ) := by
    have h1 : (N_cut N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_hi.1.le
    have h2 := Nat.lt_floor_add_one ((2 * (N : ℝ)) / L ^ 10)
    change (2 * (N : ℝ)) / L ^ 10 < (N_cut N : ℝ) + 1 at h2
    linarith
  have hp_log_lb : L * (1 - 1 / 10 ^ 7) ≤ Real.log ((p + 2 : ℝ) / (sOf c : ℝ)) := by
    have hdiv_ge : (2 * (N : ℝ)) / (6 * L ^ 10) ≤ (p + 2 : ℝ) / (sOf c : ℝ) := by
      have h1 : (2 * (N : ℝ)) / (2 * L ^ 10) ≤ (p + 2 : ℝ) := by
        have hL10 : 2 * L ^ 10 ≤ 2 * (N : ℝ) := by
          have : L ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
            have hL1 : L / 20 ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) := by
              have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2N_pos (1 / 20 : ℝ))
              rw [Real.log_rpow h2N_pos] at this; linarith
            have h20 : (20 : ℝ) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 24 : ℝ) * (2 * (N : ℝ)) ^ (1 / 24 : ℝ) * (2 * (N : ℝ)) ^ (1 / 24 : ℝ) := by
              nlinarith [hrp6]
            have h10 : L ^ 10 ≤ 20 ^ 10 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) / (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
              have hp := pow_le_pow_left₀ (by positivity) (show L ≤ 20 * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) by linarith) 10
              rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le,
                show (1 / 20 : ℝ) * (10 : ℕ) = 1 / 2 by norm_num] at hp
              have hne : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
              field_simp [hne]; exact hp
            -- simpler: L ≤ 40 * (2N)^(1/40) -> L^10 ≤ 40^10 * (2N)^(1/4) ≤ (2N)^(1/2)
            have hL40 : L ≤ 40 * (2 * (N : ℝ)) ^ (1 / 40 : ℝ) := by
              have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2N_pos (1 / 40 : ℝ))
              rw [Real.log_rpow h2N_pos] at this; linarith
            have hp40 := pow_le_pow_left₀ hL_pos.le hL40 10
            rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le,
              show (1 / 40 : ℝ) * (10 : ℕ) = 1 / 4 by norm_num] at hp40
            have h40_10 : (40 : ℝ) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
              have h16' : (10 ^ 6 : ℝ) ^ 6 ≤ ((2 * (N : ℝ)) ^ (1 / 24 : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hrp6 6
              rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le,
                show (1 / 24 : ℝ) * (6 : ℕ) = 1 / 4 by norm_num] at h16'
              linarith [show (40 : ℝ) ^ 10 ≤ (10 ^ 6 : ℝ) ^ 6 by norm_num]
            calc L ^ 10 ≤ 40 ^ 10 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := hp40
              _ ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by gcongr
              _ = (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
          have h2_le : 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) := by
            have h4 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
              have := hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 2)); linarith
            calc 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
              _ = 2 * (N : ℝ) := by rw [← Real.rpow_add h2N_pos]; norm_num
          linarith
        have hge2 : (1 : ℝ) ≤ (2 * (N : ℝ)) / (2 * L ^ 10) := by
          rw [one_le_div (by positivity)]; exact hL10
        have : (2 * (N : ℝ)) / L ^ 10 = 2 * ((2 * (N : ℝ)) / (2 * L ^ 10)) := by field_simp [hL_pos.ne']
        linarith
      calc (2 * (N : ℝ)) / (6 * L ^ 10) = ((2 * (N : ℝ)) / (2 * L ^ 10)) / 3 := by ring
        _ ≤ (p + 2 : ℝ) / (sOf c : ℝ) := div_le_div₀ (by positivity) h1 (by exact_mod_cast hs_pos) hs_le3
    have hlog_ge := Real.log_le_log (by positivity) hdiv_ge
    have hlog_den : Real.log (6 * L ^ 10) = Real.log 6 + 10 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [Real.log_div h2N_pos.ne' (by positivity), hlog_den] at hlog_ge
    have hlog6 : Real.log (6 : ℝ) ≤ 2 := by
      have h6 : (6 : ℝ) = 2 * 3 := by norm_num
      rw [h6, Real.log_mul (by norm_num) (by norm_num), log_two_eq_three_halves, log_three_eq_three_halves]
      linarith [log_three_halves_bounds.2, log_nine_eighths_bounds.1]
    linarith [hL_big, hLL_big, hCM_pos]
  -- Reduce w_M3_sm to a double sum over primes p₁ ∈ [z_chen, y] and p₂ ∈ (y, B₂(p₁)]
  let P₁_set := (Finset.Icc (z_chen N) y).filter Nat.Prime
  let B₂_fn : ℕ → ℕ := fun p₁ => Nat.floor (Real.sqrt ((201 / 200 : ℝ) * (2 * (N : ℝ) + 2) / (p₁ : ℝ))) + 2
  have hB₂_log : ∀ p₁ ∈ P₁_set,
      Real.log (B₂_fn p₁ : ℝ) / L ≤ (1 - Real.log (p₁ : ℝ) / L) / 2 + 1 / 10 ^ 7 := fun p₁ hp₁ => by
    have hp1_z : z_chen N ≤ p₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).1
    have hp1_y : p₁ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 0 < p₁)
    have h2N2_le : (2 * (N : ℝ) + 2) ≤ (201 / 200 : ℝ) * (2 * (N : ℝ)) := by
      have : (2000 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2000 ≤ 2 * N)
      linarith
    have hrad_ge1 : (1 : ℝ) ≤ (2 * (N : ℝ)) / (p₁ : ℝ) := by
      rw [one_le_div hp1_pos]
      have hy_le : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
      have hrp1 : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ 2 * (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
      exact (by exact_mod_cast hp1_y : (p₁ : ℝ) ≤ y).trans (hy_le.trans hrp1)
    have hB2_le : (B₂_fn p₁ : ℝ) ≤ 4 * Real.sqrt ((2 * (N : ℝ)) / (p₁ : ℝ)) := by
      have hfl : (Nat.floor (Real.sqrt ((201 / 200 : ℝ) * (2 * (N : ℝ) + 2) / (p₁ : ℝ))) : ℝ) ≤
          Real.sqrt ((201 / 200 : ℝ) * (2 * (N : ℝ) + 2) / (p₁ : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
      have hrad : Real.sqrt ((201 / 200 : ℝ) * (2 * (N : ℝ) + 2) / (p₁ : ℝ)) ≤ 2 * Real.sqrt ((2 * (N : ℝ)) / (p₁ : ℝ)) := by
        have h2 : 2 * Real.sqrt ((2 * (N : ℝ)) / (p₁ : ℝ)) = Real.sqrt (4 * ((2 * (N : ℝ)) / (p₁ : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [h2]
        apply Real.sqrt_le_sqrt
        have : (201 / 200 : ℝ) * (2 * (N : ℝ) + 2) ≤ 4 * (2 * (N : ℝ)) := by linarith
        calc (201 / 200 : ℝ) * (2 * (N : ℝ) + 2) / (p₁ : ℝ)
            ≤ 4 * (2 * (N : ℝ)) / (p₁ : ℝ) := div_le_div_of_nonneg_right this hp1_pos.le
          _ = 4 * (2 * (N : ℝ) / (p₁ : ℝ)) := by ring
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((2 * (N : ℝ)) / (p₁ : ℝ)) := Real.one_le_sqrt.mpr hrad_ge1
      dsimp [B₂_fn]; push_cast; linarith
    have hlogB := Real.log_le_log (by dsimp [B₂_fn]; positivity) hB2_le
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity), Real.log_div h2N_pos.ne' hp1_pos.ne'] at hlogB
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    rw [div_le_iff₀ hL_pos]
    have : ((1 - Real.log (p₁ : ℝ) / L) / 2 + 1 / 10 ^ 7) * L = (L - Real.log (p₁ : ℝ)) / 2 + L / 10 ^ 7 := by
      field_simp [hL_pos.ne']
    rw [this]; linarith [hL_big, hCM_pos]
  have hw_le_double : Real.log (2 * (N : ℝ)) * w_M3_sm N c p ≤
      ∑ p₁ ∈ P₁_set, (1 / (p₁ : ℝ)) *
        ∑ p₂ ∈ (Finset.Ioc y (max y (B₂_fn p₁))).filter Nat.Prime,
          (1 / (p₂ : ℝ)) * (1 / (1 - 1 / 10 ^ 7 - Real.log (p₁ : ℝ) / L - Real.log (p₂ : ℝ) / L)) := by
    rw [w_M3_sm, Finset.mul_sum]
    -- Map each nonzero (k, m) uniquely to (p₁, p₂)
    let S_pair := P₁_set.sigma (fun p₁ => (Finset.Ioc y (max y (B₂_fn p₁))).filter Nat.Prime)
    let g_term : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
      (1 / (x.1 : ℝ)) * ((1 / (x.2 : ℝ)) *
        (1 / (1 - 1 / 10 ^ 7 - Real.log (x.1 : ℝ) / L - Real.log (x.2 : ℝ) / L)))
    have hsig_eq : ∑ p₁ ∈ P₁_set, (1 / (p₁ : ℝ)) *
          ∑ p₂ ∈ (Finset.Ioc y (max y (B₂_fn p₁))).filter Nat.Prime,
            (1 / (p₂ : ℝ)) * (1 / (1 - 1 / 10 ^ 7 - Real.log (p₁ : ℝ) / L - Real.log (p₂ : ℝ) / L)) =
        ∑ x ∈ S_pair, g_term x := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
    rw [hsig_eq]
    let Dom := (Finset.range (ChenBridge.chen10_e3_K (2 * N)) ×ˢ Finset.Ioc 0 (2 * N)).filter
      (fun km => ChenBridge.chen10_e3_a (2 * N) km.1 km.2 = 1 ∧ M3_p3_lo N km.1 < (p + 2) / (sOf c * km.2))
    have hdom_eq : ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
          L * ∑ m ∈ Finset.Ioc 0 (2 * N),
            (if ChenBridge.chen10_e3_a (2 * N) k m = 1 ∧ M3_p3_lo N k < (p + 2) / (sOf c * m) then
              1 / ((m : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ))) else 0) =
        ∑ km ∈ Dom, L / ((km.2 : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * km.2 : ℕ) : ℝ))) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [hdom_eq]
    have hfac_exists : ∀ km ∈ Dom, ∃ p₁ p₂, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
        z_chen N ≤ p₁ ∧ p₁ ≤ y ∧ ChenBridge.chen10_e3_V y km.1 < p₂ ∧
        p₂ ≤ ChenBridge.chen10_e3_V y (km.1 + 1) ∧ km.2 = p₁ * p₂ := fun km hkm => by
      have ha := (Finset.mem_filter.mp hkm).2.1
      unfold ChenBridge.chen10_e3_a at ha
      split_ifs at ha with h
      · simpa only [show ChenBridge.chen10_z (2 * N) = z_chen N from by dsimp [ChenBridge.chen10_z, z_chen]; push_cast; rfl] using h
      · norm_num at ha
    let toPair : ℕ × ℕ → Σ _ : ℕ, ℕ := fun km =>
      if h : km ∈ Dom then ⟨(hfac_exists km h).choose, (hfac_exists km h).choose_spec.choose⟩ else ⟨0, 0⟩
    have hinj : Set.InjOn toPair (Dom : Set (ℕ × ℕ)) := by
      intro km₁ h₁ km₂ h₂ heq
      have h1 := (hfac_exists km₁ h₁).choose_spec.choose_spec
      have h2 := (hfac_exists km₂ h₂).choose_spec.choose_spec
      dsimp [toPair] at heq
      rw [dif_pos (Finset.mem_coe.mp h₁), dif_pos (Finset.mem_coe.mp h₂)] at heq
      have hp1_eq : (hfac_exists km₁ h₁).choose = (hfac_exists km₂ h₂).choose := congrArg Sigma.fst heq
      have hp2_eq : (hfac_exists km₁ h₁).choose_spec.choose = (hfac_exists km₂ h₂).choose_spec.choose := by
        have := Sigma.mk.inj_iff.mp heq; exact eq_of_heq this.2
      have hm_eq : km₁.2 = km₂.2 :=
        h1.2.2.2.2.2.2.trans ((congrArg₂ (· * ·) hp1_eq hp2_eq).trans h2.2.2.2.2.2.2.symm)
      have hk_eq : km₁.1 = km₂.1 := by
        have hVmono : Monotone (ChenBridge.chen10_e3_V y) := fun a b hab =>
          Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (Nat.cast_nonneg _))
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hVmono (show km₁.1 + 1 ≤ km₂.1 by omega); omega
        · have := hVmono (show km₂.1 + 1 ≤ km₁.1 by omega); omega
      exact Prod.ext hk_eq hm_eq
    have hmaps : ∀ km ∈ Dom, toPair km ∈ S_pair := fun km hkm => by
      dsimp [toPair]; rw [dif_pos hkm]
      set p₁ := (hfac_exists km hkm).choose
      set p₂ := (hfac_exists km hkm).choose_spec.choose
      have hspec := (hfac_exists km hkm).choose_spec.choose_spec
      rcases hspec with ⟨hp1_pr, hp2_pr, hp1_z, hp1_y, hp2_lo, hp2_hi, hm_eq⟩
      have hV0 : y ≤ ChenBridge.chen10_e3_V y km.1 := by
        dsimp [ChenBridge.chen10_e3_V]
        exact Nat.le_floor (by
          have : (1 : ℝ) ≤ (201 / 200 : ℝ) ^ km.1 := one_le_pow₀ (by norm_num)
          nlinarith [show (0 : ℝ) ≤ (y : ℝ) from Nat.cast_nonneg y])
      have hp2_gt_y : y < p₂ := hV0.trans_lt hp2_lo
      have hp2_le_B2 : p₂ ≤ B₂_fn p₁ := by
        have hlt_p3 := (Finset.mem_filter.mp hkm).2.2
        have hVlo : ChenBridge.chen10_e3_V y km.1 < (p + 2) / (sOf c * (p₁ * p₂)) := by
          rw [← hm_eq]; exact (le_max_right _ _).trans_lt hlt_p3
        have hpos_d : 0 < sOf c * (p₁ * p₂) := Nat.mul_pos hs_pos (Nat.mul_pos hp1_pr.pos hp2_pr.pos)
        have hmul_le : (ChenBridge.chen10_e3_V y km.1 + 1) * (sOf c * (p₁ * p₂)) ≤ p + 2 :=
          (Nat.le_div_iff_mul_le hpos_d).mp hVlo
        have hVk1 : (p₂ : ℝ) ≤ (201 / 200 : ℝ) * ((ChenBridge.chen10_e3_V y km.1 : ℝ) + 1) := by
          have h1 : (p₂ : ℝ) ≤ (y : ℝ) * (201 / 200 : ℝ) ^ (km.1 + 1) :=
            (by exact_mod_cast hp2_hi : (p₂ : ℝ) ≤ (ChenBridge.chen10_e3_V y (km.1 + 1) : ℝ)).trans
              (Nat.floor_le (by positivity))
          have h2 : (y : ℝ) * (201 / 200 : ℝ) ^ km.1 < (ChenBridge.chen10_e3_V y km.1 : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          rw [pow_succ] at h1; linarith
        have hp2_sq : (p₂ : ℝ) ^ 2 ≤ (201 / 200 : ℝ) * (2 * (N : ℝ) + 2) / (p₁ : ℝ) := by
          have hprod_r : ((ChenBridge.chen10_e3_V y km.1 : ℝ) + 1) * ((p₁ : ℝ) * (p₂ : ℝ)) ≤ 2 * (N : ℝ) + 2 := by
            have h1 : (ChenBridge.chen10_e3_V y km.1 + 1) * (p₁ * p₂) ≤ (ChenBridge.chen10_e3_V y km.1 + 1) * (sOf c * (p₁ * p₂)) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hs_pos)
            have h2 : p + 2 ≤ 2 * N + 2 := by omega
            exact_mod_cast (h1.trans (hmul_le.trans h2))
          rw [le_div_iff₀ (by exact_mod_cast hp1_pr.pos)]
          calc (p₂ : ℝ) ^ 2 * (p₁ : ℝ) = (p₂ : ℝ) * ((p₁ : ℝ) * (p₂ : ℝ)) := by ring
            _ ≤ ((201 / 200 : ℝ) * ((ChenBridge.chen10_e3_V y km.1 : ℝ) + 1)) * ((p₁ : ℝ) * (p₂ : ℝ)) := by gcongr
            _ = (201 / 200 : ℝ) * (((ChenBridge.chen10_e3_V y km.1 : ℝ) + 1) * ((p₁ : ℝ) * (p₂ : ℝ))) := by ring
            _ ≤ (201 / 200 : ℝ) * (2 * (N : ℝ) + 2) := by gcongr
        have hle_sqrt : (p₂ : ℝ) ≤ Real.sqrt ((201 / 200 : ℝ) * (2 * (N : ℝ) + 2) / (p₁ : ℝ)) :=
          (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hp2_sq
        have hfl := Nat.lt_floor_add_one (Real.sqrt ((201 / 200 : ℝ) * (2 * (N : ℝ) + 2) / (p₁ : ℝ)))
        have : (p₂ : ℝ) < (B₂_fn p₁ : ℝ) := by dsimp [B₂_fn]; push_cast; linarith
        exact_mod_cast this.le
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1_z, hp1_y⟩, hp1_pr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp2_gt_y, hp2_le_B2.trans (le_max_right _ _)⟩, hp2_pr⟩⟩
    have hpt_le : ∀ km ∈ Dom, L / ((km.2 : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * km.2 : ℕ) : ℝ))) ≤
        g_term (toPair km) := fun km hkm => by
      dsimp [toPair]; rw [dif_pos hkm]
      set p₁ := (hfac_exists km hkm).choose
      set p₂ := (hfac_exists km hkm).choose_spec.choose
      have hspec := (hfac_exists km hkm).choose_spec.choose_spec
      rcases hspec with ⟨hp1_pr, hp2_pr, hp1_z, hp1_y, hp2_lo, hp2_hi, hm_eq⟩
      change Nat.Prime p₁ at hp1_pr
      change Nat.Prime p₂ at hp2_pr
      change p₁ ≤ y at hp1_y
      change km.2 = p₁ * p₂ at hm_eq
      have hmem_s := hmaps km hkm
      dsimp [toPair] at hmem_s; rw [dif_pos hkm] at hmem_s
      have hp1_mem : p₁ ∈ P₁_set := (Finset.mem_sigma.mp hmem_s).1
      have hp2_le : p₂ ≤ max y (B₂_fn p₁) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem_s).2).1).2
      have hp1_pos' : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
      have hp2_pos' : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2_pr.pos
      have hs_pos' : (0 : ℝ) < (sOf c : ℝ) := by exact_mod_cast hs_pos
      have hB2_log_p := hB₂_log p₁ hp1_mem
      have hy_log : Real.log (y : ℝ) / L ≤ 1 / 3 := by
        have hy_r : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
          dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
        have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_r
        rw [Real.log_rpow h2N_pos] at hl
        exact (div_le_iff₀ hL_pos).mpr (by linarith)
      have hp1_log_le : Real.log (p₁ : ℝ) / L ≤ 1 / 3 :=
        (div_le_div_of_nonneg_right (Real.log_le_log hp1_pos' (by exact_mod_cast hp1_y)) hL_pos.le).trans hy_log
      have hp2_log_le : Real.log (p₂ : ℝ) / L ≤ (1 - Real.log (p₁ : ℝ) / L) / 2 + 1 / 10 ^ 7 := by
        rcases le_total y (B₂_fn p₁) with hle | hle
        · rw [max_eq_right hle] at hp2_le
          exact (div_le_div_of_nonneg_right (Real.log_le_log hp2_pos' (by exact_mod_cast hp2_le)) hL_pos.le).trans hB2_log_p
        · rw [max_eq_left hle] at hp2_le
          have := (div_le_div_of_nonneg_right (Real.log_le_log hp2_pos' (by exact_mod_cast hp2_le)) hL_pos.le).trans hy_log
          linarith
      have hden_pos : 0 < 1 - 1 / 10 ^ 7 - Real.log (p₁ : ℝ) / L - Real.log (p₂ : ℝ) / L := by linarith
      have hlog_ge : L * (1 - 1 / 10 ^ 7 - Real.log (p₁ : ℝ) / L - Real.log (p₂ : ℝ) / L) ≤
          Real.log ((p + 2 : ℝ) / ((sOf c * km.2 : ℕ) : ℝ)) := by
        have hrew : (p + 2 : ℝ) / ((sOf c * km.2 : ℕ) : ℝ) = ((p + 2 : ℝ) / (sOf c : ℝ)) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
          rw [hm_eq]; push_cast; field_simp [hs_pos'.ne', hp1_pos'.ne', hp2_pos'.ne']
        rw [hrew, Real.log_div (by positivity) (by positivity),
          Real.log_mul hp1_pos'.ne' hp2_pos'.ne']
        have h1 : L * (1 - 1 / 10 ^ 7 - Real.log (p₁ : ℝ) / L - Real.log (p₂ : ℝ) / L) =
            L * (1 - 1 / 10 ^ 7) - Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ) := by
          rw [mul_sub, mul_sub, mul_div_cancel₀ _ hL_pos.ne', mul_div_cancel₀ _ hL_pos.ne']
        rw [h1]; linarith [hp_log_lb]
      have hkm_cast : (km.2 : ℝ) = (p₁ : ℝ) * (p₂ : ℝ) := by rw [hm_eq]; push_cast; rfl
      rw [hkm_cast]; dsimp [g_term]
      have hlhs_eq : L / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * km.2 : ℕ) : ℝ))) =
          (1 / (p₁ : ℝ)) * ((1 / (p₂ : ℝ)) * (L / Real.log ((p + 2 : ℝ) / ((sOf c * km.2 : ℕ) : ℝ)))) := by
        field_simp [hp1_pos'.ne', hp2_pos'.ne']
      rw [hlhs_eq]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      rw [div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hL_pos hden_pos) hlog_ge) hden_pos, one_mul]
      exact hlog_ge
    have hg_nn : ∀ x ∈ S_pair, 0 ≤ g_term x := fun x hx => by
      have hp1_mem := (Finset.mem_sigma.mp hx).1
      have hp2_mem := (Finset.mem_sigma.mp hx).2
      have hp1_y : x.1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1_mem).1).2
      have hp1_pos : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp1_mem).2.pos
      have hp2_pos : (0 : ℝ) < (x.2 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp2_mem).2.pos
      have hp2_le : x.2 ≤ max y (B₂_fn x.1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2_mem).1).2
      have hy_log : Real.log (y : ℝ) / L ≤ 1 / 3 := by
        have hy_r : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
          dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
        have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_r
        rw [Real.log_rpow h2N_pos] at hl
        exact (div_le_iff₀ hL_pos).mpr (by linarith)
      have hp1_log : Real.log (x.1 : ℝ) / L ≤ 1 / 3 :=
        (div_le_div_of_nonneg_right (Real.log_le_log hp1_pos (by exact_mod_cast hp1_y)) hL_pos.le).trans hy_log
      have hp2_log : Real.log (x.2 : ℝ) / L ≤ (1 - Real.log (x.1 : ℝ) / L) / 2 + 1 / 10 ^ 7 := by
        rcases le_total y (B₂_fn x.1) with hle | hle
        · rw [max_eq_right hle] at hp2_le
          exact (div_le_div_of_nonneg_right (Real.log_le_log hp2_pos (by exact_mod_cast hp2_le)) hL_pos.le).trans (hB₂_log x.1 hp1_mem)
        · rw [max_eq_left hle] at hp2_le
          have := (div_le_div_of_nonneg_right (Real.log_le_log hp2_pos (by exact_mod_cast hp2_le)) hL_pos.le).trans hy_log
          linarith
      have hden_pos : 0 < 1 - 1 / 10 ^ 7 - Real.log (x.1 : ℝ) / L - Real.log (x.2 : ℝ) / L := by linarith
      dsimp [g_term]; positivity
    calc ∑ km ∈ Dom, L / ((km.2 : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * km.2 : ℕ) : ℝ)))
        ≤ ∑ km ∈ Dom, g_term (toPair km) := Finset.sum_le_sum hpt_le
      _ = ∑ x ∈ Dom.image toPair, g_term x := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ x ∈ S_pair, g_term x := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps) fun x hx _ => hg_nn x hx
  -- Now bound the inner sum over p₂ for each p₁ ∈ P₁_set
  have hinner_bd : ∀ p₁ ∈ P₁_set,
      (∑ p₂ ∈ (Finset.Ioc y (max y (B₂_fn p₁))).filter Nat.Prime,
        (1 / (p₂ : ℝ)) * (1 / (1 - 1 / 10 ^ 7 - Real.log (p₁ : ℝ) / L - Real.log (p₂ : ℝ) / L))) ≤
      (1 / (1 - 1 / 10 ^ 7 - Real.log (p₁ : ℝ) / L)) *
        Real.log ((1 + 12 / 10 ^ 7) * (2 - 3 * (Real.log (p₁ : ℝ) / L)) + 20 / 10 ^ 7) + 1 / 10 ^ 6 := fun p₁ hp₁ => by
    have hp1_z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).1
    have hp1_y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₁).2.pos
    set u : ℝ := Real.log (p₁ : ℝ) / L
    set c_u : ℝ := 1 - 1 / 10 ^ 7 - u
    have hu_lo : 1 / 8 ≤ u := by
      have hz_r : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (p₁ : ℝ) :=
        (Nat.le_ceil ((2 * (N : ℝ)) ^ (1 / 8 : ℝ))).trans (show (z_chen N : ℝ) ≤ (p₁ : ℝ) by exact_mod_cast hp1_z)
      have hl := Real.log_le_log (Real.rpow_pos_of_pos h2N_pos _) hz_r
      rw [Real.log_rpow h2N_pos] at hl
      exact (le_div_iff₀ hL_pos).mpr (by linarith)
    have hy_log_bounds : 1 / 3 - 1 / 10 ^ 7 ≤ Real.log (y : ℝ) / L ∧ Real.log (y : ℝ) / L ≤ 1 / 3 := by
      have hy_ub : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
      have hy_lb : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by
        have hfl := Nat.lt_floor_add_one (((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ))
        have hr1 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
          have := hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 3)); linarith
        have hfl' : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) < (y : ℝ) + 1 := by
          dsimp [y, ChenBridge.chen10_root]; push_cast at hfl ⊢; exact hfl
        linarith
      have hl1 := Real.log_le_log (by positivity) hy_lb
      have hl2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_ub
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at hl1
      rw [Real.log_rpow h2N_pos] at hl2
      have hlog_half : -1 ≤ Real.log (1 / 2 : ℝ) := by
        rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
      exact ⟨(le_div_iff₀ hL_pos).mpr (by linarith [hL_big, hCM_pos]), (div_le_iff₀ hL_pos).mpr (by linarith)⟩
    have hu_hi : u ≤ 1 / 3 :=
      (div_le_div_of_nonneg_right (Real.log_le_log hp1_pos (by exact_mod_cast hp1_y)) hL_pos.le).trans hy_log_bounds.2
    have hcu_pos : 1 / 2 ≤ c_u := by dsimp [c_u]; linarith
    by_cases hBy : B₂_fn p₁ ≤ y
    · rw [max_eq_left hBy, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty]
      have harg_ge1 : 1 ≤ (1 + 12 / 10 ^ 7 : ℝ) * (2 - 3 * u) + 20 / 10 ^ 7 := by nlinarith
      have hlog_nn := Real.log_nonneg harg_ge1
      positivity
    · push Not at hBy
      rw [max_eq_right hBy.le]
      let φ₂ : ℝ → ℝ := fun t => 1 / (c_u - Real.log t / L)
      let φ₂' : ℝ → ℝ := fun t => (1 / (t * L)) / (c_u - Real.log t / L) ^ 2
      have hB2_log_p := hB₂_log p₁ hp₁
      have hden_lb : ∀ t ∈ Set.Icc (y : ℝ) (B₂_fn p₁ : ℝ), 1 / 4 ≤ c_u - Real.log t / L := fun t ht => by
        have hy16_r : (16 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_ge16
        have ht_log : Real.log t / L ≤ (1 - u) / 2 + 1 / 10 ^ 7 :=
          (div_le_div_of_nonneg_right (Real.log_le_log (by linarith [ht.1]) ht.2) hL_pos.le).trans hB2_log_p
        dsimp [c_u]; linarith
      have hφ₂_deriv : ∀ t ∈ Set.Icc (y : ℝ) (B₂_fn p₁ : ℝ), HasDerivAt φ₂ (φ₂' t) t := fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1, show (16 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy_ge16]
        have hd_den : HasDerivAt (fun t : ℝ => c_u - Real.log t / L) (-(1 / (t * L))) t := by
          have hd_v : HasDerivAt (fun t : ℝ => Real.log t / L) (1 / (t * L)) t := by
            convert (Real.hasDerivAt_log ht_pos.ne').div_const L using 1; field_simp [ht_pos.ne', hL_pos.ne']
          simpa using hd_v.const_sub c_u
        have hne : c_u - Real.log t / L ≠ 0 := by linarith [hden_lb t ht]
        convert (hasDerivAt_const t (1 : ℝ)).div hd_den hne using 1
        dsimp [φ₂']; field_simp [hne]; ring
      have hφ₂'_cont : ContinuousOn φ₂' (Set.Icc (y : ℝ) (B₂_fn p₁ : ℝ)) := by
        refine (continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun t ht =>
          mul_ne_zero (show t ≠ 0 by linarith [ht.1, show (16 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy_ge16]) hL_pos.ne').div
          ((continuousOn_const.sub ((Real.continuousOn_log.mono fun t ht =>
            Set.mem_compl_singleton_iff.mpr (by linarith [ht.1, show (16 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy_ge16])).div_const L)).pow 2)
          fun t ht => pow_ne_zero 2 (show c_u - Real.log t / L ≠ 0 by linarith [hden_lb t ht])
      have habel := mertens_abel_upper_mono CM hCM_pos hCM y (B₂_fn p₁) hy_ge16 hBy.le φ₂ φ₂' hφ₂_deriv hφ₂'_cont
        (fun t ht => div_nonneg zero_le_one (by linarith [hden_lb t ht]))
        (Or.inl fun t ht => div_nonneg (div_nonneg zero_le_one (mul_nonneg (by linarith [ht.1]) hL_pos.le)) (sq_nonneg _))
      have hint_eq := inner_log_integral_eq L (y : ℝ) (B₂_fn p₁ : ℝ) c_u hL_pos
        (by exact_mod_cast (by omega : 1 < y)) (by exact_mod_cast hBy.le)
        (by linarith [hden_lb (B₂_fn p₁ : ℝ) ⟨by exact_mod_cast hBy.le, le_rfl⟩])
      have hrat_ub : ((Real.log (B₂_fn p₁ : ℝ) / L) / (c_u - Real.log (B₂_fn p₁ : ℝ) / L)) /
          ((Real.log (y : ℝ) / L) / (c_u - Real.log (y : ℝ) / L)) ≤
          (1 + 12 / 10 ^ 7 : ℝ) * (2 - 3 * u) + 20 / 10 ^ 7 := by
        have hvB_le : Real.log (B₂_fn p₁ : ℝ) / L ≤ (1 - u) / 2 + 1 / 10 ^ 7 := hB2_log_p
        have hvB_pos : 0 < Real.log (B₂_fn p₁ : ℝ) / L := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < B₂_fn p₁))) hL_pos
        have h1 : (Real.log (B₂_fn p₁ : ℝ) / L) / (c_u - Real.log (B₂_fn p₁ : ℝ) / L) ≤ 1 + 12 / 10 ^ 7 := by
          rw [div_le_iff₀ (by linarith [hden_lb (B₂_fn p₁ : ℝ) ⟨by exact_mod_cast hBy.le, le_rfl⟩])]
          dsimp [c_u]; nlinarith
        have hvy_pos : 0 < Real.log (y : ℝ) / L := by linarith [hy_log_bounds.1]
        have h2 : (c_u - Real.log (y : ℝ) / L) / (Real.log (y : ℝ) / L) ≤ (2 - 3 * u) + 10 / 10 ^ 7 := by
          rw [div_le_iff₀ hvy_pos]
          dsimp [c_u]; nlinarith [hy_log_bounds.1]
        have hrew : ((Real.log (B₂_fn p₁ : ℝ) / L) / (c_u - Real.log (B₂_fn p₁ : ℝ) / L)) /
            ((Real.log (y : ℝ) / L) / (c_u - Real.log (y : ℝ) / L)) =
            ((Real.log (B₂_fn p₁ : ℝ) / L) / (c_u - Real.log (B₂_fn p₁ : ℝ) / L)) *
              ((c_u - Real.log (y : ℝ) / L) / (Real.log (y : ℝ) / L)) := by
          rw [div_eq_mul_inv, inv_div]
        rw [hrew]
        have hprod := mul_le_mul h1 h2 (div_nonneg (by linarith [hden_lb (y : ℝ) ⟨le_rfl, by exact_mod_cast hBy.le⟩]) hvy_pos.le) (by norm_num)
        nlinarith
      have hint_ub : (∫ t in (y : ℝ)..(B₂_fn p₁ : ℝ), φ₂ t / (t * Real.log t)) ≤
          (1 / c_u) * Real.log ((1 + 12 / 10 ^ 7) * (2 - 3 * u) + 20 / 10 ^ 7) := by
        rw [hint_eq]
        have hvB_pos : 0 < Real.log (B₂_fn p₁ : ℝ) / L := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < B₂_fn p₁))) hL_pos
        have hvy_pos : 0 < Real.log (y : ℝ) / L := by linarith [hy_log_bounds.1]
        have hcB_pos : 0 < c_u - Real.log (B₂_fn p₁ : ℝ) / L := by linarith [hden_lb (B₂_fn p₁ : ℝ) ⟨by exact_mod_cast hBy.le, le_rfl⟩]
        have hcy_pos : 0 < c_u - Real.log (y : ℝ) / L := by linarith [hden_lb (y : ℝ) ⟨le_rfl, by exact_mod_cast hBy.le⟩]
        rw [← Real.log_div (div_pos hvB_pos hcB_pos).ne' (div_pos hvy_pos hcy_pos).ne']
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hrat_ub) (by positivity)
      have herr_ub : (2 * CM / Real.log (y : ℝ) + 1 / ((y : ℝ) * Real.log (y : ℝ))) *
          (φ₂ (B₂_fn p₁ : ℝ) + |φ₂ (B₂_fn p₁ : ℝ) - φ₂ (y : ℝ)|) ≤ 1 / 10 ^ 6 := by
        have hlogy_ge : L / 4 ≤ Real.log (y : ℝ) := by linarith [(le_div_iff₀ hL_pos).mp hy_log_bounds.1]
        have hφB : φ₂ (B₂_fn p₁ : ℝ) ≤ 4 := by
          dsimp [φ₂]; rw [div_le_iff₀ (by linarith [hden_lb (B₂_fn p₁ : ℝ) ⟨by exact_mod_cast hBy.le, le_rfl⟩])]
          linarith [hden_lb (B₂_fn p₁ : ℝ) ⟨by exact_mod_cast hBy.le, le_rfl⟩]
        have hφy : 0 ≤ φ₂ (y : ℝ) ∧ φ₂ (y : ℝ) ≤ 4 := by
          dsimp [φ₂]
          refine ⟨div_nonneg zero_le_one (by linarith [hden_lb (y : ℝ) ⟨le_rfl, by exact_mod_cast hBy.le⟩]), ?_⟩
          rw [div_le_iff₀ (by linarith [hden_lb (y : ℝ) ⟨le_rfl, by exact_mod_cast hBy.le⟩])]
          linarith [hden_lb (y : ℝ) ⟨le_rfl, by exact_mod_cast hBy.le⟩]
        have hφB_nn : 0 ≤ φ₂ (B₂_fn p₁ : ℝ) := div_nonneg zero_le_one (by linarith [hden_lb (B₂_fn p₁ : ℝ) ⟨by exact_mod_cast hBy.le, le_rfl⟩])
        have habs : |φ₂ (B₂_fn p₁ : ℝ) - φ₂ (y : ℝ)| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h1 : 2 * CM / Real.log (y : ℝ) + 1 / ((y : ℝ) * Real.log (y : ℝ)) ≤ 10 * (CM + 1) / L := by
          have h1a : 2 * CM / Real.log (y : ℝ) ≤ 8 * CM / L := by
            calc 2 * CM / Real.log (y : ℝ) ≤ 2 * CM / (L / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlogy_ge
              _ = 8 * CM / L := by ring
          have h1b : 1 / ((y : ℝ) * Real.log (y : ℝ)) ≤ 4 / L := by
            have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
            calc 1 / ((y : ℝ) * Real.log (y : ℝ)) ≤ 1 / (1 * (L / 4)) :=
                  one_div_le_one_div_of_le (by positivity) (mul_le_mul hy1 hlogy_ge (by positivity) (by positivity))
              _ = 4 / L := by ring
          have : (8 * CM + 4) / L ≤ 10 * (CM + 1) / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
          linarith [h1a, h1b, show 8 * CM / L + 4 / L = (8 * CM + 4) / L by ring]
        calc _ ≤ (10 * (CM + 1) / L) * 8 := mul_le_mul h1 (by linarith) (add_nonneg hφB_nn (abs_nonneg _)) (by positivity)
          _ = 80 * (CM + 1) / L := by ring
          _ ≤ 1 / 10 ^ 6 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith [hL_big]
      exact habel.trans (add_le_add hint_ub herr_ub)
  -- Now bound the outer sum over p₁ ∈ P₁_set by `I3_exact_integral_upper` + tiny error!
  have houter_sum : Real.log (2 * (N : ℝ)) * w_M3_sm N c p ≤
      (∑ p₁ ∈ P₁_set, (1 / (p₁ : ℝ)) *
        ((1 / (1 - Real.log (p₁ : ℝ) / L)) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / L)) + 1 / 10 ^ 5)) := by
    refine hw_le_double.trans (Finset.sum_le_sum fun p₁ hp₁ => ?_)
    refine mul_le_mul_of_nonneg_left ((hinner_bd p₁ hp₁).trans ?_) (by positivity)
    set u : ℝ := Real.log (p₁ : ℝ) / L
    have hp1_z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).1
    have hp1_y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have hu_lo : 1 / 8 ≤ u := by
      have hz_r : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (p₁ : ℝ) :=
        (Nat.le_ceil ((2 * (N : ℝ)) ^ (1 / 8 : ℝ))).trans (show (z_chen N : ℝ) ≤ (p₁ : ℝ) by exact_mod_cast hp1_z)
      have hl := Real.log_le_log (Real.rpow_pos_of_pos h2N_pos _) hz_r
      rw [Real.log_rpow h2N_pos] at hl; exact (le_div_iff₀ hL_pos).mpr (by linarith)
    have hu_hi : u ≤ 1 / 3 := by
      have hy_r : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
      have hl := Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp₁).2.pos) ((by exact_mod_cast hp1_y : (p₁ : ℝ) ≤ y).trans hy_r)
      rw [Real.log_rpow h2N_pos] at hl; exact (div_le_iff₀ hL_pos).mpr (by linarith)
    have h23u : 1 ≤ 2 - 3 * u ∧ 2 - 3 * u ≤ 13 / 8 := ⟨by linarith, by linarith⟩
    have hlog_add : Real.log ((1 + 12 / 10 ^ 7) * (2 - 3 * u) + 20 / 10 ^ 7) ≤ Real.log (2 - 3 * u) + 32 / 10 ^ 7 := by
      have h1 : (1 + 12 / 10 ^ 7 : ℝ) * (2 - 3 * u) + 20 / 10 ^ 7 ≤ (1 + 32 / 10 ^ 7) * (2 - 3 * u) := by nlinarith
      have h2 := Real.log_le_log (by nlinarith [h23u.1]) h1
      rw [Real.log_mul (by norm_num) (by linarith)] at h2
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 32 / 10 ^ 7)
      linarith
    have hinv_diff : 1 / (1 - 1 / 10 ^ 7 - u) - 1 / (1 - u) ≤ 4 / 10 ^ 7 := by
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
    have hlog_ub : Real.log (2 - 3 * u) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 - 3 * u); linarith
    have hlog_nn : 0 ≤ Real.log (2 - 3 * u) := Real.log_nonneg h23u.1
    have h1u_nn : 0 ≤ 1 / (1 - 1 / 10 ^ 7 - u) := div_nonneg zero_le_one (by linarith)
    have h1u : 1 / (1 - 1 / 10 ^ 7 - u) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hstep1 : 1 / (1 - 1 / 10 ^ 7 - u) * Real.log ((1 + 12 / 10 ^ 7) * (2 - 3 * u) + 20 / 10 ^ 7) ≤
        1 / (1 - 1 / 10 ^ 7 - u) * (Real.log (2 - 3 * u) + 32 / 10 ^ 7) :=
      mul_le_mul_of_nonneg_left hlog_add h1u_nn
    have hstep2 : (1 / (1 - 1 / 10 ^ 7 - u) - 1 / (1 - u)) * Real.log (2 - 3 * u) ≤ (4 / 10 ^ 7) * 1 :=
      mul_le_mul hinv_diff hlog_ub hlog_nn (by norm_num)
    have hstep3 : 1 / (1 - 1 / 10 ^ 7 - u) * (32 / 10 ^ 7) ≤ 2 * (32 / 10 ^ 7) :=
      mul_le_mul_of_nonneg_right h1u (by norm_num)
    linarith
  -- Apply `mertens_abel_upper_mono` to `p₁ ∈ (z_chen - 1, y]` with decreasing `φ₁(t) = log(2 - 3*log t/L) / (1 - log t/L)`
  have hz_sub_ge : 16 ≤ z_chen N - 1 := by
    have : (10 ^ 6 : ℝ) ≤ (z_chen N : ℝ) :=
      (hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 8))).trans (Nat.le_ceil _)
    have : 100 ≤ z_chen N := by exact_mod_cast (by linarith : (100 : ℝ) ≤ (z_chen N : ℝ))
    omega
  have hP1_eq : P₁_set = (Finset.Ioc (z_chen N - 1) y).filter Nat.Prime := by
    ext q; simp only [P₁_set, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, hpr⟩ <;> exact ⟨⟨by omega, h2⟩, hpr⟩
  rw [hP1_eq] at houter_sum
  have hsplit_sum : ∑ p₁ ∈ (Finset.Ioc (z_chen N - 1) y).filter Nat.Prime, (1 / (p₁ : ℝ)) *
        ((1 / (1 - Real.log (p₁ : ℝ) / L)) * Real.log (2 - 3 * (Real.log (p₁ : ℝ) / L)) + 1 / 10 ^ 5) =
      (∑ p₁ ∈ (Finset.Ioc (z_chen N - 1) y).filter Nat.Prime,
        (1 / (p₁ : ℝ)) * (Real.log (2 - 3 * (Real.log (p₁ : ℝ) / L)) / (1 - Real.log (p₁ : ℝ) / L))) +
      (1 / 10 ^ 5 : ℝ) * ∑ p₁ ∈ (Finset.Ioc (z_chen N - 1) y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ => by ring
  rw [hsplit_sum] at houter_sum
  have hrec_y : ∑ p₁ ∈ (Finset.Ioc (z_chen N - 1) y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ 2 := by
    have hCa := hCM ((z_chen N - 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 2 ≤ z_chen N - 1))
    have hCb := hCM (y : ℝ) (by exact_mod_cast (by omega : 2 ≤ y))
    rw [Nat.floor_natCast] at hCa hCb
    have hsum_eq : ∑ p₁ ∈ (Finset.Ioc (z_chen N - 1) y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) =
        primeReciprocalSum y - primeReciprocalSum (z_chen N - 1) := by
      unfold primeReciprocalSum primesUpTo
      have hsub : (Finset.range (z_chen N - 1 + 1)).filter Nat.Prime ⊆ (Finset.range (y + 1)).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.range_mono (by omega))
      have hsdiff : ((Finset.range (y + 1)).filter Nat.Prime) \ ((Finset.range (z_chen N - 1 + 1)).filter Nat.Prime) =
          (Finset.Ioc (z_chen N - 1) y).filter Nat.Prime := by
        ext q; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        by_cases hq : Nat.Prime q <;> simp [hq] <;> omega
      rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
    have hz_lb : L / 9 ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) := by
      have hz_r : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) := by
        have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
        have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
          have := hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 8)); linarith
        rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith
      have hl := Real.log_le_log (by positivity) hz_r
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at hl
      have hlog_half : -1 ≤ Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
      linarith [hL_big, hCM_pos]
    have hy_ub : Real.log (y : ℝ) ≤ L / 3 := by
      have hy_r : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
      have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_r
      rw [Real.log_rpow h2N_pos] at hl; linarith
    have hlog_ratio : Real.log (Real.log (y : ℝ)) - Real.log (Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤ 12 / 10 := by
      have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
      have hlogz_pos : 0 < Real.log ((z_chen N - 1 : ℕ) : ℝ) := by linarith
      rw [← Real.log_div hlogy_pos.ne' hlogz_pos.ne']
      have hdiv : Real.log (y : ℝ) / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hlogz_pos]; linarith
      have hlog3 : Real.log (3 : ℝ) ≤ 12 / 10 := by
        rw [log_three_eq_three_halves]
        linarith [log_three_halves_bounds.2, log_nine_eighths_bounds.1]
      exact (Real.log_le_log (div_pos hlogy_pos hlogz_pos) hdiv).trans hlog3
    have hC1 : CM / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [hL_big, hCM_pos]
    have hC2 : CM / Real.log (y : ℝ) ≤ CM / Real.log ((z_chen N - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hCM_pos.le (by linarith) (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) (by exact_mod_cast (by omega : z_chen N - 1 ≤ y)))
    rw [hsum_eq]; linarith [(abs_le.mp hCa).1, (abs_le.mp hCb).2, hlog_ratio, hC1, hC2]
  -- Apply `mertens_abel_upper_mono` to the outer sum
  let φ₁ : ℝ → ℝ := fun t => Real.log (2 - 3 * (Real.log t / L)) / (1 - Real.log t / L)
  let φ₁' : ℝ → ℝ := fun t =>
    ((-3 / (2 - 3 * (Real.log t / L)) * (1 - Real.log t / L) + Real.log (2 - 3 * (Real.log t / L))) /
      (1 - Real.log t / L) ^ 2) * (1 / (t * L))
  have hz1_log_lb : 1 / 8 - 1 / 10 ^ 7 ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) / L := by
    have hz_r : (1 - 1 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) := by
      have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
      have h2 : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
        hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 8))
      rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith
    have hl := Real.log_le_log (by positivity) hz_r
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at hl
    have hlog99 : -1 ≤ Real.log (1 - 1 / 1000000 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 - 1 / 1000000 : ℝ)⁻¹)
      rw [Real.log_inv] at this; norm_num at this; linarith
    exact (le_div_iff₀ hL_pos).mpr (by linarith [hL_big, hCM_pos])
  have hy_log_ub : Real.log (y : ℝ) / L ≤ 1 / 3 := by
    have hy_r : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
      dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
    have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_r
    rw [Real.log_rpow h2N_pos] at hl; exact (div_le_iff₀ hL_pos).mpr (by linarith)
  have hz16_r : (16 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) := by exact_mod_cast hz_sub_ge
  have hφ₁_range : ∀ t ∈ Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (y : ℝ),
      1 / 8 - 1 / 10 ^ 7 ≤ Real.log t / L ∧ Real.log t / L ≤ 1 / 3 := fun t ht =>
    ⟨hz1_log_lb.trans (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) ht.1) hL_pos.le),
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith [ht.1]) ht.2) hL_pos.le).trans hy_log_ub⟩
  have hφ₁_deriv : ∀ t ∈ Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (y : ℝ), HasDerivAt φ₁ (φ₁' t) t := fun t ht => by
    have htr := hφ₁_range t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have h23 : 0 < 2 - 3 * (Real.log t / L) := by linarith [htr.2]
    have h1u : 0 < 1 - Real.log t / L := by linarith [htr.2]
    have hd_u : HasDerivAt (fun t : ℝ => Real.log t / L) (1 / (t * L)) t := by
      convert (Real.hasDerivAt_log ht_pos.ne').div_const L using 1; field_simp [ht_pos.ne', hL_pos.ne']
    have hd_num : HasDerivAt (fun t : ℝ => Real.log (2 - 3 * (Real.log t / L)))
        ((-3 * (1 / (t * L))) / (2 - 3 * (Real.log t / L))) t := by
      have h1 : HasDerivAt (fun t : ℝ => 2 - 3 * (Real.log t / L)) (-3 * (1 / (t * L))) t := by
        convert (hd_u.const_mul 3).const_sub (2 : ℝ) using 1; ring
      exact h1.log h23.ne'
    have hd_den : HasDerivAt (fun t : ℝ => 1 - Real.log t / L) (-(1 / (t * L))) t := by
      simpa using hd_u.const_sub (1 : ℝ)
    convert hd_num.div hd_den h1u.ne' using 1
    dsimp [φ₁']; field_simp [h23.ne', h1u.ne']; ring
  have hφ₁'_cont : ContinuousOn φ₁' (Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (y : ℝ)) := by
    have hlogc : ContinuousOn (fun t : ℝ => Real.log t / L) (Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (y : ℝ)) :=
      (Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.mpr (by linarith [ht.1])).div_const L
    refine (((continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul hlogc))
        fun t ht => show 2 - 3 * (Real.log t / L) ≠ 0 by linarith [(hφ₁_range t ht).2]).mul (continuousOn_const.sub hlogc)).add
        ((continuousOn_const.sub (continuousOn_const.mul hlogc)).log fun t ht =>
          show 2 - 3 * (Real.log t / L) ≠ 0 by linarith [(hφ₁_range t ht).2])).div
        ((continuousOn_const.sub hlogc).pow 2)
        (fun t ht => pow_ne_zero 2 (show 1 - Real.log t / L ≠ 0 by linarith [(hφ₁_range t ht).2])) |>.mul
        (continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun t ht =>
          mul_ne_zero (show t ≠ 0 by linarith [ht.1]) hL_pos.ne')
  have hφ₁'_np : ∀ t ∈ Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (y : ℝ), φ₁' t ≤ 0 := fun t ht => by
    have htr := hφ₁_range t ht
    set u := Real.log t / L
    have hlog_le : Real.log (2 - 3 * u) ≤ (2 - 3 * u) - 1 := Real.log_le_sub_one_of_pos (by linarith [htr.2])
    have hnum_np : -3 / (2 - 3 * u) * (1 - u) + Real.log (2 - 3 * u) ≤ 0 := by
      have h1 : (2 - 3 * u) * Real.log (2 - 3 * u) ≤ (2 - 3 * u) * (1 - 3 * u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [htr.2])
      have h2 : -3 * (1 - u) + (2 - 3 * u) * (1 - 3 * u) ≤ 0 := by nlinarith [htr.1, htr.2]
      have h3 : (-3 / (2 - 3 * u) * (1 - u) + Real.log (2 - 3 * u)) * (2 - 3 * u) ≤ 0 := by
        have : (-3 / (2 - 3 * u) * (1 - u) + Real.log (2 - 3 * u)) * (2 - 3 * u) =
            -3 * (1 - u) + (2 - 3 * u) * Real.log (2 - 3 * u) := by field_simp [show 2 - 3 * u ≠ 0 by linarith [htr.2]]
        linarith
      exact nonpos_of_mul_nonpos_left h3 (by linarith [htr.2])
    dsimp [φ₁']
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum_np (sq_nonneg _))
      (div_nonneg zero_le_one (mul_nonneg (by linarith [ht.1]) hL_pos.le))
  have habel1 := mertens_abel_upper_mono CM hCM_pos hCM (z_chen N - 1) y hz_sub_ge (by omega)
    φ₁ φ₁' hφ₁_deriv hφ₁'_cont
    (fun t ht => div_nonneg (Real.log_nonneg (by linarith [(hφ₁_range t ht).2])) (by linarith [(hφ₁_range t ht).2]))
    (Or.inr hφ₁'_np)
  -- Change of variables `t ↦ log t / L` in `∫ φ₁(t) / (t * log t) dt`
  have hint_cov : (∫ t in ((z_chen N - 1 : ℕ) : ℝ)..(y : ℝ), φ₁ t / (t * Real.log t)) =
      ∫ u in (Real.log ((z_chen N - 1 : ℕ) : ℝ) / L)..(Real.log (y : ℝ) / L),
        Real.log (2 - 3 * u) / (u * (1 - u)) := by
    let g : ℝ → ℝ := fun t => Real.log t / L
    let g' : ℝ → ℝ := fun t => 1 / (t * L)
    let f_u : ℝ → ℝ := fun u => Real.log (2 - 3 * u) / (u * (1 - u))
    have hcov := intervalIntegral.integral_comp_mul_deriv' (a := ((z_chen N - 1 : ℕ) : ℝ)) (b := (y : ℝ))
      (f := g) (f' := g') (g := f_u)
      (fun t ht => by
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : z_chen N - 1 ≤ y))] at ht
        have ht_ne : t ≠ 0 := by linarith [ht.1]
        convert (Real.hasDerivAt_log ht_ne).div_const L using 1
        dsimp [g']; field_simp [hL_pos.ne', ht_ne])
      (by
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : z_chen N - 1 ≤ y))]
        exact continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun t ht =>
          mul_ne_zero (show t ≠ 0 by linarith [ht.1]) hL_pos.ne')
      (by
        have hsub : g '' Set.uIcc ((z_chen N - 1 : ℕ) : ℝ) (y : ℝ) ⊆ Set.Icc (1 / 8 - 1 / 10 ^ 7 : ℝ) (1 / 3) := by
          rintro u ⟨t, ht, rfl⟩
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : z_chen N - 1 ≤ y))] at ht
          exact hφ₁_range t ht
        refine ((ContinuousOn.log (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          fun u hu => show 2 - 3 * u ≠ 0 by linarith [hu.2]).div
          (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
          fun u hu => mul_ne_zero (show u ≠ 0 by linarith [hu.1]) (show 1 - u ≠ 0 by linarith [hu.2])).mono hsub)
    rw [← hcov]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : z_chen N - 1 ≤ y))] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    dsimp [φ₁, f_u, g, g']
    field_simp [ht_pos.ne', hlt_pos.ne', hL_pos.ne']
  have hint_le_I3 : (∫ u in (Real.log ((z_chen N - 1 : ℕ) : ℝ) / L)..(Real.log (y : ℝ) / L),
        Real.log (2 - 3 * u) / (u * (1 - u))) ≤ 36311 / 100000 + 1 / 10 ^ 6 := by
    let f_u : ℝ → ℝ := fun u => Real.log (2 - 3 * u) / (u * (1 - u))
    have hcont : ContinuousOn f_u (Set.Icc (1 / 8 - 1 / 10 ^ 7 : ℝ) (1 / 3)) :=
      (ContinuousOn.log (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun u hu => show 2 - 3 * u ≠ 0 by linarith [hu.2]).div
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
        fun u hu => mul_ne_zero (show u ≠ 0 by linarith [hu.1]) (show 1 - u ≠ 0 by linarith [hu.2])
    have hf_nn : ∀ u ∈ Set.Icc (1 / 8 - 1 / 10 ^ 7 : ℝ) (1 / 3), 0 ≤ f_u u := fun u hu =>
      div_nonneg (Real.log_nonneg (by linarith [hu.2])) (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2]))
    have hf_ub : ∀ u ∈ Set.Icc (1 / 8 - 1 / 10 ^ 7 : ℝ) (1 / 8), f_u u ≤ 10 := fun u hu => by
      have hlog1 : Real.log (2 - 3 * u) ≤ 1 := (Real.log_le_sub_one_of_pos (by linarith [hu.2])).trans (by linarith [hu.1])
      have hden : 1 / 10 ≤ u * (1 - u) := by nlinarith [hu.1, hu.2]
      dsimp [f_u]; rw [div_le_iff₀ (by linarith)]; linarith
    have hsub1 : (∫ u in (Real.log ((z_chen N - 1 : ℕ) : ℝ) / L)..(Real.log (y : ℝ) / L), f_u u) ≤
        ∫ u in (1 / 8 - 1 / 10 ^ 7 : ℝ)..(1 / 3 : ℝ), f_u u := by
      have ha_le : (1 / 8 - 1 / 10 ^ 7 : ℝ) ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) / L := hz1_log_lb
      have hab : Real.log ((z_chen N - 1 : ℕ) : ℝ) / L ≤ Real.log (y : ℝ) / L :=
        div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1))
          (by exact_mod_cast (by omega : z_chen N - 1 ≤ y))) hL_pos.le
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont.mono (fun u hu => by rw [Set.uIcc_of_le ha_le] at hu; exact ⟨hu.1, hu.2.trans (hab.trans hy_log_ub)⟩)).intervalIntegrable
        (hcont.mono (fun u hu => by rw [Set.uIcc_of_le hab] at hu; exact ⟨ha_le.trans hu.1, hu.2.trans hy_log_ub⟩)).intervalIntegrable
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont.mono (fun u hu => by rw [Set.uIcc_of_le (ha_le.trans hab)] at hu; exact ⟨hu.1, hu.2.trans hy_log_ub⟩)).intervalIntegrable
        (hcont.mono (fun u hu => by rw [Set.uIcc_of_le hy_log_ub] at hu; exact ⟨(ha_le.trans hab).trans hu.1, hu.2⟩)).intervalIntegrable
      have hnn1 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) ha_le fun u hu => hf_nn u ⟨hu.1, hu.2.trans (hab.trans hy_log_ub)⟩
      have hnn2 := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hy_log_ub fun u hu => hf_nn u ⟨(ha_le.trans hab).trans hu.1, hu.2⟩
      linarith
    have hsplit_e : (∫ u in (1 / 8 - 1 / 10 ^ 7 : ℝ)..(1 / 3 : ℝ), f_u u) =
        (∫ u in (1 / 8 - 1 / 10 ^ 7 : ℝ)..(1 / 8 : ℝ), f_u u) +
        (∫ u in (1 / 8 : ℝ)..(1 / 3 : ℝ), f_u u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.mono (fun u hu => by rw [Set.uIcc_of_le (by norm_num)] at hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
        (hcont.mono (fun u hu => by rw [Set.uIcc_of_le (by norm_num)] at hu; exact ⟨by linarith [hu.1], hu.2⟩)).intervalIntegrable).symm
    have htiny : (∫ u in (1 / 8 - 1 / 10 ^ 7 : ℝ)..(1 / 8 : ℝ), f_u u) ≤ 1 / 10 ^ 6 := by
      have h1 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (1 / 8 - 1 / 10 ^ 7 : ℝ) ≤ 1 / 8)
        (hcont.mono (fun u hu => by rw [Set.uIcc_of_le (by norm_num)] at hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
        intervalIntegrable_const hf_ub
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    linarith [hsub1, hsplit_e, htiny, I3_exact_integral_upper]
  have herr1_ub : (2 * CM / Real.log ((z_chen N - 1 : ℕ) : ℝ) +
        1 / (((z_chen N - 1 : ℕ) : ℝ) * Real.log ((z_chen N - 1 : ℕ) : ℝ))) *
      (φ₁ (y : ℝ) + |φ₁ (y : ℝ) - φ₁ ((z_chen N - 1 : ℕ) : ℝ)|) ≤ 1 / 10 ^ 6 := by
    have hlogz_ge : L / 9 ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) := by
      linarith [(le_div_iff₀ hL_pos).mp hz1_log_lb]
    have hφ_bd : ∀ t ∈ Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (y : ℝ), 0 ≤ φ₁ t ∧ φ₁ t ≤ 2 := fun t ht => by
      have htr := hφ₁_range t ht
      refine ⟨div_nonneg (Real.log_nonneg (by linarith [htr.2])) (by linarith [htr.2]), ?_⟩
      rw [div_le_iff₀ (by linarith [htr.2])]
      have := Real.log_le_sub_one_of_pos (by linarith [htr.2] : 0 < 2 - 3 * (Real.log t / L))
      linarith [htr.1, htr.2]
    have hφy := hφ_bd (y : ℝ) ⟨by exact_mod_cast (by omega : z_chen N - 1 ≤ y), le_rfl⟩
    have hφz := hφ_bd ((z_chen N - 1 : ℕ) : ℝ) ⟨le_rfl, by exact_mod_cast (by omega : z_chen N - 1 ≤ y)⟩
    have habs : |φ₁ (y : ℝ) - φ₁ ((z_chen N - 1 : ℕ) : ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : 2 * CM / Real.log ((z_chen N - 1 : ℕ) : ℝ) +
        1 / (((z_chen N - 1 : ℕ) : ℝ) * Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤ 20 * (CM + 1) / L := by
      have h1a : 2 * CM / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ 18 * CM / L := by
        calc _ ≤ 2 * CM / (L / 9) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlogz_ge
          _ = 18 * CM / L := by ring
      have h1b : 1 / (((z_chen N - 1 : ℕ) : ℝ) * Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤ 9 / L := by
        have h1z : (1 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ z_chen N - 1)
        calc _ ≤ 1 / (1 * (L / 9)) := one_div_le_one_div_of_le (by positivity) (mul_le_mul h1z hlogz_ge (by positivity) (by positivity))
          _ = 9 / L := by ring
      have : (18 * CM + 9) / L ≤ 20 * (CM + 1) / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
      linarith [h1a, h1b, show 18 * CM / L + 9 / L = (18 * CM + 9) / L by ring]
    calc _ ≤ (20 * (CM + 1) / L) * 4 := mul_le_mul h1 (by linarith) (add_nonneg hφy.1 (abs_nonneg _)) (by positivity)
      _ = 80 * (CM + 1) / L := by ring
      _ ≤ 1 / 10 ^ 6 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith [hL_big]
  linarith [houter_sum, habel1, hint_cov, hint_le_I3, herr1_ub, hrec_y]

set_option maxHeartbeats 800000 in
lemma w_tail_sm_sharp_upper :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ p ∈ hiI N,
      Real.log (2 * (N : ℝ)) * w_tail_sm N c p ≤ 45 / 10000 := by
  obtain ⟨CM, hCM_pos, hCM⟩ := mertensSecond
  have hlog_big : ∀ᶠ N : ℕ in atTop,
      (10 ^ 8 : ℝ) * (CM + 1) ≤ Real.log (2 * (N : ℝ)) ∧
      (10 ^ 6 : ℝ) * Real.log (Real.log (2 * (N : ℝ))) ≤ Real.log (2 * (N : ℝ)) := by
    have h1 := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 ^ 8 : ℝ) * (CM + 1)))
    have h2 : ∀ᶠ N : ℕ in atTop, (10 ^ 6 : ℝ) * Real.log (Real.log (2 * (N : ℝ))) ≤ Real.log (2 * (N : ℝ)) := by
      have ht := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (10 ^ 13 : ℝ))
      filter_upwards [ht, eventually_ge_atTop 10] with N hN hN10
      have hL : (10 ^ 13 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        hN.trans (Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]))
      have hsq : Real.log (Real.log (2 * (N : ℝ))) ≤ 2 * Real.sqrt (Real.log (2 * (N : ℝ))) := by
        have hpos : 0 < Real.sqrt (Real.log (2 * (N : ℝ))) := Real.sqrt_pos.mpr (by linarith)
        have h := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_sqrt (by linarith)] at h; linarith
      have hrt : (2 * (10 ^ 6 : ℝ)) ≤ Real.sqrt (Real.log (2 * (N : ℝ))) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith [Real.sq_sqrt (show 0 ≤ Real.log (2 * (N : ℝ)) by linarith)]
    filter_upwards [h1, h2, eventually_ge_atTop 10] with N h1N h2N hN10
    exact ⟨h1N.trans (Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N])), h2N⟩
  filter_upwards [hlog_big, DM3_wM3_bounds_ev, hiI_bounds_ev,
      rpow_ev_ge_2c (10 ^ 6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 24),
      eventually_ge_atTop 1000] with N ⟨hL_big, hLL_big⟩ hDM3 ⟨_, hNcut2N, _⟩ hrp6 hN1000 c hc p hp
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  set L : ℝ := Real.log (2 * (N : ℝ))
  have hL_pos : 0 < L := by linarith [hCM_pos]
  have hs_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with h0; split_ifs <;> simp
  have hs_pos : 0 < sOf c := by rcases hs_cases with h | h <;> omega
  have hs_le3 : (sOf c : ℝ) ≤ 3 := by rcases hs_cases with h | h <;> rw [h] <;> norm_num
  set Pcut : ℕ := ChenBridge.P_cut_chen N
  set y : ℕ := ChenBridge.chen10_root (2 * N)
  have hp_hi := Finset.mem_Ioc.mp hp
  have hp_log_lb : L * (1 - 1 / 50000) ≤ Real.log ((p + 2 : ℝ) / (sOf c : ℝ)) := by
    have hL40 : L ≤ 40 * (2 * (N : ℝ)) ^ (1 / 40 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2N_pos (1 / 40 : ℝ))
      rw [Real.log_rpow h2N_pos] at this; linarith
    have hp40 := pow_le_pow_left₀ hL_pos.le hL40 10
    rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le,
      show (1 / 40 : ℝ) * (10 : ℕ) = 1 / 4 by norm_num] at hp40
    have h40_10 : (40 : ℝ) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
      have h16' : (10 ^ 6 : ℝ) ^ 6 ≤ ((2 * (N : ℝ)) ^ (1 / 24 : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hrp6 6
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le,
        show (1 / 24 : ℝ) * (6 : ℕ) = 1 / 4 by norm_num] at h16'
      linarith [show (40 : ℝ) ^ 10 ≤ (10 ^ 6 : ℝ) ^ 6 by norm_num]
    have hL10 : 2 * L ^ 10 ≤ 2 * (N : ℝ) := by
      have h2_le : 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) := by
        have h4 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
          have := hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 2)); linarith
        calc 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
          _ = 2 * (N : ℝ) := by rw [← Real.rpow_add h2N_pos]; norm_num
      have hL10' : L ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := calc
        L ^ 10 ≤ 40 ^ 10 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := hp40
        _ ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      linarith
    have h1 : (2 * (N : ℝ)) / (2 * L ^ 10) ≤ (p + 2 : ℝ) := by
      have hNcut_le : (N_cut N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_hi.1.le
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) / L ^ 10)
      change (2 * (N : ℝ)) / L ^ 10 < (N_cut N : ℝ) + 1 at hfl
      have hge1 : (1 : ℝ) ≤ (2 * (N : ℝ)) / (2 * L ^ 10) := (one_le_div (by positivity)).mpr hL10
      have : (2 * (N : ℝ)) / L ^ 10 = 2 * ((2 * (N : ℝ)) / (2 * L ^ 10)) := by field_simp [hL_pos.ne']
      linarith
    have hdiv_ge : (2 * (N : ℝ)) / (6 * L ^ 10) ≤ (p + 2 : ℝ) / (sOf c : ℝ) :=
      (show (2 * (N : ℝ)) / (6 * L ^ 10) = ((2 * (N : ℝ)) / (2 * L ^ 10)) / 3 by ring) ▸
        div_le_div₀ (by positivity) h1 (by exact_mod_cast hs_pos) hs_le3
    have hlog_ge := Real.log_le_log (by positivity) hdiv_ge
    have hlog_den : Real.log (6 * L ^ 10) = Real.log 6 + 10 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [Real.log_div h2N_pos.ne' (by positivity), hlog_den] at hlog_ge
    have hlog6 : Real.log (6 : ℝ) ≤ 2 := by
      have h6 : (6 : ℝ) = 2 * 3 := by norm_num
      rw [h6, Real.log_mul (by norm_num) (by norm_num), log_two_eq_three_halves, log_three_eq_three_halves]
      linarith [log_three_halves_bounds.2, log_nine_eighths_bounds.1]
    linarith [hL_big, hLL_big, hCM_pos]
  -- Upper bound on `∑_{m ∈ tail_m_set N} 1/m`
  have hz_sub_ge : 16 ≤ z_chen N - 1 := by
    have : (10 ^ 6 : ℝ) ≤ (z_chen N : ℝ) :=
      (hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 8))).trans (Nat.le_ceil _)
    have : 100 ≤ z_chen N := by exact_mod_cast (by linarith : (100 : ℝ) ≤ (z_chen N : ℝ))
    omega
  have hPcut_ge : 16 ≤ Pcut := by
    have := hDM3.2.2.2.2.1
    rw [show ChenBridge.chen10_z (2 * N) = z_chen N from by dsimp [ChenBridge.chen10_z, z_chen]; push_cast; rfl] at this
    omega
  have hPcut_lt_y : Pcut < y := hDM3.2.2.2.2.2.1
  have hm_sum : ∑ m ∈ tail_m_set N, (1 : ℝ) / (m : ℝ) ≤ 197 / 100000 := by
    have hCa := hCM (Pcut : ℝ) (by exact_mod_cast (by omega : 2 ≤ Pcut))
    have hCb := hCM (y : ℝ) (by exact_mod_cast (by omega : 2 ≤ y))
    rw [Nat.floor_natCast] at hCa hCb
    have hsum_eq : ∑ m ∈ tail_m_set N, (1 : ℝ) / (m : ℝ) = primeReciprocalSum y - primeReciprocalSum Pcut := by
      unfold tail_m_set primeReciprocalSum primesUpTo
      have hsub : (Finset.range (Pcut + 1)).filter Nat.Prime ⊆ (Finset.range (y + 1)).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.range_mono (by omega))
      have hsdiff : ((Finset.range (y + 1)).filter Nat.Prime) \ ((Finset.range (Pcut + 1)).filter Nat.Prime) =
          (Finset.Ioc Pcut y).filter Nat.Prime := by
        ext q; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        by_cases hq : Nat.Prime q <;> simp [hq] <;> omega
      rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
    have hPcut_lb : (33268 / 100000 : ℝ) * L - 1 ≤ Real.log (Pcut : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
        have := hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 33268 / 100000)); linarith
      have hhalf : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ (Pcut : ℝ) := by
        dsimp [Pcut, ChenBridge.P_cut_chen]; linarith
      have hl := Real.log_le_log (by positivity) hhalf
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at hl
      have hlog_half : -1 ≤ Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
      linarith
    have hy_ub : Real.log (y : ℝ) ≤ (1 / 3 : ℝ) * L := by
      have hy_r : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
      have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_r
      rw [Real.log_rpow h2N_pos] at hl; linarith
    have hlogP_pos : (1 / 4 : ℝ) * L ≤ Real.log (Pcut : ℝ) := by linarith [hL_big, hCM_pos]
    have hrat : Real.log (y : ℝ) / Real.log (Pcut : ℝ) ≤ 1 + 1966 / 1000000 := by
      rw [div_le_iff₀ (by linarith)]; linarith [hL_big, hCM_pos]
    have hlog_rat : Real.log (Real.log (y : ℝ)) - Real.log (Real.log (Pcut : ℝ)) ≤ 1966 / 1000000 := by
      have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
      rw [← Real.log_div hlogy_pos.ne' (by linarith)]
      exact (Real.log_le_log (div_pos hlogy_pos (by linarith)) hrat).trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    have hC1 : CM / Real.log (Pcut : ℝ) ≤ 1 / 1000000 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [hL_big, hCM_pos]
    have hC2 : CM / Real.log (y : ℝ) ≤ CM / Real.log (Pcut : ℝ) :=
      div_le_div_of_nonneg_left hCM_pos.le (by linarith) (Real.log_le_log (by exact_mod_cast (by omega : 0 < Pcut)) (by exact_mod_cast hPcut_lt_y.le))
    rw [hsum_eq]; linarith [(abs_le.mp hCa).1, (abs_le.mp hCb).2, hlog_rat, hC1, hC2]
  -- For every m ∈ tail_m_set N, bound the inner sum over p₂ ≤ B_tail
  let B_tail : ℕ := Nat.floor (Real.sqrt ((2 * (N : ℝ) + 2) / (Pcut : ℝ))) + 1
  have hBtail_log : Real.log (B_tail : ℝ) / L ≤ (1 - 33268 / 100000 : ℝ) / 2 + 1 / 50000 := by
    have hPcut_lb : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ (Pcut : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
        have := hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 33268 / 100000)); linarith
      dsimp [Pcut, ChenBridge.P_cut_chen]; linarith
    have hrad : (2 * (N : ℝ) + 2) / (Pcut : ℝ) ≤ 4 * (2 * (N : ℝ)) ^ (1 - 33268 / 100000 : ℝ) := by
      have h2N2 : 2 * (N : ℝ) + 2 ≤ 2 * (2 * (N : ℝ)) := by
        have : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
        linarith
      calc (2 * (N : ℝ) + 2) / (Pcut : ℝ)
          ≤ (2 * (2 * (N : ℝ))) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ)) :=
            div_le_div₀ (by positivity) h2N2 (by positivity) hPcut_lb
        _ = 4 * ((2 * (N : ℝ)) ^ (1 : ℝ) / (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * (2 * (N : ℝ)) ^ (1 - 33268 / 100000 : ℝ) := by rw [← Real.rpow_sub h2N_pos]
    have hB_le : (B_tail : ℝ) ≤ 4 * (2 * (N : ℝ)) ^ ((1 - 33268 / 100000 : ℝ) / 2) := by
      have hfl : (Nat.floor (Real.sqrt ((2 * (N : ℝ) + 2) / (Pcut : ℝ))) : ℝ) ≤
          Real.sqrt ((2 * (N : ℝ) + 2) / (Pcut : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
      have hsq : Real.sqrt ((2 * (N : ℝ) + 2) / (Pcut : ℝ)) ≤ 2 * (2 * (N : ℝ)) ^ ((1 - 33268 / 100000 : ℝ) / 2) := by
        calc _ ≤ Real.sqrt (4 * (2 * (N : ℝ)) ^ (1 - 33268 / 100000 : ℝ)) := Real.sqrt_le_sqrt hrad
          _ = 2 * Real.sqrt ((2 * (N : ℝ)) ^ (1 - 33268 / 100000 : ℝ)) := by rw [Real.sqrt_mul (by norm_num)]; norm_num
          _ = 2 * (2 * (N : ℝ)) ^ ((1 - 33268 / 100000 : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2N_pos.le]; congr 2; ring
      have h1_le : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ ((1 - 33268 / 100000 : ℝ) / 2) := Real.one_le_rpow h2N1 (by norm_num)
      dsimp [B_tail]; push_cast; linarith
    have hl := Real.log_le_log (by dsimp [B_tail]; positivity) hB_le
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at hl
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    rw [div_le_iff₀ hL_pos]
    have : ((1 - 33268 / 100000 : ℝ) / 2 + 1 / 50000) * L = (1 - 33268 / 100000 : ℝ) / 2 * L + L / 50000 := by ring
    rw [this]; linarith [hL_big, hCM_pos]
  have hinner_tail : ∑ p₂ ∈ (Finset.Ioc (z_chen N - 1) (max (z_chen N - 1) B_tail)).filter Nat.Prime,
        (1 / (p₂ : ℝ)) * (1 / (1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L)) ≤ 228 / 100 := by
    by_cases hBz : B_tail ≤ z_chen N - 1
    · rw [max_eq_left hBz, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty]; norm_num
    · push Not at hBz
      rw [max_eq_right hBz.le]
      set c_t : ℝ := 1 - 1 / 50000 - 1 / 3
      let φₜ : ℝ → ℝ := fun t => 1 / (c_t - Real.log t / L)
      let φₜ' : ℝ → ℝ := fun t => (1 / (t * L)) / (c_t - Real.log t / L) ^ 2
      have hden_lb : ∀ t ∈ Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (B_tail : ℝ), 1 / 4 ≤ c_t - Real.log t / L := fun t ht => by
        have hz16_r : (16 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) := by exact_mod_cast hz_sub_ge
        have ht_log : Real.log t / L ≤ (1 - 33268 / 100000 : ℝ) / 2 + 1 / 50000 :=
          (div_le_div_of_nonneg_right (Real.log_le_log (by linarith [ht.1]) ht.2) hL_pos.le).trans hBtail_log
        dsimp [c_t]; linarith
      have hφ_deriv : ∀ t ∈ Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (B_tail : ℝ), HasDerivAt φₜ (φₜ' t) t := fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1, show (16 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) by exact_mod_cast hz_sub_ge]
        have hd_den : HasDerivAt (fun t : ℝ => c_t - Real.log t / L) (-(1 / (t * L))) t := by
          have hd_v : HasDerivAt (fun t : ℝ => Real.log t / L) (1 / (t * L)) t := by
            convert (Real.hasDerivAt_log ht_pos.ne').div_const L using 1; field_simp [ht_pos.ne', hL_pos.ne']
          simpa using hd_v.const_sub c_t
        have hne : c_t - Real.log t / L ≠ 0 := by linarith [hden_lb t ht]
        convert (hasDerivAt_const t (1 : ℝ)).div hd_den hne using 1
        dsimp [φₜ']; field_simp [hne]; ring
      have hφ'_cont : ContinuousOn φₜ' (Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (B_tail : ℝ)) := by
        refine (continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun t ht =>
          mul_ne_zero (show t ≠ 0 by linarith [ht.1, show (16 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) by exact_mod_cast hz_sub_ge]) hL_pos.ne').div
          ((continuousOn_const.sub ((Real.continuousOn_log.mono fun t ht =>
            Set.mem_compl_singleton_iff.mpr (by linarith [ht.1, show (16 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) by exact_mod_cast hz_sub_ge])).div_const L)).pow 2)
          fun t ht => pow_ne_zero 2 (show c_t - Real.log t / L ≠ 0 by linarith [hden_lb t ht])
      have habel := mertens_abel_upper_mono CM hCM_pos hCM (z_chen N - 1) B_tail hz_sub_ge hBz.le φₜ φₜ' hφ_deriv hφ'_cont
        (fun t ht => div_nonneg zero_le_one (by linarith [hden_lb t ht]))
        (Or.inl fun t ht => div_nonneg (div_nonneg zero_le_one (mul_nonneg (by linarith [ht.1]) hL_pos.le)) (sq_nonneg _))
      have hint_eq := inner_log_integral_eq L ((z_chen N - 1 : ℕ) : ℝ) (B_tail : ℝ) c_t hL_pos
        (by exact_mod_cast (by omega : 1 < z_chen N - 1)) (by exact_mod_cast hBz.le)
        (by linarith [hden_lb (B_tail : ℝ) ⟨by exact_mod_cast hBz.le, le_rfl⟩])
      have hz1_log_lb : 1 / 8 - 1 / 100000 ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) / L := by
        have hz_r : (1 - 1 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) := by
          have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
          have h2 : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
            hrp6.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 24 : ℝ) ≤ 1 / 8))
          rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith
        have hl := Real.log_le_log (by positivity) hz_r
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at hl
        have hlog99 : -1 ≤ Real.log (1 - 1 / 1000000 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 - 1 / 1000000 : ℝ)⁻¹)
          rw [Real.log_inv] at this; norm_num at this; linarith
        exact (le_div_iff₀ hL_pos).mpr (by linarith [hL_big, hCM_pos])
      have hint_ub : (∫ t in ((z_chen N - 1 : ℕ) : ℝ)..(B_tail : ℝ), φₜ t / (t * Real.log t)) ≤ 227 / 100 := by
        rw [hint_eq]
        have hvB_pos : 0 < Real.log (B_tail : ℝ) / L := div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < B_tail))) hL_pos
        have hvz_pos : 0 < Real.log ((z_chen N - 1 : ℕ) : ℝ) / L := by linarith
        have hcB_pos : 0 < c_t - Real.log (B_tail : ℝ) / L := by linarith [hden_lb (B_tail : ℝ) ⟨by exact_mod_cast hBz.le, le_rfl⟩]
        have hcz_pos : 0 < c_t - Real.log ((z_chen N - 1 : ℕ) : ℝ) / L := by linarith [hden_lb ((z_chen N - 1 : ℕ) : ℝ) ⟨le_rfl, by exact_mod_cast hBz.le⟩]
        rw [← Real.log_div (div_pos hvB_pos hcB_pos).ne' (div_pos hvz_pos hcz_pos).ne']
        have hrat : ((Real.log (B_tail : ℝ) / L) / (c_t - Real.log (B_tail : ℝ) / L)) /
            ((Real.log ((z_chen N - 1 : ℕ) : ℝ) / L) / (c_t - Real.log ((z_chen N - 1 : ℕ) : ℝ) / L)) ≤ 9 / 2 := by
          have h1 : (Real.log (B_tail : ℝ) / L) / (c_t - Real.log (B_tail : ℝ) / L) ≤ 1003 / 1000 := by
            rw [div_le_iff₀ hcB_pos]; dsimp [c_t]; nlinarith [hBtail_log]
          have h2 : (c_t - Real.log ((z_chen N - 1 : ℕ) : ℝ) / L) / (Real.log ((z_chen N - 1 : ℕ) : ℝ) / L) ≤ 44 / 10 := by
            rw [div_le_iff₀ hvz_pos]; dsimp [c_t]; nlinarith [hz1_log_lb]
          have hrew : ((Real.log (B_tail : ℝ) / L) / (c_t - Real.log (B_tail : ℝ) / L)) /
              ((Real.log ((z_chen N - 1 : ℕ) : ℝ) / L) / (c_t - Real.log ((z_chen N - 1 : ℕ) : ℝ) / L)) =
              ((Real.log (B_tail : ℝ) / L) / (c_t - Real.log (B_tail : ℝ) / L)) *
                ((c_t - Real.log ((z_chen N - 1 : ℕ) : ℝ) / L) / (Real.log ((z_chen N - 1 : ℕ) : ℝ) / L)) := by
            rw [div_eq_mul_inv, inv_div]
          rw [hrew]; nlinarith [mul_le_mul h1 h2 (div_nonneg hcz_pos.le hvz_pos.le) (by norm_num)]
        have hlog92 : Real.log (9 / 2 : ℝ) ≤ 151 / 100 := by
          have : (9 / 2 : ℝ) = (3 / 2) ^ 2 * 2 := by norm_num
          rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, log_two_eq_three_halves]
          push_cast; linarith [log_three_halves_bounds.2, log_nine_eighths_bounds.1]
        have h1 : Real.log (((Real.log (B_tail : ℝ) / L) / (c_t - Real.log (B_tail : ℝ) / L)) /
            ((Real.log ((z_chen N - 1 : ℕ) : ℝ) / L) / (c_t - Real.log ((z_chen N - 1 : ℕ) : ℝ) / L))) ≤ 151 / 100 :=
          (Real.log_le_log (by positivity) hrat).trans hlog92
        have hct_ge : 6666 / 10000 ≤ c_t := by dsimp [c_t]; norm_num
        by_cases hln_nn : 0 ≤ Real.log (((Real.log (B_tail : ℝ) / L) / (c_t - Real.log (B_tail : ℝ) / L)) /
            ((Real.log ((z_chen N - 1 : ℕ) : ℝ) / L) / (c_t - Real.log ((z_chen N - 1 : ℕ) : ℝ) / L)))
        · calc (1 / c_t) * Real.log _ ≤ (1 / (6666 / 10000)) * (151 / 100) :=
                mul_le_mul (one_div_le_one_div_of_le (by norm_num) hct_ge) h1 hln_nn (by norm_num)
            _ ≤ 227 / 100 := by norm_num
        · push Not at hln_nn
          have : (1 / c_t) * Real.log _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hln_nn.le
          linarith
      have herr_ub : (2 * CM / Real.log ((z_chen N - 1 : ℕ) : ℝ) +
            1 / (((z_chen N - 1 : ℕ) : ℝ) * Real.log ((z_chen N - 1 : ℕ) : ℝ))) *
          (φₜ (B_tail : ℝ) + |φₜ (B_tail : ℝ) - φₜ ((z_chen N - 1 : ℕ) : ℝ)|) ≤ 1 / 100 := by
        have hlogz_ge : L / 9 ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) := by linarith [(le_div_iff₀ hL_pos).mp hz1_log_lb]
        have hφ_bd : ∀ t ∈ Set.Icc ((z_chen N - 1 : ℕ) : ℝ) (B_tail : ℝ), 0 ≤ φₜ t ∧ φₜ t ≤ 4 := fun t ht =>
          ⟨div_nonneg zero_le_one (by linarith [hden_lb t ht]),
            (div_le_iff₀ (by linarith [hden_lb t ht])).mpr (by linarith [hden_lb t ht])⟩
        have hφB := hφ_bd (B_tail : ℝ) ⟨by exact_mod_cast hBz.le, le_rfl⟩
        have hφz := hφ_bd ((z_chen N - 1 : ℕ) : ℝ) ⟨le_rfl, by exact_mod_cast hBz.le⟩
        have habs : |φₜ (B_tail : ℝ) - φₜ ((z_chen N - 1 : ℕ) : ℝ)| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h1 : 2 * CM / Real.log ((z_chen N - 1 : ℕ) : ℝ) +
            1 / (((z_chen N - 1 : ℕ) : ℝ) * Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤ 20 * (CM + 1) / L := by
          have h1a : 2 * CM / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ 18 * CM / L :=
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogz_ge).trans_eq (by ring)
          have h1b : 1 / (((z_chen N - 1 : ℕ) : ℝ) * Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤ 9 / L := by
            have h1z : (1 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ z_chen N - 1)
            exact (one_div_le_one_div_of_le (by positivity) (mul_le_mul h1z hlogz_ge (by positivity) (by positivity))).trans_eq (by ring)
          have : (18 * CM + 9) / L ≤ 20 * (CM + 1) / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
          linarith [h1a, h1b, show 18 * CM / L + 9 / L = (18 * CM + 9) / L by ring]
        calc _ ≤ (20 * (CM + 1) / L) * 8 := mul_le_mul h1 (by linarith) (add_nonneg hφB.1 (abs_nonneg _)) (by positivity)
          _ = 160 * (CM + 1) / L := by ring
          _ ≤ 1 / 100 := by rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith [hL_big]
      exact habel.trans (by linarith [hint_ub, herr_ub])
  -- Now compare `L * w_tail_sm N c p` termwise to `(∑ m ∈ tail_m_set, 1/m) * hinner_tail`!
  rw [w_tail_sm, Finset.mul_sum]
  have hper_m : ∀ m ∈ tail_m_set N,
      L * (∑ p₂ ∈ tail_p2_set N,
        if p₂ < (p + 2) / (sOf c * (m * p₂)) then
          1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
        else 0) ≤
      (1 / (m : ℝ)) * ∑ p₂ ∈ (Finset.Ioc (z_chen N - 1) (max (z_chen N - 1) B_tail)).filter Nat.Prime,
        (1 / (p₂ : ℝ)) * (1 / (1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L)) := fun m hm => by
    have hm_lo : Pcut < m := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1
    have hm_hi : m ≤ y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    have hm_pr : Nat.Prime m := (Finset.mem_filter.mp hm).2
    have hm_log_le : Real.log (m : ℝ) / L ≤ 1 / 3 := by
      have hy_r : (y : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        dsimp [y, ChenBridge.chen10_root]; exact_mod_cast Nat.floor_le (by positivity)
      have hl := Real.log_le_log (by exact_mod_cast hm_pr.pos) ((by exact_mod_cast hm_hi : (m : ℝ) ≤ y).trans hy_r)
      rw [Real.log_rpow h2N_pos] at hl; exact (div_le_iff₀ hL_pos).mpr (by linarith)
    rw [Finset.mul_sum, Finset.mul_sum]
    let S_act := (tail_p2_set N).filter (fun p₂ => p₂ < (p + 2) / (sOf c * (m * p₂)))
    have hact_sub : S_act ⊆ (Finset.Ioc (z_chen N - 1) (max (z_chen N - 1) B_tail)).filter Nat.Prime := fun p₂ hp₂ => by
      have hp2_mem := (Finset.mem_filter.mp hp₂).1
      have hp2_lt := (Finset.mem_filter.mp hp₂).2
      have hp2_pr := (Finset.mem_filter.mp hp2_mem).2
      have hp2_z : z_chen N ≤ p₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2_mem).1).1
      have hp2_le_B : p₂ ≤ B_tail := by
        have hpos_d : 0 < sOf c * (m * p₂) := Nat.mul_pos hs_pos (Nat.mul_pos hm_pr.pos hp2_pr.pos)
        have hmul : (p₂ + 1) * (sOf c * (m * p₂)) ≤ p + 2 := (Nat.le_div_iff_mul_le hpos_d).mp hp2_lt
        have hsq : (p₂ : ℝ) ^ 2 ≤ (2 * (N : ℝ) + 2) / (Pcut : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < Pcut))]
          have h1 : p₂ * p₂ * Pcut ≤ (p₂ + 1) * (sOf c * (m * p₂)) := by
            have hmp : Pcut ≤ m := hm_lo.le
            have hs1 : 1 ≤ sOf c := hs_pos
            calc p₂ * p₂ * Pcut = p₂ * (1 * (Pcut * p₂)) := by ring
              _ ≤ (p₂ + 1) * (sOf c * (m * p₂)) :=
                  Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul hs1 (Nat.mul_le_mul_right _ hmp))
          have h2 : p + 2 ≤ 2 * N + 2 := by omega
          have h3 : (p₂ * p₂ * Pcut : ℕ) ≤ 2 * N + 2 := h1.trans (hmul.trans h2)
          exact_mod_cast (by simpa [sq] using h3)
        have hrt : (p₂ : ℝ) ≤ Real.sqrt ((2 * (N : ℝ) + 2) / (Pcut : ℝ)) :=
          (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hsq
        have hfl := Nat.lt_floor_add_one (Real.sqrt ((2 * (N : ℝ) + 2) / (Pcut : ℝ)))
        have : (p₂ : ℝ) < (B_tail : ℝ) := by dsimp [B_tail]; push_cast; linarith
        exact_mod_cast this.le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hp2_le_B.trans (le_max_right _ _)⟩, hp2_pr⟩
    have hlhs_eq : (∑ p₂ ∈ tail_p2_set N, L * if p₂ < (p + 2) / (sOf c * (m * p₂)) then
          1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ))) else 0) =
        ∑ p₂ ∈ S_act, L / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ))) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p₂ _ => by split_ifs <;> ring
    rw [hlhs_eq]
    have hnn_rhs : ∀ p₂ ∈ (Finset.Ioc (z_chen N - 1) (max (z_chen N - 1) B_tail)).filter Nat.Prime,
        0 ≤ (1 / (m : ℝ)) * ((1 / (p₂ : ℝ)) * (1 / (1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L))) := fun p₂ hp₂ => by
      have hp2_le := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).2
      have hp2_pr := (Finset.mem_filter.mp hp₂).2
      have hp2_log : Real.log (p₂ : ℝ) / L ≤ (1 - 33268 / 100000 : ℝ) / 2 + 1 / 50000 := by
        rcases le_total B_tail (z_chen N - 1) with hle | hle
        · rw [max_eq_left hle] at hp2_le
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).1; omega
        · rw [max_eq_right hle] at hp2_le
          exact (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp2_pr.pos) (by exact_mod_cast hp2_le)) hL_pos.le).trans hBtail_log
      have hden_pos : 0 < 1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L := by linarith
      positivity
    refine (Finset.sum_le_sum fun p₂ hp₂ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hact_sub fun p₂ hp₂ _ => hnn_rhs p₂ hp₂)
    have hp2_in := hact_sub hp₂
    have hp2_pr := (Finset.mem_filter.mp hp2_in).2
    have hp2_le := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2_in).1).2
    have hp2_log : Real.log (p₂ : ℝ) / L ≤ (1 - 33268 / 100000 : ℝ) / 2 + 1 / 50000 := by
      rcases le_total B_tail (z_chen N - 1) with hle | hle
      · rw [max_eq_left hle] at hp2_le
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2_in).1).1; omega
      · rw [max_eq_right hle] at hp2_le
        exact (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp2_pr.pos) (by exact_mod_cast hp2_le)) hL_pos.le).trans hBtail_log
    have hden_pos : 0 < 1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L := by linarith
    have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pr.pos
    have hp2_pos' : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2_pr.pos
    have hs_pos' : (0 : ℝ) < (sOf c : ℝ) := by exact_mod_cast hs_pos
    have hlog_ge : L * (1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L) ≤
        Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) := by
      have hrew : (p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ) = ((p + 2 : ℝ) / (sOf c : ℝ)) / ((m : ℝ) * (p₂ : ℝ)) := by
        push_cast; field_simp [hs_pos'.ne', hm_pos'.ne', hp2_pos'.ne']
      rw [hrew, Real.log_div (by positivity) (by positivity),
        Real.log_mul hm_pos'.ne' hp2_pos'.ne']
      have h1 : L * (1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L) =
          L * (1 - 1 / 50000) - (1 / 3 : ℝ) * L - Real.log (p₂ : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hL_pos.ne']; ring
      have h2 : Real.log (m : ℝ) ≤ (1 / 3 : ℝ) * L := (div_le_iff₀ hL_pos).mp hm_log_le
      rw [h1]; linarith [hp_log_lb]
    have hrew_l : L / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ))) =
        (1 / (m : ℝ)) * ((1 / (p₂ : ℝ)) * (L / Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))) := by
      push_cast; field_simp [hm_pos'.ne', hp2_pos'.ne']
    rw [hrew_l]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    rw [div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hL_pos hden_pos) hlog_ge) hden_pos, one_mul]
    exact hlog_ge
  calc _ ≤ ∑ m ∈ tail_m_set N, (1 / (m : ℝ)) *
          ∑ p₂ ∈ (Finset.Ioc (z_chen N - 1) (max (z_chen N - 1) B_tail)).filter Nat.Prime,
            (1 / (p₂ : ℝ)) * (1 / (1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L)) := Finset.sum_le_sum hper_m
    _ = (∑ m ∈ tail_m_set N, (1 : ℝ) / (m : ℝ)) *
          ∑ p₂ ∈ (Finset.Ioc (z_chen N - 1) (max (z_chen N - 1) B_tail)).filter Nat.Prime,
            (1 / (p₂ : ℝ)) * (1 / (1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (197 / 100000 : ℝ) * (228 / 100) := by
          refine mul_le_mul hm_sum hinner_tail ?_ (by norm_num)
          refine Finset.sum_nonneg fun p₂ hp₂ => ?_
          have hp2_le := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).2
          have hp2_pr := (Finset.mem_filter.mp hp₂).2
          have hp2_log : Real.log (p₂ : ℝ) / L ≤ (1 - 33268 / 100000 : ℝ) / 2 + 1 / 50000 := by
            rcases le_total B_tail (z_chen N - 1) with hle | hle
            · rw [max_eq_left hle] at hp2_le
              have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).1; omega
            · rw [max_eq_right hle] at hp2_le
              exact (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp2_pr.pos) (by exact_mod_cast hp2_le)) hL_pos.le).trans hBtail_log
          have hden_pos : 0 < 1 - 1 / 50000 - 1 / 3 - Real.log (p₂ : ℝ) / L := by linarith
          positivity
    _ ≤ 45 / 10000 := by norm_num

end FinalPart3Integrals

/-! ## Part 4: Sharp Bounds on `R_main`, `R_A2_cut`, `R_M3_main` and Net Positivity Margin -/

section FinalPart4MainTerms

private lemma totientSieve_hasDimOne_final :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ lo hi : ℕ, (hlo : 5 ≤ lo) →
      HasDimensionOneLocalProductBound (ChenBridge.totientSieve lo hi hlo) K := by
  obtain ⟨K0, _, hB⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 K0, le_max_left _ _, ?_⟩
  intro lo hi hlo z₁ z₂ hz₁ hz₁₂
  let s := (ChenBridge.totientSieve lo hi hlo).prodPrimes.primeFactors.filter
    (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)
  have hs_p : ∀ p ∈ s, Nat.Prime p ∧ 2 < p := fun p hp => by
    have hpm := mem_primeFactors_prodPrimesIco.mp (Finset.mem_filter.mp hp).1
    exact ⟨hpm.1, by omega⟩
  have hprod : (∏ p ∈ s, (1 - (ChenBridge.totientSieve lo hi hlo).nu p)⁻¹) =
      ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    dsimp only [ChenBridge.totientSieve]
    have hpr := (hs_p p hp).1
    change (1 - (ChenBridge.totientNu p : ℝ))⁻¹ = _
    simp only [ChenBridge.totientNu, ArithmeticFunction.coe_mk, hpr.ne_zero, ↓reduceIte,
      Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
  rw [hprod]
  have hb := hB s hs_p z₁ z₂ hz₁ hz₁₂ (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hlog1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlog2 : 0 ≤ Real.log z₂ := Real.log_nonneg (by linarith)
  exact hb.trans (by gcongr; exact le_max_right _ _)

private lemma totientSieve_mul_modelNorm5 (lo hi : ℕ) (hlo5 : 5 ≤ lo) (hlo_hi : lo ≤ hi) :
    sieveProductPrimeFactors (ChenBridge.totientSieve lo hi hlo5) * modelNorm5 (hi - 1) =
      modelNorm5 (lo - 1) *
        ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  have hsf_eq : sieveProductPrimeFactors (ChenBridge.totientSieve lo hi hlo5) =
      ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [AnalyticNumberTheory.Sieve.sieveProductPrimeFactors]
    refine Finset.prod_congr ?_ fun p hp => ?_
    · ext p
      simp only [Nat.mem_primeFactors, ne_eq, ChenBridge.totientSieve]
      constructor
      · rintro ⟨hp_pr, hpd, _⟩
        have hm := mem_primeFactors_prodPrimesIco.mp (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, prodPrimesIco_ne_zero _ _⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm.2.1, hm.2.2⟩, hm.1⟩
      · intro hp_f
        have hm := Finset.mem_filter.mp hp_f
        have hi' := Finset.mem_Ico.mp hm.1
        refine ⟨hm.2, ?_, prodPrimesIco_ne_zero _ _⟩
        rw [ChenBridge.prodPrimesIco]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi', hm.2⟩)
    · have hp_pr := (Finset.mem_filter.mp hp).2
      change 1 - (ChenBridge.totientNu p : ℝ) = _
      simp only [ChenBridge.totientNu, ArithmeticFunction.coe_mk, hp_pr.ne_zero, ↓reduceIte,
        Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_lt.le, Nat.cast_one, one_div]
  rw [hsf_eq]
  have hmn_split : modelNorm5 (hi - 1) = modelNorm5 (lo - 1) *
      (∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹ := by
    have hsub_u : primes5 (hi - 1) = primes5 (lo - 1) ∪ (Finset.Ico lo hi).filter Nat.Prime := by
      ext p; simp only [primes5, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h5, hz⟩, hp⟩
        by_cases hlt : p < lo
        · exact Or.inl ⟨⟨h5, by omega⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
      · rintro (⟨⟨h5, hy⟩, hp⟩ | ⟨⟨hy, hz⟩, hp⟩)
        · exact ⟨⟨h5, by omega⟩, hp⟩
        · exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint (primes5 (lo - 1)) ((Finset.Ico lo hi).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [modelNorm5, modelNorm5, hsub_u, Finset.prod_union hdisj, mul_inv]
  rw [hmn_split]
  have hprod_inv :
      (∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹ =
      ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_ge : 5 ≤ p := le_trans hlo5 (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0)]
    ring
  calc _ = modelNorm5 (lo - 1) *
        ((∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹) := by ring
    _ = _ := by rw [hprod_inv]

lemma R_main_sharp_lower :
    ∀ᶠ N : ℕ in atTop,
      (1 - 31 / 100000 : ℝ) * ChenBridge.chen_a1 * modelNorm5 (Y_mid N - 1) ≤
        R_main N * modelNorm5 (z_chen N - 1) := by
  let inps := ChenBridgeImpl.chenGrhInputs_impl
  rcases Filter.eventually_atTop.mp inps.chen_A1_lower with ⟨N₀, hN₀⟩
  filter_upwards [eventually_ge_atTop N₀, Y_mid_ge_five_and_le_z,
      rpow_ev_ge_2c (10 ^ 6 : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000)] with N hN0 ⟨hY5, hYz1, _⟩ hbig
  have hA1N := hN₀ (2 * N) (by omega)
  have hYbig : 10 ^ 6 ≤ Y_mid N := by
    have : (10 ^ 6 : ℝ) ≤ (Y_mid N : ℝ) := hbig.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right hY5
  have hz_eq : Taske724d7d203de1af512de02c5_z (2 * N) = z_chen N := by
    dsimp [Taske724d7d203de1af512de02c5_z, z_chen]; push_cast; rfl
  have hA1_pt := hA1N (max 5 (Y_mid N)) (le_max_left _ _) (hz_eq ▸ max_le (by omega) (by omega))
  simp only [hz_eq] at hA1_pt
  change (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 *
      sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) ≤ R_main N at hA1_pt
  have h1 := mul_le_mul_of_nonneg_right hA1_pt (modelNorm5_pos (z_chen N - 1)).le
  rw [mul_assoc, totientSieve_mul_modelNorm5 (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _) (by omega), hmax] at h1
  have hprod_ge : 1 - 1 / 500000 ≤ ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime,
      (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    have heul := euler_product_lower_tight ((Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime)
      (fun p => (1 : ℝ) / ((p : ℝ) - 1) ^ 2) (fun p hp => by
        have hp_ge : 10 ^ 6 ≤ p := le_trans hYbig (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        have hp_r : (10 ^ 6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        exact ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)⟩)
    have hsum_sq : ∑ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 900000 := by
      have hsub : (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime ⊆ Finset.Ioc (10 ^ 6 - 1) (max (10 ^ 6 - 1) (z_chen N)) := fun p hp => by
        have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨by omega, hi.2.le.trans (le_max_right _ _)⟩
      have hle1 : ∑ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
          ∑ k ∈ Finset.Ioc (10 ^ 6 - 1) (max (10 ^ 6 - 1) (z_chen N)), (1 : ℝ) / ((k : ℝ) - 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have htel : ∀ M : ℕ, 10 ^ 6 - 1 ≤ M →
          ∑ k ∈ Finset.Ioc (10 ^ 6 - 1) M, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 999998 - 1 / ((M : ℝ) - 1) := fun M hM => by
        induction M, hM using Nat.le_induction with
        | base => simp [Finset.Ioc_self]; norm_num
        | succ r hr ihr =>
          rw [Finset.sum_Ioc_succ_top (by omega : 10 ^ 6 - 1 ≤ r)]
          have hr_r : (999999 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) - 1) ^ 2 ≤ 1 / ((r : ℝ) - 1) - 1 / (((r + 1 : ℕ) : ℝ) - 1) := by
            have hr1 : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
            rw [hr1, div_sub_div _ _ (by linarith) (by linarith), show (1 : ℝ) * (r : ℝ) - ((r : ℝ) - 1) * 1 = 1 by ring]
            exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) (by linarith)) (by nlinarith only [hr_r])
          linarith [ihr, hstep]
      have hnn : 0 ≤ (1 : ℝ) / (((max (10 ^ 6 - 1) (z_chen N) : ℕ) : ℝ) - 1) := by
        have h99 : 999999 ≤ max (10 ^ 6 - 1) (z_chen N) := by omega
        have : (999999 : ℝ) ≤ ((max (10 ^ 6 - 1) (z_chen N) : ℕ) : ℝ) := by exact_mod_cast h99
        exact div_nonneg zero_le_one (by linarith)
      linarith [hle1, htel (max (10 ^ 6 - 1) (z_chen N)) (le_max_left _ _), hnn]
    have hexp_ge := heul (1 / 900000) hsum_sq
    linarith [Real.add_one_le_exp (-(10001 / 10000 : ℝ) * (1 / 900000))]
  have ha1_pos : 0 ≤ ChenBridge.chen_a1 := by
    rw [ChenBridge.chen_a1]
    have hlog : 0 ≤ Real.log (ChenBridge.chen_s0 - 1) := Real.log_nonneg (by rw [ChenBridge.chen_s0]; norm_num)
    have hs0 : 0 < ChenBridge.chen_s0 := by rw [ChenBridge.chen_s0]; norm_num
    positivity
  have hcoef : (1 - 31 / 100000 : ℝ) ≤ (1 - ChenBridge.chen_slack) ^ 3 * (1 - 1 / 500000) := by
    rw [ChenBridge.chen_slack]; norm_num
  have hstep : (1 - 31 / 100000 : ℝ) * ChenBridge.chen_a1 * modelNorm5 (Y_mid N - 1) ≤
      (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 *
        (modelNorm5 (Y_mid N - 1) * ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)) := by
    have h2 : (1 - 31 / 100000 : ℝ) * (ChenBridge.chen_a1 * modelNorm5 (Y_mid N - 1)) ≤
        ((1 - ChenBridge.chen_slack) ^ 3 * (1 - 1 / 500000)) * (ChenBridge.chen_a1 * modelNorm5 (Y_mid N - 1)) :=
      mul_le_mul_of_nonneg_right hcoef (mul_nonneg ha1_pos (modelNorm5_pos _).le)
    have h3 : (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 * (modelNorm5 (Y_mid N - 1) * (1 - 1 / 500000)) ≤
        (1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 *
          (modelNorm5 (Y_mid N - 1) * ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ge (modelNorm5_pos _).le)
        (mul_nonneg (by rw [ChenBridge.chen_slack]; norm_num) ha1_pos)
    linarith
  exact hstep.trans h1

lemma R_A2_cut_sharp_upper :
    ∀ᶠ N : ℕ in atTop,
      R_A2_cut N * modelNorm5 (z_chen N - 1) ≤
        (ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) *
          modelNorm5 (Y_mid N - 1) := by
  filter_upwards [chen_A2_cut_upper, Y_mid_ge_five_and_le_z] with N hA2 ⟨hY5, hYz1, _⟩
  have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right hY5
  have h1 := mul_le_mul_of_nonneg_right hA2 (modelNorm5_pos (z_chen N - 1)).le
  rw [mul_assoc, totientSieve_mul_modelNorm5 (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _) (by omega), hmax] at h1
  have hprod_le1 : ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 1 :=
    final1_prod_le_one_nn _ _ (fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_trans hY5 (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
      have h1 : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
      have h0 : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
      exact ⟨by linarith, by linarith⟩)
  have hc_nn : 0 ≤ ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ) := by
    rw [ChenBridge.chen_a2, ChenBridge.chen_s0]
    have hlog : (1 : ℝ) ≤ Real.log ((8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3)) := by
      have heq : (8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3) = 371 / 61 := by norm_num
      rw [heq]
      have : Real.exp 1 ≤ 371 / 61 := by linarith [Real.exp_one_lt_d9]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
    have hexp : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
    nlinarith
  have h2 : (ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) *
      (modelNorm5 (Y_mid N - 1) * ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)) ≤
      (ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) * modelNorm5 (Y_mid N - 1) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (modelNorm5_pos _).le hprod_le1) hc_nn
  exact h1.trans h2

set_option maxHeartbeats 800000 in
lemma R_M3_main_sharp_upper :
    ∀ᶠ N : ℕ in atTop,
      R_M3_main N * modelNorm5 (z_chen N - 1) ≤
        (2 * Real.exp Real.eulerMascheroniConstant * (2501 / 9800 : ℝ)) * modelNorm5 (Y_mid N - 1) := by
  obtain ⟨K, hK2, hK⟩ := totientSieve_hasDimOne_final
  have hε_pos : 0 < (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100 := by positivity
  obtain ⟨D₀, hgen⟩ := Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Upper.upper_general hK2 hε_pos
  obtain ⟨Cm, hCm_pos, hCm⟩ := modelNorm5_ratio_mertens_lower
  have hlog_big : ∀ᶠ N : ℕ in atTop, (10 ^ 6 : ℝ) * (Cm + 1) ≤ Real.log (2 * (N : ℝ)) := by
    have h1 := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((10 ^ 6 : ℝ) * (Cm + 1)))
    filter_upwards [h1, eventually_ge_atTop 10] with N hN hN10
    exact hN.trans (Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]))
  obtain ⟨_, _, hRM3_pb⟩ := R_M3_main_pos_and_bound
  filter_upwards [Y_mid_ge_five_and_le_z, Y_mid_le_wM3_ev, DM3_wM3_bounds_ev, hlog_big,
      hRM3_pb,
      rpow_ev_ge_2c (max (D₀ : ℝ) (10 ^ 6)) (by norm_num : (0 : ℝ) < 1 / 10),
      eventually_ge_atTop 1000] with N ⟨hY5, hYz1, hz16⟩ hY_w hDM3 hL_big hRM3_info hD_big hN1000
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hD_ge_D0 : D₀ ≤ D_M3' N := by
    have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))
    have h1 : (D₀ : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
      have ha : (D₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_left _ _).trans hD_big
      have hb : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hD_big
      have hc : 2 * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
        calc 2 * (2 * (N : ℝ)) ^ (1 / 10 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by gcongr; linarith
          _ = (2 * (N : ℝ)) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
          _ ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    exact_mod_cast (show (D₀ : ℝ) ≤ (D_M3' N : ℝ) by dsimp [D_M3']; linarith)
  have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right hY5
  have hw_eq : Nat.ceil ((D_M3' N : ℝ) ^ (1 / (3 / 2 : ℝ))) = w_M3' N := by
    dsimp [w_M3']; congr 2; norm_num
  have hres := hgen (D_M3' N) hD_ge_D0
    (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _))
    (hK (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _))
    (3 / 2 : ℝ) le_rfl (by norm_num)
    (by rw [hw_eq]; exact_mod_cast (by omega : 2 ≤ w_M3' N))
    (fun p hp => by rw [hw_eq]; exact (mem_primeFactors_prodPrimesIco.mp hp).2.2)
  rw [hw_eq] at hres
  have hVeq : suzukiVProduct (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _)) (w_M3' N : ℝ) =
      sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _)) := by
    unfold suzukiVProduct sieveProductPrimeFactors ChenBridge.totientSieve
    exact Finset.prod_subset (Finset.filter_subset _ _) fun q hq hnq =>
      False.elim (hnq (Finset.mem_filter.mpr ⟨hq, Nat.cast_lt.mpr (mem_primeFactors_prodPrimesIco.mp hq).2.2⟩))
  rw [hVeq] at hres
  change R_M3_main N ≤ _ at hres
  have h1 := mul_le_mul_of_nonneg_right hres (modelNorm5_pos (w_M3' N - 1)).le
  rw [mul_assoc, totientSieve_mul_modelNorm5 (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _) hY_w, hmax] at h1
  have hprod_le1 : ∏ p ∈ (Finset.Ico (Y_mid N) (w_M3' N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 1 :=
    final1_prod_le_one_nn _ _ (fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_trans hY5 (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
      have h1 : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by nlinarith)]; nlinarith
      have h0 : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
      exact ⟨by linarith, by linarith⟩)
  have hRM3_w : R_M3_main N * modelNorm5 (w_M3' N - 1) ≤
      (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2) +
        (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100) * modelNorm5 (Y_mid N - 1) :=
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (modelNorm5_pos _).le hprod_le1) (by positivity))
  -- Now compare `modelNorm5 (z_chen N - 1) / modelNorm5 (w_M3' N - 1) ≤ (3 / (8 * 0.980)) * (1 + 1/5000)`!
  have hz_le_w : z_chen N - 1 ≤ w_M3' N - 1 := by
    have hD_lb : (2 * (N : ℝ)) ^ (48 / 100 : ℝ) ≤ (D_M3' N : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))
      have hb : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hD_big
      have hgap : (2 * (N : ℝ)) ^ (48 / 100 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
        have h1 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
          have : (2 : ℝ) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by linarith
          have hp := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul h2N_pos.le] at hp
          norm_num at hp; exact hp
        have h2 : 2 * (2 * (N : ℝ)) ^ (48 / 100 : ℝ) ≤ (2 * (N : ℝ)) ^ (48 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        rw [← Real.rpow_add h2N_pos, show (48 / 100 : ℝ) + 1 / 100 = 490 / 1000 by norm_num] at h2
        have h3 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (48 / 100 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      dsimp [D_M3']; linarith
    have hw_lb : (2 * (N : ℝ)) ^ (32 / 100 : ℝ) ≤ (w_M3' N : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) hD_lb (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul h2N_pos.le, show (48 / 100 : ℝ) * (2 / 3 : ℝ) = 32 / 100 by norm_num] at hp
      exact hp.trans (Nat.le_ceil _)
    have hz_ub : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hzw_r : (z_chen N : ℝ) ≤ (w_M3' N : ℝ) := by
      have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (32 / 100 : ℝ) := by
        have hb : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hD_big
        have h2 : 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
          rw [mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [← Real.rpow_add h2N_pos] at h2
        have h3 := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 8 : ℝ) + 1 / 10 ≤ 32 / 100)
        have h4 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      linarith
    have hzw : z_chen N ≤ w_M3' N := by exact_mod_cast hzw_r
    omega
  have hz_sub_16 : 16 ≤ z_chen N - 1 := by
    have hb : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hD_big
    have : (10 ^ 6 : ℝ) ≤ (z_chen N : ℝ) :=
      (hb.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10 : ℝ) ≤ 1 / 8))).trans (Nat.le_ceil _)
    have : 100 ≤ z_chen N := by exact_mod_cast (by linarith : (100 : ℝ) ≤ (z_chen N : ℝ))
    omega
  have hratio_lo := hCm (z_chen N - 1) (w_M3' N - 1) hz_sub_16 hz_le_w
  set L : ℝ := Real.log (2 * (N : ℝ))
  have hL_pos : 0 < L := by linarith [hCm_pos]
  have hlog_z_ub : Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * L := by
    have hz_le : ((z_chen N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hc : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      rw [Nat.cast_sub (by omega : 1 ≤ z_chen N), Nat.cast_one]; linarith only [hc]
    have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hz_le
    rwa [Real.log_rpow h2N_pos] at hl
  have hlog_w_lb : (98 / 300 : ℝ) * L - 2 ≤ Real.log ((w_M3' N - 1 : ℕ) : ℝ) := by
    have hD_lb : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) ≤ (D_M3' N : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))
      have hb : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hD_big
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
        have := hb.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10 : ℝ) ≤ 490 / 1000)); linarith
      dsimp [D_M3']; linarith
    have hw_lb : (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (98 / 300 : ℝ) ≤ ((w_M3' N - 1 : ℕ) : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) hD_lb (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul h2N_pos.le,
        show (490 / 1000 : ℝ) * (2 / 3 : ℝ) = 98 / 300 by norm_num] at hp
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (2 / 3 : ℝ) ≤ 1)
        simpa using this
      have hw1 : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (98 / 300 : ℝ) ≤ (w_M3' N : ℝ) :=
        (mul_le_mul_of_nonneg_right hhalf (by positivity)).trans (hp.trans (Nat.le_ceil _))
      have hb : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hD_big
      have h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (98 / 300 : ℝ) := by
        have := hb.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10 : ℝ) ≤ 98 / 300)); linarith
      rw [Nat.cast_sub (by omega : 1 ≤ w_M3' N)]; simp; linarith
    have hl := Real.log_le_log (by positivity) hw_lb
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at hl
    have hlog4 : -2 ≤ Real.log (1 / 4 : ℝ) := by
      rw [one_div, Real.log_inv]
      have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    linarith
  have hlog_z_lb : (1 / 9 : ℝ) * L ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) := by
    have hz_lb : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ ((z_chen N - 1 : ℕ) : ℝ) := by
      have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
      have hb : (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_right _ _).trans hD_big
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
        have := hb.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10 : ℝ) ≤ 1 / 8)); linarith
      rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith
    have hl := Real.log_le_log (by positivity) hz_lb
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2N_pos _).ne', Real.log_rpow h2N_pos] at hl
    have hlog2 : -1 ≤ Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]; linarith [Real.log_two_lt_d9]
    linarith [hL_big, hCm_pos]
  have hratio_ub : modelNorm5 (z_chen N - 1) / modelNorm5 (w_M3' N - 1) ≤ (300 / 784 : ℝ) * (1 + 1 / 5000) := by
    have hinv_eq : modelNorm5 (z_chen N - 1) / modelNorm5 (w_M3' N - 1) = (modelNorm5 (w_M3' N - 1) / modelNorm5 (z_chen N - 1))⁻¹ := by
      rw [inv_div]
    rw [hinv_eq]
    have hprod_lb : ((300 / 784 : ℝ) * (1 + 1 / 5000))⁻¹ ≤ modelNorm5 (w_M3' N - 1) / modelNorm5 (z_chen N - 1) := by
      have h1 : (98 / 300 * L - 2) / ((1 / 8) * L) ≤ Real.log ((w_M3' N - 1 : ℕ) : ℝ) / Real.log ((z_chen N - 1 : ℕ) : ℝ) :=
        div_le_div₀ (by linarith only [hL_big, hCm_pos, hlog_w_lb]) hlog_w_lb (by linarith only [hlog_z_lb, hL_pos]) hlog_z_ub
      have h2 : (784 / 300 : ℝ) * (1 - 1 / 20000) ≤ (98 / 300 * L - 2) / ((1 / 8) * L) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hL_big, hCm_pos]
      have h3 : 1 - 1 / 20000 ≤ Real.exp (-(Cm / Real.log ((z_chen N - 1 : ℕ) : ℝ))) := by
        have hC_le : Cm / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ 1 / 20000 := by
          rw [div_le_div_iff₀ (by linarith only [hlog_z_lb, hL_pos]) (by norm_num)]; linarith only [hL_big, hCm_pos, hlog_z_lb]
        exact (by linarith only [hC_le] : (1 - 1 / 20000 : ℝ) ≤ (-(Cm / Real.log ((z_chen N - 1 : ℕ) : ℝ))) + 1).trans
          (Real.add_one_le_exp _)
      have h4 : ((300 / 784 : ℝ) * (1 + 1 / 5000))⁻¹ ≤ (784 / 300 : ℝ) * (1 - 1 / 20000) * (1 - 1 / 20000) := by norm_num
      exact h4.trans ((mul_le_mul (h2.trans h1) h3 (by norm_num) (by positivity)).trans hratio_lo)
    exact (inv_le_comm₀ (div_pos (modelNorm5_pos _) (modelNorm5_pos _)) (by norm_num)).mpr hprod_lb
  have hRM3_nn : 0 ≤ R_M3_main N := hRM3_info.2.1
  have hfinal_mul : R_M3_main N * modelNorm5 (z_chen N - 1) =
      (R_M3_main N * modelNorm5 (w_M3' N - 1)) * (modelNorm5 (z_chen N - 1) / modelNorm5 (w_M3' N - 1)) := by
    field_simp [(modelNorm5_pos (w_M3' N - 1)).ne']
  rw [hfinal_mul]
  calc _ ≤ ((2 * Real.exp Real.eulerMascheroniConstant / (3 / 2) +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100) * modelNorm5 (Y_mid N - 1)) *
          ((300 / 784 : ℝ) * (1 + 1 / 5000)) :=
        mul_le_mul hRM3_w hratio_ub (div_nonneg (modelNorm5_pos _).le (modelNorm5_pos _).le)
          (mul_nonneg (by positivity) (modelNorm5_pos _).le)
    _ = (2 * Real.exp Real.eulerMascheroniConstant *
          ((1 / (3 / 2 : ℝ) + (1 / 10000 : ℝ) / 100) * ((300 / 784 : ℝ) * (1 + 1 / 5000)))) *
          modelNorm5 (Y_mid N - 1) := by ring
    _ ≤ (2 * Real.exp Real.eulerMascheroniConstant * (2501 / 9800 : ℝ)) * modelNorm5 (Y_mid N - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) (modelNorm5_pos _).le

lemma chen_net_margin_ev :
    ∀ᶠ N : ℕ in atTop,
      (11 / 10000 : ℝ) * modelNorm5 (Y_mid N - 1) ≤
        modelNorm5 (z_chen N - 1) * (R_main N - (1 / 2 : ℝ) * R_A2_cut N) * (1 - 2 / 10 ^ 15 : ℝ) -
        (1 / 2 : ℝ) * modelNorm5 (z_chen N - 1) * R_M3_main N * ((3632 / 10000 : ℝ) + 45 / 10000) * (1 + 2 / 10 ^ 15 : ℝ) := by
  filter_upwards [R_main_sharp_lower, R_A2_cut_sharp_upper, R_M3_main_sharp_upper] with N hR1 hA2 hM3
  have hexp_ge := exp_eulerMascheroniConstant_ge
  have hexp_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hmY_pos : 0 < modelNorm5 (Y_mid N - 1) := modelNorm5_pos _
  have ha1_lb : 2 * Real.exp Real.eulerMascheroniConstant * ((108782 / 100000 : ℝ) / (496 / 125)) ≤ ChenBridge.chen_a1 := by
    rw [ChenBridge.chen_a1, ChenBridge.chen_s0]
    have heq : (496 / 125 - 1 : ℝ) = 371 / 125 := by norm_num
    rw [heq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right log_371_div_125_ge (by norm_num)) (by positivity)
  have ha2_ub : ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ) ≤
      2 * Real.exp Real.eulerMascheroniConstant * ((180543 / 100000 : ℝ) / (496 / 125) - 135 / 100000) := by
    rw [ChenBridge.chen_a2, ChenBridge.chen_s0]
    have heq : (8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3) = 371 / 61 := by norm_num
    rw [heq, mul_div_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right log_371_div_61_le (by norm_num)) _) (by positivity)
  have h1 : (1 - 31 / 100000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant * ((108782 / 100000 : ℝ) / (496 / 125))) *
      modelNorm5 (Y_mid N - 1) ≤ R_main N * modelNorm5 (z_chen N - 1) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1_lb (by norm_num)) hmY_pos.le).trans hR1
  have h2 : R_A2_cut N * modelNorm5 (z_chen N - 1) ≤
      (2 * Real.exp Real.eulerMascheroniConstant * ((180543 / 100000 : ℝ) / (496 / 125) - 135 / 100000)) *
      modelNorm5 (Y_mid N - 1) :=
    hA2.trans (mul_le_mul_of_nonneg_right ha2_ub hmY_pos.le)
  have hpos_part : (2 * Real.exp Real.eulerMascheroniConstant * modelNorm5 (Y_mid N - 1)) *
      (((1 - 31 / 100000 : ℝ) * ((108782 / 100000 : ℝ) / (496 / 125)) -
        (1 / 2 : ℝ) * ((180543 / 100000 : ℝ) / (496 / 125) - 135 / 100000)) * (1 - 2 / 10 ^ 15 : ℝ)) ≤
      modelNorm5 (z_chen N - 1) * (R_main N - (1 / 2 : ℝ) * R_A2_cut N) * (1 - 2 / 10 ^ 15 : ℝ) := by
    have hdiff : (2 * Real.exp Real.eulerMascheroniConstant * modelNorm5 (Y_mid N - 1)) *
        ((1 - 31 / 100000 : ℝ) * ((108782 / 100000 : ℝ) / (496 / 125)) -
          (1 / 2 : ℝ) * ((180543 / 100000 : ℝ) / (496 / 125) - 135 / 100000)) ≤
        modelNorm5 (z_chen N - 1) * (R_main N - (1 / 2 : ℝ) * R_A2_cut N) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff (by norm_num : (0 : ℝ) ≤ 1 - 2 / 10 ^ 15)
    linarith
  have hneg_part : (1 / 2 : ℝ) * modelNorm5 (z_chen N - 1) * R_M3_main N * ((3632 / 10000 : ℝ) + 45 / 10000) * (1 + 2 / 10 ^ 15 : ℝ) ≤
      (2 * Real.exp Real.eulerMascheroniConstant * modelNorm5 (Y_mid N - 1)) *
        ((1 / 2 : ℝ) * (2501 / 9800 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000) * (1 + 2 / 10 ^ 15 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hM3 (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000) * (1 + 2 / 10 ^ 15 : ℝ))
    linarith
  have hnum : (11 / 10000 : ℝ) / (2 * (173 / 100 : ℝ)) ≤
      ((1 - 31 / 100000 : ℝ) * ((108782 / 100000 : ℝ) / (496 / 125)) -
        (1 / 2 : ℝ) * ((180543 / 100000 : ℝ) / (496 / 125) - 135 / 100000)) * (1 - 2 / 10 ^ 15 : ℝ) -
      (1 / 2 : ℝ) * (2501 / 9800 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000) * (1 + 2 / 10 ^ 15 : ℝ) := by
    norm_num
  have h2e : 2 * (173 / 100 : ℝ) * modelNorm5 (Y_mid N - 1) ≤ 2 * Real.exp Real.eulerMascheroniConstant * modelNorm5 (Y_mid N - 1) := by
    nlinarith
  have hfin : (11 / 10000 : ℝ) * modelNorm5 (Y_mid N - 1) ≤
      (2 * Real.exp Real.eulerMascheroniConstant * modelNorm5 (Y_mid N - 1)) *
        (((1 - 31 / 100000 : ℝ) * ((108782 / 100000 : ℝ) / (496 / 125)) -
          (1 / 2 : ℝ) * ((180543 / 100000 : ℝ) / (496 / 125) - 135 / 100000)) * (1 - 2 / 10 ^ 15 : ℝ) -
        (1 / 2 : ℝ) * (2501 / 9800 : ℝ) * ((3632 / 10000 : ℝ) + 45 / 10000) * (1 + 2 / 10 ^ 15 : ℝ)) := by
    have hpos_rhs : 0 ≤ (11 / 10000 : ℝ) / (2 * (173 / 100 : ℝ)) := by norm_num
    have hmul := mul_le_mul h2e hnum hpos_rhs (by positivity)
    have heq : (2 * (173 / 100 : ℝ) * modelNorm5 (Y_mid N - 1)) * ((11 / 10000 : ℝ) / (2 * (173 / 100 : ℝ))) =
        (11 / 10000 : ℝ) * modelNorm5 (Y_mid N - 1) := by ring
    linarith
  linarith

end FinalPart4MainTerms

end CompactCramer

