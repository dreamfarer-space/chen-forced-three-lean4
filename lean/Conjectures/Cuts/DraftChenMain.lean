import Conjectures.Cuts.DraftChenCramer

namespace CompactCramer

open scoped BigOperators Classical
open Filter Finset

private lemma log_le_rpow_const {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ δ) ≤ x ^ δ := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)).trans (by linarith)
  rw [Real.log_rpow hx0] at h1
  exact (le_div_iff₀ hδ).mpr (by linarith)

lemma inv_sum_Icc_le_one_add_log (B : ℕ) :
    ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / d ≤ 1 + Real.log (max 1 B : ℕ) := by
  induction B with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have hm1 : 1 ≤ m + 1 := by omega
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp [Finset.mem_Icc]; omega
      have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hmax1 : max 1 (m + 1) = m + 1 := max_eq_right hm1
      have hmax2 : max 1 (m + 2) = m + 2 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      have hratio_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos hratio_pos
      have hinv : 1 - (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / (m + 2 : ℕ) := by
        push_cast; field_simp; ring
      have hlog_eq : Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        rw [Real.log_div (by positivity) (by positivity)]
      linarith

lemma inv_sq_sum_Ioc_le_inv {Y Z : ℕ} (hY : 2 ≤ Y) :
    ∑ n ∈ Finset.Ioc Y Z, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (Y : ℝ) := by
  by_cases hYZ : Y ≤ Z
  · have hstep : ∀ n ∈ Finset.Ioc Y Z,
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := fun n hn => by
      have hnY : Y < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : 2 ≤ n := by omega
      have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      have hsub : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [hcast]; field_simp; ring
      rw [hsub]
      refine one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos) ?_
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 1)
      nlinarith
    calc ∑ n ∈ Finset.Ioc Y Z, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Ioc Y Z, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum hstep
      _ = 1 / (Y : ℝ) - 1 / (Z : ℝ) := by
          clear hstep
          induction Z, hYZ using Nat.le_induction with
          | base => simp [Finset.Ioc_self]
          | succ k hk ih =>
            have hIoc : Finset.Ioc Y (k + 1) = insert (k + 1) (Finset.Ioc Y k) := by
              ext x; simp [Finset.mem_Ioc]; omega
            rw [hIoc, Finset.sum_insert (by simp [Finset.mem_Ioc])]
            rw [ih]
            simp
      _ ≤ 1 / (Y : ℝ) := sub_le_self _ (by positivity)
  · have h_empty : Finset.Ioc Y Z = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [h_empty, Finset.sum_empty]
    positivity

lemma midSupport5_props_pub {Y Z k d : ℕ} (hd : d ∈ midSupport5 Y Z k) :
    1 ≤ d ∧ d ≤ max 1 Z ^ k ∧ d ∈ Finset.Icc 1 (max 1 Z ^ k) ∧
      ∀ p ∈ d.primeFactors, p ∈ midPrimes5 Y Z := by
  unfold midSupport5 midSubsets at hd
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  have hmem := Finset.mem_filter.mp hs
  have hs_sub : s ⊆ midPrimes5 Y Z := Finset.mem_powerset.mp hmem.1
  have hs_card : s.card ≤ k := hmem.2
  have h1_le : ∀ p ∈ s, 1 ≤ p := fun p hp =>
    ((Finset.mem_filter.mp (hs_sub hp)).2.2).pos
  have hp_le : ∀ p ∈ s, p ≤ max 1 Z := fun p hp =>
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs_sub hp)).1).2.trans (le_max_right 1 Z)
  have hd_pos : 1 ≤ ∏ p ∈ s, p := Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp =>
    ((Finset.mem_filter.mp (hs_sub hp)).2.2).ne_zero
  have hd_le : ∏ p ∈ s, p ≤ max 1 Z ^ k := by
    calc ∏ p ∈ s, p ≤ ∏ _ ∈ s, max 1 Z := Finset.prod_le_prod (fun p hp => hp_le p hp)
      _ = max 1 Z ^ s.card := Finset.prod_const _
      _ ≤ max 1 Z ^ k := Nat.pow_le_pow_right (le_max_left 1 Z) hs_card
  have hpf : ∀ p ∈ (∏ q ∈ s, q).primeFactors, p ∈ midPrimes5 Y Z := fun p hp => by
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ ∏ q ∈ s, q := Nat.dvd_of_mem_primeFactors hp
    have hsub' : ∀ q ∈ s, q ∈ midPrimes5 Y Z := fun q hq => hs_sub hq
    clear hd_pos hd_le h1_le hp_le hp hs hs_sub hs_card hmem hd
    induction s using Finset.induction with
    | empty => simp at hdvd; exact absurd hdvd hprime.ne_one
    | @insert q s' hq ih =>
      rw [Finset.prod_insert hq] at hdvd
      rcases hprime.dvd_mul.mp hdvd with hpq | hps
      · have hq_mem : q ∈ midPrimes5 Y Z := hsub' q (Finset.mem_insert_self q s')
        have hq_prime : Nat.Prime q := (Finset.mem_filter.mp hq_mem).2.2
        have heq : p = q := ((hq_prime.dvd_iff_eq hprime.ne_one).mp hpq).symm
        rwa [heq]
      · exact ih hps (fun x hx => hsub' x (Finset.mem_insert_of_mem hx))
  exact ⟨hd_pos, hd_le, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hpf⟩

lemma midSupport5_card_le (Y Z k : ℕ) : (midSupport5 Y Z k).card ≤ max 1 Z ^ k := by
  have hsub : midSupport5 Y Z k ⊆ Finset.Icc 1 (max 1 Z ^ k) :=
    fun d hd => (midSupport5_props_pub hd).2.2.1
  exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])

lemma midScale5_eq_div {Y Z : ℕ} (hYZ : Y ≤ Z) :
    midScale5 (midPrimes5 Y Z) = modelNorm5 Z / modelNorm5 Y := by
  have hsplit : primes5 Z = primes5 Y ∪ midPrimes5 Y Z := by
    ext p
    simp only [primes5, midPrimes5, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hp5, hpZ⟩, hp⟩
      by_cases hpY : p ≤ Y
      · exact Or.inl ⟨⟨hp5, hpY⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hpZ⟩, hp5, hp⟩
    · rintro (⟨⟨hp5, hpY⟩, hp⟩ | ⟨⟨hpY, hpZ⟩, hp5, hp⟩)
      · exact ⟨⟨hp5, hpY.trans hYZ⟩, hp⟩
      · exact ⟨⟨hp5, hpZ⟩, hp⟩
  have hdisj : Disjoint (primes5 Y) (midPrimes5 Y Z) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  unfold modelNorm5 midScale5
  have hprod_ne : (∏ p ∈ primes5 Y, (1 - ((p : ℝ))⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (primes5_prime hp).2.1
      have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
  rw [hsplit, Finset.prod_union hdisj, mul_inv, div_eq_mul_inv, inv_inv, mul_comm _ (∏ p ∈ primes5 Y, (1 - (p : ℝ)⁻¹)),
      ← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]

private lemma rpow_eventually_ge (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (2 * (N : ℝ)) ^ δ := by
  let M : ℝ := (max 1 C) ^ (1 / δ)
  filter_upwards [eventually_ge_atTop (Nat.ceil M + 1)] with N hN
  have h1 : M ≤ N := (Nat.le_ceil M).trans (by exact_mod_cast (by omega : Nat.ceil M ≤ N))
  have h2 : M ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N by positivity]
  have hp := Real.rpow_le_rpow (by positivity) h2 hδ.le
  have hMeq : M ^ δ = max 1 C := by
    dsimp only [M]
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
  exact (le_max_right 1 C).trans (hMeq ▸ hp)

lemma modelNorm5_Y_cram_eventually :
    ∀ᶠ N : ℕ in atTop,
      Y_cram N ≤ 2 * N ∧ 3 ≤ Y_cram N ∧ Y_cram N ≤ Z_cram N ∧
      modelNorm5 (Y_cram N) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) ∧
      modelNorm5 (Z_cram N) ≤ 60 * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) ∧
      modelNorm5 (z_chen N - 1) ≤ 9000 * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
  obtain ⟨K₀, hK₀100, hMK⟩ := DraftStage1.mertensSecond_K0_quarter
  have hev_mid := midScale5_Z_Y_eventually
  let C_norm : ℝ := modelNorm5 K₀ * Real.exp 1 * (4000000 : ℝ) ^ 2
  have hev_log : ∀ᶠ N : ℕ in atTop,
      K₀ ≤ Y_cram N ∧ Y_cram N ≤ 2 * N ∧ Y_cram N ≤ Z_cram N ∧
      Real.exp 1 ≤ Real.log (2 * (N : ℝ)) ∧
      C_norm ≤ (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) ∧
      (4 : ℝ) ≤ 2 * (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2,
        rpow_eventually_ge (K₀ : ℝ) (by norm_num : (0 : ℝ) < 8 / 100000),
        rpow_eventually_ge C_norm (by norm_num : (0 : ℝ) < 1 / 2000000),
        eventually_ge_atTop (Nat.ceil (Real.exp (Real.exp 1)) + 1)] with N hN2 hK_rpow hC_rpow hExp
    have h4 : (4 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * N)
    have h2N_gt1 : 1 < 2 * (N : ℝ) := by linarith
    have hKY : K₀ ≤ Y_cram N := by
      have hceil : (K₀ : ℝ) ≤ (Y_cram N : ℝ) := hK_rpow.trans (Nat.le_ceil _)
      exact_mod_cast hceil
    have hY2N : Y_cram N ≤ 2 * N := by
      have hY2N_r : (Y_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hlt2 : (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) < 2 * (N : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (2 * (N : ℝ))]
        exact Real.rpow_lt_rpow_of_exponent_lt h2N_gt1 (by norm_num)
      have hlt : (Y_cram N : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hlt_nat : Y_cram N < 2 * N + 1 := by exact_mod_cast hlt
      exact Nat.lt_succ_iff.mp hlt_nat
    have hYZ : Y_cram N ≤ Z_cram N :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le h2N_gt1.le (by norm_num))
    have hlog : Real.exp 1 ≤ Real.log (2 * (N : ℝ)) := by
      have h1' : Real.exp (Real.exp 1) ≤ 2 * (N : ℝ) := by
        have : Real.exp (Real.exp 1) ≤ N :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 1)) ≤ N))
        linarith [show (0 : ℝ) ≤ N by positivity]
      have hl := Real.log_le_log (Real.exp_pos _) h1'
      rwa [Real.log_exp] at hl
    exact ⟨hKY, hY2N, hYZ, hlog, hC_rpow, h4⟩
  filter_upwards [hev_log, hev_mid] with N ⟨hKY, hY2N, hYZ, hlog, hN2, h4⟩ ⟨hZY, hzZ⟩
  let m : ℕ := Nat.ceil (Real.log (Real.log (2 * (N : ℝ))) / Real.log (5 / 4 : ℝ)) + 1
  have hlog54_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hlog54_ge : (1 / 5 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith [show (1 : ℝ) - (5 / 4 : ℝ)⁻¹ = 1 / 5 by norm_num]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hloglog_nn : 0 ≤ Real.log (Real.log (2 * (N : ℝ))) := Real.log_nonneg hlog_ge1
  have hm_ge : Real.log (Real.log (2 * (N : ℝ))) / Real.log (5 / 4 : ℝ) ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (Real.log (Real.log (2 * (N : ℝ))) / Real.log (5 / 4 : ℝ))
    push_cast [m]; linarith
  have h54m_ge : Real.log (2 * (N : ℝ)) ≤ (5 / 4 : ℝ) ^ m := by
    have h1 : Real.log (Real.log (2 * (N : ℝ))) ≤ (m : ℝ) * Real.log (5 / 4 : ℝ) :=
      (div_le_iff₀ hlog54_pos).mp hm_ge
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by linarith), mul_comm (m : ℝ),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5 / 4), Real.rpow_natCast] at h2
    exact h2
  have hK0_log : (1 : ℝ) ≤ Real.log (K₀ : ℝ) := by
    have h3 : (3 : ℝ) < K₀ := by exact_mod_cast (by omega : 3 < K₀)
    have h_e : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) (h_e.trans h3).le
    rwa [Real.log_exp] at hl
  have hY_pow : (Y_cram N : ℝ) ≤ (K₀ : ℝ) ^ ((5 / 4 : ℝ) ^ m) := by
    have hYpos : (0 : ℝ) < Y_cram N := by exact_mod_cast (by omega : 0 < Y_cram N)
    have h1 : Real.log (Y_cram N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hYpos (by exact_mod_cast hY2N)
    have h2 : Real.log (2 * (N : ℝ)) ≤ (5 / 4 : ℝ) ^ m * Real.log (K₀ : ℝ) := by
      nlinarith
    have h3 := Real.exp_le_exp.mpr (h1.trans h2)
    rw [Real.exp_log hYpos] at h3
    rwa [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < K₀), mul_comm]
  have hr := midScale5_ratio_le_of_rpow K₀ m hK₀100 le_rfl hKY hMK hY_pow
  have hm_le : (m : ℝ) ≤ Real.log (Real.log (2 * (N : ℝ))) / Real.log (5 / 4 : ℝ) + 2 := by
    have h1 : (Nat.ceil (Real.log (Real.log (2 * (N : ℝ))) / Real.log (5 / 4 : ℝ)) : ℝ) <
        Real.log (Real.log (2 * (N : ℝ))) / Real.log (5 / 4 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hloglog_nn hlog54_pos.le)
    push_cast [m]; linarith
  have hm_le2 : (m : ℝ) ≤ 5 * Real.log (Real.log (2 * (N : ℝ))) + 2 := by
    have hdiv : Real.log (Real.log (2 * (N : ℝ))) / Real.log (5 / 4 : ℝ) ≤
        5 * Real.log (Real.log (2 * (N : ℝ))) := by
      rw [div_le_iff₀ hlog54_pos]; nlinarith
    linarith
  have hexp_le : Real.exp (102 / 100 * ((m : ℝ) / 4)) ≤ Real.exp 1 * (Real.log (2 * (N : ℝ))) ^ 2 := by
    have harg : 102 / 100 * ((m : ℝ) / 4) ≤ 1 + 2 * Real.log (Real.log (2 * (N : ℝ))) := by linarith
    calc Real.exp (102 / 100 * ((m : ℝ) / 4))
        ≤ Real.exp (1 + 2 * Real.log (Real.log (2 * (N : ℝ)))) := Real.exp_le_exp.mpr harg
      _ = Real.exp 1 * Real.exp (((2 : ℕ) : ℝ) * Real.log (Real.log (2 * (N : ℝ)))) := by
          rw [Real.exp_add]; norm_num
      _ = Real.exp 1 * (Real.log (2 * (N : ℝ))) ^ 2 := by
          congr 1; rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have h2N_gt1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have h2N_pos : (0 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have hlog_bd : (Real.log (2 * (N : ℝ))) ^ 2 ≤ (4000000 : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := by
    have h1 : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 4000000 : ℝ) / (1 / 4000000 : ℝ) :=
      log_le_rpow_const h2N_gt1 (by norm_num)
    have h2 : Real.log (2 * (N : ℝ)) ≤ 4000000 * (2 * (N : ℝ)) ^ (1 / 4000000 : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) h2 2
    rw [mul_pow, sq ((2 * (N : ℝ)) ^ (1 / 4000000 : ℝ)), ← Real.rpow_add (by linarith : 0 < 2 * (N : ℝ))] at hsq
    exact hsq.trans_eq (by congr 2; norm_num)
  have hmodY : modelNorm5 (Y_cram N) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    have hmKpos := modelNorm5_pos K₀
    have hdiv := (div_le_iff₀ hmKpos).mp hr
    calc modelNorm5 (Y_cram N) ≤ Real.exp (102 / 100 * ((m : ℝ) / 4)) * modelNorm5 K₀ := hdiv
      _ ≤ (Real.exp 1 * (Real.log (2 * (N : ℝ))) ^ 2) * modelNorm5 K₀ :=
          mul_le_mul_of_nonneg_right hexp_le hmKpos.le
      _ ≤ (Real.exp 1 * ((4000000 : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ))) * modelNorm5 K₀ := by
          gcongr
      _ = C_norm * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := by dsimp only [C_norm]; ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) :=
          mul_le_mul_of_nonneg_right hN2 (Real.rpow_nonneg h2N_pos _)
      _ = (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
  have hmodZ : modelNorm5 (Z_cram N) ≤ 60 * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    have hmYpos := modelNorm5_pos (Y_cram N)
    have h1 := (div_le_iff₀ hmYpos).mp hZY
    nlinarith [modelNorm5_pos (Y_cram N)]
  have hmodz : modelNorm5 (z_chen N - 1) ≤ 9000 * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    have hmZpos := modelNorm5_pos (Z_cram N)
    have h1 := (div_le_iff₀ hmZpos).mp hzZ
    nlinarith [modelNorm5_pos (Z_cram N)]
  exact ⟨hY2N, by omega, hYZ, hmodY, hmodZ, hmodz⟩

private lemma div_prime_inv_sum_le (s : Finset ℕ) (B p : ℕ) (hp_pos : 0 < p)
    (hs : ∀ d ∈ s, 1 ≤ d ∧ d ≤ max 1 B ∧ p ∣ d) :
    ∑ d ∈ s, (1 : ℝ) / d ≤ (1 / (p : ℝ)) * (1 + Real.log (max 1 B : ℕ)) := by
  let f : ℕ → ℕ := fun d => d / p
  have hf_inj : ∀ d₁ ∈ s, ∀ d₂ ∈ s, f d₁ = f d₂ → d₁ = d₂ := fun d₁ h1 d₂ h2 heq => by
    calc d₁ = p * f d₁ := (Nat.mul_div_cancel' (hs d₁ h1).2.2).symm
      _ = p * f d₂ := congrArg (p * ·) heq
      _ = d₂ := Nat.mul_div_cancel' (hs d₂ h2).2.2
  have hf_mem : ∀ d ∈ s, f d ∈ Finset.Icc 1 (max 1 B) := fun d hd => by
    have hprops := hs d hd
    exact Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hprops.1 hprops.2.2) hp_pos, (Nat.div_le_self d p).trans hprops.2.1⟩
  have hsum_eq : ∑ d ∈ s, (1 : ℝ) / d = ∑ d ∈ s, (1 / (p : ℝ)) * ((1 : ℝ) / f d) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hmul : (d : ℝ) = (p : ℝ) * (f d : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (hs d hd).2.2).symm
    rw [hmul, one_div_mul_one_div_rev]; ring
  rw [hsum_eq, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : ∑ d ∈ s, (1 : ℝ) / f d = ∑ q ∈ s.image f, (1 : ℝ) / q :=
    (Finset.sum_image (f := fun q : ℕ => (1 : ℝ) / (q : ℝ)) (g := f)
      (fun d₁ h1 d₂ h2 heq => hf_inj d₁ h1 d₂ h2 heq)).symm
  have h2 : ∑ q ∈ s.image f, (1 : ℝ) / q ≤ ∑ q ∈ Finset.Icc 1 (max 1 B), (1 : ℝ) / q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem) (fun _ _ _ => by positivity)
  have hinv := inv_sum_Icc_le_one_add_log (max 1 B)
  have hmax : max 1 (max 1 B) = max 1 B := max_eq_right (le_max_left 1 B)
  rw [hmax] at hinv
  exact h1.trans_le (h2.trans hinv)

private lemma band_multiple_mass_pub {Y Z k p : ℕ} (hp : p ∈ midPrimes5 Y Z) :
    ∑ d ∈ (midSupport5 Y Z k).filter (fun d => p ∣ d), (1 : ℝ) / d ≤
      (1 / (p : ℝ)) * (1 + Real.log ((max 1 Z ^ k : ℕ) : ℝ)) := by
  have hp_pos : 0 < p := ((Finset.mem_filter.mp hp).2.2).pos
  have hpow1 : 1 ≤ max 1 Z ^ k := Nat.one_le_pow k (max 1 Z) (le_max_left 1 Z)
  have hle := div_prime_inv_sum_le ((midSupport5 Y Z k).filter (fun d => p ∣ d)) (max 1 Z ^ k) p hp_pos
    fun d hd => by
      have hmem := Finset.mem_filter.mp hd
      have hprops := midSupport5_props_pub hmem.1
      exact ⟨hprops.1, hprops.2.1.trans (le_max_right 1 _), hmem.2⟩
  rwa [max_eq_right hpow1] at hle

private lemma coprimeMiddleMean_sub_le (Y Z k₁ k₂ : ℕ) (hY : 3 ≤ Y) :
    |middleMean5 Y Z k₁ * middleMean5 Y Z k₂ - coprimeMiddleMean Y Z k₁ k₂| ≤
      (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) * (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) / (Y : ℝ) := by
  let S₁ := midSupport5 Y Z k₁
  let S₂ := midSupport5 Y Z k₂
  let P := midPrimes5 Y Z
  unfold middleMean5 coprimeMiddleMean
  change |(∑ d₁ ∈ S₁, midSign5 d₁ / ↑d₁) * (∑ d₂ ∈ S₂, midSign5 d₂ / ↑d₂) -
      ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂, if d₁.Coprime d₂ then midSign5 d₁ * midSign5 d₂ / ↑(d₁ * d₂) else 0| ≤ _
  rw [Finset.sum_mul]
  have hsum_eq : (∑ d₁ ∈ S₁, (midSign5 d₁ / ↑d₁) * ∑ d₂ ∈ S₂, midSign5 d₂ / ↑d₂) -
      (∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        if d₁.Coprime d₂ then midSign5 d₁ * midSign5 d₂ / ↑(d₁ * d₂) else 0) =
      ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        if d₁.Coprime d₂ then 0 else midSign5 d₁ * midSign5 d₂ / ((d₁ : ℝ) * (d₂ : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    split_ifs with hc
    · push_cast; field_simp; ring
    · simp [div_mul_div_comm]
  rw [hsum_eq]
  have habs1 : |∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        if d₁.Coprime d₂ then 0 else midSign5 d₁ * midSign5 d₂ / ((d₁ : ℝ) * (d₂ : ℝ))| ≤
      ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        if d₁.Coprime d₂ then 0 else (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ => ?_)
    split_ifs
    · simp
    · have hs1 : |midSign5 d₁| = 1 := by unfold midSign5; split_ifs <;> simp
      have hs2 : |midSign5 d₂| = 1 := by unfold midSign5; split_ifs <;> simp
      rw [abs_div, abs_mul, hs1, hs2, one_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg d₁), abs_of_nonneg (Nat.cast_nonneg d₂)]
  have hrewrite : (∑ p ∈ P,
        (∑ d₁ ∈ S₁.filter (fun d => p ∣ d), (1 : ℝ) / d₁) *
        (∑ d₂ ∈ S₂.filter (fun d => p ∣ d), (1 : ℝ) / d₂)) =
      ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        (∑ p ∈ P, if p ∣ d₁ ∧ p ∣ d₂ then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) := by
    calc _ = ∑ p ∈ P, ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
            if p ∣ d₁ ∧ p ∣ d₂ then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => ?_
          by_cases h1 : p ∣ d₁ <;> by_cases h2 : p ∣ d₂ <;> simp [h1, h2]; ring
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
  have hprime_cover : ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
        (if d₁.Coprime d₂ then (0 : ℝ) else (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) ≤
      ∑ p ∈ P,
        (∑ d₁ ∈ S₁.filter (fun d => p ∣ d), (1 : ℝ) / d₁) *
        (∑ d₂ ∈ S₂.filter (fun d => p ∣ d), (1 : ℝ) / d₂) := by
    rw [hrewrite]
    refine Finset.sum_le_sum fun d₁ hd1 => Finset.sum_le_sum fun d₂ hd2 => ?_
    split_ifs with hcop
    · exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
    · have hg_gt1 : 1 < Nat.gcd d₁ d₂ := by
        rw [Nat.Coprime] at hcop; have hpos := Nat.gcd_pos_of_pos_left d₂ (midSupport5_props_pub hd1).1; omega
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d₁ d₂ ≠ 1)
      have hp1 : p ∣ d₁ := hp_dvd.trans (Nat.gcd_dvd_left d₁ d₂)
      have hp2 : p ∣ d₂ := hp_dvd.trans (Nat.gcd_dvd_right d₁ d₂)
      have hpf : p ∈ P :=
        (midSupport5_props_pub hd1).2.2.2 p
          (Nat.mem_primeFactors.mpr ⟨hp_prime, hp1, Nat.pos_iff_ne_zero.mp (midSupport5_props_pub hd1).1⟩)
      have hsingle : (if p ∣ d₁ ∧ p ∣ d₂ then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0) ≤
          ∑ q ∈ P, if q ∣ d₁ ∧ q ∣ d₂ then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0 :=
        Finset.single_le_sum (s := P)
          (f := fun q => if q ∣ d₁ ∧ q ∣ d₂ then (1 : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) else 0)
          (fun q _ => by split_ifs <;> positivity) hpf
      simpa [hp1, hp2] using hsingle
  have hprod_p : ∑ p ∈ P,
        (∑ d₁ ∈ S₁.filter (fun d => p ∣ d), (1 : ℝ) / d₁) *
        (∑ d₂ ∈ S₂.filter (fun d => p ∣ d), (1 : ℝ) / d₂) ≤
      ((1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) * (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ))) *
        ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hb1 := band_multiple_mass_pub (k := k₁) hp
    have hb2 := band_multiple_mass_pub (k := k₂) hp
    have h12 : (∑ d₁ ∈ S₁.filter (fun d => p ∣ d), (1 : ℝ) / d₁) *
          (∑ d₂ ∈ S₂.filter (fun d => p ∣ d), (1 : ℝ) / d₂) ≤
        ((1 / (p : ℝ)) * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ))) *
          ((1 / (p : ℝ)) * (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ))) :=
      mul_le_mul hb1 hb2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    exact h12.trans_eq (by ring)
  have hsum_sq : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (Y : ℝ) := by
    have hsub : P ⊆ Finset.Ioc Y Z := fun p hp => (Finset.mem_filter.mp hp).1
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (inv_sq_sum_Ioc_le_inv (by omega))
  have hL_nn : 0 ≤ (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) * (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (max 1 Z ^ k₁ : ℕ) := by exact_mod_cast Nat.one_le_pow k₁ (max 1 Z) (le_max_left 1 Z)
    have h2 : (1 : ℝ) ≤ (max 1 Z ^ k₂ : ℕ) := by exact_mod_cast Nat.one_le_pow k₂ (max 1 Z) (le_max_left 1 Z)
    exact mul_nonneg (by linarith [Real.log_nonneg h1]) (by linarith [Real.log_nonneg h2])
  have h4 := mul_le_mul_of_nonneg_left hsum_sq hL_nn
  have h13 := (habs1.trans hprime_cover).trans hprod_p
  exact h13.trans (h4.trans_eq (by ring))

lemma coprimeMiddleMean_approx_one {Y Z k₁ k₂ : ℕ} (hY : 3 ≤ Y) :
    let M := midScale5 (midPrimes5 Y Z)
    |M ^ 2 * coprimeMiddleMean Y Z k₁ k₂ - 1| ≤
      M ^ 3 / (2 : ℝ) ^ (k₁ + 1) + M ^ 3 / (2 : ℝ) ^ (k₂ + 1) +
        (M ^ 3 / (2 : ℝ) ^ (k₁ + 1)) * (M ^ 3 / (2 : ℝ) ^ (k₂ + 1)) +
        M ^ 2 * ((1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
          (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) / (Y : ℝ)) := by
  intro M
  have hM_nn : 0 ≤ M := (midScale5_pos _ fun p hp => by
    have := (Finset.mem_filter.mp hp).2.1; omega).le
  have hm1 := middle_unrestricted_mean Y Z k₁
  have hm2 := middle_unrestricted_mean Y Z k₂
  dsimp only at hm1 hm2
  set e₁ := M ^ 3 / (2 : ℝ) ^ (k₁ + 1)
  set e₂ := M ^ 3 / (2 : ℝ) ^ (k₂ + 1)
  set a₁ := M * middleMean5 Y Z k₁
  set a₂ := M * middleMean5 Y Z k₂
  have hprod_unr : |a₁ * a₂ - 1| ≤ e₁ + e₂ + e₁ * e₂ := by
    have hsplit : a₁ * a₂ - 1 = (a₁ - 1) * (a₂ - 1) + (a₁ - 1) + (a₂ - 1) := by ring
    rw [hsplit]
    have h1 := (abs_add_le ((a₁ - 1) * (a₂ - 1) + (a₁ - 1)) (a₂ - 1)).trans
      (add_le_add (abs_add_le ((a₁ - 1) * (a₂ - 1)) (a₁ - 1)) le_rfl)
    rw [abs_mul] at h1
    have h12 : |a₁ - 1| * |a₂ - 1| ≤ e₁ * e₂ :=
      mul_le_mul hm1 hm2 (abs_nonneg _) (by positivity)
    linarith
  have hcop_diff := coprimeMiddleMean_sub_le Y Z k₁ k₂ hY
  have hmain_eq : M ^ 2 * coprimeMiddleMean Y Z k₁ k₂ - 1 =
      (a₁ * a₂ - 1) - M ^ 2 * (middleMean5 Y Z k₁ * middleMean5 Y Z k₂ - coprimeMiddleMean Y Z k₁ k₂) := by
    dsimp only [a₁, a₂]; ring
  rw [hmain_eq]
  have hsub := abs_sub (a₁ * a₂ - 1) (M ^ 2 * (middleMean5 Y Z k₁ * middleMean5 Y Z k₂ - coprimeMiddleMean Y Z k₁ k₂))
  rw [abs_mul, abs_of_nonneg (sq_nonneg M)] at hsub
  have h2 := mul_le_mul_of_nonneg_left hcop_diff (sq_nonneg M)
  have hcomb : |a₁ * a₂ - 1| + M ^ 2 * |middleMean5 Y Z k₁ * middleMean5 Y Z k₂ - coprimeMiddleMean Y Z k₁ k₂| ≤
      e₁ + e₂ + e₁ * e₂ + M ^ 2 * ((1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
        (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) / (Y : ℝ)) := add_le_add
      hprod_unr h2
  exact hsub.trans hcomb

private lemma fourier_term2_core (N D Z Y k₁ k₂ win : ℕ)
    (hk₁ : k₁ ≤ 77) (hk₂ : k₂ ≤ 77) (hD_pos : 0 < D)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (hD_lim : (D : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ))
    (hZ_le : (Z : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ))
    (hZ_16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ))
    (hY_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y : ℝ) + 1)
    (hmodY : modelNorm5 Y ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ))
    (hlog4' : (4 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (3 / 1000000 : ℝ)) :
    modelNorm5 Y ^ 2 * (((2 * N - win : ℕ) : ℝ) *
      ((1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
        (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2 / ((Y : ℝ) + 1))) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ) := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hD_log : 1 + Real.log (D : ℝ) ≤ 1 + Real.log (2 * (N : ℝ)) := by
    have hD_le : (D : ℝ) ≤ 2 * (N : ℝ) := hD_lim.trans (by
      calc (2 * (N : ℝ)) ^ (1 / 100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        _ = 2 * (N : ℝ) := Real.rpow_one _)
    have hDp : (0 : ℝ) < D := by exact_mod_cast hD_pos
    linarith [Real.log_le_log hDp hD_le]
  have hD_nn : 0 ≤ 1 + Real.log (D : ℝ) := by
    have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD_pos
    linarith [Real.log_nonneg h1]
  have hZ1 : Z ≤ 2 * N := by
    have h2N10 : (16 : ℝ) ≤ 2 * (N : ℝ) := hZ_16.trans (by
      calc (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        _ = 2 * (N : ℝ) := Real.rpow_one _)
    have hr1 : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hsq_pos : 4 ≤ Real.sqrt (2 * (N : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2sqrt : 2 * Real.sqrt (2 * (N : ℝ)) ≤ 2 * (N : ℝ) := by
      have hsq := Real.sq_sqrt h2N_pos.le
      nlinarith
    have hr_le : 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ 2 * (N : ℝ) := by
      have heq := Real.sqrt_eq_rpow (2 * (N : ℝ))
      linarith
    exact_mod_cast (show (Z : ℝ) ≤ 2 * (N : ℝ) from hZ_le.trans hr_le)
  have hZ_2N : (max 1 Z : ℝ) ≤ 2 * (N : ℝ) := by
    exact max_le h2N1 (by exact_mod_cast hZ1)
  have hBk_log : ∀ k ≤ 77, 0 ≤ 1 + Real.log ((max 1 Z ^ k : ℕ) : ℝ) ∧
      1 + Real.log ((max 1 Z ^ k : ℕ) : ℝ) ≤ 77 * (1 + Real.log (2 * (N : ℝ))) := fun k hk => by
    have hge1_nat : 1 ≤ max 1 Z ^ k := Nat.one_le_pow k (max 1 Z) (le_max_left 1 Z)
    have hge1 : (1 : ℝ) ≤ (max 1 Z ^ k : ℕ) := by exact_mod_cast hge1_nat
    have hB_pow : ((max 1 Z ^ k : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (77 : ℕ) := by
      push_cast
      exact (pow_le_pow_left₀ (by positivity) hZ_2N k).trans (pow_le_pow_right₀ h2N1 hk)
    have hlogB : Real.log ((max 1 Z ^ k : ℕ) : ℝ) ≤ 77 * Real.log (2 * (N : ℝ)) := by
      have hl := Real.log_le_log (by linarith) hB_pow
      rwa [Real.log_pow] at hl
    have hlogN_nn := Real.log_nonneg h2N1
    exact ⟨by linarith [Real.log_nonneg hge1], by linarith⟩
  have hB1l := hBk_log k₁ hk₁
  have hB2l := hBk_log k₂ hk₂
  have hlogN1_nn : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by linarith [Real.log_nonneg h2N1]
  have hlogs_mul : (1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
        (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2 ≤
      ((77 : ℝ) ^ 2 * 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4 := by
    have hsqD : (1 + Real.log (D : ℝ)) ^ 2 ≤ (1 + Real.log (2 * (N : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hD_nn hD_log 2
    have h12 : (1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) ≤
        (1 + Real.log (2 * (N : ℝ))) ^ 2 * (77 * (1 + Real.log (2 * (N : ℝ)))) :=
      mul_le_mul hsqD hB1l.2 hB1l.1 (pow_nonneg hlogN1_nn 2)
    have h123 : (1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
          (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) ≤
        (1 + Real.log (2 * (N : ℝ))) ^ 2 * (77 * (1 + Real.log (2 * (N : ℝ)))) *
          (77 * (1 + Real.log (2 * (N : ℝ)))) :=
      mul_le_mul h12 hB2l.2 hB2l.1 (mul_nonneg (pow_nonneg hlogN1_nn 2) (by linarith))
    linarith
  have hwin_le : ((2 * N - win : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sub_le (2 * N) win
  have hfrac : ((2 * N - win : ℕ) : ℝ) / ((Y : ℝ) + 1) ≤ 2 * (2 * (N : ℝ)) ^ (1 - 8 / 100000 : ℝ) := by
    calc ((2 * N - win : ℕ) : ℝ) / ((Y : ℝ) + 1)
        ≤ (2 * (N : ℝ)) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) :=
          div_le_div₀ h2N_pos.le hwin_le (by positivity) hY_ge
      _ = 2 * ((2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) := by ring
      _ = 2 * (2 * (N : ℝ)) ^ (1 - 8 / 100000 : ℝ) := by
          congr 1; nth_rw 1 [← Real.rpow_one (2 * (N : ℝ))]; rw [← Real.rpow_sub h2N_pos]
  have hmodY2 : modelNorm5 Y ^ 2 ≤ (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by
    have h1 := pow_le_pow_left₀ (modelNorm5_pos Y).le hmodY 2
    rw [sq ((2 * (N : ℝ)) ^ (1 / 1000000 : ℝ)), ← Real.rpow_add h2N_pos] at h1
    exact h1.trans_eq (by congr 1; norm_num)
  have hm1 : modelNorm5 Y ^ 2 * (((2 * N - win : ℕ) : ℝ) / ((Y : ℝ) + 1)) ≤
      (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (1 - 8 / 100000 : ℝ)) :=
    mul_le_mul hmodY2 hfrac (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)
  have hlogs_nn : 0 ≤ (1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
      (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD_nn 2) hB1l.1) hB2l.1) (by norm_num)
  calc modelNorm5 Y ^ 2 * (((2 * N - win : ℕ) : ℝ) *
        ((1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
          (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2 / ((Y : ℝ) + 1)))
      = (modelNorm5 Y ^ 2 * (((2 * N - win : ℕ) : ℝ) / ((Y : ℝ) + 1))) *
          ((1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
            (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2) := by ring
    _ ≤ ((2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (1 - 8 / 100000 : ℝ))) *
          (((77 : ℝ) ^ 2 * 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4) :=
        mul_le_mul hm1 hlogs_mul hlogs_nn (by positivity)
    _ = ((4 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4) *
          ((2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 8 / 100000 : ℝ)) := by ring
    _ ≤ ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (3 / 1000000 : ℝ)) *
          ((2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 8 / 100000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog4' (by positivity)
    _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]
        congr 2; norm_num

lemma presieved_middle_fourier_bound :
    ∀ᶠ N : ℕ in atTop, ∀ (bb : BlockBrun5 (Y_cram N)), (bb.D_lim : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) →
      ∀ {k₁ k₂ c : ℕ}, k₁ ≤ 77 → k₂ ≤ 77 →
        ∀ θ : ℝ, ‖realFourier (winI N)
          (centeredMiddleProd bb.toPreSieveSpec true true (Y_cram N) (Z_cram N) k₁ k₂ c) θ‖ ≤
            (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ) := by
  let C₁ : ℝ := (18 * (2 : ℝ) ^ 154) ^ 2 * 2 ^ 155
  let C₂ : ℝ := 4 * (77 : ℝ) ^ 2 * (2000001 : ℝ) ^ 4 * 2
  have hev_const : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ 2 * (N : ℝ) ∧
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y_cram N : ℝ) + 1 ∧
      (Z_cram N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ∧
      C₁ ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) ∧
      (4 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤
        (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (3 / 1000000 : ℝ) ∧
      (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, rpow_eventually_ge C₁ (by norm_num : (0 : ℝ) < 1 / 1000),
        rpow_eventually_ge C₂ (by norm_num : (0 : ℝ) < 1 / 1000000),
        rpow_eventually_ge 16 (by norm_num : (0 : ℝ) < 20 / 10000)] with N hN2 hc1 hc2 hZ_16
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hY_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y_cram N : ℝ) + 1 := by
      have h1 : (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y_cram N : ℝ) := Nat.le_ceil _
      linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) by positivity]
    have hZ_le : (Z_cram N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by
      have h1 : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    have hlog4' : (4 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤
        (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (3 / 1000000 : ℝ) := by
      have hlog1 : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) * 2000000 := by
        have := log_le_rpow_const h2N1 (by norm_num : (0 : ℝ) < 1 / 2000000)
        linarith
      have hsum : 1 + Real.log (2 * (N : ℝ)) ≤ 2000001 * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := by
        have hr1 : 1 ≤ (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      have hp4 : (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤
          (2000001 : ℝ) ^ 4 * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by
        have h4s := pow_le_pow_left₀ (by have := Real.log_nonneg h2N1; positivity) hsum 4
        rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul (by linarith)] at h4s
        exact h4s.trans_eq (by congr 2; norm_num)
      calc (4 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4
          ≤ (4 * (77 : ℝ) ^ 2) * ((2000001 : ℝ) ^ 4 * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * (C₂ * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ)) := by dsimp only [C₂]; ring
        _ ≤ (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (3 / 1000000 : ℝ) := by
            congr 1; rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
    exact ⟨h2N1, hY_ge, hZ_le, hc1, hlog4', hZ_16⟩
  have hev_t1 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) * (2 * (N : ℝ)) ^ (0.986 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ) := by
    have hdiff : (0 : ℝ) < (1 - 75 / 1000000 : ℝ) - 0.986 := by norm_num
    filter_upwards [eventually_ge_atTop 1, rpow_eventually_ge 4 hdiff] with N hN1 hp
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    calc (4 : ℝ) * (2 * (N : ℝ)) ^ (0.986 : ℝ)
        ≤ (2 * (N : ℝ)) ^ ((1 - 75 / 1000000 : ℝ) - 0.986) * (2 * (N : ℝ)) ^ (0.986 : ℝ) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 1; ring
  filter_upwards [modelNorm5_Y_cram_eventually, hev_const, hev_t1] with
    N ⟨hY2N, hY3, hYZ, hmodY, _, _⟩ ⟨h2N1, hY_ge, hZ_le, hc1', hlog4', hZ_16⟩ ht1
  intro bb hD_lim k₁ k₂ c hk₁ hk₂ θ
  have hps := presieved_middle_finite hY3 bb.toPreSieveSpec rfl rfl (Z := Z_cram N) (k₁ := k₁) (k₂ := k₂)
    (c := c) (l := winLo N) (u := 2 * N) θ
  dsimp only [winI] at *
  let Y := Y_cram N
  let Z := Z_cram N
  let ps := bb.toPreSieveSpec
  let D := ps.D_lim
  let B₁ := max 1 Z ^ k₁
  let B₂ := max 1 Z ^ k₂
  have hD_eq : D = bb.D_lim := rfl
  have hsupp_card : ((ps.supp true).card : ℝ) ≤ D := by
    have hsub : ps.supp true ⊆ Finset.Icc 1 D := fun d hd => by
      have hp := ps.supp_props true d hd
      exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
  have hm1_card : ((midSupport5 Y Z k₁).card : ℝ) ≤ B₁ := by exact_mod_cast midSupport5_card_le Y Z k₁
  have hm2_card : ((midSupport5 Y Z k₂).card : ℝ) ≤ B₂ := by exact_mod_cast midSupport5_card_le Y Z k₂
  have hBk_pow_le : ∀ k ≤ 77, ((max 1 Z ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (77 * 20 / 10000 : ℝ) := by
    intro k hk
    have hZ_m : (max 1 Z : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by
        have := Real.one_le_rpow h2N1 (by norm_num : (0 : ℝ) ≤ 20 / 10000); linarith
      exact max_le h1 hZ_le
    have hpow2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 77 := pow_le_pow_right₀ (by norm_num) hk
    have hge1 : 1 ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    have hpowN : ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ k ≤ ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ 77 :=
      pow_le_pow_right₀ hge1 hk
    have hrpow77 : ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ (77 : ℕ) =
        (2 * (N : ℝ)) ^ (77 * 20 / 10000 : ℝ) := by
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) 77, ← Real.rpow_mul (by linarith)]
      congr 1; norm_num
    calc ((max 1 Z ^ k : ℕ) : ℝ) = (max 1 Z : ℝ) ^ k := by push_cast; rfl
      _ ≤ (2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hZ_m k
      _ = (2 : ℝ) ^ k * ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ 77 * ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ 77 :=
          mul_le_mul hpow2 hpowN (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (77 * 20 / 10000 : ℝ) := by rw [hrpow77]
  have hB1_le := hBk_pow_le k₁ hk₁
  have hB2_le := hBk_pow_le k₂ hk₂
  have hterm1 : modelNorm5 Y ^ 2 * (2 * ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 *
        ((ps.supp true).card : ℝ) * ((ps.supp true).card : ℝ) *
        ((midSupport5 Y Z k₁).card : ℝ) * ((midSupport5 Y Z k₂).card : ℝ)) ≤
      (2 * (N : ℝ)) ^ (0.986 : ℝ) := by
    have hD2 : (D : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by simpa [hD_eq] using hD_lim
    have hprod_B : (B₁ : ℝ) * (B₂ : ℝ) ≤ (2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ) := by
      calc (B₁ : ℝ) * (B₂ : ℝ)
          ≤ ((2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (77 * 20 / 10000 : ℝ)) *
              ((2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (77 * 20 / 10000 : ℝ)) :=
            mul_le_mul hB1_le hB2_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ 154 * ((2 * (N : ℝ)) ^ (77 * 20 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (77 * 20 / 10000 : ℝ)) := by ring
        _ = (2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ) := by
            congr 1; rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    have hH_le : ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ≤
        (18 * (2 : ℝ) ^ 154) * (2 * (N : ℝ)) ^ (2 / 100 + 308 / 1000 : ℝ) := by
      push_cast
      have hDD : (D : ℝ) * (D : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 100 : ℝ) := by
        calc (D : ℝ) * (D : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) :=
              mul_le_mul hD2 hD2 (by positivity) (by positivity)
          _ = (2 * (N : ℝ)) ^ (2 / 100 : ℝ) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      calc 18 * (D : ℝ) * (D : ℝ) * (B₁ : ℝ) * (B₂ : ℝ)
          = 18 * ((D : ℝ) * (D : ℝ)) * ((B₁ : ℝ) * (B₂ : ℝ)) := by ring
        _ ≤ 18 * (2 * (N : ℝ)) ^ (2 / 100 : ℝ) * ((2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ)) := by
            gcongr
        _ = (18 * (2 : ℝ) ^ 154) * ((2 * (N : ℝ)) ^ (2 / 100 : ℝ) * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ)) := by ring
        _ = (18 * (2 : ℝ) ^ 154) * (2 * (N : ℝ)) ^ (2 / 100 + 308 / 1000 : ℝ) := by
            congr 1; rw [← Real.rpow_add (by positivity)]
    have hbody : 2 * ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 *
          ((ps.supp true).card : ℝ) * ((ps.supp true).card : ℝ) *
          ((midSupport5 Y Z k₁).card : ℝ) * ((midSupport5 Y Z k₂).card : ℝ) ≤
        ((18 * (2 : ℝ) ^ 154) ^ 2 * 2 ^ 155) * (2 * (N : ℝ)) ^ (0.984 : ℝ) := by
      calc _ ≤ 2 * ((18 * (2 : ℝ) ^ 154) * (2 * (N : ℝ)) ^ (2 / 100 + 308 / 1000 : ℝ)) ^ 2 *
              (2 * (N : ℝ)) ^ (1 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) *
              ((2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ)) := by
            have hD1 : ((ps.supp true).card : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := hsupp_card.trans hD2
            have hm12 : ((midSupport5 Y Z k₁).card : ℝ) * ((midSupport5 Y Z k₂).card : ℝ) ≤
                (2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ) :=
              (mul_le_mul hm1_card hm2_card (by positivity) (by positivity)).trans hprod_B
            calc _ = 2 * ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 *
                    ((ps.supp true).card : ℝ) * ((ps.supp true).card : ℝ) *
                    (((midSupport5 Y Z k₁).card : ℝ) * ((midSupport5 Y Z k₂).card : ℝ)) := by ring
              _ ≤ 2 * ((18 * (2 : ℝ) ^ 154) * (2 * (N : ℝ)) ^ (2 / 100 + 308 / 1000 : ℝ)) ^ 2 *
                    (2 * (N : ℝ)) ^ (1 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) *
                    ((2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ)) := by gcongr
        _ = ((18 * (2 : ℝ) ^ 154) ^ 2 * 2 ^ 155) *
              (((2 * (N : ℝ)) ^ (2 / 100 + 308 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (2 / 100 + 308 / 1000 : ℝ)) *
                (2 * (N : ℝ)) ^ (1 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) *
                (2 * (N : ℝ)) ^ (308 / 1000 : ℝ)) := by ring
        _ = ((18 * (2 : ℝ) ^ 154) ^ 2 * 2 ^ 155) * (2 * (N : ℝ)) ^ (0.984 : ℝ) := by
            congr 1
            repeat rw [← Real.rpow_add (by positivity)]
            congr 1; norm_num
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have hmodY2 : modelNorm5 Y ^ 2 ≤ (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (modelNorm5_pos Y).le hmodY 2
      rw [sq ((2 * (N : ℝ)) ^ (1 / 1000000 : ℝ)), ← Real.rpow_add h2N_pos] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    calc modelNorm5 Y ^ 2 * _
        ≤ (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) * (C₁ * (2 * (N : ℝ)) ^ (0.984 : ℝ)) :=
          mul_le_mul hmodY2 hbody (by positivity) (by positivity)
      _ ≤ (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (0.984 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1' (by positivity)) (by positivity)
      _ = (2 * (N : ℝ)) ^ (2 / 1000000 + 1 / 1000 + 0.984 : ℝ) := by
          repeat rw [← Real.rpow_add h2N_pos]
          congr 1; ring
      _ ≤ (2 * (N : ℝ)) ^ (0.986 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hterm2 : modelNorm5 Y ^ 2 * (((2 * N - winLo N : ℕ) : ℝ) *
        ((1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log (B₁ : ℝ)) * (1 + Real.log (B₂ : ℝ)) * 2 / ((Y : ℝ) + 1))) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ) :=
    fourier_term2_core N D Z Y k₁ k₂ (winLo N) hk₁ hk₂ bb.D_lim_pos h2N1 hD_lim hZ_le hZ_16 hY_ge hmodY hlog4'
  have ht1_half : (2 * (N : ℝ)) ^ (0.986 : ℝ) ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ) := by
    linarith [ht1, show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (0.986 : ℝ) by positivity]
  have hcomb : modelNorm5 Y ^ 2 * (2 * ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 *
          ((ps.supp true).card : ℝ) * ((ps.supp true).card : ℝ) *
          ((midSupport5 Y Z k₁).card : ℝ) * ((midSupport5 Y Z k₂).card : ℝ) +
        ((2 * N - winLo N : ℕ) : ℝ) *
          ((1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log (B₁ : ℝ)) * (1 + Real.log (B₂ : ℝ)) * 2 / ((Y : ℝ) + 1))) ≤
      (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ) := by
    rw [mul_add]; linarith
  exact hps.trans (le_of_eq_of_le (by ring) hcomb)

private lemma piFinset_Tu_card_le {Y : ℕ} (bb : BlockBrun5 Y) :
    (Fintype.piFinset (fun i : bb.ι => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i))).card ≤ bb.D_lim := by
  let T_u : bb.ι → Finset (Finset ℕ) := fun i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)
  let Φ : (bb.ι → Finset ℕ) → ℕ := fun f => ∏ i : bb.ι, ∏ p ∈ f i, p
  have hmem : ∀ f ∈ Fintype.piFinset T_u, Φ f ∈ Finset.Icc 1 bb.D_lim := fun f hf => by
    have hfi : ∀ i : bb.ι, f i ⊆ bb.P i ∧ (f i).card ≤ 2 * bb.r i := fun i => by
      have hi := (Fintype.mem_piFinset.mp hf) i
      exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
    have hpos : 1 ≤ Φ f := Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun p hp =>
        (primes5_prime (bb.block_primes i p ((hfi i).1 hp))).1.ne_zero
    exact Finset.mem_Icc.mpr ⟨hpos, bb.prod_le_D_lim f hfi⟩
  exact (Finset.card_le_card_of_injOn Φ hmem bb.pi_inj).trans (by simp [Nat.card_Icc])

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s'))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma block_upper_prod_ge_ind {Y : ℕ} (bb : BlockBrun5 Y) (n : ℕ) :
    (if ∀ p ∈ primes5 Y, ¬p ∣ n then (1 : ℝ) else 0) ≤
      ∏ i : bb.ι, upperBlock (bb.P i) (2 * bb.r i) n := by
  have hpr : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p := fun i p hp => (primes5_prime (bb.block_primes i p hp)).1
  have hU_nn : ∀ i : bb.ι, 0 ≤ upperBlock (bb.P i) (2 * bb.r i) n := fun i =>
    (upperBlock_props (bb.P i) (hpr i) (bb.r i) n).2.2.1
  split_ifs with hn
  · have hU1 : ∀ i : bb.ι, 1 ≤ upperBlock (bb.P i) (2 * bb.r i) n := fun i => by
      have hprop := upperBlock_props (bb.P i) (hpr i) (bb.r i) n
      have hind : ∀ p ∈ bb.P i, ¬p ∣ n := fun p hp => hn p (bb.block_primes i p hp)
      have h1 : (1 : ℝ) ≤ if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0 := by
        split_ifs
        exact le_rfl
      linarith [hprop.1]
    exact one_le_prod_real Finset.univ _ (fun i _ => hU1 i)
  · exact Finset.prod_nonneg fun i _ => hU_nn i

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s'))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s')).trans (hfg a (Finset.mem_insert_self a s')))

private lemma prod_one_sub_inv_le_of_subset {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hst : s ⊆ t) (f : ι → ℝ) (hf1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hnn : ∀ i ∈ t, 0 ≤ f i := fun i hi => zero_le_one.trans (hf1 i hi)
  rw [← Finset.prod_sdiff hst]
  calc ∏ i ∈ s, f i = 1 * ∏ i ∈ s, f i := (one_mul _).symm
    _ ≤ (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i :=
        mul_le_mul_of_nonneg_right (one_le_prod_real (t \ s) f fun i hi => hf1 i (Finset.sdiff_subset hi))
          (Finset.prod_nonneg fun i hi => hnn i (hst hi))

lemma blockLocal4_ind_prod_le_singSeries {Y : ℕ} (bb : BlockBrun5 Y) {m : ℕ} (hm : 0 < m) :
    modelNorm5 Y ^ 4 * ∏ i : bb.ι, blockLocal4 (bb.P i) m
      (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0)
      (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0)
      (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0)
      (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0) ≤ singSeries5 m := by
  have hpr5 : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p ∧ 5 ≤ p := fun i p hp =>
    ⟨(primes5_prime (bb.block_primes i p hp)).1, (primes5_prime (bb.block_primes i p hp)).2.1⟩
  have hind_eq : ∀ i : bb.ι, blockLocal4 (bb.P i) m
        (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0)
        (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0)
        (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0)
        (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then 1 else 0) =
      ∏ p ∈ bb.P i, blockStarFactor m p := fun i => blockLocal4_ind_eq (bb.P i) (hpr5 i) hm
  simp_rw [hind_eq]
  have hprod_bi : ∏ i : bb.ι, ∏ p ∈ bb.P i, blockStarFactor m p =
      ∏ p ∈ Finset.univ.biUnion bb.P, blockStarFactor m p :=
    (Finset.prod_biUnion (fun i _ j _ hij => bb.pairwise_disjoint hij)).symm
  have hbi_eq : (Finset.univ : Finset bb.ι).biUnion bb.P = primes5 Y := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => bb.block_primes i p hi, fun hp => bb.cover p hp⟩
  rw [hprod_bi, hbi_eq]
  unfold modelNorm5
  rw [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  have hfac_le : ∀ p ∈ primes5 Y, (((1 - 1 / (p : ℝ))⁻¹) ^ 4 * blockStarFactor m p) ≤
      (if p ∈ corrPrimes5 m then
        if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) := by
    intro p hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (primes5_prime hp).2.1
    have h1mx_pos : 0 < 1 - 1 / (p : ℝ) := by
      have : (1 : ℝ) / p ≤ 1 / 5 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp5
      linarith
    have h4_le : 1 - 4 / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ 4 := by
      have hdiff : (1 - 1 / (p : ℝ)) ^ 4 - (1 - 4 / (p : ℝ)) =
          ((1 : ℝ) / p) ^ 2 * (6 - 4 * ((1 : ℝ) / p) + ((1 : ℝ) / p) ^ 2) := by ring
      have hx1 : (1 : ℝ) / p ≤ 1 / 5 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp5
      have hpos : 0 ≤ 6 - 4 * ((1 : ℝ) / p) + ((1 : ℝ) / p) ^ 2 := by nlinarith
      linarith [mul_nonneg (sq_nonneg ((1 : ℝ) / p)) hpos]
    have hratio : ((1 - 1 / (p : ℝ))⁻¹) ^ 4 * (1 - 4 / (p : ℝ)) ≤ 1 := by
      rw [inv_pow, inv_mul_eq_div, div_le_one (pow_pos h1mx_pos 4)]
      exact h4_le
    unfold blockStarFactor
    have hnn_corr : 0 ≤ if p ∈ corrPrimes5 m then
        if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1 := by
      have : (0 : ℝ) < (p : ℝ) - 4 := by linarith
      have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have : (0 : ℝ) < (p : ℝ) - 3 := by linarith
      split_ifs <;> positivity
    calc ((1 - 1 / (p : ℝ))⁻¹) ^ 4 * ((1 - 4 / (p : ℝ)) * if p ∈ corrPrimes5 m then _ else 1)
        = (((1 - 1 / (p : ℝ))⁻¹) ^ 4 * (1 - 4 / (p : ℝ))) * if p ∈ corrPrimes5 m then _ else 1 := by ring
      _ ≤ 1 * if p ∈ corrPrimes5 m then _ else 1 := mul_le_mul_of_nonneg_right hratio hnn_corr
      _ = _ := one_mul _
  have hfac_nn : ∀ p ∈ primes5 Y, 0 ≤ (((1 - 1 / (p : ℝ))⁻¹) ^ 4 * blockStarFactor m p) := fun p hp => by
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (primes5_prime hp).2.1
    have h1mx : (1 : ℝ) / p ≤ 1 / 5 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp5
    have hinv_nn : 0 ≤ (1 - 1 / (p : ℝ))⁻¹ := inv_nonneg.mpr (by linarith)
    exact mul_nonneg (pow_nonneg hinv_nn 4) (blockStarFactor_pos (primes5_prime hp).2.1).le
  have hprod_le1 : ∏ p ∈ primes5 Y, (((1 - 1 / (p : ℝ))⁻¹) ^ 4 * blockStarFactor m p) ≤
      ∏ p ∈ primes5 Y, (if p ∈ corrPrimes5 m then
        if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) :=
    prod_le_prod_nonneg (primes5 Y) _ _ hfac_nn hfac_le
  have hprod_eq1 : (∏ p ∈ primes5 Y, (if p ∈ corrPrimes5 m then
        if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1)) =
      ∏ p ∈ primes5 Y ∩ corrPrimes5 m,
        if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4) := by
    rw [Finset.prod_ite_mem]
  have hprod_le2 : (∏ p ∈ primes5 Y ∩ corrPrimes5 m,
        if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) ≤
      singSeries5 m := by
    unfold singSeries5
    refine prod_one_sub_inv_le_of_subset _ _ Finset.inter_subset_right _ fun p hp => ?_
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hden : (0 : ℝ) < (p : ℝ) - 4 := by linarith
    split_ifs <;> exact (one_le_div hden).mpr (by linarith)
  simpa [one_div] using hprod_le1.trans (hprod_eq1 ▸ hprod_le2)

lemma boxConv_smallCramer_le {N Y : ℕ} (bb : BlockBrun5 Y)
    {c₁ c₂ m : ℕ} (hm2N : m ≤ 2 * N) (hm_pos : 0 < m) (hm_mod : Nat.ModEq 18 m (c₁ + c₂))
    {K : ℝ} (hK : 0 ≤ K) {h : ℕ → ℝ}
    (hh : ∀ b ∈ winI N, 0 ≤ h b ∧
      h b ≤ K * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 Y b * cramer5 Y (b + 2)) :
    boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * cramer5 Y n * cramer5 Y (n + 2)) h m ≤
      K * ((2 * (N : ℝ) / 18) * 2 * singSeries5 m + (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4) := by
  let U := fun i n => upperBlock (bb.P i) (2 * bb.r i) n
  let ind := fun i n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0
  have hpr : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p := fun i p hp => (primes5_prime (bb.block_primes i p hp)).1
  have hU_nn : ∀ i n, 0 ≤ U i n := fun i n => (upperBlock_props (bb.P i) (hpr i) (bb.r i) n).2.2.1
  have hcram_le_U : ∀ n, cramer5 Y n ≤ modelNorm5 Y * ∏ i : bb.ι, U i n := fun n => by
    have h1 := mul_le_mul_of_nonneg_left (block_upper_prod_ge_ind bb n) (modelNorm5_pos Y).le
    unfold cramer5
    by_cases hn : ∀ p ∈ primes5 Y, ¬p ∣ n <;> simp [hn] at h1 ⊢ <;> exact h1
  let g₁ : ℕ → ℝ := fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i n) * (∏ i : bb.ι, U i (n + 2))
  let g₂ : ℕ → ℝ := fun b => (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2))
  have hg₁_nn : ∀ n, 0 ≤ g₁ n := fun n => by
    dsimp only [g₁]; split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_one (Finset.prod_nonneg fun i _ => hU_nn i n))
        (Finset.prod_nonneg fun i _ => hU_nn i _)
    · simp
  have hg₂_nn : ∀ b, 0 ≤ g₂ b := fun b => by
    dsimp only [g₂]; split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_one (Finset.prod_nonneg fun i _ => hU_nn i b))
        (Finset.prod_nonneg fun i _ => hU_nn i _)
    · simp
  have hconv_step : boxConv N
        (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * cramer5 Y n * cramer5 Y (n + 2)) h m ≤
      K * (modelNorm5 Y) ^ 4 * boxConv N g₁ g₂ m := by
    have hstep_pt : ∀ n ∈ winI N,
        (if n < m ∧ m - n ∈ winI N then
          ((if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * cramer5 Y n * cramer5 Y (n + 2)) * h (m - n) else 0) ≤
        (if n < m ∧ m - n ∈ winI N then (K * (modelNorm5 Y) ^ 4) * (g₁ n * g₂ (m - n)) else 0) := by
      intro n _
      by_cases hc : n < m ∧ m - n ∈ winI N
      · simp only [hc, and_self, ↓reduceIte]
        have hb := hh (m - n) hc.2
        have hf1 : (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * cramer5 Y n * cramer5 Y (n + 2) ≤
            (modelNorm5 Y) ^ 2 * g₁ n := by
          dsimp only [g₁]
          by_cases hc1 : Nat.ModEq 18 n c₁
          · simp only [hc1, ↓reduceIte, one_mul]
            have h01 := mul_le_mul (hcram_le_U n) (hcram_le_U (n + 2)) (cramer5_bounds Y _).1
              (mul_nonneg (modelNorm5_pos Y).le (Finset.prod_nonneg fun i _ => hU_nn i n))
            exact h01.trans_eq (by ring)
          · simp [hc1]
        have hf2 : h (m - n) ≤ (K * (modelNorm5 Y) ^ 2) * g₂ (m - n) := by
          have hg2' : (if Nat.ModEq 18 (m - n) c₂ then (1 : ℝ) else 0) * cramer5 Y (m - n) * cramer5 Y (m - n + 2) ≤
              (modelNorm5 Y) ^ 2 * g₂ (m - n) := by
            dsimp only [g₂]
            by_cases hc2 : Nat.ModEq 18 (m - n) c₂
            · simp only [hc2, ↓reduceIte, one_mul]
              have h01 := mul_le_mul (hcram_le_U (m - n)) (hcram_le_U (m - n + 2)) (cramer5_bounds Y _).1
                (mul_nonneg (modelNorm5_pos Y).le (Finset.prod_nonneg fun i _ => hU_nn i _))
              exact h01.trans_eq (by ring)
            · simp [hc2]
          have hhb2 : h (m - n) ≤ K * ((if Nat.ModEq 18 (m - n) c₂ then (1 : ℝ) else 0) *
              cramer5 Y (m - n) * cramer5 Y (m - n + 2)) := by
            simpa [mul_assoc] using hb.2
          calc h (m - n) ≤ K * ((modelNorm5 Y) ^ 2 * g₂ (m - n)) :=
                hhb2.trans (mul_le_mul_of_nonneg_left hg2' hK)
            _ = (K * (modelNorm5 Y) ^ 2) * g₂ (m - n) := by ring
        calc ((if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * cramer5 Y n * cramer5 Y (n + 2)) * h (m - n)
            ≤ ((modelNorm5 Y) ^ 2 * g₁ n) * ((K * (modelNorm5 Y) ^ 2) * g₂ (m - n)) :=
              mul_le_mul hf1 hf2 hb.1 (mul_nonneg (sq_nonneg _) (hg₁_nn n))
          _ = (K * (modelNorm5 Y) ^ 4) * (g₁ n * g₂ (m - n)) := by ring
      · simp [hc]
    unfold boxConv
    calc ∑ n ∈ winI N, (if n < m ∧ m - n ∈ winI N then _ else 0)
        ≤ ∑ n ∈ winI N, (if n < m ∧ m - n ∈ winI N then (K * (modelNorm5 Y) ^ 4) * (g₁ n * g₂ (m - n)) else 0) :=
          Finset.sum_le_sum hstep_pt
      _ = (K * (modelNorm5 Y) ^ 4) * ∑ n ∈ winI N, (if n < m ∧ m - n ∈ winI N then g₁ n * g₂ (m - n) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  let T_u : Fin 4 → bb.ι → Finset (Finset ℕ) := fun _ i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)
  let w_u : Fin 4 → bb.ι → Finset ℕ → ℝ := fun _ _ s => (-1 : ℝ) ^ s.card
  have h4 := four_shift_block_boxConv bb N m c₁ c₂ hm2N hm_mod T_u
    (fun _ i s hs => Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) w_u
    (fun _ _ s _ => by simp [w_u])
  have hslot_eq : ∀ a i n, (∑ s ∈ T_u a i, if (∏ p ∈ s, p) ∣ n then w_u a i s else 0) = U i n :=
    fun _ _ _ => rfl
  have hg1_eq : (fun n => if Nat.ModEq 18 n c₁ then
      (∏ i : bb.ι, ∑ s ∈ T_u 0 i, if (∏ p ∈ s, p) ∣ n then w_u 0 i s else 0) *
      (∏ i : bb.ι, ∑ s ∈ T_u 1 i, if (∏ p ∈ s, p) ∣ n + 2 then w_u 1 i s else 0) else 0) = g₁ := by
    ext n; dsimp only [g₁]
    by_cases hc1 : Nat.ModEq 18 n c₁
    · simp only [hc1, ↓reduceIte, one_mul, hslot_eq]
    · simp [hc1]
  have hg2_eq : (fun b => if Nat.ModEq 18 b c₂ then
      (∏ i : bb.ι, ∑ s ∈ T_u 2 i, if (∏ p ∈ s, p) ∣ b then w_u 2 i s else 0) *
      (∏ i : bb.ι, ∑ s ∈ T_u 3 i, if (∏ p ∈ s, p) ∣ b + 2 then w_u 3 i s else 0) else 0) = g₂ := by
    ext b; dsimp only [g₂]
    by_cases hc2 : Nat.ModEq 18 b c₂
    · simp only [hc2, ↓reduceIte, one_mul, hslot_eq]
    · simp [hc2]
  dsimp only at h4
  rw [hg1_eq, hg2_eq] at h4
  let I_m := (winI N).filter (fun n => m - n ∈ winI N)
  have hIm_le : (I_m.card : ℝ) ≤ 2 * (N : ℝ) := by
    have hsub : I_m ⊆ Finset.Ioc 0 (2 * N) := fun n hn => by
      have hw := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Ioc.mpr ⟨by omega, hw.2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])
  let a_loc : bb.ι → ℝ := fun i => blockLocal4 (bb.P i) m (ind i) (ind i) (ind i) (ind i)
  let b_loc : bb.ι → ℝ := fun i => blockLocal4 (bb.P i) m (U i) (U i) (U i) (U i)
  let e : bb.ι → ℝ := fun i => if (bb.P i).card ≤ 2 * bb.r i then (0 : ℝ) else
    (1 / 2 : ℝ) ^ (2 * bb.r i + 1) / ((2 * bb.r i + 1).factorial : ℝ)
  have hpr5 : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p ∧ 5 ≤ p := fun i p hp =>
    ⟨hpr i p hp, (primes5_prime (bb.block_primes i p hp)).2.1⟩
  have ha_ge : ∀ i : bb.ι, (1 / 10 : ℝ) ≤ a_loc i := fun i => by
    dsimp only [a_loc]
    rw [blockLocal4_ind_eq (bb.P i) (hpr5 i) hm_pos]
    exact blockStarFactor_block_ge_tenth (bb.P i) (hpr5 i) (bb.block_sum_le i) m
  have hb_exp : ∀ i : bb.ι, 0 ≤ b_loc i ∧ b_loc i ≤ a_loc i * Real.exp (200 * e i) := fun i => by
    have htb := blockLocal4_tail_bounds (bb.P i) (hpr5 i) (bb.block_sum_le i) (bb.r i) m
    have hdiff : b_loc i - a_loc i ≤ 20 * e i := htb.2.2.2.2.2
    have hnn : 0 ≤ b_loc i := by linarith [htb.2.2.2.2.1, ha_ge i]
    have ha_i := ha_ge i
    have he_nn : 0 ≤ e i := by dsimp only [e]; split_ifs <;> positivity
    have h20e : 20 * e i ≤ 200 * a_loc i * e i := by
      have h10 : (20 : ℝ) ≤ 200 * a_loc i := by linarith
      exact mul_le_mul_of_nonneg_right h10 he_nn
    have hb_le : b_loc i ≤ a_loc i * (1 + 200 * e i) := by linarith
    have h1px : 1 + 200 * e i ≤ Real.exp (200 * e i) := by simpa [add_comm] using Real.add_one_le_exp (200 * e i)
    exact ⟨hnn, hb_le.trans (mul_le_mul_of_nonneg_left h1px (by linarith))⟩
  have hprod_b : ∏ i : bb.ι, b_loc i ≤ 2 * ∏ i : bb.ι, a_loc i := by
    have hle1 : ∏ i : bb.ι, b_loc i ≤ ∏ i : bb.ι, (a_loc i * Real.exp (200 * e i)) :=
      prod_le_prod_nonneg Finset.univ _ _ (fun i _ => (hb_exp i).1) (fun i _ => (hb_exp i).2)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at hle1
    have hsum_e : 200 * ∑ i : bb.ι, e i ≤ Real.log 2 := by
      have hte := bb.tail_err_le
      have hlog2 : (200 : ℝ) / 10 ^ 22 ≤ Real.log 2 := by
        have h1 : (1 : ℝ) - 2⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
        linarith
      linarith
    have hexp2 : Real.exp (200 * ∑ i : bb.ι, e i) ≤ 2 := by
      have h := Real.exp_le_exp.mpr hsum_e
      rwa [Real.exp_log (by norm_num)] at h
    have ha_nn : 0 ≤ ∏ i : bb.ι, a_loc i := Finset.prod_nonneg fun i _ => by linarith [ha_ge i]
    calc ∏ i : bb.ι, b_loc i ≤ (∏ i : bb.ι, a_loc i) * Real.exp (200 * ∑ i : bb.ι, e i) := hle1
      _ ≤ (∏ i : bb.ι, a_loc i) * 2 := mul_le_mul_of_nonneg_left hexp2 ha_nn
      _ = 2 * ∏ i : bb.ι, a_loc i := by ring
  have hprod_a := blockLocal4_ind_prod_le_singSeries bb hm_pos
  have herr_le : (∏ a : Fin 4, ((Fintype.piFinset (T_u a)).card : ℝ)) ≤ (bb.D_lim : ℝ) ^ 4 := by
    have h1 : ∀ a : Fin 4, ((Fintype.piFinset (T_u a)).card : ℝ) ≤ bb.D_lim := fun a => by
      exact_mod_cast piFinset_Tu_card_le bb
    rw [Fin.prod_univ_four]
    have h01 := mul_le_mul (h1 0) (h1 1) (by positivity) (by positivity)
    have h012 := mul_le_mul h01 (h1 2) (by positivity) (by positivity)
    have h0123 := mul_le_mul h012 (h1 3) (by positivity) (by positivity)
    exact h0123.trans_eq (by ring)
  have h4_hi := (abs_le.mp h4).2
  have hg12_le : boxConv N g₁ g₂ m ≤ ((I_m.card : ℝ) / 18) * (2 * ∏ i : bb.ι, a_loc i) + (bb.D_lim : ℝ) ^ 4 := by
    have hloc_eq : (∏ i : bb.ι, blockLocal4 (bb.P i) m
          (fun n => ∑ s ∈ T_u 0 i, if (∏ p ∈ s, p) ∣ n then w_u 0 i s else 0)
          (fun n => ∑ s ∈ T_u 1 i, if (∏ p ∈ s, p) ∣ n then w_u 1 i s else 0)
          (fun n => ∑ s ∈ T_u 2 i, if (∏ p ∈ s, p) ∣ n then w_u 2 i s else 0)
          (fun n => ∑ s ∈ T_u 3 i, if (∏ p ∈ s, p) ∣ n then w_u 3 i s else 0)) = ∏ i : bb.ι, b_loc i := rfl
    have hIm_nn : (0 : ℝ) ≤ (I_m.card : ℝ) / 18 := by positivity
    have hstep := mul_le_mul_of_nonneg_left hprod_b hIm_nn
    linarith [sub_le_iff_le_add'.mp (hloc_eq ▸ h4_hi)]
  have hM4_nn : 0 ≤ K * (modelNorm5 Y) ^ 4 := mul_nonneg hK (pow_nonneg (modelNorm5_pos Y).le 4)
  calc boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * cramer5 Y n * cramer5 Y (n + 2)) h m
      ≤ (K * (modelNorm5 Y) ^ 4) * boxConv N g₁ g₂ m := hconv_step
    _ ≤ (K * (modelNorm5 Y) ^ 4) * (((I_m.card : ℝ) / 18) * (2 * ∏ i : bb.ι, a_loc i) + (bb.D_lim : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hg12_le hM4_nn
    _ = K * (((I_m.card : ℝ) / 18) * 2 * ((modelNorm5 Y) ^ 4 * ∏ i : bb.ι, a_loc i) +
          (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4) := by ring
    _ ≤ K * ((2 * (N : ℝ) / 18) * 2 * singSeries5 m + (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hK
        have ha_nn : 0 ≤ (modelNorm5 Y) ^ 4 * ∏ i : bb.ι, a_loc i :=
          mul_nonneg (pow_nonneg (modelNorm5_pos Y).le 4) (Finset.prod_nonneg fun i _ => by linarith [ha_ge i])
        have h1 : (I_m.card : ℝ) / 18 * 2 ≤ (2 * (N : ℝ)) / 18 * 2 := by
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hIm_le (by norm_num)) (by norm_num)
        exact mul_le_mul h1 hprod_a ha_nn (by positivity)

private lemma cramer_band_bounds_aux (Y Z n : ℕ) (_hYZ : Y ≤ Z) :
    0 ≤ bandMask5 Y Z n ∧ bandMask5 Y Z n ≤ midScale5 (midPrimes5 Y Z) := by
  unfold bandMask5
  have hM_pos : 0 < midScale5 (midPrimes5 Y Z) := midScale5_pos _ fun p hp => by
    have := (Finset.mem_filter.mp hp).2.1; omega
  split_ifs <;> simp [hM_pos.le]

private lemma cramer_frozen_num_eventually :
    ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ≤ (N : ℝ) ∧
      (1 : ℝ) / (N : ℝ) ^ (1 / 100000 : ℝ) ≤ 1 / (3 * 10 ^ 11) ∧
      (2 : ℝ) * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) *
          (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) ≤
        (1 / 10 ^ 21 : ℝ) * (N : ℝ) ∧
      (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) ∧
      (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (1 - 126 / 1000000 : ℝ) ≤
        (1 / 3 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) ∧
      3 * (216000 / (2 : ℝ) ^ 77) + 3600 * ((1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 /
          ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ))) ≤ (1 / 10 ^ 17 : ℝ) := by
  have hN_one : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN; exact_mod_cast hN
  have hN_r1 : ∀ᶠ N : ℕ in atTop, (3 * (10 : ℝ) ^ 11) ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := by
    filter_upwards [rpow_eventually_ge (2 * (3 * (10 : ℝ) ^ 11)) (by norm_num : (0 : ℝ) < 1 / 100000),
        eventually_ge_atTop 1] with N h1 _
    have h2 : (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 100000 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h2p : (2 : ℝ) ^ (1 / 100000 : ℝ) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one 2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_right h2p (by positivity)
    linarith
  have hN_err : ∀ᶠ N : ℕ in atTop,
      2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (8 / 100000 + 4 / 1000000 + 4 / 100 : ℝ) ≤
        (1 / 10 ^ 21 : ℝ) * (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2,
        rpow_eventually_ge (2 * (10 : ℝ) ^ 21 * 2 * 1000) (by norm_num : (0 : ℝ) < 1 / 2)] with N hN hbig
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hlog : Real.log (2 * (N : ℝ)) ≤ 1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
      have := log_le_rpow_const h2N1 (by norm_num : (0 : ℝ) < 1 / 1000)
      linarith
    have hpow_le : (2 * (N : ℝ)) ^ (1 / 1000 + (8 / 100000 + 4 / 1000000 + 4 / 100) : ℝ) ≤
        (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    calc 2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (8 / 100000 + 4 / 1000000 + 4 / 100 : ℝ)
        ≤ 2 * (1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ)) *
            (2 * (N : ℝ)) ^ (8 / 100000 + 4 / 1000000 + 4 / 100 : ℝ) := by gcongr
      _ = (2 * 1000) * ((2 * (N : ℝ)) ^ (1 / 1000 : ℝ) *
            (2 * (N : ℝ)) ^ (8 / 100000 + 4 / 1000000 + 4 / 100 : ℝ)) := by ring
      _ = (2 * 1000) * (2 * (N : ℝ)) ^ (1 / 1000 + (8 / 100000 + 4 / 1000000 + 4 / 100) : ℝ) := by
          congr 1; rw [← Real.rpow_add h2N_pos]
      _ ≤ (2 * 1000) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
      _ = (1 / (2 * (10 : ℝ) ^ 21)) * ((2 * (10 : ℝ) ^ 21 * 2 * 1000) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (1 / (2 * (10 : ℝ) ^ 21)) * ((2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) := by gcongr
      _ = (1 / (2 * (10 : ℝ) ^ 21)) * (2 * (N : ℝ)) := by
          congr 1; rw [← Real.rpow_add h2N_pos]; norm_num
      _ = (1 / 10 ^ 21 : ℝ) * (N : ℝ) := by ring
  have hN_d4 : ∀ᶠ N : ℕ in atTop,
      (2 * (N : ℝ)) ^ (4 / 1000000 + 4 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2,
        rpow_eventually_ge (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with N hN hbig
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have hp1 : (2 * (N : ℝ)) ^ (4 / 1000000 + 4 / 100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    calc (2 * (N : ℝ)) ^ (4 / 1000000 + 4 / 100 : ℝ)
        ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := hp1
      _ = (1 / 4 : ℝ) * (4 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * (N : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; norm_num; ring
  have hN_markov : ∀ᶠ N : ℕ in atTop,
      (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (1 - 126 / 1000000 : ℝ) ≤
        (1 / 3 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
    have hexp : (0 : ℝ) < (1 - 1 / 10000 : ℝ) - (1 - 126 / 1000000 : ℝ) := by norm_num
    filter_upwards [eventually_ge_atTop 2,
        rpow_eventually_ge (2 * (3 * (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3)) hexp] with N hN hbig
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2p : (2 * (N : ℝ)) ^ ((1 - 1 / 10000 : ℝ) - (1 - 126 / 1000000 : ℝ)) ≤
        2 * (N : ℝ) ^ ((1 - 1 / 10000 : ℝ) - (1 - 126 / 1000000 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      have : (2 : ℝ) ^ ((1 - 1 / 10000 : ℝ) - (1 - 126 / 1000000 : ℝ)) ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one 2]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hC : 3 * (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 ≤
        (N : ℝ) ^ ((1 - 1 / 10000 : ℝ) - (1 - 126 / 1000000 : ℝ)) := by linarith
    calc (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (1 - 126 / 1000000 : ℝ)
        = (1 / 3 : ℝ) * ((3 * (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3) * (N : ℝ) ^ (1 - 126 / 1000000 : ℝ)) := by ring
      _ ≤ (1 / 3 : ℝ) * ((N : ℝ) ^ ((1 - 1 / 10000 : ℝ) - (1 - 126 / 1000000 : ℝ)) *
            (N : ℝ) ^ (1 - 126 / 1000000 : ℝ)) := by gcongr
      _ = (1 / 3 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
          congr 1; rw [← Real.rpow_add hNpos]; congr 1; ring
  have hN_mean : ∀ᶠ N : ℕ in atTop,
      3 * (216000 / (2 : ℝ) ^ 77) + 3600 * ((1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 /
        ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ))) ≤ (1 / 10 ^ 17 : ℝ) := by
    let C_m : ℝ := 7200 * (10 : ℝ) ^ 18 * (77 * 200001) ^ 2
    filter_upwards [eventually_ge_atTop 2,
        rpow_eventually_ge C_m (by norm_num : (0 : ℝ) < 6 / 100000)] with N hN hbig
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have hlog1 : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * 100000 := by
      have := log_le_rpow_const h2N1 (by norm_num : (0 : ℝ) < 1 / 100000); linarith
    have hsum : 1 + 77 * Real.log (2 * (N : ℝ)) ≤ (77 * 200001) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
      have hr1 : 1 ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      nlinarith
    have hsq : (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 ≤
        (77 * 200001 : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (2 / 100000 : ℝ) := by
      have h2 := pow_le_pow_left₀ (by have := Real.log_nonneg h2N1; positivity) hsum 2
      rw [mul_pow, sq ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)), ← Real.rpow_add h2N_pos] at h2
      exact h2.trans_eq (by congr 2; norm_num)
    have hdiv : 3600 * ((1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 /
          ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ))) ≤ (1 / (2 * 10 ^ 17) : ℝ) := by
      calc 3600 * ((1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 /
            ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)))
          ≤ 3600 * (((77 * 200001 : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (2 / 100000 : ℝ)) /
              ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ))) := by gcongr
        _ = 7200 * (77 * 200001 : ℝ) ^ 2 / (2 * (N : ℝ)) ^ (6 / 100000 : ℝ) := by
            rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg h2N_pos.le]
            calc 3600 * ((77 * 200001 : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (2 / 100000 : ℝ) *
                  ((1 / 2 : ℝ)⁻¹ * (2 * (N : ℝ)) ^ (-(8 / 100000 : ℝ))))
                = 7200 * (77 * 200001 : ℝ) ^ 2 * ((2 * (N : ℝ)) ^ (2 / 100000 : ℝ) *
                    (2 * (N : ℝ)) ^ (-(8 / 100000 : ℝ))) := by ring
              _ = 7200 * (77 * 200001 : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (-(6 / 100000 : ℝ)) := by
                  congr 1; rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
              _ = 7200 * (77 * 200001 : ℝ) ^ 2 / (2 * (N : ℝ)) ^ (6 / 100000 : ℝ) := by
                  rw [Real.rpow_neg h2N_pos.le, ← div_eq_mul_inv]
        _ ≤ 7200 * (77 * 200001 : ℝ) ^ 2 / C_m :=
            div_le_div_of_nonneg_left (by positivity) (by dsimp only [C_m]; positivity) hbig
        _ ≤ 1 / (2 * 10 ^ 17) := by dsimp only [C_m]; norm_num
    have hconst1 : 3 * ((216000 : ℝ) / (2 : ℝ) ^ 77) ≤ 1 / (2 * 10 ^ 17) := by norm_num
    linarith
  filter_upwards [hN_one, hN_r1, hN_err, hN_d4, hN_markov, hN_mean] with N h2 h1 herr hd4 hmk hmn
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  refine ⟨by linarith, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_, ?_, hmk, hmn⟩
  · calc 2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) *
          (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ)
        = 2 * Real.log (2 * (N : ℝ)) *
            ((2 * (N : ℝ)) ^ (8 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) *
              (2 * (N : ℝ)) ^ (4 / 100 : ℝ)) := by ring
      _ = 2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (8 / 100000 + 4 / 1000000 + 4 / 100 : ℝ) := by
          congr 1; repeat rw [← Real.rpow_add h2N_pos]
      _ ≤ (1 / 10 ^ 21 : ℝ) * (N : ℝ) := herr
  · rw [← Real.rpow_add h2N_pos]; exact hd4

private lemma band_product_sandwich (X₁ X₂ A₁ B₁ A₂ B₂ : ℝ)
    (hX1 : 0 ≤ X₁) (hX2 : 0 ≤ X₂) (hAX1 : A₁ ≤ X₁) (hXB1 : X₁ ≤ B₁)
    (hAX2 : A₂ ≤ X₂) (hXB2 : X₂ ≤ B₂) :
    B₁ * A₂ + A₁ * B₂ - B₁ * B₂ ≤ X₁ * X₂ ∧ X₁ * X₂ ≤ B₁ * B₂ := by
  have hB1 : 0 ≤ B₁ := hX1.trans hXB1
  have hB2 : 0 ≤ B₂ := hX2.trans hXB2
  have hsq_nn : 0 ≤ (B₁ - X₁) * (B₂ - X₂) := mul_nonneg (sub_nonneg.mpr hXB1) (sub_nonneg.mpr hXB2)
  have h1 : B₁ * X₂ + X₁ * B₂ - B₁ * B₂ ≤ X₁ * X₂ := by linarith
  have h2 : B₁ * A₂ ≤ B₁ * X₂ := mul_le_mul_of_nonneg_left hAX2 hB1
  have h3 : A₁ * B₂ ≤ X₁ * B₂ := mul_le_mul_of_nonneg_right hAX1 hB2
  exact ⟨by linarith, mul_le_mul hXB1 hXB2 hX2 hB1⟩

private lemma cramer_frozen_h_bound (N c₂ : ℕ) (K : ℝ) (hK : 0 ≤ K) (h : ℕ → ℝ)
    (hh : ∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b)
    (hYZ : Y_cram N ≤ Z_cram N)
    (hM_le60 : midScale5 (midPrimes5 (Y_cram N) (Z_cram N)) ≤ 60)
    (hM_pos : 0 < midScale5 (midPrimes5 (Y_cram N) (Z_cram N))) :
    ∀ b ∈ winI N, 0 ≤ h b ∧
      h b ≤ (10800 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
        cramer5 (Y_cram N) b * cramer5 (Y_cram N) (b + 2) := by
  let Y := Y_cram N
  let Z := Z_cram N
  let M := midScale5 (midPrimes5 Y Z)
  have hM_nn : 0 ≤ M := hM_pos.le
  intro b hb
  have hhb := hh b hb
  refine ⟨hhb.1, ?_⟩
  have hpair : pairModel N c₂ b ≤
      10800 * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 Y b * cramer5 Y (b + 2) := by
    unfold pairModel
    by_cases hc : Nat.ModEq 18 b c₂
    · simp only [hb, hc, and_self, ↓reduceIte, mul_one]
      rw [cramer5_band_product hYZ b, cramer5_band_product hYZ (b + 2)]
      have hb1 := cramer_band_bounds_aux Y Z b hYZ
      have hb2 := cramer_band_bounds_aux Y Z (b + 2) hYZ
      have hbm : bandMask5 Y Z b * bandMask5 Y Z (b + 2) ≤ 3600 := by
        calc bandMask5 Y Z b * bandMask5 Y Z (b + 2) ≤ M * M := mul_le_mul hb1.2 hb2.2 hb2.1 hM_nn
          _ ≤ 60 * 60 := mul_le_mul hM_le60 hM_le60 hM_nn (by norm_num)
          _ = 3600 := by norm_num
      have hc_nn : 0 ≤ cramer5 Y b * cramer5 Y (b + 2) :=
        mul_nonneg (cramer5_bounds Y _).1 (cramer5_bounds Y _).1
      calc 3 * (cramer5 Y b * bandMask5 Y Z b) * (cramer5 Y (b + 2) * bandMask5 Y Z (b + 2))
          = 3 * (bandMask5 Y Z b * bandMask5 Y Z (b + 2)) * (cramer5 Y b * cramer5 Y (b + 2)) := by ring
        _ ≤ (3 * 3600) * (cramer5 Y b * cramer5 Y (b + 2)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbm (by norm_num)) hc_nn
        _ = 10800 * cramer5 Y b * cramer5 Y (b + 2) := by ring
    · simp [hb, hc]
  calc h b ≤ K * pairModel N c₂ b := hhb.2
    _ ≤ K * (10800 * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 Y b * cramer5 Y (b + 2)) :=
        mul_le_mul_of_nonneg_left hpair hK
    _ = (10800 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 Y b * cramer5 Y (b + 2) := by ring

private lemma cramer_frozen_h_L2 (N c₂ : ℕ) (hN1 : (1 : ℝ) ≤ N) (K : ℝ) (hK : 0 ≤ K) (h : ℕ → ℝ)
    (hh : ∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b)
    (hmodZ : modelNorm5 (Z_cram N) ≤ 60 * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ)) :
    ∑ b ∈ winI N, h b ^ 2 ≤ ((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (1 + 4 / 1000000 : ℝ) := by
  let Z := Z_cram N
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hb_bd : ∀ b ∈ winI N, h b ^ 2 ≤ ((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := by
    intro b hb
    have hhb := hh b hb
    have hpm : pairModel N c₂ b ≤ 3 * (modelNorm5 Z) ^ 2 := by
      unfold pairModel
      split_ifs
      · have hc2 := (cramer5_bounds Z b).2
        have hd1 := (cramer5_bounds Z (b + 2)).1
        have hd2 := (cramer5_bounds Z (b + 2)).2
        have h12 := mul_le_mul hc2 hd2 hd1 (modelNorm5_pos Z).le
        linarith [sq (modelNorm5 Z)]
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
    have hz2 : (modelNorm5 Z) ^ 2 ≤ 3600 * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (modelNorm5_pos Z).le hmodZ 2
      rw [mul_pow, sq ((2 * (N : ℝ)) ^ (1 / 1000000 : ℝ)), ← Real.rpow_add h2N_pos] at h1
      exact h1.trans_eq (by congr 1 <;> norm_num)
    have hpm_nn : 0 ≤ pairModel N c₂ b := by
      unfold pairModel; split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds Z b).1) (cramer5_bounds Z (b + 2)).1
      · exact le_rfl
    have hble : h b ≤ ((K + 1) * 10800) * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by
      calc h b ≤ K * pairModel N c₂ b := hhb.2
        _ ≤ (K + 1) * (3 * (modelNorm5 Z) ^ 2) :=
            mul_le_mul (by linarith) hpm hpm_nn (by linarith)
        _ ≤ (K + 1) * (3 * (3600 * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ))) := by gcongr
        _ = ((K + 1) * 10800) * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by ring
    have h2 := pow_le_pow_left₀ hhb.1 hble 2
    rw [mul_pow, sq ((2 * (N : ℝ)) ^ (2 / 1000000 : ℝ)), ← Real.rpow_add h2N_pos] at h2
    exact h2.trans_eq (by congr 2; norm_num)
  have hwin_card : ((winI N).card : ℝ) ≤ 2 * (N : ℝ) := by
    have hsub : winI N ⊆ Finset.Ioc 0 (2 * N) := fun n hn =>
      Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])
  calc ∑ b ∈ winI N, h b ^ 2
      ≤ ∑ _b ∈ winI N, ((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := Finset.sum_le_sum hb_bd
    _ = ((winI N).card : ℝ) * (((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ)) * (((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hwin_card (by positivity)
    _ = ((K + 1) * 10800) ^ 2 * ((2 * (N : ℝ)) ^ (1 : ℝ) * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = ((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (1 + 4 / 1000000 : ℝ) := by
        congr 1; rw [← Real.rpow_add h2N_pos]

private lemma markov_bessel_card_aux (N : ℕ) (hN_pos : (0 : ℝ) < N)
    (K t : ℝ) (ht_pos : 0 < t)
    (ht_sq : t ^ 2 = ((K + 1) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ)) / (3 * 10800) ^ 2)
    (hK1_pos : 0 < K + 1)
    (f h : ℕ → ℝ)
    (hf : ∀ θ : ℝ, ‖realFourier (winI N) f θ‖ ≤ (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ))
    (hL2_h : ∑ b ∈ winI N, h b ^ 2 ≤ ((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (1 + 4 / 1000000 : ℝ)) :
    (((Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N f h m|)).card : ℝ) ≤
      (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (1 - 126 / 1000000 : ℝ) := by
  let Ef := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N f h m|)
  have hbes := bessel_boxConv (Finset.Ioc N (2 * N)) Finset.Subset.rfl f h
    (by positivity : 0 ≤ (2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ)) hf
  have hEf_sq : (Ef.card : ℝ) * t ^ 2 ≤ ∑ m ∈ Finset.Ioc N (2 * N), boxConv N f h m ^ 2 := by
    have hsub : Ef ⊆ Finset.Ioc N (2 * N) := Finset.filter_subset _ _
    calc (Ef.card : ℝ) * t ^ 2 = ∑ _m ∈ Ef, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Ef, boxConv N f h m ^ 2 := Finset.sum_le_sum fun m hm => by
          have ht_le := (Finset.mem_filter.mp hm).2
          have hsq := pow_le_pow_left₀ ht_pos.le ht_le 2
          rwa [sq_abs] at hsq
      _ ≤ ∑ m ∈ Finset.Ioc N (2 * N), boxConv N f h m ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hB_sq : ((2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ)) ^ 2 = (2 * (N : ℝ)) ^ (2 - 150 / 1000000 : ℝ) := by
    rw [sq, ← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hRHS_bd : ((2 * (N : ℝ)) ^ (1 - 75 / 1000000 : ℝ)) ^ 2 * ∑ b ∈ winI N, h b ^ 2 ≤
      ((K + 1) * 10800) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ) := by
    calc _ ≤ (2 * (N : ℝ)) ^ (2 - 150 / 1000000 : ℝ) *
            (((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (1 + 4 / 1000000 : ℝ)) := by
          rw [hB_sq]; exact mul_le_mul_of_nonneg_left hL2_h (by positivity)
      _ = ((K + 1) * 10800) ^ 2 *
            ((2 * (N : ℝ)) ^ (2 - 150 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 + 4 / 1000000 : ℝ)) := by ring
      _ = ((K + 1) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (3 - 146 / 1000000 : ℝ) := by
          congr 1; rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      _ = ((K + 1) * 10800) ^ 2 * ((2 : ℝ) ^ (3 - 146 / 1000000 : ℝ) * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hN_pos.le]
      _ ≤ ((K + 1) * 10800) ^ 2 * (2 ^ 3 * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ)) := by
          have h2p : (2 : ℝ) ^ (3 - 146 / 1000000 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have h2p' : (2 : ℝ) ^ (3 - 146 / 1000000 : ℝ) ≤ 2 ^ 3 := by
            have : (2 : ℝ) ^ (3 : ℝ) = 2 ^ 3 := by norm_num
            linarith
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p' (by positivity)) (by positivity)
      _ = _ := by ring
  have hmul : (Ef.card : ℝ) * (((K + 1) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ)) / (3 * 10800) ^ 2) ≤
      ((K + 1) * 10800) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ) :=
    ht_sq ▸ (hEf_sq.trans (hbes.trans hRHS_bd))
  have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ (2 - 20 / 1000000 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hD_pos : (0 : ℝ) < (K + 1) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hmul
  have hrpow_div : (N : ℝ) ^ (3 - 146 / 1000000 : ℝ) / (N : ℝ) ^ (2 - 20 / 1000000 : ℝ) =
      (N : ℝ) ^ (1 - 126 / 1000000 : ℝ) := by
    rw [← Real.rpow_sub hN_pos]; congr 1; norm_num
  have hcard_le_div : (Ef.card : ℝ) ≤
      (((K + 1) * 10800) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ) * (3 * 10800) ^ 2) /
        ((K + 1) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ)) :=
    (le_div_iff₀ hD_pos).mpr hmul
  have hsimp : (((K + 1) * 10800) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ) * (3 * 10800) ^ 2) /
      ((K + 1) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ)) =
      (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (1 - 126 / 1000000 : ℝ) := by
    have hK_sq_ne : (K + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hK1_pos.ne'
    calc (((K + 1) * 10800) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ) * (3 * 10800) ^ 2) /
          ((K + 1) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ))
        = ((K + 1) ^ 2 * ((3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ))) /
            ((K + 1) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ)) := by ring
      _ = ((3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (3 - 146 / 1000000 : ℝ)) /
            (N : ℝ) ^ (2 - 20 / 1000000 : ℝ) := mul_div_mul_left _ _ hK_sq_ne
      _ = (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 *
            ((N : ℝ) ^ (3 - 146 / 1000000 : ℝ) / (N : ℝ) ^ (2 - 20 / 1000000 : ℝ)) := by ring
      _ = (3 * (10800 : ℝ) ^ 2) ^ 2 * 2 ^ 3 * (N : ℝ) ^ (1 - 126 / 1000000 : ℝ) := by rw [hrpow_div]
  exact hcard_le_div.trans_eq hsimp

private lemma cramer_frozen_mean_bd (N : ℕ) (hN2 : (2 : ℝ) ≤ N) (hY3 : 3 ≤ Y_cram N)
    (hYZ : Y_cram N ≤ Z_cram N)
    (hM_le60 : midScale5 (midPrimes5 (Y_cram N) (Z_cram N)) ≤ 60)
    (hM_pos : 0 < midScale5 (midPrimes5 (Y_cram N) (Z_cram N)))
    (hN_mean : 3 * (216000 / (2 : ℝ) ^ 77) + 3600 * ((1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 /
        ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ))) ≤ (1 / 10 ^ 17 : ℝ)) :
    ∀ k₁ k₂, 76 ≤ k₁ → k₁ ≤ 77 → 76 ≤ k₂ → k₂ ≤ 77 →
      |midScale5 (midPrimes5 (Y_cram N) (Z_cram N)) ^ 2 *
          coprimeMiddleMean (Y_cram N) (Z_cram N) k₁ k₂ - 1| ≤ (1 / 10 ^ 17 : ℝ) := by
  let Y := Y_cram N
  let Z := Z_cram N
  let M := midScale5 (midPrimes5 Y Z)
  intro k₁ k₂ hk1_lo hk1_hi hk2_lo hk2_hi
  have hcm := coprimeMiddleMean_approx_one (Y := Y) (Z := Z) (k₁ := k₁) (k₂ := k₂) hY3
  have hM_eq : M = modelNorm5 Z / modelNorm5 Y := midScale5_eq_div hYZ
  have hcm' : |M ^ 2 * coprimeMiddleMean Y Z k₁ k₂ - 1| ≤
      M ^ 3 / (2 : ℝ) ^ (k₁ + 1) + M ^ 3 / (2 : ℝ) ^ (k₂ + 1) +
        (M ^ 3 / (2 : ℝ) ^ (k₁ + 1)) * (M ^ 3 / (2 : ℝ) ^ (k₂ + 1)) +
        M ^ 2 * ((1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
          (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) / (Y : ℝ)) := by
    simpa [M, hM_eq] using hcm
  have h2k1 : (2 : ℝ) ^ 77 ≤ (2 : ℝ) ^ (k₁ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2k2 : (2 : ℝ) ^ 77 ≤ (2 : ℝ) ^ (k₂ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have he1 : M ^ 3 / (2 : ℝ) ^ (k₁ + 1) ≤ 216000 / (2 : ℝ) ^ 77 := by
    calc M ^ 3 / (2 : ℝ) ^ (k₁ + 1) ≤ (60 : ℝ) ^ 3 / (2 : ℝ) ^ 77 :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hM_pos.le hM_le60 3) (by positivity) h2k1
      _ = 216000 / (2 : ℝ) ^ 77 := by norm_num
  have he2 : M ^ 3 / (2 : ℝ) ^ (k₂ + 1) ≤ 216000 / (2 : ℝ) ^ 77 := by
    calc M ^ 3 / (2 : ℝ) ^ (k₂ + 1) ≤ (60 : ℝ) ^ 3 / (2 : ℝ) ^ 77 :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hM_pos.le hM_le60 3) (by positivity) h2k2
      _ = 216000 / (2 : ℝ) ^ 77 := by norm_num
  have h3e : M ^ 3 / (2 : ℝ) ^ (k₁ + 1) + M ^ 3 / (2 : ℝ) ^ (k₂ + 1) +
        (M ^ 3 / (2 : ℝ) ^ (k₁ + 1)) * (M ^ 3 / (2 : ℝ) ^ (k₂ + 1)) ≤ 3 * (216000 / (2 : ℝ) ^ 77) := by
    have hsmall1 : 216000 / (2 : ℝ) ^ 77 ≤ 1 := by norm_num
    have he1_le1 : M ^ 3 / (2 : ℝ) ^ (k₁ + 1) ≤ 1 := he1.trans hsmall1
    have hmul_le : (M ^ 3 / (2 : ℝ) ^ (k₁ + 1)) * (M ^ 3 / (2 : ℝ) ^ (k₂ + 1)) ≤
        216000 / (2 : ℝ) ^ 77 := by
      calc (M ^ 3 / (2 : ℝ) ^ (k₁ + 1)) * (M ^ 3 / (2 : ℝ) ^ (k₂ + 1))
          ≤ 1 * (216000 / (2 : ℝ) ^ 77) :=
            mul_le_mul he1_le1 he2 (div_nonneg (pow_nonneg hM_pos.le 3) (by positivity)) zero_le_one
        _ = 216000 / (2 : ℝ) ^ 77 := one_mul _
    linarith
  have hY_lo : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y : ℝ) := Nat.le_ceil _
    linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) by positivity]
  have hB_le_pow : ∀ k ≤ 77, 0 ≤ 1 + Real.log ((max 1 Z ^ k : ℕ) : ℝ) ∧
      1 + Real.log ((max 1 Z ^ k : ℕ) : ℝ) ≤ 1 + 77 * Real.log (2 * (N : ℝ)) := fun k hk => by
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hge1 : (1 : ℝ) ≤ (max 1 Z ^ k : ℕ) := by
      exact_mod_cast Nat.one_le_pow k (max 1 Z) (le_max_left 1 Z)
    have hZ_2N : (max 1 Z : ℝ) ≤ 2 * (N : ℝ) := by
      have hZ_le : (Z : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by
        have h1 : (Z : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      have h2N_ge4 : (2 : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by linarith
      have hr_20 : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have h2sqrt : 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) := by
        have hsq2 : 2 ≤ Real.sqrt (2 * (N : ℝ)) := by
          nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt h2N_ge4
        calc 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)
            = 2 * Real.sqrt (2 * (N : ℝ)) := by rw [← Real.sqrt_eq_rpow]
          _ ≤ Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ)) :=
              mul_le_mul hsq2 le_rfl (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = 2 * (N : ℝ) := by rw [← sq, Real.sq_sqrt (by linarith)]
      exact max_le h2N1 (by linarith)
    have hB_pow : ((max 1 Z ^ k : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (77 : ℕ) := by
      calc ((max 1 Z ^ k : ℕ) : ℝ) = (max 1 Z : ℝ) ^ k := by push_cast; rfl
        _ ≤ (2 * (N : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hZ_2N k
        _ ≤ (2 * (N : ℝ)) ^ 77 := pow_le_pow_right₀ h2N1 hk
    have hlogB : Real.log ((max 1 Z ^ k : ℕ) : ℝ) ≤ 77 * Real.log (2 * (N : ℝ)) := by
      have hl := Real.log_le_log (by linarith) hB_pow
      rwa [Real.log_pow] at hl
    exact ⟨by linarith [Real.log_nonneg hge1], by linarith⟩
  have hB1 := hB_le_pow k₁ hk1_hi
  have hB2 := hB_le_pow k₂ hk2_hi
  have hlog_div : M ^ 2 * ((1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
        (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) / (Y : ℝ)) ≤
      3600 * ((1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 /
        ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ))) := by
    have hM2 : M ^ 2 ≤ 3600 := by
      calc M ^ 2 ≤ (60 : ℝ) ^ 2 := pow_le_pow_left₀ hM_pos.le hM_le60 2
        _ = 3600 := by norm_num
    have hprod_l : (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) * (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) ≤
        (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 := by
      rw [sq]; exact mul_le_mul hB1.2 hB2.2 hB2.1 (by linarith)
    have hdiv1 := div_le_div₀ (by positivity) hprod_l (by positivity) hY_lo
    exact mul_le_mul hM2 hdiv1 (by positivity) (by norm_num)
  linarith

private lemma cramer_frozen_pB_bound (N Y Z : ℕ) (ps : PreSieveSpec Y)
    (h : ℕ → ℝ) (c₁ m : ℕ)
    (hh : ∀ b ∈ winI N, 0 ≤ h b) (hYZ : Y ≤ Z)
    (hM_le60 : midScale5 (midPrimes5 Y Z) ≤ 60)
    (hM_pos : 0 < midScale5 (midPrimes5 Y Z))
    (hmean_bd : ∀ k₁ k₂, 76 ≤ k₁ → k₁ ≤ 77 → 76 ≤ k₂ → k₂ ≤ 77 →
      |midScale5 (midPrimes5 Y Z) ^ 2 * coprimeMiddleMean Y Z k₁ k₂ - 1| ≤ (1 / 10 ^ 17 : ℝ)) :
    let mask₁ : ℕ → ℝ := fun n => if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0
    let g_pre : ℕ → ℝ := fun n => mask₁ n * preSieve5 ps true n * preSieve5 ps true (n + 2)
    let pB : ℕ → ℝ := fun n => 3 * (g_pre n * (bandMask5 Y Z n * bandMask5 Y Z (n + 2) - 1))
    let cmp76_76 := centeredMiddleProd ps true true Y Z 76 76 c₁
    let cmp76_77 := centeredMiddleProd ps true true Y Z 76 77 c₁
    let cmp77_76 := centeredMiddleProd ps true true Y Z 77 76 c₁
    |boxConv N pB h m| ≤
      3 * (3600 * (|boxConv N cmp76_76 h m| + |boxConv N cmp76_77 h m| + |boxConv N cmp77_76 h m|) +
        (3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m) := by
  intro mask₁ g_pre pB cmp76_76 cmp76_77 cmp77_76
  let M := midScale5 (midPrimes5 Y Z)
  let s76_0 := middleSum5 Y Z 76 0
  let s77_0 := middleSum5 Y Z 77 0
  let s76_2 := middleSum5 Y Z 76 2
  let s77_2 := middleSum5 Y Z 77 2
  let μ76_76 := coprimeMiddleMean Y Z 76 76
  let μ76_77 := coprimeMiddleMean Y Z 76 77
  let μ77_76 := coprimeMiddleMean Y Z 77 76
  let b_prod : ℕ → ℝ := fun n => bandMask5 Y Z n * bandMask5 Y Z (n + 2)
  let hiFn : ℕ → ℝ := fun n => 3 * (M ^ 2 * cmp76_76 n + (M ^ 2 * μ76_76 - 1) * g_pre n)
  let loFn : ℕ → ℝ := fun n =>
    3 * (M ^ 2 * (cmp76_77 n + cmp77_76 n - cmp76_76 n) +
      ((M ^ 2 * μ76_77 - 1) + (M ^ 2 * μ77_76 - 1) - (M ^ 2 * μ76_76 - 1)) * g_pre n)
  have hwin_pos : ∀ n ∈ winI N, 0 < n := fun n hn => by
    have := (Finset.mem_Ioc.mp hn).1; omega
  have hg_pre_nn : ∀ n ∈ winI N, 0 ≤ g_pre n := fun n hn => by
    have hpos := hwin_pos n hn
    have hp1 : 0 ≤ preSieve5 ps true n := (cramer5_bounds Y n).1.trans (preSieve5_sandwich ps hpos).2
    have hp2 : 0 ≤ preSieve5 ps true (n + 2) := (cramer5_bounds Y (n + 2)).1.trans (preSieve5_sandwich ps (by omega)).2
    dsimp only [g_pre, mask₁]
    split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_one hp1) hp2
    · simp
  have hcmp_eq : ∀ k₁ k₂ n, g_pre n * (middleSum5 Y Z k₁ 0 n * middleSum5 Y Z k₂ 2 n) =
      centeredMiddleProd ps true true Y Z k₁ k₂ c₁ n + coprimeMiddleMean Y Z k₁ k₂ * g_pre n := by
    intro k₁ k₂ n
    dsimp only [centeredMiddleProd, g_pre, mask₁]
    ring
  have hpt_bounds : ∀ n ∈ winI N, loFn n ≤ pB n ∧ pB n ≤ hiFn n := by
    intro n hn
    have hb1_mp := middle_point_bounds Y Z 38 0 n
    have hb2_mp := middle_point_bounds Y Z 38 2 n
    simp only [show 2 * 38 + 1 = 77 by norm_num, show 2 * 38 = 76 by norm_num, add_zero] at hb1_mp hb2_mp
    have hbb1 := cramer_band_bounds_aux Y Z n hYZ
    have hbb2 := cramer_band_bounds_aux Y Z (n + 2) hYZ
    have hs := band_product_sandwich (bandMask5 Y Z n) (bandMask5 Y Z (n + 2))
      (M * s77_0 n) (M * s76_0 n) (M * s77_2 n) (M * s76_2 n)
      hbb1.1 hbb2.1 hb1_mp.1 hb1_mp.2 hb2_mp.1 hb2_mp.2
    have hg_nn := hg_pre_nn n hn
    have hhi_pt : g_pre n * (b_prod n - 1) ≤ M ^ 2 * cmp76_76 n + (M ^ 2 * μ76_76 - 1) * g_pre n := by
      have h1 : b_prod n - 1 ≤ M ^ 2 * (s76_0 n * s76_2 n) - 1 := by
        have hhs2 := hs.2; dsimp only [b_prod]; linarith
      calc g_pre n * (b_prod n - 1)
          ≤ g_pre n * (M ^ 2 * (s76_0 n * s76_2 n) - 1) := mul_le_mul_of_nonneg_left h1 hg_nn
        _ = M ^ 2 * (g_pre n * (s76_0 n * s76_2 n)) - g_pre n := by ring
        _ = M ^ 2 * (cmp76_76 n + μ76_76 * g_pre n) - g_pre n := by rw [hcmp_eq 76 76 n]
        _ = M ^ 2 * cmp76_76 n + (M ^ 2 * μ76_76 - 1) * g_pre n := by ring
    have hlo_pt : M ^ 2 * (cmp76_77 n + cmp77_76 n - cmp76_76 n) +
          ((M ^ 2 * μ76_77 - 1) + (M ^ 2 * μ77_76 - 1) - (M ^ 2 * μ76_76 - 1)) * g_pre n ≤
        g_pre n * (b_prod n - 1) := by
      have h1 : M ^ 2 * (s76_0 n * s77_2 n + s77_0 n * s76_2 n - s76_0 n * s76_2 n) - 1 ≤ b_prod n - 1 := by
        have hhs1 := hs.1; dsimp only [b_prod]; linarith
      calc M ^ 2 * (cmp76_77 n + cmp77_76 n - cmp76_76 n) +
            ((M ^ 2 * μ76_77 - 1) + (M ^ 2 * μ77_76 - 1) - (M ^ 2 * μ76_76 - 1)) * g_pre n
          = M ^ 2 * ((cmp76_77 n + μ76_77 * g_pre n) + (cmp77_76 n + μ77_76 * g_pre n) -
              (cmp76_76 n + μ76_76 * g_pre n)) - g_pre n := by ring
        _ = M ^ 2 * (g_pre n * (s76_0 n * s77_2 n) + g_pre n * (s77_0 n * s76_2 n) -
              g_pre n * (s76_0 n * s76_2 n)) - g_pre n := by
            rw [hcmp_eq 76 77 n, hcmp_eq 77 76 n, hcmp_eq 76 76 n]
        _ = g_pre n * (M ^ 2 * (s76_0 n * s77_2 n + s77_0 n * s76_2 n - s76_0 n * s76_2 n) - 1) := by ring
        _ ≤ g_pre n * (b_prod n - 1) := mul_le_mul_of_nonneg_left h1 hg_nn
    exact ⟨by dsimp only [loFn, pB]; linarith, by dsimp only [hiFn, pB]; linarith⟩
  have hlo_conv : boxConv N loFn h m ≤ boxConv N pB h m :=
    boxConv_mono_left (fun n hn => (hpt_bounds n hn).1) hh
  have hhi_conv : boxConv N pB h m ≤ boxConv N hiFn h m :=
    boxConv_mono_left (fun n hn => (hpt_bounds n hn).2) hh
  have hm_76_76 := hmean_bd 76 76 (by decide) (by decide) (by decide) (by decide)
  have hm_76_77 := hmean_bd 76 77 (by decide) (by decide) (by decide) (by decide)
  have hm_77_76 := hmean_bd 77 76 (by decide) (by decide) (by decide) (by decide)
  have hg_nn_conv : 0 ≤ boxConv N g_pre h m := by
    unfold boxConv
    refine Finset.sum_nonneg fun n hn => ?_
    split_ifs with hc
    · exact mul_nonneg (hg_pre_nn n hn) (hh (m - n) hc.2)
    · exact le_rfl
  have hM2_le : M ^ 2 ≤ 3600 := by
    calc M ^ 2 ≤ (60 : ℝ) ^ 2 := pow_le_pow_left₀ hM_pos.le hM_le60 2
      _ = 3600 := by norm_num
  have hhi_abs : |boxConv N hiFn h m| ≤
      3 * (3600 * (|boxConv N cmp76_76 h m| + |boxConv N cmp76_77 h m| + |boxConv N cmp77_76 h m|) +
        (3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m) := by
    have heq : boxConv N hiFn h m =
        3 * (M ^ 2 * boxConv N cmp76_76 h m + (M ^ 2 * μ76_76 - 1) * boxConv N g_pre h m) := by
      dsimp only [hiFn]; rw [boxConv_scale, boxConv_add_left, boxConv_scale, boxConv_scale]
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |M ^ 2 * boxConv N cmp76_76 h m + (M ^ 2 * μ76_76 - 1) * boxConv N g_pre h m|
        ≤ |M ^ 2 * boxConv N cmp76_76 h m| + |(M ^ 2 * μ76_76 - 1) * boxConv N g_pre h m| := abs_add_le _ _
      _ = M ^ 2 * |boxConv N cmp76_76 h m| + |M ^ 2 * μ76_76 - 1| * boxConv N g_pre h m := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg M), abs_mul, abs_of_nonneg hg_nn_conv]
      _ ≤ 3600 * (|boxConv N cmp76_76 h m| + |boxConv N cmp76_77 h m| + |boxConv N cmp77_76 h m|) +
            (3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m := by
          have ha := mul_le_mul_of_nonneg_right hM2_le (abs_nonneg (boxConv N cmp76_76 h m))
          have hb : |boxConv N cmp76_76 h m| ≤ |boxConv N cmp76_76 h m| + |boxConv N cmp76_77 h m| +
              |boxConv N cmp77_76 h m| := by
            linarith [abs_nonneg (boxConv N cmp76_77 h m), abs_nonneg (boxConv N cmp77_76 h m)]
          have h1 := ha.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
          have h2 : |M ^ 2 * μ76_76 - 1| * boxConv N g_pre h m ≤ (3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m :=
            mul_le_mul_of_nonneg_right (hm_76_76.trans (by norm_num)) hg_nn_conv
          linarith
  have hlo_abs : |boxConv N loFn h m| ≤
      3 * (3600 * (|boxConv N cmp76_76 h m| + |boxConv N cmp76_77 h m| + |boxConv N cmp77_76 h m|) +
        (3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m) := by
    have heq : boxConv N loFn h m =
        3 * (M ^ 2 * (boxConv N cmp76_77 h m + boxConv N cmp77_76 h m - boxConv N cmp76_76 h m) +
          ((M ^ 2 * μ76_77 - 1) + (M ^ 2 * μ77_76 - 1) - (M ^ 2 * μ76_76 - 1)) * boxConv N g_pre h m) := by
      dsimp only [loFn]
      rw [boxConv_scale, boxConv_add_left, boxConv_scale, boxConv_sub_left, boxConv_add_left, boxConv_scale]
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have htri1 : |boxConv N cmp76_77 h m + boxConv N cmp77_76 h m - boxConv N cmp76_76 h m| ≤
        |boxConv N cmp76_76 h m| + |boxConv N cmp76_77 h m| + |boxConv N cmp77_76 h m| := by
      have := (abs_sub (boxConv N cmp76_77 h m + boxConv N cmp77_76 h m) (boxConv N cmp76_76 h m)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have htri2 : |(M ^ 2 * μ76_77 - 1) + (M ^ 2 * μ77_76 - 1) - (M ^ 2 * μ76_76 - 1)| ≤ (3 / 10 ^ 17 : ℝ) := by
      have := (abs_sub ((M ^ 2 * μ76_77 - 1) + (M ^ 2 * μ77_76 - 1)) (M ^ 2 * μ76_76 - 1)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    calc |M ^ 2 * _ + _ * boxConv N g_pre h m|
        ≤ M ^ 2 * |boxConv N cmp76_77 h m + boxConv N cmp77_76 h m - boxConv N cmp76_76 h m| +
            |(M ^ 2 * μ76_77 - 1) + (M ^ 2 * μ77_76 - 1) - (M ^ 2 * μ76_76 - 1)| * boxConv N g_pre h m := by
          have := abs_add_le (M ^ 2 * (boxConv N cmp76_77 h m + boxConv N cmp77_76 h m - boxConv N cmp76_76 h m))
            (((M ^ 2 * μ76_77 - 1) + (M ^ 2 * μ77_76 - 1) - (M ^ 2 * μ76_76 - 1)) * boxConv N g_pre h m)
          rwa [abs_mul, abs_of_nonneg (sq_nonneg M), abs_mul, abs_of_nonneg hg_nn_conv] at this
      _ ≤ 3600 * (|boxConv N cmp76_76 h m| + |boxConv N cmp76_77 h m| + |boxConv N cmp77_76 h m|) +
            (3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m := by
          have h1 := mul_le_mul hM2_le htri1 (abs_nonneg _) (by norm_num)
          have h2 := mul_le_mul_of_nonneg_right htri2 hg_nn_conv
          linarith
  have hlo1 := (abs_le.mp hlo_abs).1
  have hhi2 := (abs_le.mp hhi_abs).2
  exact abs_le.mpr ⟨hlo1.trans hlo_conv, hhi_conv.trans hhi2⟩

private lemma cramer_frozen_pt_diff (N Y Z : ℕ) (ps : PreSieveSpec Y)
    (h : ℕ → ℝ) (c₁ m : ℕ) (K t : ℝ)
    (hK : 0 ≤ K) (hN2 : (2 : ℝ) ≤ N)
    (hN_r1 : (1 : ℝ) / (N : ℝ) ^ (1 / 100000 : ℝ) ≤ 1 / (3 * 10 ^ 11))
    (hYZ : Y ≤ Z)
    (hM_le60 : midScale5 (midPrimes5 Y Z) ≤ 60)
    (hM_pos : 0 < midScale5 (midPrimes5 Y Z))
    (hh : ∀ b ∈ winI N, 0 ≤ h b)
    (hY_eq : Y = Y_cram N) (hZ_eq : Z = Z_cram N)
    (hdiff_clean : 0 ≤ boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
          (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2))) h m ∧
      boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
          (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2))) h m ≤
        (10800 * K) * (5 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m)
    (hsmall_clean : boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
        cramer5 Y n * cramer5 Y (n + 2)) h m ≤ (10800 * K) * (N : ℝ) * singSeries5 m)
    (hmean_bd : ∀ k₁ k₂, 76 ≤ k₁ → k₁ ≤ 77 → 76 ≤ k₂ → k₂ ≤ 77 →
      |midScale5 (midPrimes5 Y Z) ^ 2 * coprimeMiddleMean Y Z k₁ k₂ - 1| ≤ (1 / 10 ^ 17 : ℝ))
    (ht_def : t = ((K + 1) * (N : ℝ) ^ (1 - 1 / 100000 : ℝ)) / (3 * 10800))
    (hmem_cmp : |boxConv N (centeredMiddleProd ps true true Y Z 76 76 c₁) h m| < t ∧
      |boxConv N (centeredMiddleProd ps true true Y Z 76 77 c₁) h m| < t ∧
      |boxConv N (centeredMiddleProd ps true true Y Z 77 76 c₁) h m| < t) :
    |boxConv N (pairModel N c₁) h m - boxConv N (smallPairModel N c₁) h m| ≤
      (1 / 10 ^ 10) * (K + 1) * (N : ℝ) * singSeries5 m := by
  subst hY_eq; subst hZ_eq
  let Y := Y_cram N
  let Z := Z_cram N
  let M := midScale5 (midPrimes5 Y Z)
  have hs_ge1 : 1 ≤ singSeries5 m := singSeries5_ge_one m
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) ≤ N := hN_pos.le
  have hNs : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg hN0 (zero_le_one.trans hs_ge1)
  let mask₁ : ℕ → ℝ := fun n => if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0
  let g_cram : ℕ → ℝ := fun n => mask₁ n * cramer5 Y n * cramer5 Y (n + 2)
  let g_pre : ℕ → ℝ := fun n => mask₁ n * preSieve5 ps true n * preSieve5 ps true (n + 2)
  let diffCram : ℕ → ℝ := fun n => mask₁ n * (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2))
  let b_prod : ℕ → ℝ := fun n => bandMask5 Y Z n * bandMask5 Y Z (n + 2)
  have hg_pre_conv : boxConv N g_pre h m ≤ (10801 * K) * (N : ℝ) * singSeries5 m := by
    have hsplit : boxConv N g_pre h m = boxConv N g_cram h m + boxConv N diffCram h m := by
      rw [← boxConv_add_left]
      unfold boxConv
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> [dsimp only [g_pre, g_cram, diffCram]; simp]
      ring
    rw [hsplit]
    have hdiff_le : boxConv N diffCram h m ≤ K * (N : ℝ) * singSeries5 m := by
      have hcoeff : (10800 * K) * (5 / 10 ^ 21 : ℝ) ≤ K := by
        have hc : 10800 * (5 / 10 ^ 21 : ℝ) ≤ 1 := by norm_num
        calc (10800 * K) * (5 / 10 ^ 21 : ℝ) = K * (10800 * (5 / 10 ^ 21 : ℝ)) := by ring
          _ ≤ K * 1 := mul_le_mul_of_nonneg_left hc hK
          _ = K := mul_one K
      calc boxConv N diffCram h m
          ≤ (10800 * K) * (5 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := hdiff_clean.2
        _ = ((10800 * K) * (5 / 10 ^ 21 : ℝ)) * ((N : ℝ) * singSeries5 m) := by ring
        _ ≤ K * ((N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_right hcoeff hNs
        _ = K * (N : ℝ) * singSeries5 m := by ring
    linarith [hsmall_clean]
  let F_diff : ℕ → ℝ := fun n => pairModel N c₁ n - smallPairModel N c₁ n
  have hsub_eq : boxConv N (pairModel N c₁) h m - boxConv N (smallPairModel N c₁) h m =
      boxConv N F_diff h m := (boxConv_sub_left N _ _ h m).symm
  rw [hsub_eq]
  let pA : ℕ → ℝ := fun n => 3 * (g_cram n - g_pre n) * b_prod n
  let pB : ℕ → ℝ := fun n => 3 * (g_pre n * (b_prod n - 1))
  let pC : ℕ → ℝ := fun n => 3 * diffCram n
  have hdecomp : ∀ n ∈ winI N, F_diff n = pA n + pB n + pC n := fun n hn => by
    dsimp only [F_diff, pA, pB, pC, pairModel, smallPairModel, g_cram, g_pre, diffCram, b_prod, mask₁]
    by_cases hc1 : Nat.ModEq 18 n c₁
    · simp only [hn, hc1, and_self, ↓reduceIte]
      rw [cramer5_band_product hYZ n, cramer5_band_product hYZ (n + 2)]
      ring
    · simp [hc1]
  have hconv_sum : boxConv N F_diff h m = boxConv N pA h m + boxConv N pB h m + boxConv N pC h m := by
    calc boxConv N F_diff h m
        = boxConv N (fun n => pA n + pB n + pC n) h m := by
            unfold boxConv
            refine Finset.sum_congr rfl fun n hn => ?_
            split_ifs <;> [rw [hdecomp n hn]; rfl]
      _ = boxConv N (fun n => pA n + pB n) h m + boxConv N pC h m := boxConv_add_left N _ pC h m
      _ = boxConv N pA h m + boxConv N pB h m + boxConv N pC h m := by rw [boxConv_add_left]
  have hAC_bd : |boxConv N pA h m| ≤ 10800 * boxConv N diffCram h m ∧
      |boxConv N pC h m| ≤ 3 * boxConv N diffCram h m := by
    have hpA_bounds : ∀ n ∈ winI N, -(10800 * diffCram n) ≤ pA n ∧ pA n ≤ 10800 * diffCram n := fun n hn => by
      have hb1 := cramer_band_bounds_aux Y Z n hYZ
      have hb2 := cramer_band_bounds_aux Y Z (n + 2) hYZ
      have hM_nn : 0 ≤ M := hM_pos.le
      have hbm_nn : 0 ≤ b_prod n := mul_nonneg hb1.1 hb2.1
      have hbm_le : b_prod n ≤ 3600 := by
        calc bandMask5 Y Z n * bandMask5 Y Z (n + 2) ≤ M * M := mul_le_mul hb1.2 hb2.2 hb2.1 hM_nn
          _ ≤ 60 * 60 := mul_le_mul hM_le60 hM_le60 hM_nn (by norm_num)
          _ = 3600 := by norm_num
      have hdiff_eq : g_cram n - g_pre n = -diffCram n := by dsimp only [g_cram, g_pre, diffCram]; ring
      have hd_nn : 0 ≤ diffCram n := by
        dsimp only [diffCram, mask₁]
        split_ifs with hc1
        · rw [one_mul]
          have h0 : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hps1 := (preSieve5_sandwich ps h0).2
          have hps2 := (preSieve5_sandwich ps (by omega : 0 < n + 2)).2
          have h12 := mul_le_mul hps1 hps2 (cramer5_bounds Y _).1 ((cramer5_bounds Y _).1.trans hps1)
          linarith
        · simp
      dsimp only [pA]; rw [hdiff_eq]
      have hneg : 3 * (-diffCram n) * b_prod n = -(3 * b_prod n * diffCram n) := by ring
      rw [hneg]
      have h1 : 0 ≤ 3 * b_prod n * diffCram n := mul_nonneg (mul_nonneg (by norm_num) hbm_nn) hd_nn
      have h2 : 3 * b_prod n * diffCram n ≤ 10800 * diffCram n := mul_le_mul_of_nonneg_right (by linarith) hd_nn
      exact ⟨by linarith, (neg_nonpos.mpr h1).trans (by linarith)⟩
    have hA_lo : boxConv N (fun n => -(10800 * diffCram n)) h m ≤ boxConv N pA h m :=
      boxConv_mono_left (fun n hn => (hpA_bounds n hn).1) hh
    have hA_hi : boxConv N pA h m ≤ boxConv N (fun n => 10800 * diffCram n) h m :=
      boxConv_mono_left (fun n hn => (hpA_bounds n hn).2) hh
    have hA_lo' : -(10800 * boxConv N diffCram h m) ≤ boxConv N pA h m := by
      have heq_neg : (fun n => -(10800 * diffCram n)) = (fun n => (-10800 : ℝ) * diffCram n) :=
        funext fun n => by ring
      rw [heq_neg, boxConv_scale] at hA_lo
      linarith
    have hA_hi' : boxConv N pA h m ≤ 10800 * boxConv N diffCram h m := by simpa [boxConv_scale] using hA_hi
    have hC_eq : boxConv N pC h m = 3 * boxConv N diffCram h m := boxConv_scale N 3 diffCram h m
    refine ⟨abs_le.mpr ⟨hA_lo', hA_hi'⟩, ?_⟩
    rw [hC_eq, abs_of_nonneg (mul_nonneg (by norm_num) hdiff_clean.1)]
  have hB_bd := cramer_frozen_pB_bound N Y Z ps h c₁ m hh hYZ hM_le60 hM_pos hmean_bd
  have hB_num : |boxConv N pB h m| ≤ (2 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
    have hbes_term : 3 * (3600 * (|boxConv N (centeredMiddleProd ps true true Y Z 76 76 c₁) h m| +
          |boxConv N (centeredMiddleProd ps true true Y Z 76 77 c₁) h m| +
          |boxConv N (centeredMiddleProd ps true true Y Z 77 76 c₁) h m|)) ≤
        (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
      have h1 : 3 * (3600 * (|boxConv N (centeredMiddleProd ps true true Y Z 76 76 c₁) h m| +
            |boxConv N (centeredMiddleProd ps true true Y Z 76 77 c₁) h m| +
            |boxConv N (centeredMiddleProd ps true true Y Z 77 76 c₁) h m|)) ≤
          (K + 1) * (N : ℝ) ^ (1 - 1 / 100000 : ℝ) := by
        have h3t : |boxConv N (centeredMiddleProd ps true true Y Z 76 76 c₁) h m| +
            |boxConv N (centeredMiddleProd ps true true Y Z 76 77 c₁) h m| +
            |boxConv N (centeredMiddleProd ps true true Y Z 77 76 c₁) h m| ≤ 3 * t := by
          linarith [hmem_cmp.1, hmem_cmp.2.1, hmem_cmp.2.2]
        have heq : 3 * (3600 * (3 * t)) = (K + 1) * (N : ℝ) ^ (1 - 1 / 100000 : ℝ) := by
          rw [ht_def]; ring
        linarith
      have hinv : (N : ℝ) ^ (1 - 1 / 100000 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 100000 : ℝ) := by
        rw [Real.rpow_sub hN_pos, Real.rpow_one]
      have hr_bd : (N : ℝ) ^ (1 - 1 / 100000 : ℝ) ≤ (1 / 10 ^ 11 : ℝ) * (N : ℝ) * singSeries5 m := by
        rw [hinv, div_eq_mul_inv]
        have hinv_le : ((N : ℝ) ^ (1 / 100000 : ℝ))⁻¹ ≤ 1 / (3 * 10 ^ 11 : ℝ) := by
          simpa [one_div] using hN_r1
        have h1' : (N : ℝ) * ((N : ℝ) ^ (1 / 100000 : ℝ))⁻¹ ≤ (N : ℝ) * (1 / (3 * 10 ^ 11 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le hN0
        have h2' : (N : ℝ) * (1 / (3 * 10 ^ 11 : ℝ)) ≤ (1 / 10 ^ 11 : ℝ) * (N : ℝ) := by linarith
        have h3' : (1 / 10 ^ 11 : ℝ) * (N : ℝ) * 1 ≤ (1 / 10 ^ 11 : ℝ) * (N : ℝ) * singSeries5 m :=
          mul_le_mul_of_nonneg_left hs_ge1 (mul_nonneg (by norm_num) hN0)
        exact h1'.trans (h2'.trans (by simpa using h3'))
      have hK1 : 0 ≤ K + 1 := by linarith
      calc _ ≤ (K + 1) * (N : ℝ) ^ (1 - 1 / 100000 : ℝ) := h1
        _ ≤ (K + 1) * ((1 / 10 ^ 11 : ℝ) * (N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_left hr_bd hK1
        _ = (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by ring
    have hmean_term : 3 * ((3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m) ≤
        (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
      have hcoeff : 3 * (3 / 10 ^ 17 : ℝ) * (10801 * K) ≤ (1 / 10 ^ 11 : ℝ) * (K + 1) := by
        have hc : 3 * (3 / 10 ^ 17 : ℝ) * 10801 ≤ 1 / 10 ^ 11 := by norm_num
        calc 3 * (3 / 10 ^ 17 : ℝ) * (10801 * K)
            = (3 * (3 / 10 ^ 17 : ℝ) * 10801) * K := by ring
          _ ≤ (1 / 10 ^ 11 : ℝ) * K := mul_le_mul_of_nonneg_right hc hK
          _ ≤ (1 / 10 ^ 11 : ℝ) * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      calc 3 * ((3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m)
          ≤ 3 * ((3 / 10 ^ 17 : ℝ) * ((10801 * K) * (N : ℝ) * singSeries5 m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_pre_conv (by norm_num)) (by norm_num)
        _ = (3 * (3 / 10 ^ 17 : ℝ) * (10801 * K)) * ((N : ℝ) * singSeries5 m) := by ring
        _ ≤ ((1 / 10 ^ 11 : ℝ) * (K + 1)) * ((N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_right hcoeff hNs
        _ = (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by ring
    linarith [hB_bd]
  have hAC_num : |boxConv N pA h m| + |boxConv N pC h m| ≤
      (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
    have hcoeff : 10803 * (10800 * K) * (5 / 10 ^ 21 : ℝ) ≤ (1 / 10 ^ 11 : ℝ) * (K + 1) := by
      have hc : 10803 * 10800 * (5 / 10 ^ 21 : ℝ) ≤ 1 / 10 ^ 11 := by norm_num
      calc 10803 * (10800 * K) * (5 / 10 ^ 21 : ℝ)
          = (10803 * 10800 * (5 / 10 ^ 21 : ℝ)) * K := by ring
        _ ≤ (1 / 10 ^ 11 : ℝ) * K := mul_le_mul_of_nonneg_right hc hK
        _ ≤ (1 / 10 ^ 11 : ℝ) * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    calc |boxConv N pA h m| + |boxConv N pC h m|
        ≤ 10803 * boxConv N diffCram h m := by linarith [hAC_bd.1, hAC_bd.2]
      _ ≤ 10803 * ((10800 * K) * (5 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m) :=
          mul_le_mul_of_nonneg_left hdiff_clean.2 (by norm_num)
      _ = (10803 * (10800 * K) * (5 / 10 ^ 21 : ℝ)) * ((N : ℝ) * singSeries5 m) := by ring
      _ ≤ ((1 / 10 ^ 11 : ℝ) * (K + 1)) * ((N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_right hcoeff hNs
      _ = (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by ring
  rw [hconv_sum]
  calc |boxConv N pA h m + boxConv N pB h m + boxConv N pC h m|
      ≤ |boxConv N pA h m| + |boxConv N pB h m| + |boxConv N pC h m| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (3 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by linarith
    _ ≤ (1 / 10 ^ 10 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
        have hK1_nn : 0 ≤ K + 1 := by linarith
        have hKNs : 0 ≤ (K + 1) * (N : ℝ) * singSeries5 m :=
          mul_nonneg (mul_nonneg hK1_nn hN0) (zero_le_one.trans hs_ge1)
        calc (3 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m
            = (3 / 10 ^ 11 : ℝ) * ((K + 1) * (N : ℝ) * singSeries5 m) := by ring
          _ ≤ (1 / 10 ^ 10 : ℝ) * ((K + 1) * (N : ℝ) * singSeries5 m) :=
              mul_le_mul_of_nonneg_right (by norm_num) hKNs
          _ = (1 / 10 ^ 10 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by ring

theorem cramer_on_frozen_test :
    ∀ᶠ N : ℕ in atTop, ∀ (c₁ c₂ : ℕ), c₁ ∈ R18 → c₂ ∈ R18 →
      ∀ {K : ℝ}, 0 ≤ K → ∀ (h : ℕ → ℝ),
        (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
        ∃ E ⊆ Finset.Ioc N (2 * N), (E.card : ℝ) ≤ (N : ℝ) ^ (1 - 1 / 10000 : ℝ) ∧
          ∀ m ∈ Finset.Ioc N (2 * N), m ∉ E → Nat.ModEq 18 m (c₁ + c₂) →
            |boxConv N (pairModel N c₁) h m - boxConv N (smallPairModel N c₁) h m| ≤
              (1 / 10 ^ 10) * (K + 1) * (N : ℝ) * singSeries5 m := by
  filter_upwards [modelNorm5_Y_cram_eventually, midScale5_Z_Y_eventually,
      exists_blockBrun5_eventually, presieved_middle_fourier_bound, cramer_frozen_num_eventually] with
    N ⟨hY2N, hY3, hYZ, hmodY, hmodZ, _⟩ ⟨hZY, _⟩ ⟨bb, hbbD, hbbCard⟩ hfourier
    ⟨hN1, hN_r1, hN_err, hN_d4, hN_markov, hN_mean⟩
  intro c₁ c₂ _ _ K hK h hh
  let Y := Y_cram N
  let Z := Z_cram N
  let ps := bb.toPreSieveSpec
  let M := midScale5 (midPrimes5 Y Z)
  have hM_eq : M = modelNorm5 Z / modelNorm5 Y := midScale5_eq_div hYZ
  have hM_ge1 : 1 ≤ M := by
    rw [hM_eq, one_le_div (modelNorm5_pos Y)]
    exact modelNorm5_mono hYZ
  have hM_le60 : M ≤ 60 := hM_eq.symm ▸ hZY
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hb_all := cramer_frozen_h_bound N c₂ K hK h hh hYZ hM_le60 hM_pos
  let cmp76_76 := centeredMiddleProd ps true true Y Z 76 76 c₁
  let cmp76_77 := centeredMiddleProd ps true true Y Z 76 77 c₁
  let cmp77_76 := centeredMiddleProd ps true true Y Z 77 76 c₁
  let t : ℝ := ((K + 1) * (N : ℝ) ^ (1 - 1 / 100000 : ℝ)) / (3 * 10800)
  have ht_pos : 0 < t := by
    have hK1 : 0 < K + 1 := by linarith
    have hN0 : (0 : ℝ) < N := by linarith
    exact div_pos (mul_pos hK1 (Real.rpow_pos_of_pos hN0 _)) (by norm_num)
  let E_76_76 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp76_76 h m|)
  let E_76_77 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp76_77 h m|)
  let E_77_76 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp77_76 h m|)
  let E := E_76_76 ∪ E_76_77 ∪ E_77_76
  have hL2_h := cramer_frozen_h_L2 N c₂ (by linarith : (1 : ℝ) ≤ N) K hK h hh hmodZ
  have hE_sub_card : ∀ k₁ k₂, k₁ ≤ 77 → k₂ ≤ 77 →
      (((Finset.Ioc N (2 * N)).filter (fun m =>
        t ≤ |boxConv N (centeredMiddleProd ps true true Y Z k₁ k₂ c₁) h m|)).card : ℝ) ≤
        (1 / 3 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := fun k₁ k₂ hk₁ hk₂ => by
    have hN_pos : (0 : ℝ) < N := by linarith
    have ht_sq : t ^ 2 = ((K + 1) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ)) / (3 * 10800) ^ 2 := by
      dsimp only [t]; rw [div_pow, mul_pow, sq ((N : ℝ) ^ (1 - 1 / 100000 : ℝ)), ← Real.rpow_add hN_pos]
      congr 2; norm_num
    exact (markov_bessel_card_aux N hN_pos K t ht_pos ht_sq (by linarith)
      (centeredMiddleProd ps true true Y Z k₁ k₂ c₁) h (fun θ => hfourier bb hbbD hk₁ hk₂ θ) hL2_h).trans
      hN_markov
  refine ⟨E, ?_, ?_, ?_⟩
  · exact Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  · have h1 := hE_sub_card 76 76 (by decide) (by decide)
    have h2 := hE_sub_card 76 77 (by decide) (by decide)
    have h3 := hE_sub_card 77 76 (by decide) (by decide)
    have hcard_u : (E.card : ℝ) ≤ (E_76_76.card : ℝ) + (E_76_77.card : ℝ) + (E_77_76.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · intro m hm hmE hm_mod
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hm2N : m ≤ 2 * N := (Finset.mem_Ioc.mp hm).2
    have hmem_cmp : |boxConv N cmp76_76 h m| < t ∧ |boxConv N cmp76_77 h m| < t ∧
        |boxConv N cmp77_76 h m| < t := by
      refine ⟨?_, ?_, ?_⟩
      · by_contra hle; push Not at hle
        exact hmE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hle⟩)))
      · by_contra hle; push Not at hle
        exact hmE (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hle⟩)))
      · by_contra hle; push Not at hle
        exact hmE (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hle⟩))
    have hK10800 : 0 ≤ 10800 * K := mul_nonneg (by norm_num) hK
    have hdiff_ps := preSieve_cramer_diff_boxConv bb hm2N hm_pos hm_mod hK10800 hb_all
    dsimp only at hdiff_ps
    have hsmall := boxConv_smallCramer_le bb hm2N hm_pos hm_mod hK10800 hb_all
    have hs_ge1 : 1 ≤ singSeries5 m := singSeries5_ge_one m
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have hm4 : (modelNorm5 Y) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (modelNorm5_pos Y).le hmodY 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have hD4 : (bb.D_lim : ℝ) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 100 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbbD 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have hdiff_clean : 0 ≤ boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
            (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2))) h m ∧
        boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
            (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2))) h m ≤
          (10800 * K) * (5 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by
      refine ⟨hdiff_ps.1, hdiff_ps.2.trans ?_⟩
      have herr_tail : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
          (2 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by
        have hY_le : (Y : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := by
          have h1 : (Y : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
          have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
          linarith
        have hb1 : 2 * (Fintype.card bb.ι : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbbCard (by norm_num)
        have hb12 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) ≤
            2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) :=
          mul_le_mul hb1 hY_le (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
        have hb123 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 ≤
            2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) :=
          mul_le_mul hb12 hm4 (pow_nonneg (modelNorm5_pos Y).le 4)
            (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by positivity))
        have hb123_nn : 0 ≤ 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
            (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg h2N_pos.le _))) (Real.rpow_nonneg h2N_pos.le _)
        have hb1234 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
            2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
              (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) :=
          mul_le_mul hb123 hD4 (pow_nonneg (Nat.cast_nonneg _) 4) hb123_nn
        have hb_mul : 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
              (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) ≤
            2 * ((1 / 10 ^ 21 : ℝ) * (N : ℝ)) := by
          have heq : 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
                (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) =
              2 * (2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) *
                (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ)) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hN_err (by norm_num)
        have hb_ser : (2 / 10 ^ 21 : ℝ) * (N : ℝ) * 1 ≤ (2 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m :=
          mul_le_mul_of_nonneg_left hs_ge1 (mul_nonneg (by norm_num) hN0)
        linarith [hb1234.trans hb_mul]
      have hsum : 3 / (10 : ℝ) ^ 21 * (N : ℝ) * singSeries5 m +
            2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
          (5 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by linarith
      exact (mul_le_mul_of_nonneg_left hsum hK10800).trans_eq (by ring)
    have hsmall_clean : boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
          cramer5 Y n * cramer5 Y (n + 2)) h m ≤ (10800 * K) * (N : ℝ) * singSeries5 m := by
      refine hsmall.trans ?_
      have h1 : (2 * (N : ℝ) / 18) * 2 * singSeries5 m + (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
          (N : ℝ) * singSeries5 m := by
        have hmD : (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * (N : ℝ) :=
          (mul_le_mul hm4 hD4 (pow_nonneg (Nat.cast_nonneg _) 4) (Real.rpow_nonneg h2N_pos.le _)).trans hN_d4
        have h2N18 : (2 * (N : ℝ) / 18) * 2 * singSeries5 m ≤ (1 / 2 : ℝ) * (N : ℝ) * singSeries5 m :=
          mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hs_ge1)
        have hmD_s : (1 / 2 : ℝ) * (N : ℝ) * 1 ≤ (1 / 2 : ℝ) * (N : ℝ) * singSeries5 m :=
          mul_le_mul_of_nonneg_left hs_ge1 (mul_nonneg (by norm_num) hN0)
        linarith
      exact (mul_le_mul_of_nonneg_left h1 hK10800).trans_eq (by ring)
    have hmean_bd := cramer_frozen_mean_bd N hN1 hY3 hYZ hM_le60 hM_pos hN_mean
    exact cramer_frozen_pt_diff N Y Z ps h c₁ m K t hK hN1 hN_r1 hYZ hM_le60 hM_pos
      (fun b hb => (hh b hb).1) rfl rfl hdiff_clean hsmall_clean hmean_bd rfl hmem_cmp

private lemma cramer_small_h_L2 (N c₂ : ℕ) (hN1 : (1 : ℝ) ≤ N)
    (hmY : modelNorm5 (Y_cram N) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ)) :
    ∑ b ∈ winI N, (smallPairModel N c₂ b) ^ 2 ≤
      ((1 + 1 : ℝ) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (1 + 4 / 1000000 : ℝ) := by
  have h2N0 : (0 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hpt : ∀ b ∈ winI N, (smallPairModel N c₂ b) ^ 2 ≤
      9 * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := fun b hb => by
    unfold smallPairModel
    by_cases hc2 : Nat.ModEq 18 b c₂
    · simp only [hb, hc2, and_self, ↓reduceIte]
      have hb1 := (cramer5_bounds (Y_cram N) b).1
      have hb2 := (cramer5_bounds (Y_cram N) (b + 2)).1
      have hm_le : cramer5 (Y_cram N) b * cramer5 (Y_cram N) (b + 2) ≤ (modelNorm5 (Y_cram N)) ^ 2 := by
        have h1 : cramer5 (Y_cram N) b ≤ modelNorm5 (Y_cram N) := (cramer5_bounds (Y_cram N) b).2
        have h2 : cramer5 (Y_cram N) (b + 2) ≤ modelNorm5 (Y_cram N) := (cramer5_bounds (Y_cram N) (b + 2)).2
        exact (mul_le_mul h1 h2 hb2 (modelNorm5_pos _).le).trans_eq (sq _).symm
      have hm4 : (modelNorm5 (Y_cram N)) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := by
        have h1 := pow_le_pow_left₀ (modelNorm5_pos _).le hmY 4
        rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N0] at h1
        exact h1.trans_eq (by congr 1; norm_num)
      have hsq : (3 * cramer5 (Y_cram N) b * cramer5 (Y_cram N) (b + 2)) ^ 2 ≤
          9 * (modelNorm5 (Y_cram N)) ^ 4 := by
        have h0 : 0 ≤ cramer5 (Y_cram N) b * cramer5 (Y_cram N) (b + 2) := mul_nonneg hb1 hb2
        have hsq' : (cramer5 (Y_cram N) b * cramer5 (Y_cram N) (b + 2)) ^ 2 ≤
            ((modelNorm5 (Y_cram N)) ^ 2) ^ 2 := pow_le_pow_left₀ h0 hm_le 2
        calc (3 * cramer5 (Y_cram N) b * cramer5 (Y_cram N) (b + 2)) ^ 2
            = 9 * (cramer5 (Y_cram N) b * cramer5 (Y_cram N) (b + 2)) ^ 2 := by ring
          _ ≤ 9 * ((modelNorm5 (Y_cram N)) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq' (by norm_num)
          _ = 9 * (modelNorm5 (Y_cram N)) ^ 4 := by ring
      exact hsq.trans (mul_le_mul_of_nonneg_left hm4 (by norm_num))
    · simp only [hb, hc2, and_false, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hcard : ((winI N).card : ℝ) ≤ 2 * (N : ℝ) := by
    have hsub : winI N ⊆ Finset.Ioc 0 (2 * N) := Finset.Ioc_subset_Ioc_left (Nat.zero_le _)
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])
  calc ∑ b ∈ winI N, (smallPairModel N c₂ b) ^ 2
      ≤ ∑ _b ∈ winI N, 9 * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := Finset.sum_le_sum hpt
    _ = (winI N).card * (9 * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ)) := by simp
    _ ≤ (2 * (N : ℝ)) * (9 * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ((1 + 1 : ℝ) * 10800) ^ 2 * (2 * (N : ℝ)) ^ (1 + 4 / 1000000 : ℝ) := by
        rw [Real.rpow_add h2Npos, Real.rpow_one]
        have hp : 0 ≤ (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := by positivity
        nlinarith

theorem cramer_on_small_pairModel :
    ∀ᶠ N : ℕ in atTop, ∀ (c₁ c₂ : ℕ), c₁ ∈ R18 → c₂ ∈ R18 →
      ∃ E ⊆ Finset.Ioc N (2 * N), (E.card : ℝ) ≤ (N : ℝ) ^ (1 - 1 / 10000 : ℝ) ∧
        ∀ m ∈ Finset.Ioc N (2 * N), m ∉ E → Nat.ModEq 18 m (c₁ + c₂) →
          |boxConv N (pairModel N c₁) (smallPairModel N c₂) m -
            boxConv N (smallPairModel N c₁) (smallPairModel N c₂) m| ≤
              (2 / 10 ^ 10) * (N : ℝ) * singSeries5 m := by
  filter_upwards [modelNorm5_Y_cram_eventually, midScale5_Z_Y_eventually,
      exists_blockBrun5_eventually, presieved_middle_fourier_bound, cramer_frozen_num_eventually] with
    N ⟨hY2N, hY3, hYZ, hmodY, hmodZ, _⟩ ⟨hZY, _⟩ ⟨bb, hbbD, hbbCard⟩ hfourier
    ⟨hN1, hN_r1, hN_err, hN_d4, hN_markov, hN_mean⟩
  intro c₁ c₂ _ _
  let Y := Y_cram N
  let Z := Z_cram N
  let ps := bb.toPreSieveSpec
  let M := midScale5 (midPrimes5 Y Z)
  have hM_eq : M = modelNorm5 Z / modelNorm5 Y := midScale5_eq_div hYZ
  have hM_ge1 : 1 ≤ M := by
    rw [hM_eq, one_le_div (modelNorm5_pos Y)]
    exact modelNorm5_mono hYZ
  have hM_le60 : M ≤ 60 := hM_eq.symm ▸ hZY
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let h := smallPairModel N c₂
  have hb_all : ∀ b ∈ winI N, 0 ≤ h b ∧
      h b ≤ (10800 * (1 : ℝ)) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 Y b * cramer5 Y (b + 2) := by
    intro b hb
    dsimp only [h, smallPairModel]
    have hc1 := (cramer5_bounds Y b).1
    have hc2 := (cramer5_bounds Y (b + 2)).1
    have hmul : 0 ≤ cramer5 Y b * cramer5 Y (b + 2) := mul_nonneg hc1 hc2
    by_cases hc : Nat.ModEq 18 b c₂
    · simp only [hb, hc, and_self, ↓reduceIte, mul_one]
      constructor
      · positivity
      · linarith
    · simp [hc]
  let cmp76_76 := centeredMiddleProd ps true true Y Z 76 76 c₁
  let cmp76_77 := centeredMiddleProd ps true true Y Z 76 77 c₁
  let cmp77_76 := centeredMiddleProd ps true true Y Z 77 76 c₁
  let t : ℝ := (((1 : ℝ) + 1) * (N : ℝ) ^ (1 - 1 / 100000 : ℝ)) / (3 * 10800)
  have ht_pos : 0 < t := by
    have hN0 : (0 : ℝ) < N := by linarith
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hN0 _)) (by norm_num)
  let E_76_76 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp76_76 h m|)
  let E_76_77 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp76_77 h m|)
  let E_77_76 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp77_76 h m|)
  let E := E_76_76 ∪ E_76_77 ∪ E_77_76
  have hL2_h := cramer_small_h_L2 N c₂ (by linarith : (1 : ℝ) ≤ N) hmodY
  have hE_sub_card : ∀ k₁ k₂, k₁ ≤ 77 → k₂ ≤ 77 →
      (((Finset.Ioc N (2 * N)).filter (fun m =>
        t ≤ |boxConv N (centeredMiddleProd ps true true Y Z k₁ k₂ c₁) h m|)).card : ℝ) ≤
        (1 / 3 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := fun k₁ k₂ hk₁ hk₂ => by
    have hN_pos : (0 : ℝ) < N := by linarith
    have ht_sq : t ^ 2 = ((1 + 1 : ℝ) ^ 2 * (N : ℝ) ^ (2 - 20 / 1000000 : ℝ)) / (3 * 10800) ^ 2 := by
      dsimp only [t]; rw [div_pow, mul_pow, sq ((N : ℝ) ^ (1 - 1 / 100000 : ℝ)), ← Real.rpow_add hN_pos]
      congr 2; norm_num
    exact (markov_bessel_card_aux N hN_pos 1 t ht_pos ht_sq (by norm_num)
      (centeredMiddleProd ps true true Y Z k₁ k₂ c₁) h (fun θ => hfourier bb hbbD hk₁ hk₂ θ) hL2_h).trans
      hN_markov
  refine ⟨E, ?_, ?_, ?_⟩
  · exact Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  · have h1 := hE_sub_card 76 76 (by decide) (by decide)
    have h2 := hE_sub_card 76 77 (by decide) (by decide)
    have h3 := hE_sub_card 77 76 (by decide) (by decide)
    have hcard_u : (E.card : ℝ) ≤ (E_76_76.card : ℝ) + (E_76_77.card : ℝ) + (E_77_76.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · intro m hm hmE hm_mod
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hm2N : m ≤ 2 * N := (Finset.mem_Ioc.mp hm).2
    have hmem_cmp : |boxConv N cmp76_76 h m| < t ∧ |boxConv N cmp76_77 h m| < t ∧
        |boxConv N cmp77_76 h m| < t := by
      refine ⟨?_, ?_, ?_⟩
      · by_contra hle; push Not at hle
        exact hmE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hle⟩)))
      · by_contra hle; push Not at hle
        exact hmE (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hle⟩)))
      · by_contra hle; push Not at hle
        exact hmE (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hle⟩))
    have hK10800 : (0 : ℝ) ≤ 10800 * 1 := by norm_num
    have hdiff_ps := preSieve_cramer_diff_boxConv bb hm2N hm_pos hm_mod hK10800 hb_all
    dsimp only at hdiff_ps
    have hsmall := boxConv_smallCramer_le bb hm2N hm_pos hm_mod hK10800 hb_all
    have hs_ge1 : 1 ≤ singSeries5 m := singSeries5_ge_one m
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have hm4 : (modelNorm5 Y) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (modelNorm5_pos Y).le hmodY 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have hD4 : (bb.D_lim : ℝ) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 100 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbbD 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have hdiff_clean : 0 ≤ boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
            (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2))) h m ∧
        boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
            (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2))) h m ≤
          (10800 * (1 : ℝ)) * (5 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by
      refine ⟨hdiff_ps.1, hdiff_ps.2.trans ?_⟩
      have herr_tail : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
          (2 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by
        have hY_le : (Y : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := by
          have h1 : (Y : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
          have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
          linarith
        have hb1 : 2 * (Fintype.card bb.ι : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hbbCard (by norm_num)
        have hb12 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) ≤
            2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) :=
          mul_le_mul hb1 hY_le (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
        have hb123 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 ≤
            2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) :=
          mul_le_mul hb12 hm4 (pow_nonneg (modelNorm5_pos Y).le 4)
            (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by positivity))
        have hb123_nn : 0 ≤ 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
            (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg h2N_pos.le _))) (Real.rpow_nonneg h2N_pos.le _)
        have hb1234 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
            2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
              (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) :=
          mul_le_mul hb123 hD4 (pow_nonneg (Nat.cast_nonneg _) 4) hb123_nn
        have hb_mul : 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
              (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) ≤
            2 * ((1 / 10 ^ 21 : ℝ) * (N : ℝ)) := by
          have heq : 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
                (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) =
              2 * (2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) *
                (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ)) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hN_err (by norm_num)
        have hb_ser : (2 / 10 ^ 21 : ℝ) * (N : ℝ) * 1 ≤ (2 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m :=
          mul_le_mul_of_nonneg_left hs_ge1 (mul_nonneg (by norm_num) hN0)
        linarith [hb1234.trans hb_mul]
      have hsum : 3 / (10 : ℝ) ^ 21 * (N : ℝ) * singSeries5 m +
            2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
          (5 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by linarith
      exact (mul_le_mul_of_nonneg_left hsum hK10800).trans_eq (by ring)
    have hsmall_clean : boxConv N (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
          cramer5 Y n * cramer5 Y (n + 2)) h m ≤ (10800 * (1 : ℝ)) * (N : ℝ) * singSeries5 m := by
      refine hsmall.trans ?_
      have h1 : (2 * (N : ℝ) / 18) * 2 * singSeries5 m + (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
          (N : ℝ) * singSeries5 m := by
        have hmD : (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤ (1 / 2 : ℝ) * (N : ℝ) :=
          (mul_le_mul hm4 hD4 (pow_nonneg (Nat.cast_nonneg _) 4) (Real.rpow_nonneg h2N_pos.le _)).trans hN_d4
        have h2N18 : (2 * (N : ℝ) / 18) * 2 * singSeries5 m ≤ (1 / 2 : ℝ) * (N : ℝ) * singSeries5 m :=
          mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hs_ge1)
        have hmD_s : (1 / 2 : ℝ) * (N : ℝ) * 1 ≤ (1 / 2 : ℝ) * (N : ℝ) * singSeries5 m :=
          mul_le_mul_of_nonneg_left hs_ge1 (mul_nonneg (by norm_num) hN0)
        linarith
      exact (mul_le_mul_of_nonneg_left h1 hK10800).trans_eq (by ring)
    have hmean_bd := cramer_frozen_mean_bd N hN1 hY3 hYZ hM_le60 hM_pos hN_mean
    have hpt := cramer_frozen_pt_diff N Y Z ps h c₁ m 1 t (by norm_num) hN1 hN_r1 hYZ hM_le60 hM_pos
      (fun b hb => (hb_all b hb).1) rfl rfl hdiff_clean hsmall_clean hmean_bd rfl hmem_cmp
    exact hpt.trans_eq (by ring)

private lemma prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, g i - ∏ i ∈ s, f i ≤
      ∑ j ∈ s, ∏ i ∈ s, (if i = j then g j - f j else g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfg_s : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have ihs := ih hf_s hfg_s
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := prod_le_prod_nonneg s f g hf_s hfg_s
    have hdiff_s : 0 ≤ ∏ i ∈ s, g i - ∏ i ∈ s, f i := sub_nonneg.mpr hprod_le
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hstep : g a * ∏ i ∈ s, g i - f a * ∏ i ∈ s, f i ≤
        (g a - f a) * ∏ i ∈ s, g i + g a * (∏ i ∈ s, g i - ∏ i ∈ s, f i) := by
      have hid : g a * ∏ i ∈ s, g i - f a * ∏ i ∈ s, f i =
          (g a - f a) * ∏ i ∈ s, g i + f a * (∏ i ∈ s, g i - ∏ i ∈ s, f i) := by ring
      rw [hid]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hfga hdiff_s) _
    have hterm_a : (g a - f a) * ∏ i ∈ s, g i =
        ∏ i ∈ insert a s, (if i = a then g a - f a else g i) := by
      rw [Finset.prod_insert ha]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      split_ifs with h
      · exact False.elim (ha (h ▸ hi))
      · rfl
    have hsum_tail : g a * ∑ j ∈ s, ∏ i ∈ s, (if i = j then g j - f j else g i) =
        ∑ j ∈ s, ∏ i ∈ insert a s, (if i = j then g j - f j else g i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert ha]
      split_ifs with h
      · exact False.elim (ha (h ▸ hj))
      · rfl
    have hga : 0 ≤ g a := hfa.trans hfga
    calc g a * ∏ i ∈ s, g i - f a * ∏ i ∈ s, f i
        ≤ (g a - f a) * ∏ i ∈ s, g i + g a * (∏ i ∈ s, g i - ∏ i ∈ s, f i) := hstep
      _ ≤ (g a - f a) * ∏ i ∈ s, g i + g a * ∑ j ∈ s, ∏ i ∈ s, (if i = j then g j - f j else g i) := add_le_add_right
            (mul_le_mul_of_nonneg_left ihs hga) _
      _ = ∏ i ∈ insert a s, (if i = a then g a - f a else g i) +
            ∑ j ∈ s, ∏ i ∈ insert a s, (if i = j then g j - f j else g i) := by
          rw [hterm_a, hsum_tail]

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have ha0_s : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have ha1_s : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have ihs := ih ha0_s ha1_s
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hstep : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ihs (sub_nonneg.mpr hx1)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha0_s
    have hexp : 1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by
      have hmul : 0 ≤ a x * ∑ i ∈ s, a i := mul_nonneg hx0 hsum_nn
      linarith
    exact hexp.trans hstep

private lemma prod_tailBlock_bound {Y : ℕ} (bb : BlockBrun5 Y) (j : bb.ι) (n : ℕ) :
    upperBlock (bb.P j) (2 * bb.r j) n - (if ∀ p ∈ bb.P j, ¬p ∣ n then (1 : ℝ) else 0) ≤
      tailBlock (bb.P j) (2 * bb.r j) n ∧
    0 ≤ upperBlock (bb.P j) (2 * bb.r j) n ∧
    (if ∀ p ∈ bb.P j, ¬p ∣ n then (1 : ℝ) else 0) ≤ upperBlock (bb.P j) (2 * bb.r j) n := by
  have hpr : ∀ p ∈ bb.P j, Nat.Prime p := fun p hp => (primes5_prime (bb.block_primes j p hp)).1
  have hp := upperBlock_props (bb.P j) hpr (bb.r j) n
  exact ⟨hp.2.1, hp.2.2.1, by linarith [hp.1]⟩

private lemma prod_univ_piFinset_local {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset α) (f : ι → α → ℝ) :
    (∏ i : ι, ∑ x ∈ t i, f i x) = ∑ g ∈ Fintype.piFinset t, ∏ i : ι, f i (g i) := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun g _ i => g i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
  · intro g hg; rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_pi.mp hg i (Finset.mem_univ i)
  · intro g₁ _ g₂ _ heq; ext i hi; exact congrFun heq i
  · intro g hg
    refine ⟨fun i _ => g i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hg i, rfl⟩
  · intro g _; exact Finset.prod_attach Finset.univ (fun i => f i (g i (Finset.mem_univ i)))

private lemma preSieve5_true_eq_blockProd {Y : ℕ} (bb : BlockBrun5 Y) (n : ℕ) :
    preSieve5 bb.toPreSieveSpec true n =
      modelNorm5 Y * ∏ i : bb.ι, upperBlock (bb.P i) (2 * bb.r i) n := by
  unfold preSieve5 BlockBrun5.toPreSieveSpec
  dsimp only
  simp only [↓reduceIte]
  congr 1
  unfold BlockBrun5.suppHi
  rw [Finset.sum_image bb.pi_inj]
  unfold upperBlock
  conv_rhs => rw [prod_univ_piFinset_local]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Fintype.mem_piFinset] at hf
  have hpr_f : ∀ i, ∀ p ∈ f i, Nat.Prime p := fun i p hp =>
    (primes5_prime (bb.block_primes i p ((Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1) hp))).1
  have hcop : Pairwise (fun i j => Nat.Coprime (∏ p ∈ f i, p) (∏ p ∈ f j, p)) := by
    intro i j hij
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hpP := (Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1) hp
    have hqP := (Finset.mem_powerset.mp (Finset.mem_filter.mp (hf j)).1) hq
    exact (hpr_f i p hp).coprime_iff_not_dvd.mpr fun hd =>
      Finset.disjoint_left.mp (bb.pairwise_disjoint hij) hpP
        ((Nat.prime_dvd_prime_iff_eq (hpr_f i p hp) (hpr_f j q hq)).mp hd ▸ hqP)
  have hdvd_iff : (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n ↔ ∀ i : bb.ι, (∏ p ∈ f i, p) ∣ n := by
    have prod_dvd_of_cop : ∀ (s : Finset bb.ι), (∀ i ∈ s, (∏ p ∈ f i, p) ∣ n) →
        (∏ i ∈ s, ∏ p ∈ f i, p) ∣ n := fun s hs => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hcop_s : Nat.Coprime (∏ p ∈ f a, p) (∏ i ∈ s, ∏ p ∈ f i, p) :=
          Nat.Coprime.prod_right fun i hi => hcop (fun h => ha (h ▸ hi))
        exact hcop_s.mul_dvd_of_dvd_of_dvd (hs a (Finset.mem_insert_self a s))
          (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
    constructor
    · intro h i; exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans h
    · intro h; exact prod_dvd_of_cop Finset.univ fun i _ => h i
  have prime_dvd_fin : ∀ {α : Type _} {p : ℕ} (hp : Nat.Prime p) (s : Finset α) (g : α → ℕ),
      p ∣ ∏ x ∈ s, g x → ∃ x ∈ s, p ∣ g x := by
    intro α p hp s g hd
    induction s using Finset.induction_on with
    | empty => simp at hd; exact absurd hd hp.ne_one
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha] at hd
      rcases hp.dvd_mul.mp hd with hd1 | hd2
      · exact ⟨a, Finset.mem_insert_self a s, hd1⟩
      · obtain ⟨x, hx, hgx⟩ := ih hd2
        exact ⟨x, Finset.mem_insert_of_mem hx, hgx⟩
  have hwt : BlockBrun5.wtHi (∏ i : bb.ι, ∏ p ∈ f i, p) = ∏ i : bb.ι, (-1 : ℝ) ^ (f i).card := by
    unfold BlockBrun5.wtHi
    have hsqf : Squarefree (∏ i : bb.ι, ∏ p ∈ f i, p) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hpNat hpp
      obtain ⟨i, _, hi⟩ := prime_dvd_fin hpNat Finset.univ (fun j => ∏ q ∈ f j, q) ((dvd_mul_right p p).trans hpp)
      obtain ⟨q, hq, hqp⟩ := prime_dvd_fin hpNat (f i) (fun q => q) hi
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpNat (hpr_f i q hq)).mp hqp
      subst hpeq
      have hsqf_i : ∀ i : bb.ι, Squarefree (∏ r ∈ f i, r) := fun i => by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hpNat' hpp
        obtain ⟨q, hq, hqp⟩ := prime_dvd_fin hpNat' (f i) (fun r => r) ((dvd_mul_right p p).trans hpp)
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpNat' (hpr_f i q hq)).mp hqp
        subst hpeq
        have hmul : p * p ∣ p * ∏ r ∈ (f i).erase p, r := by
          simpa [Finset.mul_prod_erase (f i) (fun r => r) hq] using hpp
        have hd : p ∣ ∏ r ∈ (f i).erase p, r := (Nat.mul_dvd_mul_iff_left hpNat'.pos).mp hmul
        obtain ⟨r, hr, hpr'⟩ := prime_dvd_fin hpNat' ((f i).erase p) (fun r => r) hd
        exact (Finset.mem_erase.mp hr).1
          ((Nat.prime_dvd_prime_iff_eq hpNat' (hpr_f i r (Finset.mem_of_mem_erase hr))).mp hpr').symm
      have hother_cop : ∀ i : bb.ι, Nat.Coprime (∏ r ∈ f i, r) (∏ j ∈ Finset.univ.erase i, ∏ r ∈ f j, r) :=
        fun i => Nat.Coprime.prod_right fun j hj => hcop (Finset.ne_of_mem_erase hj).symm
      have hcop_p : Nat.Coprime p (∏ j ∈ Finset.univ.erase i, ∏ r ∈ f j, r) :=
        (hother_cop i).coprime_dvd_left (Finset.dvd_prod_of_mem (fun r => r) hq)
      have hpp1 : p * p ∣ ∏ r ∈ f i, r := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ∏ r ∈ f j, r) (Finset.mem_univ i)] at hpp
        exact (hcop_p.mul_left hcop_p).dvd_of_dvd_mul_right hpp
      exact (Nat.squarefree_iff_prime_squarefree.mp (hsqf_i i) p hpNat) hpp1
    have hpf_eq : (∏ i : bb.ι, ∏ p ∈ f i, p).primeFactors = Finset.univ.biUnion f := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_biUnion, Finset.mem_univ, true_and, ne_eq]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨i, _, hi⟩ := prime_dvd_fin hp Finset.univ (fun j => ∏ q ∈ f j, q) hdvd
        obtain ⟨q, hq, hqp⟩ := prime_dvd_fin hp (f i) (fun q => q) hi
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hpr_f i q hq)).mp hqp
        exact ⟨i, hpeq ▸ hq⟩
      · rintro ⟨i, hpi⟩
        refine ⟨hpr_f i p hpi, (Finset.dvd_prod_of_mem (fun x => x) hpi).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), ?_⟩
        exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun q hq => (hpr_f j q hq).ne_zero
    have hdisj_f : Set.PairwiseDisjoint (↑(Finset.univ : Finset bb.ι) : Set bb.ι) f := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun p hpi hpj =>
        Finset.disjoint_left.mp (bb.pairwise_disjoint hij)
          ((Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1) hpi)
          ((Finset.mem_powerset.mp (Finset.mem_filter.mp (hf j)).1) hpj)
    have heven_pow : ∀ k : ℕ, (if Even k then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := fun k => by
      rcases Nat.even_or_odd k with hk | hk
      · simp [hk, hk.neg_one_pow]
      · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]
    simp only [heven_pow, hpf_eq, Finset.card_biUnion hdisj_f, Finset.prod_pow_eq_pow_sum]
  by_cases h : ∀ i : bb.ι, (∏ p ∈ f i, p) ∣ n
  · have h1 : (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n := hdvd_iff.mpr h
    rw [show (if (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n then BlockBrun5.wtHi (∏ i : bb.ι, ∏ p ∈ f i, p) else 0) =
        BlockBrun5.wtHi (∏ i : bb.ι, ∏ p ∈ f i, p) by simp [h1], hwt]
    exact (Finset.prod_congr rfl fun i _ => (ite_eq_left_iff.mpr (fun hn => absurd (h i) hn))).symm
  · have h1 : ¬ (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n := fun hd => h (hdvd_iff.mp hd)
    rw [show (if (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n then BlockBrun5.wtHi (∏ i : bb.ι, ∏ p ∈ f i, p) else 0) = 0 by simp [h1]]
    push Not at h
    rcases h with ⟨i₀, hi₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr (fun hd => absurd hd hi₀))).symm

private lemma cramer5_eq_blockProd {Y : ℕ} (bb : BlockBrun5 Y) (n : ℕ) :
    cramer5 Y n =
      modelNorm5 Y * ∏ i : bb.ι, (if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0) := by
  unfold cramer5
  by_cases hall : ∀ p ∈ primes5 Y, ¬p ∣ n
  · rw [ite_eq_left_iff.mpr (fun h => absurd hall h)]
    have hprod1 : (∏ i : bb.ι, if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => by
        have hi : ∀ p ∈ bb.P i, ¬p ∣ n := fun p hp => hall p (bb.block_primes i p hp)
        exact ite_eq_left_iff.mpr (fun h => absurd hi h)
    rw [hprod1, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
    push Not at hall
    rcases hall with ⟨p, hpY, hpn⟩
    obtain ⟨i, hpi⟩ := bb.cover p hpY
    have hprod0 : (∏ i : bb.ι, if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        have hi : ¬ ∀ q ∈ bb.P i, ¬q ∣ n := fun h => h p hpi hpn
        exact ite_eq_right_iff.mpr (fun h => absurd h hi))
    rw [hprod0, mul_zero]

private lemma preSieve_diff_preSieve_term {N Y : ℕ} (bb : BlockBrun5 Y)
    {c₁ c₂ m : ℕ} (hm2N : m ≤ 2 * N) (hm_pos : 0 < m) (hm_mod : Nat.ModEq 18 m (c₁ + c₂))
    (slot0 : Bool) (j : bb.ι) :
    let U := fun i n => upperBlock (bb.P i) (2 * bb.r i) n
    let ind := fun i n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0
    let tail := fun i n => tailBlock (bb.P i) (2 * bb.r i) n
    let I_m := (winI N).filter (fun n => m - n ∈ winI N)
    let a_loc : bb.ι → ℝ := fun i => blockLocal4 (bb.P i) m (ind i) (ind i) (ind i) (ind i)
    let e : bb.ι → ℝ := fun i => if (bb.P i).card ≤ 2 * bb.r i then (0 : ℝ) else
      (1 / 2 : ℝ) ^ (2 * bb.r i + 1) / ((2 * bb.r i + 1).factorial : ℝ)
    boxConv N
      (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
        (if slot0 then (∏ i : bb.ι, if i = j then tail j n else U i n) * (∏ i : bb.ι, U i (n + 2))
         else (∏ i : bb.ι, U i n) * (∏ i : bb.ι, if i = j then tail j (n + 2) else U i (n + 2))))
      (fun b => (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
        (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2))) m ≤
      ((I_m.card : ℝ) / 18) * (100 * e j * ∏ i : bb.ι, a_loc i) + (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
  intro U ind tail I_m a_loc e
  have hpr : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p := fun i p hp => (primes5_prime (bb.block_primes i p hp)).1
  have hpr5 : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p ∧ 5 ≤ p := fun i p hp =>
    ⟨hpr i p hp, (primes5_prime (bb.block_primes i p hp)).2.1⟩
  let b_loc : bb.ι → ℝ := fun i => blockLocal4 (bb.P i) m (U i) (U i) (U i) (U i)
  have ha_ge : ∀ i : bb.ι, (1 / 10 : ℝ) ≤ a_loc i := fun i => by
    dsimp only [a_loc]; rw [blockLocal4_ind_eq (bb.P i) (hpr5 i) hm_pos]
    exact blockStarFactor_block_ge_tenth (bb.P i) (hpr5 i) (bb.block_sum_le i) m
  have hb_exp : ∀ i : bb.ι, 0 ≤ b_loc i ∧ b_loc i ≤ a_loc i * Real.exp (200 * e i) := fun i => by
    have htb := blockLocal4_tail_bounds (bb.P i) (hpr5 i) (bb.block_sum_le i) (bb.r i) m
    have hdiff : b_loc i - a_loc i ≤ 20 * e i := htb.2.2.2.2.2
    have hnn : 0 ≤ b_loc i := by linarith [htb.2.2.2.2.1, ha_ge i]
    have ha_i := ha_ge i
    have he_nn : 0 ≤ e i := by dsimp only [e]; split_ifs <;> positivity
    have h20e : 20 * e i ≤ 200 * a_loc i * e i := mul_le_mul_of_nonneg_right (by linarith) he_nn
    have h1px : 1 + 200 * e i ≤ Real.exp (200 * e i) := by simpa [add_comm] using Real.add_one_le_exp (200 * e i)
    exact ⟨hnn, (by linarith : b_loc i ≤ a_loc i * (1 + 200 * e i)).trans (mul_le_mul_of_nonneg_left h1px (by linarith))⟩
  have hprod_exp : ∏ i ∈ Finset.univ.erase j, b_loc i ≤ 2 * ∏ i ∈ Finset.univ.erase j, a_loc i := by
    have hle1 : ∏ i ∈ Finset.univ.erase j, b_loc i ≤ ∏ i ∈ Finset.univ.erase j, (a_loc i * Real.exp (200 * e i)) :=
      prod_le_prod_nonneg (Finset.univ.erase j) _ _ (fun i _ => (hb_exp i).1) (fun i _ => (hb_exp i).2)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at hle1
    have hsum_e : 200 * ∑ i ∈ Finset.univ.erase j, e i ≤ Real.log 2 := by
      have hsub_le : ∑ i ∈ Finset.univ.erase j, e i ≤ ∑ i : bb.ι, e i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => by
          dsimp only [e]; split_ifs <;> positivity
      have hte := bb.tail_err_le
      have hlog2 : (200 : ℝ) / 10 ^ 22 ≤ Real.log 2 := by
        have h1 : (1 : ℝ) - 2⁻¹ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
        linarith
      linarith
    have hexp2 : Real.exp (200 * ∑ i ∈ Finset.univ.erase j, e i) ≤ 2 := by
      have h := Real.exp_le_exp.mpr hsum_e
      rwa [Real.exp_log (by norm_num)] at h
    have ha_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j, a_loc i := Finset.prod_nonneg fun i _ => by linarith [ha_ge i]
    calc ∏ i ∈ Finset.univ.erase j, b_loc i
        ≤ (∏ i ∈ Finset.univ.erase j, a_loc i) * Real.exp (200 * ∑ i ∈ Finset.univ.erase j, e i) := hle1
      _ ≤ (∏ i ∈ Finset.univ.erase j, a_loc i) * 2 := mul_le_mul_of_nonneg_left hexp2 ha_nn
      _ = 2 * ∏ i ∈ Finset.univ.erase j, a_loc i := by ring
  let T_u : Fin 4 → bb.ι → Finset (Finset ℕ) := fun _ i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)
  let T_t : Finset (Finset ℕ) := (bb.P j).powersetCard (2 * bb.r j + 1)
  have hTt_card : T_t.card ≤ Y * (T_u 0 j).card := by
    have hsub : T_t ⊆ ((bb.P j) ×ˢ (T_u 0 j)).image (fun pt => insert pt.1 pt.2) := by
      intro s hs
      have hs' := Finset.mem_powersetCard.mp hs
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨p, hp⟩
      refine Finset.mem_image.mpr ⟨(p, s.erase p), Finset.mem_product.mpr ⟨hs'.1 hp, ?_⟩, Finset.insert_erase hp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p s).trans hs'.1), ?_⟩
      rw [Finset.card_erase_of_mem hp]; omega
    have hP_le : (bb.P j).card ≤ Y := by
      have hsubY : bb.P j ⊆ Finset.Icc 5 Y := fun p hp => by
        have hpY := (primes5_prime (bb.block_primes j p hp))
        exact Finset.mem_Icc.mpr ⟨hpY.2.1, hpY.2.2⟩
      exact (Finset.card_le_card hsubY).trans (by simp [Nat.card_Icc])
    calc T_t.card ≤ (((bb.P j) ×ˢ (T_u 0 j)).image (fun pt => insert pt.1 pt.2)).card := Finset.card_le_card hsub
      _ ≤ ((bb.P j) ×ˢ (T_u 0 j)).card := Finset.card_image_le
      _ = (bb.P j).card * (T_u 0 j).card := Finset.card_product _ _
      _ ≤ Y * (T_u 0 j).card := Nat.mul_le_mul_right _ hP_le
  let T_j : Fin 4 → bb.ι → Finset (Finset ℕ) := fun a i =>
    if (a = (if slot0 then 0 else 1)) ∧ i = j then T_t else T_u a i
  let w_j : Fin 4 → bb.ι → Finset ℕ → ℝ := fun a i s =>
    if (a = (if slot0 then 0 else 1)) ∧ i = j then 1 else (-1 : ℝ) ^ s.card
  have hT_sub : ∀ a i s, s ∈ T_j a i → s ⊆ bb.P i := fun a i s hs => by
    by_cases hc : a = (if slot0 then (0 : Fin 4) else 1) ∧ i = j
    · have heq : T_j a i = T_t := by dsimp only [T_j]; simp [hc]
      rw [heq] at hs; obtain ⟨_, rfl⟩ := hc; exact (Finset.mem_powersetCard.mp hs).1
    · have heq : T_j a i = T_u a i := by dsimp only [T_j]; simp [hc]
      rw [heq] at hs; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  have hw_bd : ∀ a i s, s ∈ T_j a i → |w_j a i s| ≤ 1 := fun a i s _ => by
    dsimp only [w_j]; by_cases hc : a = (if slot0 then (0 : Fin 4) else 1) ∧ i = j <;> simp [hc]
  have h4 := four_shift_block_boxConv bb N m c₁ c₂ hm2N hm_mod T_j hT_sub w_j hw_bd
  have hslot_ne : ∀ (a : Fin 4) (i : bb.ι) (x : ℕ),
      (a ≠ (if slot0 then 0 else 1) ∨ i ≠ j) →
      (∑ s ∈ T_j a i, if (∏ p ∈ s, p) ∣ x then w_j a i s else 0) = U i x := fun a i x hne => by
    have hn : ¬ (a = (if slot0 then 0 else 1) ∧ i = j) := by tauto
    dsimp only [T_j, w_j, U, upperBlock, T_u]
    simp [hn]
  have hslot_eq : ∀ (a : Fin 4) (x : ℕ), a = (if slot0 then 0 else 1) →
      (∑ s ∈ T_j a j, if (∏ p ∈ s, p) ∣ x then w_j a j s else 0) = tail j x := fun a x ha => by
    have hc : a = (if slot0 then 0 else 1) ∧ j = j := ⟨ha, rfl⟩
    dsimp only [T_j, w_j, tail, tailBlock, T_t]
    simp [hc]
  have h_lhs : (fun n => if Nat.ModEq 18 n c₁ then
      (∏ i : bb.ι, ∑ s ∈ T_j 0 i, if (∏ p ∈ s, p) ∣ n then w_j 0 i s else 0) *
      (∏ i : bb.ι, ∑ s ∈ T_j 1 i, if (∏ p ∈ s, p) ∣ n + 2 then w_j 1 i s else 0) else 0) =
      (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
        (if slot0 then (∏ i : bb.ι, if i = j then tail j n else U i n) * (∏ i : bb.ι, U i (n + 2))
         else (∏ i : bb.ι, U i n) * (∏ i : bb.ι, if i = j then tail j (n + 2) else U i (n + 2)))) := by
    ext n
    by_cases hc1 : Nat.ModEq 18 n c₁
    · simp only [hc1, ↓reduceIte, one_mul]
      cases slot0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i _ => hslot_ne 0 i n (Or.inl (by decide)))
          (Finset.prod_congr rfl fun i _ => ?_)
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; exact hslot_eq 1 (n + 2) rfl
        · simp only [hij, ↓reduceIte]; exact hslot_ne 1 i (n + 2) (Or.inr hij)
      · simp only [↓reduceIte]
        refine congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i _ => ?_)
          (Finset.prod_congr rfl fun i _ => hslot_ne 1 i (n + 2) (Or.inl (by decide)))
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; exact hslot_eq 0 n rfl
        · simp only [hij, ↓reduceIte]; exact hslot_ne 0 i n (Or.inr hij)
    · simp [hc1]
  have h_rhs : (fun b => if Nat.ModEq 18 b c₂ then
      (∏ i : bb.ι, ∑ s ∈ T_j 2 i, if (∏ p ∈ s, p) ∣ b then w_j 2 i s else 0) *
      (∏ i : bb.ι, ∑ s ∈ T_j 3 i, if (∏ p ∈ s, p) ∣ b + 2 then w_j 3 i s else 0) else 0) =
      (fun b => (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2))) := by
    ext b
    by_cases hc2 : Nat.ModEq 18 b c₂
    · simp only [hc2, ↓reduceIte, one_mul]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i _ => hslot_ne 2 i b (Or.inl (by cases slot0 <;> decide)))
        (Finset.prod_congr rfl fun i _ => hslot_ne 3 i (b + 2) (Or.inl (by cases slot0 <;> decide)))
    · simp [hc2]
  dsimp only at h4
  rw [h_lhs, h_rhs] at h4
  have hloc_j : blockLocal4 (bb.P j) m
      (fun n => ∑ s ∈ T_j 0 j, if (∏ p ∈ s, p) ∣ n then w_j 0 j s else 0)
      (fun n => ∑ s ∈ T_j 1 j, if (∏ p ∈ s, p) ∣ n then w_j 1 j s else 0)
      (fun n => ∑ s ∈ T_j 2 j, if (∏ p ∈ s, p) ∣ n then w_j 2 j s else 0)
      (fun n => ∑ s ∈ T_j 3 j, if (∏ p ∈ s, p) ∣ n then w_j 3 j s else 0) ≤ 5 * e j := by
    have htb := blockLocal4_tail_bounds (bb.P j) (hpr5 j) (bb.block_sum_le j) (bb.r j) m
    have h2 : (fun n => ∑ s ∈ T_j 2 j, if (∏ p ∈ s, p) ∣ n then w_j 2 j s else 0) = U j :=
      funext fun n => hslot_ne 2 j n (Or.inl (by cases slot0 <;> decide))
    have h3 : (fun n => ∑ s ∈ T_j 3 j, if (∏ p ∈ s, p) ∣ n then w_j 3 j s else 0) = U j :=
      funext fun n => hslot_ne 3 j n (Or.inl (by cases slot0 <;> decide))
    rw [h2, h3]
    cases slot0
    · have h0 : (fun n => ∑ s ∈ T_j 0 j, if (∏ p ∈ s, p) ∣ n then w_j 0 j s else 0) = U j :=
        funext fun n => hslot_ne 0 j n (Or.inl (by decide))
      have h1 : (fun n => ∑ s ∈ T_j 1 j, if (∏ p ∈ s, p) ∣ n then w_j 1 j s else 0) = tail j :=
        funext fun n => hslot_eq 1 n rfl
      rw [h0, h1]; exact htb.2.2.2.1
    · have h0 : (fun n => ∑ s ∈ T_j 0 j, if (∏ p ∈ s, p) ∣ n then w_j 0 j s else 0) = tail j :=
        funext fun n => hslot_eq 0 n rfl
      have h1 : (fun n => ∑ s ∈ T_j 1 j, if (∏ p ∈ s, p) ∣ n then w_j 1 j s else 0) = U j :=
        funext fun n => hslot_ne 1 j n (Or.inl (by decide))
      rw [h0, h1]; exact htb.2.1
  have hprod_loc : ∏ i : bb.ι, blockLocal4 (bb.P i) m
      (fun n => ∑ s ∈ T_j 0 i, if (∏ p ∈ s, p) ∣ n then w_j 0 i s else 0)
      (fun n => ∑ s ∈ T_j 1 i, if (∏ p ∈ s, p) ∣ n then w_j 1 i s else 0)
      (fun n => ∑ s ∈ T_j 2 i, if (∏ p ∈ s, p) ∣ n then w_j 2 i s else 0)
      (fun n => ∑ s ∈ T_j 3 i, if (∏ p ∈ s, p) ∣ n then w_j 3 i s else 0) ≤
      100 * e j * ∏ i : bb.ι, a_loc i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hrest : ∏ i ∈ Finset.univ.erase j, blockLocal4 (bb.P i) m
        (fun n => ∑ s ∈ T_j 0 i, if (∏ p ∈ s, p) ∣ n then w_j 0 i s else 0)
        (fun n => ∑ s ∈ T_j 1 i, if (∏ p ∈ s, p) ∣ n then w_j 1 i s else 0)
        (fun n => ∑ s ∈ T_j 2 i, if (∏ p ∈ s, p) ∣ n then w_j 2 i s else 0)
        (fun n => ∑ s ∈ T_j 3 i, if (∏ p ∈ s, p) ∣ n then w_j 3 i s else 0) =
        ∏ i ∈ Finset.univ.erase j, b_loc i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij := Finset.ne_of_mem_erase hi
      have h0 : (fun n => ∑ s ∈ T_j 0 i, if (∏ p ∈ s, p) ∣ n then w_j 0 i s else 0) = U i :=
        funext fun n => hslot_ne 0 i n (Or.inr hij)
      have h1 : (fun n => ∑ s ∈ T_j 1 i, if (∏ p ∈ s, p) ∣ n then w_j 1 i s else 0) = U i :=
        funext fun n => hslot_ne 1 i n (Or.inr hij)
      have h2 : (fun n => ∑ s ∈ T_j 2 i, if (∏ p ∈ s, p) ∣ n then w_j 2 i s else 0) = U i :=
        funext fun n => hslot_ne 2 i n (Or.inr hij)
      have h3 : (fun n => ∑ s ∈ T_j 3 i, if (∏ p ∈ s, p) ∣ n then w_j 3 i s else 0) = U i :=
        funext fun n => hslot_ne 3 i n (Or.inr hij)
      rw [h0, h1, h2, h3]
    rw [hrest]
    have h1 := mul_le_mul hloc_j hprod_exp
      (Finset.prod_nonneg fun i _ => (hb_exp i).1) (by dsimp only [e]; split_ifs <;> positivity)
    have ha_prod_eq : a_loc j * ∏ i ∈ Finset.univ.erase j, a_loc i = ∏ i : bb.ι, a_loc i :=
      Finset.mul_prod_erase Finset.univ a_loc (Finset.mem_univ j)
    have h50 : (5 * e j) * (2 * ∏ i ∈ Finset.univ.erase j, a_loc i) ≤
        (100 * a_loc j * e j) * (∏ i ∈ Finset.univ.erase j, a_loc i) := by
      have ha_j := ha_ge j
      have he_nn : 0 ≤ e j := by dsimp only [e]; split_ifs <;> positivity
      have hp_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j, a_loc i := Finset.prod_nonneg fun i _ => by linarith [ha_ge i]
      have hc : 10 * e j ≤ 100 * a_loc j * e j := mul_le_mul_of_nonneg_right (by linarith) he_nn
      calc (5 * e j) * (2 * ∏ i ∈ Finset.univ.erase j, a_loc i)
          = (10 * e j) * ∏ i ∈ Finset.univ.erase j, a_loc i := by ring
        _ ≤ (100 * a_loc j * e j) * ∏ i ∈ Finset.univ.erase j, a_loc i := mul_le_mul_of_nonneg_right hc hp_nn
    exact h1.trans (h50.trans_eq (by rw [← ha_prod_eq]; ring))
  have herr_j : ∏ a : Fin 4, ((Fintype.piFinset (T_j a)).card : ℝ) ≤ (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
    have ha_hit : ∀ a : Fin 4, a = (if slot0 then 0 else 1) →
        ((Fintype.piFinset (T_j a)).card : ℝ) ≤ (Y : ℝ) * bb.D_lim := fun a ha => by
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hcard_j : (T_j a j).card = T_t.card := by
        dsimp only [T_j]; simp [ha]
      have hcard_rest : ∏ i ∈ Finset.univ.erase j, (T_j a i).card = ∏ i ∈ Finset.univ.erase j, (T_u a i).card := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : ¬ (a = (if slot0 then (0 : Fin 4) else 1) ∧ i = j) := fun h => Finset.ne_of_mem_erase hi h.2
        dsimp only [T_j]; simp [hne]
      rw [hcard_j, hcard_rest]
      have hmul : T_t.card * ∏ i ∈ Finset.univ.erase j, (T_u a i).card ≤ Y * ∏ i : bb.ι, (T_u a i).card := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (T_u a i).card) (Finset.mem_univ j)]
        exact (Nat.mul_le_mul_right _ hTt_card).trans_eq (by ring)
      have hD : ∏ i : bb.ι, (T_u a i).card ≤ bb.D_lim := by
        rw [← Fintype.card_piFinset]; exact piFinset_Tu_card_le bb
      exact_mod_cast hmul.trans (Nat.mul_le_mul_left Y hD)
    have ha_miss : ∀ a : Fin 4, a ≠ (if slot0 then 0 else 1) →
        ((Fintype.piFinset (T_j a)).card : ℝ) ≤ bb.D_lim := fun a hne => by
      rw [Fintype.card_piFinset]
      have heq : ∏ i : bb.ι, (T_j a i).card = (Fintype.piFinset (T_u a)).card := by
        rw [Fintype.card_piFinset]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne' : ¬ (a = (if slot0 then (0 : Fin 4) else 1) ∧ i = j) := fun h => hne h.1
        dsimp only [T_j]; simp [hne']
      exact_mod_cast heq ▸ piFinset_Tu_card_le bb
    have hD_nn : (0 : ℝ) ≤ (bb.D_lim : ℝ) := Nat.cast_nonneg _
    have hYD_nn : (0 : ℝ) ≤ (Y : ℝ) * (bb.D_lim : ℝ) := mul_nonneg (Nat.cast_nonneg _) hD_nn
    have hTj_nn : ∀ a : Fin 4, (0 : ℝ) ≤ ((Fintype.piFinset (T_j a)).card : ℝ) := fun _ => Nat.cast_nonneg _
    rw [Fin.prod_univ_four]
    cases slot0
    · have h0 := ha_miss 0 (by decide); have h1 := ha_hit 1 rfl
      have h2 := ha_miss 2 (by decide); have h3 := ha_miss 3 (by decide)
      have h01 := mul_le_mul h0 h1 (hTj_nn 1) hD_nn
      have h012 := mul_le_mul h01 h2 (hTj_nn 2) (mul_nonneg hD_nn hYD_nn)
      exact (mul_le_mul h012 h3 (hTj_nn 3) (mul_nonneg (mul_nonneg hD_nn hYD_nn) hD_nn)).trans_eq (by ring)
    · have h0 := ha_hit 0 rfl; have h1 := ha_miss 1 (by decide)
      have h2 := ha_miss 2 (by decide); have h3 := ha_miss 3 (by decide)
      have h01 := mul_le_mul h0 h1 (hTj_nn 1) hYD_nn
      have h012 := mul_le_mul h01 h2 (hTj_nn 2) (mul_nonneg hYD_nn hD_nn)
      exact (mul_le_mul h012 h3 (hTj_nn 3) (mul_nonneg (mul_nonneg hYD_nn hD_nn) hD_nn)).trans_eq (by ring)
  have h4_hi := (abs_le.mp h4).2
  have hIm_nn : (0 : ℝ) ≤ (I_m.card : ℝ) / 18 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have h_abs_split : ∀ (B Im_d P E1 E2 : ℝ),
      B - Im_d * P ≤ E1 → E1 ≤ E2 → P ≤ 100 * e j * ∏ i : bb.ι, a_loc i → 0 ≤ Im_d →
      B ≤ Im_d * (100 * e j * ∏ i : bb.ι, a_loc i) + E2 := fun B Im_d P E1 E2 hba he hp hi => by
    have h1 := mul_le_mul_of_nonneg_left hp hi
    linarith
  exact h_abs_split _ _ _ _ _ h4_hi herr_j hprod_loc hIm_nn

private lemma preSieve_diff_preSieve_boxConv {N Y : ℕ} (bb : BlockBrun5 Y)
    {c₁ c₂ m : ℕ} (hm2N : m ≤ 2 * N) (hm_pos : 0 < m) (hm_mod : Nat.ModEq 18 m (c₁ + c₂)) :
    boxConv N
      (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
        (preSieve5 bb.toPreSieveSpec true n * preSieve5 bb.toPreSieveSpec true (n + 2) -
          cramer5 Y n * cramer5 Y (n + 2)))
      (fun b => (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
        preSieve5 bb.toPreSieveSpec true b * preSieve5 bb.toPreSieveSpec true (b + 2)) m ≤
      (3 / (10 : ℝ) ^ 21) * (N : ℝ) * singSeries5 m +
        2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 := by
  let U := fun i n => upperBlock (bb.P i) (2 * bb.r i) n
  let ind := fun i n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0
  let tail := fun i n => tailBlock (bb.P i) (2 * bb.r i) n
  have hpr : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p := fun i p hp => (primes5_prime (bb.block_primes i p hp)).1
  have hpr5 : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p ∧ 5 ≤ p := fun i p hp =>
    ⟨hpr i p hp, (primes5_prime (bb.block_primes i p hp)).2.1⟩
  have hU_nn : ∀ i n, 0 ≤ U i n := fun i n => (upperBlock_props (bb.P i) (hpr i) (bb.r i) n).2.2.1
  have hind_nn : ∀ i n, 0 ≤ ind i n := fun i n => by dsimp only [ind]; split_ifs <;> norm_num
  have h_le : ∀ i n, ind i n ≤ U i n := fun i n => (prod_tailBlock_bound bb i n).2.2
  have h_tail : ∀ i n, U i n - ind i n ≤ tail i n := fun i n => (prod_tailBlock_bound bb i n).1
  have hsub_pt : ∀ n : ℕ,
      preSieve5 bb.toPreSieveSpec true n * preSieve5 bb.toPreSieveSpec true (n + 2) - cramer5 Y n * cramer5 Y (n + 2) ≤
        (modelNorm5 Y) ^ 2 * ∑ j : bb.ι,
          ((∏ i : bb.ι, (if i = j then tail j n else U i n)) * (∏ i : bb.ι, U i (n + 2)) +
            (∏ i : bb.ι, U i n) * (∏ i : bb.ι, (if i = j then tail j (n + 2) else U i (n + 2)))) := fun n => by
    rw [preSieve5_true_eq_blockProd bb n, preSieve5_true_eq_blockProd bb (n + 2),
        cramer5_eq_blockProd bb n, cramer5_eq_blockProd bb (n + 2)]
    let P0 := ∏ i : bb.ι, U i n; let P1 := ∏ i : bb.ι, U i (n + 2)
    let Q0 := ∏ i : bb.ι, ind i n; let Q1 := ∏ i : bb.ι, ind i (n + 2)
    have hP0Q0 : Q0 ≤ P0 := prod_le_prod_nonneg Finset.univ _ _ (fun i _ => hind_nn i n) (fun i _ => h_le i n)
    have hP1Q1 : Q1 ≤ P1 := prod_le_prod_nonneg Finset.univ _ _ (fun i _ => hind_nn i (n + 2)) (fun i _ => h_le i (n + 2))
    have hstep : P0 * P1 - Q0 * Q1 ≤ (P0 - Q0) * P1 + P0 * (P1 - Q1) := by
      have hid : P0 * P1 - Q0 * Q1 = (P0 - Q0) * P1 + Q0 * (P1 - Q1) := by ring
      rw [hid]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hP0Q0 (sub_nonneg.mpr hP1Q1))
    have hs0 : P0 - Q0 ≤ ∑ j : bb.ι, ∏ i : bb.ι, (if i = j then tail j n else U i n) := by
      refine (prod_sub_prod_le_sum Finset.univ (fun i => ind i n) (fun i => U i n)
        (fun i _ => hind_nn i n) (fun i _ => h_le i n)).trans (Finset.sum_le_sum fun j _ => ?_)
      refine prod_le_prod_nonneg Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
      · split_ifs
        · exact sub_nonneg.mpr (h_le j n)
        · exact hU_nn i n
      · split_ifs with h
        · subst h; exact h_tail i n
        · exact le_rfl
    have hs1 : P1 - Q1 ≤ ∑ j : bb.ι, ∏ i : bb.ι, (if i = j then tail j (n + 2) else U i (n + 2)) := by
      refine (prod_sub_prod_le_sum Finset.univ (fun i => ind i (n + 2)) (fun i => U i (n + 2))
        (fun i _ => hind_nn i (n + 2)) (fun i _ => h_le i (n + 2))).trans (Finset.sum_le_sum fun j _ => ?_)
      refine prod_le_prod_nonneg Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
      · split_ifs
        · exact sub_nonneg.mpr (h_le j (n + 2))
        · exact hU_nn i (n + 2)
      · split_ifs with h
        · subst h; exact h_tail i (n + 2)
        · exact le_rfl
    have hP0_nn : 0 ≤ P0 := Finset.prod_nonneg fun i _ => hU_nn i n
    have hP1_nn : 0 ≤ P1 := Finset.prod_nonneg fun i _ => hU_nn i (n + 2)
    have hcomb : (P0 - Q0) * P1 + P0 * (P1 - Q1) ≤
        ∑ j : bb.ι, ((∏ i : bb.ι, (if i = j then tail j n else U i n)) * P1 +
          P0 * (∏ i : bb.ι, (if i = j then tail j (n + 2) else U i (n + 2)))) := by
      have h1 := mul_le_mul_of_nonneg_right hs0 hP1_nn
      have h2 := mul_le_mul_of_nonneg_left hs1 hP0_nn
      rw [Finset.sum_mul] at h1; rw [Finset.mul_sum] at h2
      simpa [Finset.sum_add_distrib] using add_le_add h1 h2
    calc (modelNorm5 Y * P0) * (modelNorm5 Y * P1) - (modelNorm5 Y * Q0) * (modelNorm5 Y * Q1)
        = (modelNorm5 Y) ^ 2 * (P0 * P1 - Q0 * Q1) := by ring
      _ ≤ (modelNorm5 Y) ^ 2 * _ := mul_le_mul_of_nonneg_left (hstep.trans hcomb) (sq_nonneg _)
  let I_m := (winI N).filter (fun n => m - n ∈ winI N)
  have hIm_le : (I_m.card : ℝ) ≤ 2 * (N : ℝ) := by
    have hsub : I_m ⊆ Finset.Ioc 0 (2 * N) := fun n hn =>
      Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])
  let a_loc : bb.ι → ℝ := fun i => blockLocal4 (bb.P i) m (ind i) (ind i) (ind i) (ind i)
  let e : bb.ι → ℝ := fun i => if (bb.P i).card ≤ 2 * bb.r i then (0 : ℝ) else
    (1 / 2 : ℝ) ^ (2 * bb.r i + 1) / ((2 * bb.r i + 1).factorial : ℝ)
  have ha_ge : ∀ i : bb.ι, (1 / 10 : ℝ) ≤ a_loc i := fun i => by
    dsimp only [a_loc]; rw [blockLocal4_ind_eq (bb.P i) (hpr5 i) hm_pos]
    exact blockStarFactor_block_ge_tenth (bb.P i) (hpr5 i) (bb.block_sum_le i) m
  have ha_nn : 0 ≤ ∏ i : bb.ι, a_loc i := Finset.prod_nonneg fun i _ => by linarith [ha_ge i]
  have hrhs_nn : ∀ b : ℕ, 0 ≤ (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
      preSieve5 bb.toPreSieveSpec true b * preSieve5 bb.toPreSieveSpec true (b + 2) := fun b => by
    rw [preSieve5_true_eq_blockProd bb b, preSieve5_true_eq_blockProd bb (b + 2)]
    split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_one (mul_nonneg (modelNorm5_pos Y).le (Finset.prod_nonneg fun i _ => hU_nn i b)))
        (mul_nonneg (modelNorm5_pos Y).le (Finset.prod_nonneg fun i _ => hU_nn i (b + 2)))
    · simp
  have hconv_step : boxConv N
        (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
          (preSieve5 bb.toPreSieveSpec true n * preSieve5 bb.toPreSieveSpec true (n + 2) -
            cramer5 Y n * cramer5 Y (n + 2)))
        (fun b => (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
          preSieve5 bb.toPreSieveSpec true b * preSieve5 bb.toPreSieveSpec true (b + 2)) m ≤
      (modelNorm5 Y) ^ 4 * ∑ j : bb.ι,
        (boxConv N
          (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
            ((∏ i : bb.ι, if i = j then tail j n else U i n) * (∏ i : bb.ι, U i (n + 2))))
          (fun b => (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2))) m +
        boxConv N
          (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
            ((∏ i : bb.ι, U i n) * (∏ i : bb.ι, if i = j then tail j (n + 2) else U i (n + 2))))
          (fun b => (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2))) m) := by
    unfold boxConv boxConvOn
    have hpt : ∀ n ∈ winI N,
        (if n < m ∧ m - n ∈ winI N then
          ((if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
            (preSieve5 bb.toPreSieveSpec true n * preSieve5 bb.toPreSieveSpec true (n + 2) -
              cramer5 Y n * cramer5 Y (n + 2))) *
          ((if Nat.ModEq 18 (m - n) c₂ then (1 : ℝ) else 0) *
            preSieve5 bb.toPreSieveSpec true (m - n) * preSieve5 bb.toPreSieveSpec true (m - n + 2)) else 0) ≤
        (modelNorm5 Y) ^ 4 * ∑ j : bb.ι,
          ((if n < m ∧ m - n ∈ winI N then
            ((if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
              ((∏ i : bb.ι, if i = j then tail j n else U i n) * (∏ i : bb.ι, U i (n + 2)))) *
            ((if Nat.ModEq 18 (m - n) c₂ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i (m - n)) * (∏ i : bb.ι, U i (m - n + 2))) else 0) +
          (if n < m ∧ m - n ∈ winI N then
            ((if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
              ((∏ i : bb.ι, U i n) * (∏ i : bb.ι, if i = j then tail j (n + 2) else U i (n + 2)))) *
            ((if Nat.ModEq 18 (m - n) c₂ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i (m - n)) * (∏ i : bb.ι, U i (m - n + 2))) else 0)) := fun n _ => by
      by_cases hc : n < m ∧ m - n ∈ winI N
      · simp only [hc, and_self, ↓reduceIte]
        have h1 : (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
            (preSieve5 bb.toPreSieveSpec true n * preSieve5 bb.toPreSieveSpec true (n + 2) -
              cramer5 Y n * cramer5 Y (n + 2)) ≤
            (modelNorm5 Y) ^ 2 * ∑ j : bb.ι,
              ((if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
                ((∏ i : bb.ι, if i = j then tail j n else U i n) * (∏ i : bb.ι, U i (n + 2))) +
              (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
                ((∏ i : bb.ι, U i n) * (∏ i : bb.ι, if i = j then tail j (n + 2) else U i (n + 2)))) := by
          by_cases hc1 : Nat.ModEq 18 n c₁
          · simp only [hc1, ↓reduceIte, one_mul]; exact hsub_pt n
          · simp [hc1]
        have h1m := mul_le_mul_of_nonneg_right h1 (hrhs_nn (m - n))
        refine h1m.trans_eq ?_
        rw [preSieve5_true_eq_blockProd bb (m - n), preSieve5_true_eq_blockProd bb (m - n + 2),
            Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hc2 : Nat.ModEq 18 (m - n) c₂
        · simp only [hc2, ↓reduceIte, one_mul, U]; ring
        · simp only [hc2, ↓reduceIte, zero_mul, mul_zero, add_zero]
      · simp only [hc, ↓reduceIte, add_zero, Finset.sum_const_zero, mul_zero, le_rfl]
    calc _ ≤ ∑ n ∈ winI N, ((modelNorm5 Y) ^ 4 * ∑ j : bb.ι, _) := Finset.sum_le_sum hpt
      _ = (modelNorm5 Y) ^ 4 * ∑ j : bb.ι, (∑ n ∈ winI N, _ + ∑ n ∈ winI N, _) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
  let S_j : bb.ι → ℝ := fun j =>
    boxConv N
      (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * ((∏ i : bb.ι, if i = j then tail j n else U i n) * ∏ i : bb.ι, U i (n + 2)))
      (fun b => ((if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * ∏ i : bb.ι, U i b) * ∏ i : bb.ι, U i (b + 2)) m +
    boxConv N
      (fun n => (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) * ((∏ i : bb.ι, U i n) * ∏ i : bb.ι, if i = j then tail j (n + 2) else U i (n + 2)))
      (fun b => ((if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * ∏ i : bb.ι, U i b) * ∏ i : bb.ι, U i (b + 2)) m
  have hsum_j : ∑ j : bb.ι, S_j j ≤
      ((I_m.card : ℝ) / 18) * (200 * (∑ j : bb.ι, e j) * ∏ i : bb.ι, a_loc i) +
        2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
    have hpt_j : ∀ j ∈ (Finset.univ : Finset bb.ι), S_j j ≤
        2 * (((I_m.card : ℝ) / 18) * (100 * e j * ∏ i : bb.ι, a_loc i) + (Y : ℝ) * (bb.D_lim : ℝ) ^ 4) := fun j _ => by
      have ht := preSieve_diff_preSieve_term bb hm2N hm_pos hm_mod true j
      have hf := preSieve_diff_preSieve_term bb hm2N hm_pos hm_mod false j
      simp only [ite_true, Bool.false_eq_true, ite_false] at ht hf
      dsimp only [S_j, tail, U]
      exact (add_le_add ht hf).trans_eq (by ring)
    calc ∑ j : bb.ι, S_j j ≤ ∑ j : bb.ι, (2 * (((I_m.card : ℝ) / 18) * (100 * e j * ∏ i : bb.ι, a_loc i) + (Y : ℝ) * (bb.D_lim : ℝ) ^ 4)) :=
          Finset.sum_le_sum hpt_j
      _ = ((I_m.card : ℝ) / 18) * (200 * (∑ j : bb.ι, e j) * ∏ i : bb.ι, a_loc i) +
            2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
          have heq_mul : ∀ j : bb.ι, 2 * (((I_m.card : ℝ) / 18) * (100 * e j * ∏ i : bb.ι, a_loc i) + (Y : ℝ) * (bb.D_lim : ℝ) ^ 4) =
              2 * (((I_m.card : ℝ) / 18) * (100 * e j * ∏ i : bb.ι, a_loc i)) + 2 * ((Y : ℝ) * (bb.D_lim : ℝ) ^ 4) := fun _ => by ring
          simp_rw [heq_mul]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have heq1 : ∑ j : bb.ι, 2 * (((I_m.card : ℝ) / 18) * (100 * e j * ∏ i : bb.ι, a_loc i)) =
              ((I_m.card : ℝ) / 18) * (200 * (∑ j : bb.ι, e j) * ∏ i : bb.ι, a_loc i) := by
            have : ∀ x : bb.ι, 2 * (((I_m.card : ℝ) / 18) * (100 * e x * ∏ i : bb.ι, a_loc i)) =
                ((I_m.card : ℝ) / 18) * (200 * ∏ i : bb.ι, a_loc i) * e x := fun x => by ring
            simp_rw [this, ← Finset.mul_sum]; ring
          linarith [heq1]
  have hprod_a := blockLocal4_ind_prod_le_singSeries bb hm_pos
  have hte := bb.tail_err_le
  have hs_ge1 : 1 ≤ singSeries5 m := singSeries5_ge_one m
  have hterm1 : (modelNorm5 Y) ^ 4 * (((I_m.card : ℝ) / 18) * (200 * (∑ j : bb.ι, e j) * ∏ i : bb.ι, a_loc i)) ≤
      (3 / (10 : ℝ) ^ 21) * (N : ℝ) * singSeries5 m := by
    have hsum_bd : 200 * (∑ j : bb.ι, e j) ≤ 200 / (10 : ℝ) ^ 22 := by linarith
    have him_bd : (I_m.card : ℝ) / 18 ≤ (2 * (N : ℝ)) / 18 := div_le_div_of_nonneg_right hIm_le (by norm_num)
    have h1 : ((I_m.card : ℝ) / 18) * (200 * (∑ j : bb.ι, e j)) ≤ ((2 * (N : ℝ)) / 18) * (200 / (10 : ℝ) ^ 22) :=
      mul_le_mul him_bd hsum_bd (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by dsimp only [e]; split_ifs <;> positivity)) (by positivity)
    have h2 := mul_le_mul h1 hprod_a (mul_nonneg (pow_nonneg (modelNorm5_pos Y).le 4) ha_nn) (by positivity)
    have hNs : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hs_ge1)
    calc (modelNorm5 Y) ^ 4 * (((I_m.card : ℝ) / 18) * (200 * (∑ j : bb.ι, e j) * ∏ i : bb.ι, a_loc i))
        = ((I_m.card : ℝ) / 18) * (200 * (∑ j : bb.ι, e j)) * ((modelNorm5 Y) ^ 4 * ∏ i : bb.ι, a_loc i) := by ring
      _ ≤ ((2 * (N : ℝ)) / 18) * (200 / (10 : ℝ) ^ 22) * singSeries5 m := h2
      _ = (400 / (18 * (10 : ℝ) ^ 22)) * ((N : ℝ) * singSeries5 m) := by ring
      _ ≤ (3 / (10 : ℝ) ^ 21) * ((N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_right (by norm_num) hNs
      _ = (3 / (10 : ℝ) ^ 21) * (N : ℝ) * singSeries5 m := by ring
  have hterm2 : (modelNorm5 Y) ^ 4 * (2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (bb.D_lim : ℝ) ^ 4) =
      2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 := by ring
  exact hconv_step.trans ((mul_le_mul_of_nonneg_left hsum_j (pow_nonneg (modelNorm5_pos Y).le 4)).trans
    (by rw [mul_add, hterm2]; exact add_le_add hterm1 le_rfl))

private lemma sum_Ico_recip_mul_pred (n : ℕ) :
    ∑ k ∈ Finset.Ico 29 (29 + n), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
      1 / 28 - 1 / (28 + (n : ℝ)) := by
  induction n with
  | zero => simp
  | @succ n ih =>
    rw [show 29 + (n + 1) = (29 + n) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]
    have h1 : (0 : ℝ) < 28 + (n : ℝ) := by positivity
    have h2 : (0 : ℝ) < 29 + (n : ℝ) := by positivity
    rw [Nat.cast_add]
    push_cast
    rw [show (29 + (n : ℝ)) - 1 = 28 + (n : ℝ) by ring,
        show (28 + ((n : ℝ) + 1)) = 29 + (n : ℝ) by ring]
    field_simp [h1.ne', h2.ne']
    ring

private lemma singSeries5_tail_le {N Y m : ℕ}
    (hm2N : m ≤ 2 * N) (hm_pos : 0 < m)
    (hY_ge : (10 ^ 6 : ℝ) ≤ (Y : ℝ))
    (hY_rpow : (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y : ℝ))
    (hN100 : 100 ≤ N) :
    ∏ p ∈ corrPrimes5 m \ primes5 Y,
        (if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) ≤
      (5 / 4 : ℝ) := by
  let S := corrPrimes5 m \ primes5 Y
  have hS_prop : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ Y + 1 ≤ p ∧ p ∣ m * (m + 2) * (m + 4) := fun p hp => by
    have hs := Finset.mem_sdiff.mp hp
    have hc := Finset.mem_filter.mp hs.1
    have hpr := Nat.prime_of_mem_primeFactors hc.1
    have hdvd := Nat.dvd_of_mem_primeFactors hc.1
    have hnot : ¬ (p.Prime ∧ 5 ≤ p ∧ p ≤ Y) := fun h =>
      hs.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.2.1, h.2.2⟩, h.1⟩)
    have hpY : Y + 1 ≤ p := by
      by_contra hle; exact hnot ⟨hpr, hc.2, by omega⟩
    exact ⟨hpr, hc.2, hpY, hdvd⟩
  have hprod_dvd : ∏ p ∈ S, p ∣ m * (m + 2) * (m + 4) :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)) (Nat.prod_primeFactors_dvd _)
  have hM_pos : 0 < m * (m + 2) * (m + 4) := by positivity
  have hprod_le_M : (∏ p ∈ S, (p : ℝ)) ≤ (2 * (N : ℝ)) ^ (4 : ℝ) := by
    have h1 : ∏ p ∈ S, p ≤ m * (m + 2) * (m + 4) := Nat.le_of_dvd hM_pos hprod_dvd
    have h2 : (m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4) ≤ (2 * (N : ℝ)) ^ (4 : ℕ) := by
      have hmR : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm2N
      have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      have hm2 : (m : ℝ) + 2 ≤ 3 * (N : ℝ) := by linarith
      have hm4 : (m : ℝ) + 4 ≤ 4 * (N : ℝ) := by linarith
      have h01 : (m : ℝ) * ((m : ℝ) + 2) ≤ (2 * (N : ℝ)) * (3 * (N : ℝ)) :=
        mul_le_mul hmR hm2 (by positivity) (by positivity)
      have h012 : (m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4) ≤ ((2 * (N : ℝ)) * (3 * (N : ℝ))) * (4 * (N : ℝ)) :=
        mul_le_mul h01 hm4 (by positivity) (by positivity)
      have h16 : (2 * (N : ℝ)) * (3 * (N : ℝ)) * (4 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ 4 := by
        have h24 : 24 * (N : ℝ) ^ 3 ≤ 16 * (N : ℝ) ^ 4 := by
          have hN3_nn : 0 ≤ (N : ℝ) ^ 3 := by positivity
          calc 24 * (N : ℝ) ^ 3 ≤ (16 * (N : ℝ)) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) hN3_nn
            _ = 16 * (N : ℝ) ^ 4 := by ring
        linarith
      exact h012.trans h16
    have h1R : (∏ p ∈ S, (p : ℝ)) ≤ (m : ℝ) * ((m : ℝ) + 2) * ((m : ℝ) + 4) := by
      have h1' : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ ((m * (m + 2) * (m + 4) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1'
      exact h1'
    exact (h1R.trans h2).trans (by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  have hY_pow : (2 * (N : ℝ)) ^ ((8 / 100000 : ℝ) * (S.card : ℝ)) ≤ ∏ p ∈ S, (p : ℝ) := by
    have h2N0 : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
    rw [Real.rpow_mul h2N0, Real.rpow_natCast]
    have hY_pow' : ((2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) ^ S.card ≤ (Y : ℝ) ^ S.card :=
      pow_le_pow_left₀ (Real.rpow_nonneg h2N0 _) hY_rpow S.card
    have hY_le_prod : (Y : ℝ) ^ S.card ≤ ∏ p ∈ S, (p : ℝ) := by
      rw [← Finset.prod_const]
      exact prod_le_prod_nonneg S _ _ (fun _ _ => by positivity) (fun p hp => by
        exact_mod_cast (by have := (hS_prop p hp).2.2.1; omega : Y ≤ p))
    exact hY_pow'.trans hY_le_prod
  have hcard_le : S.card ≤ 50000 := by
    have h2N1 : (1 : ℝ) < 2 * (N : ℝ) := by
      have hN1 : (100 : ℝ) ≤ N := by exact_mod_cast hN100
      linarith
    have hrpow_le := (Real.rpow_le_rpow_left_iff h2N1).mp (hY_pow.trans hprod_le_M)
    have hcard_R : (S.card : ℝ) ≤ 50000 := by linarith
    exact_mod_cast hcard_R
  have hfac_le : ∀ p ∈ S, (if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) ≤
      (1 - 4 / (Y : ℝ))⁻¹ := fun p hp => by
    have hpY : (Y : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (hS_prop p hp).2.2.1
    have hden_p : (0 : ℝ) < (p : ℝ) - 4 := by linarith
    have h1_nn : (0 : ℝ) < 1 - 4 / (Y : ℝ) := by
      have : 4 / (Y : ℝ) ≤ 4 / 10 ^ 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hY_ge
      linarith
    have h_mul : (1 - 4 / (Y : ℝ)) * (((p : ℝ) - 2) / ((p : ℝ) - 4)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hden_p]
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
      rw [show (1 - 4 / (Y : ℝ)) * ((p : ℝ) - 2) = (((Y : ℝ) - 4) * ((p : ℝ) - 2)) / (Y : ℝ) by field_simp,
          div_le_iff₀ hY_pos]
      nlinarith
    have hle1 : (if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) ≤
        ((p : ℝ) - 2) / ((p : ℝ) - 4) := by
      split_ifs
      · exact le_rfl
      · exact div_le_div_of_nonneg_right (by linarith) hden_p.le
    refine hle1.trans ?_
    rw [← one_div, le_div_iff₀ h1_nn]
    linarith [mul_comm (1 - 4 / (Y : ℝ)) (((p : ℝ) - 2) / ((p : ℝ) - 4))]
  have hprod_le : ∏ p ∈ S, (if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) ≤
      ((1 - 4 / (Y : ℝ)) ^ S.card)⁻¹ := by
    have h0 : ∀ p ∈ S, 0 ≤ (if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) := fun p hp => by
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (hS_prop p hp).2.1
      split_ifs <;> exact div_nonneg (by linarith) (by linarith)
    calc ∏ p ∈ S, _ ≤ ∏ _p ∈ S, (1 - 4 / (Y : ℝ))⁻¹ := prod_le_prod_nonneg S _ _ h0 hfac_le
      _ = ((1 - 4 / (Y : ℝ)) ^ S.card)⁻¹ := by rw [Finset.prod_const, inv_pow]
  have hlow : (4 / 5 : ℝ) ≤ (1 - 4 / (Y : ℝ)) ^ S.card := by
    have h1 := prod_one_sub_ge_one_sub_sum (Finset.range S.card) (fun _ => 4 / (Y : ℝ))
      (fun _ _ => by positivity) (fun _ _ => by
        have : 4 / (Y : ℝ) ≤ 4 / 10 ^ 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hY_ge
        linarith)
    rw [Finset.prod_const, Finset.card_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hsum : (S.card : ℝ) * (4 / (Y : ℝ)) ≤ 50000 * (4 / 10 ^ 6) := by
      have hc : (S.card : ℝ) ≤ 50000 := by exact_mod_cast hcard_le
      have hy : 4 / (Y : ℝ) ≤ 4 / 10 ^ 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hY_ge
      exact mul_le_mul hc hy (by positivity) (by norm_num)
    linarith
  have hinv : ((1 - 4 / (Y : ℝ)) ^ S.card)⁻¹ ≤ (5 / 4 : ℝ) := by
    rw [← one_div, div_le_iff₀ (by linarith)]
    linarith
  exact hprod_le.trans hinv

private lemma g_S0_lower :
    (3 / 10 : ℝ) ≤ ∏ p ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ),
      ((1 - 1 / (p : ℝ))⁻¹) ^ 4 * (1 - 4 / (p : ℝ)) := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton]
  norm_num

private lemma prime_ge29_of_ge5_not_mem (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hn : p ∉ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ)) : 29 ≤ p := by
  by_contra h
  have hlt : p < 29 := by omega
  have hall : ∀ q ∈ Finset.range 29, q.Prime → 5 ≤ q →
      q ∉ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) → False := by decide
  exact hall p (Finset.mem_range.mpr hlt) hp h5 hn

private lemma modelNorm5_blockStarFactor_ge {N Y m : ℕ} (bb : BlockBrun5 Y)
    (hm2N : m ≤ 2 * N) (hm_pos : 0 < m)
    (hY_ge : (10 ^ 6 : ℝ) ≤ (Y : ℝ))
    (hY_rpow : (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y : ℝ))
    (hN100 : 100 ≤ N) :
    (1 / 7 : ℝ) * singSeries5 m ≤
      modelNorm5 Y ^ 4 * ∏ i : bb.ι, blockLocal4 (bb.P i) m
        (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0)
        (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0)
        (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0)
        (fun n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0) := by
  let ind := fun i n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0
  have hpr5 : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p ∧ 5 ≤ p := fun i p hp =>
    ⟨(primes5_prime (bb.block_primes i p hp)).1, (primes5_prime (bb.block_primes i p hp)).2.1⟩
  have hprod_eq : (∏ i : bb.ι, blockLocal4 (bb.P i) m (ind i) (ind i) (ind i) (ind i)) =
      ∏ p ∈ primes5 Y, blockStarFactor m p := by
    have heq_i : ∀ i : bb.ι, blockLocal4 (bb.P i) m (ind i) (ind i) (ind i) (ind i) =
        ∏ p ∈ bb.P i, blockStarFactor m p := fun i => blockLocal4_ind_eq (bb.P i) (hpr5 i) hm_pos
    simp_rw [heq_i]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset bb.ι) : Set bb.ι) bb.P := fun i _ j _ hij => bb.pairwise_disjoint hij
    rw [← Finset.prod_biUnion hdisj]
    have hunion : Finset.univ.biUnion bb.P = primes5 Y := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hp⟩ => bb.block_primes i p hp, fun hp => bb.cover p hp⟩
    rw [hunion]
  rw [hprod_eq]
  let g : ℕ → ℝ := fun p => ((1 - 1 / (p : ℝ))⁻¹) ^ 4 * (1 - 4 / (p : ℝ))
  let sf : ℕ → ℝ := fun p => if p ∈ corrPrimes5 m then
    (if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) else 1
  have hsplit : modelNorm5 Y ^ 4 * ∏ p ∈ primes5 Y, blockStarFactor m p =
      (∏ p ∈ primes5 Y, g p) * ∏ p ∈ primes5 Y ∩ corrPrimes5 m, sf p := by
    unfold modelNorm5 blockStarFactor
    rw [← Finset.prod_inv_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hmul : ∏ p ∈ primes5 Y, (((1 - (p : ℝ)⁻¹)⁻¹) ^ 4 *
        ((1 - 4 / (p : ℝ)) * if p ∈ corrPrimes5 m then
          (if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) else 1)) =
        ∏ p ∈ primes5 Y, (g p * sf p) := Finset.prod_congr rfl fun p _ => by
      dsimp only [g, sf]; simp only [one_div]; ring
    rw [hmul, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (primes5 Y) (fun p => p ∈ corrPrimes5 m)]
    have h1 : (primes5 Y).filter (fun p => p ∈ corrPrimes5 m) = primes5 Y ∩ corrPrimes5 m := by
      ext p; simp [Finset.mem_inter]
    have h2 : ∏ p ∈ (primes5 Y).filter (fun p => ¬ p ∈ corrPrimes5 m), sf p = 1 :=
      Finset.prod_eq_one fun p hp => by simp [sf, (Finset.mem_filter.mp hp).2]
    rw [h1, h2, mul_one]
  have hg_bounds : ∀ p : ℕ, 5 ≤ p → 0 < g p ∧ g p ≤ 1 := fun p hp => by
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
    have h1 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      linarith
    have h4 : (0 : ℝ) < 1 - 4 / (p : ℝ) := by
      have : 4 / (p : ℝ) ≤ 4 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      linarith
    refine ⟨mul_pos (pow_pos (inv_pos.mpr h1) 4) h4, ?_⟩
    dsimp only [g]
    rw [inv_pow, inv_mul_le_iff₀ (pow_pos h1 4), mul_one]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    rw [show 1 - 4 / (p : ℝ) = ((p : ℝ) - 4) / (p : ℝ) by field_simp,
        show (1 - 1 / (p : ℝ)) ^ 4 = ((p : ℝ) - 1) ^ 4 / (p : ℝ) ^ 4 by field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : ((p : ℝ) - 4) * (p : ℝ) ^ 4 + (p : ℝ) * (6 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 1) =
        ((p : ℝ) - 1) ^ 4 * (p : ℝ) := by ring
    have hpos_q : 0 ≤ (p : ℝ) * (6 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 1) := by nlinarith
    linarith
  let S0 : Finset ℕ := {5, 7, 11, 13, 17, 19, 23}
  have hg_S0 : (3 / 10 : ℝ) ≤ ∏ p ∈ primes5 Y ∩ S0, g p := by
    have hsub : primes5 Y ∩ S0 ⊆ S0 := Finset.inter_subset_right
    have heq : ∏ p ∈ S0, g p = (∏ p ∈ primes5 Y ∩ S0, g p) * ∏ p ∈ S0 \ (primes5 Y ∩ S0), g p :=
      (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
    have hnum : (3 / 10 : ℝ) ≤ ∏ p ∈ S0, g p := g_S0_lower
    have hle1 : ∏ p ∈ S0 \ (primes5 Y ∩ S0), g p ≤ 1 := by
      have hg_nn : ∀ p ∈ S0 \ (primes5 Y ∩ S0), 0 ≤ g p := fun p hp => by
        have hm := (Finset.mem_sdiff.mp hp).1
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hm
        refine (hg_bounds p ?_).1.le
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hg_le1 : ∀ p ∈ S0 \ (primes5 Y ∩ S0), g p ≤ (1 : ℝ) := fun p hp => by
        have hm := (Finset.mem_sdiff.mp hp).1
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hm
        refine (hg_bounds p ?_).2
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      calc ∏ p ∈ S0 \ (primes5 Y ∩ S0), g p ≤ ∏ _ ∈ S0 \ (primes5 Y ∩ S0), (1 : ℝ) :=
            prod_le_prod_nonneg _ _ _ hg_nn hg_le1
        _ = 1 := Finset.prod_const_one
    have hp_nn : 0 ≤ ∏ p ∈ primes5 Y ∩ S0, g p := Finset.prod_nonneg fun p hp =>
      (hg_bounds p (primes5_prime (Finset.mem_inter.mp hp).1).2.1).1.le
    calc (3 / 10 : ℝ) ≤ ∏ p ∈ S0, g p := hnum
      _ = (∏ p ∈ primes5 Y ∩ S0, g p) * ∏ p ∈ S0 \ (primes5 Y ∩ S0), g p := heq
      _ ≤ (∏ p ∈ primes5 Y ∩ S0, g p) * 1 := mul_le_mul_of_nonneg_left hle1 hp_nn
      _ = ∏ p ∈ primes5 Y ∩ S0, g p := mul_one _
  have hg_tail : (3 / 4 : ℝ) ≤ ∏ p ∈ primes5 Y \ S0, g p := by
    let err : ℕ → ℝ := fun p => 7 / ((p : ℝ) * ((p : ℝ) - 1))
    have h29 : ∀ p ∈ primes5 Y \ S0, 29 ≤ p := fun p hp => by
      have hs := Finset.mem_sdiff.mp hp
      have hpY := primes5_prime hs.1
      exact prime_ge29_of_ge5_not_mem p hpY.1 hpY.2.1 hs.2
    have hlow : ∀ p ∈ primes5 Y \ S0, 1 - err p ≤ g p := fun p hp => by
      have hp29 : (29 : ℝ) ≤ p := by exact_mod_cast h29 p hp
      dsimp only [g, err]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp0_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hden4 : (0 : ℝ) < (1 - 1 / (p : ℝ)) ^ 4 := pow_pos (by
        have : 1 / (p : ℝ) ≤ 1 / 29 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp29
        linarith) 4
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hden4]
      rw [show 1 - 4 / (p : ℝ) = ((p : ℝ) - 4) / (p : ℝ) by field_simp,
          show (1 - 7 / ((p : ℝ) * ((p : ℝ) - 1))) * (1 - 1 / (p : ℝ)) ^ 4 =
            (((p : ℝ) ^ 2 - (p : ℝ) - 7) * ((p : ℝ) - 1) ^ 4) / ((p : ℝ) ^ 5 * ((p : ℝ) - 1)) by field_simp,
          div_le_div_iff₀ (mul_pos (pow_pos hp0_pos 5) hp1_pos) hp0_pos]
      have hpoly : ((p : ℝ) ^ 2 - (p : ℝ) - 7) * ((p : ℝ) - 1) ^ 4 * (p : ℝ) +
          (p : ℝ) * ((p : ℝ) ^ 3 * ((p : ℝ) - 18) + (p : ℝ) * (37 * (p : ℝ) - 27) + 7) =
          ((p : ℝ) - 4) * ((p : ℝ) ^ 5 * ((p : ℝ) - 1)) := by ring
      have hp3_nonneg : 0 ≤ (p : ℝ) ^ 3 * ((p : ℝ) - 18) := mul_nonneg (pow_nonneg hp0_pos.le 3) (by linarith)
      have hlin_nonneg : 0 ≤ (p : ℝ) * (37 * (p : ℝ) - 27) := mul_nonneg hp0_pos.le (by linarith)
      nlinarith
    have hprod_ge : ∏ p ∈ primes5 Y \ S0, (1 - err p) ≤ ∏ p ∈ primes5 Y \ S0, g p :=
      prod_le_prod_nonneg _ _ _ (fun p hp => by
        have hp29 : (29 : ℝ) ≤ p := by exact_mod_cast h29 p hp
        dsimp only [err]
        have : 7 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 7 / (29 * 28) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
        linarith) hlow
    have herr_sum : ∑ p ∈ primes5 Y \ S0, err p ≤ 1 / 4 := by
      have hsub : primes5 Y \ S0 ⊆ Finset.Ico 29 (29 + Y) := fun p hp => by
        have hpY := primes5_prime (Finset.mem_sdiff.mp hp).1
        exact Finset.mem_Ico.mpr ⟨h29 p hp, by omega⟩
      have hsum_le : ∑ p ∈ primes5 Y \ S0, err p ≤ ∑ k ∈ Finset.Ico 29 (29 + Y), err k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
          have hk29 : (29 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
          dsimp only [err]; exact div_nonneg (by norm_num) (by nlinarith)
      have heq_err : ∑ k ∈ Finset.Ico 29 (29 + Y), err k =
          7 * ∑ k ∈ Finset.Ico 29 (29 + Y), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by dsimp only [err]; ring
      rw [heq_err, sum_Ico_recip_mul_pred Y] at hsum_le
      have hpos : (0 : ℝ) < 1 / (28 + (Y : ℝ)) := by positivity
      linarith
    have hbern := prod_one_sub_ge_one_sub_sum (primes5 Y \ S0) err
      (fun p hp => by
        have hp29 : (29 : ℝ) ≤ p := by exact_mod_cast h29 p hp
        dsimp only [err]; exact div_nonneg (by norm_num) (by nlinarith))
      (fun p hp => by
        have hp29 : (29 : ℝ) ≤ p := by exact_mod_cast h29 p hp
        dsimp only [err]
        have : 7 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 7 / (29 * 28) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
        linarith)
    linarith
  have hg_full : (1 / 5 : ℝ) ≤ ∏ p ∈ primes5 Y, g p := by
    have h_inter : primes5 Y ∩ S0 ⊆ primes5 Y := Finset.inter_subset_left
    rw [← Finset.prod_sdiff h_inter]
    have hdiff : primes5 Y \ (primes5 Y ∩ S0) = primes5 Y \ S0 := by ext p; simp [Finset.mem_sdiff]
    rw [hdiff]
    calc (1 / 5 : ℝ) ≤ (3 / 4) * (3 / 10) := by norm_num
      _ ≤ (∏ p ∈ primes5 Y \ S0, g p) * ∏ p ∈ primes5 Y ∩ S0, g p :=
          mul_le_mul hg_tail hg_S0 (by norm_num) (by linarith)
  have hsing_split : singSeries5 m = (∏ p ∈ primes5 Y ∩ corrPrimes5 m, sf p) * ∏ p ∈ corrPrimes5 m \ primes5 Y, sf p := by
    unfold singSeries5
    have h_sub : primes5 Y ∩ corrPrimes5 m ⊆ corrPrimes5 m := Finset.inter_subset_right
    rw [← Finset.prod_sdiff h_sub]
    have hdiff : corrPrimes5 m \ (primes5 Y ∩ corrPrimes5 m) = corrPrimes5 m \ primes5 Y := by
      ext p; simp [Finset.mem_sdiff]
    rw [hdiff, mul_comm]
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun p hp => by simp [sf, (Finset.mem_inter.mp hp).2])
      (Finset.prod_congr rfl fun p hp => by simp [sf, (Finset.mem_sdiff.mp hp).1])
  have htail_le : ∏ p ∈ corrPrimes5 m \ primes5 Y, sf p ≤ (5 / 4 : ℝ) := by
    have h1 := singSeries5_tail_le hm2N hm_pos hY_ge hY_rpow hN100
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun p hp => ?_)) h1
    simp [sf, (Finset.mem_sdiff.mp hp).1]
  have hsf_nn : 0 ≤ ∏ p ∈ primes5 Y ∩ corrPrimes5 m, sf p := Finset.prod_nonneg fun p hp => by
    have hc := Finset.mem_filter.mp (Finset.mem_inter.mp hp).2
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hc.2
    simp only [sf, Finset.mem_inter.mp hp |>.2, ↓reduceIte]
    split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  have hsing_ge : (4 / 5 : ℝ) * singSeries5 m ≤ ∏ p ∈ primes5 Y ∩ corrPrimes5 m, sf p := by
    rw [hsing_split]
    have h1 := mul_le_mul_of_nonneg_left htail_le hsf_nn
    linarith
  rw [hsplit]
  calc (1 / 7 : ℝ) * singSeries5 m
      ≤ (1 / 5 : ℝ) * ((4 / 5 : ℝ) * singSeries5 m) := by
        have := singSeries5_ge_one m; linarith
    _ ≤ (∏ p ∈ primes5 Y, g p) * ∏ p ∈ primes5 Y ∩ corrPrimes5 m, sf p :=
        mul_le_mul hg_full hsing_ge (mul_nonneg (by norm_num) (zero_le_one.trans (singSeries5_ge_one m))) (by linarith)

private lemma smallPairModel_conv_lower_aux (B_u c_im P_u err_u N_r s5 M4 D4 : ℝ)
    (hs5 : 0 ≤ s5) (hM4 : 0 ≤ M4) (hcim_nn : 0 ≤ c_im / 18)
    (h_im_div : N_r / 20 ≤ c_im / 18)
    (h4_lo : c_im / 18 * P_u - err_u ≤ B_u)
    (h_ea : M4 * err_u ≤ M4 * D4)
    (h_pa : (1 / 7 : ℝ) * s5 ≤ M4 * P_u) :
    (1 / 140 : ℝ) * N_r * s5 - M4 * D4 ≤ M4 * B_u := by
  have h1 := mul_le_mul_of_nonneg_left h4_lo hM4
  have h_main4 := mul_le_mul h_im_div h_pa (mul_nonneg (by norm_num) hs5) hcim_nn
  linarith

private lemma y_rpow8_eventually_ge_e6 :
    ∀ᶠ N : ℕ in atTop, (10 ^ 6 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := by
  have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 100000)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).eventually_ge_atTop (10 ^ 6 : ℝ)
  exact h1

private lemma neg_le_sub_left {E B X : ℝ} (h : -E ≤ B - X) : X - E ≤ B := by linarith

private lemma smallPairModel_mD_le {N Y m D_lim : ℕ}
    (hmodY : modelNorm5 Y ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ))
    (hbbD : (D_lim : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ))
    (hN200 : 10 ^ 200 ≤ N) :
    (modelNorm5 Y) ^ 4 * (D_lim : ℝ) ^ 4 ≤ (1 / 10 ^ 19 : ℝ) * (N : ℝ) * singSeries5 m := by
  have h2N0 : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
  have hm4 : (modelNorm5 Y) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := by
    have h1 := pow_le_pow_left₀ (modelNorm5_pos Y).le hmodY 4
    rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N0] at h1
    exact h1.trans_eq (by congr 1; norm_num)
  have hD4 : (D_lim : ℝ) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 100 : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbbD 4
    rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N0] at h1
    exact h1.trans_eq (by congr 1; norm_num)
  have hprod_le : (modelNorm5 Y) ^ 4 * (D_lim : ℝ) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 1000000 + 4 / 100 : ℝ) := by
    have h1 := mul_le_mul hm4 hD4 (pow_nonneg (Nat.cast_nonneg _) 4) (Real.rpow_nonneg h2N0 _)
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * (N : ℝ))] at h1
    exact h1
  have h_rpow : (2 * (N : ℝ)) ^ (4 / 1000000 + 4 / 100 : ℝ) ≤ (1 / 10 ^ 19 : ℝ) * (N : ℝ) := by
    have hN200R : (10 ^ 200 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN200
    have hexp_le : (2 * (N : ℝ)) ^ (4 / 1000000 + 4 / 100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h_20 : (2 * (N : ℝ)) ^ (1 / 20 : ℝ) ≤ (1 / 10 ^ 19 : ℝ) * (N : ℝ) := by
      have hpow_neg : (2 * (N : ℝ)) ^ (19 / 20 : ℝ) ≥ 2 * 10 ^ 19 := by
        have h1 : (2 * 10 ^ 19 : ℝ) ^ (20 : ℕ) ≤ (2 * (N : ℝ)) ^ (19 : ℕ) := by
          have hN_2 : (2 * (N : ℝ)) ≥ 2 * 10 ^ 200 := by linarith
          have h2_le : (2 : ℝ) ≤ ((10 : ℝ) ^ 180) ^ 19 :=
            (by norm_num : (2 : ℝ) ≤ 10).trans
              ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide)).trans
                (le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) (by decide)))
          have h10_bnd : (2 : ℝ) * ((10 : ℝ) ^ 20) ^ 19 ≤ ((10 : ℝ) ^ 200) ^ 19 := by
            calc (2 : ℝ) * ((10 : ℝ) ^ 20) ^ 19
                ≤ ((10 : ℝ) ^ 180) ^ 19 * ((10 : ℝ) ^ 20) ^ 19 :=
                  mul_le_mul_of_nonneg_right h2_le (by positivity)
              _ = ((10 : ℝ) ^ 180 * (10 : ℝ) ^ 20) ^ 19 := (mul_pow _ _ 19).symm
              _ = ((10 : ℝ) ^ 200) ^ 19 := by rw [← pow_add]
          calc (2 * (10 : ℝ) ^ 19) ^ 20 = 2 ^ 19 * (2 * ((10 : ℝ) ^ 20) ^ 19) := by ring
            _ ≤ 2 ^ 19 * ((10 : ℝ) ^ 200) ^ 19 := mul_le_mul_of_nonneg_left h10_bnd (by positivity)
            _ = (2 * (10 : ℝ) ^ 200) ^ 19 := (mul_pow _ _ 19).symm
            _ ≤ (2 * (N : ℝ)) ^ 19 := pow_le_pow_left₀ (by positivity) hN_2 19
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
        rw [← Real.rpow_natCast (2 * 10 ^ 19 : ℝ) 20, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (2 * (N : ℝ)) 19, ← Real.rpow_mul (by positivity)] at h2
        simpa [div_eq_mul_inv] using h2
      have heq : (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * (2 * (N : ℝ)) ^ (19 / 20 : ℝ) := by
        rw [← Real.rpow_add (by positivity), show (1 / 20 + 19 / 20 : ℝ) = 1 by norm_num, Real.rpow_one]
      have h_mul : (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * (2 * 10 ^ 19 : ℝ) ≤ 2 * (N : ℝ) := by
        calc (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * (2 * 10 ^ 19 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * (2 * (N : ℝ)) ^ (19 / 20 : ℝ) :=
              mul_le_mul_of_nonneg_left hpow_neg (by positivity)
          _ = 2 * (N : ℝ) := heq.symm
      linarith
    exact hexp_le.trans h_20
  have hs1 := singSeries5_ge_one m
  have hNs : (1 / 10 ^ 19 : ℝ) * (N : ℝ) * 1 ≤ (1 / 10 ^ 19 : ℝ) * (N : ℝ) * singSeries5 m :=
    mul_le_mul_of_nonneg_left hs1 (by positivity)
  exact (hprod_le.trans h_rpow).trans (by simpa using hNs)

private lemma smallPairModel_finish_conv {C F D E N S : ℝ}
    (hNs : 0 ≤ N * S)
    (h1 : (1 / 140 : ℝ) * N * S - D ≤ F)
    (h2 : D ≤ (1 / 10 ^ 19 : ℝ) * N * S)
    (h3 : F - C ≤ E)
    (h4 : E ≤ (1 / 10 ^ 19 : ℝ) * N * S) :
    (1 / 225 : ℝ) * N * S ≤ C := by linarith

theorem smallPairModel_conv_lower :
    ∀ᶠ N : ℕ in atTop, ∀ (c₁ c₂ m : ℕ),
      m ∈ Finset.Ioc N (2 * N) → Nat.ModEq 18 m (c₁ + c₂) →
        (1 / 25 : ℝ) * (N : ℝ) * singSeries5 m ≤
          boxConv N (smallPairModel N c₁) (smallPairModel N c₂) m := by
  filter_upwards [modelNorm5_Y_cram_eventually, exists_blockBrun5_eventually,
      cramer_frozen_num_eventually, y_rpow8_eventually_ge_e6,
      Filter.eventually_ge_atTop (10 ^ 200 : ℕ)] with
    N ⟨_, hY3, _, hmodY, _, _⟩ ⟨bb, hbbD, hbbCard⟩ ⟨hN1, _, hN_err, hN_d4, _, _⟩ hY_rpow_ge hN200
  intro c₁ c₂ m hm hm_mod
  let Y := Y_cram N
  let ps := bb.toPreSieveSpec
  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have hm2N : m ≤ 2 * N := (Finset.mem_Ioc.mp hm).2
  have hN100 : 100 ≤ N := by
    have : 10 ^ 200 ≤ N := hN200
    omega
  have hY_rpow : (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (Y : ℝ) := Nat.le_ceil _
  have hY_ge6 : (10 ^ 6 : ℝ) ≤ (Y : ℝ) := hY_rpow_ge.trans hY_rpow
  let mask₁ : ℕ → ℝ := fun n => if Nat.ModEq 18 n c₁ then 1 else 0
  let mask₂ : ℕ → ℝ := fun b => if Nat.ModEq 18 b c₂ then 1 else 0
  let f_true : ℕ → ℕ → ℝ := fun c n => (if Nat.ModEq 18 n c then 1 else 0) *
    preSieve5 ps true n * preSieve5 ps true (n + 2)
  let f_cram : ℕ → ℕ → ℝ := fun c n => (if Nat.ModEq 18 n c then 1 else 0) *
    cramer5 Y n * cramer5 Y (n + 2)
  have hsmall_eq : ∀ c, boxConv N (smallPairModel N c) (smallPairModel N c₂) m =
      9 * boxConv N (f_cram c) (f_cram c₂) m := fun c => by
    unfold boxConv boxConvOn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    split_ifs with hcond
    · dsimp only [smallPairModel, f_cram]
      simp only [hn, hcond.2, true_and]
      split_ifs <;> ring
    · ring
  have hsmall_eq2 : boxConv N (smallPairModel N c₁) (smallPairModel N c₂) m =
      9 * boxConv N (f_cram c₁) (f_cram c₂) m := hsmall_eq c₁
  rw [hsmall_eq2]
  have hf_cram_nn : ∀ c b, 0 ≤ f_cram c b := fun c b => by
    dsimp only [f_cram]; split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_one (cramer5_bounds Y b).1) (cramer5_bounds Y (b + 2)).1
    · simp
  have hf_true_nn : ∀ c b, 0 ≤ f_true c b := fun c b => by
    dsimp only [f_true]
    rw [preSieve5_true_eq_blockProd bb b, preSieve5_true_eq_blockProd bb (b + 2)]
    split_ifs
    · exact mul_nonneg (mul_nonneg zero_le_one
        (mul_nonneg (modelNorm5_pos Y).le (Finset.prod_nonneg fun i _ => (prod_tailBlock_bound bb i b).2.1)))
        (mul_nonneg (modelNorm5_pos Y).le (Finset.prod_nonneg fun i _ => (prod_tailBlock_bound bb i (b + 2)).2.1))
    · simp
  have h_le_fcram : ∀ b ∈ winI N, 0 ≤ f_cram c₂ b ∧
      f_cram c₂ b ≤ 1 * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 Y b * cramer5 Y (b + 2) := fun b _ =>
    ⟨hf_cram_nn c₂ b, by dsimp only [f_cram]; ring_nf; exact le_rfl⟩
  have hdiff1 := preSieve_cramer_diff_boxConv bb hm2N hm_pos hm_mod (by norm_num : (0 : ℝ) ≤ 1) h_le_fcram
  have hdiff2 := preSieve_diff_preSieve_boxConv bb hm2N hm_pos (by simpa [add_comm] using hm_mod : Nat.ModEq 18 m (c₂ + c₁))
  have hdiff2_comm : boxConv N (f_true c₁) (fun b => f_true c₂ b - f_cram c₂ b) m =
      boxConv N (fun b => mask₂ b * (preSieve5 ps true b * preSieve5 ps true (b + 2) - cramer5 Y b * cramer5 Y (b + 2)))
        (f_true c₁) m := by
    rw [boxConv_comm]; unfold boxConv; refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · dsimp only [f_true, f_cram, mask₂]; ring
    · rfl
  have h_err_clean : boxConv N (f_true c₁) (f_true c₂) m - boxConv N (f_cram c₁) (f_cram c₂) m ≤
      (1 / 10 ^ 19 : ℝ) * (N : ℝ) * singSeries5 m := by
    have heq_sub : boxConv N (f_true c₁) (f_true c₂) m - boxConv N (f_cram c₁) (f_cram c₂) m =
        boxConv N (fun n => mask₁ n * (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2)))
          (f_cram c₂) m +
        boxConv N (f_true c₁) (fun b => f_true c₂ b - f_cram c₂ b) m := by
      unfold boxConv boxConvOn
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs
      · dsimp only [f_true, f_cram, mask₁]; ring
      · rfl
    rw [heq_sub, hdiff2_comm]
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hm4 : (modelNorm5 Y) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (modelNorm5_pos Y).le hmodY 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have hD4 : (bb.D_lim : ℝ) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 100 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbbD 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have herr_tail : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
        (2 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by
      have hY_le : (Y : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := by
        have h1 : (Y : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hb1 : 2 * (Fintype.card bb.ι : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hbbCard (by norm_num)
      have hb12 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) ≤
          2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) :=
        mul_le_mul hb1 hY_le (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
      have hb123 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 ≤
          2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) * (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) :=
        mul_le_mul hb12 hm4 (pow_nonneg (modelNorm5_pos Y).le 4)
          (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by positivity))
      have hb123_nn : 0 ≤ 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
          (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg h2N_pos.le _))) (Real.rpow_nonneg h2N_pos.le _)
      have hb1234 : 2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
          2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
            (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) :=
        mul_le_mul hb123 hD4 (pow_nonneg (Nat.cast_nonneg _) 4) hb123_nn
      have hb_mul : 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
            (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) ≤
          2 * ((1 / 10 ^ 21 : ℝ) * (N : ℝ)) := by
        have heq : 2 * Real.log (2 * (N : ℝ)) * (2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) *
              (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) =
            2 * (2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) *
              (2 * (N : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ)) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hN_err (by norm_num)
      have hb_ser : (2 / 10 ^ 21 : ℝ) * (N : ℝ) * 1 ≤ (2 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m :=
        mul_le_mul_of_nonneg_left (singSeries5_ge_one m) (by positivity)
      linarith [hb1234.trans hb_mul]
    have hd1 := hdiff1.2
    have hNs : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (by positivity) (zero_le_one.trans (singSeries5_ge_one m))
    linarith
  let U := fun i n => upperBlock (bb.P i) (2 * bb.r i) n
  let ind := fun i n => if ∀ p ∈ bb.P i, ¬p ∣ n then (1 : ℝ) else 0
  let T_u : Fin 4 → bb.ι → Finset (Finset ℕ) := fun _ i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)
  let w_u : Fin 4 → bb.ι → Finset ℕ → ℝ := fun _ _ s => (-1 : ℝ) ^ s.card
  have h4 := four_shift_block_boxConv bb N m c₁ c₂ hm2N hm_mod T_u
    (fun _ i s hs => Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) w_u
    (fun _ _ s _ => by simp [w_u])
  have hconv_ftrue : boxConv N (f_true c₁) (f_true c₂) m =
      (modelNorm5 Y) ^ 4 * boxConv N
        (fun n => if Nat.ModEq 18 n c₁ then (∏ i : bb.ι, U i n) * (∏ i : bb.ι, U i (n + 2)) else 0)
        (fun b => if Nat.ModEq 18 b c₂ then (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2)) else 0) m := by
    unfold boxConv boxConvOn; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> [dsimp only [f_true]; ring]
    rw [preSieve5_true_eq_blockProd bb n, preSieve5_true_eq_blockProd bb (n + 2),
        preSieve5_true_eq_blockProd bb (m - n), preSieve5_true_eq_blockProd bb (m - n + 2)]
    split_ifs <;> ring
  dsimp only at h4
  have h_eq0 : (fun n => if Nat.ModEq 18 n c₁ then
      (∏ i : bb.ι, ∑ s ∈ T_u 0 i, if (∏ p ∈ s, p) ∣ n then w_u 0 i s else 0) *
      (∏ i : bb.ι, ∑ s ∈ T_u 1 i, if (∏ p ∈ s, p) ∣ n + 2 then w_u 1 i s else 0) else 0) =
      (fun n => if Nat.ModEq 18 n c₁ then (∏ i : bb.ι, U i n) * (∏ i : bb.ι, U i (n + 2)) else 0) := rfl
  have h_eq1 : (fun b => if Nat.ModEq 18 b c₂ then
      (∏ i : bb.ι, ∑ s ∈ T_u 2 i, if (∏ p ∈ s, p) ∣ b then w_u 2 i s else 0) *
      (∏ i : bb.ι, ∑ s ∈ T_u 3 i, if (∏ p ∈ s, p) ∣ b + 2 then w_u 3 i s else 0) else 0) =
      (fun b => if Nat.ModEq 18 b c₂ then (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2)) else 0) := rfl
  have h_eqU : ∀ i, (fun n => ∑ s ∈ T_u 0 i, if (∏ p ∈ s, p) ∣ n then w_u 0 i s else 0) = U i := fun _ => rfl
  let c_im : ℝ := (((winI N).filter (fun n => m - n ∈ winI N)).card : ℝ)
  have h4' : |boxConv N
        (fun n => if Nat.ModEq 18 n c₁ then (∏ i : bb.ι, U i n) * (∏ i : bb.ι, U i (n + 2)) else 0)
        (fun b => if Nat.ModEq 18 b c₂ then (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2)) else 0) m -
      c_im / 18 * ∏ i : bb.ι, blockLocal4 (bb.P i) m (U i) (U i) (U i) (U i)| ≤
      ∏ a : Fin 4, ((Fintype.piFinset (T_u a)).card : ℝ) := by
    rw [h_eq0, h_eq1] at h4
    exact h4
  have hpr5 : ∀ (i : bb.ι), ∀ p ∈ bb.P i, Nat.Prime p ∧ 5 ≤ p := fun i p hp =>
    ⟨(primes5_prime (bb.block_primes i p hp)).1, (primes5_prime (bb.block_primes i p hp)).2.1⟩
  have hloc_le : ∏ i : bb.ι, blockLocal4 (bb.P i) m (ind i) (ind i) (ind i) (ind i) ≤
      ∏ i : bb.ι, blockLocal4 (bb.P i) m (U i) (U i) (U i) (U i) := by
    refine prod_le_prod_nonneg Finset.univ _ _ (fun i _ => by
      rw [blockLocal4_ind_eq (bb.P i) (hpr5 i) hm_pos]
      exact (blockStarFactor_block_ge_tenth (bb.P i) (hpr5 i) (bb.block_sum_le i) m).trans' (by norm_num))
      fun i _ => by
        have htb := blockLocal4_tail_bounds (bb.P i) (hpr5 i) (bb.block_sum_le i) (bb.r i) m
        linarith [htb.2.2.2.2.1]
  have herr_le : (∏ a : Fin 4, ((Fintype.piFinset (T_u a)).card : ℝ)) ≤ (bb.D_lim : ℝ) ^ 4 := by
    have h1 : ∀ a : Fin 4, ((Fintype.piFinset (T_u a)).card : ℝ) ≤ bb.D_lim := fun a => by
      exact_mod_cast piFinset_Tu_card_le bb
    rw [Fin.prod_univ_four]
    have h01 := mul_le_mul (h1 0) (h1 1) (by positivity) (by positivity)
    have h012 := mul_le_mul h01 (h1 2) (by positivity) (by positivity)
    exact (mul_le_mul h012 (h1 3) (by positivity) (by positivity)).trans_eq (by ring)
  have h_im_ge : (9 / 10 : ℝ) * (N : ℝ) ≤ c_im := by
    have hwin_le : (winLo N : ℝ) ≤ (N : ℝ) / 40 := by
      have h1 : (winLo N : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := Nat.floor_le (by positivity)
      have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      have hpow : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) = (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
        rw [show (99 / 100 : ℝ) = 1 - 1 / 100 by norm_num, Real.rpow_sub h2N_pos, Real.rpow_one]
      have h_den : (80 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
        have hN200R : (10 ^ 200 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN200
        have h80 : (80 : ℝ) ^ (100 : ℕ) ≤ 2 * (N : ℝ) := by
          have hnum : (80 : ℝ) ^ (100 : ℕ) ≤ 2 * (10 : ℝ) ^ 200 := by norm_num
          linarith
        have h80' := Real.rpow_le_rpow (by positivity) h80 (by norm_num : (0 : ℝ) ≤ 1 / 100)
        rw [← Real.rpow_natCast (80 : ℝ) 100, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 80)] at h80'
        simpa using h80'
      have hdiv : (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 100 : ℝ) ≤ (2 * (N : ℝ)) / 80 :=
        div_le_div_of_nonneg_left h2N_pos.le (by norm_num) h_den
      linarith
    have hsub : Finset.Ioc (winLo N) (m - winLo N - 1) ⊆ (winI N).filter (fun n => m - n ∈ winI N) := by
      intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      have hm_gt : N < m := (Finset.mem_Ioc.mp hm).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn'.1, by omega⟩,
        Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    have hcard_Ioc : ((Finset.Ioc (winLo N) (m - winLo N - 1)).card : ℝ) ≥ (9 / 10 : ℝ) * (N : ℝ) := by
      have hm_gt : N < m := (Finset.mem_Ioc.mp hm).1
      have hN100' : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      have hwin_nat : 2 * winLo N + 1 ≤ N := by
        have : 2 * (winLo N : ℝ) ≤ (N : ℝ) / 20 := by linarith
        have h_lt : 2 * (winLo N : ℝ) + 1 ≤ (N : ℝ) := by linarith
        exact_mod_cast h_lt
      have hcard_eq : (Finset.Ioc (winLo N) (m - winLo N - 1)).card = m - winLo N - 1 - winLo N := by
        rw [Nat.card_Ioc]
      have hcard_ge : N - (2 * winLo N + 1) ≤ (Finset.Ioc (winLo N) (m - winLo N - 1)).card := by
        rw [hcard_eq]; omega
      have hcardR : (N : ℝ) - 2 * (winLo N : ℝ) - 1 ≤ ((Finset.Ioc (winLo N) (m - winLo N - 1)).card : ℝ) := by
        have hc := Nat.cast_le (α := ℝ).mpr hcard_ge
        rw [Nat.cast_sub hwin_nat] at hc
        push_cast at hc
        linarith
      linarith
    have hle_cast : ((Finset.Ioc (winLo N) (m - winLo N - 1)).card : ℝ) ≤ c_im := by
      dsimp only [c_im]
      exact_mod_cast Finset.card_le_card hsub
    exact hcard_Ioc.trans hle_cast
  have h4_lo := (abs_le.mp h4').1
  have h_im_div : (N : ℝ) / 20 ≤ c_im / 18 := by linarith
  have h_sing := modelNorm5_blockStarFactor_ge bb hm2N hm_pos hY_ge6 hY_rpow hN100
  have h_prod_pos : (1 / 7 : ℝ) * singSeries5 m ≤
      (modelNorm5 Y) ^ 4 * ∏ i : bb.ι, blockLocal4 (bb.P i) m (U i) (U i) (U i) (U i) := by
    refine h_sing.trans (mul_le_mul_of_nonneg_left hloc_le (pow_nonneg (modelNorm5_pos Y).le 4))
  have hM4_nn : 0 ≤ (modelNorm5 Y) ^ 4 := pow_nonneg (modelNorm5_pos Y).le 4
  have h_ftrue_lo : (1 / 140 : ℝ) * (N : ℝ) * singSeries5 m - (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
      boxConv N (f_true c₁) (f_true c₂) m := by
    have hs_nn : 0 ≤ singSeries5 m := zero_le_one.trans (singSeries5_ge_one m)
    have hcim_nn : 0 ≤ c_im / 18 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    let P_loc : ℝ := ∏ i : bb.ι, blockLocal4 (bb.P i) m (U i) (U i) (U i) (U i)
    let E_err : ℝ := ∏ a : Fin 4, ((Fintype.piFinset (T_u a)).card : ℝ)
    let B_u : ℝ := boxConv N
      (fun n => if Nat.ModEq 18 n c₁ then (∏ i : bb.ι, U i n) * (∏ i : bb.ι, U i (n + 2)) else 0)
      (fun b => if Nat.ModEq 18 b c₂ then (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2)) else 0) m
    have h4_sub : c_im / 18 * P_loc - E_err ≤ B_u := neg_le_sub_left h4_lo
    have h_aux := smallPairModel_conv_lower_aux B_u c_im P_loc E_err
      (N : ℝ) (singSeries5 m) ((modelNorm5 Y) ^ 4) ((bb.D_lim : ℝ) ^ 4)
      hs_nn hM4_nn hcim_nn h_im_div h4_sub (mul_le_mul_of_nonneg_left herr_le hM4_nn) h_prod_pos
    exact hconv_ftrue ▸ h_aux
  have hmD_le := smallPairModel_mD_le (m := m) hmodY hbbD hN200
  have hNs_nn : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (singSeries5_ge_one m))
  have hcram_lo : (1 / 225 : ℝ) * (N : ℝ) * singSeries5 m ≤ boxConv N (f_cram c₁) (f_cram c₂) m :=
    smallPairModel_finish_conv hNs_nn h_ftrue_lo hmD_le h_err_clean le_rfl
  calc (1 / 25 : ℝ) * (N : ℝ) * singSeries5 m
      = 9 * ((1 / 225 : ℝ) * (N : ℝ) * singSeries5 m) := by ring
    _ ≤ 9 * boxConv N (f_cram c₁) (f_cram c₂) m := mul_le_mul_of_nonneg_left hcram_lo (by norm_num)

theorem chen_chaining_theorem
    (hTrans : ∃ κ : ℝ, 1 / 2000 ≤ κ ∧
      ∀ᶠ N : ℕ in atTop, ∀ (c₁ c₂ : ℕ), c₁ ∈ R18 → c₂ ∈ R18 →
        ∀ {K : ℝ}, 0 ≤ K → ∀ (h : ℕ → ℝ),
          (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
          ∃ E ⊆ Finset.Ioc N (2 * N), (E.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) ∧
            ∀ m ∈ Finset.Ioc N (2 * N), m ∉ E → Nat.ModEq 18 m (c₁ + c₂) →
              κ * boxConv N (pairModel N c₁) h m - (1 / 10 ^ 13 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m ≤
                boxConv N (F_chen N c₁) h m) :
    ∀ c₁ ∈ R18, ∀ c₂ ∈ R18, ∃ C₁ : ℝ, ∃ N₀ : ℕ, 0 < C₁ ∧
      ∀ N ≥ N₀,
        (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (c₁ + c₂) ∧
          ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) ≤
          C₁ * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
  rcases hTrans with ⟨κ, hκ, hTr⟩
  intro c₁ hc₁ c₂ hc₂
  have hev : ∀ᶠ N : ℕ in atTop,
      (((Finset.Ioc N (2 * N)).filter (fun m => Nat.ModEq 18 m (c₁ + c₂) ∧
        ¬∃ p ∈ Finset.range (m + 1), chenStar p ∧ chenStar (m - p))).card : ℝ) ≤
        6 * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
    filter_upwards [hTr, F_chen_le_C0_pairModel, cramer_on_frozen_test,
        cramer_on_small_pairModel, smallPairModel_conv_lower, Filter.eventually_ge_atTop 1] with
      N hT hFC hFroz hSmall hLow hN1
    have hF2 : ∀ b ∈ winI N, 0 ≤ F_chen N c₂ b ∧ F_chen N c₂ b ≤ (80000 : ℝ) * pairModel N c₂ b :=
      fun b _ => hFC c₂ b
    have hP1 : ∀ b ∈ winI N, 0 ≤ pairModel N c₁ b ∧ pairModel N c₁ b ≤ (1 : ℝ) * pairModel N c₁ b :=
      fun b _ => ⟨by
        unfold pairModel
        split_ifs
        · exact mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds _ _).1) (cramer5_bounds _ _).1
        · exact le_rfl, by simp⟩
    obtain ⟨E₁, _, hE1c, hE1m⟩ := hT c₁ c₂ hc₁ hc₂ (by norm_num : (0 : ℝ) ≤ 80000) (F_chen N c₂) hF2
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
      have hκ0 : 0 ≤ κ := by linarith
      have hNs : 0 < (N : ℝ) * singSeries5 m :=
        mul_pos (by exact_mod_cast hN1) (lt_of_lt_of_le zero_lt_one (singSeries5_ge_one m))
      have hstep_a : (1 / 25 : ℝ) * (N : ℝ) * singSeries5 m - (4 / 10 ^ 10 : ℝ) * (N : ℝ) * singSeries5 m ≤
          boxConv N (pairModel N c₂) (pairModel N c₁) m := by
        linarith
      have hstep_b : κ * ((1 / 25 - 4 / 10 ^ 10 : ℝ) * (N : ℝ) * singSeries5 m) - (2 / 10 ^ 13 : ℝ) * (N : ℝ) * singSeries5 m ≤
          boxConv N (F_chen N c₂) (pairModel N c₁) m := by
        have hmul := mul_le_mul_of_nonneg_left hstep_a hκ0
        linarith
      have hstep_c : κ * (κ * ((1 / 25 - 4 / 10 ^ 10 : ℝ) * (N : ℝ) * singSeries5 m) - (2 / 10 ^ 13 : ℝ) * (N : ℝ) * singSeries5 m) -
          (1 / 10 ^ 13 : ℝ) * 80001 * (N : ℝ) * singSeries5 m ≤
          boxConv N (F_chen N c₁) (F_chen N c₂) m := by
        have hmul := mul_le_mul_of_nonneg_left hstep_b hκ0
        rw [hcomm1] at hs1
        linarith
      have hpos_conv : 0 < boxConv N (F_chen N c₁) (F_chen N c₂) m := by
        have hκ_quad : (1 / 10 ^ 9 : ℝ) * ((N : ℝ) * singSeries5 m) <
            κ * (κ * ((1 / 25 - 4 / 10 ^ 10 : ℝ) * ((N : ℝ) * singSeries5 m)) - (2 / 10 ^ 13 : ℝ) * ((N : ℝ) * singSeries5 m)) -
              (1 / 10 ^ 13 : ℝ) * 80001 * ((N : ℝ) * singSeries5 m) := by
          have hκ2 : (1 / 2000 : ℝ) * (1 / 2000 : ℝ) ≤ κ * κ := mul_le_mul hκ hκ (by norm_num) hκ0
          have hsub : (1 / 2000 : ℝ) * (1 / 2000 * (1 / 25 - 4 / 10 ^ 10) - 2 / 10 ^ 13) ≤
              κ * (κ * (1 / 25 - 4 / 10 ^ 10) - 2 / 10 ^ 13) := by
            have h1 : 1 / 2000 * (1 / 25 - 4 / 10 ^ 10) - 2 / 10 ^ 13 ≤ κ * (1 / 25 - 4 / 10 ^ 10) - 2 / 10 ^ 13 := by
              have := mul_le_mul_of_nonneg_right hκ (by norm_num : (0 : ℝ) ≤ 1 / 25 - 4 / 10 ^ 10)
              linarith
            exact mul_le_mul hκ h1 (by norm_num) hκ0
          have hlin : (1 / 10 ^ 9 : ℝ) < κ * (κ * (1 / 25 - 4 / 10 ^ 10) - 2 / 10 ^ 13) - 80001 / 10 ^ 13 := by linarith
          nlinarith
        have heq_rhs : κ * (κ * ((1 / 25 - 4 / 10 ^ 10 : ℝ) * (N : ℝ) * singSeries5 m) - (2 / 10 ^ 13 : ℝ) * (N : ℝ) * singSeries5 m) -
            (1 / 10 ^ 13 : ℝ) * 80001 * (N : ℝ) * singSeries5 m =
            κ * (κ * ((1 / 25 - 4 / 10 ^ 10 : ℝ) * ((N : ℝ) * singSeries5 m)) - (2 / 10 ^ 13 : ℝ) * ((N : ℝ) * singSeries5 m)) -
              (1 / 10 ^ 13 : ℝ) * 80001 * ((N : ℝ) * singSeries5 m) := by ring
        have hzero : 0 < (1 / 10 ^ 9 : ℝ) * ((N : ℝ) * singSeries5 m) := mul_pos (by norm_num) hNs
        linarith [hstep_c, heq_rhs, hκ_quad, hzero]
      unfold boxConv at hpos_conv
      obtain ⟨p, _, hp_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_conv.ne'
      split_ifs at hp_pos with hcond
      · have hF1_nn : 0 ≤ F_chen N c₁ p := (hFC c₁ p).1
        have hF2_nn : 0 ≤ F_chen N c₂ (m - p) := (hFC c₂ (m - p)).1
        have hF1_ne : F_chen N c₁ p ≠ 0 := fun h => hp_pos (by simp [h])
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
      have h12 : (E₁ ∪ E₂).card ≤ E₁.card + E₂.card := Finset.card_union_le _ _
      have h123 : (E₁ ∪ E₂ ∪ E₃).card ≤ E₁.card + E₂.card + E₃.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right h12 _)
      have h1234 : E.card ≤ E₁.card + E₂.card + E₃.card + E₄.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right h123 _)
      have hcast : (E.card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) + (E₃.card : ℝ) + (E₄.card : ℝ) := by
        exact_mod_cast h1234
      linarith
    exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans hcard_E
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  exact ⟨6, N₀, by norm_num, hN₀⟩





/-! ## Part E: GRH Single-Scale Transference (`asymmetric_transference`) -/

section AsymmetricTransference

open Conjectures.Goldbach AnalyticLargeSieve_aux
open MathlibNt.SieveTheory.LinearSieve

noncomputable def Y_mid (N : ℕ) : ℕ := Nat.ceil ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))

noncomputable def tinyPairModel (N c p : ℕ) : ℝ :=
  if p ∈ winI N ∧ Nat.ModEq 18 p c then
    3 * cramer5 (Y_mid N) p * cramer5 (Y_mid N) (p + 2)
  else 0

lemma Y_mid_eventually :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ 3 ≤ Y_mid N ∧ Y_mid N ≤ Y_cram N ∧
      modelNorm5 (Y_mid N) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) ∧
      modelNorm5 (Y_cram N) / modelNorm5 (Y_mid N) ≤ 3 ∧
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) + 1 ∧
      (Y_mid N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by
  obtain ⟨K₀, hK₀100, hMK⟩ := DraftStage1.mertensSecond_K0_quarter
  filter_upwards [modelNorm5_Y_cram_eventually,
      rpow_eventually_ge (max (K₀ : ℝ) 4096) (by norm_num : (0 : ℝ) < 55 / 1000000),
      Filter.eventually_ge_atTop 2] with N ⟨_, _, _, hmodY, _, _⟩ hbig hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hx_ge : max (K₀ : ℝ) 4096 ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := hbig
  have hxK : (K₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := (le_max_left _ _).trans hx_ge
  have hx100 : (4096 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := (le_max_right _ _).trans hx_ge
  have hKY : K₀ ≤ Y_mid N := by dsimp only [Y_mid]; exact_mod_cast hxK.trans (Nat.le_ceil _)
  have hY3 : 3 ≤ Y_mid N := by
    have : (3 : ℝ) ≤ (Y_mid N : ℝ) := by
      dsimp only [Y_mid]; linarith [hx100, Nat.le_ceil ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))]
    exact_mod_cast this
  have hYY : Y_mid N ≤ Y_cram N :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  have hmod_mid : modelNorm5 (Y_mid N) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) :=
    (modelNorm5_mono hYY).trans hmodY
  have hpow_YC : (Y_cram N : ℝ) ≤ (Y_mid N : ℝ) ^ ((5 / 4 : ℝ) ^ 2) := by
    set x := (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)
    have hx1 : (1 : ℝ) ≤ x := Real.one_le_rpow h2N1 (by norm_num)
    have hYC_le : (Y_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (80 / 1000000 : ℝ) + 1 := by
      have h1 : (Y_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) = (2 * (N : ℝ)) ^ (80 / 1000000 : ℝ) := by
        congr 1; norm_num
      linarith
    have hx_80 : (2 * (N : ℝ)) ^ (80 / 1000000 : ℝ) ≤ x ^ ((5 / 4 : ℝ) ^ 2) / 2 := by
      have hx2 : x ^ ((5 / 4 : ℝ) ^ 2) = (2 * (N : ℝ)) ^ (55 / 1000000 * ((5 / 4 : ℝ) ^ 2) : ℝ) := by
        dsimp only [x]; rw [← Real.rpow_mul h2N_pos.le]
      have hx_half : (2 : ℝ) ≤ x ^ (1 / 12 : ℝ) := by
        have h12 : (4096 : ℝ) ≤ x := by linarith
        have h2p : (2 : ℝ) = (4096 : ℝ) ^ (1 / 12 : ℝ) := by
          rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, ← Real.rpow_natCast 2 12, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact h2p ▸ Real.rpow_le_rpow (by norm_num) h12 (by norm_num)
      have hx_mul : (2 * (N : ℝ)) ^ (80 / 1000000 : ℝ) * 2 ≤
          (2 * (N : ℝ)) ^ (80 / 1000000 : ℝ) * x ^ (1 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_left hx_half (by positivity)
      have hx_exp : (2 * (N : ℝ)) ^ (80 / 1000000 : ℝ) * x ^ (1 / 12 : ℝ) ≤ x ^ ((5 / 4 : ℝ) ^ 2) := by
        have h1 : x ^ (1 / 12 : ℝ) = (2 * (N : ℝ)) ^ (55 / 12000000 : ℝ) := by
          dsimp only [x]; rw [← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
        rw [h1, ← Real.rpow_add h2N_pos, hx2]
        exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    have h1_le : (1 : ℝ) ≤ x ^ ((5 / 4 : ℝ) ^ 2) / 2 := by
      have hxp : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (80 / 1000000 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 4096).trans (hx100.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      linarith
    have hx_le_Y : x ^ ((5 / 4 : ℝ) ^ 2) ≤ (Y_mid N : ℝ) ^ ((5 / 4 : ℝ) ^ 2) :=
      Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)
    linarith
  have hr : modelNorm5 (Y_cram N) / modelNorm5 (Y_mid N) ≤ Real.exp ((102 / 100 : ℝ) * ((2 : ℕ) / 4)) :=
    midScale5_ratio_le_of_rpow K₀ 2 hK₀100 hKY hYY hMK hpow_YC
  have hexp_le : Real.exp ((102 / 100 : ℝ) * ((2 : ℕ) / 4)) ≤ 3 := by
    have h1 : (102 / 100 : ℝ) * ((2 : ℕ) / 4) = 51 / 100 := by norm_num
    rw [h1]
    have hneg : 1 - (51 / 100 : ℝ) ≤ Real.exp (-(51 / 100 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(51 / 100 : ℝ))]
    have hrec : Real.exp (51 / 100 : ℝ) ≤ (1 - (51 / 100 : ℝ))⁻¹ := by
      rw [Real.exp_neg] at hneg
      have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 - 51 / 100) hneg
      rw [one_div, one_div, inv_inv] at h1
      exact h1
    linarith
  refine ⟨hN2, hY3, hYY, hmod_mid, hr.trans hexp_le, ?_, ?_⟩
  · have hge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := Nat.le_ceil _
    linarith [Real.rpow_nonneg h2N_pos.le (55 / 1000000 : ℝ)]
  · have hle := (Nat.ceil_lt_add_one (Real.rpow_nonneg h2N_pos.le (55 / 1000000 : ℝ))).le
    change (Y_mid N : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 at hle
    linarith [hx100]

private lemma sum_lin_fourfifth_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (22 + 2 * (j : ℝ)) * (4 / 5 : ℝ) ^ j ≤ 150 := by
  have hstrong : ∀ J : ℕ,
      ∑ j ∈ Finset.range J, (22 + 2 * (j : ℝ)) * (4 / 5 : ℝ) ^ j ≤
        150 - (150 + 10 * (J : ℝ)) * (4 / 5 : ℝ) ^ J := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have heq : 150 - (150 + 10 * (J : ℝ)) * (4 / 5 : ℝ) ^ J + (22 + 2 * (J : ℝ)) * (4 / 5 : ℝ) ^ J =
          150 - (150 + 10 * ((J + 1 : ℕ) : ℝ)) * (4 / 5 : ℝ) ^ (J + 1) := by
        push_cast; rw [pow_succ]; ring
      linarith [ih, heq]
  have hnn : 0 ≤ (150 + 10 * (J : ℝ)) * (4 / 5 : ℝ) ^ J := by positivity
  linarith [hstrong J]

private lemma sum_quarter_geom_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
  have hstrong : ∀ J : ℕ, ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 4 / 3 - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ J := by
    intro J
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have heq : 4 / 3 - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ J + (1 / 4 : ℝ) ^ J =
          4 / 3 - (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (J + 1) := by
        rw [pow_succ]; ring
      linarith [ih, heq]
  have hnn : 0 ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ J := by positivity
  linarith [hstrong J]

private lemma inv_factorial_23_le (j : ℕ) :
    (1 / 2 : ℝ) ^ (2 * (11 + j) + 1) / ((2 * (11 + j) + 1).factorial : ℝ) ≤
      ((1 / 2 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 4 : ℝ) ^ j := by
  have hpow : (1 / 2 : ℝ) ^ (2 * (11 + j) + 1) = (1 / 2 : ℝ) ^ 23 * (1 / 4 : ℝ) ^ j := by
    have heq : 2 * (11 + j) + 1 = 23 + 2 * j := by omega
    rw [heq, pow_add, pow_mul]; norm_num
  have hfac : ((23 : ℕ).factorial : ℝ) ≤ ((2 * (11 + j) + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hnum : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ 23 * (1 / 4 : ℝ) ^ j := by positivity
  have h23 : (0 : ℝ) < ((23 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 23
  rw [hpow, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left hnum h23 hfac

lemma exists_blockBrun5_Y_mid_eventually :
    ∀ᶠ N : ℕ in atTop, ∃ (bb : BlockBrun5 (Y_mid N)),
      (bb.D_lim : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) ∧
      (Fintype.card bb.ι : ℝ) ≤ Real.log (2 * (N : ℝ)) + 2000 := by
  obtain ⟨K₀, hK₀100, hMK⟩ := DraftStage1.mertensSecond_K0_quarter
  let K₀_fac : ℝ := (∏ k ∈ Finset.Icc 5 K₀, (k : ℝ) ^ 2)
  have hK₀_fac_pos : 0 < K₀_fac := Finset.prod_pos fun k hk => by
    have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
    positivity
  filter_upwards [Y_mid_eventually,
      rpow_eventually_ge (2 ^ 150 * K₀_fac) (by norm_num : (0 : ℝ) < 1 / 1000),
      rpow_eventually_ge (K₀ : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000),
      Filter.eventually_ge_atTop (Nat.ceil (Real.exp (2 * (K₀ : ℝ) + 200))),
      Filter.eventually_ge_atTop (max K₀ 100)] with N ⟨hN2, hY3, hYY, _, _, _, hY_ub⟩ hK_big hK_rpow hN_exp hN_big
  let Y := Y_mid N
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hKY : K₀ ≤ Y := by
    have h1 : (K₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) :=
      hK_rpow.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    have h2 : (K₀ : ℝ) ≤ (Y : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hY100 : 100 ≤ Y := by
    have hK100' : K₀ ≤ Y := hKY
    omega
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
  let J : ℕ := Nat.ceil (Real.log (Real.log ((Y : ℝ) + 2)) / Real.log (5 / 4)) + 2
  have hlog54 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hY_cut_J : (Y : ℝ) ^ ((4 / 5 : ℝ) ^ J) ≤ (K₀ : ℝ) := by
    have hlogY2 : 1 ≤ Real.log ((Y : ℝ) + 2) := by
      have h102 : Real.exp 1 ≤ (Y : ℝ) + 2 := by
        have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        exact this.le.trans (by exact_mod_cast (by omega : 3 ≤ Y + 2))
      simpa using Real.log_le_log (Real.exp_pos 1) h102
    have hJ_ge : Real.log (Real.log ((Y : ℝ) + 2)) / Real.log (5 / 4) ≤ (J : ℝ) := by
      have hceil_le : (Nat.ceil (Real.log (Real.log ((Y : ℝ) + 2)) / Real.log (5 / 4)) : ℝ) ≤ (J : ℝ) := by
        dsimp [J]; push_cast; linarith
      exact (Nat.le_ceil _).trans hceil_le
    have hJ_mul : Real.log (Real.log ((Y : ℝ) + 2)) ≤ (J : ℝ) * Real.log (5 / 4) :=
      (div_le_iff₀ hlog54).mp hJ_ge
    have hpow54 : Real.log ((Y : ℝ) + 2) ≤ (5 / 4 : ℝ) ^ J := by
      have hexp := Real.exp_le_exp.mpr hJ_mul
      rw [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
      exact hexp
    have hinv : (4 / 5 : ℝ) ^ J * Real.log (Y : ℝ) ≤ 1 := by
      have h45 : (4 / 5 : ℝ) ^ J = ((5 / 4 : ℝ) ^ J)⁻¹ := by rw [← inv_pow]; norm_num
      rw [h45]
      have hlog_le : Real.log (Y : ℝ) ≤ (5 / 4 : ℝ) ^ J :=
        (Real.log_le_log (by positivity) (by linarith)).trans hpow54
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [Real.rpow_def_of_pos (by positivity)]
    have hexp1 : Real.exp (Real.log (Y : ℝ) * (4 / 5 : ℝ) ^ J) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith [hinv])
    have hK_ge3 : (3 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ K₀)
    linarith [hexp1, Real.exp_one_lt_d9]
  let cut : ℕ → ℕ := fun j => if j = 0 then Y else max K₀ (Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ j)))
  have hcut0 : cut 0 = Y := rfl
  have hcut_J : cut J = K₀ := by
    dsimp [cut]
    rw [max_eq_left]
    exact Nat.floor_le_of_le (by exact_mod_cast hY_cut_J)
  have hcut_ge_K : ∀ j, K₀ ≤ cut j := fun j => by
    dsimp [cut]; split_ifs
    · exact hKY
    · exact le_max_left _ _
  have hcut_anti : ∀ j, cut (j + 1) ≤ cut j := fun j => by
    have hY_pow1 : (Y : ℝ) ^ ((4 / 5 : ℝ) ^ 1) ≤ (Y : ℝ) := by
      rw [pow_one]
      exact (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    dsimp [cut]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      exact max_le hKY (Nat.floor_le_of_le (by simpa using hY_pow1))
    · simp only [hj, ↓reduceIte]
      refine max_le (le_max_left _ _) (le_trans (Nat.floor_mono ?_) (le_max_right _ _))
      exact Real.rpow_le_rpow_of_exponent_le hY1 (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ j))
  have hcut_step : ∀ j, (cut j : ℝ) ≤ ((cut (j + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := fun j => by
    have hfl : (Y : ℝ) ^ ((4 / 5 : ℝ) ^ (j + 1)) < ((cut (j + 1) + 1 : ℕ) : ℝ) := by
      have hce : cut (j + 1) = max K₀ (Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ (j + 1)))) := rfl
      rw [hce]
      have hle_max : Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ (j + 1))) ≤
          max K₀ (Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ (j + 1)))) := le_max_right _ _
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast Nat.succ_le_succ hle_max)
    have hpow : (Y : ℝ) ^ ((4 / 5 : ℝ) ^ j) ≤ ((cut (j + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hfl.le (by norm_num : (0 : ℝ) ≤ 5 / 4)
      rw [← Real.rpow_mul (by positivity)] at h1
      have hexp : (4 / 5 : ℝ) ^ (j + 1) * (5 / 4 : ℝ) = (4 / 5 : ℝ) ^ j := by rw [pow_succ]; ring
      rwa [hexp] at h1
    by_cases hj : j = 0
    · subst hj; simpa [cut] using hpow
    · have hce : cut j = max K₀ (Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ j))) := by
        dsimp [cut]; simp only [hj, ↓reduceIte]
      rw [hce]
      rcases le_total K₀ (Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ j))) with hle | hle
      · rw [max_eq_right hle]
        exact (Nat.floor_le (by positivity)).trans hpow
      · rw [max_eq_left hle]
        have hK_le : (K₀ : ℝ) ≤ ((cut (j + 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ_of_le (hcut_ge_K (j + 1))
        exact hK_le.trans (Real.self_le_rpow_of_one_le (by exact_mod_cast (by omega : 1 ≤ cut (j + 1) + 1)) (by norm_num))
  let ι := Fin J ⊕ Fin (K₀ + 1)
  let P : ι → Finset ℕ := Sum.elim
    (fun j => (Finset.Ioc (cut (j.1 + 1)) (cut j.1)).filter Nat.Prime)
    (fun k => if 5 ≤ k.1 ∧ Nat.Prime k.1 then {k.1} else ∅)
  let r : ι → ℕ := Sum.elim (fun j => 11 + j.1) (fun _ => 1)
  have hP_primes : ∀ i p, p ∈ P i → p ∈ primes5 Y := by
    intro i p hp
    rcases i with j | k
    · simp only [P, Sum.elim_inl, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hj0 : cut j.1 ≤ Y := by
        have hdec : ∀ a b : ℕ, a ≤ b → cut b ≤ cut a := fun a b hab => by
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact (hcut_anti _).trans ih
        exact (hdec 0 j.1 (Nat.zero_le _)).trans hcut0.le
      have hp5 : 5 ≤ p := by have := hcut_ge_K (j.1 + 1); omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hp.1.2.trans hj0⟩, hp.2⟩
    · simp only [P, Sum.elim_inr] at hp
      split_ifs at hp with hk
      · rw [Finset.mem_singleton] at hp; subst hp
        have hkY : k.1 ≤ Y := (by omega : k.1 ≤ K₀).trans hKY
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, hkY⟩, hk.2⟩
      · simp at hp
  have hDisj : Pairwise (fun i₁ i₂ => Disjoint (P i₁) (P i₂)) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases i₁ with j₁ | k₁ <;> rcases i₂ with j₂ | k₂
    · have hjne : j₁.1 ≠ j₂.1 := fun h => hne (by congr 1; exact Fin.ext h)
      simp only [P, Sum.elim_inl, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
      have hdec : ∀ a b : ℕ, a ≤ b → cut b ≤ cut a := fun a b hab => by
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact (hcut_anti _).trans ih
      rcases lt_or_gt_of_ne hjne with hlt | hlt
      · have := hdec (j₁.1 + 1) j₂.1 (by omega); omega
      · have := hdec (j₂.1 + 1) j₁.1 (by omega); omega
    · simp only [P, Sum.elim_inl, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
      split_ifs at hp2 with hk
      · rw [Finset.mem_singleton] at hp2; subst hp2
        have := hcut_ge_K (j₁.1 + 1); omega
      · simp at hp2
    · simp only [P, Sum.elim_inl, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
      split_ifs at hp1 with hk
      · rw [Finset.mem_singleton] at hp1; subst hp1
        have := hcut_ge_K (j₂.1 + 1); omega
      · simp at hp1
    · have hkne : k₁.1 ≠ k₂.1 := fun h => hne (by congr 1; exact Fin.ext h)
      simp only [P, Sum.elim_inr] at hp1 hp2
      split_ifs at hp1 <;> split_ifs at hp2 <;> simp_all
  have hcover : ∀ p ∈ primes5 Y, ∃ i, p ∈ P i := by
    intro p hp
    obtain ⟨hp_icc, hp_pr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp5, hpY⟩ := Finset.mem_Icc.mp hp_icc
    by_cases hpK : p ≤ K₀
    · refine ⟨Sum.inr ⟨p, by omega⟩, ?_⟩
      simp [P, hp5, hp_pr]
    · have hp_gt : cut J < p := by omega
      have hfind : ∀ n : ℕ, n ≤ J → cut n < p → ∃ j : ℕ, j < n ∧ cut (j + 1) < p ∧ p ≤ cut j := by
        intro n
        induction n with
        | zero => intro _ h; omega
        | succ n ih =>
          intro hn hcutn
          by_cases hn_p : p ≤ cut n
          · exact ⟨n, Nat.lt_succ_self _, hcutn, hn_p⟩
          · obtain ⟨j, hj1, hj2, hj3⟩ := ih (Nat.le_of_lt hn) (by omega)
            exact ⟨j, Nat.lt_succ_of_lt hj1, hj2, hj3⟩
      obtain ⟨j, hjJ, hjlo, hjhi⟩ := hfind J le_rfl hp_gt
      exact ⟨Sum.inl ⟨j, hjJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hjlo, hjhi⟩, hp_pr⟩⟩
  have hblock_sum : ∀ i, ∑ p ∈ P i, (1 : ℝ) / p ≤ 1 / 4 := by
    intro i
    rcases i with j | k
    · have hsub : P (Sum.inl j) ⊆ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime := by
        intro p hp
        simp only [P, Sum.elim_inl, Finset.mem_filter, Finset.mem_Ioc] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp.2⟩
      have hsum_le : ∑ p ∈ P (Sum.inl j), (1 : ℝ) / p ≤
          ∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime, 1 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      exact hsum_le.trans (hMK (cut (j.1 + 1)) (cut j.1) (hcut_ge_K _) (hcut_anti _) (hcut_step _))
    · simp only [P, Sum.elim_inr]
      split_ifs with hk
      · rw [Finset.sum_singleton]
        have hk5 : (5 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk.1
        rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith [hk5])
      · simp
  have htail : (∑ i : ι, if (P i).card ≤ 2 * r i then (0 : ℝ) else
      (1 / 2 : ℝ) ^ (2 * r i + 1) / ((2 * r i + 1).factorial : ℝ)) ≤ 1 / (10 : ℝ) ^ 22 := by
    rw [Fintype.sum_sum_type]
    have hright : (∑ k : Fin (K₀ + 1), if (P (Sum.inr k)).card ≤ 2 * r (Sum.inr k) then (0 : ℝ) else
        (1 / 2 : ℝ) ^ (2 * r (Sum.inr k) + 1) / ((2 * r (Sum.inr k) + 1).factorial : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hcard : (P (Sum.inr k)).card ≤ 2 * r (Sum.inr k) := by
        dsimp [P, r]; split_ifs <;> simp
      simp only [hcard, ↓reduceIte]
    have hleft : (∑ j : Fin J, if (P (Sum.inl j)).card ≤ 2 * r (Sum.inl j) then (0 : ℝ) else
        (1 / 2 : ℝ) ^ (2 * r (Sum.inl j) + 1) / ((2 * r (Sum.inl j) + 1).factorial : ℝ)) ≤
        1 / (10 : ℝ) ^ 22 := by
      calc ∑ j : Fin J, _
          ≤ ∑ j : Fin J, (1 / 2 : ℝ) ^ (2 * (11 + j.1) + 1) / ((2 * (11 + j.1) + 1).factorial : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · positivity
            · exact le_rfl
        _ ≤ ∑ j : Fin J, ((1 / 2 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 4 : ℝ) ^ j.1 :=
            Finset.sum_le_sum fun j _ => inv_factorial_23_le j.1
        _ = ((1 / 2 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * ∑ j : Fin J, (1 / 4 : ℝ) ^ j.1 := by
            rw [← Finset.mul_sum]
        _ = ((1 / 2 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by
            rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 4 : ℝ) ^ j)]
        _ ≤ ((1 / 2 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_quarter_geom_le J) (by positivity)
        _ ≤ 1 / (10 : ℝ) ^ 22 := by norm_num
    linarith
  let D_lim : ℕ := (∏ j : Fin J, if K₀ < cut j.1 then (cut j.1) ^ (2 * (11 + j.1)) else 1) *
      (∏ k ∈ Finset.Icc 5 K₀, k ^ 2)
  have hD_pos : 0 < D_lim := by
    refine Nat.mul_pos (Finset.prod_pos fun j _ => ?_)
      (Finset.prod_pos fun k hk => pow_pos (by have := (Finset.mem_Icc.mp hk).1; omega) _)
    split_ifs
    · exact pow_pos (lt_of_lt_of_le (by omega) (hcut_ge_K j.1)) _
    · exact Nat.one_pos
  have hprod_le : ∀ f : ι → Finset ℕ, (∀ i, f i ⊆ P i ∧ (f i).card ≤ 2 * r i) →
      ∏ i : ι, ∏ p ∈ f i, p ≤ D_lim := by
    intro f hf
    rw [Fintype.prod_sum_type]
    refine Nat.mul_le_mul ?_ ?_
    · refine Finset.prod_le_prod fun j _ => ?_
      have hsub := (hf (Sum.inl j)).1
      have hcard := (hf (Sum.inl j)).2
      by_cases hKj : K₀ < cut j.1
      · simp only [hKj, ↓reduceIte]
        have hle_cut : ∀ p ∈ f (Sum.inl j), p ≤ cut j.1 := fun p hp => by
          have hp' := hsub hp
          simp only [P, Sum.elim_inl, Finset.mem_filter, Finset.mem_Ioc] at hp'
          exact hp'.1.2
        calc ∏ p ∈ f (Sum.inl j), p ≤ ∏ _p ∈ f (Sum.inl j), cut j.1 := Finset.prod_le_prod hle_cut
          _ = (cut j.1) ^ (f (Sum.inl j)).card := by simp
          _ ≤ (cut j.1) ^ (2 * (11 + j.1)) :=
              Nat.pow_le_pow_right (lt_of_lt_of_le (by omega) (hcut_ge_K j.1)) hcard
      · simp only [hKj, ↓reduceIte]
        have hcut_eq : cut j.1 = K₀ := Nat.le_antisymm (not_lt.mp hKj) (hcut_ge_K j.1)
        have hP_empty : P (Sum.inl j) = ∅ := by
          ext p; simp only [P, Sum.elim_inl, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
          have := hcut_ge_K (j.1 + 1); omega
        have hf_empty : f (Sum.inl j) = ∅ := Finset.subset_empty.mp (hP_empty ▸ hsub)
        simp [hf_empty]
    · have hle_each : ∀ k : Fin (K₀ + 1), ∏ p ∈ f (Sum.inr k), p ≤ if 5 ≤ k.1 then k.1 ^ 2 else 1 := fun k => by
        have hsub := (hf (Sum.inr k)).1
        have hcard := (hf (Sum.inr k)).2
        by_cases hk : 5 ≤ k.1 ∧ Nat.Prime k.1
        · simp only [hk.1, ↓reduceIte]
          have hle_k : ∀ p ∈ f (Sum.inr k), p ≤ k.1 := fun p hp => by
            have hp' := hsub hp
            simp only [P, Sum.elim_inr, hk, and_self, ↓reduceIte, Finset.mem_singleton] at hp'
            omega
          calc ∏ p ∈ f (Sum.inr k), p ≤ ∏ _p ∈ f (Sum.inr k), k.1 := Finset.prod_le_prod hle_k
            _ = k.1 ^ (f (Sum.inr k)).card := by simp
            _ ≤ k.1 ^ 2 := Nat.pow_le_pow_right hk.2.pos (by simpa [r] using hcard)
        · have hP_empty : P (Sum.inr k) = ∅ := by simp [P, hk]
          have hf_empty : f (Sum.inr k) = ∅ := Finset.subset_empty.mp (hP_empty ▸ hsub)
          rw [hf_empty, Finset.prod_empty]
          split_ifs
          · exact Nat.one_le_pow _ _ (by omega)
          · exact le_rfl
      have hprod_fin : ∏ k : Fin (K₀ + 1), (if 5 ≤ k.1 then k.1 ^ 2 else 1) =
          ∏ k ∈ Finset.Icc 5 K₀, k ^ 2 := by
        rw [Fin.prod_univ_eq_prod_range (fun k => if 5 ≤ k then k ^ 2 else 1)]
        have hIcc : Finset.Icc 5 K₀ = (Finset.range (K₀ + 1)).filter (fun k => 5 ≤ k) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
        rw [hIcc, Finset.prod_filter]
      exact (Finset.prod_le_prod fun k _ => hle_each k).trans_eq hprod_fin
  have hD_le_rpow : (D_lim : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
    have hterm_le : ∀ j : Fin J,
        (if K₀ < cut j.1 then ((cut j.1 : ℝ) ^ (2 * (11 + j.1))) else (1 : ℝ)) ≤
          (Y : ℝ) ^ ((22 + 2 * (j.1 : ℝ)) * (4 / 5 : ℝ) ^ j.1) := fun j => by
      by_cases hKj : K₀ < cut j.1
      · simp only [hKj, ↓reduceIte]
        have hcut_rpow : (cut j.1 : ℝ) ≤ (Y : ℝ) ^ ((4 / 5 : ℝ) ^ j.1) := by
          by_cases hj0 : j.1 = 0
          · simp [cut, hj0]
          · have hce : cut j.1 = max K₀ (Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ j.1))) := by
              dsimp [cut]; simp only [hj0, ↓reduceIte]
            rw [hce] at hKj ⊢
            have hmax : max K₀ (Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ j.1))) =
                Nat.floor ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ j.1)) := by
              rw [max_eq_right_iff]; by_contra hlt; push Not at hlt
              rw [max_eq_left hlt.le] at hKj; exact lt_irrefl _ hKj
            rw [hmax]; exact Nat.floor_le (by positivity)
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hcut_rpow (2 * (11 + j.1))
        rw [← Real.rpow_natCast ((Y : ℝ) ^ _), ← Real.rpow_mul (by positivity)] at hpow
        exact hpow.trans_eq (by congr 1; push_cast; ring)
      · simp only [hKj, ↓reduceIte]
        exact Real.one_le_rpow hY1 (by positivity)
    have hprod_real : ∀ (s : Finset (Fin J)) (f g : Fin J → ℝ),
        (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
      intro s f g hf0 hfg
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih (fun j hj => hf0 j (Finset.mem_insert_of_mem hj)) (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
          (Finset.prod_nonneg fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
          (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
    have hprod_rpow : ((∏ j : Fin J, if K₀ < cut j.1 then (cut j.1) ^ (2 * (11 + j.1)) else 1 : ℕ) : ℝ) ≤
        (Y : ℝ) ^ (150 : ℝ) := by
      push_cast
      refine (hprod_real Finset.univ _ _ (fun j _ => by split_ifs <;> positivity) (fun j _ => hterm_le j)).trans ?_
      rw [← Real.rpow_sum_of_pos (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hY1 ?_
      rw [Fin.sum_univ_eq_sum_range (fun j => (22 + 2 * (j : ℝ)) * (4 / 5 : ℝ) ^ j)]
      exact sum_lin_fourfifth_le J
    have hY_150 : (Y : ℝ) ^ (150 : ℝ) ≤ (2 : ℝ) ^ (150 : ℕ) * (2 * (N : ℝ)) ^ (8250 / 1000000 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hY_ub (by norm_num : (0 : ℝ) ≤ 150)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h2N_pos.le,
        show (55 / 1000000 : ℝ) * 150 = 8250 / 1000000 by norm_num,
        show (2 : ℝ) ^ (150 : ℝ) = (2 : ℝ) ^ (150 : ℕ) by norm_cast] at h1
      exact h1
    have hD_cast : (D_lim : ℝ) =
        ((∏ j : Fin J, if K₀ < cut j.1 then (cut j.1) ^ (2 * (11 + j.1)) else 1 : ℕ) : ℝ) * K₀_fac := by
      dsimp [D_lim, K₀_fac]; push_cast; rfl
    rw [hD_cast]
    calc _ ≤ (Y : ℝ) ^ (150 : ℝ) * K₀_fac :=
          mul_le_mul_of_nonneg_right hprod_rpow hK₀_fac_pos.le
      _ ≤ (2 ^ 150 * (2 * (N : ℝ)) ^ (8250 / 1000000 : ℝ)) * K₀_fac :=
          mul_le_mul_of_nonneg_right hY_150 hK₀_fac_pos.le
      _ = (2 ^ 150 * K₀_fac) * (2 * (N : ℝ)) ^ (8250 / 1000000 : ℝ) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (8250 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hK_big.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))) (by positivity)
      _ = (2 * (N : ℝ)) ^ (9250 / 1000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hcard_le : (Fintype.card ι : ℝ) ≤ Real.log (2 * (N : ℝ)) + 2000 := by
    have hcard_eq : Fintype.card ι = J + (K₀ + 1) := by simp [ι]
    have hJ_le : (J : ℝ) ≤ Real.log ((Y : ℝ) + 2) / Real.log (5 / 4) + 3 := by
      have h1 : Real.log (Real.log ((Y : ℝ) + 2)) ≤ Real.log ((Y : ℝ) + 2) :=
        (Real.log_le_sub_one_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < Y + 2)))).trans (by linarith)
      have hceil : (Nat.ceil (Real.log (Real.log ((Y : ℝ) + 2)) / Real.log (5 / 4)) : ℝ) <
          Real.log (Real.log ((Y : ℝ) + 2)) / Real.log (5 / 4) + 1 := by
        refine Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ?_) hlog54.le)
        have : Real.exp 1 ≤ (Y : ℝ) + 2 := by
          have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          exact this.le.trans (by exact_mod_cast (by omega : 3 ≤ Y + 2))
        simpa using Real.log_le_log (Real.exp_pos 1) this
      have hdiv : Real.log (Real.log ((Y : ℝ) + 2)) / Real.log (5 / 4) ≤ Real.log ((Y : ℝ) + 2) / Real.log (5 / 4) :=
        div_le_div_of_nonneg_right h1 hlog54.le
      have hJ_cast : (J : ℝ) = (Nat.ceil (Real.log (Real.log ((Y : ℝ) + 2)) / Real.log (5 / 4)) : ℝ) + 2 := by
        dsimp [J]; push_cast; rfl
      linarith
    have hlogY : Real.log ((Y : ℝ) + 2) ≤ Real.log 4 + (55 / 1000000 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have hY2_le : (Y : ℝ) + 2 ≤ 4 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by
        have hxp : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      have hlog_mono := Real.log_le_log (by positivity) hY2_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow h2N_pos] at hlog_mono
      exact hlog_mono
    have hlog54_ge : (1 / 10 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at h; linarith
    have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have hdiv_le : Real.log ((Y : ℝ) + 2) / Real.log (5 / 4) ≤
        (Real.log 4 + (55 / 1000000 : ℝ) * Real.log (2 * (N : ℝ))) / (1 / 10 : ℝ) := by
      have hnum_nn : 0 ≤ Real.log 4 + (55 / 1000000 : ℝ) * Real.log (2 * (N : ℝ)) := by
        have hlog4_nn : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
        positivity
      exact (div_le_div_of_nonneg_right hlogY hlog54.le).trans
        (div_le_div_of_nonneg_left hnum_nn (by norm_num) hlog54_ge)
    have hlog2N_big : 2 * (K₀ : ℝ) + 200 ≤ Real.log (2 * (N : ℝ)) := by
      have hexp1 : Real.exp (2 * (K₀ : ℝ) + 200) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hN_exp)
      have hexp2 : Real.exp (2 * (K₀ : ℝ) + 200) ≤ 2 * (N : ℝ) := by linarith
      simpa using Real.log_le_log (Real.exp_pos _) hexp2
    have hlog4 : Real.log 4 ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : Real.exp 1 > 2 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      simpa using Real.log_le_log (by norm_num) this
    have hcard_cast : (Fintype.card ι : ℝ) = (J : ℝ) + (K₀ : ℝ) + 1 := by
      rw [hcard_eq]; push_cast; ring
    linarith
  refine ⟨⟨ι, inferInstance, inferInstance, P, r, D_lim, hD_pos, hP_primes, hDisj, hcover, hblock_sum,
    fun i => by rcases i with j | k; simp [r]; omega; simp [r], htail, hprod_le⟩, hD_le_rpow, hcard_le⟩

lemma modelNorm5_tight_eventually :
    ∀ᶠ N : ℕ in atTop,
      modelNorm5 (Y_mid N) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) ∧
      modelNorm5 (Y_cram N) ≤ 3 * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) ∧
      modelNorm5 (Z_cram N) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) ∧
      modelNorm5 (z_chen N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
  obtain ⟨K₀, hK₀100, hMK⟩ := DraftStage1.mertensSecond_K0_quarter
  let C_mod : ℝ := modelNorm5 K₀ * Real.exp 1 * (40000000 : ℝ) ^ 2
  have hC_pos : 0 < C_mod := mul_pos (mul_pos (modelNorm5_pos K₀) (Real.exp_pos 1)) (by norm_num)
  filter_upwards [Y_mid_eventually, midScale5_Z_Y_eventually,
      rpow_eventually_ge (K₀ : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000),
      rpow_eventually_ge C_mod (by norm_num : (0 : ℝ) < 1 / 20000000),
      rpow_eventually_ge (27000 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10000000),
      Filter.eventually_ge_atTop 20] with N
    ⟨hN2, hY3, hYY, _, hYC_ratio, _, hY_ub⟩ ⟨hZY_ratio, hzZ_ratio⟩ hK_rpow hC_rpow h27_rpow hN20
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hKY : K₀ ≤ Y_mid N := by
    have h1 : (K₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) :=
      hK_rpow.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    have h2 : (K₀ : ℝ) ≤ (Y_mid N : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hY1 : (1 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y_mid N)
  let m : ℕ := Nat.ceil (Real.log (Real.log ((Y_mid N : ℝ) + 2)) / Real.log (5 / 4)) + 2
  have hlog54 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hlogY2_ge1 : 1 ≤ Real.log ((Y_mid N : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (Y_mid N : ℝ) + 2 := by
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      exact this.le.trans (by exact_mod_cast (by omega : 3 ≤ Y_mid N + 2))
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  have hY_pow_K : (Y_mid N : ℝ) ≤ (K₀ : ℝ) ^ ((5 / 4 : ℝ) ^ m) := by
    have hm_ge : Real.log (Real.log ((Y_mid N : ℝ) + 2)) / Real.log (5 / 4) ≤ (m : ℝ) := by
      have hceil_le : (Nat.ceil (Real.log (Real.log ((Y_mid N : ℝ) + 2)) / Real.log (5 / 4)) : ℝ) ≤ (m : ℝ) := by
        dsimp [m]; push_cast; linarith
      exact (Nat.le_ceil _).trans hceil_le
    have hpow54 : Real.log ((Y_mid N : ℝ) + 2) ≤ (5 / 4 : ℝ) ^ m := by
      have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hlog54).mp hm_ge)
      rw [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
      exact hexp
    have hinv : Real.log (Y_mid N : ℝ) * (4 / 5 : ℝ) ^ m ≤ 1 := by
      have h45 : (4 / 5 : ℝ) ^ m = ((5 / 4 : ℝ) ^ m)⁻¹ := by rw [← inv_pow]; norm_num
      have hlog_le : Real.log (Y_mid N : ℝ) ≤ (5 / 4 : ℝ) ^ m :=
        (Real.log_le_log (by positivity) (by linarith)).trans hpow54
      rw [h45, mul_comm, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hY_le_K : (Y_mid N : ℝ) ^ ((4 / 5 : ℝ) ^ m) ≤ (K₀ : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      have hexp1 : Real.exp (Real.log (Y_mid N : ℝ) * (4 / 5 : ℝ) ^ m) ≤ Real.exp 1 := Real.exp_le_exp.mpr hinv
      have hK_ge3 : (3 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ K₀)
      linarith [hexp1, Real.exp_one_lt_d9]
    have h54_nn : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ m := by positivity
    have hr := Real.rpow_le_rpow (by positivity) hY_le_K h54_nn
    rw [← Real.rpow_mul (by positivity)] at hr
    have heq : (4 / 5 : ℝ) ^ m * (5 / 4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rwa [heq, Real.rpow_one] at hr
  have hm_ratio := midScale5_ratio_le_of_rpow K₀ m hK₀100 le_rfl hKY hMK hY_pow_K
  have hm_le : (m : ℝ) ≤ 5 * Real.log (Real.log ((Y_mid N : ℝ) + 2)) + 3 := by
    have hlog54_ge : (1 / 5 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at h; linarith
    have hceil : (Nat.ceil (Real.log (Real.log ((Y_mid N : ℝ) + 2)) / Real.log (5 / 4)) : ℝ) <
        Real.log (Real.log ((Y_mid N : ℝ) + 2)) / Real.log (5 / 4) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hlogY2_ge1) hlog54.le)
    have hdiv : Real.log (Real.log ((Y_mid N : ℝ) + 2)) / Real.log (5 / 4) ≤
        5 * Real.log (Real.log ((Y_mid N : ℝ) + 2)) := by
      have hll_nn : 0 ≤ Real.log (Real.log ((Y_mid N : ℝ) + 2)) := Real.log_nonneg hlogY2_ge1
      exact (div_le_div_of_nonneg_left hll_nn (by norm_num) hlog54_ge).trans_eq (by ring)
    have hm_cast : (m : ℝ) = (Nat.ceil (Real.log (Real.log ((Y_mid N : ℝ) + 2)) / Real.log (5 / 4)) : ℝ) + 2 := by
      dsimp [m]; push_cast; rfl
    linarith
  have hY2_le_2N : (Y_mid N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    have hpow : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hsqrt : 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) + 2 ≤ 2 * (N : ℝ) := by
      have h40 : (40 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 40 ≤ 2 * N)
      have hsq : 4 * (2 * (N : ℝ)) ≤ (2 * (N : ℝ) - 2) ^ 2 := by nlinarith
      have hsr : 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) - 2 := by
        rw [← Real.sqrt_eq_rpow]
        nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 2 * (N : ℝ)),
          Real.sqrt_nonneg (2 * (N : ℝ))]
      linarith
    linarith
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hexp_bound : Real.exp ((102 / 100 : ℝ) * ((m : ℝ) / 4)) ≤ Real.exp 1 * (Real.log (2 * (N : ℝ))) ^ 2 := by
    have hll_le : Real.log (Real.log ((Y_mid N : ℝ) + 2)) ≤ Real.log (Real.log (2 * (N : ℝ))) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by positivity) hY2_le_2N)
    have hll_nn : 0 ≤ Real.log (Real.log ((Y_mid N : ℝ) + 2)) := Real.log_nonneg hlogY2_ge1
    have harg : (102 / 100 : ℝ) * ((m : ℝ) / 4) ≤ 1 + 2 * Real.log (Real.log (2 * (N : ℝ))) := by
      nlinarith
    calc Real.exp ((102 / 100 : ℝ) * ((m : ℝ) / 4))
        ≤ Real.exp (1 + 2 * Real.log (Real.log (2 * (N : ℝ)))) := Real.exp_le_exp.mpr harg
      _ = Real.exp 1 * Real.exp ((2 : ℕ) * Real.log (Real.log (2 * (N : ℝ)))) := by
          rw [Real.exp_add]; push_cast; rfl
      _ = Real.exp 1 * (Real.log (2 * (N : ℝ))) ^ 2 := by
          rw [Real.exp_nat_mul, Real.exp_log hlog2N_pos]
  have hlog_rpow : Real.log (2 * (N : ℝ)) ≤ 40000000 * (2 * (N : ℝ)) ^ (1 / 40000000 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 * (N : ℝ)) ^ (1 / 40000000 : ℝ))
    rw [Real.log_rpow h2N_pos] at h1
    linarith
  have hlog_sq : (Real.log (2 * (N : ℝ))) ^ 2 ≤ (40000000 : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (1 / 20000000 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog2N_pos.le hlog_rpow 2
    rw [mul_pow, sq ((2 * (N : ℝ)) ^ (1 / 40000000 : ℝ)), ← Real.rpow_add h2N_pos] at h1
    exact h1.trans_eq (by congr 2; norm_num)
  have hmod_mid : modelNorm5 (Y_mid N) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by
    have hm_pos := modelNorm5_pos K₀
    have h1 : modelNorm5 (Y_mid N) ≤ modelNorm5 K₀ * Real.exp ((102 / 100 : ℝ) * ((m : ℝ) / 4)) :=
      ((div_le_iff₀ hm_pos).mp hm_ratio).trans_eq (mul_comm _ _)
    have hC1 : C_mod ≤ (2 * (N : ℝ)) ^ (1 / 20000000 : ℝ) :=
      hC_rpow.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    calc modelNorm5 (Y_mid N)
        ≤ modelNorm5 K₀ * (Real.exp 1 * (Real.log (2 * (N : ℝ))) ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left hexp_bound hm_pos.le)
      _ ≤ modelNorm5 K₀ * (Real.exp 1 * ((40000000 : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (1 / 20000000 : ℝ))) := by gcongr
      _ = C_mod * (2 * (N : ℝ)) ^ (1 / 20000000 : ℝ) := by dsimp [C_mod]; ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 20000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 20000000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hmod_Ycram : modelNorm5 (Y_cram N) ≤ 3 * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by
    have h1 := (div_le_iff₀ (modelNorm5_pos (Y_mid N))).mp hYC_ratio
    exact h1.trans (mul_le_mul_of_nonneg_left hmod_mid (by norm_num))
  have hmod_Zcram_180 : modelNorm5 (Z_cram N) ≤ 180 * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by
    have h1 := (div_le_iff₀ (modelNorm5_pos (Y_cram N))).mp hZY_ratio
    exact h1.trans ((mul_le_mul_of_nonneg_left hmod_Ycram (by norm_num)).trans_eq (by ring))
  have h27 : (27000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) :=
    h27_rpow.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have hmod_Zcram : modelNorm5 (Z_cram N) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
    calc modelNorm5 (Z_cram N) ≤ 180 * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := hmod_Zcram_180
      _ ≤ 27000 * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by gcongr; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hmod_z : modelNorm5 (z_chen N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
    have h1 := (div_le_iff₀ (modelNorm5_pos (Z_cram N))).mp hzZ_ratio
    calc modelNorm5 (z_chen N - 1) ≤ 150 * modelNorm5 (Z_cram N) := h1
      _ ≤ 150 * (180 * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) := by gcongr
      _ = 27000 * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  exact ⟨hmod_mid, hmod_Ycram, hmod_Zcram, hmod_z⟩

private lemma cramer_frozen_h_L2_tight (N c₂ : ℕ) (hN1 : (1 : ℝ) ≤ N) (K : ℝ) (hK : 0 ≤ K) (h : ℕ → ℝ)
    (hh : ∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b)
    (hmodZ : modelNorm5 (Z_cram N) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) :
    ∑ b ∈ winI N, h b ^ 2 ≤ ((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (1 + 8 / 10000000 : ℝ) := by
  let Z := Z_cram N
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hb_bd : ∀ b ∈ winI N, h b ^ 2 ≤ ((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) := by
    intro b hb
    have hhb := hh b hb
    have hpm : pairModel N c₂ b ≤ 3 * (modelNorm5 Z) ^ 2 := by
      unfold pairModel
      split_ifs
      · have h1 := (cramer5_bounds Z b).2
        have h2 := (cramer5_bounds Z (b + 2)).1
        have h3 := (cramer5_bounds Z (b + 2)).2
        nlinarith [mul_le_mul h1 h3 h2 (modelNorm5_pos Z).le, sq (modelNorm5 Z)]
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
    have hpm_nn : 0 ≤ pairModel N c₂ b := by
      unfold pairModel; split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds Z b).1) (cramer5_bounds Z (b + 2)).1
      · exact le_rfl
    have hz2 : (modelNorm5 Z) ^ 2 ≤ (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (modelNorm5_pos Z).le hmodZ 2
      rw [sq ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)), ← Real.rpow_add h2N_pos] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have hble : h b ≤ ((K + 1) * 3) * (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) := by
      calc h b ≤ K * pairModel N c₂ b := hhb.2
        _ ≤ (K + 1) * (3 * (modelNorm5 Z) ^ 2) := mul_le_mul (by linarith) hpm hpm_nn (by linarith)
        _ ≤ (K + 1) * (3 * (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ)) := by gcongr
        _ = ((K + 1) * 3) * (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) := by ring
    have hsq := pow_le_pow_left₀ hhb.1 hble 2
    rw [mul_pow, sq ((2 * (N : ℝ)) ^ (4 / 10000000 : ℝ)), ← Real.rpow_add h2N_pos] at hsq
    exact hsq.trans_eq (by congr 2; norm_num)
  have hcard : ((winI N).card : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))).trans
      (by rw [Nat.card_Ioc, tsub_zero])
  calc ∑ b ∈ winI N, h b ^ 2
      ≤ ∑ _b ∈ winI N, ((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) :=
        Finset.sum_le_sum fun b hb => hb_bd b hb
    _ = ((winI N).card : ℝ) * (((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ)) * (((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) := by
        gcongr
    _ = ((K + 1) * 3) ^ 2 * ((2 * (N : ℝ)) ^ (1 : ℝ) * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = ((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (1 + 8 / 10000000 : ℝ) := by
        rw [← Real.rpow_add h2N_pos]

private lemma fourier_term2_core_mid (N D Z Y k₁ k₂ win : ℕ)
    (hk₁ : k₁ ≤ 77) (hk₂ : k₂ ≤ 77) (hD_pos : 0 < D)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (hD_lim : (D : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ))
    (hZ_le : (Z : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ))
    (hZ_16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ))
    (hY_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y : ℝ) + 1)
    (hmodY : modelNorm5 Y ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ))
    (hlog4' : (4 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ)) :
    modelNorm5 Y ^ 2 * (((2 * N - win : ℕ) : ℝ) *
      ((1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
        (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2 / ((Y : ℝ) + 1))) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have h1Z_ge1 : (1 : ℝ) ≤ ((max 1 Z : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 Z
  have hlog_D : 1 + Real.log (D : ℝ) ≤ 1 + Real.log (2 * (N : ℝ)) := by
    have hD_le_2N : (D : ℝ) ≤ 2 * (N : ℝ) := hD_lim.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num) |>.trans_eq (Real.rpow_one _))
    linarith [Real.log_le_log (by exact_mod_cast hD_pos) hD_le_2N]
  have hlog_D_nn : 0 ≤ 1 + Real.log (D : ℝ) := by
    have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    linarith [Real.log_nonneg this]
  have hZ_le_2N : ((max 1 Z : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have hZ_r : (Z : ℝ) ≤ 2 * (N : ℝ) := by
      have hx : 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [hZ_16]) (by positivity)
      have hsq : ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ 2 ≤ 2 * (N : ℝ) := by
        rw [sq, ← Real.rpow_add h2N_pos]
        exact (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
      linarith
    push_cast; exact max_le h2N1 hZ_r
  have hlog_Z : 1 + Real.log ((max 1 Z : ℕ) : ℝ) ≤ 1 + Real.log (2 * (N : ℝ)) := by
    linarith [Real.log_le_log (by positivity) hZ_le_2N]
  have hlog_pow : ∀ k : ℕ, k ≤ 77 →
      1 + Real.log ((max 1 Z ^ k : ℕ) : ℝ) ≤ 77 * (1 + Real.log (2 * (N : ℝ))) := fun k hk => by
    have hlg : Real.log ((max 1 Z : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) hZ_le_2N
    have hlog_nn : 0 ≤ Real.log ((max 1 Z : ℕ) : ℝ) := Real.log_nonneg h1Z_ge1
    have hk_r : (k : ℝ) ≤ 77 := by exact_mod_cast hk
    have hpow_cast : ((max 1 Z ^ k : ℕ) : ℝ) = ((max 1 Z : ℕ) : ℝ) ^ k := by push_cast; rfl
    rw [hpow_cast, Real.log_pow]
    calc 1 + (k : ℝ) * Real.log ((max 1 Z : ℕ) : ℝ) ≤ 77 + 77 * Real.log ((max 1 Z : ℕ) : ℝ) := by nlinarith
      _ = 77 * (1 + Real.log ((max 1 Z : ℕ) : ℝ)) := by ring
      _ ≤ 77 * (1 + Real.log (2 * (N : ℝ))) := by gcongr
  have hlog4_bd : (1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
      (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2 ≤
      (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    have hlog1 := hlog_pow k₁ hk₁
    have hlog2 := hlog_pow k₂ hk₂
    have hlogN_nn : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by linarith [Real.log_nonneg h2N1]
    have h1 := pow_le_pow_left₀ hlog_D_nn hlog_D 2
    have h2 : (1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
        (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2 ≤
        (2 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4 := by
      have ha : 0 ≤ 1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((max 1 Z ^ k₁ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
        linarith [Real.log_nonneg this]
      have hb : 0 ≤ 1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((max 1 Z ^ k₂ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
        linarith [Real.log_nonneg this]
      calc (1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
            (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2
          ≤ (1 + Real.log (2 * (N : ℝ))) ^ 2 * (77 * (1 + Real.log (2 * (N : ℝ)))) *
            (77 * (1 + Real.log (2 * (N : ℝ)))) * 2 := by gcongr
        _ = (2 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4 := by ring
    linarith
  have hY_pos : (0 : ℝ) < (Y : ℝ) + 1 := by linarith [Real.rpow_pos_of_pos h2N_pos (55 / 1000000 : ℝ)]
  have hinv_Y : ((Y : ℝ) + 1)⁻¹ ≤ 2 * (2 * (N : ℝ)) ^ (-(55 / 1000000 : ℝ)) := by
    rw [Real.rpow_neg h2N_pos.le]
    calc ((Y : ℝ) + 1)⁻¹ ≤ ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) hY_ge
      _ = 2 * ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))⁻¹ := by ring
  have hmod2 : modelNorm5 Y ^ 2 ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
    have h1 := pow_le_pow_left₀ (modelNorm5_pos Y).le hmodY 2
    rw [sq ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)), ← Real.rpow_add h2N_pos] at h1
    exact h1.trans_eq (by congr 1; norm_num)
  have hwin : ((2 * N - win : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sub_le (2 * N) win
  calc modelNorm5 Y ^ 2 * (((2 * N - win : ℕ) : ℝ) *
        ((1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((max 1 Z ^ k₁ : ℕ) : ℝ)) *
          (1 + Real.log ((max 1 Z ^ k₂ : ℕ) : ℝ)) * 2 / ((Y : ℝ) + 1)))
      ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * ((2 * (N : ℝ)) *
        ((1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (-(55 / 1000000 : ℝ))))) := by
          rw [div_eq_mul_inv]
          gcongr
    _ = (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) *
        ((2 * (N : ℝ)) ^ (1 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) *
          (2 * (N : ℝ)) ^ (-(55 / 1000000 : ℝ))))) := by
          rw [Real.rpow_one]; ring
    _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ ((2 / 10000000 : ℝ) + (1 + (1 / 1000000 + -(55 / 1000000)))) := by
          rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]
    _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)

lemma presieved_middle_fourier_bound_mid :
    ∀ᶠ N : ℕ in atTop, ∀ (bb : BlockBrun5 (Y_mid N)), (bb.D_lim : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) →
      ∀ {k₁ k₂ c : ℕ}, k₁ ≤ 77 → k₂ ≤ 77 →
        ∀ θ : ℝ, ‖realFourier (winI N)
          (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) k₁ k₂ c) θ‖ ≤
            (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by
  let C₁ : ℝ := 2 * (18 * (2 : ℝ) ^ 154) ^ 2 * (2 : ℝ) ^ 154
  let C₂ : ℝ := 128 * (77 : ℝ) ^ 2 * (20000000 : ℝ) ^ 4
  have hev_t1 : ∀ᶠ N : ℕ in atTop, C₁ * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by
    have hdiff : (0 : ℝ) < (1 - 53 / 1000000 : ℝ) - 985 / 1000 := by norm_num
    filter_upwards [Filter.eventually_ge_atTop 1, rpow_eventually_ge (2 * C₁) hdiff] with N hN1 hp
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have h1 : 2 * C₁ ≤ (2 * (N : ℝ)) ^ ((1 - 53 / 1000000 : ℝ) - 985 / 1000) :=
      hp.trans (Real.rpow_le_rpow (by positivity) (by linarith) hdiff.le)
    calc C₁ * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ)
        = (1 / 2 : ℝ) * ((2 * C₁) * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ ((1 - 53 / 1000000 : ℝ) - 985 / 1000) * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 2; ring
  have hev_log4 : ∀ᶠ N : ℕ in atTop,
      (4 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤
        (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2,
        rpow_eventually_ge C₂ (by norm_num : (0 : ℝ) < 1 / 5000000)] with N hN2 hC2
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have h1_le : 1 + Real.log (2 * (N : ℝ)) ≤ 2 * 20000000 * (2 * (N : ℝ)) ^ (1 / 5000000 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 * (N : ℝ)) ^ (1 / 5000000 : ℝ))
      rw [Real.log_rpow h2N_pos] at h1
      have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 5000000 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)
      linarith
    have hnn : 0 ≤ 1 + Real.log (2 * (N : ℝ)) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * N)]
    have h4 : (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤
        (16 * (20000000 : ℝ) ^ 4) * (2 * (N : ℝ)) ^ (4 / 5000000 : ℝ) := by
      have hp := pow_le_pow_left₀ hnn h1_le 4
      have hr4 : ((2 * (N : ℝ)) ^ (1 / 5000000 : ℝ)) ^ 4 = (2 * (N : ℝ)) ^ (4 / 5000000 : ℝ) := by
        rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
      calc (1 + Real.log (2 * (N : ℝ))) ^ 4 ≤ (2 * 20000000 * (2 * (N : ℝ)) ^ (1 / 5000000 : ℝ)) ^ 4 := hp
        _ = (16 * (20000000 : ℝ) ^ 4) * ((2 * (N : ℝ)) ^ (1 / 5000000 : ℝ)) ^ 4 := by ring
        _ = (16 * (20000000 : ℝ) ^ 4) * (2 * (N : ℝ)) ^ (4 / 5000000 : ℝ) := by rw [hr4]
    have hC2' : C₂ ≤ (2 * (N : ℝ)) ^ (1 / 5000000 : ℝ) :=
      hC2.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
    calc (4 * (77 : ℝ) ^ 2) * (1 + Real.log (2 * (N : ℝ))) ^ 4
        ≤ (4 * (77 : ℝ) ^ 2) * ((16 * (20000000 : ℝ) ^ 4) * (2 * (N : ℝ)) ^ (4 / 5000000 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * (C₂ * (2 * (N : ℝ)) ^ (4 / 5000000 : ℝ)) := by dsimp [C₂]; ring
      _ ≤ (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 5000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 5000000 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
  filter_upwards [Y_mid_eventually, modelNorm5_tight_eventually, hev_t1, hev_log4,
      rpow_eventually_ge 16 (by norm_num : (0 : ℝ) < 20 / 10000)] with
    N ⟨hN2, hY3, _, _, _, hY_ge, _⟩ ⟨hmodY, _, _, _⟩ ht1 hlog4' hZ_16
  intro bb hD_lim k₁ k₂ c hk₁ hk₂ θ
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hZ16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) :=
    hZ_16.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have hZ_le : (Y_cram N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by
    have h1 : (Y_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    linarith
  have hps := presieved_middle_finite hY3 bb.toPreSieveSpec rfl rfl
    (Z := Y_cram N) (k₁ := k₁) (k₂ := k₂) (c := c) (l := winLo N) (u := 2 * N) θ
  dsimp only at hps
  let ps := bb.toPreSieveSpec
  let D := ps.D_lim
  let B₁ := max 1 (Y_cram N) ^ k₁
  let B₂ := max 1 (Y_cram N) ^ k₂
  have hsupp_card : ((ps.supp true).card : ℝ) ≤ (D : ℝ) := by
    have hsub : ps.supp true ⊆ Finset.Icc 1 D := fun d hd => by
      have hp := ps.supp_props true d hd
      exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
  have hD_le : (D : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
    dsimp [D, ps, BlockBrun5.toPreSieveSpec]; exact hD_lim
  have hsupp_le : ((ps.supp true).card : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := hsupp_card.trans hD_le
  have hm_card : ∀ k : ℕ, k ≤ 77 →
      ((max 1 (Y_cram N) ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (77 : ℕ) * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ) := fun k hk => by
    have hbase : ((max 1 (Y_cram N) : ℕ) : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by linarith
      push_cast; exact max_le h1 hZ_le
    have h1max : ((max 1 (Y_cram N) ^ k : ℕ) : ℝ) = ((max 1 (Y_cram N) : ℕ) : ℝ) ^ k := by push_cast; rfl
    have hpow : ((max 1 (Y_cram N) ^ k : ℕ) : ℝ) ≤ (2 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ k := by
      rw [h1max]; exact pow_le_pow_left₀ (by positivity) hbase k
    have h1 := hpow.trans (pow_le_pow_right₀ (by linarith [Real.one_le_rpow h2N1 (by norm_num : (0 : ℝ) ≤ 20 / 10000)]) hk)
    rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le,
      show (20 / 10000 : ℝ) * ((77 : ℕ) : ℝ) = 154 / 1000 by norm_num] at h1
    exact h1
  have hB1 : (B₁ : ℝ) ≤ (2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ) := hm_card k₁ hk₁
  have hB2 : (B₂ : ℝ) ≤ (2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ) := hm_card k₂ hk₂
  have hm12 : ((midSupport5 (Y_mid N) (Y_cram N) k₁).card : ℝ) *
      ((midSupport5 (Y_mid N) (Y_cram N) k₂).card : ℝ) ≤
      (2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ) := by
    have ha : ((midSupport5 (Y_mid N) (Y_cram N) k₁).card : ℝ) ≤ (B₁ : ℝ) :=
      by exact_mod_cast midSupport5_card_le (Y_mid N) (Y_cram N) k₁
    have hb : ((midSupport5 (Y_mid N) (Y_cram N) k₂).card : ℝ) ≤ (B₂ : ℝ) :=
      by exact_mod_cast midSupport5_card_le (Y_mid N) (Y_cram N) k₂
    calc ((midSupport5 (Y_mid N) (Y_cram N) k₁).card : ℝ) *
          ((midSupport5 (Y_mid N) (Y_cram N) k₂).card : ℝ)
        ≤ (B₁ : ℝ) * (B₂ : ℝ) := by gcongr
      _ ≤ ((2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ)) *
          ((2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ 154 * ((2 * (N : ℝ)) ^ (154 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ)) := by ring
      _ = (2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
  have hH_le : ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ≤
      (18 * (2 : ℝ) ^ 154) * (2 * (N : ℝ)) ^ (328 / 1000 : ℝ) := by
    push_cast
    calc 18 * (D : ℝ) * (D : ℝ) * (B₁ : ℝ) * (B₂ : ℝ)
        ≤ 18 * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) *
          ((2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ)) *
          ((2 : ℝ) ^ 77 * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ)) := by gcongr
      _ = (18 * (2 : ℝ) ^ 154) *
          ((2 * (N : ℝ)) ^ (1 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) *
            ((2 * (N : ℝ)) ^ (154 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (154 / 1000 : ℝ))) := by ring
      _ = (18 * (2 : ℝ) ^ 154) * (2 * (N : ℝ)) ^ (328 / 1000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]; congr 2; norm_num
  have hterm1 : modelNorm5 (Y_mid N) ^ 2 *
      (2 * ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 *
        ((ps.supp true).card : ℝ) * ((ps.supp true).card : ℝ) *
        ((midSupport5 (Y_mid N) (Y_cram N) k₁).card : ℝ) *
        ((midSupport5 (Y_mid N) (Y_cram N) k₂).card : ℝ)) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by
    have hmod2 : modelNorm5 (Y_mid N) ^ 2 ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (modelNorm5_pos (Y_mid N)).le hmodY 2
      rw [sq ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)), ← Real.rpow_add h2N_pos] at h1
      exact h1.trans_eq (by congr 1; norm_num)
    have hH2 : ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 ≤
        (18 * (2 : ℝ) ^ 154) ^ 2 * (2 * (N : ℝ)) ^ (656 / 1000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hH_le 2
      rw [mul_pow, sq ((2 * (N : ℝ)) ^ (328 / 1000 : ℝ)), ← Real.rpow_add h2N_pos] at h1
      exact h1.trans_eq (by congr 2; norm_num)
    calc modelNorm5 (Y_mid N) ^ 2 *
          (2 * ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 *
            ((ps.supp true).card : ℝ) * ((ps.supp true).card : ℝ) *
            ((midSupport5 (Y_mid N) (Y_cram N) k₁).card : ℝ) *
            ((midSupport5 (Y_mid N) (Y_cram N) k₂).card : ℝ))
        = modelNorm5 (Y_mid N) ^ 2 *
            (2 * ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 *
              (((ps.supp true).card : ℝ) * ((ps.supp true).card : ℝ)) *
              (((midSupport5 (Y_mid N) (Y_cram N) k₁).card : ℝ) *
                ((midSupport5 (Y_mid N) (Y_cram N) k₂).card : ℝ))) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) *
            (2 * ((18 * (2 : ℝ) ^ 154) ^ 2 * (2 * (N : ℝ)) ^ (656 / 1000 : ℝ)) *
              ((2 * (N : ℝ)) ^ (1 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ)) *
              ((2 : ℝ) ^ 154 * (2 * (N : ℝ)) ^ (308 / 1000 : ℝ))) := by gcongr
      _ = C₁ * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (656 / 1000 : ℝ) *
            ((2 * (N : ℝ)) ^ (1 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ)) *
            (2 * (N : ℝ)) ^ (308 / 1000 : ℝ)) := by dsimp [C₁]; ring
      _ = C₁ * (2 * (N : ℝ)) ^ (2 / 10000000 + 656 / 1000 + (1 / 100 + 1 / 100) + 308 / 1000 : ℝ) := by
            rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]
      _ ≤ C₁ * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := ht1
  have hterm2 : modelNorm5 (Y_mid N) ^ 2 * (((2 * N - winLo N : ℕ) : ℝ) *
      ((1 + Real.log (D : ℝ)) ^ 2 * (1 + Real.log ((B₁ : ℕ) : ℝ)) *
        (1 + Real.log ((B₂ : ℕ) : ℝ)) * 2 / ((Y_mid N : ℝ) + 1))) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) :=
    fourier_term2_core_mid N D (Y_cram N) (Y_mid N) k₁ k₂ (winLo N) hk₁ hk₂
      bb.D_lim_pos h2N1 hD_le hZ_le hZ16 hY_ge hmodY hlog4'
  have hcomb : modelNorm5 (Y_mid N) ^ 2 * (2 * ((18 * D * D * B₁ * B₂ : ℕ) : ℝ) ^ 2 *
        ((ps.supp true).card : ℝ) * ((ps.supp true).card : ℝ) *
        ((midSupport5 (Y_mid N) (Y_cram N) k₁).card : ℝ) *
        ((midSupport5 (Y_mid N) (Y_cram N) k₂).card : ℝ) +
      ((2 * N - winLo N : ℕ) : ℝ) * ((1 + Real.log (D : ℝ)) ^ 2 *
        (1 + Real.log ((B₁ : ℕ) : ℝ)) * (1 + Real.log ((B₂ : ℕ) : ℝ)) * 2 / ((Y_mid N : ℝ) + 1))) ≤
      (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by
    rw [mul_add]; linarith [hterm1, hterm2]
  exact hps.trans (le_of_eq_of_le (by ring) hcomb)

lemma markov_bessel_card_gen (N : ℕ) (hN_pos : (0 : ℝ) < N)
    (K C_t C_h B_exp : ℝ) (hCt : 0 < C_t) (_hCh : 0 ≤ C_h) (hK1 : 0 < K + 1) (hB0 : 0 ≤ B_exp)
    (f h : ℕ → ℝ)
    (hf : ∀ θ : ℝ, ‖realFourier (winI N) f θ‖ ≤ (2 * (N : ℝ)) ^ (1 - B_exp))
    (hL2 : ∑ b ∈ winI N, h b ^ 2 ≤ ((K + 1) * C_h) ^ 2 * (2 * (N : ℝ)) ^ (1 + 8 / 10000000 : ℝ)) :
    let t : ℝ := ((K + 1) * (N : ℝ) ^ (1 - 1 / 1000000 : ℝ)) / C_t
    (((Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N f h m|)).card : ℝ) ≤
      (C_t * C_h) ^ 2 * 2 ^ 4 * (N : ℝ) ^ (1 + 2 / 1000000 + 8 / 10000000 - 2 * B_exp) := by
  intro t
  have ht_pos : 0 < t := div_pos (mul_pos hK1 (Real.rpow_pos_of_pos hN_pos _)) hCt
  set Ef := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N f h m|)
  have hbes := bessel_boxConv (Finset.Ioc N (2 * N)) Finset.Subset.rfl f h
    (by positivity : 0 ≤ (2 * (N : ℝ)) ^ (1 - B_exp)) hf
  have hEf_sq : (Ef.card : ℝ) * t ^ 2 ≤ ∑ m ∈ Finset.Ioc N (2 * N), boxConv N f h m ^ 2 := by
    calc (Ef.card : ℝ) * t ^ 2 = ∑ _m ∈ Ef, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Ef, boxConv N f h m ^ 2 := Finset.sum_le_sum fun m hm => by
          have := (Finset.mem_filter.mp hm).2
          simpa [sq_abs] using pow_le_pow_left₀ ht_pos.le this 2
      _ ≤ ∑ m ∈ Finset.Ioc N (2 * N), boxConv N f h m ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hrhs : ((2 * (N : ℝ)) ^ (1 - B_exp)) ^ 2 * ∑ b ∈ winI N, h b ^ 2 ≤
      ((K + 1) * C_h) ^ 2 * 2 ^ 4 * (N : ℝ) ^ (3 + 8 / 10000000 - 2 * B_exp) := by
    have h1 : ((2 * (N : ℝ)) ^ (1 - B_exp)) ^ 2 = (2 * (N : ℝ)) ^ (2 - 2 * B_exp) := by
      rw [sq, ← Real.rpow_add (by positivity)]; congr 1; ring
    have h2 : (2 * (N : ℝ)) ^ (2 - 2 * B_exp) * (2 * (N : ℝ)) ^ (1 + 8 / 10000000 : ℝ) =
        (2 * (N : ℝ)) ^ (3 + 8 / 10000000 - 2 * B_exp) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have h2N : (2 * (N : ℝ)) ^ (3 + 8 / 10000000 - 2 * B_exp) ≤
        2 ^ 4 * (N : ℝ) ^ (3 + 8 / 10000000 - 2 * B_exp) := by
      rw [Real.mul_rpow (by norm_num) hN_pos.le]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : 3 + 8 / 10000000 - 2 * B_exp ≤ (4 : ℝ))).trans_eq
        (by rw [← Real.rpow_natCast 2 4]; norm_num)
    calc ((2 * (N : ℝ)) ^ (1 - B_exp)) ^ 2 * ∑ b ∈ winI N, h b ^ 2
        ≤ (2 * (N : ℝ)) ^ (2 - 2 * B_exp) * (((K + 1) * C_h) ^ 2 * (2 * (N : ℝ)) ^ (1 + 8 / 10000000 : ℝ)) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = ((K + 1) * C_h) ^ 2 * ((2 * (N : ℝ)) ^ (2 - 2 * B_exp) * (2 * (N : ℝ)) ^ (1 + 8 / 10000000 : ℝ)) := by ring
      _ = ((K + 1) * C_h) ^ 2 * (2 * (N : ℝ)) ^ (3 + 8 / 10000000 - 2 * B_exp) := by rw [h2]
      _ ≤ ((K + 1) * C_h) ^ 2 * (2 ^ 4 * (N : ℝ) ^ (3 + 8 / 10000000 - 2 * B_exp)) := by gcongr
      _ = ((K + 1) * C_h) ^ 2 * 2 ^ 4 * (N : ℝ) ^ (3 + 8 / 10000000 - 2 * B_exp) := by ring
  have hEf_mul : (Ef.card : ℝ) * t ^ 2 ≤
      ((K + 1) * C_h) ^ 2 * 2 ^ 4 * (N : ℝ) ^ (3 + 8 / 10000000 - 2 * B_exp) :=
    hEf_sq.trans (hbes.trans hrhs)
  have ht_sq : t ^ 2 = ((K + 1) ^ 2 * (N : ℝ) ^ (2 - 2 / 1000000 : ℝ)) / C_t ^ 2 := by
    dsimp [t]; rw [div_pow, mul_pow, sq ((N : ℝ) ^ (1 - 1 / 1000000 : ℝ)), ← Real.rpow_add hN_pos]
    congr 2; ring
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hdiv := (le_div_iff₀ ht_sq_pos).mpr hEf_mul
  have hN_exp : (N : ℝ) ^ (3 + 8 / 10000000 - 2 * B_exp) / (N : ℝ) ^ (2 - 2 / 1000000 : ℝ) =
      (N : ℝ) ^ (1 + 2 / 1000000 + 8 / 10000000 - 2 * B_exp) := by
    rw [← Real.rpow_sub hN_pos]; congr 1; ring
  refine hdiv.trans_eq ?_
  rw [ht_sq, div_div_eq_mul_div, div_eq_mul_inv, mul_inv]
  have hK1_ne : (K + 1) ^ 2 ≠ 0 := (pow_pos hK1 2).ne'
  calc (((K + 1) * C_h) ^ 2 * 2 ^ 4 * (N : ℝ) ^ (3 + 8 / 10000000 - 2 * B_exp) * C_t ^ 2) *
        (((K + 1) ^ 2)⁻¹ * ((N : ℝ) ^ (2 - 2 / 1000000 : ℝ))⁻¹)
      = (C_t * C_h) ^ 2 * 2 ^ 4 * ((K + 1) ^ 2 * ((K + 1) ^ 2)⁻¹) *
          ((N : ℝ) ^ (3 + 8 / 10000000 - 2 * B_exp) / (N : ℝ) ^ (2 - 2 / 1000000 : ℝ)) := by
          rw [div_eq_mul_inv]; ring
    _ = (C_t * C_h) ^ 2 * 2 ^ 4 * (N : ℝ) ^ (1 + 2 / 1000000 + 8 / 10000000 - 2 * B_exp) := by
          rw [mul_inv_cancel₀ hK1_ne, mul_one, hN_exp]

private lemma tinyPairModel_smallPairModel_pt (N c₁ c₂ m : ℕ) (bb : BlockBrun5 (Y_mid N))
    (K t : ℝ) (h : ℕ → ℝ)
    (hN1 : 1 ≤ N) (hY3 : 3 ≤ Y_mid N) (hYY : Y_mid N ≤ Y_cram N)
    (hY_ub : (Y_mid N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))
    (hmodMid_t : modelNorm5 (Y_mid N) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ))
    (hbbD : (bb.D_lim : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ))
    (hbbCard : (Fintype.card bb.ι : ℝ) ≤ Real.log (2 * (N : ℝ)) + 2000)
    (hTailC : 16 * (2000 + 2000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ))
    (hN21 : 4 * (10 : ℝ) ^ 21 ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ))
    (hYZ_cram : Y_cram N ≤ Z_cram N)
    (hM_cz_le60 : midScale5 (midPrimes5 (Y_cram N) (Z_cram N)) ≤ 60)
    (hM_cz_pos : 0 < midScale5 (midPrimes5 (Y_cram N) (Z_cram N)))
    (hM_mid_pos : 0 < midScale5 (midPrimes5 (Y_mid N) (Y_cram N)))
    (hM_mid_le3 : midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) ≤ 3)
    (hmean_bd : ∀ k₁ k₂, 76 ≤ k₁ → k₁ ≤ 77 → 76 ≤ k₂ → k₂ ≤ 77 →
      |midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) ^ 2 *
          coprimeMiddleMean (Y_mid N) (Y_cram N) k₁ k₂ - 1| ≤ (1 / 10 ^ 17 : ℝ))
    (hK : 0 ≤ K) (hh : ∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b)
    (hm_ioc : m ∈ Finset.Ioc N (2 * N)) (hm_mod : Nat.ModEq 18 m (c₁ + c₂))
    (hc1 : |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 76 76 c₁) h m| ≤ t)
    (hc2 : |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 76 77 c₁) h m| ≤ t)
    (hc3 : |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 77 76 c₁) h m| ≤ t)
    (ht_le_N : t ≤ (1 / 10 ^ 16 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m) :
    |boxConv N (smallPairModel N c₁) h m - boxConv N (tinyPairModel N c₁) h m| ≤
      (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hm2N : m ≤ 2 * N := (Finset.mem_Ioc.mp hm_ioc).2
  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm_ioc).1; omega
  have hM_mid_le60 : midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) ≤ 60 := hM_mid_le3.trans (by norm_num)
  have hh_nn : ∀ b ∈ winI N, 0 ≤ h b := fun b hb => (hh b hb).1
  have hmask₂ : ∀ b ∈ winI N, 0 ≤ h b ∧
      h b ≤ (97200 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 (Y_mid N) b * cramer5 (Y_mid N) (b + 2) := by
    intro b hb
    have hcz := cramer_frozen_h_bound N c₂ K hK h hh hYZ_cram hM_cz_le60 hM_cz_pos b hb
    refine ⟨hcz.1, ?_⟩
    rw [cramer5_band_product hYY b, cramer5_band_product hYY (b + 2)] at hcz
    have hb1 := cramer_band_bounds_aux (Y_mid N) (Y_cram N) b hYY
    have hb2 := cramer_band_bounds_aux (Y_mid N) (Y_cram N) (b + 2) hYY
    have hbm : bandMask5 (Y_mid N) (Y_cram N) b * bandMask5 (Y_mid N) (Y_cram N) (b + 2) ≤ 9 := by
      calc bandMask5 (Y_mid N) (Y_cram N) b * bandMask5 (Y_mid N) (Y_cram N) (b + 2)
          ≤ midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) * midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) :=
            mul_le_mul hb1.2 hb2.2 hb2.1 hM_mid_pos.le
        _ ≤ 3 * 3 := mul_le_mul hM_mid_le3 hM_mid_le3 hM_mid_pos.le (by norm_num)
        _ = 9 := by norm_num
    have hcm_nn : 0 ≤ (10800 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 (Y_mid N) b * cramer5 (Y_mid N) (b + 2) := by
      have := (cramer5_bounds (Y_mid N) b).1
      have := (cramer5_bounds (Y_mid N) (b + 2)).1
      split_ifs <;> positivity
    calc h b ≤ (10800 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
          (cramer5 (Y_mid N) b * bandMask5 (Y_mid N) (Y_cram N) b) *
          (cramer5 (Y_mid N) (b + 2) * bandMask5 (Y_mid N) (Y_cram N) (b + 2)) := hcz.2
      _ = ((10800 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
          cramer5 (Y_mid N) b * cramer5 (Y_mid N) (b + 2)) *
          (bandMask5 (Y_mid N) (Y_cram N) b * bandMask5 (Y_mid N) (Y_cram N) (b + 2)) := by ring
      _ ≤ ((10800 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
          cramer5 (Y_mid N) b * cramer5 (Y_mid N) (b + 2)) * 9 := mul_le_mul_of_nonneg_left hbm hcm_nn
      _ = (97200 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
          cramer5 (Y_mid N) b * cramer5 (Y_mid N) (b + 2) := by ring
  let mask₁ : ℕ → ℝ := fun n => if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0
  let g_pre : ℕ → ℝ := fun n => mask₁ n * preSieve5 bb.toPreSieveSpec true n * preSieve5 bb.toPreSieveSpec true (n + 2)
  let g_y : ℕ → ℝ := fun n => mask₁ n * cramer5 (Y_mid N) n * cramer5 (Y_mid N) (n + 2)
  let pB : ℕ → ℝ := fun n => 3 * (g_pre n * (bandMask5 (Y_mid N) (Y_cram N) n * bandMask5 (Y_mid N) (Y_cram N) (n + 2) - 1))
  let rB : ℕ → ℝ := fun n => 3 * ((g_y n - g_pre n) * (bandMask5 (Y_mid N) (Y_cram N) n * bandMask5 (Y_mid N) (Y_cram N) (n + 2) - 1))
  have hsmall_cram : boxConv N g_y h m ≤ (97200 * K) * ((2 * (N : ℝ) / 18) * 2 * singSeries5 m +
      (modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4) := by
    have hbc := boxConv_smallCramer_le bb hm2N hm_pos hm_mod (K := 97200 * K) (by positivity) (h := h) hmask₂
    simpa [g_y, mask₁] using hbc
  have hm4 : (modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) := by
    have h1 : (modelNorm5 (Y_mid N)) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) := by
      have hp := pow_le_pow_left₀ (modelNorm5_pos (Y_mid N)).le hmodMid_t 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul (by positivity)] at hp
      exact hp.trans_eq (by congr 1; norm_num)
    have h2 : (bb.D_lim : ℝ) ^ 4 ≤ (2 * (N : ℝ)) ^ (4 / 100 : ℝ) := by
      have hp := pow_le_pow_left₀ (by positivity) hbbD 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul (by positivity)] at hp
      exact hp.trans_eq (by congr 1; norm_num)
    calc (modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4
        ≤ (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (4 / 100 : ℝ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 * (N : ℝ)) ^ (4 / 10000000 + 4 / 100 : ℝ) := by rw [← Real.rpow_add (by positivity)]
      _ ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hS5_ge1 : (1 : ℝ) ≤ singSeries5 m := singSeries5_ge_one m
  have hN_inv21 : (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (1 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by
    have h14 : (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hN_pos.le]
      have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one _)
      have hNle : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
      exact mul_le_mul h2le hNle (by positivity) (by norm_num)
    have hN12_half : 2 * (10 : ℝ) ^ 21 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq2 : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hN_pos.le]
        have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one _)
        exact mul_le_mul_of_nonneg_right h2le (by positivity)
      linarith only [hN21, hsq2]
    have hN12 : 2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 10 ^ 21 : ℝ) * (N : ℝ) := by
      have h1 : (2 * (10 : ℝ) ^ 21) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hN12_half (by positivity)
      rw [← Real.rpow_add hN_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h1
      linarith only [h1]
    exact (h14.trans hN12).trans (le_mul_of_one_le_right (by positivity) hS5_ge1)
  have hmd_le : (modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤ (1 / 10 ^ 19 : ℝ) * (N : ℝ) * singSeries5 m := by
    have h20_14 : (2 * (N : ℝ)) ^ (1 / 20 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hsub21 : (1 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m ≤ (1 / 10 ^ 19 : ℝ) * (N : ℝ) * singSeries5 m := by
      have : 0 ≤ (N : ℝ) * singSeries5 m := by positivity
      linarith only [this]
    exact (hm4.trans h20_14).trans (hN_inv21.trans hsub21)
  have hpre_nn : ∀ n : ℕ, 0 < n → 0 ≤ preSieve5 bb.toPreSieveSpec true n := fun n hn =>
    (cramer5_bounds (Y_mid N) n).1.trans (preSieve5_sandwich bb.toPreSieveSpec hn).2
  have hdiff_nn : ∀ n : ℕ, 0 < n → 0 ≤ preSieve5 bb.toPreSieveSpec true n * preSieve5 bb.toPreSieveSpec true (n + 2) -
      cramer5 (Y_mid N) n * cramer5 (Y_mid N) (n + 2) := fun n hn => by
    have h1 : cramer5 (Y_mid N) n ≤ preSieve5 bb.toPreSieveSpec true n :=
      (preSieve5_sandwich bb.toPreSieveSpec hn).2
    have h2 : cramer5 (Y_mid N) (n + 2) ≤ preSieve5 bb.toPreSieveSpec true (n + 2) :=
      (preSieve5_sandwich bb.toPreSieveSpec (by omega)).2
    have hc2 := (cramer5_bounds (Y_mid N) (n + 2)).1
    exact sub_nonneg.mpr (mul_le_mul h1 h2 hc2 (hpre_nn n hn))
  have hdiff_conv_le : boxConv N (fun n => g_pre n - g_y n) h m ≤
      (97200 * K) * ((4 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m) := by
    let hpre_rhs : ℕ → ℝ := fun b =>
      (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
        preSieve5 bb.toPreSieveSpec true b * preSieve5 bb.toPreSieveSpec true (b + 2)
    have hh_pre : ∀ b ∈ winI N, h b ≤ (97200 * K) * hpre_rhs b := fun b hb => by
      have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hb).1
      have h1 := (hmask₂ b hb).2
      have hb1 : cramer5 (Y_mid N) b ≤ preSieve5 bb.toPreSieveSpec true b :=
        (preSieve5_sandwich bb.toPreSieveSpec hb_pos).2
      have hb2 : cramer5 (Y_mid N) (b + 2) ≤ preSieve5 bb.toPreSieveSpec true (b + 2) :=
        (preSieve5_sandwich bb.toPreSieveSpec (by omega)).2
      have hmask_nn : 0 ≤ (97200 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      have hc2 := (cramer5_bounds (Y_mid N) (b + 2)).1
      calc h b ≤ ((97200 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0)) *
            (cramer5 (Y_mid N) b * cramer5 (Y_mid N) (b + 2)) := by
            linarith only [h1]
        _ ≤ ((97200 * K) * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0)) *
            (preSieve5 bb.toPreSieveSpec true b * preSieve5 bb.toPreSieveSpec true (b + 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 hc2 (hpre_nn b hb_pos)) hmask_nn
        _ = (97200 * K) * hpre_rhs b := by dsimp [hpre_rhs]; ring
    have hmono : boxConv N (fun n => g_pre n - g_y n) h m ≤
        (97200 * K) * boxConv N (fun n => g_pre n - g_y n) hpre_rhs m := by
      unfold boxConv boxConvOn
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1
      split_ifs with hma
      · have hgn : 0 ≤ g_pre a - g_y a := by
          have : g_pre a - g_y a = mask₁ a * (preSieve5 bb.toPreSieveSpec true a *
              preSieve5 bb.toPreSieveSpec true (a + 2) - cramer5 (Y_mid N) a * cramer5 (Y_mid N) (a + 2)) := by
            dsimp [g_pre, g_y]; ring
          rw [this]; refine mul_nonneg ?_ (hdiff_nn a ha_pos)
          dsimp [mask₁]; split_ifs <;> norm_num
        calc (g_pre a - g_y a) * h (m - a) ≤ (g_pre a - g_y a) * ((97200 * K) * hpre_rhs (m - a)) :=
              mul_le_mul_of_nonneg_left (hh_pre (m - a) hma.2) hgn
          _ = (97200 * K) * ((g_pre a - g_y a) * hpre_rhs (m - a)) := by ring
      · rw [mul_zero]
    have hps_bc := preSieve_diff_preSieve_boxConv bb hm2N hm_pos hm_mod
    have hsub_eq : (fun n => g_pre n - g_y n) =
        (fun n => mask₁ n * (preSieve5 bb.toPreSieveSpec true n * preSieve5 bb.toPreSieveSpec true (n + 2) -
          cramer5 (Y_mid N) n * cramer5 (Y_mid N) (n + 2))) := by
      ext n; dsimp [g_pre, g_y]; ring
    rw [hsub_eq] at hmono
    have htail_1e21 : 2 * (Fintype.card bb.ι : ℝ) * (Y_mid N : ℝ) *
        (modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4 ≤
        (1 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by
      have hlog_le : Real.log (2 * (N : ℝ)) ≤ 2000000 * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := by
        have hlg := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ))
        rw [Real.log_rpow (by positivity)] at hlg; linarith only [hlg]
      have hcard_r : (Fintype.card bb.ι : ℝ) ≤ (2000 + 2000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        calc (Fintype.card bb.ι : ℝ) ≤ Real.log (2 * (N : ℝ)) + 2000 := hbbCard
          _ ≤ 2000000 * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) + 2000 * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := by
              linarith only [hlog_le, hr1]
          _ = (2000 + 2000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) := by ring
      have hprod_le : 2 * (Fintype.card bb.ι : ℝ) * (Y_mid N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 5 : ℝ) := by
        have htc : 16 * (2000 + 2000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) :=
          hTailC.trans (Real.rpow_le_rpow (by positivity) (by linarith only [h2N1]) (by positivity))
        have hr_nn : 0 ≤ (2000 + 2000000 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) *
            (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) := by positivity
        calc 2 * (Fintype.card bb.ι : ℝ) * (Y_mid N : ℝ)
            ≤ 2 * ((2000 + 2000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2000000 : ℝ)) *
                (2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hcard_r (by norm_num)) hY_ub
                  (by positivity) (by positivity)
          _ ≤ (16 * (2000 + 2000000 : ℝ)) *
                ((2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) := by
                linarith only [hr_nn]
          _ ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) *
                ((2 * (N : ℝ)) ^ (1 / 2000000 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) :=
                mul_le_mul_of_nonneg_right htc (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 10 + (1 / 2000000 + 55 / 1000000) : ℝ) := by
                rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          _ ≤ (2 * (N : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have hmul_2N : 2 * (Fintype.card bb.ι : ℝ) * (Y_mid N : ℝ) *
          ((modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
        calc 2 * (Fintype.card bb.ι : ℝ) * (Y_mid N : ℝ) * ((modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4)
            ≤ (2 * (N : ℝ)) ^ (1 / 5 : ℝ) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) :=
              mul_le_mul hprod_le hm4 (by positivity) (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      calc 2 * (Fintype.card bb.ι : ℝ) * (Y_mid N : ℝ) * (modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4
          = 2 * (Fintype.card bb.ι : ℝ) * (Y_mid N : ℝ) * ((modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4) := by ring
        _ ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := hmul_2N
        _ ≤ (1 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := hN_inv21
    have hsum_4 : boxConv N (fun n => mask₁ n * (preSieve5 bb.toPreSieveSpec true n *
          preSieve5 bb.toPreSieveSpec true (n + 2) - cramer5 (Y_mid N) n * cramer5 (Y_mid N) (n + 2)))
        hpre_rhs m ≤ (4 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m := by
      have hps' : boxConv N (fun n => mask₁ n * (preSieve5 bb.toPreSieveSpec true n *
            preSieve5 bb.toPreSieveSpec true (n + 2) - cramer5 (Y_mid N) n * cramer5 (Y_mid N) (n + 2)))
          hpre_rhs m ≤ (3 / 10 ^ 21 : ℝ) * (N : ℝ) * singSeries5 m +
            2 * (Fintype.card bb.ι : ℝ) * (Y_mid N : ℝ) * (modelNorm5 (Y_mid N)) ^ 4 * (bb.D_lim : ℝ) ^ 4 := hps_bc
      linarith only [hps', htail_1e21]
    rw [← hsub_eq] at hmono hsum_4
    exact hmono.trans (mul_le_mul_of_nonneg_left hsum_4 (by positivity))
  have hg_pre_conv : boxConv N g_pre h m ≤ (50000 * K) * (N : ℝ) * singSeries5 m := by
    have hsplit : boxConv N g_pre h m = boxConv N (fun n => g_pre n - g_y n) h m + boxConv N g_y h m := by
      unfold boxConv boxConvOn; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have h29 : (2 * (N : ℝ) / 18) * 2 * singSeries5 m = (2 / 9 : ℝ) * (N : ℝ) * singSeries5 m := by ring
    have hgy_le : boxConv N g_y h m ≤ (97200 * K) * ((4 / 9 + 1 / 10 ^ 19 : ℝ) * (N : ℝ) * singSeries5 m) := by
      refine hsmall_cram.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hNS_nn : 0 ≤ (N : ℝ) * singSeries5 m := by positivity
      linarith only [h29, hmd_le, hNS_nn]
    have hNS_nn : 0 ≤ K * (N : ℝ) * singSeries5 m := by positivity
    linarith only [hdiff_conv_le, hgy_le, hNS_nn]
  have hpB := cramer_frozen_pB_bound N (Y_mid N) (Y_cram N) bb.toPreSieveSpec h c₁ m hh_nn hYY
    hM_mid_le60 hM_mid_pos hmean_bd
  dsimp only at hpB
  have hrB : |boxConv N rB h m| ≤ 30 * boxConv N (fun n => g_pre n - g_y n) h m := by
    have hpt : ∀ n : ℕ, 0 < n → |rB n| ≤ 30 * (g_pre n - g_y n) := fun n hn => by
      have hb1 := cramer_band_bounds_aux (Y_mid N) (Y_cram N) n hYY
      have hb2 := cramer_band_bounds_aux (Y_mid N) (Y_cram N) (n + 2) hYY
      have hbm_le : bandMask5 (Y_mid N) (Y_cram N) n * bandMask5 (Y_mid N) (Y_cram N) (n + 2) ≤ 9 := by
        calc bandMask5 (Y_mid N) (Y_cram N) n * bandMask5 (Y_mid N) (Y_cram N) (n + 2)
            ≤ midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) * midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) :=
              mul_le_mul hb1.2 hb2.2 hb2.1 hM_mid_pos.le
          _ ≤ 3 * 3 := mul_le_mul hM_mid_le3 hM_mid_le3 hM_mid_pos.le (by norm_num)
          _ = 9 := by norm_num
      have hbm_nn : 0 ≤ bandMask5 (Y_mid N) (Y_cram N) n * bandMask5 (Y_mid N) (Y_cram N) (n + 2) :=
        mul_nonneg hb1.1 hb2.1
      have hdiff_band : |bandMask5 (Y_mid N) (Y_cram N) n * bandMask5 (Y_mid N) (Y_cram N) (n + 2) - 1| ≤ 10 := by
        rw [abs_le]; constructor <;> linarith only [hbm_le, hbm_nn]
      have hg_nn : 0 ≤ g_pre n - g_y n := by
        have : g_pre n - g_y n = mask₁ n * (preSieve5 bb.toPreSieveSpec true n *
            preSieve5 bb.toPreSieveSpec true (n + 2) - cramer5 (Y_mid N) n * cramer5 (Y_mid N) (n + 2)) := by
          dsimp [g_pre, g_y]; ring
        rw [this]; refine mul_nonneg ?_ (hdiff_nn n hn); dsimp [mask₁]; split_ifs <;> norm_num
      calc |rB n| = 3 * (|g_y n - g_pre n| * |bandMask5 (Y_mid N) (Y_cram N) n *
              bandMask5 (Y_mid N) (Y_cram N) (n + 2) - 1|) := by
            dsimp [rB]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        _ = 3 * ((g_pre n - g_y n) * |bandMask5 (Y_mid N) (Y_cram N) n *
              bandMask5 (Y_mid N) (Y_cram N) (n + 2) - 1|) := by
            rw [abs_sub_comm, abs_of_nonneg hg_nn]
        _ ≤ 3 * ((g_pre n - g_y n) * 10) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_band hg_nn) (by norm_num)
        _ = 30 * (g_pre n - g_y n) := by ring
    unfold boxConv boxConvOn
    calc |∑ a ∈ winI N, if a < m ∧ m - a ∈ winI N then rB a * h (m - a) else 0|
        ≤ ∑ a ∈ winI N, |if a < m ∧ m - a ∈ winI N then rB a * h (m - a) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ winI N, if a < m ∧ m - a ∈ winI N then 30 * (g_pre a - g_y a) * h (m - a) else 0 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1
          split_ifs with hma
          · rw [abs_mul, abs_of_nonneg (hh_nn _ hma.2)]
            exact mul_le_mul_of_nonneg_right (hpt a ha_pos) (hh_nn _ hma.2)
          · simp
      _ = 30 * ∑ a ∈ winI N, if a < m ∧ m - a ∈ winI N then (g_pre a - g_y a) * h (m - a) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; split_ifs <;> ring
  have hdec : boxConv N (smallPairModel N c₁) h m - boxConv N (tinyPairModel N c₁) h m =
      boxConv N pB h m + boxConv N rB h m := by
    unfold boxConv boxConvOn
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    split_ifs with hma
    · dsimp [smallPairModel, tinyPairModel, pB, rB, g_pre, g_y, mask₁]
      simp only [ha, true_and]
      rw [cramer5_band_product hYY a, cramer5_band_product hYY (a + 2)]
      by_cases hc : Nat.ModEq 18 a c₁ <;> simp only [hc, ↓reduceIte] <;> ring
    · ring
  rw [hdec]
  have hK_le : K * (N : ℝ) * singSeries5 m ≤ (K + 1) * (N : ℝ) * singSeries5 m := by
    have : 0 ≤ (N : ℝ) * singSeries5 m := by positivity
    linarith only [this]
  have hpB_bd : |boxConv N pB h m| ≤
      (3 * 3600 * 3 * (1 / 10 ^ 16 : ℝ) + 3 * (3 / 10 ^ 17 : ℝ) * 50000) * (K + 1) * (N : ℝ) * singSeries5 m := by
    have htri : |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 76 76 c₁) h m| +
          |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 76 77 c₁) h m| +
          |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 77 76 c₁) h m| ≤
        3 * ((1 / 10 ^ 16 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m) := by linarith only [hc1, hc2, hc3, ht_le_N]
    have hg_le : boxConv N g_pre h m ≤ 50000 * ((K + 1) * (N : ℝ) * singSeries5 m) := by
      calc boxConv N g_pre h m ≤ 50000 * (K * (N : ℝ) * singSeries5 m) := hg_pre_conv.trans_eq (by ring)
        _ ≤ 50000 * ((K + 1) * (N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_left hK_le (by norm_num)
    calc |boxConv N pB h m| ≤ 3 * (3600 * (|boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 76 76 c₁) h m| +
            |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 76 77 c₁) h m| +
            |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 77 76 c₁) h m|) +
            (3 / 10 ^ 17 : ℝ) * boxConv N g_pre h m) := hpB
      _ ≤ 3 * (3600 * (3 * ((1 / 10 ^ 16 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m)) +
            (3 / 10 ^ 17 : ℝ) * (50000 * ((K + 1) * (N : ℝ) * singSeries5 m))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left htri (by norm_num))
            (mul_le_mul_of_nonneg_left hg_le (by norm_num))) (by norm_num)
      _ = (3 * 3600 * 3 * (1 / 10 ^ 16 : ℝ) + 3 * (3 / 10 ^ 17 : ℝ) * 50000) * (K + 1) * (N : ℝ) * singSeries5 m := by ring
  have hrB_bd : |boxConv N rB h m| ≤ (30 * 97200 * (4 / 10 ^ 21 : ℝ)) * (K + 1) * (N : ℝ) * singSeries5 m := by
    calc |boxConv N rB h m| ≤ 30 * boxConv N (fun n => g_pre n - g_y n) h m := hrB
      _ ≤ 30 * ((97200 * (4 / 10 ^ 21 : ℝ)) * (K * (N : ℝ) * singSeries5 m)) :=
          mul_le_mul_of_nonneg_left (hdiff_conv_le.trans_eq (by ring)) (by norm_num)
      _ ≤ 30 * ((97200 * (4 / 10 ^ 21 : ℝ)) * ((K + 1) * (N : ℝ) * singSeries5 m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK_le (by norm_num)) (by norm_num)
      _ = (30 * 97200 * (4 / 10 ^ 21 : ℝ)) * (K + 1) * (N : ℝ) * singSeries5 m := by ring
  have hcomb_const : 3 * 3600 * 3 * (1 / 10 ^ 16 : ℝ) + 3 * (3 / 10 ^ 17 : ℝ) * 50000 +
      30 * 97200 * (4 / 10 ^ 21 : ℝ) ≤ (1 / 10 ^ 11 : ℝ) := by norm_num
  calc |boxConv N pB h m + boxConv N rB h m|
      ≤ |boxConv N pB h m| + |boxConv N rB h m| := abs_add_le _ _
    _ ≤ (3 * 3600 * 3 * (1 / 10 ^ 16 : ℝ) + 3 * (3 / 10 ^ 17 : ℝ) * 50000) * (K + 1) * (N : ℝ) * singSeries5 m +
        (30 * 97200 * (4 / 10 ^ 21 : ℝ)) * (K + 1) * (N : ℝ) * singSeries5 m := add_le_add hpB_bd hrB_bd
    _ = (3 * 3600 * 3 * (1 / 10 ^ 16 : ℝ) + 3 * (3 / 10 ^ 17 : ℝ) * 50000 +
          30 * 97200 * (4 / 10 ^ 21 : ℝ)) * ((K + 1) * (N : ℝ) * singSeries5 m) := by ring
    _ ≤ (1 / 10 ^ 11 : ℝ) * ((K + 1) * (N : ℝ) * singSeries5 m) :=
        mul_le_mul_of_nonneg_right hcomb_const (by positivity)
    _ = (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by ring

lemma tinyPairModel_smallPairModel_diff :
    ∀ᶠ N : ℕ in atTop, ∀ (c₁ c₂ : ℕ), c₁ ∈ R18 → c₂ ∈ R18 →
      ∀ {K : ℝ}, 0 ≤ K → ∀ (h : ℕ → ℝ),
        (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
        ∃ E ⊆ Finset.Ioc N (2 * N), (E.card : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) ∧
          ∀ m ∈ Finset.Ioc N (2 * N), m ∉ E → Nat.ModEq 18 m (c₁ + c₂) →
            |boxConv N (smallPairModel N c₁) h m - boxConv N (tinyPairModel N c₁) h m| ≤
              (1 / 10 ^ 11 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_mean : ∀ᶠ N : ℕ in atTop,
      2 * (27 / (2 : ℝ) ^ 77) + (27 / (2 : ℝ) ^ 77) ^ 2 +
        9 * (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ≤
        (1 / 10 ^ 17 : ℝ) := by
    have hev_log : ∀ᶠ N : ℕ in atTop,
        9 * (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 ≤
          ((1 / 2 : ℝ) * (1 / 10 ^ 18)) * ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) := by
      let C_l : ℝ := 4 * (9 * (77 * 2 * 1000000) ^ 2) * (10 : ℝ) ^ 18
      filter_upwards [Filter.eventually_ge_atTop 2,
          rpow_eventually_ge C_l (by norm_num : (0 : ℝ) < 53 / 1000000)] with N hN2 hCl
      have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
      have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
      have h1 : 1 + 77 * Real.log (2 * (N : ℝ)) ≤ 77 * 2 * 1000000 * (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
        have hlg := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ))
        rw [Real.log_rpow h2N_pos] at hlg
        have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      have hnn : 0 ≤ 1 + 77 * Real.log (2 * (N : ℝ)) := by linarith [Real.log_nonneg h2N1]
      have hsq : 9 * (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 ≤
          9 * (77 * 2 * 1000000) ^ 2 * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by
        have hp := pow_le_pow_left₀ hnn h1 2
        rw [mul_pow, sq ((2 * (N : ℝ)) ^ (1 / 1000000 : ℝ)), ← Real.rpow_add h2N_pos] at hp
        have hadd : (1 / 1000000 : ℝ) + 1 / 1000000 = 2 / 1000000 := by norm_num
        rw [hadd] at hp
        calc 9 * (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2
            ≤ 9 * ((77 * 2 * 1000000) ^ 2 * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ)) := by gcongr
          _ = 9 * (77 * 2 * 1000000) ^ 2 * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by ring
      have hCl' : C_l ≤ (2 * (N : ℝ)) ^ (53 / 1000000 : ℝ) :=
        hCl.trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
      calc 9 * (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2
          ≤ (C_l / (4 * (10 : ℝ) ^ 18)) * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by
              dsimp [C_l]; exact hsq.trans_eq (by ring)
        _ ≤ ((2 * (N : ℝ)) ^ (53 / 1000000 : ℝ) / (4 * (10 : ℝ) ^ 18)) * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) := by
              gcongr
        _ = ((1 / 2 : ℝ) * (1 / 10 ^ 18)) * ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) := by
              rw [mul_comm ((1 / 2 : ℝ) * _), div_eq_mul_inv]
              have hr : (2 * (N : ℝ)) ^ (53 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) =
                  (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by
                rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
              calc (2 * (N : ℝ)) ^ (53 / 1000000 : ℝ) * (4 * (10 : ℝ) ^ 18)⁻¹ * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ)
                  = (4 * (10 : ℝ) ^ 18)⁻¹ * ((2 * (N : ℝ)) ^ (53 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ)) := by ring
                _ = (4 * (10 : ℝ) ^ 18)⁻¹ * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by rw [hr]
                _ = ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) * ((1 / 2 : ℝ) * (1 / 10 ^ 18)) := by ring
    filter_upwards [Filter.eventually_ge_atTop 2, hev_log] with N hN2 hl
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
    have hden_pos : 0 < (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by positivity
    have hdiv : 9 * (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ≤
        (1 / 2 : ℝ) * (1 / 10 ^ 18) := (div_le_iff₀ hden_pos).mpr hl
    linarith [show (0 : ℝ) ≤ (27 / (2 : ℝ) ^ 77) ^ 2 by positivity,
      show 2 * (27 / (2 : ℝ) ^ 77) ≤ 1 / 10 ^ 18 by norm_num,
      show (27 / (2 : ℝ) ^ 77) ^ 2 ≤ 1 / 10 ^ 18 by norm_num]
  let C_E : ℝ := 4 * (3 * (10 : ℝ) ^ 32 * 3 ^ 2 * 2 ^ 4)
  filter_upwards [Y_mid_eventually, modelNorm5_Y_cram_eventually, midScale5_Z_Y_eventually,
      modelNorm5_tight_eventually, exists_blockBrun5_Y_mid_eventually,
      presieved_middle_fourier_bound_mid, hev_mean,
      rpow_eventually_ge (2 * C_E) (by norm_num : (0 : ℝ) < 3 / 1000000),
      rpow_eventually_ge (16 * (2000 + 2000000 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 10),
      rpow_eventually_ge (4 * (10 : ℝ) ^ 21) (by norm_num : (0 : ℝ) < 1 / 2),
      Filter.eventually_ge_atTop 20] with
    N ⟨hN2, hY3, hYY, _, hM_mid, hY_ge, hY_ub⟩ hmodOld ⟨hZY_ratio, _⟩ ⟨hmodMid_t, _, hmodZ_t, _⟩
    ⟨bb, hbbD, hbbCard⟩ hFour hmean hCE hTailC hN21 hN20
  have hN10 : 10 ≤ N := le_trans (by norm_num) hN20
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hYZ_cram : Y_cram N ≤ Z_cram N := hmodOld.2.2.1
  have hM_cz_le60 : midScale5 (midPrimes5 (Y_cram N) (Z_cram N)) ≤ 60 := by
    rw [midScale5_eq_div hYZ_cram]
    exact hZY_ratio
  have hM_cz_pos : 0 < midScale5 (midPrimes5 (Y_cram N) (Z_cram N)) :=
    midScale5_pos _ fun p hp => by have := (Finset.mem_filter.mp hp).2.1; omega
  have hM_mid_pos : 0 < midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) :=
    midScale5_pos _ fun p hp => by have := (Finset.mem_filter.mp hp).2.1; omega
  have hM_mid_le60 : midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) ≤ 60 := by
    rw [midScale5_eq_div hYY]; linarith
  have hM_mid_le3 : midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) ≤ 3 := by
    rw [midScale5_eq_div hYY]; exact hM_mid
  have hmean_bd : ∀ k₁ k₂, 76 ≤ k₁ → k₁ ≤ 77 → 76 ≤ k₂ → k₂ ≤ 77 →
      |midScale5 (midPrimes5 (Y_mid N) (Y_cram N)) ^ 2 *
          coprimeMiddleMean (Y_mid N) (Y_cram N) k₁ k₂ - 1| ≤ (1 / 10 ^ 17 : ℝ) := by
    intro k₁ k₂ hk1_lo hk1_hi hk2_lo hk2_hi
    have hcm := coprimeMiddleMean_approx_one (Y := Y_mid N) (Z := Y_cram N) (k₁ := k₁) (k₂ := k₂) hY3
    set M := midScale5 (midPrimes5 (Y_mid N) (Y_cram N))
    have hM_nn : 0 ≤ M := hM_mid_pos.le
    have hM3_27 : M ^ 3 ≤ 27 := by
      have : M ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ hM_nn hM_mid_le3 3
      linarith
    have hk_pow : ∀ k : ℕ, 76 ≤ k → (2 : ℝ) ^ 77 ≤ (2 : ℝ) ^ (k + 1) := fun k hk =>
      pow_le_pow_right₀ (by norm_num) (by omega)
    have ht1 : M ^ 3 / (2 : ℝ) ^ (k₁ + 1) ≤ 27 / (2 : ℝ) ^ 77 :=
      div_le_div₀ (by positivity) hM3_27 (by positivity) (hk_pow k₁ hk1_lo)
    have ht2 : M ^ 3 / (2 : ℝ) ^ (k₂ + 1) ≤ 27 / (2 : ℝ) ^ 77 :=
      div_le_div₀ (by positivity) hM3_27 (by positivity) (hk_pow k₂ hk2_lo)
    have ht12 : (M ^ 3 / (2 : ℝ) ^ (k₁ + 1)) * (M ^ 3 / (2 : ℝ) ^ (k₂ + 1)) ≤ (27 / (2 : ℝ) ^ 77) ^ 2 := by
      rw [sq]; exact mul_le_mul ht1 ht2 (by positivity) (by positivity)
    have hYC_le_2N : ((max 1 (Y_cram N) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (Y_cram N : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hmodOld.1
      push_cast; exact max_le h2N1 h1
    have hlog_k : ∀ k : ℕ, k ≤ 77 →
        1 + Real.log ((max 1 (Y_cram N) ^ k : ℕ) : ℝ) ≤ 1 + 77 * Real.log (2 * (N : ℝ)) := fun k hk => by
      have h1Z : (1 : ℝ) ≤ ((max 1 (Y_cram N) : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 (Y_cram N)
      have hlg : Real.log ((max 1 (Y_cram N) : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by positivity) hYC_le_2N
      have hlg_nn : 0 ≤ Real.log ((max 1 (Y_cram N) : ℕ) : ℝ) := Real.log_nonneg h1Z
      have hk_r : (k : ℝ) ≤ 77 := by exact_mod_cast hk
      have hp_cast : ((max 1 (Y_cram N) ^ k : ℕ) : ℝ) = ((max 1 (Y_cram N) : ℕ) : ℝ) ^ k := by push_cast; rfl
      rw [hp_cast, Real.log_pow]
      calc 1 + (k : ℝ) * Real.log ((max 1 (Y_cram N) : ℕ) : ℝ)
          ≤ 1 + 77 * Real.log ((max 1 (Y_cram N) : ℕ) : ℝ) := by gcongr
        _ ≤ 1 + 77 * Real.log (2 * (N : ℝ)) := by gcongr
    have hlog_bd : M ^ 2 * ((1 + Real.log ((max 1 (Y_cram N) ^ k₁ : ℕ) : ℝ)) *
          (1 + Real.log ((max 1 (Y_cram N) ^ k₂ : ℕ) : ℝ)) / (Y_mid N : ℝ)) ≤
        9 * (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) := by
      have hM2 : M ^ 2 ≤ 9 := by
        have := pow_le_pow_left₀ hM_nn hM_mid_le3 2; linarith
      have h1 := hlog_k k₁ hk1_hi
      have h2 := hlog_k k₂ hk2_hi
      have hnn1 : 0 ≤ 1 + Real.log ((max 1 (Y_cram N) ^ k₁ : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((max 1 (Y_cram N) ^ k₁ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
        linarith [Real.log_nonneg this]
      have hnn2 : 0 ≤ 1 + Real.log ((max 1 (Y_cram N) ^ k₂ : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((max 1 (Y_cram N) ^ k₂ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
        linarith [Real.log_nonneg this]
      have hnum : M ^ 2 * ((1 + Real.log ((max 1 (Y_cram N) ^ k₁ : ℕ) : ℝ)) *
            (1 + Real.log ((max 1 (Y_cram N) ^ k₂ : ℕ) : ℝ))) ≤
          9 * (1 + 77 * Real.log (2 * (N : ℝ))) ^ 2 := by
        rw [sq (1 + 77 * Real.log (2 * (N : ℝ)))]
        exact mul_le_mul hM2 (mul_le_mul h1 h2 hnn2 (by linarith only [h1, hnn1]))
          (mul_nonneg hnn1 hnn2) (by norm_num)
      have hden : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) :=
        le_trans (by linarith only [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * N) (55 / 1000000 : ℝ)])
          (Nat.le_ceil _)
      rw [← mul_div_assoc]
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hht : M ^ 3 / (2 : ℝ) ^ (k₁ + 1) + M ^ 3 / (2 : ℝ) ^ (k₂ + 1) ≤ 2 * (27 / (2 : ℝ) ^ 77) := by
      linarith only [ht1, ht2]
    exact hcm.trans (le_trans (add_le_add (add_le_add hht ht12) hlog_bd) hmean)
  intro c₁ c₂ _hc₁ _hc₂ K hK h hh
  have hh_nn : ∀ b ∈ winI N, 0 ≤ h b := fun b hb => (hh b hb).1
  have hL2 := cramer_frozen_h_L2_tight N c₂ (by exact_mod_cast (by omega : 1 ≤ N)) K hK h hh hmodZ_t
  have hfour_bd : ∀ k₁ k₂, k₁ ≤ 77 → k₂ ≤ 77 →
      ∀ θ : ℝ, ‖realFourier (winI N)
        (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) k₁ k₂ c₁) θ‖ ≤
          (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) :=
    fun k₁ k₂ hk₁ hk₂ θ => hFour bb hbbD hk₁ hk₂ θ
  let C_t : ℝ := (10 : ℝ) ^ 16
  let t : ℝ := ((K + 1) * (N : ℝ) ^ (1 - 1 / 1000000 : ℝ)) / C_t
  have ht_pos : 0 < t := div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hN_pos _)) (by positivity)
  let cmp76_76 := centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 76 76 c₁
  let cmp76_77 := centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 76 77 c₁
  let cmp77_76 := centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) 77 76 c₁
  let E_76_76 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp76_76 h m|)
  let E_76_77 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp76_77 h m|)
  let E_77_76 := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N cmp77_76 h m|)
  let E := E_76_76 ∪ E_76_77 ∪ E_77_76
  have hE_sub : E ⊆ Finset.Ioc N (2 * N) :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hE_card_each : ∀ k₁ k₂, k₁ ≤ 77 → k₂ ≤ 77 →
      (((Finset.Ioc N (2 * N)).filter (fun m =>
        t ≤ |boxConv N (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) k₁ k₂ c₁) h m|)).card : ℝ) ≤
        (C_t * 3) ^ 2 * 2 ^ 4 * (N : ℝ) ^ (1 - 103 / 1000000 : ℝ) := fun k₁ k₂ hk₁ hk₂ => by
    have hmb := markov_bessel_card_gen N hN_pos K C_t 3 (53 / 1000000) (by positivity) (by norm_num)
      (by linarith) (by norm_num) (centeredMiddleProd bb.toPreSieveSpec true true (Y_mid N) (Y_cram N) k₁ k₂ c₁)
      h (hfour_bd k₁ k₂ hk₁ hk₂) hL2
    refine hmb.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)) (by positivity)
  have hE_card : (E.card : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
    have h12 : (E_76_76 ∪ E_76_77).card ≤ E_76_76.card + E_76_77.card := Finset.card_union_le _ _
    have h123 : E.card ≤ E_76_76.card + E_76_77.card + E_77_76.card :=
      (Finset.card_union_le _ _).trans (add_le_add h12 le_rfl)
    have hsum : (E.card : ℝ) ≤ (3 * ((C_t * 3) ^ 2 * 2 ^ 4)) * (N : ℝ) ^ (1 - 103 / 1000000 : ℝ) := by
      have hc1 := hE_card_each 76 76 (by norm_num) (by norm_num)
      have hc2 := hE_card_each 76 77 (by norm_num) (by norm_num)
      have hc3 := hE_card_each 77 76 (by norm_num) (by norm_num)
      have h123r : (E.card : ℝ) ≤ (E_76_76.card : ℝ) + (E_76_77.card : ℝ) + (E_77_76.card : ℝ) := by
        exact_mod_cast h123
      linarith only [hc1, hc2, hc3, h123r]
    have hCE_N : 4 * (3 * ((C_t * 3) ^ 2 * 2 ^ 4)) ≤ (N : ℝ) ^ (3 / 1000000 : ℝ) := by
      have hce_eq : 4 * (3 * ((C_t * 3) ^ 2 * 2 ^ 4)) = C_E := by dsimp [C_E, C_t]; ring
      have h2r : (2 * (N : ℝ)) ^ (3 / 1000000 : ℝ) ≤ 2 * (N : ℝ) ^ (3 / 1000000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hN_pos.le]
        have h2p : (2 : ℝ) ^ (3 / 1000000 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one _)
        exact mul_le_mul_of_nonneg_right h2p (by positivity)
      rw [hce_eq]; linarith only [hCE, h2r]
    have hmul : (3 * ((C_t * 3) ^ 2 * 2 ^ 4)) ≤ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 1000000 : ℝ) := by linarith only [hCE_N]
    calc (E.card : ℝ) ≤ (3 * ((C_t * 3) ^ 2 * 2 ^ 4)) * (N : ℝ) ^ (1 - 103 / 1000000 : ℝ) := hsum
      _ ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ (3 / 1000000 : ℝ)) * (N : ℝ) ^ (1 - 103 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (1 / 4 : ℝ) * ((N : ℝ) ^ (3 / 1000000 : ℝ) * (N : ℝ) ^ (1 - 103 / 1000000 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; congr 1; norm_num
  refine ⟨E, hE_sub, hE_card, fun m hm_ioc hmE hm_mod => ?_⟩
  have hS5_ge1 : (1 : ℝ) ≤ singSeries5 m := singSeries5_ge_one m
  have hc1 : |boxConv N cmp76_76 h m| ≤ t := by
    by_contra hlt; push Not at hlt
    exact hmE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm_ioc, hlt.le⟩)))
  have hc2 : |boxConv N cmp76_77 h m| ≤ t := by
    by_contra hlt; push Not at hlt
    exact hmE (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm_ioc, hlt.le⟩)))
  have hc3 : |boxConv N cmp77_76 h m| ≤ t := by
    by_contra hlt; push Not at hlt
    exact hmE (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm_ioc, hlt.le⟩))
  have ht_le_N : t ≤ (1 / 10 ^ 16 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
    have hr1 : (N : ℝ) ^ (1 - 1 / 1000000 : ℝ) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)).trans_eq (Real.rpow_one _)
    calc t = (1 / 10 ^ 16 : ℝ) * (K + 1) * (N : ℝ) ^ (1 - 1 / 1000000 : ℝ) := by dsimp [t, C_t]; ring
      _ ≤ (1 / 10 ^ 16 : ℝ) * (K + 1) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ (1 / 10 ^ 16 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m :=
          le_mul_of_one_le_right (by positivity) hS5_ge1
  exact tinyPairModel_smallPairModel_pt N c₁ c₂ m bb K t h (by omega) hY3 hYY hY_ub hmodMid_t hbbD
    hbbCard hTailC hN21 hYZ_cram hM_cz_le60 hM_cz_pos hM_mid_pos hM_mid_le3 hmean_bd hK hh hm_ioc
    hm_mod hc1 hc2 hc3 ht_le_N

namespace ChenBridge

noncomputable def Q_arc (X : ℕ) : ℕ := Nat.ceil ((X : ℝ) ^ (17 / 10000 : ℝ))
noncomputable def Q_width (X : ℕ) : ℕ := Nat.ceil ((X : ℝ) ^ (17 / 10000 : ℝ))

def IsMajorArc (X : ℕ) (t : ℝ) : Prop :=
  ∃ (q₀ : ℕ) (a : ℤ), 1 ≤ q₀ ∧ q₀ ≤ Q_arc X ∧ IsCoprime a (q₀ : ℤ) ∧
    |t - (a : ℝ) / (q₀ : ℝ)| ≤ (Q_width X : ℝ) / ((q₀ : ℝ) * (X : ℝ))

noncomputable def chen_slack : ℝ := 1 / 10000
noncomputable def chen_s0 : ℝ := 496 / 125
noncomputable def chen_a1 : ℝ := 2 * Real.exp Real.eulerMascheroniConstant * Real.log (chen_s0 - 1) / chen_s0
noncomputable def chen_a2 : ℝ :=
  2 * Real.exp Real.eulerMascheroniConstant * Real.log ((8 / 3 : ℝ) * (chen_s0 - 1) / (chen_s0 - 8 / 3)) / chen_s0

noncomputable def prodPrimesIco (lo hi : ℕ) : ℕ := ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, p

lemma prodPrimesIco_ne_zero (lo hi : ℕ) : prodPrimesIco lo hi ≠ 0 := by
  unfold prodPrimesIco; exact Finset.prod_ne_zero_iff.mpr fun p hp => (Finset.mem_filter.mp hp).2.ne_zero

noncomputable def totientNu : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else 1 / (n.totient : ℝ)
  map_zero' := by simp

lemma totientNu_isMultiplicative : totientNu.IsMultiplicative := by
  refine ⟨by simp [totientNu], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [totientNu, hm]
  by_cases hn : n = 0
  · simp [totientNu, hn]
  simp only [totientNu, ArithmeticFunction.coe_mk, mul_eq_zero, hm, hn, or_self, ↓reduceIte,
    Nat.totient_mul hmn, Nat.cast_mul]
  ring

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha_pr : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr fun h => has (h ▸ hp)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_pr.squarefree, ih hs_pr⟩

private lemma prodPrimesIco_squarefree (lo hi : ℕ) : Squarefree (prodPrimesIco lo hi) :=
  squarefree_prod_primes _ fun _ hp => (Finset.mem_filter.mp hp).2

private lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q ↔ ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    simp [Finset.mem_insert]

noncomputable def totientSieve (lo hi : ℕ) (hlo : 5 ≤ lo) : BoundingSieve where
  support := ∅
  prodPrimes := prodPrimesIco lo hi
  prodPrimes_squarefree := prodPrimesIco_squarefree lo hi
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := totientNu
  nu_mult := totientNu_isMultiplicative
  nu_pos_of_prime := fun p hp hdvd => by
    have hmem : p ∈ (Finset.Ico lo hi).filter Nat.Prime := by
      rw [prodPrimesIco] at hdvd
      exact ((prime_dvd_finset_prod_iff hp _).mp hdvd).elim fun q hq => by
        have hqp := (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp hq.1).2).mp hq.2
        exact hqp ▸ hq.1
    have hp5 : 5 ≤ p := le_trans hlo (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
    simp only [totientNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte, Nat.totient_prime hp]
    have hsub : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast (by omega : 0 < p - 1)
    exact div_pos one_pos hsub
  nu_lt_one_of_prime := fun p hp hdvd => by
    have hmem : p ∈ (Finset.Ico lo hi).filter Nat.Prime := by
      rw [prodPrimesIco] at hdvd
      exact ((prime_dvd_finset_prod_iff hp _).mp hdvd).elim fun q hq => by
        have hqp := (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp hq.1).2).mp hq.2
        exact hqp ▸ hq.1
    have hp5 : 5 ≤ p := le_trans hlo (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1).1
    simp only [totientNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte, Nat.totient_prime hp]
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < p - 1))]
    exact_mod_cast (by omega : 1 < p - 1)

noncomputable def Dp_a2 (x p : ℕ) : ℕ :=
  Nat.floor (((Taske724d7d203de1af512de02c5_z x : ℝ) ^ chen_s0) / (p : ℝ))

noncomputable def sp_a2 (x p : ℕ) : ℝ :=
  Real.log (Dp_a2 x p : ℝ) / Real.log (Taske724d7d203de1af512de02c5_z x : ℝ)

noncomputable def yp_a2 (x p : ℕ) : ℕ :=
  if 3 / 2 ≤ sp_a2 x p then Taske724d7d203de1af512de02c5_z x
  else Nat.ceil ((Dp_a2 x p : ℝ) ^ (2 / 3 : ℝ))

noncomputable def D_M3 (x : ℕ) : ℕ := Nat.floor ((x : ℝ) ^ (496 / 1000 : ℝ))
noncomputable def w_M3 (x : ℕ) : ℕ := Nat.ceil ((D_M3 x : ℝ) ^ (2 / 3 : ℝ))
noncomputable def P_cut_chen (X : ℕ) : ℕ := Nat.floor ((2 * (X : ℝ)) ^ (33268 / 100000 : ℝ))
noncomputable def L_cut (X : ℕ) : ℕ := Nat.floor ((2 * (X : ℝ)) ^ (99 / 100 : ℝ))

noncomputable def chen10_z (x : ℕ) : ℕ := Nat.ceil ((x : ℝ) ^ (1 / 8 : ℝ))
noncomputable def chen10_D (x : ℕ) : ℕ := Nat.floor ((x : ℝ) ^ (496 / 1000 : ℝ))
noncomputable def chen10_P1 (x : ℕ) : ℕ := Nat.ceil ((x : ℝ) ^ (55 / 1000000 : ℝ))
noncomputable def chen10_Db (x : ℕ) : ℕ := Nat.floor ((x : ℝ) ^ (16 / 10000 : ℝ))
noncomputable def chen10_root (x : ℕ) : ℕ := Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ))
noncomputable def chen10_wM3 (x : ℕ) : ℕ := Nat.ceil ((chen10_D x : ℝ) ^ (2 / 3 : ℝ))

noncomputable def brunUpper {ι α : Type*} [Fintype ι] [DecidableEq α]
    (P : ι → Finset α) (w : α → ℝ) (r : ι → ℕ) : ℝ :=
  FareyBrun.box P w (fun j => 2 * r j)

noncomputable def brunWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (d : ℕ) : ℝ :=
  ∑ f ∈ (ErdosStraus.BrunHooley.choices P r).filter
      (fun f => ErdosStraus.BrunHooley.selectedProduct f = d),
    ErdosStraus.BrunHooley.sign f

noncomputable def brunLowerWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (d : ℕ) : ℝ :=
  let k := fun j => 2 * r j
  (1 - (Fintype.card ι : ℝ)) * brunWeights P k d +
    ∑ j, brunWeights P (Function.update k j (k j + 1)) d

noncomputable def rosserSieveVal (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
    (P1_set B_set P_prime_set : Finset ℕ) (w_b sign_ros : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ p₁ ∈ P1_set, ∑ d_b ∈ B_set, w_b d_b *
    ∑ s ∈ P_prime_set.powerset,
      have ps := s.sort (fun x1 x2 => x1 ≥ x2)
      if s.prod id < cap p₁ ∧
          ∀ i < ps.length, activeStep i = true →
            (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁ then
        sign_ros s.card *
          (if (d_b * (if use_p1 = true then p₁ else 1)) * s.prod id ∣ q then 1 else 0)
      else 0

def isE3 (z y q : ℕ) : Prop :=
  ∃ p1 p2 p3 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ Nat.Prime p3 ∧
    z ≤ p1 ∧ p1 ≤ y ∧ y < p2 ∧ p2 ≤ p3 ∧ q = p1 * p2 * p3

noncomputable def chen10_e3_V (y k : ℕ) : ℕ := Nat.floor ((y : ℝ) * (201 / 200 : ℝ) ^ k)
noncomputable def chen10_e3_K (x : ℕ) : ℕ := Nat.ceil (Real.log ((x : ℝ) + 2) / Real.log (201 / 200)) + 1

noncomputable def chen10_e3_a (x k m : ℕ) : ℝ :=
  if ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
      chen10_z x ≤ p₁ ∧ p₁ ≤ chen10_root x ∧
      chen10_e3_V (chen10_root x) k < p₂ ∧ p₂ ≤ chen10_e3_V (chen10_root x) (k + 1) ∧
      m = p₁ * p₂
  then 1 else 0

noncomputable def chen10_e3_b (x c k n : ℕ) : ℝ :=
  if sOf c ∣ n ∧ Nat.Prime (n / sOf c) ∧
      max (chen10_root x) (chen10_e3_V (chen10_root x) k) < n / sOf c
  then 1 else 0

noncomputable def chen10_S2_tail_a (X m : ℕ) : ℝ :=
  if Nat.Prime m ∧ P_cut_chen X < m ∧ m ≤ chen10_root (2 * X) then 1 else 0

noncomputable def chen10_S2_tail_b (X c n : ℕ) : ℝ :=
  if sOf c ∣ n ∧ ∀ q ∈ Finset.Ico 5 (chen10_z (2 * X)), Nat.Prime q → ¬ q ∣ (n / sOf c)
  then 1 else 0

def capacity {α : Type*} (w : α → ℕ) (D v : ℕ) : List α → Prop
  | [] => True
  | p :: ps => v * (w p) ^ 2 ≤ D ∧ capacity w D (v * w p) ps

end ChenBridge

open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple AnalyticNumberTheory.Sieve ChenBridge in
structure ChenGrhInputs where
  grh_C : ℝ
  grh_C_pos : 0 < grh_C
  grh_prog : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (q.totient : ℝ)| ≤
      grh_C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2
  chen_A1_lower : ∀ᶠ x : ℕ in atTop,
    ∀ P₁ : ℕ, (hP1 : 5 ≤ P₁) → P₁ ≤ Taske724d7d203de1af512de02c5_z x →
      let z := Taske724d7d203de1af512de02c5_z x
      let D := Nat.ceil ((z : ℝ) ^ chen_s0)
      (1 - chen_slack) ^ 3 * chen_a1 *
          sieveProductPrimeFactors (totientSieve P₁ z hP1) ≤
        BoundingSieve.mainSum (s := totientSieve P₁ z hP1)
          (lowerRosserWeight (prodPrimesIco P₁ z) D)
  chen_A2_upper : ∀ᶠ x : ℕ in atTop,
    ∀ P₁ : ℕ, (hP1 : 5 ≤ P₁) → (P₁ : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) →
      (∀ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
          (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime,
        P₁ ≤ yp_a2 x p ∧ yp_a2 x p ≤ Taske724d7d203de1af512de02c5_z x) ∧
      (∑ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z x)
          (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime,
        (1 / ((p : ℝ) - 1)) *
          BoundingSieve.mainSum (s := totientSieve P₁ (yp_a2 x p) hP1)
            (upperRosserWeight (prodPrimesIco P₁ (yp_a2 x p)) (Dp_a2 x p))) ≤
        (1 + chen_slack / 2) * chen_a2 *
          sieveProductPrimeFactors (totientSieve P₁ (Taske724d7d203de1af512de02c5_z x) hP1)
  chen_M3_upper : ∀ᶠ x : ℕ in atTop,
    ∀ P₁ : ℕ, (hP1 : 5 ≤ P₁) → (P₁ : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) →
      P₁ ≤ w_M3 x ∧ Taske724d7d203de1af512de02c5_z x ≤ w_M3 x ∧
      BoundingSieve.mainSum (s := totientSieve P₁ (w_M3 x) hP1)
          (upperRosserWeight (prodPrimesIco P₁ (w_M3 x)) (D_M3 x)) ≤
        (1 + chen_slack / 2) * (375 / 992 : ℝ) * Taske724d7d203de1af512de02c5_b3 *
          sieveProductPrimeFactors (totientSieve P₁ (Taske724d7d203de1af512de02c5_z x) hP1)
  chen_margin : ∀ e₁ C₃ : ℝ, 0 ≤ e₁ → e₁ ≤ 1 / 50000000 → 0 ≤ C₃ → C₃ ≤ 3636 / 10000 →
    (1 / 2000 : ℝ) ≤
      (1 - 3 * e₁) * (1 - chen_slack) ^ 3 * chen_a1 -
        (1 / 2 : ℝ) * (1 + 2 * e₁) * (1 + chen_slack / 2) * chen_a2 -
        (1 / 2 : ℝ) * (1 + 2 * e₁) * (1 + chen_slack / 2) * (375 / 992 : ℝ) *
          Taske724d7d203de1af512de02c5_b3 * C₃
  grh_prime_twisted : ∀ (L U q a : ℕ), 2 ≤ L → L ≤ U → 0 < q → Nat.Coprime a q → ∀ (β : ℝ),
    ‖(∑ p ∈ (Finset.Ioc L U).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), Ex ((p : ℝ) * β)) -
        (1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Ioc L U, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)‖ ≤
      ((2 + 2 * Real.pi * |β| * (U : ℝ)) * (2 * grh_C * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2) +
        (Nat.sqrt U : ℝ) * ((Nat.log 2 U : ℝ) + 1) * Real.log (U : ℝ)) / Real.log (L : ℝ)
  grh_triple_twisted : ∀ (M L₁ U₁ Q R₀ : ℕ), 1 ≤ M → 3 ≤ L₁ → L₁ ≤ U₁ → 1 ≤ Q → 1 ≤ R₀ → R₀ ≤ Q →
    ∀ (α : ℕ → ℝ), (∀ m, |α m| ≤ 1) →
    ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
      ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
        ‖∑ n ∈ Finset.Icc 1 (M * U₁),
          (Taske724d7d203de1af512de02c5_convSeq α
            (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖ ≤
      (1 + Real.log (Q : ℝ)) ^ 2 * ((Nat.log 2 Q : ℝ) + 1) *
        (Real.sqrt (2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ)) *
            (2 * (R₀ : ℝ) *
              (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                  4 * grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
                Real.log ((L₁ - 1 : ℕ) : ℝ)) +
              (Nat.log 2 Q : ℝ) + 2) +
          Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
              4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
              16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) *
            Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - L₁ + 1 : ℕ) : ℝ))
  minor_sieved_prime : ∀ (K_max : ℕ), ∀ᶠ X : ℕ in atTop,
    ∀ (D_ros D_b P₁ L_low U_hi c : ℕ) (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
      (P1_set B_set P_prime_set : Finset ℕ) (w_b sign_ros : ℕ → ℝ) (α : ℝ),
      ¬ IsMajorArc X α → c ∈ R18 → L_cut X ≤ L_low → L_low ≤ U_hi → U_hi ≤ 2 * X →
      0 < D_ros → 0 < D_b → 5 ≤ P₁ →
      (D_ros : ℝ) ≤ 2 * (2 * X : ℝ) ^ (496 / 1000 : ℝ) →
      (D_b : ℝ) ≤ (2 * X : ℝ) ^ (16 / 10000 : ℝ) →
      (if use_p1 = true then ∀ p₁ ∈ P1_set, Nat.Prime p₁ ∧ P₁ ≤ p₁ ∧ p₁ ≤ min D_ros (P_cut_chen X) else P1_set = {1}) →
      (∀ d_b ∈ B_set, 1 ≤ d_b ∧ d_b ≤ D_b ∧ ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < P₁) →
      (∀ d_b ∈ B_set, |w_b d_b| ≤ 1) →
      (∀ k : ℕ, |sign_ros k| ≤ 1) →
      (∀ p₁ ∈ P1_set, cap p₁ * (if use_p1 = true then p₁ else 1) ≤ D_ros) →
      (∀ p ∈ P_prime_set, Nat.Prime p ∧ P₁ ≤ p ∧ (if use_p1 = true then ∀ p₁ ∈ P1_set, p < p₁ else True)) →
      (∀ s ∈ P_prime_set.powerset, ∀ p₁ ∈ P1_set, s.prod id < cap p₁ →
        (let ps := s.sort (fun x1 x2 => x1 ≥ x2);
         ∀ i < ps.length, activeStep i = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁) →
        s.card ≤ K_max ∧ capacity id (cap p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2))) →
      ‖∑ q ∈ Finset.Ioc L_low U_hi,
          if Nat.Prime q ∧ Nat.ModEq 18 q c then
            (rosserSieveVal use_p1 activeStep cap P1_set B_set P_prime_set w_b sign_ros (q + 2) : ℂ) * Ex (α * (q : ℝ))
          else 0‖ ≤ (X : ℝ) ^ (1 - 52 / 1000000 : ℝ)
  minor_S2_tail : ∃ (K₀ : ℕ) (Cfin : ℝ), 100 ≤ K₀ ∧ 0 < Cfin ∧
    ∀ᶠ X : ℕ in atTop,
      ∀ (P₁ D_ros D_b wM3 : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
        P₁ = chen10_P1 (2 * X) → wM3 = chen10_wM3 (2 * X) → D_ros = chen10_D (2 * X) → D_b = chen10_Db (2 * X) →
        (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
        Pairwise (fun j k => Disjoint (P j) (P k)) →
        (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
          (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ Cfin * (P₁ : ℝ) ^ 29) →
        ∀ (L_low U_hi c : ℕ) (α : ℝ),
          ¬ IsMajorArc X α → c ∈ R18 → L_cut X ≤ L_low → L_low ≤ U_hi → U_hi ≤ 2 * X →
          ‖∑ p ∈ Finset.Ioc L_low U_hi,
              if Nat.ModEq 18 p c then
                (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
                  if m * n = p + 2 then
                    (chen10_S2_tail_a X m : ℂ) * (chen10_S2_tail_b X c n : ℂ) *
                      ((brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                        ∑ d ∈ (prodPrimesIco P₁ wM3).divisors,
                          if d ∣ p then MathlibNt.SieveTheory.LinearSieve.upperRosserWeight (prodPrimesIco P₁ wM3) D_ros d else 0 : ℝ) : ℂ)
                  else 0) * Ex (α * (p : ℝ))
              else 0‖ ≤ (X : ℝ) ^ (1 - 56 / 1000000 : ℝ)
  minor_S3 : ∃ (K₀ : ℕ) (Cfin : ℝ), 100 ≤ K₀ ∧ 0 < Cfin ∧
    ∀ᶠ X : ℕ in atTop,
      ∀ (P₁ D_ros D_b wM3 : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
        P₁ = chen10_P1 (2 * X) → wM3 = chen10_wM3 (2 * X) → D_ros = chen10_D (2 * X) → D_b = chen10_Db (2 * X) →
        (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
        Pairwise (fun j k => Disjoint (P j) (P k)) →
        (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
          (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ Cfin * (P₁ : ℝ) ^ 29) →
        ∀ (L_low U_hi c : ℕ) (α : ℝ),
          ¬ IsMajorArc X α → c ∈ R18 → L_cut X ≤ L_low → L_low ≤ U_hi → U_hi ≤ 2 * X →
          ‖∑ k ∈ Finset.range (chen10_e3_K (2 * X)), ∑ p ∈ Finset.Ioc L_low U_hi,
              if Nat.ModEq 18 p c then
                (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
                  if m * n = p + 2 then
                    (chen10_e3_a (2 * X) k m : ℂ) * (chen10_e3_b (2 * X) c k n : ℂ) *
                      ((brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                        ∑ d ∈ (prodPrimesIco P₁ wM3).divisors,
                          if d ∣ p then MathlibNt.SieveTheory.LinearSieve.upperRosserWeight (prodPrimesIco P₁ wM3) D_ros d else 0 : ℝ) : ℂ)
                  else 0) * Ex (α * (p : ℝ))
              else 0‖ ≤ (X : ℝ) ^ (1 - 56 / 1000000 : ℝ)
  brun_upper_Bset : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (P₁ D_b : ℕ) (Cfin : ℝ),
    (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
    Pairwise (fun j k => Disjoint (P j) (P k)) →
    (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
      (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ Cfin * (P₁ : ℝ) ^ 29) →
    Cfin * (P₁ : ℝ) ^ 29 ≤ (D_b : ℝ) →
    ∀ {q : ℕ}, 0 < q →
    brunUpper P (fun p => if p ∣ q then (1 : ℝ) else 0) r =
      ∑ d ∈ (Finset.Icc 1 D_b).filter (fun d => d ∣ prodPrimesIco 5 P₁),
        if d ∣ q then brunWeights P (fun j => 2 * r j) d else 0
  brun_lower_Bset : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (P₁ D_b : ℕ) (Cfin : ℝ),
    (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
    Pairwise (fun j k => Disjoint (P j) (P k)) →
    (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
      (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ Cfin * (P₁ : ℝ) ^ 29) →
    Cfin * (P₁ : ℝ) ^ 29 ≤ (D_b : ℝ) →
    ∀ {q : ℕ}, 0 < q →
    FareyBrun.lower P (fun p => if p ∣ q then (1 : ℝ) else 0) r =
      ∑ d ∈ (Finset.Icc 1 D_b).filter (fun d => d ∣ prodPrimesIco 5 P₁),
        if d ∣ q then brunLowerWeights P r d else 0
  rosser_bridge : ∀ (P₁ D_b s_div q : ℕ) (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
    (P1_set P_prime_set : Finset ℕ) (w_b : ℕ → ℝ) (c_brun : ℝ),
    5 ≤ P₁ → q = s_div * (q / s_div) → (∀ p : ℕ, p ∣ s_div → Nat.Prime p → p < 5) →
    (if use_p1 = true then ∀ p₁ ∈ P1_set, Nat.Prime p₁ ∧ P₁ ≤ p₁ else P1_set = {1}) →
    (∀ p ∈ P_prime_set, Nat.Prime p ∧ P₁ ≤ p ∧ (if use_p1 = true then ∀ p₁ ∈ P1_set, p < p₁ else True)) →
    let B_set := (Finset.Icc 1 D_b).filter (fun d => d ∣ prodPrimesIco 5 P₁)
    let sign_ros : ℕ → ℝ := fun k => if Even k then 1 else -1
    c_brun * rosserSieveVal use_p1 activeStep cap P1_set B_set P_prime_set w_b sign_ros q =
      ∑ p₁ ∈ P1_set,
        (if use_p1 = true then (if p₁ ∣ q / s_div then (1 : ℝ) else 0) else 1) *
        (c_brun * ∑ d_b ∈ B_set, if d_b ∣ q / s_div then w_b d_b else 0) *
        (∑ s ∈ P_prime_set.powerset,
          have ps := s.sort (fun x1 x2 => x1 ≥ x2)
          if s.prod id < cap p₁ ∧
              ∀ i < ps.length, activeStep i = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁ then
            sign_ros s.card * (if s.prod id ∣ q / s_div then 1 else 0)
          else 0)

section Step3BrunSieve

open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley FareyBrun ChenBridge

lemma prod_le_prod_nn {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hag (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) (ha0.trans hag)

lemma euler_product_lower_tight {α : Type*} (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1 / 10000) (H : ℝ)
    (hSum : (∑ p ∈ P, w p) ≤ H) :
    Real.exp (-(10001 / 10000 : ℝ) * H) ≤ ∏ p ∈ P, (1 - w p) := by
  have hpoint : ∀ p ∈ P, Real.exp (-(10001 / 10000 : ℝ) * w p) ≤ 1 - w p := fun p hp => by
    have hwp := hw p hp
    have hpos : 0 < 1 - w p := by linarith [hwp.2]
    let x : ℝ := (10001 / 10000 : ℝ) * w p
    have hx0 : 0 ≤ x := mul_nonneg (by norm_num) hwp.1
    have hexp_ge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
      have hs := Real.sum_le_exp_of_nonneg hx0 3
      simpa [Finset.sum_range_succ, Nat.factorial] using hs
    have hpoly : (1 : ℝ) ≤ (1 - w p) * (1 + x + x ^ 2 / 2) := by
      dsimp [x]
      have hsq : w p ^ 2 ≤ w p * (1 / 10000) := by nlinarith [hwp.1, hwp.2]
      have hcb : w p ^ 3 ≥ 0 := pow_nonneg hwp.1 3
      nlinarith
    have hmul : (1 : ℝ) ≤ (1 - w p) * Real.exp x :=
      hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge hpos.le)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-x)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul2
    simpa [x, neg_mul] using hmul2
  calc Real.exp (-(10001 / 10000 : ℝ) * H)
      ≤ Real.exp (∑ p ∈ P, -(10001 / 10000 : ℝ) * w p) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        linarith
    _ = ∏ p ∈ P, Real.exp (-(10001 / 10000 : ℝ) * w p) := Real.exp_sum _ _
    _ ≤ ∏ p ∈ P, (1 - w p) := prod_le_prod_nn P _ _ (fun _ _ => (Real.exp_pos _).le) hpoint

private lemma tel_inv_Icc' (M : ℕ) (hM : 4 ≤ M) :
    ∑ p ∈ Finset.Icc 5 M, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) = 1 / 4 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by decide : ¬ 5 ≤ 4), Finset.sum_empty]
    norm_num
  | succ k hk ih =>
    have hsplit : Finset.Icc 5 (k + 1) = insert (k + 1) (Finset.Icc 5 k) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk0, hk10]
    ring

private lemma sum_inv_mul_sub_one_le' {s : Finset ℕ} (hs : ∀ p ∈ s, 5 ≤ p) :
    ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 4 := by
  by_cases hne : s.Nonempty
  · let M := s.sup' hne id
    have hsub : s ⊆ Finset.Icc 5 M := fun p hp =>
      Finset.mem_Icc.mpr ⟨hs p hp, Finset.le_sup' id hp⟩
    have hle : ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ p ∈ Finset.Icc 5 M, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      exact div_nonneg zero_le_one (by nlinarith)
    have htel : ∑ p ∈ Finset.Icc 5 M, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 4 := by
      have hterm : ∀ p ∈ Finset.Icc 5 M,
          (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := fun p hp => by
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hpm1]; ring
      rw [Finset.sum_congr rfl hterm]
      obtain ⟨p₀, hp₀⟩ := hne
      have hm5 : 5 ≤ M := (hs p₀ hp₀).trans (Finset.le_sup' id hp₀)
      rw [tel_inv_Icc' M (by omega)]
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      linarith [div_pos one_pos hMpos]
    exact hle.trans htel
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; norm_num

private lemma nat_interval_cut_cover' (cut : ℕ → ℕ) (p : ℕ) :
    ∀ m : ℕ, cut m + 1 ≤ p → p < cut 0 + 1 →
      ∃ j < m, cut (j + 1) + 1 ≤ p ∧ p < cut j + 1
  | 0, h0, hlt0 => by omega
  | m + 1, hm1, h0 =>
    if hm : cut m + 1 ≤ p then
      let ⟨j, hj, h1, h2⟩ := nat_interval_cut_cover' cut p m hm h0
      ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    else ⟨m, Nat.lt_succ_self m, hm1, by omega⟩

private lemma block_sum_inv_le_of_steps (K₀ : ℕ) (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b →
      (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (hi1 B : ℕ) (hBK : K₀ ≤ B) (t₀ : ℕ) :
    ∀ s : ℕ, ∑ p ∈ (Finset.Ico (max B (DraftStage1.iterFourFifth (t₀ + s) hi1) + 1)
        (max B (DraftStage1.iterFourFifth t₀ hi1) + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
      (s : ℝ) / 4 := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc t₀ s 1]
    let a := max B (DraftStage1.iterFourFifth (t₀ + s + 1) hi1)
    let m := max B (DraftStage1.iterFourFifth (t₀ + s) hi1)
    let b := max B (DraftStage1.iterFourFifth t₀ hi1)
    have ham : a ≤ m := max_le_max_left B (DraftStage1.iterFourFifth_antitone hi1 (t₀ + s))
    have hmb : m ≤ b := max_le_max_left B (DraftStage1.iterFourFifth_le_of_le (by omega))
    have hsub : (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime ⊆
        (Finset.Ico (a + 1) (m + 1)).filter Nat.Prime ∪
        (Finset.Ico (m + 1) (b + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hp ⊢
      by_cases hpm : p < m + 1
      · exact Or.inl ⟨⟨hp.1.1, hpm⟩, hp.2⟩
      · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have h1 : ∑ p ∈ (Finset.Ico (a + 1) (m + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4 := by
      apply hMK a m (le_trans hBK (le_max_left _ _)) ham
      have hlt := DraftStage1.iterFourFifth_lt_succ_rpow hi1 (t₀ + s)
      have ha1 : (B : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
        have ha_ge : B ≤ a := le_max_left _ _
        have hge1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + 1)
        exact (by exact_mod_cast (by omega : B ≤ a + 1) : (B : ℝ) ≤ ((a + 1 : ℕ) : ℝ)).trans
          ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)))
      have ha2 : (DraftStage1.iterFourFifth (t₀ + s) hi1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
        refine hlt.le.trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
        exact_mod_cast (Nat.add_le_add_right (le_max_right B _) 1)
      change ((max B (DraftStage1.iterFourFifth (t₀ + s) hi1) : ℕ) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)
      rw [Nat.cast_max]; exact max_le ha1 ha2
    have hdisj_am : Disjoint ((Finset.Ico (a + 1) (m + 1)).filter Nat.Prime)
        ((Finset.Ico (m + 1) (b + 1)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp1 hp2; omega
    have hle_sum : ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤
        (∑ p ∈ (Finset.Ico (a + 1) (m + 1)).filter Nat.Prime, (1 : ℝ) / p) +
        (∑ p ∈ (Finset.Ico (m + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p) := by
      rw [← Finset.sum_union hdisj_am]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ p ∈ (Finset.Ico (m + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ (s : ℝ) / 4 := ih
    push_cast
    linarith

private lemma exp_bound_12625 : Real.exp ((10001 / 10000 : ℝ) * (5 / 4 : ℝ)) ≤ 4 := by
  have h1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp (250125 / 1000000 : ℝ) ≤ 1 / (1 - (250125 / 1000000 : ℝ)) := by
    have hpos : (0 : ℝ) < 1 - 250125 / 1000000 := by norm_num
    have htan := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(250125 / 1000000 : ℝ)))
      (Real.exp_pos (250125 / 1000000 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htan
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have heq : (10001 / 10000 : ℝ) * (5 / 4 : ℝ) = 1 + (250125 / 1000000 : ℝ) := by norm_num
  rw [heq, Real.exp_add]
  nlinarith [Real.exp_pos (250125 / 1000000 : ℝ)]

private lemma exp_bound_15015 : Real.exp ((10001 / 10000 : ℝ) * (6 / 4 : ℝ)) ≤ 5 := by
  have h1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have hhalf : ∀ x : ℝ, 0 ≤ x → x < 1 → Real.exp x ≤ 1 / (1 - x) := fun x _ hx1 => by
    have hpos : 0 < 1 - x := by linarith
    have htan := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htan
    exact (le_div_iff₀ hpos).mpr (by linarith)
  have h2 := hhalf (250075 / 1000000 : ℝ) (by norm_num) (by norm_num)
  have heq : (10001 / 10000 : ℝ) * (6 / 4 : ℝ) = 1 + (250075 / 1000000 : ℝ) + (250075 / 1000000 : ℝ) := by
    norm_num
  rw [heq, Real.exp_add, Real.exp_add]
  have hp : 0 ≤ Real.exp (250075 / 1000000 : ℝ) := (Real.exp_pos _).le
  have hp1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2' : Real.exp (250075 / 1000000 : ℝ) ≤ 4 / 3 + 1 / 1000 := h2.trans (by norm_num)
  calc Real.exp 1 * Real.exp (250075 / 1000000 : ℝ) * Real.exp (250075 / 1000000 : ℝ)
      ≤ (272 / 100 : ℝ) * (4 / 3 + 1 / 1000) * (4 / 3 + 1 / 1000) := by
        exact mul_le_mul (mul_le_mul h1.le h2' hp (by norm_num)) h2' hp (by norm_num)
    _ ≤ 5 := by norm_num

structure ChenBrunPart (lo hi : ℕ) where
  K₀ : ℕ
  hK₀ : 10000 ≤ K₀
  Cfin : ℝ
  hCfin_pos : 0 < Cfin
  ι : Type
  [fintype_ι : Fintype ι]
  [decEq_ι : DecidableEq ι]
  P : ι → Finset ℕ
  r : ι → ℕ
  exp_bd : ℕ
  step_cap : ι → ℝ
  e_tail : ℝ
  e_dvd : ℝ
  he_tail_nn : 0 ≤ e_tail
  he_dvd_nn : 0 ≤ e_dvd
  hprime : ∀ i, ∀ p ∈ P i, Nat.Prime p ∧ lo ≤ p ∧ p < hi ∧ 5 ≤ p
  hdisj : Pairwise (fun i₁ i₂ => Disjoint (P i₁) (P i₂))
  hcover : ∀ p ∈ Finset.Ico lo hi, Nat.Prime p → ∃ i, p ∈ P i
  hr_small_or_gt : ∀ i, ((P i).card ≤ 1 ∧ 6 ≤ r i) ∨ (∀ p ∈ P i, K₀ < p)
  hblock_sum : ∀ i, ∑ p ∈ P i, (1 : ℝ) / p ≤ step_cap i
  htail : ∑ i, (∑ p ∈ P i, (1 : ℝ) / p) ^ (2 * r i + 1) / ((2 * r i + 1).factorial : ℝ) /
    (∏ p ∈ P i, (1 - (1 : ℝ) / p)) ≤ e_tail
  hdvd_err : ∑ i, (if 2 ≤ (P i).card ∨ r i ≠ 6 then
    2 * (∑ p ∈ P i, (10002 / 10000 : ℝ) / p) ^ (2 * r i + 1) / ((2 * r i + 1).factorial : ℝ)
    else 0) ≤ e_dvd
  hprod_le : ∀ f ∈ ErdosStraus.BrunHooley.choices P (fun i => 2 * r i + 1),
    (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ Cfin * (hi : ℝ) ^ exp_bd

instance {lo hi : ℕ} (bp : ChenBrunPart lo hi) : Fintype bp.ι := bp.fintype_ι
instance {lo hi : ℕ} (bp : ChenBrunPart lo hi) : DecidableEq bp.ι := bp.decEq_ι

private lemma smallPrimes_tail_le (lo hi B : ℕ) (hlo5 : 5 ≤ lo) :
    let smallPrimes := (Finset.Ico lo (min hi (B + 1))).filter Nat.Prime
    ∑ q : {p : ℕ // p ∈ smallPrimes},
      ((1 : ℝ) / q.1) ^ 13 / (Nat.factorial 13 : ℝ) / (1 - (1 : ℝ) / q.1) ≤ 1 / 10 ^ 17 := by
  intro smallPrimes
  have hterm : ∀ q : {p : ℕ // p ∈ smallPrimes},
      ((1 : ℝ) / q.1) ^ 13 / (Nat.factorial 13 : ℝ) / (1 - (1 : ℝ) / q.1) ≤
        (1 / 10 ^ 17 : ℝ) * (1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1))) := fun q => by
    have hq5 : 5 ≤ q.1 := le_trans hlo5 (Finset.mem_Ico.mp (Finset.mem_filter.mp q.2).1).1
    have hq5r : (5 : ℝ) ≤ q.1 := by exact_mod_cast hq5
    have hq0 : (q.1 : ℝ) ≠ 0 := by linarith
    have hqm1 : (q.1 : ℝ) - 1 ≠ 0 := by linarith
    have h1mq : 1 - 1 / (q.1 : ℝ) = ((q.1 : ℝ) - 1) / q.1 := by field_simp [hq0]
    rw [h1mq]
    have hfact : ((Nat.factorial 13 : ℕ) : ℝ) = 6227020800 := by norm_num [Nat.factorial]
    rw [hfact]
    have hdiv_eq : (1 / (q.1 : ℝ)) ^ 13 / 6227020800 / (((q.1 : ℝ) - 1) / q.1) =
        (1 / ((q.1 : ℝ) ^ 11 * 6227020800)) * (1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1))) := by
      field_simp [hq0, hqm1]
    rw [hdiv_eq]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg zero_le_one (by nlinarith))
    have hq11 : (5 : ℝ) ^ 11 ≤ (q.1 : ℝ) ^ 11 := pow_le_pow_left₀ (by positivity) hq5r 11
    have hden : (10 ^ 17 : ℝ) ≤ (q.1 : ℝ) ^ 11 * 6227020800 := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  calc ∑ q : {p : ℕ // p ∈ smallPrimes}, _
      ≤ ∑ q : {p : ℕ // p ∈ smallPrimes}, (1 / 10 ^ 17 : ℝ) * (1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1))) :=
        Finset.sum_le_sum fun q _ => hterm q
    _ = (1 / 10 ^ 17 : ℝ) * ∑ p ∈ smallPrimes, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [← Finset.mul_sum]; congr 1; rw [Finset.univ_eq_attach]
        exact Finset.sum_attach smallPrimes fun p => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
    _ ≤ (1 / 10 ^ 17 : ℝ) * (1 / 4) := by
        refine mul_le_mul_of_nonneg_left (sum_inv_mul_sub_one_le' fun p hp => ?_) (by norm_num)
        exact le_trans hlo5 (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    _ ≤ 1 / 10 ^ 17 := by norm_num

noncomputable def mk_chenBrunPart
    (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (stepStart : ℕ → ℕ) (r_fn : ℕ → ℕ) (J_fn : ℕ → ℕ) (exp_bd : ℕ) (e_tail_lg e_dvd : ℝ)
    (hs0 : stepStart 0 = 0)
    (hs_mono : Monotone stepStart)
    (hs_term : ∀ hi1, 4 * Nat.log 2 hi1 + 10 ≤ stepStart (J_fn hi1))
    (hr_sum : ∀ J, ∑ j ∈ Finset.range J,
      (2 * (r_fn j : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j ≤ (exp_bd : ℝ))
    (he_tail_fn : ∀ J, ∑ j ∈ Finset.range J,
      (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) /
        Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ≤ e_tail_lg)
    (he_dvd_fn : ∀ J, ∑ j ∈ Finset.range J,
      2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) ≤ e_dvd)
    (he_tail_nn : 0 ≤ e_tail_lg) (he_dvd_nn : 0 ≤ e_dvd)
    (lo hi : ℕ) (hlo5 : 5 ≤ lo) (hlohi : lo ≤ hi) : ChenBrunPart lo hi := by
  let hi1 : ℕ := max 1 (hi - 1)
  let B : ℕ := max (lo - 1) K₀
  let J : ℕ := if hi ≤ B + 1 then 0 else J_fn hi1
  let mcut : ℕ → ℕ := fun j => max B (DraftStage1.iterFourFifth (stepStart j) hi1)
  let smallPrimes : Finset ℕ := (Finset.Ico lo (min hi (B + 1))).filter Nat.Prime
  let Cfin : ℝ := ∏ p ∈ (Finset.Icc 5 K₀).filter Nat.Prime, (p : ℝ) ^ 13
  have hCfin_pos : 0 < Cfin := Finset.prod_pos fun p hp =>
    pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) 13
  let ι := {p : ℕ // p ∈ smallPrimes} ⊕ Fin J
  let P : ι → Finset ℕ := Sum.elim (fun q => ({q.1} : Finset ℕ))
    (fun j => (Finset.Ico (mcut (j.1 + 1) + 1) (mcut j.1 + 1)).filter Nat.Prime)
  let r : ι → ℕ := Sum.elim (fun _ => 6) (fun j => r_fn j.1)
  let step_cap : ι → ℝ := Sum.elim (fun q => (1 : ℝ) / (q.1 : ℝ))
    (fun j => ((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4)
  have hmcut_le : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → mcut j₂ ≤ mcut j₁ := fun h =>
    max_le_max_left B (DraftStage1.iterFourFifth_le_of_le (hs_mono h))
  have hblock_sum_pf : ∀ i, ∑ p ∈ P i, (1 : ℝ) / p ≤ step_cap i := fun i => by
    rcases i with q | j
    · simp [P, step_cap]
    · simp only [P, Sum.elim_inr, step_cap]
      have hstep_eq : stepStart (j.1 + 1) = stepStart j.1 + (stepStart (j.1 + 1) - stepStart j.1) :=
        (Nat.add_sub_of_le (hs_mono (Nat.le_succ j.1))).symm
      have hsub := block_sum_inv_le_of_steps K₀ hMK
        hi1 B (le_max_right _ _) (stepStart j.1) (stepStart (j.1 + 1) - stepStart j.1)
      rwa [← hstep_eq] at hsub
  have hr_gt_pf : ∀ i, ((P i).card ≤ 1 ∧ 6 ≤ r i) ∨ (∀ p ∈ P i, K₀ < p) := fun i => by
    rcases i with q | j
    · left; simp [P, r]
    · right; intro p hp
      simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp
      have hB : K₀ ≤ mcut (j.1 + 1) := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
  have hdisj_pf : Pairwise (fun i₁ i₂ => Disjoint (P i₁) (P i₂)) := by
    intro i₁ i₂ hne
    rcases i₁ with q₁ | j₁ <;> rcases i₂ with q₂ | j₂
    · have hne' : q₁.1 ≠ q₂.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
      simp [P, hne']
    · simp only [P, Sum.elim_inl, Sum.elim_inr, Finset.disjoint_singleton_left,
        Finset.mem_filter, Finset.mem_Ico]
      have hq₁ := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp q₁.2).1).2 (min_le_right _ _)
      have hB_le : B ≤ mcut (j₂.1 + 1) := le_max_left _ _
      omega
    · simp only [P, Sum.elim_inr, Sum.elim_inl, Finset.disjoint_singleton_right,
        Finset.mem_filter, Finset.mem_Ico]
      have hq₂ := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp q₂.2).1).2 (min_le_right _ _)
      have hB_le : B ≤ mcut (j₁.1 + 1) := le_max_left _ _
      omega
    · have hne' : j₁.1 ≠ j₂.1 := fun h => hne (congrArg Sum.inr (Fin.ext h))
      rw [Finset.disjoint_left]; intro p hp₁ hp₂
      simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hle : mcut j₂.1 ≤ mcut (j₁.1 + 1) := hmcut_le (Nat.succ_le_of_lt hlt); omega
      · have hle : mcut j₁.1 ≤ mcut (j₂.1 + 1) := hmcut_le (Nat.succ_le_of_lt hlt); omega
  refine ⟨K₀, hK₀, Cfin, hCfin_pos, ι, P, r, exp_bd, step_cap,
    1 / 10 ^ 17 + e_tail_lg, e_dvd, by positivity, he_dvd_nn, ?_, hdisj_pf, ?_, hr_gt_pf, hblock_sum_pf, ?_, ?_, ?_⟩
  · -- hprime
    intro i p hp
    rcases i with q | j
    · simp only [P, Sum.elim_inl, Finset.mem_singleton] at hp; subst hp
      have hq := q.2; simp only [smallPrimes, Finset.mem_filter, Finset.mem_Ico] at hq
      exact ⟨hq.2, hq.1.1, lt_of_lt_of_le hq.1.2 (min_le_left _ _), le_trans hlo5 hq.1.1⟩
    · simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp
      have hnot : ¬ hi ≤ B + 1 := by
        by_contra hc; simp [J, hc] at j; exact Fin.elim0 j
      have hmcut_hi1 : mcut j.1 ≤ hi1 :=
        max_le (by omega) (DraftStage1.iterFourFifth_le_self hi1 (stepStart j.1))
      have hB_le : B ≤ mcut (j.1 + 1) := le_max_left _ _
      exact ⟨hp.2, by omega, by omega, by omega⟩
  · -- hcover
    intro p hpI hpp
    rw [Finset.mem_Ico] at hpI
    by_cases hltB : p < B + 1
    · exact ⟨Sum.inl ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpI.1, lt_min hpI.2 hltB⟩, hpp⟩⟩, by simp [P]⟩
    · have hnot : ¬ hi ≤ B + 1 := by omega
      have hJeq : J = J_fn hi1 := by dsimp [J]; simp [hnot]
      have hcut0 : mcut 0 = hi1 := by dsimp [mcut]; rw [hs0, DraftStage1.iterFourFifth]; omega
      have hcutJ : mcut J = B := by
        dsimp [mcut]; rw [hJeq]
        have ht := (DraftStage1.iterFourFifth_le_of_le (hs_term hi1)).trans (DraftStage1.iterFourFifth_terminates hi1)
        exact max_eq_left (by omega)
      obtain ⟨j, hj, h1, h2⟩ := nat_interval_cut_cover' mcut p J (by rw [hcutJ]; omega) (by rw [hcut0]; omega)
      exact ⟨Sum.inr ⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hpp⟩⟩
  · -- htail
    rw [Fintype.sum_sum_type]
    have hsm := smallPrimes_tail_le lo hi B hlo5
    have hsm' : ∑ q : {p : ℕ // p ∈ smallPrimes},
        (∑ p ∈ P (Sum.inl q), (1 : ℝ) / p) ^ (2 * r (Sum.inl q) + 1) / ((2 * r (Sum.inl q) + 1).factorial : ℝ) /
          (∏ p ∈ P (Sum.inl q), (1 - (1 : ℝ) / p)) ≤ 1 / 10 ^ 17 := by
      simpa [P, r] using hsm
    have hlg : ∑ j : Fin J,
        (∑ p ∈ P (Sum.inr j), (1 : ℝ) / p) ^ (2 * r (Sum.inr j) + 1) / ((2 * r (Sum.inr j) + 1).factorial : ℝ) /
          (∏ p ∈ P (Sum.inr j), (1 - (1 : ℝ) / p)) ≤ e_tail_lg := by
      have hterm : ∀ j : Fin J,
          (∑ p ∈ P (Sum.inr j), (1 : ℝ) / p) ^ (2 * r (Sum.inr j) + 1) / ((2 * r (Sum.inr j) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inr j), (1 - (1 : ℝ) / p)) ≤
            (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4) ^ (2 * r_fn j.1 + 1) /
              ((2 * r_fn j.1 + 1).factorial : ℝ) /
              Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4)) := fun j => by
        have hsum_j := hblock_sum_pf (Sum.inr j)
        simp only [step_cap, Sum.elim_inr] at hsum_j
        have hsum_nn : 0 ≤ ∑ p ∈ P (Sum.inr j), (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
        have hB : K₀ ≤ mcut (j.1 + 1) := le_trans (le_max_right _ _) (le_max_left _ _)
        have hw_j : ∀ p ∈ P (Sum.inr j), 0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 / 10000 := fun p hp => by
          simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp
          have hp_ge : 10000 ≤ p := by omega
          exact ⟨by positivity, by
            rw [one_div_le (by exact_mod_cast (by omega : 0 < p)) (by norm_num)]
            norm_num; exact_mod_cast hp_ge⟩
        have hprod_ge := euler_product_lower_tight (P (Sum.inr j)) (fun p => (1 : ℝ) / p) hw_j
          (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4) hsum_j
        have hnum_le : (∑ p ∈ P (Sum.inr j), (1 : ℝ) / p) ^ (2 * r_fn j.1 + 1) / ((2 * r_fn j.1 + 1).factorial : ℝ) ≤
            (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4) ^ (2 * r_fn j.1 + 1) / ((2 * r_fn j.1 + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hsum_nn hsum_j _) (by positivity)
        have hprod_pos : 0 < Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4)) :=
          Real.exp_pos _
        calc _ ≤ (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4) ^ (2 * r_fn j.1 + 1) / ((2 * r_fn j.1 + 1).factorial : ℝ) /
              (∏ p ∈ P (Sum.inr j), (1 - (1 : ℝ) / p)) :=
              div_le_div_of_nonneg_right hnum_le (Finset.prod_nonneg fun p hp => by linarith [(hw_j p hp).2])
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hprod_pos hprod_ge
      calc _ ≤ ∑ j : Fin J, (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4) ^ (2 * r_fn j.1 + 1) /
              ((2 * r_fn j.1 + 1).factorial : ℝ) /
              Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4)) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ∑ j ∈ Finset.range J, (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) /
              ((2 * r_fn j + 1).factorial : ℝ) /
              Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) :=
            Fin.sum_univ_eq_sum_range (fun j => (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) /
              ((2 * r_fn j + 1).factorial : ℝ) /
              Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4))) J
        _ ≤ e_tail_lg := he_tail_fn J
    exact add_le_add hsm' hlg
  · -- hdvd_err
    rw [Fintype.sum_sum_type]
    have hsm0 : ∑ q : {p : ℕ // p ∈ smallPrimes}, (if 2 ≤ (P (Sum.inl q)).card ∨ r (Sum.inl q) ≠ 6 then
        2 * (∑ p ∈ P (Sum.inl q), (10002 / 10000 : ℝ) / p) ^ (2 * r (Sum.inl q) + 1) / ((2 * r (Sum.inl q) + 1).factorial : ℝ)
        else 0) = 0 := Finset.sum_eq_zero fun q _ => by simp [P, r]
    rw [hsm0, zero_add]
    have hlg : ∑ j : Fin J, (if 2 ≤ (P (Sum.inr j)).card ∨ r (Sum.inr j) ≠ 6 then
        2 * (∑ p ∈ P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * r (Sum.inr j) + 1) / ((2 * r (Sum.inr j) + 1).factorial : ℝ)
        else 0) ≤ e_dvd := by
      have hterm : ∀ j : Fin J, (if 2 ≤ (P (Sum.inr j)).card ∨ r (Sum.inr j) ≠ 6 then
            2 * (∑ p ∈ P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * r (Sum.inr j) + 1) / ((2 * r (Sum.inr j) + 1).factorial : ℝ)
            else 0) ≤
          2 * ((10002 / 10000 : ℝ) * (((stepStart (j.1 + 1) - stepStart j.1 : ℕ) : ℝ) / 4)) ^ (2 * r_fn j.1 + 1) /
            ((2 * r_fn j.1 + 1).factorial : ℝ) := fun j => by
        have hsum_j := hblock_sum_pf (Sum.inr j)
        simp only [step_cap, Sum.elim_inr] at hsum_j
        have hsum_rw : ∑ p ∈ P (Sum.inr j), (10002 / 10000 : ℝ) / p =
            (10002 / 10000 : ℝ) * ∑ p ∈ P (Sum.inr j), (1 : ℝ) / p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        have hnn : 0 ≤ ∑ p ∈ P (Sum.inr j), (10002 / 10000 : ℝ) / p :=
          Finset.sum_nonneg fun _ _ => by positivity
        split_ifs
        · simp only [r, Sum.elim_inr]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hnn (by rw [hsum_rw]; exact mul_le_mul_of_nonneg_left hsum_j (by norm_num)) _)
            (by norm_num)) (by positivity)
        · positivity
      calc _ ≤ ∑ j : Fin J, _ := Finset.sum_le_sum fun j _ => hterm j
        _ = ∑ j ∈ Finset.range J,
              2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
                ((2 * r_fn j + 1).factorial : ℝ) :=
            Fin.sum_univ_eq_sum_range (fun j =>
              2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
                ((2 * r_fn j + 1).factorial : ℝ)) J
        _ ≤ e_dvd := he_dvd_fn J
    exact hlg
  · -- hprod_le
    intro f hf
    rw [mem_choices] at hf
    unfold selectedProduct
    have hdisj_f : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (f i₁) (f i₂) := fun i₁ i₂ hne => by
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      exact Finset.disjoint_left.mp (hdisj_pf hne) ((hf i₁).1 hp1) ((hf i₂).1 hp2)
    have hsel_eq : selected f = Finset.univ.biUnion f := rfl
    rw [hsel_eq, Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hdisj_f i₁ i₂ hne), Fintype.prod_sum_type]
    have hsm_sub : smallPrimes ⊆ (Finset.Icc 5 K₀).filter Nat.Prime := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Ico] at hp
      have hnot_big : lo - 1 ≤ K₀ := by
        by_contra hbig
        have hBeq : B = lo - 1 := max_eq_left (by omega)
        have : min hi (B + 1) ≤ lo := min_le_of_right_le (by omega)
        omega
      have hBeqK : B = K₀ := max_eq_right hnot_big
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hlo5 hp.1.1, by omega⟩, hp.2⟩
    have hsm_prod : (∏ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ))) ≤ Cfin := by
      have hterm : ∀ q : {p : ℕ // p ∈ smallPrimes},
          (∏ p ∈ f (Sum.inl q), (p : ℝ)) ≤ (q.1 : ℝ) ^ 13 := fun q => by
        have hqsub : f (Sum.inl q) ⊆ ({q.1} : Finset ℕ) := (hf (Sum.inl q)).1
        have hq1 : (1 : ℝ) ≤ q.1 := by
          have := (Finset.mem_Ico.mp (Finset.mem_filter.mp q.2).1).1
          exact_mod_cast le_trans (by omega : 1 ≤ lo) this
        rcases Finset.subset_singleton_iff.mp hqsub with h0 | h1
        · rw [h0, Finset.prod_empty]; exact one_le_pow₀ hq1
        · rw [h1, Finset.prod_singleton]
          calc (q.1 : ℝ) = (q.1 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (q.1 : ℝ) ^ 13 := pow_le_pow_right₀ hq1 (by decide)
      calc (∏ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ)))
          ≤ ∏ q : {p : ℕ // p ∈ smallPrimes}, (q.1 : ℝ) ^ 13 :=
            prod_le_prod_nn _ _ _ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (fun q _ => hterm q)
        _ = ∏ p ∈ smallPrimes, (p : ℝ) ^ 13 := by
            rw [Finset.univ_eq_attach]; exact Finset.prod_attach smallPrimes fun p => (p : ℝ) ^ 13
        _ ≤ Cfin := by
            have hprod_split : (∏ p ∈ (Finset.Icc 5 K₀).filter Nat.Prime \ smallPrimes, (p : ℝ) ^ 13) *
                (∏ p ∈ smallPrimes, (p : ℝ) ^ 13) = Cfin := Finset.prod_sdiff hsm_sub
            have hge1 : 1 ≤ ∏ p ∈ (Finset.Icc 5 K₀).filter Nat.Prime \ smallPrimes, (p : ℝ) ^ 13 := by
              refine Finset.prod_induction _ (fun x => (1 : ℝ) ≤ x) (fun a b ha hb => by nlinarith) le_rfl ?_
              intro p hp
              exact one_le_pow₀ (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.one_lt.le)
            have hnn_sm : 0 ≤ ∏ p ∈ smallPrimes, (p : ℝ) ^ 13 := Finset.prod_nonneg fun _ _ => by positivity
            calc ∏ p ∈ smallPrimes, (p : ℝ) ^ 13 = 1 * (∏ p ∈ smallPrimes, (p : ℝ) ^ 13) := (one_mul _).symm
              _ ≤ (∏ p ∈ (Finset.Icc 5 K₀).filter Nat.Prime \ smallPrimes, (p : ℝ) ^ 13) *
                    ∏ p ∈ smallPrimes, (p : ℝ) ^ 13 :=
                  mul_le_mul_of_nonneg_right hge1 hnn_sm
              _ = Cfin := hprod_split
    have hhi1 : (1 : ℝ) ≤ hi := by exact_mod_cast (by omega : 1 ≤ hi)
    have hhipos : (0 : ℝ) < hi := by positivity
    have hlg_prod : (∏ j : Fin J, (∏ p ∈ f (Sum.inr j), (p : ℝ))) ≤ (hi : ℝ) ^ exp_bd := by
      have hterm : ∀ j : Fin J,
          (∏ p ∈ f (Sum.inr j), (p : ℝ)) ≤
            (hi : ℝ) ^ ((2 * (r_fn j.1 : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j.1) := fun j => by
        by_cases hne : (f (Sum.inr j)).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          have hp₀_mem := (hf (Sum.inr j)).1 hp₀
          simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp₀_mem
          have hB_lt : B < mcut j.1 := by
            have hc : B ≤ mcut (j.1 + 1) := le_max_left _ _; omega
          have hmcut_eq : mcut j.1 = DraftStage1.iterFourFifth (stepStart j.1) hi1 :=
            max_eq_right (Nat.le_of_not_ge fun h => by simp [mcut, max_eq_left h] at hB_lt)
          have hi1_le_hi : (hi1 : ℝ) ≤ hi := by exact_mod_cast (show max 1 (hi - 1) ≤ hi by omega)
          have hple : ∀ p ∈ f (Sum.inr j), (p : ℝ) ≤ (hi : ℝ) ^ ((4 / 5 : ℝ) ^ stepStart j.1) := fun p hp => by
            have hpm := (hf (Sum.inr j)).1 hp
            simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hpm
            have hp_cut : (p : ℝ) ≤ DraftStage1.iterFourFifth (stepStart j.1) hi1 := by
              rw [← hmcut_eq]; exact_mod_cast (by omega : p ≤ mcut j.1)
            exact hp_cut.trans ((DraftStage1.iterFourFifth_real_le hi1 (stepStart j.1)).trans
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hi1_le_hi (by positivity)))
          have hcard : (f (Sum.inr j)).card ≤ 2 * r_fn j.1 + 1 := (hf (Sum.inr j)).2
          calc (∏ p ∈ f (Sum.inr j), (p : ℝ))
              ≤ ((hi : ℝ) ^ ((4 / 5 : ℝ) ^ stepStart j.1)) ^ (f (Sum.inr j)).card := by
                calc _ ≤ ∏ _p ∈ f (Sum.inr j), (hi : ℝ) ^ ((4 / 5 : ℝ) ^ stepStart j.1) :=
                      prod_le_prod_nn _ _ _ (fun _ _ => by positivity) hple
                  _ = _ := by simp
            _ ≤ ((hi : ℝ) ^ ((4 / 5 : ℝ) ^ stepStart j.1)) ^ (2 * r_fn j.1 + 1) :=
                pow_le_pow_right₀ (Real.one_le_rpow hhi1 (by positivity)) hcard
            _ = (hi : ℝ) ^ ((2 * (r_fn j.1 : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j.1) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hhipos.le]; congr 1; push_cast; ring
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
          exact Real.one_le_rpow hhi1 (by positivity)
      calc (∏ j : Fin J, (∏ p ∈ f (Sum.inr j), (p : ℝ)))
          ≤ ∏ j : Fin J, (hi : ℝ) ^ ((2 * (r_fn j.1 : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j.1) :=
            prod_le_prod_nn _ _ _ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (fun j _ => hterm j)
        _ = (hi : ℝ) ^ (∑ j : Fin J, (2 * (r_fn j.1 : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j.1) := by
            rw [← Real.rpow_sum_of_pos hhipos]
        _ ≤ (hi : ℝ) ^ (exp_bd : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le hhi1 ?_
            rw [Fin.sum_univ_eq_sum_range (fun j => (2 * (r_fn j : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j) J]
            exact hr_sum J
        _ = (hi : ℝ) ^ exp_bd := Real.rpow_natCast (hi : ℝ) exp_bd
    push_cast
    exact mul_le_mul hsm_prod hlg_prod (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) hCfin_pos.le

private lemma fact_two_step_ge (a : ℕ) (ha : 1 ≤ a) (k : ℕ) :
    ((a.factorial : ℝ) * (4 : ℝ) ^ k) ≤ (((a + 2 * k).factorial : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (Nat.factorial (a + 2 * (k + 1))) =
        (a + 2 * k + 2) * (a + 2 * k + 1) * Nat.factorial (a + 2 * k) := by
      rw [show a + 2 * (k + 1) = (a + 2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h4 : (4 : ℝ) ≤ ((a + 2 * k + 2 : ℕ) : ℝ) * ((a + 2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : 4 ≤ (a + 2 * k + 2) * (a + 2 * k + 1))
    rw [hstep, Nat.cast_mul, Nat.cast_mul, pow_succ]
    calc (a.factorial : ℝ) * ((4 : ℝ) ^ k * 4)
        = ((a.factorial : ℝ) * (4 : ℝ) ^ k) * 4 := by ring
      _ ≤ (((a + 2 * k).factorial : ℕ) : ℝ) * (((a + 2 * k + 2 : ℕ) : ℝ) * ((a + 2 * k + 1 : ℕ) : ℝ)) :=
          mul_le_mul ih h4 (by norm_num) (by positivity)
      _ = _ := by ring

private lemma sum_geom_quarter_le' (M : ℕ) :
    ∑ j ∈ Finset.range M, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
  have ht : ∀ j : ℕ, (1 / 4 : ℝ) ^ j = (4 / 3 : ℝ) * ((1 / 4 : ℝ) ^ j - (1 / 4 : ℝ) ^ (j + 1)) := fun j => by
    rw [pow_succ]; ring
  rw [Finset.sum_congr rfl fun j _ => ht j, ← Finset.mul_sum]
  have htel : ∑ j ∈ Finset.range M, ((1 / 4 : ℝ) ^ j - (1 / 4 : ℝ) ^ (j + 1)) = 1 - (1 / 4 : ℝ) ^ M := by
    induction M with
    | zero => simp
    | @succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M by positivity]

private lemma sum_range_split3 (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (J : ℕ) :
    ∑ j ∈ Finset.range J, f j ≤ f 0 + f 1 + f 2 + ∑ k ∈ Finset.range (J - 3), f (k + 3) := by
  have hsub : Finset.range J ⊆ Finset.range (3 + (J - 3)) := Finset.range_mono (by omega)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hf n).trans_eq ?_
  rw [Finset.sum_range_add f 3 (J - 3), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have hshift : ∑ k ∈ Finset.range (J - 3), f (3 + k) = ∑ k ∈ Finset.range (J - 3), f (k + 3) :=
    Finset.sum_congr rfl fun k _ => by rw [add_comm 3 k]
  rw [hshift]

noncomputable def chenBrunPart29
    (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (lo hi : ℕ) (hlo5 : 5 ≤ lo) (hlohi : lo ≤ hi) : ChenBrunPart lo hi := by
  let stepStart : ℕ → ℕ := fun j => if j = 0 then 0 else 5 + 6 * (j - 1)
  let r_fn : ℕ → ℕ := fun j => if j = 0 then 9 else if j ≤ 2 then 10 else 8 + j
  have hs0 : stepStart 0 = 0 := rfl
  have hs_mono : Monotone stepStart := fun a b hab => by
    dsimp [stepStart]; split_ifs <;> omega
  have hr_k3 : ∀ k, r_fn (k + 3) = 11 + k := fun k => by dsimp [r_fn]; omega
  have hs_k3 : ∀ k, stepStart (k + 3) = 5 + (12 + 6 * k) := fun k => by dsimp [stepStart]; omega
  have hs_term : ∀ hi1, 4 * Nat.log 2 hi1 + 10 ≤ stepStart (Nat.log 2 hi1 + 2) := fun hi1 => by
    dsimp [stepStart]; omega
  have hs_diff0 : stepStart 1 - stepStart 0 = 5 := by simp [stepStart]
  have hs_diff_succ : ∀ n, stepStart (n + 2) - stepStart (n + 1) = 6 := fun n => by
    dsimp [stepStart]; omega
  have hr_sum : ∀ J, ∑ j ∈ Finset.range J,
      (2 * (r_fn j : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j ≤ (29 : ℝ) := fun J => by
    refine (sum_range_split3 _ (fun _ => by positivity) J).trans ?_
    have htail : ∑ k ∈ Finset.range (J - 3),
        (2 * (r_fn (k + 3) : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart (k + 3) ≤
        (1024 / 3125 : ℝ) * (4096 / 15625 : ℝ) ^ 2 * 33 := by
      let q : ℝ := 4096 / 15625
      let B : ℝ := 31250 / 11529
      let A : ℝ := (23 * 15625 * 11529 + 31250 * 4096 : ℝ) / 11529 ^ 2
      have hterm_eq : ∀ k : ℕ,
          (2 * (r_fn (k + 3) : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart (k + 3) =
            (1024 / 3125 : ℝ) * q ^ 2 * ((23 + 2 * (k : ℝ)) * q ^ k) := fun k => by
        rw [hr_k3 k, hs_k3 k, pow_add, pow_add, pow_mul]
        push_cast; dsimp [q]; norm_num; ring
      rw [Finset.sum_congr rfl fun k _ => hterm_eq k, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htel_step : ∀ k : ℕ, (23 + 2 * (k : ℝ)) * q ^ k =
          (A + B * (k : ℝ)) * q ^ k - (A + B * ((k + 1 : ℕ) : ℝ)) * q ^ (k + 1) := fun k => by
        dsimp [A, B, q]; push_cast; rw [pow_succ]; ring
      rw [Finset.sum_congr rfl fun k _ => htel_step k]
      have htel_sum : ∑ k ∈ Finset.range (J - 3),
          ((A + B * (k : ℝ)) * q ^ k - (A + B * ((k + 1 : ℕ) : ℝ)) * q ^ (k + 1)) =
          A - (A + B * ((J - 3 : ℕ) : ℝ)) * q ^ (J - 3) := by
        induction (J - 3) with
        | zero => simp
        | @succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htel_sum]
      have hnn : 0 ≤ (A + B * ((J - 3 : ℕ) : ℝ)) * q ^ (J - 3) := by
        dsimp [A, B, q]; positivity
      have hA33 : A ≤ 33 := by dsimp [A]; norm_num
      linarith
    have h0 : (2 * (r_fn 0 : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart 0 = 19 := by
      dsimp [r_fn, stepStart]; norm_num
    have h1 : (2 * (r_fn 1 : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart 1 = 21 * (1024 / 3125 : ℝ) := by
      dsimp [r_fn, stepStart]; norm_num
    have h2 : (2 * (r_fn 2 : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart 2 = 21 * (1024 / 3125 : ℝ) * (4096 / 15625 : ℝ) := by
      dsimp [r_fn, stepStart]; norm_num
    linarith [htail, h0, h1, h2]
  have h19f : ((Nat.factorial 19 : ℕ) : ℝ) = 121645100408832000 := by norm_num [Nat.factorial]
  have h21f : ((Nat.factorial 21 : ℕ) : ℝ) = 21 * 20 * 121645100408832000 := by
    rw [Nat.factorial_succ 20, Nat.factorial_succ 19]; push_cast; rw [h19f]; ring
  have h23f : ((Nat.factorial 23 : ℕ) : ℝ) = 23 * 22 * (21 * 20 * 121645100408832000) := by
    rw [Nat.factorial_succ 22, Nat.factorial_succ 21]; push_cast; rw [h21f]; ring
  have he_tail_fn : ∀ J, ∑ j ∈ Finset.range J,
      (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) /
        Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ≤ 35 / 10 ^ 16 := fun J => by
    refine (sum_range_split3 _ (fun _ => by positivity) J).trans ?_
    have h0 : (((stepStart 1 - stepStart 0 : ℕ) : ℝ) / 4) ^ (2 * r_fn 0 + 1) / ((2 * r_fn 0 + 1).factorial : ℝ) /
        Real.exp (-(10001 / 10000 : ℝ) * (((stepStart 1 - stepStart 0 : ℕ) : ℝ) / 4)) ≤ 24 / 10 ^ 16 := by
      rw [hs_diff0]
      have hr0 : 2 * r_fn 0 + 1 = 19 := by simp only [r_fn]; norm_num
      rw [hr0, h19f, show -(10001 / 10000 : ℝ) * (((5 : ℕ) : ℝ) / 4) = -((10001 / 10000 : ℝ) * (5 / 4)) by norm_num,
        Real.exp_neg, div_inv_eq_mul]
      have hexp := exp_bound_12625
      have hnum : (((5 : ℕ) : ℝ) / 4) ^ 19 / 121645100408832000 * 4 ≤ 24 / 10 ^ 16 := by norm_num
      exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans hnum
    have h12 : ∀ j ∈ ({1, 2} : Finset ℕ),
        (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) / ((2 * r_fn j + 1).factorial : ℝ) /
          Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ≤ 5 / 10 ^ 16 := fun j hj => by
      have hj12 : j = 1 ∨ j = 2 := by simpa using hj
      have hd6 : stepStart (j + 1) - stepStart j = 6 := by rcases hj12 with rfl | rfl <;> exact hs_diff_succ _
      have hr10 : 2 * r_fn j + 1 = 21 := by rcases hj12 with rfl | rfl <;> simp only [r_fn] <;> norm_num
      rw [hd6, hr10, h21f, show -(10001 / 10000 : ℝ) * (((6 : ℕ) : ℝ) / 4) = -((10001 / 10000 : ℝ) * (6 / 4)) by norm_num,
        Real.exp_neg, div_inv_eq_mul]
      have hexp := exp_bound_15015
      have hnum : (((6 : ℕ) : ℝ) / 4) ^ 21 / (21 * 20 * 121645100408832000) * 5 ≤ 5 / 10 ^ 16 := by norm_num
      exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans hnum
    have htail : ∑ k ∈ Finset.range (J - 3),
        (((stepStart (k + 4) - stepStart (k + 3) : ℕ) : ℝ) / 4) ^ (2 * r_fn (k + 3) + 1) /
          ((2 * r_fn (k + 3) + 1).factorial : ℝ) /
          Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (k + 4) - stepStart (k + 3) : ℕ) : ℝ) / 4)) ≤
        1 / 10 ^ 16 := by
      have htk : ∀ k : ℕ,
          (((stepStart (k + 4) - stepStart (k + 3) : ℕ) : ℝ) / 4) ^ (2 * r_fn (k + 3) + 1) /
            ((2 * r_fn (k + 3) + 1).factorial : ℝ) /
            Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (k + 4) - stepStart (k + 3) : ℕ) : ℝ) / 4)) ≤
          (1 / 10 ^ 17 : ℝ) * (9 / 16 : ℝ) ^ k := fun k => by
        rw [hs_diff_succ (k + 2)]
        have hrk : 2 * r_fn (k + 3) + 1 = 23 + 2 * k := by rw [hr_k3 k]; omega
        rw [hrk, show -(10001 / 10000 : ℝ) * (((6 : ℕ) : ℝ) / 4) = -((10001 / 10000 : ℝ) * (6 / 4)) by norm_num,
          Real.exp_neg, div_inv_eq_mul]
        have hfg := fact_two_step_ge 23 (by decide) k
        have hpow : (((6 : ℕ) : ℝ) / 4) ^ (23 + 2 * k) = (3 / 2 : ℝ) ^ 23 * (9 / 4 : ℝ) ^ k := by
          rw [pow_add, pow_mul]; norm_num
        rw [hpow]
        have hdiv : (3 / 2 : ℝ) ^ 23 * (9 / 4 : ℝ) ^ k / (((23 + 2 * k).factorial : ℕ) : ℝ) ≤
            (3 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * (9 / 16 : ℝ) ^ k := by
          calc _ ≤ (3 / 2 : ℝ) ^ 23 * (9 / 4 : ℝ) ^ k / ((Nat.factorial 23 : ℝ) * (4 : ℝ) ^ k) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hfg
            _ = (3 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * ((9 / 4 : ℝ) ^ k / (4 : ℝ) ^ k) := by ring
            _ = (3 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * (9 / 16 : ℝ) ^ k := by
                rw [← div_pow]; norm_num
        have hnum : (3 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * 5 ≤ 1 / 10 ^ 17 := by
          rw [h23f]; norm_num
        calc _ ≤ (3 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * (9 / 16 : ℝ) ^ k * 5 :=
              mul_le_mul hdiv exp_bound_15015 (by positivity) (by positivity)
          _ = ((3 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * 5) * (9 / 16 : ℝ) ^ k := by ring
          _ ≤ (1 / 10 ^ 17 : ℝ) * (9 / 16 : ℝ) ^ k := mul_le_mul_of_nonneg_right hnum (by positivity)
      calc _ ≤ ∑ k ∈ Finset.range (J - 3), (1 / 10 ^ 17 : ℝ) * (9 / 16 : ℝ) ^ k := Finset.sum_le_sum fun k _ => htk k
        _ = (1 / 10 ^ 17 : ℝ) * ∑ k ∈ Finset.range (J - 3), (9 / 16 : ℝ) ^ k := by rw [← Finset.mul_sum]
        _ ≤ (1 / 10 ^ 17 : ℝ) * (16 / 7) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have ht : ∀ k : ℕ, (9 / 16 : ℝ) ^ k = (16 / 7 : ℝ) * ((9 / 16 : ℝ) ^ k - (9 / 16 : ℝ) ^ (k + 1)) := fun k => by
              rw [pow_succ]; ring
            rw [Finset.sum_congr rfl fun k _ => ht k, ← Finset.mul_sum]
            have htel : ∑ k ∈ Finset.range (J - 3), ((9 / 16 : ℝ) ^ k - (9 / 16 : ℝ) ^ (k + 1)) =
                1 - (9 / 16 : ℝ) ^ (J - 3) := by
              induction (J - 3) with | zero => simp | @succ m ih => rw [Finset.sum_range_succ, ih]; ring
            rw [htel]; linarith [show (0 : ℝ) ≤ (9 / 16 : ℝ) ^ (J - 3) by positivity]
        _ ≤ 1 / 10 ^ 16 := by norm_num
    linarith [h0, h12 1 (by simp), h12 2 (by simp), htail]
  have he_dvd_fn : ∀ J, ∑ j ∈ Finset.range J,
      2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) ≤ 25 / 10 ^ 16 := fun J => by
    refine (sum_range_split3 _ (fun _ => by positivity) J).trans ?_
    have h0 : 2 * ((10002 / 10000 : ℝ) * (((stepStart 1 - stepStart 0 : ℕ) : ℝ) / 4)) ^ (2 * r_fn 0 + 1) /
        ((2 * r_fn 0 + 1).factorial : ℝ) ≤ 12 / 10 ^ 16 := by
      rw [hs_diff0]
      have hr0 : 2 * r_fn 0 + 1 = 19 := by simp only [r_fn]; norm_num
      rw [hr0, h19f]; norm_num
    have h12 : ∀ j ∈ ({1, 2} : Finset ℕ),
        2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
          ((2 * r_fn j + 1).factorial : ℝ) ≤ 5 / 10 ^ 16 := fun j hj => by
      have hj12 : j = 1 ∨ j = 2 := by simpa using hj
      have hd6 : stepStart (j + 1) - stepStart j = 6 := by rcases hj12 with rfl | rfl <;> exact hs_diff_succ _
      have hr10 : 2 * r_fn j + 1 = 21 := by rcases hj12 with rfl | rfl <;> simp only [r_fn] <;> norm_num
      rw [hd6, hr10, h21f]; norm_num
    have htail : ∑ k ∈ Finset.range (J - 3),
        2 * ((10002 / 10000 : ℝ) * (((stepStart (k + 4) - stepStart (k + 3) : ℕ) : ℝ) / 4)) ^ (2 * r_fn (k + 3) + 1) /
          ((2 * r_fn (k + 3) + 1).factorial : ℝ) ≤ 3 / 10 ^ 16 := by
      have htk : ∀ k : ℕ,
          2 * ((10002 / 10000 : ℝ) * (((stepStart (k + 4) - stepStart (k + 3) : ℕ) : ℝ) / 4)) ^ (2 * r_fn (k + 3) + 1) /
            ((2 * r_fn (k + 3) + 1).factorial : ℝ) ≤
          (1 / 10 ^ 17 : ℝ) * (5 / 8 : ℝ) ^ k := fun k => by
        rw [hs_diff_succ (k + 2)]
        have hrk : 2 * r_fn (k + 3) + 1 = 23 + 2 * k := by rw [hr_k3 k]; omega
        rw [hrk]
        have hfg := fact_two_step_ge 23 (by decide) k
        have hbase : ((10002 / 10000 : ℝ) * (((6 : ℕ) : ℝ) / 4)) = 15003 / 10000 := by norm_num
        have hpow : ((10002 / 10000 : ℝ) * (((6 : ℕ) : ℝ) / 4)) ^ (23 + 2 * k) =
            (15003 / 10000 : ℝ) ^ 23 * ((15003 / 10000 : ℝ) ^ 2) ^ k := by
          rw [hbase, pow_add, pow_mul]
        rw [hpow]
        have hsq : ((15003 / 10000 : ℝ) ^ 2) ^ k ≤ (5 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by norm_num) k
        have hnum : 2 * (15003 / 10000 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) ≤ 1 / 10 ^ 17 := by
          rw [h23f]; norm_num
        calc _ ≤ 2 * ((15003 / 10000 : ℝ) ^ 23 * (5 / 2 : ℝ) ^ k) / ((Nat.factorial 23 : ℝ) * (4 : ℝ) ^ k) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num))
                (by positivity) hfg
          _ = (2 * (15003 / 10000 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ)) * ((5 / 2 : ℝ) ^ k / (4 : ℝ) ^ k) := by ring
          _ = (2 * (15003 / 10000 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ)) * (5 / 8 : ℝ) ^ k := by
              rw [← div_pow]; norm_num
          _ ≤ (1 / 10 ^ 17 : ℝ) * (5 / 8 : ℝ) ^ k := mul_le_mul_of_nonneg_right hnum (by positivity)
      calc _ ≤ ∑ k ∈ Finset.range (J - 3), (1 / 10 ^ 17 : ℝ) * (5 / 8 : ℝ) ^ k := Finset.sum_le_sum fun k _ => htk k
        _ = (1 / 10 ^ 17 : ℝ) * ∑ k ∈ Finset.range (J - 3), (5 / 8 : ℝ) ^ k := by rw [← Finset.mul_sum]
        _ ≤ (1 / 10 ^ 17 : ℝ) * (8 / 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have ht : ∀ k : ℕ, (5 / 8 : ℝ) ^ k = (8 / 3 : ℝ) * ((5 / 8 : ℝ) ^ k - (5 / 8 : ℝ) ^ (k + 1)) := fun k => by
              rw [pow_succ]; ring
            rw [Finset.sum_congr rfl fun k _ => ht k, ← Finset.mul_sum]
            have htel : ∑ k ∈ Finset.range (J - 3), ((5 / 8 : ℝ) ^ k - (5 / 8 : ℝ) ^ (k + 1)) =
                1 - (5 / 8 : ℝ) ^ (J - 3) := by
              induction (J - 3) with | zero => simp | @succ m ih => rw [Finset.sum_range_succ, ih]; ring
            rw [htel]; linarith [show (0 : ℝ) ≤ (5 / 8 : ℝ) ^ (J - 3) by positivity]
        _ ≤ 3 / 10 ^ 16 := by norm_num
    linarith [h0, h12 1 (by simp), h12 2 (by simp), htail]
  exact mk_chenBrunPart K₀ hK₀ hMK stepStart r_fn (fun hi1 => Nat.log 2 hi1 + 2) 29 (35 / 10 ^ 16) (25 / 10 ^ 16)
    hs0 hs_mono hs_term hr_sum he_tail_fn he_dvd_fn (by norm_num) (by norm_num) lo hi hlo5 hlohi

noncomputable def chenBrunPart23
    (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (lo hi : ℕ) (hlo5 : 5 ≤ lo) (hlohi : lo ≤ hi) : ChenBrunPart lo hi := by
  let stepStart : ℕ → ℕ := fun j => 2 * j
  let r_fn : ℕ → ℕ := fun j => 11 + j
  have hs0 : stepStart 0 = 0 := rfl
  have hs_mono : Monotone stepStart := fun _ _ h => Nat.mul_le_mul_left 2 h
  have hs_term : ∀ hi1, 4 * Nat.log 2 hi1 + 10 ≤ stepStart (2 * Nat.log 2 hi1 + 5) := fun hi1 => by
    dsimp [stepStart]; omega
  have hr_sum : ∀ J, ∑ j ∈ Finset.range J,
      (2 * (r_fn j : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j ≤ (74 : ℝ) := fun J => by
    let q : ℝ := 16 / 25
    let B : ℝ := 50 / 9
    let A : ℝ := 5975 / 81
    have hterm_eq : ∀ j : ℕ, (2 * (r_fn j : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j =
        (A + B * (j : ℝ)) * q ^ j - (A + B * ((j + 1 : ℕ) : ℝ)) * q ^ (j + 1) := fun j => by
      dsimp [r_fn, stepStart, A, B, q]
      rw [pow_mul (4 / 5 : ℝ) 2 j, show ((4 / 5 : ℝ) ^ 2) = 16 / 25 by norm_num]
      push_cast; rw [pow_succ]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm_eq j]
    have htel : ∑ j ∈ Finset.range J, ((A + B * (j : ℝ)) * q ^ j - (A + B * ((j + 1 : ℕ) : ℝ)) * q ^ (j + 1)) =
        A - (A + B * (J : ℝ)) * q ^ J := by
      induction J with | zero => simp | @succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htel]
    have hnn : 0 ≤ (A + B * (J : ℝ)) * q ^ J := by dsimp [A, B, q]; positivity
    have hA : A ≤ 74 := by dsimp [A]; norm_num
    linarith
  have h19f : ((Nat.factorial 19 : ℕ) : ℝ) = 121645100408832000 := by norm_num [Nat.factorial]
  have h21f : ((Nat.factorial 21 : ℕ) : ℝ) = 21 * 20 * 121645100408832000 := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [h19f]; ring
  have h23f : ((Nat.factorial 23 : ℕ) : ℝ) = 23 * 22 * (21 * 20 * 121645100408832000) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; rw [h21f]; ring
  have he_tail_fn : ∀ J, ∑ j ∈ Finset.range J,
      (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) /
        Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ≤ 1 / 10 ^ 18 := fun J => by
    have hterm : ∀ j : ℕ,
        (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) /
          ((2 * r_fn j + 1).factorial : ℝ) /
          Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ≤
        (1 / 10 ^ 19 : ℝ) * (1 / 4 : ℝ) ^ j := fun j => by
      have hd2 : stepStart (j + 1) - stepStart j = 2 := by dsimp [stepStart]; omega
      have hrj : 2 * r_fn j + 1 = 23 + 2 * j := by dsimp [r_fn]; omega
      rw [hd2, hrj, show -(10001 / 10000 : ℝ) * (((2 : ℕ) : ℝ) / 4) = -((10001 / 10000 : ℝ) * (1 / 2)) by norm_num,
        Real.exp_neg, div_inv_eq_mul]
      have hexp : Real.exp ((10001 / 10000 : ℝ) * (1 / 2 : ℝ)) ≤ 3 := by
        have hpos : (0 : ℝ) < 1 - 50005 / 100000 := by norm_num
        have htan := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(50005 / 100000 : ℝ)))
          (Real.exp_pos (50005 / 100000 : ℝ)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htan
        have heq : (10001 / 10000 : ℝ) * (1 / 2 : ℝ) = 50005 / 100000 := by norm_num
        rw [heq]
        calc Real.exp (50005 / 100000 : ℝ) ≤ 1 / (1 - 50005 / 100000) :=
              (le_div_iff₀ hpos).mpr (by linarith [htan])
          _ ≤ 3 := by norm_num
      have hfg := fact_two_step_ge 23 (by decide) j
      have hbase1 : (((2 : ℕ) : ℝ) / 4) = 1 / 2 := by norm_num
      have hpow : (((2 : ℕ) : ℝ) / 4) ^ (23 + 2 * j) = (1 / 2 : ℝ) ^ 23 * (1 / 4 : ℝ) ^ j := by
        rw [hbase1, pow_add, pow_mul]; norm_num
      have hnum : (1 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * 3 ≤ 1 / 10 ^ 19 := by rw [h23f]; norm_num
      calc _ ≤ ((1 / 2 : ℝ) ^ 23 * (1 / 4 : ℝ) ^ j) / ((Nat.factorial 23 : ℝ) * (4 : ℝ) ^ j) * 3 :=
            mul_le_mul (div_le_div₀ (by positivity) hpow.le (by positivity) hfg)
              hexp (by positivity) (by positivity)
        _ ≤ ((1 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * 3) * (1 / 4 : ℝ) ^ j := by
            have : (1 / 4 : ℝ) ^ j / (4 : ℝ) ^ j ≤ (1 / 4 : ℝ) ^ j :=
              div_le_self (by positivity) (one_le_pow₀ (by norm_num))
            calc _ = ((1 / 2 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) * 3) * ((1 / 4 : ℝ) ^ j / (4 : ℝ) ^ j) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ (1 / 10 ^ 19 : ℝ) * (1 / 4 : ℝ) ^ j := mul_le_mul_of_nonneg_right hnum (by positivity)
    calc _ ≤ ∑ j ∈ Finset.range J, (1 / 10 ^ 19 : ℝ) * (1 / 4 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hterm j
      _ = (1 / 10 ^ 19 : ℝ) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by rw [← Finset.mul_sum]
      _ ≤ (1 / 10 ^ 19 : ℝ) * (4 / 3) := mul_le_mul_of_nonneg_left (sum_geom_quarter_le' J) (by positivity)
      _ ≤ 1 / 10 ^ 18 := by norm_num
  have he_dvd_fn : ∀ J, ∑ j ∈ Finset.range J,
      2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) ≤ 1 / 10 ^ 18 := fun J => by
    have hle : ∀ j : ℕ,
        2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
          ((2 * r_fn j + 1).factorial : ℝ) ≤
        (1 / 10 ^ 19 : ℝ) * (1 / 4 : ℝ) ^ j := fun j => by
      have hd2 : stepStart (j + 1) - stepStart j = 2 := by dsimp [stepStart]; omega
      have hrj : 2 * r_fn j + 1 = 23 + 2 * j := by dsimp [r_fn]; omega
      rw [hd2, hrj]
      have hfg := fact_two_step_ge 23 (by decide) j
      have hbase2 : ((10002 / 10000 : ℝ) * (((2 : ℕ) : ℝ) / 4)) = 5001 / 10000 := by norm_num
      have hpow : ((10002 / 10000 : ℝ) * (((2 : ℕ) : ℝ) / 4)) ^ (23 + 2 * j) =
          (5001 / 10000 : ℝ) ^ 23 * ((5001 / 10000 : ℝ) ^ 2) ^ j := by
        rw [hbase2, pow_add, pow_mul]
      rw [hpow]
      have hsq : ((5001 / 10000 : ℝ) ^ 2) ^ j ≤ (1 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) (by norm_num) j
      have hnum : 2 * (5001 / 10000 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ) ≤ 1 / 10 ^ 19 := by rw [h23f]; norm_num
      calc _ ≤ 2 * ((5001 / 10000 : ℝ) ^ 23 * (1 : ℝ) ^ j) / ((Nat.factorial 23 : ℝ) * (4 : ℝ) ^ j) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num))
              (by positivity) hfg
        _ = (2 * (5001 / 10000 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ)) * ((1 : ℝ) ^ j / (4 : ℝ) ^ j) := by ring
        _ = (2 * (5001 / 10000 : ℝ) ^ 23 / (Nat.factorial 23 : ℝ)) * (1 / 4 : ℝ) ^ j := by rw [← div_pow]
        _ ≤ (1 / 10 ^ 19 : ℝ) * (1 / 4 : ℝ) ^ j := mul_le_mul_of_nonneg_right hnum (by positivity)
    calc _ ≤ ∑ j ∈ Finset.range J, (1 / 10 ^ 19 : ℝ) * (1 / 4 : ℝ) ^ j := Finset.sum_le_sum fun j _ => hle j
      _ = (1 / 10 ^ 19 : ℝ) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by rw [← Finset.mul_sum]
      _ ≤ (1 / 10 ^ 19 : ℝ) * (4 / 3) := mul_le_mul_of_nonneg_left (sum_geom_quarter_le' J) (by positivity)
      _ ≤ 1 / 10 ^ 18 := by norm_num
  exact mk_chenBrunPart K₀ hK₀ hMK stepStart r_fn (fun hi1 => 2 * Nat.log 2 hi1 + 5) 74 (1 / 10 ^ 18) (1 / 10 ^ 18)
    hs0 hs_mono hs_term hr_sum he_tail_fn he_dvd_fn (by norm_num) (by norm_num) lo hi hlo5 hlohi

noncomputable def brunU_part {lo hi : ℕ} (bp : ChenBrunPart lo hi) (n : ℕ) : ℝ :=
  brunUpper bp.P (fun q => if q ∣ n then (1 : ℝ) else 0) bp.r

noncomputable def brunL_part {lo hi : ℕ} (bp : ChenBrunPart lo hi) (n : ℕ) : ℝ :=
  FareyBrun.lower bp.P (fun q => if q ∣ n then (1 : ℝ) else 0) bp.r

noncomputable def ind_lt (lo hi n : ℕ) : ℝ :=
  if ∀ q ∈ (Finset.Ico lo hi).filter Nat.Prime, ¬ q ∣ n then (1 : ℝ) else 0

lemma ind_lt_eq_prod {lo hi : ℕ} (bp : ChenBrunPart lo hi) (n : ℕ) :
    ind_lt lo hi n = ∏ i : bp.ι, ∏ p ∈ bp.P i, (1 - (if p ∣ n then (1 : ℝ) else 0)) := by
  have hblock : ∀ i : bp.ι,
      ∏ p ∈ bp.P i, (1 - (if p ∣ n then (1 : ℝ) else 0)) =
        if ∀ p ∈ bp.P i, ¬ p ∣ n then (1 : ℝ) else 0 := fun i => by
    by_cases h : ∀ p ∈ bp.P i, ¬ p ∣ n
    · rw [if_pos h]; refine Finset.prod_eq_one fun p hp => by simp [h p hp]
    · rw [if_neg h]; push_neg at h; obtain ⟨p, hp, hpd⟩ := h
      exact Finset.prod_eq_zero hp (by simp [hpd])
  simp_rw [hblock]
  by_cases hall : ∀ q ∈ (Finset.Ico lo hi).filter Nat.Prime, ¬ q ∣ n
  · rw [show ind_lt lo hi n = 1 by unfold ind_lt; rw [if_pos hall]]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [if_pos fun p hp => hall p (by
      have hm := bp.hprime i p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm.2.1, hm.2.2.1⟩, hm.1⟩)]
  · rw [show ind_lt lo hi n = 0 by unfold ind_lt; rw [if_neg hall]]
    push_neg at hall; obtain ⟨q, hq, hqd⟩ := hall
    have hqf := Finset.mem_filter.mp hq
    obtain ⟨i, hiq⟩ := bp.hcover q hqf.1 hqf.2
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun (h : ∀ p ∈ bp.P i, ¬ p ∣ n) => h q hiq hqd)

lemma brunU_part_nonneg {lo hi : ℕ} (bp : ChenBrunPart lo hi) (n : ℕ) :
    0 ≤ brunU_part bp n := by
  unfold brunU_part brunUpper FareyBrun.box
  exact Finset.prod_nonneg fun j _ =>
    even_truncation_nonneg (bp.P j) _ (fun p _ => by split_ifs <;> norm_num) (bp.r j)

lemma brunL_part_le_ind_lt {lo hi : ℕ} (bp : ChenBrunPart lo hi) (n : ℕ) :
    brunL_part bp n ≤ ind_lt lo hi n := by
  have h1 := FareyBrun.lower_indicator bp.P (fun p => p ∣ n) bp.r
  refine h1.trans ?_
  unfold ind_lt
  by_cases hall : ∀ q ∈ (Finset.Ico lo hi).filter Nat.Prime, ¬ q ∣ n
  · rw [if_pos hall]; split_ifs <;> norm_num
  · rw [if_neg hall]
    rw [if_neg]; push_neg at hall ⊢; obtain ⟨q, hq, hqd⟩ := hall
    have hqf := Finset.mem_filter.mp hq
    obtain ⟨j, hj⟩ := bp.hcover q hqf.1 hqf.2
    exact ⟨j, q, hj, hqd⟩

lemma ind_lt_le_brunU_part {lo hi : ℕ} (bp : ChenBrunPart lo hi) (n : ℕ) :
    ind_lt lo hi n ≤ brunU_part bp n := by
  have h1 := ErdosStraus.BrunHooley.sift_indicator_le_weight bp.P (fun p => p ∣ n) bp.r
  unfold brunU_part brunUpper FareyBrun.box
  refine le_trans ?_ (by convert h1)
  unfold ind_lt
  by_cases hall : ∀ j, ∀ p ∈ bp.P j, ¬ p ∣ n
  · rw [if_pos hall]; split_ifs <;> norm_num
  · rw [if_neg hall]; push_neg at hall; obtain ⟨j, p, hp, hpd⟩ := hall
    have hm := bp.hprime j p hp
    have hI : ¬ ∀ q ∈ (Finset.Ico lo hi).filter Nat.Prime, ¬ q ∣ n := by
      push_neg; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm.2.1, hm.2.2.1⟩, hm.1⟩, hpd⟩
    rw [if_neg hI]

lemma cramer5_le_ind_lt {lo hi Z n : ℕ} (hsub : Finset.Ico lo hi ⊆ Finset.Icc 5 Z) :
    cramer5 Z n ≤ modelNorm5 Z * ind_lt lo hi n := by
  unfold cramer5 ind_lt
  by_cases h : ∀ p ∈ primes5 Z, ¬ p ∣ n
  · rw [if_pos h]
    have h2 : ∀ q ∈ (Finset.Ico lo hi).filter Nat.Prime, ¬ q ∣ n := fun q hq =>
      h q (Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
    rw [if_pos h2, mul_one]
  · rw [if_neg h]; exact mul_nonneg (modelNorm5_pos Z).le (by split_ifs <;> norm_num)

lemma cramer5_le_prod_two_brunU {Y Z n : ℕ} (h5Y : 5 ≤ Y) (hYZ : Y ≤ Z + 1)
    (bpY : ChenBrunPart 5 Y) (bpB : ChenBrunPart Y (Z + 1)) :
    cramer5 Z n ≤ modelNorm5 Z * (brunU_part bpY n * brunU_part bpB n) := by
  have hcov : cramer5 Z n ≤ modelNorm5 Z * (ind_lt 5 Y n * ind_lt Y (Z + 1) n) := by
    unfold cramer5 ind_lt
    by_cases h : ∀ p ∈ primes5 Z, ¬ p ∣ n
    · rw [if_pos h]
      have h1 : ∀ q ∈ (Finset.Ico 5 Y).filter Nat.Prime, ¬ q ∣ n := fun q hq => by
        have hf := Finset.mem_filter.mp hq; have hi := Finset.mem_Ico.mp hf.1
        exact h q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi.1, by omega⟩, hf.2⟩)
      have h2 : ∀ q ∈ (Finset.Ico Y (Z + 1)).filter Nat.Prime, ¬ q ∣ n := fun q hq => by
        have hf := Finset.mem_filter.mp hq; have hi := Finset.mem_Ico.mp hf.1
        exact h q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hf.2⟩)
      rw [if_pos h1, if_pos h2, mul_one, mul_one]
    · rw [if_neg h]
      exact mul_nonneg (modelNorm5_pos Z).le (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
  refine hcov.trans (mul_le_mul_of_nonneg_left ?_ (modelNorm5_pos Z).le)
  have hnn2 : 0 ≤ ind_lt Y (Z + 1) n := by unfold ind_lt; split_ifs <;> norm_num
  exact mul_le_mul (ind_lt_le_brunU_part bpY n) (ind_lt_le_brunU_part bpB n)
    hnn2 (brunU_part_nonneg bpY n)

private lemma prod_prime_dvd_iff_forall {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hS q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hps (heq ▸ hq))
    have hm_iff : p * (∏ q ∈ s, q) ∣ n ↔ p ∣ n ∧ (∏ q ∈ s, q) ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hm_iff, Finset.forall_mem_insert,
      ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]

private lemma prod_if_dvd_eq_if_prod_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ∏ p ∈ S, (if p ∣ n then (1 : ℝ) else 0) = if (∏ p ∈ S, p) ∣ n then (1 : ℝ) else 0 := by
  by_cases h : ∀ p ∈ S, p ∣ n
  · have hd : (∏ p ∈ S, p) ∣ n := (prod_prime_dvd_iff_forall hS n).mpr h
    rw [if_pos hd]; exact Finset.prod_eq_one fun p hp => if_pos (h p hp)
  · have hnd : ¬ (∏ p ∈ S, p) ∣ n := by rwa [prod_prime_dvd_iff_forall hS n]
    rw [if_neg hnd]; push_neg at h; obtain ⟨p, hp, hnp⟩ := h
    exact Finset.prod_eq_zero hp (if_neg hnp)

lemma brunUpper_sub_finset_eq {lo hi : ℕ} (bp : ChenBrunPart lo hi) (P_W : Finset ℕ) (n : ℕ) :
    FareyBrun.box (fun i => bp.P i \ P_W) (fun p => if p ∣ n then (1 : ℝ) else 0) (fun i => 2 * bp.r i) =
      ∑ f ∈ choices (fun i => bp.P i \ P_W) (fun i => 2 * bp.r i),
        sign f * if selectedProduct f ∣ n then (1 : ℝ) else 0 := by
  unfold FareyBrun.box
  rw [prod_truncation_eq_sum_choices]
  refine Finset.sum_congr rfl fun f hf => ?_
  congr 1
  have hdisjW : Pairwise (fun j k => Disjoint (bp.P j \ P_W) (bp.P k \ P_W)) := fun j k hjk =>
    Finset.disjoint_left.mpr fun p hj hk =>
      Finset.disjoint_left.mp (bp.hdisj hjk) (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hk).1
  have hPrW : ∀ p ∈ selected f, Nat.Prime p := fun p hp => by
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact (bp.hprime j p (Finset.mem_sdiff.mp ((mem_choices.mp hf j).1 hpj)).1).1
  have hprod_f : ∏ j, ∏ p ∈ f j, (if p ∣ n then (1 : ℝ) else 0) =
      ∏ p ∈ selected f, (if p ∣ n then (1 : ℝ) else 0) := by
    symm; exact Finset.prod_biUnion fun j _ k _ hjk =>
      Finset.disjoint_left.mpr fun p hpj hpk =>
        Finset.disjoint_left.mp (hdisjW hjk) ((mem_choices.mp hf j).1 hpj) ((mem_choices.mp hf k).1 hpk)
  rw [hprod_f, prod_if_dvd_eq_if_prod_dvd hPrW n]
  by_cases hdvd : selectedProduct f ∣ n
  · rw [if_pos (show (∏ p ∈ selected f, p) ∣ n from hdvd), if_pos hdvd]
  · rw [if_neg (show ¬ (∏ p ∈ selected f, p) ∣ n from hdvd), if_neg hdvd]

noncomputable def errChoice {lo hi : ℕ} (bp : ChenBrunPart lo hi) (W : Finset bp.ι) :
    Finset (bp.ι → Finset ℕ) :=
  Fintype.piFinset fun i => if i ∈ W then (bp.P i).powersetCard (2 * bp.r i + 1) else {∅}

lemma errChoice_subset_choices {lo hi : ℕ} (bp : ChenBrunPart lo hi) (W : Finset bp.ι)
    {f : bp.ι → Finset ℕ} (hf : f ∈ errChoice bp W) :
    f ∈ choices bp.P (fun i => 2 * bp.r i + 1) := by
  dsimp only [errChoice] at hf
  rw [Fintype.mem_piFinset] at hf
  rw [mem_choices]
  intro i
  have hi := hf i
  split_ifs at hi with hW
  · have hc := Finset.mem_powersetCard.mp hi
    exact ⟨hc.1, hc.2.le⟩
  · rw [Finset.mem_singleton] at hi
    rw [hi]; exact ⟨Finset.empty_subset _, Nat.zero_le _⟩

lemma prod_elementary_eq_sum_errChoice {lo hi : ℕ} (bp : ChenBrunPart lo hi)
    (W : Finset bp.ι) (n : ℕ) :
    ∏ i ∈ W, elementary (bp.P i) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r i + 1) =
      ∑ f ∈ errChoice bp W, if selectedProduct f ∣ n then (1 : ℝ) else 0 := by
  classical
  let w : ℕ → ℝ := fun q => if q ∣ n then (1 : ℝ) else 0
  let F : bp.ι → Finset (Finset ℕ) :=
    fun i => if i ∈ W then (bp.P i).powersetCard (2 * bp.r i + 1) else {∅}
  have hprod_univ : ∏ i ∈ W, elementary (bp.P i) w (2 * bp.r i + 1) =
      ∏ i : bp.ι, ∑ s ∈ F i, ∏ p ∈ s, w p := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ W)]
    have h1 : (Finset.univ.filter (fun i : bp.ι => i ∈ W)) = W := by ext i; simp
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : bp.ι => ¬ i ∈ W), ∑ s ∈ F i, ∏ p ∈ s, w p = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp [F, (Finset.mem_filter.mp hi).2]
    rw [h2, mul_one, h1]
    refine Finset.prod_congr rfl fun i hi => by simp [F, elementary, hi]
  rw [hprod_univ, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf_ch : f ∈ choices bp.P (fun i => 2 * bp.r i + 1) := errChoice_subset_choices bp W hf
  have hPr : ∀ p ∈ selected f, Nat.Prime p := selected_primes (fun j p hp => (bp.hprime j p hp).1) hf_ch
  have hprod_f : ∏ i : bp.ι, ∏ p ∈ f i, w p = ∏ p ∈ selected f, w p := by
    symm; exact Finset.prod_biUnion fun j _ k _ hjk =>
      Finset.disjoint_left.mpr fun p hpj hpk =>
        Finset.disjoint_left.mp (bp.hdisj hjk) ((mem_choices.mp hf_ch j).1 hpj)
          ((mem_choices.mp hf_ch k).1 hpk)
  rw [hprod_f]
  exact prod_if_dvd_eq_if_prod_dvd hPr n

lemma brunU_part_sub_ind_lt_le {lo hi : ℕ} (bp : ChenBrunPart lo hi) (n : ℕ) :
    0 ≤ brunU_part bp n - ind_lt lo hi n ∧
      brunU_part bp n - ind_lt lo hi n ≤
        ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
          (∏ i ∈ W, elementary (bp.P i) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
            ∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - (if p ∣ n then (1 : ℝ) else 0)) := by
  let w : ℕ → ℝ := fun q => if q ∣ n then (1 : ℝ) else 0
  have hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1 := fun p => by dsimp [w]; split_ifs <;> norm_num
  let T : bp.ι → ℝ := fun i => truncation (bp.P i) w (2 * bp.r i)
  let I : bp.ι → ℝ := fun i => ∏ p ∈ bp.P i, (1 - w p)
  let E : bp.ι → ℝ := fun i => elementary (bp.P i) w (2 * bp.r i + 1)
  have hT_nn : ∀ i, 0 ≤ T i := fun i => even_truncation_nonneg (bp.P i) w (fun p _ => hw p) (bp.r i)
  have hI_nn : ∀ i, 0 ≤ I i := fun i => Finset.prod_nonneg fun p _ => sub_nonneg.mpr (hw p).2
  have hE_nn : ∀ i, 0 ≤ E i := fun i => elementary_nonneg (bp.P i) w (fun p _ => (hw p).1) (2 * bp.r i + 1)
  have hbon : ∀ i, I i ≤ T i ∧ T i ≤ E i + I i := fun i => by
    have hb := bonferroni (bp.P i) w (fun p _ => hw p) (2 * bp.r i)
    simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hbu : brunU_part bp n = ∏ i, T i := rfl
  have hind : ind_lt lo hi n = ∏ i, I i := ind_lt_eq_prod bp n
  rw [hbu, hind]
  constructor
  · exact sub_nonneg.mpr (prod_le_prod_nn Finset.univ I T (fun i _ => hI_nn i) (fun i _ => (hbon i).1))
  · have hprod_le : ∏ i : bp.ι, T i ≤ ∏ i : bp.ι, (E i + I i) :=
      prod_le_prod_nn Finset.univ T (fun i => E i + I i) (fun i _ => hT_nn i) (fun i _ => (hbon i).2)
    have hadd := Finset.prod_add E I (Finset.univ : Finset bp.ι)
    have hsplit : ∑ W ∈ (Finset.univ : Finset bp.ι).powerset, (∏ i ∈ W, E i) * ∏ i ∈ Finset.univ \ W, I i =
        (∏ i, I i) + ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
          (∏ i ∈ W, E i) * ∏ i ∈ Finset.univ \ W, I i := by
      have hne : (∅ : Finset bp.ι) ∈ (Finset.univ : Finset bp.ι).powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
      rw [← Finset.add_sum_erase _ _ hne]
      congr 1
      · simp
      · refine Finset.sum_congr (by ext W; simp [Finset.nonempty_iff_ne_empty]) (fun _ _ => rfl)
    linarith

lemma ind_lt_sub_brunL_part_le {lo hi : ℕ} (bp : ChenBrunPart lo hi) (n : ℕ) :
    0 ≤ ind_lt lo hi n - brunL_part bp n ∧
      ind_lt lo hi n - brunL_part bp n ≤
        ∑ j : bp.ι, ∑ V ∈ (Finset.univ.erase j).powerset,
          (∏ i ∈ insert j V, elementary (bp.P i) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
            ∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bp.P i, (1 - (if p ∣ n then (1 : ℝ) else 0)) := by
  let w : ℕ → ℝ := fun q => if q ∣ n then (1 : ℝ) else 0
  have hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1 := fun p => by dsimp [w]; split_ifs <;> norm_num
  let T : bp.ι → ℝ := fun i => truncation (bp.P i) w (2 * bp.r i)
  let I : bp.ι → ℝ := fun i => ∏ p ∈ bp.P i, (1 - w p)
  let E : bp.ι → ℝ := fun i => elementary (bp.P i) w (2 * bp.r i + 1)
  have hT_nn : ∀ i, 0 ≤ T i := fun i => even_truncation_nonneg (bp.P i) w (fun p _ => hw p) (bp.r i)
  have hI_nn : ∀ i, 0 ≤ I i := fun i => Finset.prod_nonneg fun p _ => sub_nonneg.mpr (hw p).2
  have hE_nn : ∀ i, 0 ≤ E i := fun i => elementary_nonneg (bp.P i) w (fun p _ => (hw p).1) (2 * bp.r i + 1)
  have hbon : ∀ i, I i ≤ T i ∧ T i ≤ E i + I i := fun i => by
    have hb := bonferroni (bp.P i) w (fun p _ => hw p) (2 * bp.r i)
    simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  constructor
  · exact sub_nonneg.mpr (brunL_part_le_ind_lt bp n)
  · have hlow := FareyBrun.lower_as_error bp.P w bp.r
    change brunL_part bp n = (∏ j : bp.ι, T j) - ∑ j : bp.ι, E j * ∏ i ∈ Finset.univ.erase j, T i at hlow
    have hIT : ∏ j : bp.ι, I j ≤ ∏ j : bp.ι, T j :=
      prod_le_prod_nn Finset.univ I T (fun i _ => hI_nn i) (fun i _ => (hbon i).1)
    have hdiff_le : ind_lt lo hi n - brunL_part bp n ≤ ∑ j : bp.ι, E j * ∏ i ∈ Finset.univ.erase j, T i := by
      rw [ind_lt_eq_prod bp n, hlow]; linarith
    refine hdiff_le.trans (Finset.sum_le_sum fun j _ => ?_)
    have hprod_le : ∏ i ∈ Finset.univ.erase j, T i ≤ ∏ i ∈ Finset.univ.erase j, (E i + I i) :=
      prod_le_prod_nn _ T (fun i => E i + I i) (fun i _ => hT_nn i) (fun i _ => (hbon i).2)
    calc E j * ∏ i ∈ Finset.univ.erase j, T i
        ≤ E j * ∏ i ∈ Finset.univ.erase j, (E i + I i) := mul_le_mul_of_nonneg_left hprod_le (hE_nn j)
      _ = E j * ∑ V ∈ (Finset.univ.erase j).powerset,
            (∏ i ∈ V, E i) * (∏ i ∈ (Finset.univ.erase j) \ V, I i) := by
          rw [Finset.prod_add]
      _ = ∑ V ∈ (Finset.univ.erase j).powerset,
            (E j * ∏ i ∈ V, E i) * (∏ i ∈ (Finset.univ.erase j) \ V, I i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun V _ => by ring
      _ = ∑ V ∈ (Finset.univ.erase j).powerset,
            (∏ i ∈ insert j V, E i) * (∏ i ∈ Finset.univ \ insert j V, I i) := by
          refine Finset.sum_congr rfl fun V hV => ?_
          have hjV : j ∉ V := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hV h)).1 rfl
          have hsdiff : (Finset.univ.erase j) \ V = Finset.univ \ insert j V := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_insert]
            tauto
          rw [Finset.prod_insert hjV, hsdiff]

lemma powersetCard_sdiff_sum_le (P A : Finset ℕ) (M : ℕ)
    (hSum : ∑ p ∈ P, (1 : ℝ) / p ≤ 1 / 2) :
    ∑ u ∈ P.powersetCard M, ∏ p ∈ u \ A, (1 : ℝ) / p ≤ 2 * (2 : ℝ) ^ A.card := by
  classical
  let φ : Finset ℕ → Finset ℕ × Finset ℕ := fun u => (u ∩ A, u \ A)
  have hinj : Set.InjOn φ (P.powersetCard M : Set (Finset ℕ)) := by
    intro u₁ _ u₂ _ h
    have hi : u₁ ∩ A = u₂ ∩ A := congrArg Prod.fst h
    have hs : u₁ \ A = u₂ \ A := congrArg Prod.snd h
    have hu1 : u₁ ∩ A ∪ u₁ \ A = u₁ := by
      ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hu2 : u₂ ∩ A ∪ u₂ \ A = u₂ := by
      ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← hu1, hi, hs, hu2]
  have hsub : (P.powersetCard M).image φ ⊆ A.powerset ×ˢ (P \ A).powerset := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have huP := (Finset.mem_powersetCard.mp hu).1
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff huP Subset.rfl)⟩
  have hsum_img : ∑ u ∈ P.powersetCard M, ∏ p ∈ u \ A, (1 : ℝ) / p =
      ∑ x ∈ (P.powersetCard M).image φ, ∏ p ∈ x.2, (1 : ℝ) / p := by
    symm; exact Finset.sum_image fun u₁ hu₁ u₂ hu₂ h => hinj hu₁ hu₂ h
  rw [hsum_img]
  have hle_prod : ∑ x ∈ (P.powersetCard M).image φ, ∏ p ∈ x.2, (1 : ℝ) / p ≤
      ∑ x ∈ A.powerset ×ˢ (P \ A).powerset, ∏ p ∈ x.2, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have hprod_eval : ∑ x ∈ A.powerset ×ˢ (P \ A).powerset, ∏ p ∈ x.2, (1 : ℝ) / p =
      (2 : ℝ) ^ A.card * ∏ p ∈ P \ A, (1 + (1 : ℝ) / p) := by
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.prod_one_add]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hpos : (0 : ℝ) < 1 - 1 / 2 := by norm_num
    have htan := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1 / 2 : ℝ))) (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htan
    calc Real.exp (1 / 2 : ℝ) ≤ 1 / (1 - 1 / 2 : ℝ) := (le_div_iff₀ hpos).mpr (by linarith [htan])
      _ = 2 := by norm_num
  have hprod_le : ∏ p ∈ P \ A, (1 + (1 : ℝ) / p) ≤ 2 := by
    have h1 : ∏ p ∈ P \ A, (1 + (1 : ℝ) / p) ≤ ∏ p ∈ P \ A, Real.exp ((1 : ℝ) / p) :=
      prod_le_prod_nn _ _ _ (fun _ _ => by positivity) fun p _ => by linarith [Real.add_one_le_exp ((1 : ℝ) / p)]
    rw [← Real.exp_sum] at h1
    have hsum_sub : ∑ p ∈ P \ A, (1 : ℝ) / p ≤ 1 / 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity).trans hSum
    exact h1.trans ((Real.exp_le_exp.mpr hsum_sub).trans hexp_half)
  calc _ ≤ (2 : ℝ) ^ A.card * ∏ p ∈ P \ A, (1 + (1 : ℝ) / p) := hle_prod.trans_eq hprod_eval
    _ ≤ (2 : ℝ) ^ A.card * 2 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 2 * (2 : ℝ) ^ A.card := by ring


end Step3BrunSieve

end AsymmetricTransference
