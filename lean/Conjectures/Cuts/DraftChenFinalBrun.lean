import Conjectures.Cuts.DraftChenFinal2

noncomputable section

namespace CompactCramer

open scoped BigOperators Classical
open Filter Finset Conjectures.Goldbach AnalyticLargeSieve_aux
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.LinearSieve AnalyticNumberTheory.Sieve
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley FareyBrun ChenBridge

section FinalBrunCore
private noncomputable def singSeries5_factor (m p : ℕ) : ℝ :=
  if p ∣ m ∨ p ∣ m + 2 ∨ p ∣ m + 4 then
    if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4)
    else ((p : ℝ) - 3) / ((p : ℝ) - 4)
  else 1

private lemma one_le_singSeries5_factor {p m : ℕ} (hp : 5 ≤ p) :
    1 ≤ singSeries5_factor m p := by
  dsimp [singSeries5_factor]
  have hp4 : (0 : ℝ) < (p : ℝ) - 4 := by exact_mod_cast (by omega : 0 < (p : ℤ) - 4)
  split_ifs
  · rw [le_div_iff₀ hp4]; linarith
  · rw [le_div_iff₀ hp4]; linarith
  · exact le_rfl

private lemma one_le_singSeries5 (m : ℕ) : 1 ≤ singSeries5 m := by
  dsimp [singSeries5]
  refine Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl fun p hp => ?_
  have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2
  have hp4 : (0 : ℝ) < (p : ℝ) - 4 := by exact_mod_cast (by omega : 0 < (p : ℤ) - 4)
  split_ifs <;> rw [le_div_iff₀ hp4] <;> linarith

private lemma prod_singSeries5_factor_le_singSeries5 (m : ℕ) (hm_pos : 0 < m) (S : Finset ℕ)
    (hPr : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) :
    ∏ p ∈ S, singSeries5_factor m p ≤ singSeries5 m := by
  have hm0 : m * (m + 2) * (m + 4) ≠ 0 := by positivity
  have hS_split : ∏ p ∈ S, singSeries5_factor m p =
      (∏ p ∈ S ∩ corrPrimes5 m, singSeries5_factor m p) *
      (∏ p ∈ S \ corrPrimes5 m, singSeries5_factor m p) := by
    rw [← Finset.prod_inter_mul_prod_sdiff S (corrPrimes5 m)]
  have hS_diff_one : ∏ p ∈ S \ corrPrimes5 m, singSeries5_factor m p = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpn⟩
    have hpPr := (hPr p hpS).1
    have hp5 := (hPr p hpS).2
    have hnd : ¬ (p ∣ m ∨ p ∣ m + 2 ∨ p ∣ m + 4) := by
      intro hdiv
      have hd_prod : p ∣ m * (m + 2) * (m + 4) := by
        rcases hdiv with h | h | h
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
        · exact dvd_mul_of_dvd_right h _
      exact hpn (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPr, hd_prod, hm0⟩, hp5⟩)
    simp [singSeries5_factor, hnd]
  have h_inter_eq : ∏ p ∈ S ∩ corrPrimes5 m, singSeries5_factor m p =
      ∏ p ∈ S ∩ corrPrimes5 m, (if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpc := (Finset.mem_inter.mp hp).2
    have hpf := (Finset.mem_filter.mp hpc).1
    have hpPr := (hPr p (Finset.mem_inter.mp hp).1).1
    have hd_prod : p ∣ m * (m + 2) * (m + 4) := Nat.dvd_of_mem_primeFactors hpf
    have hdiv : p ∣ m ∨ p ∣ m + 2 ∨ p ∣ m + 4 := by
      rcases hpPr.dvd_mul.mp hd_prod with hm12 | hm4
      · rcases hpPr.dvd_mul.mp hm12 with hm | hm2
        · exact Or.inl hm
        · exact Or.inr (Or.inl hm2)
      · exact Or.inr (Or.inr hm4)
    simp [singSeries5_factor, hdiv]
  rw [hS_split, hS_diff_one, mul_one, h_inter_eq]
  dsimp [singSeries5]
  rw [← Finset.prod_inter_mul_prod_sdiff (corrPrimes5 m) S, Finset.inter_comm (corrPrimes5 m) S]
  refine le_mul_of_one_le_right (Finset.prod_nonneg fun p hp => ?_)
      (Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl fun p hp => ?_)
  · have hp5 : 5 ≤ p := (hPr p (Finset.mem_inter.mp hp).1).2
    have hp4 : (0 : ℝ) < (p : ℝ) - 4 := by exact_mod_cast (by omega : 0 < (p : ℤ) - 4)
    split_ifs <;> exact div_nonneg (by linarith) hp4.le
  · have hp5 : 5 ≤ p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hp4 : (0 : ℝ) < (p : ℝ) - 4 := by exact_mod_cast (by omega : 0 < (p : ℤ) - 4)
    split_ifs <;> rw [le_div_iff₀ hp4] <;> linarith

private lemma four_slot_k3_div_le (p m : ℕ) (hp : 5 ≤ p) :
    (1 - (if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ^ 3 ≤
      singSeries5_factor m p := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1p : (0 : ℝ) < 1 - (1 : ℝ) / p := by rw [sub_pos, div_lt_one hp_pos]; linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp4_pos : (0 : ℝ) < (p : ℝ) - 4 := by linarith
  dsimp [singSeries5_factor]
  by_cases h2 : p ∣ m + 2
  · simp only [h2, or_true, true_or, ↓reduceIte]
    rw [show (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 3 = ((p : ℝ) ^ 2 * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 3 by
      field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
    rw [div_le_div_iff₀ (by positivity) hp4_pos]
    nlinarith [sq_nonneg ((p : ℝ) - 5)]
  · by_cases hm : p ∣ m
    · simp only [h2, hm, true_or, or_false, ↓reduceIte]
      rw [show (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 3 = ((p : ℝ) ^ 2 * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 3 by
        field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
      rw [div_le_div_iff₀ (by positivity) hp4_pos]
      nlinarith [sq_nonneg ((p : ℝ) - 5)]
    · by_cases hm4 : p ∣ m + 4
      · simp only [h2, hm, hm4, or_self, or_true, ↓reduceIte]
        rw [show (1 - (3 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 3 = ((p : ℝ) ^ 2 * ((p : ℝ) - 3)) / ((p : ℝ) - 1) ^ 3 by
          field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
        rw [div_le_div_iff₀ (by positivity) hp4_pos]
        nlinarith [sq_nonneg ((p : ℝ) - 5)]
      · simp only [h2, hm, hm4, or_self, ↓reduceIte]
        rw [show (1 - (3 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 3 = ((p : ℝ) ^ 2 * ((p : ℝ) - 3)) / ((p : ℝ) - 1) ^ 3 by
          field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg ((p : ℝ) - 5)]

private lemma four_slot_k4_div_le (p m : ℕ) (hp : 5 ≤ p) :
    (1 - (if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4) / (p : ℝ)) /
        (1 - (1 : ℝ) / (p : ℝ)) ^ 4 ≤
      singSeries5_factor m p := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1p : (0 : ℝ) < 1 - (1 : ℝ) / p := by rw [sub_pos, div_lt_one hp_pos]; linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp4_pos : (0 : ℝ) < (p : ℝ) - 4 := by linarith
  dsimp [singSeries5_factor]
  by_cases h2 : p ∣ m + 2
  · simp only [h2, or_true, true_or, ↓reduceIte]
    rw [show (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 4 = ((p : ℝ) ^ 3 * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 4 by
      field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
    rw [div_le_div_iff₀ (by positivity) hp4_pos]
    nlinarith [sq_nonneg ((p : ℝ) - 5), sq_nonneg (p : ℝ)]
  · by_cases hm : p ∣ m
    · simp only [h2, hm, true_or, ↓reduceIte]
      rw [show (1 - (3 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 4 = ((p : ℝ) ^ 3 * ((p : ℝ) - 3)) / ((p : ℝ) - 1) ^ 4 by
        field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
      rw [div_le_div_iff₀ (by positivity) hp4_pos]
      nlinarith [sq_nonneg ((p : ℝ) - 5), sq_nonneg (p : ℝ)]
    · by_cases hm4 : p ∣ m + 4
      · simp only [h2, hm, hm4, or_true, ↓reduceIte]
        rw [show (1 - (3 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 4 = ((p : ℝ) ^ 3 * ((p : ℝ) - 3)) / ((p : ℝ) - 1) ^ 4 by
          field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
        rw [div_le_div_iff₀ (by positivity) hp4_pos]
        nlinarith [sq_nonneg ((p : ℝ) - 5), sq_nonneg (p : ℝ)]
      · simp only [h2, hm, hm4, or_self, ↓reduceIte]
        rw [show (1 - (4 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 4 = ((p : ℝ) ^ 3 * ((p : ℝ) - 4)) / ((p : ℝ) - 1) ^ 4 by
          field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg ((p : ℝ) - 5), sq_nonneg (p : ℝ)]

private lemma two_slot_div_le (p : ℕ) (hp : 5 ≤ p) :
    (1 - (2 : ℝ) / (p : ℝ)) / (1 - (1 : ℝ) / (p : ℝ)) ^ 2 ≤ 1 := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1p : (0 : ℝ) < 1 - (1 : ℝ) / p := by rw [sub_pos, div_lt_one hp_pos]; linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [show (1 - (2 : ℝ) / p) / (1 - (1 : ℝ) / p) ^ 2 = ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 by
    field_simp [hp_pos.ne', h1p.ne', hp1_pos.ne']]
  rw [div_le_one (by positivity)]
  nlinarith

private lemma exp_le_one_div_one_sub' {x : ℝ} (hx1 : x < 1) :
    Real.exp x ≤ (1 - x)⁻¹ := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have h : 1 - x ≤ (Real.exp x)⁻¹ := by
    have := Real.add_one_le_exp (-x)
    rw [Real.exp_neg] at this
    linarith
  calc Real.exp x = ((Real.exp x)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ (1 - x)⁻¹ := inv_anti₀ h1mx h

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := exp_le_one_div_one_sub' (by linarith : x < 1)
  have h1mx : 0 < 1 - x := by linarith
  refine h.trans ?_
  rw [← one_div, div_le_iff₀ h1mx]
  nlinarith

private lemma inv_one_sub_prime_pow4_le_10k {p : ℕ} (hp : 10000 < p) :
    (1 - (1 : ℝ) / p)⁻¹ ^ 4 ≤ 10005 / 10000 := by
  have hpR : (10001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1p : (0 : ℝ) < 1 - (1 : ℝ) / p := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hle : (1 - (1 : ℝ) / p)⁻¹ ≤ (1 - (1 : ℝ) / 10001)⁻¹ := by
    refine inv_anti₀ (by norm_num) (sub_le_sub_left ?_ 1)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
  calc (1 - (1 : ℝ) / p)⁻¹ ^ 4
      ≤ (1 - (1 : ℝ) / 10001)⁻¹ ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr h1p.le) hle 4
    _ ≤ 10005 / 10000 := by norm_num

private lemma inv_one_sub_prime_pow2_le {p : ℕ} (hp : 20000 ≤ p) :
    (1 - (1 : ℝ) / p)⁻¹ ^ 2 ≤ 10002 / 10000 := by
  have hpR : (20000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1p : (0 : ℝ) < 1 - (1 : ℝ) / p := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hle : (1 - (1 : ℝ) / p)⁻¹ ≤ (1 - (1 : ℝ) / 20000)⁻¹ := by
    refine inv_anti₀ (by norm_num) (sub_le_sub_left ?_ 1)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
  calc (1 - (1 : ℝ) / p)⁻¹ ^ 2
      ≤ (1 - (1 : ℝ) / 20000)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr h1p.le) hle 2
    _ ≤ 10002 / 10000 := by norm_num

private lemma blk_inv_one_sub_le (P : Finset ℕ) (K₀ : ℕ) (hK₀ : 20000 ≤ K₀)
    (hPr : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p)
    (hsm : P.card ≤ 1 ∨ ∀ p ∈ P, K₀ < p)
    (hSum : ∑ p ∈ P, (1 : ℝ) / p ≤ 3 / 2) :
    (∏ p ∈ P, (1 - (1 : ℝ) / p))⁻¹ ≤ 5 := by
  have hpos : ∀ p ∈ P, (0 : ℝ) < 1 - (1 : ℝ) / p := fun p hp => by
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p hp).2
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hprod_pos : 0 < ∏ p ∈ P, (1 - (1 : ℝ) / p) := Finset.prod_pos hpos
  rcases hsm with hc | hgt
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p (Finset.mem_singleton_self p)).2
      rw [Finset.prod_singleton, ← one_div, div_le_iff₀ (hpos p (Finset.mem_singleton_self p))]
      have : (1 : ℝ) / p ≤ 1 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
      linarith
  · have hw : ∀ p ∈ P, 0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 / 10000 := fun p hp => by
      have hpK : (20000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hK₀.trans (hgt p hp).le)
      exact ⟨by positivity, (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpK).trans (by norm_num)⟩
    have hexp := euler_product_lower_tight P (fun p => (1 : ℝ) / p) hw (3 / 2) hSum
    have hinv : (∏ p ∈ P, (1 - (1 : ℝ) / p))⁻¹ ≤ Real.exp ((10001 / 10000 : ℝ) * (3 / 2)) := by
      calc (∏ p ∈ P, (1 - (1 : ℝ) / p))⁻¹
          ≤ (Real.exp (-(10001 / 10000) * (3 / 2)))⁻¹ := inv_anti₀ (Real.exp_pos _) hexp
        _ = Real.exp ((10001 / 10000) * (3 / 2)) := by rw [← Real.exp_neg]; ring_nf
    refine hinv.trans ?_
    have h12 : Real.exp ((10001 / 10000 : ℝ) * (3 / 2)) = (Real.exp (10001 / 80000 : ℝ)) ^ 12 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h12]
    have hstep := exp_le_one_div_one_sub' (by norm_num : (10001 / 80000 : ℝ) < 1)
    calc (Real.exp (10001 / 80000 : ℝ)) ^ 12
        ≤ ((1 - (10001 / 80000 : ℝ))⁻¹) ^ 12 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 12
      _ ≤ 5 := by norm_num

private lemma blk_inv_one_sub_pow_le (P : Finset ℕ) (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hPr : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p)
    (hsm : P.card ≤ 1 ∨ ∀ p ∈ P, K₀ < p)
    (hSum : ∑ p ∈ P, (1 : ℝ) / p ≤ 1 / 2) :
    (∏ p ∈ P, (1 - (1 : ℝ) / p))⁻¹ ≤ 2 := by
  have hpos : ∀ p ∈ P, (0 : ℝ) < 1 - (1 : ℝ) / p := fun p hp => by
    have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p hp).2
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  rcases hsm with hc | hgt
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p (Finset.mem_singleton_self p)).2
      rw [Finset.prod_singleton, ← one_div, div_le_iff₀ (hpos p (Finset.mem_singleton_self p))]
      have : (1 : ℝ) / p ≤ 1 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
      linarith
  · have hw : ∀ p ∈ P, 0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 / 10000 := fun p hp => by
      have hpK : (10000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hK₀.trans (hgt p hp).le)
      exact ⟨by positivity, (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpK).trans (by norm_num)⟩
    have hexp := euler_product_lower_tight P (fun p => (1 : ℝ) / p) hw (1 / 2) hSum
    have hinv : (∏ p ∈ P, (1 - (1 : ℝ) / p))⁻¹ ≤ Real.exp ((10001 / 10000 : ℝ) * (1 / 2)) := by
      calc (∏ p ∈ P, (1 - (1 : ℝ) / p))⁻¹
          ≤ (Real.exp (-(10001 / 10000) * (1 / 2)))⁻¹ := inv_anti₀ (Real.exp_pos _) hexp
        _ = Real.exp ((10001 / 10000) * (1 / 2)) := by rw [← Real.exp_neg]; ring_nf
    refine hinv.trans ?_
    have h8 : Real.exp ((10001 / 10000 : ℝ) * (1 / 2)) = (Real.exp (10001 / 160000 : ℝ)) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    have hstep := exp_le_one_div_one_sub' (by norm_num : (10001 / 160000 : ℝ) < 1)
    calc (Real.exp (10001 / 160000 : ℝ)) ^ 8
        ≤ ((1 - (10001 / 160000 : ℝ))⁻¹) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 8
      _ ≤ 2 := by norm_num

private lemma two_pow_div_fact_step (k : ℕ) (hk : 23 ≤ k) :
    (2 : ℝ) ^ (k + 2) / (((k + 2).factorial : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ k / ((k.factorial : ℕ) : ℝ)) := by
  have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hge8 : (8 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    have h1 : (24 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 24 ≤ k + 1)
    have h2 : (25 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 25 ≤ k + 2)
    nlinarith
  rw [hfac, pow_add]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [show (2 : ℝ) ^ k * 2 ^ 2 / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) =
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (4 / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) by ring]
  rw [mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma errB_23_le (j : ℕ) :
    120 * (2 : ℝ) ^ (2 * (11 + j) + 1) / (((2 * (11 + j) + 1).factorial : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ j * (1 / 10 ^ 13) := by
  induction j with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    norm_num [Nat.factorial]
  | @succ n ih =>
    have hst := two_pow_div_fact_step (2 * (11 + n) + 1) (by omega)
    have hmul : 120 * (2 : ℝ) ^ (2 * (11 + (n + 1)) + 1) / (((2 * (11 + (n + 1)) + 1).factorial : ℕ) : ℝ) =
        120 * ((2 : ℝ) ^ (2 * (11 + n) + 1 + 2) / (((2 * (11 + n) + 1 + 2).factorial : ℕ) : ℝ)) := by
      have : 2 * (11 + (n + 1)) + 1 = 2 * (11 + n) + 1 + 2 := by ring
      rw [this]; ring
    rw [hmul]
    calc 120 * ((2 : ℝ) ^ (2 * (11 + n) + 1 + 2) / (((2 * (11 + n) + 1 + 2).factorial : ℕ) : ℝ))
        ≤ 120 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * (11 + n) + 1) / (((2 * (11 + n) + 1).factorial : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hst (by norm_num)
      _ = (1 / 2 : ℝ) * (120 * (2 : ℝ) ^ (2 * (11 + n) + 1) / (((2 * (11 + n) + 1).factorial : ℕ) : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 10 ^ 13)) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (n + 1) * (1 / 10 ^ 13) := by rw [pow_succ']; ring

private lemma prod_one_add_le_exp {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx : ∀ a ∈ s, 0 ≤ x a) :
    ∏ a ∈ s, (1 + x a) ≤ Real.exp (∑ a ∈ s, x a) := by
  calc ∏ a ∈ s, (1 + x a) ≤ ∏ a ∈ s, Real.exp (x a) :=
        prod_le_prod_nn s _ _ (fun a ha => by linarith [hx a ha]) fun a _ => by
          simpa [add_comm] using Real.add_one_le_exp (x a)
    _ = Real.exp (∑ a ∈ s, x a) := (Real.exp_sum s x).symm

private lemma geom_half_sum_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
  induction k with
  | zero => simp
  | @succ n ih =>
    have hsum : ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j =
        1 + (1 / 2 : ℝ) * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, pow_succ', add_comm (1 : ℝ)]
    linarith

private lemma sum_range_mul_of_coprime (M₁ M₂ : ℕ) (h1 : 0 < M₁) (h2 : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) (P : ℕ → Prop) (hP : ∀ x, P x ↔ P (x % M₁)) :
    ∑ x ∈ Finset.range (M₁ * M₂), (if P x then (1 : ℝ) else 0) =
      (M₂ : ℝ) * ∑ r ∈ Finset.range M₁, (if P r then (1 : ℝ) else 0) := by
  classical
  have hm_pos : 0 < M₁ * M₂ := Nat.mul_pos h1 h2
  have hbij : ∑ x ∈ Finset.range (M₁ * M₂), (if P x then (1 : ℝ) else 0) =
      ∑ p ∈ Finset.range M₁ ×ˢ Finset.range M₂, (if P p.1 then (1 : ℝ) else 0) := by
    refine Finset.sum_bij'
      (fun x _ => (x % M₁, x % M₂))
      (fun p _ => (Nat.chineseRemainder hcop p.1 p.2).1 % (M₁ * M₂))
      (fun x _ => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h1),
        Finset.mem_range.mpr (Nat.mod_lt _ h2)⟩)
      (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
      (fun x hx => by
        have hcrt := (Nat.chineseRemainder hcop (x % M₁) (x % M₂)).2
        have hmod1 : (Nat.chineseRemainder hcop (x % M₁) (x % M₂)).1 ≡ x [MOD M₁] :=
          hcrt.1.trans (Nat.mod_modEq x M₁)
        have hmod2 : (Nat.chineseRemainder hcop (x % M₁) (x % M₂)).1 ≡ x [MOD M₂] :=
          hcrt.2.trans (Nat.mod_modEq x M₂)
        have hmod12 : (Nat.chineseRemainder hcop (x % M₁) (x % M₂)).1 ≡ x [MOD M₁ * M₂] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
        change (Nat.chineseRemainder hcop (x % M₁) (x % M₂)).1 % (M₁ * M₂) = x
        rw [hmod12, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)])
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hcrt := (Nat.chineseRemainder hcop p.1 p.2).2
        have h1d : M₁ ∣ M₁ * M₂ := dvd_mul_right M₁ M₂
        have h2d : M₂ ∣ M₁ * M₂ := dvd_mul_left M₂ M₁
        ext
        · change ((Nat.chineseRemainder hcop p.1 p.2).1 % (M₁ * M₂)) % M₁ = p.1
          rw [Nat.mod_mod_of_dvd _ h1d, hcrt.1, Nat.mod_eq_of_lt (Finset.mem_range.mp hp1)]
        · change ((Nat.chineseRemainder hcop p.1 p.2).1 % (M₁ * M₂)) % M₂ = p.2
          rw [Nat.mod_mod_of_dvd _ h2d, hcrt.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hp2)])
      (fun x _ => by simp only [hP x])
  have hsum_const : ∑ _y ∈ Finset.range M₂, ∑ r ∈ Finset.range M₁, (if P r then (1 : ℝ) else 0) =
      (M₂ : ℝ) * ∑ r ∈ Finset.range M₁, if P r then (1 : ℝ) else 0 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hbij, Finset.sum_product_right]
  exact hsum_const

private lemma card_Ioc_crt_sub_le_one (L U M₂ c₁ : ℕ) (hLU : L ≤ U) (hM2 : 0 < M₂)
    (hcop : Nat.Coprime 18 M₂) (P : ℕ → Prop)
    (hP_mod : ∀ x, P x ↔ P (x % M₂))
    (huniq : ∀ r₁ r₂, r₁ < M₂ → r₂ < M₂ → P r₁ → P r₂ → r₁ = r₂) :
    |(((Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧ P a)).card : ℝ) -
        ((U - L : ℕ) : ℝ) / 18 * ((M₂ : ℝ)⁻¹ * ∑ r ∈ Finset.range M₂, if P r then (1 : ℝ) else 0)| ≤ 1 := by
  classical
  set Q : ℕ := 18 * M₂
  have hQ_pos : 0 < Q := Nat.mul_pos (by norm_num) hM2
  set good : Finset ℕ := (Finset.range Q).filter (fun r => r ≡ c₁ [MOD 18] ∧ P r)
  have hgood_sub : good.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    rcases Finset.mem_filter.mp hr₁ with ⟨hr1Q, hm1, hP1⟩
    rcases Finset.mem_filter.mp hr₂ with ⟨hr2Q, hm2, hP2⟩
    have hm18 : r₁ ≡ r₂ [MOD 18] := hm1.trans hm2.symm
    have hmM2 : r₁ ≡ r₂ [MOD M₂] := by
      have heq : r₁ % M₂ = r₂ % M₂ := huniq (r₁ % M₂) (r₂ % M₂) (Nat.mod_lt _ hM2) (Nat.mod_lt _ hM2)
        ((hP_mod r₁).mp hP1) ((hP_mod r₂).mp hP2)
      exact heq
    have hmQ : r₁ ≡ r₂ [MOD Q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm18, hmM2⟩
    rw [← Nat.mod_eq_of_lt (Finset.mem_range.mp hr1Q), ← Nat.mod_eq_of_lt (Finset.mem_range.mp hr2Q)]
    exact hmQ
  have hgood_sum : (good.card : ℝ) = ∑ r ∈ Finset.range M₂, if P r then (1 : ℝ) else 0 := by
    have hgood_eq : (good.card : ℝ) = ∑ x ∈ Finset.range (18 * M₂),
        if x ≡ c₁ [MOD 18] ∧ P x then (1 : ℝ) else 0 := by
      simp [good, Q, Finset.sum_boole]
    rw [hgood_eq]
    have h18_card : ∑ s ∈ Finset.range 18, (if s ≡ c₁ [MOD 18] then (1 : ℝ) else 0) = 1 := by
      have hflt : (Finset.range 18).filter (fun s => s ≡ c₁ [MOD 18]) = {c₁ % 18} := by
        ext s; constructor
        · intro hs
          have ⟨hr, hm⟩ := Finset.mem_filter.mp hs
          exact Finset.mem_singleton.mpr (by rw [← Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]; exact hm)
        · intro hs
          rw [Finset.mem_singleton.mp hs]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), Nat.mod_mod _ _⟩
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        hflt, Finset.card_singleton]
      norm_num
    have hbij2 : ∑ x ∈ Finset.range (18 * M₂), (if x ≡ c₁ [MOD 18] ∧ P x then (1 : ℝ) else 0) =
        ∑ p ∈ Finset.range 18 ×ˢ Finset.range M₂, (if p.1 ≡ c₁ [MOD 18] ∧ P p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_bij'
        (fun x _ => (x % 18, x % M₂))
        (fun p _ => (Nat.chineseRemainder hcop p.1 p.2).1 % (18 * M₂))
        (fun x _ => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)),
          Finset.mem_range.mpr (Nat.mod_lt _ hM2)⟩)
        (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ hQ_pos))
        (fun x hx => by
          have hcrt := (Nat.chineseRemainder hcop (x % 18) (x % M₂)).2
          have hmod12 : (Nat.chineseRemainder hcop (x % 18) (x % M₂)).1 ≡ x [MOD 18 * M₂] :=
            (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
              ⟨hcrt.1.trans (Nat.mod_modEq x 18), hcrt.2.trans (Nat.mod_modEq x M₂)⟩
          change (Nat.chineseRemainder hcop (x % 18) (x % M₂)).1 % (18 * M₂) = x
          rw [hmod12, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)])
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          have hcrt := (Nat.chineseRemainder hcop p.1 p.2).2
          ext
          · change ((Nat.chineseRemainder hcop p.1 p.2).1 % (18 * M₂)) % 18 = p.1
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 18 M₂), hcrt.1, Nat.mod_eq_of_lt (Finset.mem_range.mp hp1)]
          · change ((Nat.chineseRemainder hcop p.1 p.2).1 % (18 * M₂)) % M₂ = p.2
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M₂ 18), hcrt.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hp2)])
        (fun x _ => by
          have h18 : x ≡ c₁ [MOD 18] ↔ x % 18 ≡ c₁ [MOD 18] := by simp [Nat.ModEq]
          simp only [h18, hP_mod x])
    rw [hbij2, Finset.sum_product]
    calc ∑ s ∈ Finset.range 18, ∑ r ∈ Finset.range M₂, (if s ≡ c₁ [MOD 18] ∧ P r then (1 : ℝ) else 0)
        = ∑ s ∈ Finset.range 18, ((if s ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
            ∑ r ∈ Finset.range M₂, if P r then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by by_cases hs : s ≡ c₁ [MOD 18] <;> by_cases hr : P r <;> simp [hs, hr]
      _ = (∑ s ∈ Finset.range 18, if s ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
            ∑ r ∈ Finset.range M₂, if P r then (1 : ℝ) else 0 := (Finset.sum_mul _ _ _).symm
      _ = ∑ r ∈ Finset.range M₂, if P r then (1 : ℝ) else 0 := by rw [h18_card, one_mul]
  have ha_iff : ∀ a, (a ≡ c₁ [MOD 18] ∧ P a) ↔ a % Q ∈ good := fun a => by
    have h18 : a ≡ c₁ [MOD 18] ↔ a % Q ≡ c₁ [MOD 18] := by
      simp only [Nat.ModEq, Q, Nat.mod_mod_of_dvd _ (dvd_mul_right 18 M₂)]
    have hP_q : P a ↔ P (a % Q) := by
      rw [hP_mod a, hP_mod (a % Q), Nat.mod_mod_of_dvd _ (dvd_mul_left M₂ 18)]
    simp only [good, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hQ_pos, true_and, h18, hP_q]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgood_sub with hc0 | hc1
  · have hge : good = ∅ := Finset.card_eq_zero.mp hc0
    have hflt0 : (Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧ P a) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hm := (ha_iff a).mp (Finset.mem_filter.mp ha).2
      rw [hge] at hm
      exact Finset.notMem_empty _ hm
    have hsum0 : ∑ r ∈ Finset.range M₂, (if P r then (1 : ℝ) else 0) = 0 := by
      rw [← hgood_sum, hc0]; norm_num
    rw [hflt0, hsum0, Finset.card_empty]; norm_num
  · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hc1
    have hz_mem : z ∈ good := hz_eq ▸ Finset.mem_singleton_self z
    have hzQ : z < Q := Finset.mem_range.mp (Finset.mem_filter.mp hz_mem).1
    have hflt_eq : (Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧ P a) =
        (Finset.Ioc L U).filter (fun a => a ≡ z [MOD Q]) := by
      ext a
      simp only [Finset.mem_filter]
      rw [ha_iff a, hz_eq, Finset.mem_singleton]
      simp only [Nat.ModEq, Nat.mod_eq_of_lt hzQ]
    have hsum1 : ∑ r ∈ Finset.range M₂, (if P r then (1 : ℝ) else 0) = 1 := by
      rw [← hgood_sum, hc1]; norm_num
    rw [hflt_eq, hsum1, mul_one, ← div_eq_mul_inv, div_div, show (18 : ℝ) * (M₂ : ℝ) = (Q : ℝ) by simp [Q]]
    exact card_Ioc_filter_modEq_sub_le_one L U Q z hLU hQ_pos

private lemma truncation_eq_sum_smallSubsets {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) (r : ℕ) :
    truncation P w r = ∑ u ∈ smallSubsets P r, (-1 : ℝ) ^ u.card * ∏ p ∈ u, w p := by
  dsimp [truncation, elementary]
  have hdisj : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint (fun j => P.powersetCard j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu1 hu2
    exact hij ((Finset.mem_powersetCard.mp hu1).2.symm.trans (Finset.mem_powersetCard.mp hu2).2)
  have hbi : (Finset.range (r + 1)).biUnion (fun j => P.powersetCard j) = smallSubsets P r := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, smallSubsets,
      Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨j, hj, huP, huc⟩ => ⟨huP, by omega⟩, fun ⟨huP, huc⟩ => ⟨u.card, by omega, huP, rfl⟩⟩
  rw [← hbi, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [(Finset.mem_powersetCard.mp hu).2]

private lemma box_eq_sum_choices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (hdisj : Pairwise fun i₁ i₂ => Disjoint (P i₁) (P i₂))
    (w : ℕ → ℝ) (r : ι → ℕ) :
    FareyBrun.box P w (fun j => 2 * r j) =
      ∑ f ∈ choices P (fun j => 2 * r j), sign f * ∏ p ∈ selected f, w p := by
  dsimp [FareyBrun.box]
  simp_rw [truncation_eq_sum_smallSubsets]
  rw [Finset.prod_univ_sum (t := fun j => smallSubsets (P j) (2 * r j))
    (f := fun _ s => (-1 : ℝ) ^ s.card * ∏ p ∈ s, w p)]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf_sub : ∀ j, f j ⊆ P j := fun j =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf j)).1
  have hdisj_f : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := fun i _ j _ hij =>
    Finset.disjoint_of_subset_left (hf_sub i) (Finset.disjoint_of_subset_right (hf_sub j) (hdisj hij))
  rw [show ∏ j, (-1 : ℝ) ^ (f j).card * ∏ p ∈ f j, w p =
      (∏ j, (-1 : ℝ) ^ (f j).card) * (∏ j, ∏ p ∈ f j, w p) by rw [Finset.prod_mul_distrib]]
  dsimp [sign, selected]
  rw [Finset.prod_biUnion hdisj_f]

private lemma prod_ite_ind_eq {α : Type*} (s : Finset α) (C : α → Prop) [DecidablePred C] :
    ∏ p ∈ s, (if C p then (1 : ℝ) else 0) = if ∀ p ∈ s, C p then (1 : ℝ) else 0 := by
  by_cases h : ∀ p ∈ s, C p
  · simp only [eq_true h, ↓reduceIte]
    exact Finset.prod_eq_one fun p hp => by simp only [eq_true (h p hp), ↓reduceIte]
  · simp only [eq_false h, ↓reduceIte]
    push Not at h
    obtain ⟨p, hp, hnp⟩ := h
    exact Finset.prod_eq_zero hp (by simp only [eq_false hnp, ↓reduceIte])

private lemma sum_range_mul_fun_of_coprime (M₁ M₂ : ℕ) (h1 : 0 < M₁) (h2 : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) (f g : ℕ → ℝ)
    (hf : ∀ x, f x = f (x % M₁)) (hg : ∀ x, g x = g (x % M₂)) :
    ∑ x ∈ Finset.range (M₁ * M₂), f x * g x =
      (∑ r ∈ Finset.range M₁, f r) * (∑ s ∈ Finset.range M₂, g s) := by
  have hm_pos : 0 < M₁ * M₂ := Nat.mul_pos h1 h2
  have hbij : ∑ x ∈ Finset.range (M₁ * M₂), f x * g x =
      ∑ p ∈ Finset.range M₁ ×ˢ Finset.range M₂, f p.1 * g p.2 := by
    refine Finset.sum_bij'
      (fun x _ => (x % M₁, x % M₂))
      (fun p _ => (Nat.chineseRemainder hcop p.1 p.2).1 % (M₁ * M₂))
      (fun x _ => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h1),
        Finset.mem_range.mpr (Nat.mod_lt _ h2)⟩)
      (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ hm_pos))
      (fun x hx => by
        have hcrt := (Nat.chineseRemainder hcop (x % M₁) (x % M₂)).2
        have hmod12 : (Nat.chineseRemainder hcop (x % M₁) (x % M₂)).1 ≡ x [MOD M₁ * M₂] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨hcrt.1.trans (Nat.mod_modEq x M₁), hcrt.2.trans (Nat.mod_modEq x M₂)⟩
        change (Nat.chineseRemainder hcop (x % M₁) (x % M₂)).1 % (M₁ * M₂) = x
        rw [hmod12, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)])
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hcrt := (Nat.chineseRemainder hcop p.1 p.2).2
        ext
        · change ((Nat.chineseRemainder hcop p.1 p.2).1 % (M₁ * M₂)) % M₁ = p.1
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right M₁ M₂), hcrt.1, Nat.mod_eq_of_lt (Finset.mem_range.mp hp1)]
        · change ((Nat.chineseRemainder hcop p.1 p.2).1 % (M₁ * M₂)) % M₂ = p.2
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left M₂ M₁), hcrt.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hp2)])
      (fun x _ => by rw [hf x, hg x])
  rw [hbij, Finset.sum_product, ← Finset.sum_mul_sum]

private lemma sum_range_prod_of_pairwise_coprime {κ : Type*} [DecidableEq κ]
    (s : Finset κ) (Q : κ → ℕ) (hQpos : ∀ k ∈ s, 0 < Q k)
    (hcop : (s : Set κ).Pairwise (fun i j => Nat.Coprime (Q i) (Q j)))
    (F : κ → ℕ → ℝ) (hF : ∀ k ∈ s, ∀ x, F k x = F k (x % Q k)) :
    ∑ x ∈ Finset.range (∏ k ∈ s, Q k), ∏ k ∈ s, F k x =
      ∏ k ∈ s, ∑ r ∈ Finset.range (Q k), F k r := by
  induction s using Finset.induction with
  | empty => simp
  | @insert k t hkt ih =>
    have hQk : 0 < Q k := hQpos k (Finset.mem_insert_self k t)
    have hQt_pos : ∀ j ∈ t, 0 < Q j := fun j hj => hQpos j (Finset.mem_insert_of_mem hj)
    have hQprod_pos : 0 < ∏ j ∈ t, Q j := Finset.prod_pos hQt_pos
    have hcop_kt : Nat.Coprime (Q k) (∏ j ∈ t, Q j) :=
      Nat.Coprime.prod_right fun j hj => hcop (Finset.mem_insert_self k t)
        (Finset.mem_insert_of_mem hj) (fun heq => hkt (heq ▸ hj))
    have hcop_t : (t : Set κ).Pairwise (fun i j => Nat.Coprime (Q i) (Q j)) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert k t))
    have hFt : ∀ j ∈ t, ∀ x, F j x = F j (x % Q j) := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hprodF : ∀ x, (∏ j ∈ t, F j x) = ∏ j ∈ t, F j (x % ∏ l ∈ t, Q l) := fun x => by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hFt j hj x, hFt j hj (x % ∏ l ∈ t, Q l),
        Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem Q hj)]
    rw [Finset.prod_insert hkt]
    simp_rw [Finset.prod_insert hkt]
    rw [sum_range_mul_fun_of_coprime (Q k) (∏ j ∈ t, Q j) hQk hQprod_pos hcop_kt
      (F k) (fun x => ∏ j ∈ t, F j x) (hF k (Finset.mem_insert_self k t)) hprodF]
    rw [ih hQt_pos hcop_t hFt]

private lemma coprime_18_prod_primes (S : Finset ℕ) (hPr : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) :
    Nat.Coprime 18 (∏ p ∈ S, p) :=
  Nat.Coprime.prod_right fun p hp => by
    have hpPr := (hPr p hp).1
    have hp5 := (hPr p hp).2
    exact (hpPr.coprime_iff_not_dvd.mpr fun hd => by
      have : p ≤ 18 := Nat.le_of_dvd (by norm_num) hd
      have : p ∣ 2 ∨ p ∣ 9 := hpPr.dvd_mul.mp (by simpa [show 18 = 2 * 9 by norm_num] using hd)
      rcases this with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
      · have : p ∣ 3 * 3 := h
        rcases hpPr.dvd_mul.mp this with h3 | h3 <;>
          exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)).symm

private lemma mod_prod_primes_eq (S : Finset ℕ) (hPr : ∀ p ∈ S, Nat.Prime p) {x y : ℕ}
    (h : ∀ p ∈ S, x % p = y % p) :
    x ≡ y [MOD ∏ p ∈ S, p] := by
  induction S using Finset.induction with
  | empty => simp only [Finset.prod_empty, Nat.modEq_one]
  | @insert p s hps ih =>
    have hpPr := hPr p (Finset.mem_insert_self p s)
    have hsPr : ∀ q ∈ s, Nat.Prime q := fun q hq => hPr q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => by
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (hpPr.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpPr (hsPr q hq)).mp hd))
    rw [Finset.prod_insert hps]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨h p (Finset.mem_insert_self p s), ih hsPr fun q hq => h q (Finset.mem_insert_of_mem hq)⟩

private lemma ite_mul_ite_ind (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = if P ∧ Q then (1 : ℝ) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma prod6_sum_eq {α1 α2 α3 α4 α5 α6 : Type*}
    (s1 : Finset α1) (s2 : Finset α2) (s3 : Finset α3) (s4 : Finset α4) (s5 : Finset α5) (s6 : Finset α6)
    (c : ℝ) (f1 : α1 → ℝ) (f2 : α2 → ℝ) (f3 : α3 → ℝ) (f4 : α4 → ℝ) (f5 : α5 → ℝ) (f6 : α6 → ℝ) :
    c * (∑ x1 ∈ s1, f1 x1) * (∑ x2 ∈ s2, f2 x2) * (∑ x3 ∈ s3, f3 x3) *
        (∑ x4 ∈ s4, f4 x4) * (∑ x5 ∈ s5, f5 x5) * (∑ x6 ∈ s6, f6 x6) =
      ∑ x1 ∈ s1, ∑ x2 ∈ s2, ∑ x3 ∈ s3, ∑ x4 ∈ s4, ∑ x5 ∈ s5, ∑ x6 ∈ s6,
        c * f1 x1 * f2 x2 * f3 x3 * f4 x4 * f5 x5 * f6 x6 := by
  rw [show c * (∑ x1 ∈ s1, f1 x1) = ∑ x1 ∈ s1, c * f1 x1 from Finset.mul_sum _ _ _]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [show (c * f1 x1) * (∑ x2 ∈ s2, f2 x2) = ∑ x2 ∈ s2, c * f1 x1 * f2 x2 from Finset.mul_sum _ _ _]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [show (c * f1 x1 * f2 x2) * (∑ x3 ∈ s3, f3 x3) =
      ∑ x3 ∈ s3, c * f1 x1 * f2 x2 * f3 x3 from Finset.mul_sum _ _ _]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x3 _ => ?_
  rw [show (c * f1 x1 * f2 x2 * f3 x3) * (∑ x4 ∈ s4, f4 x4) =
      ∑ x4 ∈ s4, c * f1 x1 * f2 x2 * f3 x3 * f4 x4 from Finset.mul_sum _ _ _]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x4 _ => ?_
  rw [show (c * f1 x1 * f2 x2 * f3 x3 * f4 x4) * (∑ x5 ∈ s5, f5 x5) =
      ∑ x5 ∈ s5, c * f1 x1 * f2 x2 * f3 x3 * f4 x4 * f5 x5 from Finset.mul_sum _ _ _]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x5 _ => Finset.mul_sum _ _ _

private lemma truncation_even_nonneg (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, w p = 0 ∨ w p = 1) (r : ℕ) :
    0 ≤ truncation P w (2 * r) := by
  have hb := bonferroni P w (fun p hp => by rcases hw p hp with h | h <;> simp [h]) (2 * r)
  simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
  have hp : 0 ≤ ∏ i ∈ P, (1 - w i) :=
    Finset.prod_nonneg fun p hp => by rcases hw p hp with h | h <;> simp [h]
  linarith [hb.1, hp]

private noncomputable def crtBlkY {Y : ℕ} (bpY : ChenBrunPart 5 Y) (S P_W : Finset ℕ) (m : ℕ) (i : bpY.ι) : ℝ :=
  ((∏ p ∈ bpY.P i, p : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.range (∏ p ∈ bpY.P i, p),
    (if ∀ p ∈ S ∩ bpY.P i, (a + 2) % p = 0 then (1 : ℝ) else 0) *
    truncation (bpY.P i) (fun p => if a % p = 0 then 1 else 0) (2 * bpY.r i) *
    truncation (bpY.P i \ P_W) (fun p => if (a + 2) % p = 0 then 1 else 0) (2 * bpY.r i) *
    truncation (bpY.P i) (fun p => if a % p = m % p then 1 else 0) (2 * bpY.r i) *
    truncation (bpY.P i) (fun p => if a % p = (m + 2) % p then 1 else 0) (2 * bpY.r i)

private noncomputable def crtBlkB {Y Z1 : ℕ} (bpB : ChenBrunPart Y Z1) (m : ℕ) (j : bpB.ι) : ℝ :=
  ((∏ p ∈ bpB.P j, p : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.range (∏ p ∈ bpB.P j, p),
    truncation (bpB.P j) (fun p => if a % p = m % p then 1 else 0) (2 * bpB.r j) *
    truncation (bpB.P j) (fun p => if a % p = (m + 2) % p then 1 else 0) (2 * bpB.r j)

private lemma global_crt_Ioc_to_Qall {Y Z1 : ℕ}
    (bpY : ChenBrunPart 5 Y) (bpB : ChenBrunPart Y Z1)
    (hY5 : 5 ≤ Y) (m L U c₁ : ℕ) (hLU : L ≤ U) (hUm : U ≤ m)
    (S P_W : Finset ℕ) (hS_sub : S ⊆ (Finset.Ico 5 Y).filter Nat.Prime) :
    ∑ a ∈ Finset.Ioc L U,
        (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a + 2 then (1 : ℝ) else 0) *
        brunU_part bpY a *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a + 2 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
        brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a) ≤
      ((U - L : ℕ) : ℝ) / 18 *
        (((∏ p ∈ (Finset.Ico 5 Y).filter Nat.Prime ∪ (Finset.Ico Y Z1).filter Nat.Prime, p : ℕ) : ℝ)⁻¹ *
          ∑ a ∈ Finset.range (∏ p ∈ (Finset.Ico 5 Y).filter Nat.Prime ∪ (Finset.Ico Y Z1).filter Nat.Prime, p),
            (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
            FareyBrun.box bpY.P (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
            FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
            FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
            FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
            FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
            FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)) +
      (((choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
        ((choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) := by
  classical
  set C1 := choices bpY.P (fun i => 2 * bpY.r i)
  set C2 := choices (fun j => bpY.P j \ P_W) (fun i => 2 * bpY.r i)
  set C3 := choices bpB.P (fun j => 2 * bpB.r j)
  have hC2_sub : C2 ⊆ C1 := by
    intro f hf
    dsimp [C2, C1, choices] at hf ⊢
    rw [Fintype.mem_piFinset] at hf ⊢
    intro i
    have hfi := Finset.mem_filter.mp (hf i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hfi.1).trans Finset.sdiff_subset), hfi.2⟩
  set P_Y := (Finset.Ico 5 Y).filter Nat.Prime
  set P_B := (Finset.Ico Y Z1).filter Nat.Prime
  set P_all := P_Y ∪ P_B
  have hPY_eq : Finset.univ.biUnion bpY.P = P_Y := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_Y, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpY.hprime i p hi).2.1, (bpY.hprime i p hi).2.2.1⟩, (bpY.hprime i p hi).1⟩,
      fun ⟨hico, hp⟩ => bpY.hcover p hico hp⟩
  have hPB_eq : Finset.univ.biUnion bpB.P = P_B := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_B, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpB.hprime j p hj).2.1, (bpB.hprime j p hj).2.2.1⟩, (bpB.hprime j p hj).1⟩,
      fun ⟨hico, hp⟩ => bpB.hcover p hico hp⟩
  have hPall_Pr : ∀ p ∈ P_all, Nat.Prime p ∧ 5 ≤ p := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · have hf := Finset.mem_filter.mp h
      exact ⟨hf.2, (Finset.mem_Ico.mp hf.1).1⟩
    · have hf := Finset.mem_filter.mp h
      exact ⟨hf.2, hY5.trans (Finset.mem_Ico.mp hf.1).1⟩
  have hPYB_disj : Disjoint P_Y P_B := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
    omega
  set Q_Y : bpY.ι → ℕ := fun i => ∏ p ∈ bpY.P i, p
  set Q_B : bpB.ι → ℕ := fun j => ∏ p ∈ bpB.P j, p
  set Q_Y_all := ∏ i : bpY.ι, Q_Y i
  set Q_B_all := ∏ j : bpB.ι, Q_B j
  set Q_all := Q_Y_all * Q_B_all
  have hQY_pos : ∀ i, 0 < Q_Y i := fun i => Finset.prod_pos fun p hp => (bpY.hprime i p hp).1.pos
  have hQB_pos : ∀ j, 0 < Q_B j := fun j => Finset.prod_pos fun p hp => (bpB.hprime j p hp).1.pos
  have hQY_all_pos : 0 < Q_Y_all := Finset.prod_pos fun i _ => hQY_pos i
  have hQB_all_pos : 0 < Q_B_all := Finset.prod_pos fun j _ => hQB_pos j
  have hQall_pos : 0 < Q_all := Nat.mul_pos hQY_all_pos hQB_all_pos
  have hQY_all_eq : Q_Y_all = ∏ p ∈ P_Y, p := by
    rw [← hPY_eq]
    exact (Finset.prod_biUnion fun i _ j _ hij => bpY.hdisj hij).symm
  have hQB_all_eq : Q_B_all = ∏ p ∈ P_B, p := by
    rw [← hPB_eq]
    exact (Finset.prod_biUnion fun i _ j _ hij => bpB.hdisj hij).symm
  have hQall_eq : Q_all = ∏ p ∈ P_all, p := by
    dsimp [Q_all, P_all]; rw [hQY_all_eq, hQB_all_eq, Finset.prod_union hPYB_disj]
  have hcop_YB : Nat.Coprime Q_Y_all Q_B_all := by
    rw [hQY_all_eq, hQB_all_eq]
    exact Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => by
      have hpP := (Finset.mem_filter.mp hp).2
      have hqP := (Finset.mem_filter.mp hq).2
      have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hPYB_disj hp (heq ▸ hq)
      exact hpP.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp hd)
  -- Expand each of the 6 boxes via box_eq_sum_choices at every a ∈ Ioc L U
  have hdisjY2 : Pairwise fun i₁ i₂ => Disjoint (bpY.P i₁ \ P_W) (bpY.P i₂ \ P_W) :=
    fun i₁ i₂ hij => Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset (bpY.hdisj hij))
  have hLHS_eq : ∑ a ∈ Finset.Ioc L U,
        (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a + 2 then (1 : ℝ) else 0) *
        brunU_part bpY a *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a + 2 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
        brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a) =
      ∑ f1 ∈ C1, ∑ f2 ∈ C2, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3,
        (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
          (((Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧
            (∀ p ∈ S, (a + 2) % p = 0) ∧
            (∀ p ∈ selected f1, a % p = 0) ∧
            (∀ p ∈ selected f2, (a + 2) % p = 0) ∧
            (∀ p ∈ selected f3, a % p = m % p) ∧
            (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧
            (∀ p ∈ selected g3, a % p = m % p) ∧
            (∀ p ∈ selected g4, a % p = (m + 2) % p))).card : ℝ) := by
    have hterm_a : ∀ a ∈ Finset.Ioc L U,
        (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a + 2 then (1 : ℝ) else 0) *
        brunU_part bpY a *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a + 2 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
        brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a) =
        ∑ f1 ∈ C1, ∑ f2 ∈ C2, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3,
          (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
            if a ≡ c₁ [MOD 18] ∧
              (∀ p ∈ S, (a + 2) % p = 0) ∧
              (∀ p ∈ selected f1, a % p = 0) ∧
              (∀ p ∈ selected f2, (a + 2) % p = 0) ∧
              (∀ p ∈ selected f3, a % p = m % p) ∧
              (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧
              (∀ p ∈ selected g3, a % p = m % p) ∧
              (∀ p ∈ selected g4, a % p = (m + 2) % p) then (1 : ℝ) else 0 := fun a ha => by
      have ha_m : a ≤ m := (Finset.mem_Ioc.mp ha).2.trans hUm
      have ha_m2 : a ≤ m + 2 := ha_m.trans (by omega)
      have hsel_sub : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ)
          {f : ι → Finset ℕ}, f ∈ choices P r → selected f ⊆ Finset.univ.biUnion P := by
        intro ι _ _ P r f hf p hp
        rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_powerset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).1 hpi⟩
      have hdvd_mod_m : ∀ p, p ∣ m - a ↔ a % p = m % p := fun p => by
        rcases eq_or_ne p 0 with rfl | hp0
        · simp only [zero_dvd_iff, Nat.mod_zero]; omega
        · constructor
          · intro h
            have hadd : m - a + a = m := Nat.sub_add_cancel ha_m
            rw [← hadd, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h, zero_add, Nat.mod_mod]
          · intro h
            refine ⟨m / p - a / p, ?_⟩
            zify [ha_m, Nat.div_le_div_right ha_m]
            have hm_dm := Nat.div_add_mod m p
            have ha_dm := Nat.div_add_mod a p
            linarith
      have hdvd_mod_m2 : ∀ p, p ∣ m + 2 - a ↔ a % p = (m + 2) % p := fun p => by
        rcases eq_or_ne p 0 with rfl | hp0
        · simp only [zero_dvd_iff, Nat.mod_zero]; omega
        · constructor
          · intro h
            have hadd : m + 2 - a + a = m + 2 := Nat.sub_add_cancel ha_m2
            rw [← hadd, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h, zero_add, Nat.mod_mod]
          · intro h
            refine ⟨(m + 2) / p - a / p, ?_⟩
            zify [ha_m2, Nat.div_le_div_right ha_m2]
            have hm_dm := Nat.div_add_mod (m + 2) p
            have ha_dm := Nat.div_add_mod a p
            linarith
      have hb1 : brunU_part bpY a = ∑ f1 ∈ C1, sign f1 * (if ∀ p ∈ selected f1, a % p = 0 then (1 : ℝ) else 0) := by
        dsimp [brunU_part, ChenBridge.brunUpper]
        rw [box_eq_sum_choices bpY.P bpY.hdisj]
        refine Finset.sum_congr rfl fun f1 _ => ?_
        simp_rw [Nat.dvd_iff_mod_eq_zero]; rw [prod_ite_ind_eq]
      have hb2 : FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a + 2 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) =
          ∑ f2 ∈ C2, sign f2 * (if ∀ p ∈ selected f2, (a + 2) % p = 0 then (1 : ℝ) else 0) := by
        rw [box_eq_sum_choices _ hdisjY2]
        refine Finset.sum_congr rfl fun f2 _ => ?_
        simp_rw [Nat.dvd_iff_mod_eq_zero]; rw [prod_ite_ind_eq]
      have hb3 : brunU_part bpY (m - a) = ∑ f3 ∈ C1, sign f3 * (if ∀ p ∈ selected f3, a % p = m % p then (1 : ℝ) else 0) := by
        dsimp [brunU_part, ChenBridge.brunUpper]
        rw [box_eq_sum_choices bpY.P bpY.hdisj]
        refine Finset.sum_congr rfl fun f3 _ => ?_
        simp_rw [hdvd_mod_m]; rw [prod_ite_ind_eq]
      have hb4 : brunU_part bpY (m + 2 - a) = ∑ f4 ∈ C1, sign f4 * (if ∀ p ∈ selected f4, a % p = (m + 2) % p then (1 : ℝ) else 0) := by
        dsimp [brunU_part, ChenBridge.brunUpper]
        rw [box_eq_sum_choices bpY.P bpY.hdisj]
        refine Finset.sum_congr rfl fun f4 _ => ?_
        simp_rw [hdvd_mod_m2]; rw [prod_ite_ind_eq]
      have hg3 : brunU_part bpB (m - a) = ∑ g3 ∈ C3, sign g3 * (if ∀ p ∈ selected g3, a % p = m % p then (1 : ℝ) else 0) := by
        dsimp [brunU_part, ChenBridge.brunUpper]
        rw [box_eq_sum_choices bpB.P bpB.hdisj]
        refine Finset.sum_congr rfl fun g3 _ => ?_
        simp_rw [hdvd_mod_m]; rw [prod_ite_ind_eq]
      have hg4 : brunU_part bpB (m + 2 - a) = ∑ g4 ∈ C3, sign g4 * (if ∀ p ∈ selected g4, a % p = (m + 2) % p then (1 : ℝ) else 0) := by
        dsimp [brunU_part, ChenBridge.brunUpper]
        rw [box_eq_sum_choices bpB.P bpB.hdisj]
        refine Finset.sum_congr rfl fun g4 _ => ?_
        simp_rw [hdvd_mod_m2]; rw [prod_ite_ind_eq]
      rw [hb1, hb2, hb3, hb4, hg3, hg4]
      simp_rw [Nat.dvd_iff_mod_eq_zero]
      rw [← ite_mul_ite_ind (a ≡ c₁ [MOD 18]) (∀ p ∈ S, (a + 2) % p = 0)]
      rw [prod6_sum_eq]
      refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
        Finset.sum_congr rfl fun f3 _ => Finset.sum_congr rfl fun f4 _ =>
        Finset.sum_congr rfl fun g3 _ => Finset.sum_congr rfl fun g4 _ => ?_
      rw [show (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
          (sign f1 * if ∀ p ∈ selected f1, a % p = 0 then (1 : ℝ) else 0) *
          (sign f2 * if ∀ p ∈ selected f2, (a + 2) % p = 0 then (1 : ℝ) else 0) *
          (sign f3 * if ∀ p ∈ selected f3, a % p = m % p then (1 : ℝ) else 0) *
          (sign f4 * if ∀ p ∈ selected f4, a % p = (m + 2) % p then (1 : ℝ) else 0) *
          (sign g3 * if ∀ p ∈ selected g3, a % p = m % p then (1 : ℝ) else 0) *
          (sign g4 * if ∀ p ∈ selected g4, a % p = (m + 2) % p then (1 : ℝ) else 0) =
          (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
            ((if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
              (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected f1, a % p = 0 then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected f2, (a + 2) % p = 0 then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected f3, a % p = m % p then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected f4, a % p = (m + 2) % p then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected g3, a % p = m % p then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected g4, a % p = (m + 2) % p then (1 : ℝ) else 0)) by ring]
      simp_rw [ite_mul_ite_ind, and_assoc]
    rw [Finset.sum_congr rfl hterm_a]
    simp_rw [Finset.sum_comm (s := Finset.Ioc L U)]
    refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
      Finset.sum_congr rfl fun f3 _ => Finset.sum_congr rfl fun f4 _ =>
      Finset.sum_congr rfl fun g3 _ => Finset.sum_congr rfl fun g4 _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_boole]
  rw [hLHS_eq]
  have hsel_sub : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ)
      {f : ι → Finset ℕ}, f ∈ choices P r → selected f ⊆ Finset.univ.biUnion P := by
    intro ι _ _ P r f hf p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_powerset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).1 hpi⟩
  have hcrt_each : ∀ f1 ∈ C1, ∀ f2 ∈ C2, ∀ f3 ∈ C1, ∀ f4 ∈ C1, ∀ g3 ∈ C3, ∀ g4 ∈ C3,
      (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
        (((Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧
          (∀ p ∈ S, (a + 2) % p = 0) ∧
          (∀ p ∈ selected f1, a % p = 0) ∧
          (∀ p ∈ selected f2, (a + 2) % p = 0) ∧
          (∀ p ∈ selected f3, a % p = m % p) ∧
          (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧
          (∀ p ∈ selected g3, a % p = m % p) ∧
          (∀ p ∈ selected g4, a % p = (m + 2) % p))).card : ℝ) ≤
      (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
        (((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
          if (∀ p ∈ S, (a + 2) % p = 0) ∧
            (∀ p ∈ selected f1, a % p = 0) ∧
            (∀ p ∈ selected f2, (a + 2) % p = 0) ∧
            (∀ p ∈ selected f3, a % p = m % p) ∧
            (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧
            (∀ p ∈ selected g3, a % p = m % p) ∧
            (∀ p ∈ selected g4, a % p = (m + 2) % p) then (1 : ℝ) else 0)) + 1 :=
    fun f1 hf1 f2 hf2 f3 hf3 f4 hf4 g3 hg3 g4 hg4 => by
    let P_supp := S ∪ selected f1 ∪ selected f2 ∪ selected f3 ∪ selected f4 ∪ selected g3 ∪ selected g4
    have hPsupp_sub : P_supp ⊆ P_all := by
      have hs1 : selected f1 ⊆ P_all := (hsel_sub bpY.P _ hf1).trans (by rw [hPY_eq]; exact Finset.subset_union_left)
      have hs2 : selected f2 ⊆ P_all := (hsel_sub bpY.P _ (hC2_sub hf2)).trans (by rw [hPY_eq]; exact Finset.subset_union_left)
      have hs3 : selected f3 ⊆ P_all := (hsel_sub bpY.P _ hf3).trans (by rw [hPY_eq]; exact Finset.subset_union_left)
      have hs4 : selected f4 ⊆ P_all := (hsel_sub bpY.P _ hf4).trans (by rw [hPY_eq]; exact Finset.subset_union_left)
      have hg3s : selected g3 ⊆ P_all := (hsel_sub bpB.P _ hg3).trans (by rw [hPB_eq]; exact Finset.subset_union_right)
      have hg4s : selected g4 ⊆ P_all := (hsel_sub bpB.P _ hg4).trans (by rw [hPB_eq]; exact Finset.subset_union_right)
      have hSs : S ⊆ P_all := hS_sub.trans Finset.subset_union_left
      exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset hSs hs1) hs2) hs3) hs4) hg3s) hg4s
    have hPsupp_Pr : ∀ p ∈ P_supp, Nat.Prime p ∧ 5 ≤ p := fun p hp => hPall_Pr p (hPsupp_sub hp)
    let M₂ := ∏ p ∈ P_supp, p
    have hM2_pos : 0 < M₂ := Finset.prod_pos fun p hp => (hPsupp_Pr p hp).1.pos
    have hcop18 : Nat.Coprime 18 M₂ := coprime_18_prod_primes P_supp hPsupp_Pr
    let P_cond : ℕ → Prop := fun a =>
      (∀ p ∈ S, (a + 2) % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
      (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
      (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
      (∀ p ∈ selected g4, a % p = (m + 2) % p)
    have hP_mod : ∀ x, P_cond x ↔ P_cond (x % M₂) := fun x => by
      have hm_eq : ∀ {s : Finset ℕ}, s ⊆ P_supp → ∀ p ∈ s, (x % M₂) % p = x % p := fun hs p hp =>
        Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem id (hs hp))
      have hadd2 : ∀ {s : Finset ℕ}, s ⊆ P_supp → ∀ p ∈ s, (x % M₂ + 2) % p = (x + 2) % p := fun hs p hp => by
        rw [Nat.add_mod (x % M₂) 2 p, hm_eq hs p hp, ← Nat.add_mod x 2 p]
      have hsub1 : S ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub2 : selected f1 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub3 : selected f2 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub4 : selected f3 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub5 : selected f4 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub6 : selected g3 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub7 : selected g4 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      simp only [P_cond]
      refine and_congr (forall₂_congr fun p hp => by rw [hadd2 hsub1 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub2 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hadd2 hsub3 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub4 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub5 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub6 p hp])
        (forall₂_congr fun p hp => by rw [hm_eq hsub7 p hp]))))))
    have huniq : ∀ r₁ r₂, r₁ < M₂ → r₂ < M₂ → P_cond r₁ → P_cond r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr1 hr2 hP1 hP2
      have hmod_all : ∀ p ∈ P_supp, r₁ % p = r₂ % p := fun p hp => by
        simp only [P_supp, Finset.mem_union] at hp
        rcases hp with (((((h | h) | h) | h) | h) | h) | h
        · have h1 := hP1.1 p h; have h2 := hP2.1 p h
          exact Nat.ModEq.add_right_cancel' 2 (h1.trans h2.symm)
        · rw [hP1.2.1 p h, hP2.2.1 p h]
        · have h1 := hP1.2.2.1 p h; have h2 := hP2.2.2.1 p h
          exact Nat.ModEq.add_right_cancel' 2 (h1.trans h2.symm)
        · rw [hP1.2.2.2.1 p h, hP2.2.2.2.1 p h]
        · rw [hP1.2.2.2.2.1 p h, hP2.2.2.2.2.1 p h]
        · rw [hP1.2.2.2.2.2.1 p h, hP2.2.2.2.2.2.1 p h]
        · rw [hP1.2.2.2.2.2.2 p h, hP2.2.2.2.2.2.2 p h]
      have hmodM2 := mod_prod_primes_eq P_supp (fun p hp => (hPsupp_Pr p hp).1) hmod_all
      rw [← Nat.mod_eq_of_lt hr1, ← Nat.mod_eq_of_lt hr2]; exact hmodM2
    have hcrt := card_Ioc_crt_sub_le_one L U M₂ c₁ hLU hM2_pos hcop18 P_cond hP_mod huniq
    let M_rem := ∏ p ∈ P_all \ P_supp, p
    have hMrem_pos : 0 < M_rem := Finset.prod_pos fun p hp => (hPall_Pr p (Finset.mem_sdiff.mp hp).1).1.pos
    have hQ_split : Q_all = M₂ * M_rem := by
      rw [hQall_eq, ← Finset.prod_sdiff hPsupp_sub]
      exact mul_comm M_rem M₂
    have hcop_rem : Nat.Coprime M₂ M_rem :=
      Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => by
        have hpP := (hPsupp_Pr p hp).1
        have hqP := (hPall_Pr q (Finset.mem_sdiff.mp hq).1).1
        have hne : p ≠ q := fun heq => (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)
        exact hpP.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp hd)
    have havg_eq : (M₂ : ℝ)⁻¹ * ∑ r ∈ Finset.range M₂, (if P_cond r then (1 : ℝ) else 0) =
        (Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all, (if P_cond a then (1 : ℝ) else 0) := by
      have hsmul : ∑ a ∈ Finset.range (M₂ * M_rem), (if P_cond a then (1 : ℝ) else 0) =
          (M_rem : ℝ) * ∑ r ∈ Finset.range M₂, (if P_cond r then (1 : ℝ) else 0) := by
        convert sum_range_mul_of_coprime M₂ M_rem hM2_pos hMrem_pos hcop_rem P_cond hP_mod
      rw [hQ_split, Nat.cast_mul, mul_inv, hsmul]
      have hrem0 : (M_rem : ℝ) ≠ 0 := by exact_mod_cast hMrem_pos.ne'
      field_simp [hrem0]
    have hsign_abs : |sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4| = 1 := by
      have hs1 : ∀ {ι : Type} [Fintype ι] (f : ι → Finset ℕ), |sign f| = 1 := fun f => by
        dsimp [sign]; rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => by simp [abs_pow]
      simp only [abs_mul, hs1]; norm_num
    have hdiff : |(sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
          ((((Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧ P_cond a)).card : ℝ) -
            ((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all, if P_cond a then (1 : ℝ) else 0))| ≤ 1 := by
      rw [abs_mul, hsign_abs, one_mul, ← havg_eq]; convert hcrt
    have hle1 := (abs_le.mp hdiff).2
    rw [mul_sub] at hle1; linarith [hle1]
  have hsum_err : ∑ f1 ∈ C1, ∑ f2 ∈ C2, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3, (1 : ℝ) ≤
      (C1.card : ℝ) ^ 4 * (C3.card : ℝ) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc21 : (C2.card : ℝ) ≤ (C1.card : ℝ) := by exact_mod_cast Finset.card_le_card hC2_sub
    have h1 : (C1.card : ℝ) * ((C2.card : ℝ) * ((C1.card : ℝ) * ((C1.card : ℝ) * ((C3.card : ℝ) * (C3.card : ℝ))))) ≤
        (C1.card : ℝ) * ((C1.card : ℝ) * ((C1.card : ℝ) * ((C1.card : ℝ) * ((C3.card : ℝ) * (C3.card : ℝ))))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hc21 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))) (by positivity)
    exact h1.trans_eq (by ring)
  have hmain_sum : ∑ f1 ∈ C1, ∑ f2 ∈ C2, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3,
        (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
          (((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
            if (∀ p ∈ S, (a + 2) % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
              (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
              (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
              (∀ p ∈ selected g4, a % p = (m + 2) % p) then (1 : ℝ) else 0)) =
      ((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
        (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box bpY.P (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)) := by
    have hsw : ∀ a ∈ Finset.range Q_all,
        (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box bpY.P (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) =
        ∑ f1 ∈ C1, ∑ f2 ∈ C2, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3,
          (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
            if (∀ p ∈ S, (a + 2) % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
              (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
              (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
              (∀ p ∈ selected g4, a % p = (m + 2) % p) then (1 : ℝ) else 0 := fun a _ => by
      rw [box_eq_sum_choices bpY.P bpY.hdisj, box_eq_sum_choices _ hdisjY2,
        box_eq_sum_choices bpY.P bpY.hdisj, box_eq_sum_choices bpY.P bpY.hdisj,
        box_eq_sum_choices bpB.P bpB.hdisj, box_eq_sum_choices bpB.P bpB.hdisj]
      simp_rw [prod_ite_ind_eq]
      rw [prod6_sum_eq]
      refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
        Finset.sum_congr rfl fun f3 _ => Finset.sum_congr rfl fun f4 _ =>
        Finset.sum_congr rfl fun g3 _ => Finset.sum_congr rfl fun g4 _ => ?_
      rw [show (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
          (sign f1 * if ∀ p ∈ selected f1, a % p = 0 then (1 : ℝ) else 0) *
          (sign f2 * if ∀ p ∈ selected f2, (a + 2) % p = 0 then (1 : ℝ) else 0) *
          (sign f3 * if ∀ p ∈ selected f3, a % p = m % p then (1 : ℝ) else 0) *
          (sign f4 * if ∀ p ∈ selected f4, a % p = (m + 2) % p then (1 : ℝ) else 0) *
          (sign g3 * if ∀ p ∈ selected g3, a % p = m % p then (1 : ℝ) else 0) *
          (sign g4 * if ∀ p ∈ selected g4, a % p = (m + 2) % p then (1 : ℝ) else 0) =
          (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
            ((if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected f1, a % p = 0 then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected f2, (a + 2) % p = 0 then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected f3, a % p = m % p then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected f4, a % p = (m + 2) % p then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected g3, a % p = m % p then (1 : ℝ) else 0) *
              (if ∀ p ∈ selected g4, a % p = (m + 2) % p then (1 : ℝ) else 0)) by ring]
      simp_rw [ite_mul_ite_ind, and_assoc]
    symm
    rw [Finset.sum_congr rfl hsw]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f1 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f2 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f3 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f4 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g3 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g4 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    symm
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hsum_all := Finset.sum_le_sum fun f1 hf1 => Finset.sum_le_sum fun f2 hf2 =>
    Finset.sum_le_sum fun f3 hf3 => Finset.sum_le_sum fun f4 hf4 =>
    Finset.sum_le_sum fun g3 hg3 => Finset.sum_le_sum fun g4 hg4 =>
      hcrt_each f1 hf1 f2 hf2 f3 hf3 f4 hf4 g3 hg3 g4 hg4
  simp only [Finset.sum_add_distrib] at hsum_all
  rw [hmain_sum] at hsum_all
  rw [hQall_eq] at hsum_all
  exact hsum_all.trans (add_le_add le_rfl hsum_err)

private lemma global_crt_Qall_factor {Y Z1 : ℕ}
    (bpY : ChenBrunPart 5 Y) (bpB : ChenBrunPart Y Z1) (_hY5 : 5 ≤ Y) (m : ℕ)
    (S P_W : Finset ℕ) (hS_sub : S ⊆ (Finset.Ico 5 Y).filter Nat.Prime) :
    (((∏ p ∈ (Finset.Ico 5 Y).filter Nat.Prime ∪ (Finset.Ico Y Z1).filter Nat.Prime, p : ℕ) : ℝ)⁻¹ *
      ∑ a ∈ Finset.range (∏ p ∈ (Finset.Ico 5 Y).filter Nat.Prime ∪ (Finset.Ico Y Z1).filter Nat.Prime, p),
        (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box bpY.P (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)) =
      (∏ i : bpY.ι, crtBlkY bpY S P_W m i) * (∏ j : bpB.ι, crtBlkB bpB m j) := by
  classical
  set P_Y := (Finset.Ico 5 Y).filter Nat.Prime
  set P_B := (Finset.Ico Y Z1).filter Nat.Prime
  set P_all := P_Y ∪ P_B
  have hPY_eq : Finset.univ.biUnion bpY.P = P_Y := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_Y, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpY.hprime i p hi).2.1, (bpY.hprime i p hi).2.2.1⟩, (bpY.hprime i p hi).1⟩,
      fun ⟨hico, hp⟩ => bpY.hcover p hico hp⟩
  have hPB_eq : Finset.univ.biUnion bpB.P = P_B := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_B, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpB.hprime j p hj).2.1, (bpB.hprime j p hj).2.2.1⟩, (bpB.hprime j p hj).1⟩,
      fun ⟨hico, hp⟩ => bpB.hcover p hico hp⟩
  have hPYB_disj : Disjoint P_Y P_B := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
    omega
  set Q_Y : bpY.ι → ℕ := fun i => ∏ p ∈ bpY.P i, p
  set Q_B : bpB.ι → ℕ := fun j => ∏ p ∈ bpB.P j, p
  set Q_Y_all := ∏ i : bpY.ι, Q_Y i
  set Q_B_all := ∏ j : bpB.ι, Q_B j
  set Q_all := Q_Y_all * Q_B_all
  have hQY_pos : ∀ i, 0 < Q_Y i := fun i => Finset.prod_pos fun p hp => (bpY.hprime i p hp).1.pos
  have hQB_pos : ∀ j, 0 < Q_B j := fun j => Finset.prod_pos fun p hp => (bpB.hprime j p hp).1.pos
  have hQY_all_pos : 0 < Q_Y_all := Finset.prod_pos fun i _ => hQY_pos i
  have hQB_all_pos : 0 < Q_B_all := Finset.prod_pos fun j _ => hQB_pos j
  have hQY_all_eq : Q_Y_all = ∏ p ∈ P_Y, p := by
    rw [← hPY_eq]; exact (Finset.prod_biUnion fun i _ j _ hij => bpY.hdisj hij).symm
  have hQB_all_eq : Q_B_all = ∏ p ∈ P_B, p := by
    rw [← hPB_eq]; exact (Finset.prod_biUnion fun i _ j _ hij => bpB.hdisj hij).symm
  have hQall_eq : Q_all = ∏ p ∈ P_all, p := by
    dsimp [Q_all, P_all]; rw [hQY_all_eq, hQB_all_eq, Finset.prod_union hPYB_disj]
  have hcop_YB : Nat.Coprime Q_Y_all Q_B_all := by
    rw [hQY_all_eq, hQB_all_eq]
    exact Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => by
      have hpP := (Finset.mem_filter.mp hp).2
      have hqP := (Finset.mem_filter.mp hq).2
      have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hPYB_disj hp (heq ▸ hq)
      exact hpP.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp hd)
  rw [← hQall_eq]
  -- Factor Q_all average into block products over bpY.ι and bpB.ι
  have hS_split : ∀ a, (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) =
      ∏ i : bpY.ι, if ∀ p ∈ S ∩ bpY.P i, (a + 2) % p = 0 then (1 : ℝ) else 0 := fun a => by
    rw [← prod_ite_ind_eq]
    have hS_bi : Finset.univ.biUnion (fun i : bpY.ι => S ∩ bpY.P i) = S := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨fun ⟨i, hpS, _⟩ => hpS, fun hpS => ?_⟩
      have hpY : p ∈ P_Y := hS_sub hpS
      obtain ⟨i, hi⟩ := (by rw [← hPY_eq] at hpY; exact Finset.mem_biUnion.mp hpY : ∃ i ∈ Finset.univ, p ∈ bpY.P i)
      exact ⟨i, hpS, hi.2⟩
    have hdisj_S : ((Finset.univ : Finset bpY.ι) : Set bpY.ι).PairwiseDisjoint (fun i => S ∩ bpY.P i) :=
      fun i _ j _ hij => Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (bpY.hdisj hij))
    rw [← hS_bi, Finset.prod_biUnion hdisj_S]
    refine Finset.prod_congr rfl fun i _ => ?_
    convert prod_ite_ind_eq (S ∩ bpY.P i) (fun p => (a + 2) % p = 0)
  let fY : bpY.ι → ℕ → ℝ := fun i a =>
    (if ∀ p ∈ S ∩ bpY.P i, (a + 2) % p = 0 then (1 : ℝ) else 0) *
    truncation (bpY.P i) (fun p => if a % p = 0 then 1 else 0) (2 * bpY.r i) *
    truncation (bpY.P i \ P_W) (fun p => if (a + 2) % p = 0 then 1 else 0) (2 * bpY.r i) *
    truncation (bpY.P i) (fun p => if a % p = m % p then 1 else 0) (2 * bpY.r i) *
    truncation (bpY.P i) (fun p => if a % p = (m + 2) % p then 1 else 0) (2 * bpY.r i)
  let fB : bpB.ι → ℕ → ℝ := fun j a =>
    truncation (bpB.P j) (fun p => if a % p = m % p then 1 else 0) (2 * bpB.r j) *
    truncation (bpB.P j) (fun p => if a % p = (m + 2) % p then 1 else 0) (2 * bpB.r j)
  have hfY_mod : ∀ i a, fY i a = fY i (a % Q_Y i) := fun i a => by
    have hmod_p : ∀ p ∈ bpY.P i, (a % Q_Y i) % p = a % p := fun p hp =>
      Nat.mod_mod_of_dvd a (Finset.dvd_prod_of_mem id hp)
    have hmod_p2 : ∀ p ∈ bpY.P i, (a % Q_Y i + 2) % p = (a + 2) % p := fun p hp => by
      rw [Nat.add_mod (a % Q_Y i) 2 p, hmod_p p hp, ← Nat.add_mod a 2 p]
    have hS' : (if ∀ p ∈ S ∩ bpY.P i, (a + 2) % p = 0 then (1 : ℝ) else 0) =
        if ∀ p ∈ S ∩ bpY.P i, (a % Q_Y i + 2) % p = 0 then (1 : ℝ) else 0 := by
      congr 1; apply propext; exact forall₂_congr fun p hp => by rw [hmod_p2 p (Finset.mem_inter.mp hp).2]
    have ht1 : truncation (bpY.P i) (fun p => if a % p = 0 then 1 else 0) (2 * bpY.r i) =
        truncation (bpY.P i) (fun p => if (a % Q_Y i) % p = 0 then 1 else 0) (2 * bpY.r i) := by
      dsimp [truncation, elementary]
      refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun u hu =>
        Finset.prod_congr rfl fun p hp => by rw [hmod_p p ((Finset.mem_powersetCard.mp hu).1 hp)])
    have ht2 : truncation (bpY.P i \ P_W) (fun p => if (a + 2) % p = 0 then 1 else 0) (2 * bpY.r i) =
        truncation (bpY.P i \ P_W) (fun p => if (a % Q_Y i + 2) % p = 0 then 1 else 0) (2 * bpY.r i) := by
      dsimp [truncation, elementary]
      refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun u hu =>
        Finset.prod_congr rfl fun p hp => by rw [hmod_p2 p (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hu).1 hp)).1])
    have ht3 : truncation (bpY.P i) (fun p => if a % p = m % p then 1 else 0) (2 * bpY.r i) =
        truncation (bpY.P i) (fun p => if (a % Q_Y i) % p = m % p then 1 else 0) (2 * bpY.r i) := by
      dsimp [truncation, elementary]
      refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun u hu =>
        Finset.prod_congr rfl fun p hp => by rw [hmod_p p ((Finset.mem_powersetCard.mp hu).1 hp)])
    have ht4 : truncation (bpY.P i) (fun p => if a % p = (m + 2) % p then 1 else 0) (2 * bpY.r i) =
        truncation (bpY.P i) (fun p => if (a % Q_Y i) % p = (m + 2) % p then 1 else 0) (2 * bpY.r i) := by
      dsimp [truncation, elementary]
      refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun u hu =>
        Finset.prod_congr rfl fun p hp => by rw [hmod_p p ((Finset.mem_powersetCard.mp hu).1 hp)])
    dsimp [fY]; rw [hS', ht1, ht2, ht3, ht4]
  have hfB_mod : ∀ j a, fB j a = fB j (a % Q_B j) := fun j a => by
    have hmod_p : ∀ p ∈ bpB.P j, (a % Q_B j) % p = a % p := fun p hp =>
      Nat.mod_mod_of_dvd a (Finset.dvd_prod_of_mem id hp)
    have ht3 : truncation (bpB.P j) (fun p => if a % p = m % p then 1 else 0) (2 * bpB.r j) =
        truncation (bpB.P j) (fun p => if (a % Q_B j) % p = m % p then 1 else 0) (2 * bpB.r j) := by
      dsimp [truncation, elementary]
      refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun u hu =>
        Finset.prod_congr rfl fun p hp => by rw [hmod_p p ((Finset.mem_powersetCard.mp hu).1 hp)])
    have ht4 : truncation (bpB.P j) (fun p => if a % p = (m + 2) % p then 1 else 0) (2 * bpB.r j) =
        truncation (bpB.P j) (fun p => if (a % Q_B j) % p = (m + 2) % p then 1 else 0) (2 * bpB.r j) := by
      dsimp [truncation, elementary]
      refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun u hu =>
        Finset.prod_congr rfl fun p hp => by rw [hmod_p p ((Finset.mem_powersetCard.mp hu).1 hp)])
    dsimp [fB]; rw [ht3, ht4]
  have hQ_all_avg : (Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
        (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box bpY.P (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) =
      (∏ i : bpY.ι, (Q_Y i : ℝ)⁻¹ * ∑ r ∈ Finset.range (Q_Y i), fY i r) *
      (∏ j : bpB.ι, (Q_B j : ℝ)⁻¹ * ∑ r ∈ Finset.range (Q_B j), fB j r) := by
    have hsplit_a : ∀ a,
        (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box bpY.P (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) =
        (∏ i : bpY.ι, fY i a) * (∏ j : bpB.ι, fB j a) := fun a => by
      rw [hS_split a]
      dsimp [FareyBrun.box, fY, fB]
      rw [mul_assoc _ (∏ j, truncation (bpB.P j) _ _) (∏ j, truncation (bpB.P j) _ _)]
      simp_rw [← Finset.prod_mul_distrib]
    simp_rw [hsplit_a]
    have hcopY : ((Finset.univ : Finset bpY.ι) : Set bpY.ι).Pairwise (fun i₁ i₂ => Nat.Coprime (Q_Y i₁) (Q_Y i₂)) :=
      fun i₁ _ i₂ _ hij => Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => by
        have hpP := (bpY.hprime i₁ p hp).1; have hqP := (bpY.hprime i₂ q hq).1
        have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (bpY.hdisj hij) hp (heq ▸ hq)
        exact hpP.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp hd)
    have hcopB : ((Finset.univ : Finset bpB.ι) : Set bpB.ι).Pairwise (fun j₁ j₂ => Nat.Coprime (Q_B j₁) (Q_B j₂)) :=
      fun j₁ _ j₂ _ hij => Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => by
        have hpP := (bpB.hprime j₁ p hp).1; have hqP := (bpB.hprime j₂ q hq).1
        have hne : p ≠ q := fun heq => Finset.disjoint_left.mp (bpB.hdisj hij) hp (heq ▸ hq)
        exact hpP.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp hd)
    have hprodY_mod : ∀ a, (∏ i : bpY.ι, fY i a) = ∏ i : bpY.ι, fY i (a % Q_Y_all) := fun a =>
      Finset.prod_congr rfl fun i _ => by
        rw [hfY_mod i a, hfY_mod i (a % Q_Y_all),
          Nat.mod_mod_of_dvd a (Finset.dvd_prod_of_mem Q_Y (Finset.mem_univ i))]
    have hprodB_mod : ∀ a, (∏ j : bpB.ι, fB j a) = ∏ j : bpB.ι, fB j (a % Q_B_all) := fun a =>
      Finset.prod_congr rfl fun j _ => by
        rw [hfB_mod j a, hfB_mod j (a % Q_B_all),
          Nat.mod_mod_of_dvd a (Finset.dvd_prod_of_mem Q_B (Finset.mem_univ j))]
    dsimp [Q_all]
    rw [sum_range_mul_fun_of_coprime Q_Y_all Q_B_all hQY_all_pos hQB_all_pos hcop_YB
      (fun a => ∏ i, fY i a) (fun a => ∏ j, fB j a) hprodY_mod hprodB_mod]
    rw [sum_range_prod_of_pairwise_coprime Finset.univ Q_Y (fun i _ => hQY_pos i) hcopY fY (fun i _ => hfY_mod i)]
    rw [sum_range_prod_of_pairwise_coprime Finset.univ Q_B (fun j _ => hQB_pos j) hcopB fB (fun j _ => hfB_mod j)]
    have hinvY : (Q_Y_all : ℝ)⁻¹ = ∏ i : bpY.ι, (Q_Y i : ℝ)⁻¹ := by
      dsimp [Q_Y_all]; push_cast; rw [Finset.prod_inv_distrib]
    have hinvB : (Q_B_all : ℝ)⁻¹ = ∏ j : bpB.ι, (Q_B j : ℝ)⁻¹ := by
      dsimp [Q_B_all]; push_cast; rw [Finset.prod_inv_distrib]
    rw [Nat.cast_mul, mul_inv, hinvY, hinvB]
    rw [show ((∏ i : bpY.ι, (Q_Y i : ℝ)⁻¹) * (∏ j : bpB.ι, (Q_B j : ℝ)⁻¹)) *
        ((∏ i : bpY.ι, ∑ r ∈ Finset.range (Q_Y i), fY i r) *
         (∏ j : bpB.ι, ∑ r ∈ Finset.range (Q_B j), fB j r)) =
        ((∏ i : bpY.ι, (Q_Y i : ℝ)⁻¹) * ∏ i : bpY.ι, ∑ r ∈ Finset.range (Q_Y i), fY i r) *
        ((∏ j : bpB.ι, (Q_B j : ℝ)⁻¹) * ∏ j : bpB.ι, ∑ r ∈ Finset.range (Q_B j), fB j r) by ring]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact hQ_all_avg

private lemma global_crt_blkY_main
    (P S P_W : Finset ℕ) (m : ℕ) (hSW : S ⊆ P_W)
    (hPr : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) :
    (∏ p ∈ P, (1 - (1 : ℝ) / p))⁻¹ ^ 4 *
      ((∏ p ∈ S ∩ P, (1 : ℝ) / p) *
       ((∏ p ∈ (P ∩ P_W) \ S, (1 - (if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3) / (p : ℝ))) *
        (∏ p ∈ P \ P_W, (1 - (if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4) / (p : ℝ))))) ≤
      (∏ p ∈ S ∩ P, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      (∏ p ∈ (P ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
      (∏ p ∈ P, singSeries5_factor m p) := by
  have h1p_pos : ∀ p ∈ P, (0 : ℝ) < 1 - (1 : ℝ) / p := fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p hp).2
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hP_split : ∀ g : ℕ → ℝ, ∏ p ∈ P, g p =
      (∏ p ∈ S ∩ P, g p) * (∏ p ∈ (P ∩ P_W) \ S, g p) * (∏ p ∈ P \ P_W, g p) := fun g => by
    rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ P_W)]
    have hf1 : P.filter (fun p => p ∈ P_W) = P ∩ P_W := by ext p; simp [Finset.mem_filter]
    have hf2 : P.filter (fun p => p ∉ P_W) = P \ P_W := by ext p; simp [Finset.mem_filter, Finset.mem_sdiff]
    have hf3 : (P ∩ P_W).filter (fun p => p ∈ S) = S ∩ P := by
      ext p; simp only [Finset.mem_filter, Finset.mem_inter]; exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hSW h.1⟩, h.1⟩⟩
    have hf4 : (P ∩ P_W).filter (fun p => p ∉ S) = (P ∩ P_W) \ S := by
      ext p; simp [Finset.mem_filter, Finset.mem_sdiff]
    rw [hf1, hf2, ← Finset.prod_filter_mul_prod_filter_not (P ∩ P_W) (fun p => p ∈ S), hf3, hf4]
  rw [inv_pow, ← Finset.prod_pow, hP_split (fun p => (1 - (1 : ℝ) / p) ^ 4),
    mul_inv, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
  have hlhs : ((∏ p ∈ S ∩ P, ((1 - (1 : ℝ) / p) ^ 4)⁻¹) *
        (∏ p ∈ (P ∩ P_W) \ S, ((1 - (1 : ℝ) / p) ^ 4)⁻¹)) *
        (∏ p ∈ P \ P_W, ((1 - (1 : ℝ) / p) ^ 4)⁻¹) *
        ((∏ p ∈ S ∩ P, (1 : ℝ) / p) *
         ((∏ p ∈ (P ∩ P_W) \ S, (1 - (if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3) / (p : ℝ))) *
          (∏ p ∈ P \ P_W, (1 - (if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4) / (p : ℝ))))) =
      (∏ p ∈ S ∩ P, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      ((∏ p ∈ (P ∩ P_W) \ S,
          ((1 - (if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3) / (p : ℝ)) / (1 - (1 : ℝ) / p) ^ 3 * (1 - (1 : ℝ) / p)⁻¹)) *
       (∏ p ∈ P \ P_W,
          ((1 - (if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4) / (p : ℝ)) / (1 - (1 : ℝ) / p) ^ 4))) := by
    have hre0 : ∀ a b c d e f : ℝ, ((a * b) * c) * (d * (e * f)) = (a * d) * ((b * e) * (c * f)) :=
      fun _ _ _ _ _ _ => by ring
    rw [hre0, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun p _ => by rw [← inv_pow, ← div_eq_mul_one_div]
    · congr 1 <;> refine Finset.prod_congr rfl fun p hp => by
        have hp_in : p ∈ P := by
          first | exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1 | exact (Finset.mem_sdiff.mp hp).1
        have hnz := (h1p_pos p hp_in).ne'
        field_simp [hnz]
  rw [hlhs, hP_split (singSeries5_factor m)]
  have hs_le : ∏ p ∈ S ∩ P, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) ≤
      (∏ p ∈ S ∩ P, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ S ∩ P, singSeries5_factor m p) :=
    le_mul_of_one_le_right (Finset.prod_nonneg fun p hp =>
      div_nonneg (pow_nonneg (inv_nonneg.mpr (h1p_pos p (Finset.mem_inter.mp hp).2).le) 4) (Nat.cast_nonneg _))
      (Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl fun p hp =>
        one_le_singSeries5_factor (hPr p (Finset.mem_inter.mp hp).2).2)
  have hk3_le : ∏ p ∈ (P ∩ P_W) \ S,
        ((1 - (if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3) / (p : ℝ)) / (1 - (1 : ℝ) / p) ^ 3 * (1 - (1 : ℝ) / p)⁻¹) ≤
      (∏ p ∈ (P ∩ P_W) \ S, singSeries5_factor m p) * (∏ p ∈ (P ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine prod_le_prod_nn ((P ∩ P_W) \ S) _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp_in : p ∈ P := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p hp_in).2
      refine mul_nonneg (div_nonneg ?_ (pow_nonneg (h1p_pos p hp_in).le 3)) (inv_nonneg.mpr (h1p_pos p hp_in).le)
      split_ifs <;> rw [sub_nonneg, div_le_one (by linarith)] <;> linarith
    · have hp_in : p ∈ P := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1
      exact mul_le_mul_of_nonneg_right (four_slot_k3_div_le p m (hPr p hp_in).2)
        (inv_nonneg.mpr (h1p_pos p hp_in).le)
  have hk4_le : ∏ p ∈ P \ P_W,
        ((1 - (if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4) / (p : ℝ)) / (1 - (1 : ℝ) / p) ^ 4) ≤
      ∏ p ∈ P \ P_W, singSeries5_factor m p := by
    refine prod_le_prod_nn (P \ P_W) _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp_in : p ∈ P := (Finset.mem_sdiff.mp hp).1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p hp_in).2
      refine div_nonneg ?_ (pow_nonneg (h1p_pos p hp_in).le 4)
      split_ifs <;> rw [sub_nonneg, div_le_one (by linarith)] <;> linarith
    · exact four_slot_k4_div_le p m (hPr p (Finset.mem_sdiff.mp hp).1).2
  have h1_nn : 0 ≤ ∏ p ∈ (P ∩ P_W) \ S,
      ((1 - (if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3) / (p : ℝ)) / (1 - (1 : ℝ) / p) ^ 3 * (1 - (1 : ℝ) / p)⁻¹) :=
    Finset.prod_nonneg fun p hp => by
      have hp_in : p ∈ P := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p hp_in).2
      refine mul_nonneg (div_nonneg ?_ (pow_nonneg (h1p_pos p hp_in).le 3)) (inv_nonneg.mpr (h1p_pos p hp_in).le)
      split_ifs <;> rw [sub_nonneg, div_le_one (by linarith)] <;> linarith
  have h2_nn : 0 ≤ ∏ p ∈ P \ P_W,
      ((1 - (if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4) / (p : ℝ)) / (1 - (1 : ℝ) / p) ^ 4) :=
    Finset.prod_nonneg fun p hp => by
      have hp_in : p ∈ P := (Finset.mem_sdiff.mp hp).1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr p hp_in).2
      refine div_nonneg ?_ (pow_nonneg (h1p_pos p hp_in).le 4)
      split_ifs <;> rw [sub_nonneg, div_le_one (by linarith)] <;> linarith
  have h3_nn : 0 ≤ (∏ p ∈ (P ∩ P_W) \ S, singSeries5_factor m p) * (∏ p ∈ (P ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) :=
    mul_nonneg
      (Finset.prod_nonneg fun p hp => by
        linarith [one_le_singSeries5_factor (m := m) (hPr p (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1).2])
      (Finset.prod_nonneg fun p hp =>
        inv_nonneg.mpr (h1p_pos p (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1).le)
  have h4_nn : 0 ≤ ∏ p ∈ S ∩ P, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) :=
    Finset.prod_nonneg fun p hp =>
      div_nonneg (pow_nonneg (inv_nonneg.mpr (h1p_pos p (Finset.mem_inter.mp hp).2).le) 4) (Nat.cast_nonneg _)
  have h5_nn : 0 ≤ ∏ p ∈ S ∩ P, singSeries5_factor m p :=
    Finset.prod_nonneg fun p hp => by linarith [one_le_singSeries5_factor (m := m) (hPr p (Finset.mem_inter.mp hp).2).2]
  have hres := mul_le_mul hs_le (mul_le_mul hk3_le hk4_le h2_nn h3_nn) (mul_nonneg h1_nn h2_nn) (mul_nonneg h4_nn h5_nn)
  refine hres.trans_eq ?_
  have hre : ∀ a b c d e : ℝ, (a * b) * ((c * d) * e) = a * d * (b * c * e) := fun _ _ _ _ _ => by ring
  exact hre _ _ _ _ _

private lemma global_crt_blkY_le {Y : ℕ} (bpY : ChenBrunPart 5 Y)
    (hSumY : ∀ i, ∑ p ∈ bpY.P i, (1 : ℝ) / p ≤ 1 / 2)
    (m : ℕ) (S P_W : Finset ℕ) (hSW : S ⊆ P_W)
    (hSm : ∀ p ∈ S, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4) (i : bpY.ι) :
    0 ≤ crtBlkY bpY S P_W m i ∧
    crtBlkY bpY S P_W m i ≤
      (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p) ^ 4) *
      (∏ p ∈ S ∩ bpY.P i, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      (∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
      (∏ p ∈ bpY.P i, singSeries5_factor m p) *
      (1 + 16 * if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then 0
        else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ)) := by
  classical
  set Q_Y : ℕ := ∏ p ∈ bpY.P i, p
  have hQY_pos : 0 < Q_Y := Finset.prod_pos fun p hp => (bpY.hprime i p hp).1.pos
  have hnn : 0 ≤ crtBlkY bpY S P_W m i := by
    dsimp [crtBlkY]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun r _ => ?_)
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
    · split_ifs <;> norm_num
    · exact truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
    · exact truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
    · exact truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
    · exact truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
  refine ⟨hnn, ?_⟩
  have hPr_i : ∀ p ∈ bpY.P i, Nat.Prime p ∧ 5 ≤ p := fun p hp =>
    ⟨(bpY.hprime i p hp).1, (bpY.hprime i p hp).2.2.2⟩
  have hSm_i : ∀ p ∈ S ∩ bpY.P i, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4 := fun p hp =>
    hSm p (Finset.mem_inter.mp hp).1
  have h4 := four_slot_block_error_bound (bpY.P i) (S ∩ bpY.P i) (P_W ∩ bpY.P i) (bpY.r i) m
    hPr_i Finset.inter_subset_right (fun p hp => Finset.mem_inter.mpr ⟨hSW (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2⟩) hSm_i (hSumY i)
  dsimp at h4
  have hPW_eq1 : bpY.P i \ (P_W ∩ bpY.P i) = bpY.P i \ P_W := by
    ext p; simp [Finset.mem_sdiff]
  have hPW_eq2 : (bpY.P i ∩ (P_W ∩ bpY.P i)) \ (S ∩ bpY.P i) = (bpY.P i ∩ P_W) \ S := by
    ext p; simp [Finset.mem_sdiff]; tauto
  have hfY_eq : crtBlkY bpY S P_W m i ≤
      (∏ p ∈ S ∩ bpY.P i, (1 : ℝ) / p) *
        ((∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3) / (p : ℝ))) *
         (∏ p ∈ bpY.P i \ P_W, (1 - (if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4) / (p : ℝ))) +
         if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then 0
           else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ)) := by
    dsimp [crtBlkY]; rw [← hPW_eq1, ← hPW_eq2]; exact h4
  have h1p_pos : ∀ p ∈ bpY.P i, (0 : ℝ) < 1 - (1 : ℝ) / p := fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr_i p hp).2
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hinv_le16 : (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p))⁻¹ ^ 4 ≤ 16 := by
    have h2 := blk_inv_one_sub_pow_le (bpY.P i) bpY.K₀ bpY.hK₀ hPr_i
      ((bpY.hr_small_or_gt i).imp (fun h => h.1) id) (hSumY i)
    calc (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p))⁻¹ ^ 4 ≤ 2 ^ 4 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Finset.prod_nonneg fun p hp => (h1p_pos p hp).le)) h2 4
      _ = 16 := by norm_num
  have hprod_pos : 0 < ∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p) ^ 4 :=
    Finset.prod_pos fun p hp => pow_pos (h1p_pos p hp) 4
  set C_main := (∏ p ∈ S ∩ bpY.P i, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
    (∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
    (∏ p ∈ bpY.P i, singSeries5_factor m p)
  have hge1_W : 1 ≤ ∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹ :=
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl fun p hp => by
      have hp_in : p ∈ bpY.P i := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1
      rw [← one_div, one_le_div (h1p_pos p hp_in)]
      have : (0 : ℝ) ≤ 1 / p := by positivity
      linarith
  have hge1_S : 1 ≤ ∏ p ∈ bpY.P i, singSeries5_factor m p :=
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl fun p hp =>
      one_le_singSeries5_factor (hPr_i p hp).2
  have hge_main : ∏ p ∈ S ∩ bpY.P i, (1 : ℝ) / p ≤ C_main := by
    have hS_bd : ∏ p ∈ S ∩ bpY.P i, (1 : ℝ) / p ≤ ∏ p ∈ S ∩ bpY.P i, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) := by
      refine prod_le_prod_nn (S ∩ bpY.P i) (fun p => (1 : ℝ) / p) (fun p => (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ))
        (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)) fun p hp => ?_
      have h1_inv : 1 ≤ (1 - (1 : ℝ) / p)⁻¹ ^ 4 := by
        have hp_in : p ∈ bpY.P i := (Finset.mem_inter.mp hp).2
        exact one_le_pow₀ (by rw [← one_div, one_le_div (h1p_pos p hp_in)]; exact sub_le_self _ (by positivity))
      calc (1 : ℝ) / p = 1 * ((1 : ℝ) / p) := (one_mul _).symm
        _ ≤ (1 - (1 : ℝ) / p)⁻¹ ^ 4 * ((1 : ℝ) / p) :=
            mul_le_mul_of_nonneg_right h1_inv (div_nonneg zero_le_one (Nat.cast_nonneg _))
        _ = (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) := (div_eq_mul_one_div _ _).symm
    calc ∏ p ∈ S ∩ bpY.P i, (1 : ℝ) / p
        ≤ ∏ p ∈ S ∩ bpY.P i, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) := hS_bd
      _ ≤ C_main := by
          dsimp [C_main]
          rw [mul_assoc]
          exact le_mul_of_one_le_right (Finset.prod_nonneg fun p hp =>
            div_nonneg (pow_nonneg (inv_nonneg.mpr (h1p_pos p (Finset.mem_inter.mp hp).2).le) 4) (Nat.cast_nonneg _))
            (by nlinarith)
  have hmain_part : (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p))⁻¹ ^ 4 *
      ((∏ p ∈ S ∩ bpY.P i, (1 : ℝ) / p) *
       ((∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3) / (p : ℝ))) *
        (∏ p ∈ bpY.P i \ P_W, (1 - (if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4) / (p : ℝ))))) ≤ C_main :=
    global_crt_blkY_main (bpY.P i) S P_W m hSW hPr_i
  set err_i := if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then (0 : ℝ)
    else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ)
  have herr_nn : 0 ≤ err_i := by dsimp [err_i]; split_ifs <;> positivity
  have hmul_inv : (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p))⁻¹ ^ 4 * crtBlkY bpY S P_W m i ≤
      C_main * (1 + 16 * err_i) := by
    have h1 := mul_le_mul_of_nonneg_left hfY_eq (pow_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun p hp => (h1p_pos p hp).le)) 4)
    rw [mul_add, mul_add] at h1
    have herr_bd : (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p))⁻¹ ^ 4 * ((∏ p ∈ S ∩ bpY.P i, (1 : ℝ) / p) * err_i) ≤
        C_main * (16 * err_i) := by
      calc (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p))⁻¹ ^ 4 * ((∏ p ∈ S ∩ bpY.P i, (1 : ℝ) / p) * err_i)
          ≤ 16 * (C_main * err_i) :=
            mul_le_mul hinv_le16 (mul_le_mul_of_nonneg_right hge_main herr_nn) (by positivity) (by norm_num)
        _ = C_main * (16 * err_i) := by ring
    linarith [hmain_part, herr_bd]
  have hrecov : crtBlkY bpY S P_W m i =
      (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p) ^ 4) *
        ((∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p))⁻¹ ^ 4 * crtBlkY bpY S P_W m i) := by
    rw [inv_pow, ← Finset.prod_pow, ← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]
  rw [hrecov]
  calc (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p) ^ 4) *
        ((∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p))⁻¹ ^ 4 * crtBlkY bpY S P_W m i)
      ≤ (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p) ^ 4) * (C_main * (1 + 16 * err_i)) :=
        mul_le_mul_of_nonneg_left hmul_inv hprod_pos.le
    _ = _ := by dsimp [C_main, err_i]; ring

private lemma global_crt_blkB_le {Y Z1 : ℕ} (bpB : ChenBrunPart Y Z1)
    (hSumB : ∀ j, ∑ p ∈ bpB.P j, (1 : ℝ) / p ≤ 1 / 2) (m : ℕ) (j : bpB.ι) :
    0 ≤ crtBlkB bpB m j ∧
    crtBlkB bpB m j ≤
      (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p) ^ 2) *
      (1 + 4 * if (bpB.P j).card ≤ 1 ∧ 6 ≤ bpB.r j then 0
        else 120 * (2 : ℝ) ^ (2 * bpB.r j + 1) / (((2 * bpB.r j + 1).factorial : ℕ) : ℝ)) := by
  have hnn : 0 ≤ crtBlkB bpB m j := by
    dsimp [crtBlkB]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun r _ => ?_)
    exact mul_nonneg
      (truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _)
      (truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _)
  refine ⟨hnn, ?_⟩
  have hPr_j : ∀ p ∈ bpB.P j, Nat.Prime p ∧ 5 ≤ p := fun p hp =>
    ⟨(bpB.hprime j p hp).1, (bpB.hprime j p hp).2.2.2⟩
  have h2 := two_slot_block_error_bound (bpB.P j) (bpB.r j) m hPr_j (hSumB j)
  dsimp at h2
  have h1p_pos : ∀ p ∈ bpB.P j, (0 : ℝ) < 1 - (1 : ℝ) / p := fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr_j p hp).2
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hinv_le4 : (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 ≤ 4 := by
    have h2' := blk_inv_one_sub_pow_le (bpB.P j) bpB.K₀ bpB.hK₀ hPr_j
      ((bpB.hr_small_or_gt j).imp (fun h => h.1) id) (hSumB j)
    calc (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 ≤ 2 ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Finset.prod_nonneg fun p hp => (h1p_pos p hp).le)) h2' 2
      _ = 4 := by norm_num
  have hprod_pos : 0 < ∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p) ^ 2 :=
    Finset.prod_pos fun p hp => pow_pos (h1p_pos p hp) 2
  have hmainB : (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 * ∏ p ∈ bpB.P j, (1 - (2 : ℝ) / p) ≤ 1 := by
    rw [inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine (prod_le_prod_nn _ _ (fun _ => (1 : ℝ)) (fun p hp => ?_) (fun p hp => ?_)).trans_eq Finset.prod_const_one
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPr_j p hp).2
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (h1p_pos p hp).le 2))
        (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
    · rw [inv_mul_eq_div]; exact two_slot_div_le p (hPr_j p hp).2
  set err_j := if (bpB.P j).card ≤ 1 ∧ 6 ≤ bpB.r j then (0 : ℝ)
    else 120 * (2 : ℝ) ^ (2 * bpB.r j + 1) / (((2 * bpB.r j + 1).factorial : ℕ) : ℝ)
  have hmul_inv : (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 * crtBlkB bpB m j ≤ 1 + 4 * err_j := by
    have h1 : (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 * crtBlkB bpB m j ≤
        (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 * (∏ p ∈ bpB.P j, (1 - (2 : ℝ) / p)) +
        (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 * err_j :=
      (mul_le_mul_of_nonneg_left h2
        (pow_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun p hp => (h1p_pos p hp).le)) 2)).trans_eq
        (mul_add _ _ _)
    have herr : (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 * err_j ≤ 4 * err_j :=
      mul_le_mul_of_nonneg_right hinv_le4 (by dsimp [err_j]; split_ifs <;> positivity)
    linarith
  have hrecov : crtBlkB bpB m j =
      (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p) ^ 2) *
        ((∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p))⁻¹ ^ 2 * crtBlkB bpB m j) := by
    rw [inv_pow, ← Finset.prod_pow, ← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]
  rw [hrecov]
  exact mul_le_mul_of_nonneg_left hmul_inv hprod_pos.le

private lemma global_crt_block_avg_bound {Y Z1 : ℕ}
    (bpY : ChenBrunPart 5 Y) (bpB : ChenBrunPart Y Z1)
    (hY5 : 5 ≤ Y) (hSumY : ∀ i, ∑ p ∈ bpY.P i, (1 : ℝ) / p ≤ 1 / 2)
    (hSumB : ∀ j, ∑ p ∈ bpB.P j, (1 : ℝ) / p ≤ 1 / 2)
    (herrY_bd : ∏ i : bpY.ι, (1 + 16 * (if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then 0
      else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ))) ≤ 1 + 1 / 10 ^ 10)
    (herrB_bd : ∏ j : bpB.ι, (1 + 4 * (if (bpB.P j).card ≤ 1 ∧ 6 ≤ bpB.r j then 0
      else 120 * (2 : ℝ) ^ (2 * bpB.r j + 1) / (((2 * bpB.r j + 1).factorial : ℕ) : ℝ))) ≤ 1 + 1 / 10 ^ 11)
    (m L U c₁ : ℕ) (hLU : L ≤ U) (hUm : U ≤ m) (hm_pos : 0 < m)
    (S P_W : Finset ℕ) (hS_sub : S ⊆ (Finset.Ico 5 Y).filter Nat.Prime)
    (hSW : S ⊆ P_W) (hSm : ∀ p ∈ S, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4) :
    ∑ a ∈ Finset.Ioc L U,
        (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a + 2 then (1 : ℝ) else 0) *
        brunU_part bpY a *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a + 2 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
        brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a) ≤
      ((U - L : ℕ) : ℝ) / 18 *
        (∏ p ∈ (Finset.Ico 5 Y).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 4) *
        (∏ p ∈ (Finset.Ico Y Z1).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 2) *
        (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
        (∏ p ∈ ((Finset.Ico 5 Y).filter Nat.Prime ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
        singSeries5 m * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) +
      (((choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
        ((choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) := by
  classical
  have h1 := global_crt_Ioc_to_Qall bpY bpB hY5 m L U c₁ hLU hUm S P_W hS_sub
  rw [global_crt_Qall_factor bpY bpB hY5 m S P_W hS_sub] at h1
  set P_Y := (Finset.Ico 5 Y).filter Nat.Prime
  set P_B := (Finset.Ico Y Z1).filter Nat.Prime
  have hPY_eq : Finset.univ.biUnion bpY.P = P_Y := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_Y, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpY.hprime i p hi).2.1, (bpY.hprime i p hi).2.2.1⟩, (bpY.hprime i p hi).1⟩,
      fun ⟨hico, hp⟩ => bpY.hcover p hico hp⟩
  have hPB_eq : Finset.univ.biUnion bpB.P = P_B := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_B, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpB.hprime j p hj).2.1, (bpB.hprime j p hj).2.2.1⟩, (bpB.hprime j p hj).1⟩,
      fun ⟨hico, hp⟩ => bpB.hcover p hico hp⟩
  have hprodY_bd :
      ∏ i : bpY.ι, crtBlkY bpY S P_W m i ≤
        ∏ i : bpY.ι,
          (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p) ^ 4) *
          (∏ p ∈ S ∩ bpY.P i, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
          (∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
          (∏ p ∈ bpY.P i, singSeries5_factor m p) *
          (1 + 16 * if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then 0
            else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ)) :=
    prod_le_prod_nn Finset.univ (crtBlkY bpY S P_W m) _
      (fun i _ => (global_crt_blkY_le bpY hSumY m S P_W hSW hSm i).1)
      (fun i _ => (global_crt_blkY_le bpY hSumY m S P_W hSW hSm i).2)
  have hprodB_bd :
      ∏ j : bpB.ι, crtBlkB bpB m j ≤
        ∏ j : bpB.ι,
          (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p) ^ 2) *
          (1 + 4 * if (bpB.P j).card ≤ 1 ∧ 6 ≤ bpB.r j then 0
            else 120 * (2 : ℝ) ^ (2 * bpB.r j + 1) / (((2 * bpB.r j + 1).factorial : ℕ) : ℝ)) :=
    prod_le_prod_nn Finset.univ (crtBlkB bpB m) _
      (fun j _ => (global_crt_blkB_le bpB hSumB m j).1)
      (fun j _ => (global_crt_blkB_le bpB hSumB m j).2)
  simp_rw [Finset.prod_mul_distrib] at hprodY_bd hprodB_bd
  have hbi_S : ∏ i : bpY.ι, ∏ p ∈ S ∩ bpY.P i, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) =
      ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) := by
    have hbi : Finset.univ.biUnion (fun i : bpY.ι => S ∩ bpY.P i) = S := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨fun ⟨_, hpS, _⟩ => hpS, fun hpS => ?_⟩
      have hpY : p ∈ P_Y := hS_sub hpS
      rw [← hPY_eq] at hpY
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hpY
      exact ⟨i, hpS, hi⟩
    have hdisj_S : ((Finset.univ : Finset bpY.ι) : Set bpY.ι).PairwiseDisjoint (fun i => S ∩ bpY.P i) :=
      fun i₁ _ i₂ _ hij => Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (bpY.hdisj hij))
    rw [← Finset.prod_biUnion hdisj_S, hbi]
  have hbi_W : ∏ i : bpY.ι, ∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹ =
      ∏ p ∈ (P_Y ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹ := by
    have hbi : Finset.univ.biUnion (fun i : bpY.ι => (bpY.P i ∩ P_W) \ S) = (P_Y ∩ P_W) \ S := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨i, ⟨hpP, hpW⟩, hpS⟩
        refine ⟨⟨?_, hpW⟩, hpS⟩
        rw [← hPY_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hpP⟩
      · rintro ⟨⟨hpY, hpW⟩, hpS⟩
        rw [← hPY_eq] at hpY
        obtain ⟨i, _, hpP⟩ := Finset.mem_biUnion.mp hpY
        exact ⟨i, ⟨hpP, hpW⟩, hpS⟩
    have hdisj_W : ((Finset.univ : Finset bpY.ι) : Set bpY.ι).PairwiseDisjoint (fun i => (bpY.P i ∩ P_W) \ S) :=
      fun i₁ _ i₂ _ hij => Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.inter_subset_left)
        (Finset.disjoint_of_subset_right (Finset.sdiff_subset.trans Finset.inter_subset_left) (bpY.hdisj hij))
    rw [← Finset.prod_biUnion hdisj_W, hbi]
  have hbi_Y : ∀ g : ℕ → ℝ, ∏ i : bpY.ι, ∏ p ∈ bpY.P i, g p = ∏ p ∈ P_Y, g p := fun g => by
    rw [← hPY_eq]; exact (Finset.prod_biUnion fun i₁ _ i₂ _ hij => bpY.hdisj hij).symm
  have hbi_B : ∀ g : ℕ → ℝ, ∏ j : bpB.ι, ∏ p ∈ bpB.P j, g p = ∏ p ∈ P_B, g p := fun g => by
    rw [← hPB_eq]; exact (Finset.prod_biUnion fun j₁ _ j₂ _ hij => bpB.hdisj hij).symm
  rw [hbi_S, hbi_W, hbi_Y, hbi_Y] at hprodY_bd
  rw [hbi_B] at hprodB_bd
  have hss_le : ∏ p ∈ P_Y, singSeries5_factor m p ≤ singSeries5 m :=
    prod_singSeries5_factor_le_singSeries5 m hm_pos P_Y fun p hp => by
      have hf := Finset.mem_filter.mp hp; exact ⟨hf.2, (Finset.mem_Ico.mp hf.1).1⟩
  have hPY_nn : 0 ≤ ∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4 := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) 4
  have hPB_nn : 0 ≤ ∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2 := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hY5.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) 2
  have hS_nn : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_sub hp)).1).1
    exact div_nonneg (pow_nonneg (inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)) 4) (by positivity)
  have hW_nn : 0 ≤ ∏ p ∈ (P_Y ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹ := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1).1).1
    exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
  have herr_nn : 0 ≤ (1 : ℝ) + 1 / 10 ^ 10 := by norm_num
  have hY_comb : (∏ i : bpY.ι, crtBlkY bpY S P_W m i) ≤
      (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) *
      (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      (∏ p ∈ (P_Y ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
      singSeries5 m * (1 + 1 / 10 ^ 10) :=
    hprodY_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hss_le (mul_nonneg (mul_nonneg hPY_nn hS_nn) hW_nn))
      herrY_bd (Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (mul_nonneg (by norm_num) (by split_ifs <;> positivity)))
      (mul_nonneg (mul_nonneg (mul_nonneg hPY_nn hS_nn) hW_nn) (by linarith [one_le_singSeries5 m])))
  have hB_comb : (∏ j : bpB.ι, crtBlkB bpB m j) ≤
      (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2) * (1 + 1 / 10 ^ 11) :=
    hprodB_bd.trans (mul_le_mul_of_nonneg_left herrB_bd hPB_nn)
  have hY_B : (∏ i : bpY.ι, crtBlkY bpY S P_W m i) * (∏ j : bpB.ι, crtBlkB bpB m j) ≤
      (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) * (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2) *
      (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      (∏ p ∈ (P_Y ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m *
      (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) := by
    have hmul := mul_le_mul hY_comb hB_comb (Finset.prod_nonneg fun j _ => (global_crt_blkB_le bpB hSumB m j).1)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hPY_nn hS_nn) hW_nn) (by linarith [one_le_singSeries5 m])) herr_nn)
    have hre : ∀ a b c d e f g : ℝ, (a * b * c * d * e) * (f * g) = a * f * b * c * d * e * g :=
      fun _ _ _ _ _ _ _ => by ring
    exact hmul.trans_eq (hre _ _ _ _ _ _ _)
  have hfinal := mul_le_mul_of_nonneg_left hY_B (div_nonneg (Nat.cast_nonneg (U - L)) (by norm_num : (0 : ℝ) ≤ 18))
  have hassoc : ∀ k a b c d s e1 e2 : ℝ, k * (a * b * c * d * s * e1 * e2) =
      k * a * b * c * d * s * e1 * e2 := fun _ _ _ _ _ _ _ _ => by ring
  exact h1.trans (add_le_add (hfinal.trans_eq (hassoc _ _ _ _ _ _ _ _)) le_rfl)

private def crtSwapMod (Q a : ℕ) : ℕ :=
  if a ≤ Q - 2 then Q - 2 - a else Q - 1

private lemma crtSwapMod_lt {Q a : ℕ} (hQ : 2 ≤ Q) (ha : a < Q) : crtSwapMod Q a < Q := by
  dsimp [crtSwapMod]; split_ifs <;> omega

private lemma crtSwapMod_invol {Q a : ℕ} (hQ : 2 ≤ Q) (ha : a < Q) :
    crtSwapMod Q (crtSwapMod Q a) = a := by
  dsimp [crtSwapMod]; split_ifs <;> omega

private lemma crtSwapMod_add_two_dvd {Q a : ℕ} (hQ : 2 ≤ Q) (ha : a < Q) :
    Q ∣ a + crtSwapMod Q a + 2 := by
  dsimp [crtSwapMod]; split_ifs
  · exact ⟨1, by omega⟩
  · exact ⟨2, by omega⟩

private lemma crtSwapMod_congr {p Q a a' m m'' : ℕ} (hp : 5 ≤ p) (hpQ : p ∣ Q)
    (ha : Q ∣ a + a' + 2) (hm : Q ∣ m + m'' + 4) :
    ((a' + 2) % p = 0 ↔ a % p = 0) ∧
    (a' % p = 0 ↔ (a + 2) % p = 0) ∧
    (a' % p = m'' % p ↔ a % p = (m + 2) % p) ∧
    (a' % p = (m'' + 2) % p ↔ a % p = m % p) ∧
    singSeries5_factor m'' p = singSeries5_factor m p := by
  have hpa : p ∣ a + a' + 2 := hpQ.trans ha
  have hpm : p ∣ m + m'' + 4 := hpQ.trans hm
  have h1 : (a' + 2) % p = 0 ↔ a % p = 0 := by
    simp only [← Nat.dvd_iff_mod_eq_zero]
    rw [show a + a' + 2 = a + (a' + 2) by ring] at hpa
    exact ⟨fun h => (Nat.dvd_add_left h).mp hpa, fun h => (Nat.dvd_add_right h).mp hpa⟩
  have h2 : a' % p = 0 ↔ (a + 2) % p = 0 := by
    simp only [← Nat.dvd_iff_mod_eq_zero]
    rw [show a + a' + 2 = (a + 2) + a' by ring] at hpa
    exact ⟨fun h => (Nat.dvd_add_left h).mp hpa, fun h => (Nat.dvd_add_right h).mp hpa⟩
  have ha_mod : a + a' + 2 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpa
  have hm_mod : m + m'' + 4 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
  have h3 : a' % p = m'' % p ↔ a % p = (m + 2) % p := by
    change a' ≡ m'' [MOD p] ↔ a ≡ m + 2 [MOD p]
    constructor
    · intro h
      have hsum : a + 2 + a' ≡ m + 4 + a' [MOD p] := by
        calc a + 2 + a' = a + a' + 2 := by ring
          _ ≡ 0 [MOD p] := ha_mod
          _ ≡ m + m'' + 4 [MOD p] := hm_mod.symm
          _ = m + 4 + m'' := by ring
          _ ≡ m + 4 + a' [MOD p] := h.symm.add_left (m + 4)
      have hc : a + 2 ≡ (m + 2) + 2 [MOD p] := hsum.add_right_cancel' a'
      exact Nat.ModEq.add_right_cancel' 2 hc
    · intro h
      have hsum : a + 2 + a' ≡ a + 2 + m'' [MOD p] := by
        calc a + 2 + a' = a + a' + 2 := by ring
          _ ≡ 0 [MOD p] := ha_mod
          _ ≡ m + m'' + 4 [MOD p] := hm_mod.symm
          _ = (m + 2) + 2 + m'' := by ring
          _ ≡ a + 2 + m'' [MOD p] := (h.symm.add_right 2).add_right m''
      exact Nat.ModEq.add_left_cancel' (a + 2) hsum
  have h4 : a' % p = (m'' + 2) % p ↔ a % p = m % p := by
    change a' ≡ m'' + 2 [MOD p] ↔ a ≡ m [MOD p]
    constructor
    · intro h
      have hsum : a + 2 + a' ≡ m + 2 + a' [MOD p] := by
        calc a + 2 + a' = a + a' + 2 := by ring
          _ ≡ 0 [MOD p] := ha_mod
          _ ≡ m + m'' + 4 [MOD p] := hm_mod.symm
          _ = m + 2 + (m'' + 2) := by ring
          _ ≡ m + 2 + a' [MOD p] := h.symm.add_left (m + 2)
      have hc := hsum.add_right_cancel' a'
      exact Nat.ModEq.add_right_cancel' 2 hc
    · intro h
      have hsum : a + 2 + a' ≡ a + 2 + (m'' + 2) [MOD p] := by
        calc a + 2 + a' = a + a' + 2 := by ring
          _ ≡ 0 [MOD p] := ha_mod
          _ ≡ m + m'' + 4 [MOD p] := hm_mod.symm
          _ = m + 2 + (m'' + 2) := by ring
          _ ≡ a + 2 + (m'' + 2) [MOD p] := (h.symm.add_right 2).add_right (m'' + 2)
      exact Nat.ModEq.add_left_cancel' (a + 2) hsum
  have hd2 : p ∣ m'' + 2 ↔ p ∣ m + 2 := by
    rw [show m + m'' + 4 = (m + 2) + (m'' + 2) by ring] at hpm
    exact ⟨fun h => (Nat.dvd_add_left h).mp hpm, fun h => (Nat.dvd_add_right h).mp hpm⟩
  have hd0 : p ∣ m'' ↔ p ∣ m + 4 := by
    rw [show m + m'' + 4 = (m + 4) + m'' by ring] at hpm
    exact ⟨fun h => (Nat.dvd_add_left h).mp hpm, fun h => (Nat.dvd_add_right h).mp hpm⟩
  have hd4 : p ∣ m'' + 4 ↔ p ∣ m := by
    rw [show m + m'' + 4 = m + (m'' + 4) by ring] at hpm
    exact ⟨fun h => (Nat.dvd_add_left h).mp hpm, fun h => (Nat.dvd_add_right h).mp hpm⟩
  have hss : singSeries5_factor m'' p = singSeries5_factor m p := by
    dsimp [singSeries5_factor]
    simp only [hd0, hd2, hd4]
    have h04 : (p ∣ m + 4 ∨ p ∣ m + 2 ∨ p ∣ m) ↔ (p ∣ m ∨ p ∣ m + 2 ∨ p ∣ m + 4) :=
      ⟨fun | Or.inl h => Or.inr (Or.inr h) | Or.inr (Or.inl h) => Or.inr (Or.inl h) | Or.inr (Or.inr h) => Or.inl h,
       fun | Or.inl h => Or.inr (Or.inr h) | Or.inr (Or.inl h) => Or.inr (Or.inl h) | Or.inr (Or.inr h) => Or.inl h⟩
    simp only [h04]
  exact ⟨h1, h2, h3, h4, hss⟩

private lemma box_congr_pred {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (A B : ℕ → Prop)
    [DecidablePred A] [DecidablePred B]
    (hAB : ∀ i, ∀ p ∈ P i, A p ↔ B p) :
    FareyBrun.box P (fun p => if A p then (1 : ℝ) else 0) r =
      FareyBrun.box P (fun p => if B p then (1 : ℝ) else 0) r := by
  dsimp [FareyBrun.box, truncation, elementary]
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun u hu =>
    Finset.prod_congr rfl fun p hp => by simp only [hAB i p ((Finset.mem_powersetCard.mp hu).1 hp)])

private lemma global_crt_Qall_swap {Y Z1 : ℕ}
    (bpY : ChenBrunPart 5 Y) (bpB : ChenBrunPart Y Z1) (hY5 : 5 ≤ Y) (m : ℕ)
    (S P_W : Finset ℕ) (hS_sub : S ⊆ (Finset.Ico 5 Y).filter Nat.Prime) :
    let P_Y := (Finset.Ico 5 Y).filter Nat.Prime
    let P_B := (Finset.Ico Y Z1).filter Nat.Prime
    let Q_all := ∏ p ∈ P_Y ∪ P_B, p
    let m'' := ((m + 4) / Q_all + 2) * Q_all - (m + 4)
    0 < m'' ∧
    Q_all ∣ m + m'' + 4 ∧
    (∀ p ∈ P_Y ∪ P_B, singSeries5_factor m'' p = singSeries5_factor m p) ∧
    (∀ p ∈ P_Y ∪ P_B, (¬ p ∣ m'' + 2 ∧ ¬ p ∣ m'' + 4) ↔ (¬ p ∣ m ∧ ¬ p ∣ m + 2)) ∧
    (((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
        (if ∀ p ∈ S, a % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)) =
      (Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
        (if ∀ p ∈ S, (a + 2) % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box bpY.P (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if a % p = m'' % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m'' + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m'' % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m'' + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)) := by
  classical
  intro P_Y P_B Q_all m''
  have hPall_Pr : ∀ p ∈ P_Y ∪ P_B, Nat.Prime p ∧ 5 ≤ p := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · have hf := Finset.mem_filter.mp h; exact ⟨hf.2, (Finset.mem_Ico.mp hf.1).1⟩
    · have hf := Finset.mem_filter.mp h; exact ⟨hf.2, hY5.trans (Finset.mem_Ico.mp hf.1).1⟩
  have hQ_pos : 0 < Q_all := Finset.prod_pos fun p hp => (hPall_Pr p hp).1.pos
  have hdiv_lt : m + 4 < ((m + 4) / Q_all + 1) * Q_all := by
    have := Nat.div_add_mod (m + 4) Q_all
    have := Nat.mod_lt (m + 4) hQ_pos
    nlinarith
  have hm''_pos : 0 < m'' := by
    dsimp [m'']
    have : ((m + 4) / Q_all + 1) * Q_all + Q_all = ((m + 4) / Q_all + 2) * Q_all := by ring
    omega
  have hQm_dvd : Q_all ∣ m + m'' + 4 := by
    refine ⟨(m + 4) / Q_all + 2, ?_⟩
    set k := ((m + 4) / Q_all + 2) * Q_all
    have hle : m + 4 ≤ k := by dsimp [k]; nlinarith
    calc m + m'' + 4 = m + (k - (m + 4)) + 4 := rfl
      _ = k := by omega
      _ = Q_all * ((m + 4) / Q_all + 2) := mul_comm _ _
  have hss_eq : ∀ p ∈ P_Y ∪ P_B, singSeries5_factor m'' p = singSeries5_factor m p := fun p hp => by
    have hpQ : p ∣ Q_all := Finset.dvd_prod_of_mem id hp
    have hpm : p ∣ m + m'' + 4 := hpQ.trans hQm_dvd
    have hd2 : p ∣ m'' + 2 ↔ p ∣ m + 2 := by
      rw [show m + m'' + 4 = (m + 2) + (m'' + 2) by ring] at hpm
      exact ⟨fun h => (Nat.dvd_add_left h).mp hpm, fun h => (Nat.dvd_add_right h).mp hpm⟩
    have hd0 : p ∣ m'' ↔ p ∣ m + 4 := by
      rw [show m + m'' + 4 = (m + 4) + m'' by ring] at hpm
      exact ⟨fun h => (Nat.dvd_add_left h).mp hpm, fun h => (Nat.dvd_add_right h).mp hpm⟩
    have hd4 : p ∣ m'' + 4 ↔ p ∣ m := by
      rw [show m + m'' + 4 = m + (m'' + 4) by ring] at hpm
      exact ⟨fun h => (Nat.dvd_add_left h).mp hpm, fun h => (Nat.dvd_add_right h).mp hpm⟩
    dsimp [singSeries5_factor]
    simp only [hd0, hd2, hd4]
    have h04 : (p ∣ m + 4 ∨ p ∣ m + 2 ∨ p ∣ m) ↔ (p ∣ m ∨ p ∣ m + 2 ∨ p ∣ m + 4) :=
      ⟨fun | Or.inl h => Or.inr (Or.inr h) | Or.inr (Or.inl h) => Or.inr (Or.inl h) | Or.inr (Or.inr h) => Or.inl h,
       fun | Or.inl h => Or.inr (Or.inr h) | Or.inr (Or.inl h) => Or.inr (Or.inl h) | Or.inr (Or.inr h) => Or.inl h⟩
    simp only [h04]
  have hSm_eq : ∀ p ∈ P_Y ∪ P_B, (¬ p ∣ m'' + 2 ∧ ¬ p ∣ m'' + 4) ↔ (¬ p ∣ m ∧ ¬ p ∣ m + 2) := fun p hp => by
    have hpQ : p ∣ Q_all := Finset.dvd_prod_of_mem id hp
    have hpm : p ∣ m + m'' + 4 := hpQ.trans hQm_dvd
    have hd2 : p ∣ m'' + 2 ↔ p ∣ m + 2 := by
      rw [show m + m'' + 4 = (m + 2) + (m'' + 2) by ring] at hpm
      exact ⟨fun h => (Nat.dvd_add_left h).mp hpm, fun h => (Nat.dvd_add_right h).mp hpm⟩
    have hd4 : p ∣ m'' + 4 ↔ p ∣ m := by
      rw [show m + m'' + 4 = m + (m'' + 4) by ring] at hpm
      exact ⟨fun h => (Nat.dvd_add_left h).mp hpm, fun h => (Nat.dvd_add_right h).mp hpm⟩
    rw [hd2, hd4]; exact and_comm
  refine ⟨hm''_pos, hQm_dvd, hss_eq, hSm_eq, ?_⟩
  by_cases hQ1 : Q_all = 1
  · have hPall_empty : P_Y ∪ P_B = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hp5 := (hPall_Pr p hp).2
      have hpd : p ∣ Q_all := Finset.dvd_prod_of_mem id hp
      rw [hQ1] at hpd
      have := Nat.le_of_dvd zero_lt_one hpd
      omega
    have hPY_empty : P_Y = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      have : p ∈ P_Y ∪ P_B := Finset.mem_union_left _ hp
      rw [hPall_empty] at this; exact Finset.notMem_empty p this
    have hPB_empty : P_B = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      have : p ∈ P_Y ∪ P_B := Finset.mem_union_right _ hp
      rw [hPall_empty] at this; exact Finset.notMem_empty p this
    have hS_empty : S = ∅ := Finset.subset_empty.mp (hS_sub.trans hPY_empty.le)
    have hPYi : ∀ i, bpY.P i = ∅ := fun i => Finset.eq_empty_of_forall_notMem fun p hp => by
      have hpY : p ∈ P_Y := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨(bpY.hprime i p hp).2.1, (bpY.hprime i p hp).2.2.1⟩, (bpY.hprime i p hp).1⟩
      rw [hPY_empty] at hpY; exact Finset.notMem_empty p hpY
    have hPBi : ∀ j, bpB.P j = ∅ := fun j => Finset.eq_empty_of_forall_notMem fun p hp => by
      have hpB : p ∈ P_B := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨(bpB.hprime j p hp).2.1, (bpB.hprime j p hp).2.2.1⟩, (bpB.hprime j p hp).1⟩
      rw [hPB_empty] at hpB; exact Finset.notMem_empty p hpB
    have hbox_empty : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (w : ℕ → ℝ) (r : ι → ℕ),
        (∀ i, P i = ∅) → FareyBrun.box P w r = 1 := fun P w r hPe => by
      dsimp [FareyBrun.box, truncation, elementary]
      exact Finset.prod_eq_one fun i _ => by
        rw [hPe i]
        have h0 : 0 ∈ Finset.range (r i + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
        rw [Finset.sum_eq_single 0]
        · simp [Finset.powersetCard_zero]
        · intro k _ hk0
          have : (Finset.powersetCard k (∅ : Finset ℕ)) = ∅ :=
            Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_empty]; omega)
          simp [this]
        · intro h; exact absurd h0 h
    simp only [hQ1, hS_empty, Finset.notMem_empty, IsEmpty.forall_iff, Finset.sum_range_one]
    have hbox_sdiff : ∀ j, bpY.P j \ P_W = ∅ := fun j => by rw [hPYi j, Finset.empty_sdiff]
    simp_rw [hbox_empty _ _ _ hbox_sdiff, hbox_empty _ _ _ hPYi, hbox_empty _ _ _ hPBi]
  · have hQ2 : 2 ≤ Q_all := by omega
    let F_lhs : ℕ → ℝ := fun a =>
      (if ∀ p ∈ S, a % p = 0 then (1 : ℝ) else 0) *
      FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
      FareyBrun.box bpY.P (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
      FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
      FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
      FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
      FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)
    let F_rhs : ℕ → ℝ := fun b =>
      (if ∀ p ∈ S, (b + 2) % p = 0 then (1 : ℝ) else 0) *
      FareyBrun.box bpY.P (fun p => if b % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
      FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if (b + 2) % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
      FareyBrun.box bpY.P (fun p => if b % p = m'' % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
      FareyBrun.box bpY.P (fun p => if b % p = (m'' + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
      FareyBrun.box bpB.P (fun p => if b % p = m'' % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
      FareyBrun.box bpB.P (fun p => if b % p = (m'' + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)
    have hpt : ∀ a ∈ Finset.range Q_all, F_lhs a = F_rhs (crtSwapMod Q_all a) := fun a ha => by
      have ha_lt := Finset.mem_range.mp ha
      have hadvd := crtSwapMod_add_two_dvd hQ2 ha_lt
      have hc : ∀ p ∈ P_Y ∪ P_B,
          ((crtSwapMod Q_all a + 2) % p = 0 ↔ a % p = 0) ∧
          (crtSwapMod Q_all a % p = 0 ↔ (a + 2) % p = 0) ∧
          (crtSwapMod Q_all a % p = m'' % p ↔ a % p = (m + 2) % p) ∧
          (crtSwapMod Q_all a % p = (m'' + 2) % p ↔ a % p = m % p) := fun p hp =>
        have hc' := crtSwapMod_congr (hPall_Pr p hp).2 (Finset.dvd_prod_of_mem id hp) hadvd hQm_dvd
        ⟨hc'.1, hc'.2.1, hc'.2.2.1, hc'.2.2.2.1⟩
      have hS_eq' : (if ∀ p ∈ S, a % p = 0 then (1 : ℝ) else 0) =
          if ∀ p ∈ S, (crtSwapMod Q_all a + 2) % p = 0 then (1 : ℝ) else 0 := by
        congr 1; apply propext
        exact forall₂_congr fun p hp => (hc p (Finset.mem_union_left _ (hS_sub hp))).1.symm
      have hPY_mem : ∀ i p, p ∈ bpY.P i → p ∈ P_Y ∪ P_B := fun i p hp =>
        Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨(bpY.hprime i p hp).2.1, (bpY.hprime i p hp).2.2.1⟩, (bpY.hprime i p hp).1⟩)
      have hPB_mem : ∀ j p, p ∈ bpB.P j → p ∈ P_Y ∪ P_B := fun j p hp =>
        Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨(bpB.hprime j p hp).2.1, (bpB.hprime j p hp).2.2.1⟩, (bpB.hprime j p hp).1⟩)
      have hW_eq := box_congr_pred (fun j => bpY.P j \ P_W) (fun j => 2 * bpY.r j)
        (fun p => a % p = 0) (fun p => (crtSwapMod Q_all a + 2) % p = 0)
        fun j p hp => (hc p (hPY_mem j p (Finset.mem_sdiff.mp hp).1)).1.symm
      have hY0_eq := box_congr_pred bpY.P (fun i => 2 * bpY.r i)
        (fun p => (a + 2) % p = 0) (fun p => crtSwapMod Q_all a % p = 0)
        fun i p hp => (hc p (hPY_mem i p hp)).2.1.symm
      have hYm_eq := box_congr_pred bpY.P (fun i => 2 * bpY.r i)
        (fun p => a % p = m % p) (fun p => crtSwapMod Q_all a % p = (m'' + 2) % p)
        fun i p hp => (hc p (hPY_mem i p hp)).2.2.2.symm
      have hYm2_eq := box_congr_pred bpY.P (fun i => 2 * bpY.r i)
        (fun p => a % p = (m + 2) % p) (fun p => crtSwapMod Q_all a % p = m'' % p)
        fun i p hp => (hc p (hPY_mem i p hp)).2.2.1.symm
      have hBm_eq := box_congr_pred bpB.P (fun j => 2 * bpB.r j)
        (fun p => a % p = m % p) (fun p => crtSwapMod Q_all a % p = (m'' + 2) % p)
        fun j p hp => (hc p (hPB_mem j p hp)).2.2.2.symm
      have hBm2_eq := box_congr_pred bpB.P (fun j => 2 * bpB.r j)
        (fun p => a % p = (m + 2) % p) (fun p => crtSwapMod Q_all a % p = m'' % p)
        fun j p hp => (hc p (hPB_mem j p hp)).2.2.1.symm
      dsimp only [F_lhs, F_rhs]
      rw [hS_eq', hW_eq, hY0_eq, hYm_eq, hYm2_eq, hBm_eq, hBm2_eq]
      ring
    have hsum_eq : ∑ a ∈ Finset.range Q_all, F_lhs a = ∑ b ∈ Finset.range Q_all, F_rhs b :=
      Finset.sum_bij' (fun a _ => crtSwapMod Q_all a) (fun a _ => crtSwapMod Q_all a)
        (fun a ha => Finset.mem_range.mpr (crtSwapMod_lt hQ2 (Finset.mem_range.mp ha)))
        (fun a ha => Finset.mem_range.mpr (crtSwapMod_lt hQ2 (Finset.mem_range.mp ha)))
        (fun a ha => crtSwapMod_invol hQ2 (Finset.mem_range.mp ha))
        (fun a ha => crtSwapMod_invol hQ2 (Finset.mem_range.mp ha))
        hpt
    exact congrArg ((Q_all : ℝ)⁻¹ * ·) hsum_eq

private lemma global_crt_Ioc_to_Qall_swap {Y Z1 : ℕ}
    (bpY : ChenBrunPart 5 Y) (bpB : ChenBrunPart Y Z1) (hY5 : 5 ≤ Y)
    (m L U c₁ : ℕ) (hLU : L ≤ U) (hUm : U ≤ m)
    (S P_W : Finset ℕ) (hS_sub : S ⊆ (Finset.Ico 5 Y).filter Nat.Prime) :
    let P_Y := (Finset.Ico 5 Y).filter Nat.Prime
    let P_B := (Finset.Ico Y Z1).filter Nat.Prime
    let Q_all := ∏ p ∈ P_Y ∪ P_B, p
    ∑ a ∈ Finset.Ioc L U,
        (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a then (1 : ℝ) else 0) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        brunU_part bpY (a + 2) *
        brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
        brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a) ≤
      ((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
        (if ∀ p ∈ S, a % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)) +
      (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
        ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) := by
  classical
  set P_Y := (Finset.Ico 5 Y).filter Nat.Prime
  set P_B := (Finset.Ico Y Z1).filter Nat.Prime
  set P_all := P_Y ∪ P_B
  set Q_all := ∏ p ∈ P_all, p
  have hQall_eq : Q_all = ∏ p ∈ P_Y ∪ P_B, p := rfl
  have hPY_eq : Finset.univ.biUnion bpY.P = P_Y := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_Y, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpY.hprime i p hi).2.1, (bpY.hprime i p hi).2.2.1⟩, (bpY.hprime i p hi).1⟩,
      fun ⟨hico, hp⟩ => bpY.hcover p hico hp⟩
  have hPB_eq : Finset.univ.biUnion bpB.P = P_B := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_B, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpB.hprime j p hj).2.1, (bpB.hprime j p hj).2.2.1⟩, (bpB.hprime j p hj).1⟩,
      fun ⟨hico, hp⟩ => bpB.hcover p hico hp⟩
  have hPall_Pr : ∀ p ∈ P_all, Nat.Prime p ∧ 5 ≤ p := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · have hf := Finset.mem_filter.mp h; exact ⟨hf.2, (Finset.mem_Ico.mp hf.1).1⟩
    · have hf := Finset.mem_filter.mp h; exact ⟨hf.2, hY5.trans (Finset.mem_Ico.mp hf.1).1⟩
  have hdisjY2 : Pairwise (fun i₁ i₂ => Disjoint (bpY.P i₁ \ P_W) (bpY.P i₂ \ P_W)) := fun i₁ i₂ hij =>
    Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset (bpY.hdisj hij))
  let C1 := ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)
  let C2 := ErdosStraus.BrunHooley.choices (fun j => bpY.P j \ P_W) (fun j => 2 * bpY.r j)
  let C3 := ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)
  have hC2_sub : C2 ⊆ C1 := by
    intro f hf
    dsimp [C1, C2, ErdosStraus.BrunHooley.choices, ErdosStraus.BrunHooley.smallSubsets] at hf ⊢
    rw [Fintype.mem_piFinset] at hf ⊢
    intro j
    have hj := hf j
    rw [Finset.mem_filter, Finset.mem_powerset] at hj ⊢
    exact ⟨Finset.Subset.trans hj.1 Finset.sdiff_subset, hj.2⟩
  let selected : ∀ {ι : Type} [Fintype ι], (ι → Finset ℕ) → Finset ℕ := fun f => Finset.univ.biUnion f
  let sign : ∀ {ι : Type} [Fintype ι], (ι → Finset ℕ) → ℝ := fun f => ∏ i, (-1 : ℝ) ^ (f i).card
  have hsel_sub : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ)
      {f : ι → Finset ℕ}, f ∈ ErdosStraus.BrunHooley.choices P r → selected f ⊆ Finset.univ.biUnion P :=
    fun P r f hf => Finset.biUnion_subset.mpr fun i _ => by
      have hi := (Fintype.mem_piFinset.mp hf) i
      dsimp [ErdosStraus.BrunHooley.smallSubsets] at hi
      exact Finset.Subset.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1)
        (Finset.subset_biUnion_of_mem P (Finset.mem_univ i))
  have hLHS_eq :
      (∑ a ∈ Finset.Ioc L U,
        (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a then (1 : ℝ) else 0) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        brunU_part bpY (a + 2) *
        brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
        brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a)) =
      ∑ f1 ∈ C2, ∑ f2 ∈ C1, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3,
        (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
          ((Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧
            (∀ p ∈ S, a % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
            (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
            (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
            (∀ p ∈ selected g4, a % p = (m + 2) % p))).card := by
    have hterm : ∀ a ∈ Finset.Ioc L U,
        (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a then (1 : ℝ) else 0) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        brunU_part bpY (a + 2) *
        brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
        brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a) =
        ∑ f1 ∈ C2, ∑ f2 ∈ C1, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3,
          (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
            if a ≡ c₁ [MOD 18] ∧ (∀ p ∈ S, a % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
              (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
              (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
              (∀ p ∈ selected g4, a % p = (m + 2) % p) then (1 : ℝ) else 0 := fun a ha => by
      have ha_le : a ≤ m := (Finset.mem_Ioc.mp ha).2.trans hUm
      have hbox3 : brunU_part bpY (m - a) = FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) := by
        dsimp [brunU_part]
        exact box_congr_pred bpY.P (fun i => 2 * bpY.r i) (fun p => p ∣ m - a) (fun p => a % p = m % p)
          fun _ p _ => (Nat.modEq_iff_dvd' ha_le).symm
      have hbox4 : brunU_part bpY (m + 2 - a) = FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) := by
        dsimp [brunU_part]
        exact box_congr_pred bpY.P (fun i => 2 * bpY.r i) (fun p => p ∣ m + 2 - a) (fun p => a % p = (m + 2) % p)
          fun _ p _ => (Nat.modEq_iff_dvd' (by omega)).symm
      have hbox5 : brunU_part bpB (m - a) = FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) := by
        dsimp [brunU_part]
        exact box_congr_pred bpB.P (fun j => 2 * bpB.r j) (fun p => p ∣ m - a) (fun p => a % p = m % p)
          fun _ p _ => (Nat.modEq_iff_dvd' ha_le).symm
      have hbox6 : brunU_part bpB (m + 2 - a) = FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) := by
        dsimp [brunU_part]
        exact box_congr_pred bpB.P (fun j => 2 * bpB.r j) (fun p => p ∣ m + 2 - a) (fun p => a % p = (m + 2) % p)
          fun _ p _ => (Nat.modEq_iff_dvd' (by omega)).symm
      have hb1 := box_eq_sum_choices (fun j => bpY.P j \ P_W) hdisjY2 (fun p => if p ∣ a then (1 : ℝ) else 0) bpY.r
      have hb2 := box_eq_sum_choices bpY.P bpY.hdisj (fun p => if p ∣ a + 2 then (1 : ℝ) else 0) bpY.r
      have hb3 := box_eq_sum_choices bpY.P bpY.hdisj (fun p => if a % p = m % p then (1 : ℝ) else 0) bpY.r
      have hb4 := box_eq_sum_choices bpY.P bpY.hdisj (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) bpY.r
      have hg3 := box_eq_sum_choices bpB.P bpB.hdisj (fun p => if a % p = m % p then (1 : ℝ) else 0) bpB.r
      have hg4 := box_eq_sum_choices bpB.P bpB.hdisj (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) bpB.r
      change (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a then (1 : ℝ) else 0) *
          FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
          FareyBrun.box bpY.P (fun p => if p ∣ a + 2 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
          brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
          brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a) = _
      rw [hbox3, hbox4, hbox5, hbox6, hb1, hb2, hb3, hb4, hg3, hg4]
      simp_rw [Nat.dvd_iff_mod_eq_zero, prod_ite_ind_eq]
      rw [prod6_sum_eq]
      refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
        Finset.sum_congr rfl fun f3 _ => Finset.sum_congr rfl fun f4 _ =>
        Finset.sum_congr rfl fun g3 _ => Finset.sum_congr rfl fun g4 _ => ?_
      have hre7 : ∀ a0 s1 a1 s2 a2 s3 a3 s4 a4 s5 a5 s6 a6 : ℝ,
          a0 * (s1 * a1) * (s2 * a2) * (s3 * a3) * (s4 * a4) * (s5 * a5) * (s6 * a6) =
            (s1 * s2 * s3 * s4 * s5 * s6) * (a0 * a1 * a2 * a3 * a4 * a5 * a6) :=
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
      dsimp only [sign, selected]
      rw [hre7]
      simp_rw [ite_mul_ite_ind, and_assoc]
      convert rfl
      all_goals rfl
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f1 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f2 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f3 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f4 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g3 _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g4 _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [hLHS_eq]
  have hcrt_each : ∀ f1 ∈ C2, ∀ f2 ∈ C1, ∀ f3 ∈ C1, ∀ f4 ∈ C1, ∀ g3 ∈ C3, ∀ g4 ∈ C3,
      (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
        (((Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧
          (∀ p ∈ S, a % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
          (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
          (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
          (∀ p ∈ selected g4, a % p = (m + 2) % p))).card : ℝ) ≤
      (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
        (((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
          if (∀ p ∈ S, a % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
            (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
            (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
            (∀ p ∈ selected g4, a % p = (m + 2) % p) then (1 : ℝ) else 0)) + 1 :=
    fun f1 hf1 f2 hf2 f3 hf3 f4 hf4 g3 hg3 g4 hg4 => by
    let P_supp := S ∪ selected f1 ∪ selected f2 ∪ selected f3 ∪ selected f4 ∪ selected g3 ∪ selected g4
    have hPsupp_sub : P_supp ⊆ P_all := by
      have hs1 : selected f1 ⊆ P_all := (hsel_sub bpY.P _ (hC2_sub hf1)).trans (by rw [hPY_eq]; exact Finset.subset_union_left)
      have hs2 : selected f2 ⊆ P_all := (hsel_sub bpY.P _ hf2).trans (by rw [hPY_eq]; exact Finset.subset_union_left)
      have hs3 : selected f3 ⊆ P_all := (hsel_sub bpY.P _ hf3).trans (by rw [hPY_eq]; exact Finset.subset_union_left)
      have hs4 : selected f4 ⊆ P_all := (hsel_sub bpY.P _ hf4).trans (by rw [hPY_eq]; exact Finset.subset_union_left)
      have hg3s : selected g3 ⊆ P_all := (hsel_sub bpB.P _ hg3).trans (by rw [hPB_eq]; exact Finset.subset_union_right)
      have hg4s : selected g4 ⊆ P_all := (hsel_sub bpB.P _ hg4).trans (by rw [hPB_eq]; exact Finset.subset_union_right)
      have hSs : S ⊆ P_all := hS_sub.trans Finset.subset_union_left
      exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.union_subset (Finset.union_subset hSs hs1) hs2) hs3) hs4) hg3s) hg4s
    have hPsupp_Pr : ∀ p ∈ P_supp, Nat.Prime p ∧ 5 ≤ p := fun p hp => hPall_Pr p (hPsupp_sub hp)
    let M₂ := ∏ p ∈ P_supp, p
    have hM2_pos : 0 < M₂ := Finset.prod_pos fun p hp => (hPsupp_Pr p hp).1.pos
    have hcop18 : Nat.Coprime 18 M₂ := coprime_18_prod_primes P_supp hPsupp_Pr
    let P_cond : ℕ → Prop := fun a =>
      (∀ p ∈ S, a % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
      (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
      (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
      (∀ p ∈ selected g4, a % p = (m + 2) % p)
    have hP_mod : ∀ x, P_cond x ↔ P_cond (x % M₂) := fun x => by
      have hm_eq : ∀ {s : Finset ℕ}, s ⊆ P_supp → ∀ p ∈ s, (x % M₂) % p = x % p := fun hs p hp =>
        Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem id (hs hp))
      have hadd2 : ∀ {s : Finset ℕ}, s ⊆ P_supp → ∀ p ∈ s, (x % M₂ + 2) % p = (x + 2) % p := fun hs p hp => by
        rw [Nat.add_mod (x % M₂) 2 p, hm_eq hs p hp, ← Nat.add_mod x 2 p]
      have hsub1 : S ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub2 : selected f1 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub3 : selected f2 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub4 : selected f3 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub5 : selected f4 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub6 : selected g3 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      have hsub7 : selected g4 ⊆ P_supp := fun p hp => by simp only [P_supp, Finset.mem_union]; tauto
      simp only [P_cond]
      refine and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub1 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub2 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hadd2 hsub3 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub4 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub5 p hp])
        (and_congr (forall₂_congr fun p hp => by rw [hm_eq hsub6 p hp])
        (forall₂_congr fun p hp => by rw [hm_eq hsub7 p hp]))))))
    have huniq : ∀ r₁ r₂, r₁ < M₂ → r₂ < M₂ → P_cond r₁ → P_cond r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr1 hr2 hP1 hP2
      have hmod_all : ∀ p ∈ P_supp, r₁ % p = r₂ % p := fun p hp => by
        simp only [P_supp, Finset.mem_union] at hp
        rcases hp with (((((h | h) | h) | h) | h) | h) | h
        · rw [hP1.1 p h, hP2.1 p h]
        · rw [hP1.2.1 p h, hP2.2.1 p h]
        · have h1 := hP1.2.2.1 p h; have h2 := hP2.2.2.1 p h
          exact Nat.ModEq.add_right_cancel' 2 (h1.trans h2.symm)
        · rw [hP1.2.2.2.1 p h, hP2.2.2.2.1 p h]
        · rw [hP1.2.2.2.2.1 p h, hP2.2.2.2.2.1 p h]
        · rw [hP1.2.2.2.2.2.1 p h, hP2.2.2.2.2.2.1 p h]
        · rw [hP1.2.2.2.2.2.2 p h, hP2.2.2.2.2.2.2 p h]
      have hmodM2 := mod_prod_primes_eq P_supp (fun p hp => (hPsupp_Pr p hp).1) hmod_all
      rw [← Nat.mod_eq_of_lt hr1, ← Nat.mod_eq_of_lt hr2]; exact hmodM2
    have hcrt := card_Ioc_crt_sub_le_one L U M₂ c₁ hLU hM2_pos hcop18 P_cond hP_mod huniq
    let M_rem := ∏ p ∈ P_all \ P_supp, p
    have hMrem_pos : 0 < M_rem := Finset.prod_pos fun p hp => (hPall_Pr p (Finset.mem_sdiff.mp hp).1).1.pos
    have hQ_split : Q_all = M₂ * M_rem := by
      rw [hQall_eq, ← Finset.prod_sdiff hPsupp_sub]
      exact mul_comm M_rem M₂
    have hcop_rem : Nat.Coprime M₂ M_rem :=
      Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => by
        have hpP := (hPsupp_Pr p hp).1
        have hqP := (hPall_Pr q (Finset.mem_sdiff.mp hq).1).1
        have hne : p ≠ q := fun heq => (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)
        exact hpP.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpP hqP).mp hd)
    have havg_eq : (M₂ : ℝ)⁻¹ * ∑ r ∈ Finset.range M₂, (if P_cond r then (1 : ℝ) else 0) =
        (Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all, (if P_cond a then (1 : ℝ) else 0) := by
      have hsmul : ∑ a ∈ Finset.range (M₂ * M_rem), (if P_cond a then (1 : ℝ) else 0) =
          (M_rem : ℝ) * ∑ r ∈ Finset.range M₂, (if P_cond r then (1 : ℝ) else 0) := by
        convert sum_range_mul_of_coprime M₂ M_rem hM2_pos hMrem_pos hcop_rem P_cond hP_mod
      rw [hQ_split, Nat.cast_mul, mul_inv, hsmul]
      have hrem0 : (M_rem : ℝ) ≠ 0 := by exact_mod_cast hMrem_pos.ne'
      field_simp [hrem0]
    have hsign_abs : |sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4| = 1 := by
      have hs1 : ∀ {ι : Type} [Fintype ι] (f : ι → Finset ℕ), |sign f| = 1 := fun f => by
        dsimp [sign]; rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => by simp [abs_pow]
      simp only [abs_mul, hs1]; norm_num
    have hdiff : |(sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
          ((((Finset.Ioc L U).filter (fun a => a ≡ c₁ [MOD 18] ∧ P_cond a)).card : ℝ) -
            ((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all, if P_cond a then (1 : ℝ) else 0))| ≤ 1 := by
      rw [abs_mul, hsign_abs, one_mul, ← havg_eq]; convert hcrt
    have hle1 := (abs_le.mp hdiff).2
    rw [mul_sub] at hle1; linarith [hle1]
  have hsum_err : ∑ f1 ∈ C2, ∑ f2 ∈ C1, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3, (1 : ℝ) ≤
      (C1.card : ℝ) ^ 4 * (C3.card : ℝ) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc21 : (C2.card : ℝ) ≤ (C1.card : ℝ) := by exact_mod_cast Finset.card_le_card hC2_sub
    have h1 : (C2.card : ℝ) * ((C1.card : ℝ) * ((C1.card : ℝ) * ((C1.card : ℝ) * ((C3.card : ℝ) * (C3.card : ℝ))))) ≤
        (C1.card : ℝ) * ((C1.card : ℝ) * ((C1.card : ℝ) * ((C1.card : ℝ) * ((C3.card : ℝ) * (C3.card : ℝ))))) :=
      mul_le_mul_of_nonneg_right hc21
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))))
    exact h1.trans_eq (by ring)
  have hmain_sum : ∑ f1 ∈ C2, ∑ f2 ∈ C1, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3,
        (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
          (((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
            if (∀ p ∈ S, a % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
              (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
              (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
              (∀ p ∈ selected g4, a % p = (m + 2) % p) then (1 : ℝ) else 0)) =
      ((U - L : ℕ) : ℝ) / 18 * ((Q_all : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_all,
        (if ∀ p ∈ S, a % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j)) := by
    have hsw : ∀ a ∈ Finset.range Q_all,
        (if ∀ p ∈ S, a % p = 0 then (1 : ℝ) else 0) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if a % p = 0 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        FareyBrun.box bpY.P (fun p => if (a + 2) % p = 0 then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpY.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun i => 2 * bpY.r i) *
        FareyBrun.box bpB.P (fun p => if a % p = m % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) *
        FareyBrun.box bpB.P (fun p => if a % p = (m + 2) % p then (1 : ℝ) else 0) (fun j => 2 * bpB.r j) =
        ∑ f1 ∈ C2, ∑ f2 ∈ C1, ∑ f3 ∈ C1, ∑ f4 ∈ C1, ∑ g3 ∈ C3, ∑ g4 ∈ C3,
          (sign f1 * sign f2 * sign f3 * sign f4 * sign g3 * sign g4) *
            if (∀ p ∈ S, a % p = 0) ∧ (∀ p ∈ selected f1, a % p = 0) ∧
              (∀ p ∈ selected f2, (a + 2) % p = 0) ∧ (∀ p ∈ selected f3, a % p = m % p) ∧
              (∀ p ∈ selected f4, a % p = (m + 2) % p) ∧ (∀ p ∈ selected g3, a % p = m % p) ∧
              (∀ p ∈ selected g4, a % p = (m + 2) % p) then (1 : ℝ) else 0 := fun a _ => by
      rw [box_eq_sum_choices (fun j => bpY.P j \ P_W) hdisjY2, box_eq_sum_choices bpY.P bpY.hdisj,
        box_eq_sum_choices bpY.P bpY.hdisj, box_eq_sum_choices bpY.P bpY.hdisj,
        box_eq_sum_choices bpB.P bpB.hdisj, box_eq_sum_choices bpB.P bpB.hdisj]
      simp_rw [prod_ite_ind_eq]
      rw [prod6_sum_eq]
      refine Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ =>
        Finset.sum_congr rfl fun f3 _ => Finset.sum_congr rfl fun f4 _ =>
        Finset.sum_congr rfl fun g3 _ => Finset.sum_congr rfl fun g4 _ => ?_
      have hre7 : ∀ a0 s1 a1 s2 a2 s3 a3 s4 a4 s5 a5 s6 a6 : ℝ,
          a0 * (s1 * a1) * (s2 * a2) * (s3 * a3) * (s4 * a4) * (s5 * a5) * (s6 * a6) =
            (s1 * s2 * s3 * s4 * s5 * s6) * (a0 * a1 * a2 * a3 * a4 * a5 * a6) :=
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
      dsimp only [sign, selected]
      rw [hre7]
      simp_rw [ite_mul_ite_ind, and_assoc]
      convert rfl
      all_goals rfl
    symm
    rw [Finset.sum_congr rfl hsw]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f1 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f2 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f3 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f4 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g3 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g4 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    symm
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hsum_all := Finset.sum_le_sum fun f1 hf1 => Finset.sum_le_sum fun f2 hf2 =>
    Finset.sum_le_sum fun f3 hf3 => Finset.sum_le_sum fun f4 hf4 =>
    Finset.sum_le_sum fun g3 hg3 => Finset.sum_le_sum fun g4 hg4 =>
      hcrt_each f1 hf1 f2 hf2 f3 hf3 f4 hf4 g3 hg3 g4 hg4
  simp only [Finset.sum_add_distrib] at hsum_all
  rw [hmain_sum] at hsum_all
  rw [hQall_eq] at hsum_all
  exact hsum_all.trans (add_le_add le_rfl hsum_err)

private lemma global_crt_block_avg_bound_swap {Y Z1 : ℕ}
    (bpY : ChenBrunPart 5 Y) (bpB : ChenBrunPart Y Z1)
    (hY5 : 5 ≤ Y) (hSumY : ∀ i, ∑ p ∈ bpY.P i, (1 : ℝ) / p ≤ 1 / 2)
    (hSumB : ∀ j, ∑ p ∈ bpB.P j, (1 : ℝ) / p ≤ 1 / 2)
    (herrY_bd : ∏ i : bpY.ι, (1 + 16 * (if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then 0
      else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ))) ≤ 1 + 1 / 10 ^ 10)
    (herrB_bd : ∏ j : bpB.ι, (1 + 4 * (if (bpB.P j).card ≤ 1 ∧ 6 ≤ bpB.r j then 0
      else 120 * (2 : ℝ) ^ (2 * bpB.r j + 1) / (((2 * bpB.r j + 1).factorial : ℕ) : ℝ))) ≤ 1 + 1 / 10 ^ 11)
    (m L U c₁ : ℕ) (hLU : L ≤ U) (hUm : U ≤ m) (hm_pos : 0 < m)
    (S P_W : Finset ℕ) (hS_sub : S ⊆ (Finset.Ico 5 Y).filter Nat.Prime)
    (hSW : S ⊆ P_W) (hSm : ∀ p ∈ S, ¬ p ∣ m ∧ ¬ p ∣ m + 2) :
    ∑ a ∈ Finset.Ioc L U,
        (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a then (1 : ℝ) else 0) *
        FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
        brunU_part bpY (a + 2) *
        brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
        brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a) ≤
      ((U - L : ℕ) : ℝ) / 18 *
        (∏ p ∈ (Finset.Ico 5 Y).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 4) *
        (∏ p ∈ (Finset.Ico Y Z1).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 2) *
        (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
        (∏ p ∈ ((Finset.Ico 5 Y).filter Nat.Prime ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
        singSeries5 m * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) +
      (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
        ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) := by
  classical
  have h1 := global_crt_Ioc_to_Qall_swap bpY bpB hY5 m L U c₁ hLU hUm S P_W hS_sub
  obtain ⟨hm''_pos, _, hss_swap, hSm_swap, hq_swap⟩ := global_crt_Qall_swap bpY bpB hY5 m S P_W hS_sub
  dsimp only at h1 hq_swap
  rw [hq_swap, global_crt_Qall_factor bpY bpB hY5 _ S P_W hS_sub] at h1
  set P_Y := (Finset.Ico 5 Y).filter Nat.Prime
  set P_B := (Finset.Ico Y Z1).filter Nat.Prime
  set m'' := ((m + 4) / (∏ p ∈ P_Y ∪ P_B, p) + 2) * (∏ p ∈ P_Y ∪ P_B, p) - (m + 4)
  have hSm'' : ∀ p ∈ S, ¬ p ∣ m'' + 2 ∧ ¬ p ∣ m'' + 4 := fun p hp =>
    (hSm_swap p (Finset.mem_union_left _ (hS_sub hp))).mpr (hSm p hp)
  have hPY_eq : Finset.univ.biUnion bpY.P = P_Y := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_Y, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpY.hprime i p hi).2.1, (bpY.hprime i p hi).2.2.1⟩, (bpY.hprime i p hi).1⟩,
      fun ⟨hico, hp⟩ => bpY.hcover p hico hp⟩
  have hPB_eq : Finset.univ.biUnion bpB.P = P_B := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P_B, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ => ⟨Finset.mem_Ico.mpr ⟨(bpB.hprime j p hj).2.1, (bpB.hprime j p hj).2.2.1⟩, (bpB.hprime j p hj).1⟩,
      fun ⟨hico, hp⟩ => bpB.hcover p hico hp⟩
  have hprodY_bd :
      ∏ i : bpY.ι, crtBlkY bpY S P_W m'' i ≤
        ∏ i : bpY.ι,
          (∏ p ∈ bpY.P i, (1 - (1 : ℝ) / p) ^ 4) *
          (∏ p ∈ S ∩ bpY.P i, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
          (∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
          (∏ p ∈ bpY.P i, singSeries5_factor m'' p) *
          (1 + 16 * if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then 0
            else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ)) :=
    prod_le_prod_nn Finset.univ (crtBlkY bpY S P_W m'') _
      (fun i _ => (global_crt_blkY_le bpY hSumY m'' S P_W hSW hSm'' i).1)
      (fun i _ => (global_crt_blkY_le bpY hSumY m'' S P_W hSW hSm'' i).2)
  have hprodB_bd :
      ∏ j : bpB.ι, crtBlkB bpB m'' j ≤
        ∏ j : bpB.ι,
          (∏ p ∈ bpB.P j, (1 - (1 : ℝ) / p) ^ 2) *
          (1 + 4 * if (bpB.P j).card ≤ 1 ∧ 6 ≤ bpB.r j then 0
            else 120 * (2 : ℝ) ^ (2 * bpB.r j + 1) / (((2 * bpB.r j + 1).factorial : ℕ) : ℝ)) :=
    prod_le_prod_nn Finset.univ (crtBlkB bpB m'') _
      (fun j _ => (global_crt_blkB_le bpB hSumB m'' j).1)
      (fun j _ => (global_crt_blkB_le bpB hSumB m'' j).2)
  simp_rw [Finset.prod_mul_distrib] at hprodY_bd hprodB_bd
  have hbi_S : ∏ i : bpY.ι, ∏ p ∈ S ∩ bpY.P i, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) =
      ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) := by
    have hbi : Finset.univ.biUnion (fun i : bpY.ι => S ∩ bpY.P i) = S := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨fun ⟨_, hpS, _⟩ => hpS, fun hpS => ?_⟩
      have hpY : p ∈ P_Y := hS_sub hpS
      rw [← hPY_eq] at hpY
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hpY
      exact ⟨i, hpS, hi⟩
    have hdisj_S : ((Finset.univ : Finset bpY.ι) : Set bpY.ι).PairwiseDisjoint (fun i => S ∩ bpY.P i) :=
      fun i₁ _ i₂ _ hij => Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (bpY.hdisj hij))
    rw [← Finset.prod_biUnion hdisj_S, hbi]
  have hbi_W : ∏ i : bpY.ι, ∏ p ∈ (bpY.P i ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹ =
      ∏ p ∈ (P_Y ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹ := by
    have hbi : Finset.univ.biUnion (fun i : bpY.ι => (bpY.P i ∩ P_W) \ S) = (P_Y ∩ P_W) \ S := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨i, ⟨hpP, hpW⟩, hpS⟩
        refine ⟨⟨?_, hpW⟩, hpS⟩
        rw [← hPY_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hpP⟩
      · rintro ⟨⟨hpY, hpW⟩, hpS⟩
        rw [← hPY_eq] at hpY
        obtain ⟨i, _, hpP⟩ := Finset.mem_biUnion.mp hpY
        exact ⟨i, ⟨hpP, hpW⟩, hpS⟩
    have hdisj_W : ((Finset.univ : Finset bpY.ι) : Set bpY.ι).PairwiseDisjoint (fun i => (bpY.P i ∩ P_W) \ S) :=
      fun i₁ _ i₂ _ hij => Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans Finset.inter_subset_left)
        (Finset.disjoint_of_subset_right (Finset.sdiff_subset.trans Finset.inter_subset_left) (bpY.hdisj hij))
    rw [← Finset.prod_biUnion hdisj_W, hbi]
  have hbi_Y : ∀ g : ℕ → ℝ, ∏ i : bpY.ι, ∏ p ∈ bpY.P i, g p = ∏ p ∈ P_Y, g p := fun g => by
    rw [← hPY_eq]; exact (Finset.prod_biUnion fun i₁ _ i₂ _ hij => bpY.hdisj hij).symm
  have hbi_B : ∀ g : ℕ → ℝ, ∏ j : bpB.ι, ∏ p ∈ bpB.P j, g p = ∏ p ∈ P_B, g p := fun g => by
    rw [← hPB_eq]; exact (Finset.prod_biUnion fun j₁ _ j₂ _ hij => bpB.hdisj hij).symm
  rw [hbi_S, hbi_W, hbi_Y, hbi_Y] at hprodY_bd
  rw [hbi_B] at hprodB_bd
  have hss_eq_prod : ∏ p ∈ P_Y, singSeries5_factor m'' p = ∏ p ∈ P_Y, singSeries5_factor m p :=
    Finset.prod_congr rfl fun p hp => hss_swap p (Finset.mem_union_left _ hp)
  have hss_le : ∏ p ∈ P_Y, singSeries5_factor m'' p ≤ singSeries5 m := by
    rw [hss_eq_prod]
    exact prod_singSeries5_factor_le_singSeries5 m hm_pos P_Y fun p hp => by
      have hf := Finset.mem_filter.mp hp; exact ⟨hf.2, (Finset.mem_Ico.mp hf.1).1⟩
  have hPY_nn : 0 ≤ ∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4 := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) 4
  have hPB_nn : 0 ≤ ∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2 := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hY5.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact pow_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) 2
  have hS_nn : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (hS_sub hp)).1).1
    exact div_nonneg (pow_nonneg (inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)) 4) (by positivity)
  have hW_nn : 0 ≤ ∏ p ∈ (P_Y ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹ := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).1).1).1
    exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
  have herr_nn : 0 ≤ (1 : ℝ) + 1 / 10 ^ 10 := by norm_num
  have hY_comb : (∏ i : bpY.ι, crtBlkY bpY S P_W m'' i) ≤
      (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) *
      (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      (∏ p ∈ (P_Y ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) *
      singSeries5 m * (1 + 1 / 10 ^ 10) :=
    hprodY_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hss_le (mul_nonneg (mul_nonneg hPY_nn hS_nn) hW_nn))
      herrY_bd (Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (mul_nonneg (by norm_num) (by split_ifs <;> positivity)))
      (mul_nonneg (mul_nonneg (mul_nonneg hPY_nn hS_nn) hW_nn) (by linarith [one_le_singSeries5 m])))
  have hB_comb : (∏ j : bpB.ι, crtBlkB bpB m'' j) ≤
      (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2) * (1 + 1 / 10 ^ 11) :=
    hprodB_bd.trans (mul_le_mul_of_nonneg_left herrB_bd hPB_nn)
  have hY_B : (∏ i : bpY.ι, crtBlkY bpY S P_W m'' i) * (∏ j : bpB.ι, crtBlkB bpB m'' j) ≤
      (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) * (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2) *
      (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      (∏ p ∈ (P_Y ∩ P_W) \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m *
      (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) := by
    have hmul := mul_le_mul hY_comb hB_comb (Finset.prod_nonneg fun j _ => (global_crt_blkB_le bpB hSumB m'' j).1)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hPY_nn hS_nn) hW_nn) (by linarith [one_le_singSeries5 m])) herr_nn)
    have hre : ∀ a b c d e f g : ℝ, (a * b * c * d * e) * (f * g) = a * f * b * c * d * e * g :=
      fun _ _ _ _ _ _ _ => by ring
    exact hmul.trans_eq (hre _ _ _ _ _ _ _)
  have hfinal := mul_le_mul_of_nonneg_left hY_B (div_nonneg (Nat.cast_nonneg (U - L)) (by norm_num : (0 : ℝ) ≤ 18))
  have hassoc : ∀ k a b c d s e1 e2 : ℝ, k * (a * b * c * d * s * e1 * e2) =
      k * a * b * c * d * s * e1 * e2 := fun _ _ _ _ _ _ _ _ => by ring
  exact h1.trans (add_le_add (hfinal.trans_eq (hassoc _ _ _ _ _ _ _ _)) le_rfl)

private lemma chenBrunPart23_hSum
    (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (lo hi : ℕ) (hlo5 : 5 ≤ lo) (hlohi : lo ≤ hi)
    (i : (chenBrunPart23 K₀ hK₀ hMK lo hi hlo5 hlohi).ι) :
    ∑ p ∈ (chenBrunPart23 K₀ hK₀ hMK lo hi hlo5 hlohi).P i, (1 : ℝ) / p ≤ 1 / 2 := by
  have h1 := (chenBrunPart23 K₀ hK₀ hMK lo hi hlo5 hlohi).hblock_sum i
  refine h1.trans ?_
  change Sum.casesOn (motive := fun _ => ℝ) i (fun q => (1 : ℝ) / (q : ℕ))
    (fun j => ((2 * ((j : ℕ) + 1) - 2 * (j : ℕ) : ℕ) : ℝ) / 4) ≤ 1 / 2
  rcases i with q | j
  · have hq5 : (5 : ℝ) ≤ ((q : ℕ) : ℝ) := by
      have hm := (Finset.mem_Ico.mp (Finset.mem_filter.mp q.prop).1).1
      exact_mod_cast hlo5.trans hm
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · have hdiff : 2 * ((j : ℕ) + 1) - 2 * (j : ℕ) = 2 := by omega
    simp only [hdiff]; norm_num

private lemma chenBrunPart23_herr
    (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (lo hi : ℕ) (hlo5 : 5 ≤ lo) (hlohi : lo ≤ hi)
    {c : ℝ} (hc0 : 0 ≤ c) (hc16 : c ≤ 16) :
    let bp := chenBrunPart23 K₀ hK₀ hMK lo hi hlo5 hlohi
    ∏ i : bp.ι, (1 + c * (if (bp.P i).card ≤ 1 ∧ 6 ≤ bp.r i then 0
      else 120 * (2 : ℝ) ^ (2 * bp.r i + 1) / (((2 * bp.r i + 1).factorial : ℕ) : ℝ))) ≤
      1 + c * (1 / 10 ^ 12) := by
  intro bp
  have hr_eq : ∀ j : Fin _, bp.r (Sum.inr j) = 11 + j.val := fun _ => rfl
  let term : bp.ι → ℝ := fun i =>
    c * (if (bp.P i).card ≤ 1 ∧ 6 ≤ bp.r i then 0
      else 120 * (2 : ℝ) ^ (2 * bp.r i + 1) / (((2 * bp.r i + 1).factorial : ℕ) : ℝ))
  have hterm_nn : ∀ i, 0 ≤ term i := fun i =>
    mul_nonneg hc0 (by split_ifs <;> positivity)
  have hprod_exp : ∏ i : bp.ι, (1 + term i) ≤ Real.exp (∑ i : bp.ι, term i) := by
    calc ∏ i : bp.ι, (1 + term i) ≤ ∏ i : bp.ι, Real.exp (term i) :=
          prod_le_prod_nn Finset.univ (fun i => 1 + term i) (fun i => Real.exp (term i))
            (fun i _ => by linarith [hterm_nn i])
            (fun i _ => by linarith [Real.add_one_le_exp (term i)])
      _ = Real.exp (∑ i : bp.ι, term i) := (Real.exp_sum Finset.univ term).symm
  have hinl_zero : ∀ q, term (Sum.inl q) = 0 := fun q => by
    have hP_eq : bp.P (Sum.inl q) = {(q : ℕ)} := rfl
    have hr_q : bp.r (Sum.inl q) = 6 := rfl
    have hcond : (bp.P (Sum.inl q)).card ≤ 1 ∧ 6 ≤ bp.r (Sum.inl q) := by
      rw [hP_eq, hr_q]; simp
    simp only [term, hcond, and_self, ↓reduceIte, mul_zero]
  let a : ℕ → ℝ := fun k => 120 * (2 : ℝ) ^ (2 * (11 + k) + 1) / (((2 * (11 + k) + 1).factorial : ℕ) : ℝ)
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by dsimp [a]; positivity
  have ha_step : ∀ k, a (k + 1) ≤ (1 / 2 : ℝ) * a k := fun k => by
    have hf_pos : (0 : ℝ) < ((2 * (11 + k) + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1 : (0 : ℝ) < ((2 * (11 + k) + 1 + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((2 * (11 + k) + 1 + 2 : ℕ) : ℝ) := by positivity
    have hden : (8 : ℝ) ≤ ((2 * (11 + k) + 1 + 2 : ℕ) : ℝ) * ((2 * (11 + k) + 1 + 1 : ℕ) : ℝ) := by
      have ha1 : (24 : ℝ) ≤ ((2 * (11 + k) + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 24 ≤ 2 * (11 + k) + 1 + 1)
      have ha2 : (25 : ℝ) ≤ ((2 * (11 + k) + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 25 ≤ 2 * (11 + k) + 1 + 2)
      nlinarith
    have hdiv_le : (4 : ℝ) / (((2 * (11 + k) + 1 + 2 : ℕ) : ℝ) * ((2 * (11 + k) + 1 + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos h2 h1) (by norm_num)]; linarith
    have heq : a (k + 1) =
        ((4 : ℝ) / (((2 * (11 + k) + 1 + 2 : ℕ) : ℝ) * ((2 * (11 + k) + 1 + 1 : ℕ) : ℝ))) * a k := by
      dsimp [a]
      rw [show 2 * (11 + (k + 1)) + 1 = (2 * (11 + k) + 1) + 2 by omega]
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_add]
      field_simp [hf_pos.ne', h1.ne', h2.ne']
      norm_num
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiv_le (ha_nn k)
  have ha_le : ∀ k, a k ≤ (1 / 2 : ℝ) ^ k * a 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        calc a (k + 1) ≤ (1 / 2 : ℝ) * a k := ha_step k
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * a 0) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * a 0 := by rw [pow_succ']; ring
  have ha0_le : a 0 ≤ 4 / 10 ^ 14 := by
    dsimp [a]; norm_num [Nat.factorial]
  have hinr_le : ∀ j, term (Sum.inr j) ≤ c * ((1 / 2 : ℝ) ^ j.val * (4 / 10 ^ 14)) := fun j => by
    dsimp [term]
    rw [hr_eq j]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    by_cases hcond : (bp.P (Sum.inr j)).card ≤ 1 ∧ 6 ≤ 11 + j.val
    · simp only [ite_eq_left hcond]
      exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) (by norm_num : (0 : ℝ) ≤ 4 / 10 ^ 14)
    · simp only [ite_eq_right hcond]
      exact (ha_le j.val).trans (mul_le_mul_of_nonneg_left ha0_le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _))
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := fun n => by
    have hsum_eq : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ']; ring
    rw [hsum_eq n]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) _
    linarith
  have hsum_term : ∑ i : bp.ι, term i ≤ c * (8 / 10 ^ 14) := by
    have hsum_split : ∑ i : bp.ι, term i = (∑ q, term (Sum.inl q)) + ∑ j, term (Sum.inr j) := by
      change ∑ i : _ ⊕ _, term i = _
      exact Fintype.sum_sum_type _
    rw [hsum_split]
    have h0 : ∑ q, term (Sum.inl q) = 0 := Finset.sum_eq_zero fun q _ => hinl_zero q
    rw [h0, zero_add]
    calc ∑ j, term (Sum.inr j)
        ≤ ∑ j, c * ((1 / 2 : ℝ) ^ j.val * (4 / 10 ^ 14)) := Finset.sum_le_sum fun j _ => hinr_le j
      _ = c * (4 / 10 ^ 14) * ∑ j : Fin _, (1 / 2 : ℝ) ^ j.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ c * (4 / 10 ^ 14) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Fin.sum_univ_eq_sum_range]; exact hgeom _
      _ = c * (8 / 10 ^ 14) := by ring
  set t := ∑ i : bp.ι, term i
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun i _ => hterm_nn i
  have ht_half : t ≤ 1 / 2 := hsum_term.trans (by nlinarith)
  have hexp_le : Real.exp t ≤ 1 + 2 * t := by
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hpos : 0 < 1 - t := by linarith
    calc Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - t)⁻¹ := inv_anti₀ hpos h1
      _ ≤ 1 + 2 * t := by
          rw [inv_le_iff_one_le_mul₀' hpos]
          nlinarith [sq_nonneg t]
  have h2_le : 1 + 2 * t ≤ 1 + c * (1 / 10 ^ 12) := by
    have : 2 * (c * (8 / 10 ^ 14)) ≤ c * (1 / 10 ^ 12) := by nlinarith
    linarith [hsum_term]
  exact hprod_exp.trans (hexp_le.trans h2_le)


private lemma elementary_le_sum_pow_div_fact {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) (k : ℕ) :
    ErdosStraus.RoughEstimates.elementary s f k ≤ (∑ x ∈ s, f x) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero => simp [ErdosStraus.RoughEstimates.elementary, Finset.powersetCard_zero]
  | succ k ih =>
      have hstep : ((k + 1 : ℕ) : ℝ) * ErdosStraus.RoughEstimates.elementary s f (k + 1) ≤
          (∑ x ∈ s, f x) * ErdosStraus.RoughEstimates.elementary s f k := by
        dsimp [ErdosStraus.RoughEstimates.elementary]
        have hlhs : ((k + 1 : ℕ) : ℝ) * ∑ u ∈ s.powersetCard (k + 1), ∏ x ∈ u, f x =
            ∑ u ∈ s.powersetCard (k + 1), ∑ x ∈ u, (f x * ∏ y ∈ u.erase x, f y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hcard := (Finset.mem_powersetCard.mp hu).2
          have hin : ∀ x ∈ u, f x * ∏ y ∈ u.erase x, f y = ∏ y ∈ u, f y := fun x hx =>
            Finset.mul_prod_erase u f hx
          rw [Finset.sum_congr rfl hin, Finset.sum_const, hcard, nsmul_eq_mul]
        have hrhs : (∑ x ∈ s, f x) * ∑ v ∈ s.powersetCard k, ∏ y ∈ v, f y =
            ∑ v ∈ s.powersetCard k, ∑ x ∈ s, f x * ∏ y ∈ v, f y := by
          rw [mul_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [hlhs, hrhs]
        have hbij : ∑ u ∈ s.powersetCard (k + 1), ∑ x ∈ u, (f x * ∏ y ∈ u.erase x, f y) =
            ∑ v ∈ s.powersetCard k, ∑ x ∈ s \ v, (f x * ∏ y ∈ v, f y) := by
          simp_rw [Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
          · rintro ⟨u, x⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
            refine ⟨⟨fun y hy => hp.1.1 (Finset.erase_subset x u hy), ?_⟩, hp.1.1 hp.2, Finset.notMem_erase x u⟩
            rw [Finset.card_erase_of_mem hp.2, hp.1.2]; omega
          · rintro ⟨u₁, x₁⟩ hp₁ ⟨u₂, x₂⟩ hp₂ h_eq
            simp only [Finset.mem_sigma] at hp₁ hp₂
            have hx : x₁ = x₂ := congrArg Sigma.snd h_eq
            have hu_eq : u₁.erase x₁ = u₂.erase x₂ := congrArg Sigma.fst h_eq
            have h1 := Finset.insert_erase hp₁.2
            have h2 := Finset.insert_erase hp₂.2
            have hu_eq' : u₁.erase x₁ = u₂.erase x₁ := hu_eq.trans (congrArg _ hx.symm)
            have hu : u₁ = u₂ := by rw [← h1, ← h2, hu_eq', hx]
            exact Sigma.ext hu (heq_of_eq hx)
          · rintro ⟨v, x⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp
            refine ⟨⟨insert x v, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset_iff.mpr ⟨hp.2.1, hp.1.1⟩, by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩,
              Finset.mem_insert_self x v⟩, ?_⟩
            simp only [Finset.erase_insert hp.2.2]
          · rintro ⟨u, x⟩ _; rfl
        rw [hbij]
        refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ => ?_
        exact mul_nonneg (hf x hx) (Finset.prod_nonneg fun y hy => hf y ((Finset.mem_powersetCard.mp hv).1 hy))
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hsum_nn : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hf
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))), Nat.factorial_succ, Nat.cast_mul]
      calc ErdosStraus.RoughEstimates.elementary s f (k + 1) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
          = (((k + 1 : ℕ) : ℝ) * ErdosStraus.RoughEstimates.elementary s f (k + 1)) * (k.factorial : ℝ) := by ring
        _ ≤ ((∑ x ∈ s, f x) * ErdosStraus.RoughEstimates.elementary s f k) * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
        _ = (∑ x ∈ s, f x) * (ErdosStraus.RoughEstimates.elementary s f k * (k.factorial : ℝ)) := by ring
        _ ≤ (∑ x ∈ s, f x) * (∑ x ∈ s, f x) ^ k :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp ih) hsum_nn
        _ = (∑ x ∈ s, f x) ^ (k + 1) := (pow_succ' _ _).symm

private lemma sum_nonempty_powerset_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (_hsum : ∑ i, x i ≤ 1 / 2) :
    (∑ W ∈ (Finset.univ : Finset ι).powerset with W.Nonempty, ∏ i ∈ W, x i ≤
      (∑ i, x i) * Real.exp (∑ i, x i)) ∧
    (∑ j : ι, ∑ V ∈ ((Finset.univ : Finset ι).erase j).powerset, ∏ i ∈ insert j V, x i ≤
      (∑ i, x i) * Real.exp (∑ i, x i)) := by
  have h1p : ∀ i, 1 + x i ≤ Real.exp (x i) := fun i => by linarith [Real.add_one_le_exp (x i)]
  have hprod_le : ∏ i : ι, (1 + x i) ≤ Real.exp (∑ i, x i) := by
    calc ∏ i : ι, (1 + x i) ≤ ∏ i : ι, Real.exp (x i) :=
          prod_le_prod_nn Finset.univ (fun i => 1 + x i) (fun i => Real.exp (x i))
            (fun i _ => by linarith [hx i]) fun i _ => h1p i
      _ = Real.exp (∑ i, x i) := (Real.exp_sum _ _).symm
  have hL : ∑ j : ι, ∑ V ∈ ((Finset.univ : Finset ι).erase j).powerset, ∏ i ∈ insert j V, x i ≤
      (∑ i, x i) * Real.exp (∑ i, x i) := by
    have hterm : ∀ j : ι, ∑ V ∈ ((Finset.univ : Finset ι).erase j).powerset, ∏ i ∈ insert j V, x i ≤
        x j * Real.exp (∑ i, x i) := fun j => by
      have hinj : ∀ V ∈ ((Finset.univ : Finset ι).erase j).powerset,
          ∏ i ∈ insert j V, x i = x j * ∏ i ∈ V, x i := fun V hV => by
        have hnot : j ∉ V := fun hj => (Finset.notMem_erase j Finset.univ) ((Finset.mem_powerset.mp hV) hj)
        exact Finset.prod_insert hnot
      rw [Finset.sum_congr rfl hinj, ← Finset.mul_sum]
      have hpow : ∑ V ∈ ((Finset.univ : Finset ι).erase j).powerset, ∏ i ∈ V, x i =
          ∏ i ∈ Finset.univ.erase j, (1 + x i) := by
        rw [Finset.prod_one_add]
      rw [hpow]
      have hle_all : ∏ i ∈ Finset.univ.erase j, (1 + x i) ≤ ∏ i : ι, (1 + x i) := by
        calc ∏ i ∈ Finset.univ.erase j, (1 + x i)
            ≤ (1 + x j) * ∏ i ∈ Finset.univ.erase j, (1 + x i) :=
              le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => by linarith [hx i]) (by linarith [hx j])
          _ = ∏ i : ι, (1 + x i) := Finset.mul_prod_erase (Finset.univ : Finset ι) (fun i => 1 + x i) (Finset.mem_univ j)
      exact mul_le_mul_of_nonneg_left (hle_all.trans hprod_le) (hx j)
    calc ∑ j : ι, ∑ V ∈ ((Finset.univ : Finset ι).erase j).powerset, ∏ i ∈ insert j V, x i
        ≤ ∑ j : ι, x j * Real.exp (∑ i, x i) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ i, x i) * Real.exp (∑ i, x i) := (Finset.sum_mul _ _ _).symm
  have hU : ∑ W ∈ (Finset.univ : Finset ι).powerset with W.Nonempty, ∏ i ∈ W, x i ≤
      ∑ j : ι, ∑ V ∈ ((Finset.univ : Finset ι).erase j).powerset, ∏ i ∈ insert j V, x i := by
    have hsum_eq : ∑ j : ι, ∑ V ∈ ((Finset.univ : Finset ι).erase j).powerset, ∏ i ∈ insert j V, x i =
        ∑ W ∈ (Finset.univ : Finset ι).powerset with W.Nonempty, (W.card : ℝ) * ∏ i ∈ W, x i := by
      rw [Finset.sum_sigma']
      have hlhs_part : ∑ W ∈ (Finset.univ : Finset ι).powerset with W.Nonempty, (W.card : ℝ) * ∏ i ∈ W, x i =
          ∑ p ∈ Finset.sigma ((Finset.univ : Finset ι).powerset.filter Finset.Nonempty) (fun W => W), ∏ i ∈ p.1, x i := by
        rw [← Finset.sum_sigma' (s := (Finset.univ : Finset ι).powerset.filter Finset.Nonempty) (t := fun W => W)
          (f := fun W _ => ∏ i ∈ W, x i)]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hlhs_part]
      refine Finset.sum_bij (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨j, V⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
        exact ⟨⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_univ j, fun z hz => Finset.mem_univ z⟩,
          Finset.insert_nonempty j V⟩, Finset.mem_insert_self j V⟩
      · rintro ⟨j₁, V₁⟩ hp₁ ⟨j₂, V₂⟩ hp₂ h_eq
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
        have hj : j₁ = j₂ := congrArg Sigma.snd h_eq
        have hW : insert j₁ V₁ = insert j₂ V₂ := congrArg Sigma.fst h_eq
        have hj1_not : j₁ ∉ V₁ := fun h => (Finset.notMem_erase j₁ Finset.univ) (hp₁.2 h)
        have hj2_not : j₂ ∉ V₂ := fun h => (Finset.notMem_erase j₂ Finset.univ) (hp₂.2 h)
        have hV : V₁ = V₂ := by
          rw [← Finset.erase_insert hj1_not, ← Finset.erase_insert hj2_not, hW, hj]
        cases hj; subst hV; rfl
      · rintro ⟨W, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hp
        refine ⟨⟨j, W.erase j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j,
          Finset.mem_powerset.mpr fun z hz => Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hz).1, Finset.mem_univ z⟩⟩, ?_⟩
        simp only [Finset.insert_erase hp.2]
      · rintro ⟨j, V⟩ _; rfl
    rw [hsum_eq]
    refine Finset.sum_le_sum fun W hW => ?_
    have hW_ne := (Finset.mem_filter.mp hW).2
    have hcard1 : (1 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hW_ne
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hx i) hcard1
  exact ⟨hU.trans hL, hL⟩

private lemma truncation_even_ind_le
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ s, w x = 0 ∨ w x = 1) (r : ℕ) :
    ∏ x ∈ s, (1 - w x) ≤ truncation s w (2 * r) := by
  by_cases h0 : ∀ x ∈ s, w x = 0
  · have hprod1 : ∏ x ∈ s, (1 - w x) = 1 := Finset.prod_eq_one fun x hx => by rw [h0 x hx, sub_zero]
    have htr1 : truncation s w (2 * r) = 1 := by
      dsimp [truncation, elementary]
      have h0_mem : 0 ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
      rw [Finset.sum_eq_single 0]
      · simp [Finset.powersetCard_zero]
      · intro k _ hk0
        have heq0 : ∀ u ∈ s.powersetCard k, ∏ x ∈ u, w x = 0 := fun u hu => by
          have hne : u.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hu).2]; omega)
          obtain ⟨x, hx⟩ := hne
          exact Finset.prod_eq_zero hx (h0 x ((Finset.mem_powersetCard.mp hu).1 hx))
        rw [Finset.sum_eq_zero heq0, mul_zero]
      · intro h; exact absurd h0_mem h
    rw [hprod1, htr1]
  · push Not at h0
    obtain ⟨x₀, hx0_mem, hx0_ne⟩ := h0
    have hx0_1 : w x₀ = 1 := (hw x₀ hx0_mem).resolve_left hx0_ne
    have hprod0 : ∏ x ∈ s, (1 - w x) = 0 := Finset.prod_eq_zero hx0_mem (by rw [hx0_1, sub_self])
    rw [hprod0]
    exact truncation_even_nonneg s w hw r

private lemma modelNorm5_Ymid_Zcram_cancel (Y Z : ℕ) (hY : 20000 ≤ Y) (hYZ : Y ≤ Z + 1) :
    (modelNorm5 Y) ^ 2 * (modelNorm5 Z) ^ 2 *
      (∏ p ∈ (Finset.Ico 5 Y).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 4) *
      (∏ p ∈ (Finset.Ico Y (Z + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 2) ≤ 10002 / 10000 := by
  set P_Y := (Finset.Ico 5 Y).filter Nat.Prime
  set P_B := (Finset.Ico Y (Z + 1)).filter Nat.Prime
  have h5Y : 5 ≤ Y := by omega
  have hprimesZ : primes5 Z = P_Y ∪ P_B := by
    ext p; simp only [primes5, P_Y, P_B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    by_cases hp : Nat.Prime p
    · simp [hp]; omega
    · simp [hp]
  have hPYB_disj : Disjoint P_Y P_B := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
    omega
  have hpos_Y : 0 < ∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2 := Finset.prod_pos fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact pow_pos (by rw [sub_pos, div_lt_one (by linarith)]; linarith) 2
  have hpos_B : 0 < ∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2 := Finset.prod_pos fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5Y.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    exact pow_pos (by rw [sub_pos, div_lt_one (by linarith)]; linarith) 2
  have hmZ_eq2 : (modelNorm5 Z) ^ 2 =
      (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)⁻¹ * (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2)⁻¹ := by
    dsimp [modelNorm5]
    rw [hprimesZ, Finset.prod_union hPYB_disj, mul_inv, mul_pow, inv_pow, inv_pow,
        ← Finset.prod_pow, ← Finset.prod_pow]
    simp only [one_div]
  have h4_eq : (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) =
      (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2) * (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by ring
  by_cases hYp : Nat.Prime Y
  · have hprimesY : primes5 Y = insert Y P_Y := by
      ext p; simp only [primes5, P_Y, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, hlt⟩, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h5Y, le_rfl⟩, hYp⟩
        · exact ⟨⟨h1, h2.le⟩, hp⟩
    have hY_nmem : Y ∉ P_Y := fun h => by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2; omega
    have h_prod_sq : ((∏ x ∈ P_Y, (1 - (x : ℝ)⁻¹))⁻¹) ^ 2 =
        (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)⁻¹ := by
      rw [inv_pow, ← Finset.prod_pow]; simp only [one_div]
    have hmY_eq : (modelNorm5 Y) ^ 2 =
        (1 - (1 : ℝ) / Y)⁻¹ ^ 2 * (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)⁻¹ := by
      dsimp [modelNorm5]
      rw [hprimesY, Finset.prod_insert hY_nmem, mul_inv, mul_pow, h_prod_sq]
      simp only [one_div]
    rw [hmY_eq, hmZ_eq2, h4_eq]
    have hcancel :
        ((1 - (1 : ℝ) / Y)⁻¹ ^ 2 * (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)⁻¹) *
            ((∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)⁻¹ * (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2)⁻¹) *
            ((∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2) * (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)) *
            (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2) =
          (1 - (1 : ℝ) / Y)⁻¹ ^ 2 := by
      field_simp [hpos_Y.ne', hpos_B.ne']
    rw [hcancel]
    exact inv_one_sub_prime_pow2_le hY
  · have hprimesY : primes5 Y = P_Y := by
      ext p; simp only [primes5, P_Y, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact absurd hp hYp
        · exact ⟨⟨h1, hlt⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, h2.le⟩, hp⟩
    have hmY_eq : (modelNorm5 Y) ^ 2 = (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)⁻¹ := by
      dsimp [modelNorm5]; rw [hprimesY, inv_pow, ← Finset.prod_pow]; simp only [one_div]
    rw [hmY_eq, hmZ_eq2, h4_eq]
    have hcancel :
        (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)⁻¹ *
            ((∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)⁻¹ * (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2)⁻¹) *
            ((∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2) * (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 2)) *
            (∏ p ∈ P_B, (1 - (1 : ℝ) / p) ^ 2) = 1 := by
      field_simp [hpos_Y.ne', hpos_B.ne']
    rw [hcancel]; norm_num

private lemma choices_iota_bound
    (K_S N : ℕ) (Y iotaS : ℝ)
    (hN2 : 2 ≤ N)
    (hY_le : Y ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))
    (hY_ge : 5 ≤ Y)
    (hiota_le : iotaS ≤ (K_S : ℝ) + (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) + 4) :
    iotaS ≤ ((K_S : ℝ) + 1004) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hN2R]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [h2N1]
  have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
  have hlog_le : (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) ≤ 4 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
    have hpow : ((2 : ℝ) ^ Nat.log 2 (max 1 (Nat.floor Y))) ≤ Y := by
      have h1 : (Nat.pow 2 (Nat.log 2 (max 1 (Nat.floor Y))) : ℕ) ≤ max 1 (Nat.floor Y) :=
        Nat.pow_log_le_self 2 (by positivity : max 1 (Nat.floor Y) ≠ 0)
      have hfl : (Nat.floor Y : ℝ) ≤ Y := Nat.floor_le (by linarith only [hY_ge])
      have h1R : ((2 : ℝ) ^ Nat.log 2 (max 1 (Nat.floor Y))) ≤ max (1 : ℝ) (Nat.floor Y : ℝ) := by
        exact_mod_cast h1
      exact h1R.trans (max_le (by linarith only [hY_ge]) hfl)
    have h1 : (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) * Real.log 2 ≤ Real.log Y := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have h2 : Real.log Y ≤ Real.log (2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) :=
      Real.log_le_log (by linarith only [hY_ge]) hY_le
    have hlt := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) (by norm_num : (0 : ℝ) < 1 / 1000)
    have hlog2_lt : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hlog_bd : Real.log (2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow h2N_pos]
      have hlt' : Real.log (2 * (N : ℝ)) ≤ 1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
        calc Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) / (1 / 1000 : ℝ) := hlt
          _ = 1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by ring
      have hmul : (55 / 1000000 : ℝ) * Real.log (2 * (N : ℝ)) ≤
          (55 / 1000000 : ℝ) * (1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlt' (by norm_num)
      linarith only [hlog2_lt, hr1, hmul]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hm : (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) * (1 / 2) ≤
        (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
    linarith only [hm, h1, h2, hlog_bd]
  have hm1 : ((K_S : ℝ) + 4) * 1 ≤ ((K_S : ℝ) + 4) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left hr1 (by positivity)
  have h8 : ((K_S : ℝ) + 8) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) ≤
      ((K_S : ℝ) + 1004) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith only [hiota_le, hlog_le, hm1, h8]

private lemma choices_iota_bound_2
    (K_S N : ℕ) (Y iotaS : ℝ)
    (hN2 : 2 ≤ N)
    (hY_le : Y ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))
    (hY_ge : 5 ≤ Y)
    (hiota_le : iotaS ≤ (K_S : ℝ) + 2 * (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) + 10) :
    iotaS ≤ ((K_S : ℝ) + 1004) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hN2R]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [h2N1]
  have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
  have hlog_le : (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) ≤ 4 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
    have hpow : ((2 : ℝ) ^ Nat.log 2 (max 1 (Nat.floor Y))) ≤ Y := by
      have h1 : (Nat.pow 2 (Nat.log 2 (max 1 (Nat.floor Y))) : ℕ) ≤ max 1 (Nat.floor Y) :=
        Nat.pow_log_le_self 2 (by positivity : max 1 (Nat.floor Y) ≠ 0)
      have hfl : (Nat.floor Y : ℝ) ≤ Y := Nat.floor_le (by linarith only [hY_ge])
      have h1R : ((2 : ℝ) ^ Nat.log 2 (max 1 (Nat.floor Y))) ≤ max (1 : ℝ) (Nat.floor Y : ℝ) := by
        exact_mod_cast h1
      exact h1R.trans (max_le (by linarith only [hY_ge]) hfl)
    have h1 : (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) * Real.log 2 ≤ Real.log Y := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have h2 : Real.log Y ≤ Real.log (2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) :=
      Real.log_le_log (by linarith only [hY_ge]) hY_le
    have hlt := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) (by norm_num : (0 : ℝ) < 1 / 1000)
    have hlog2_lt : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hlog_bd : Real.log (2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow h2N_pos]
      have hlt' : Real.log (2 * (N : ℝ)) ≤ 1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
        calc Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) / (1 / 1000 : ℝ) := hlt
          _ = 1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by ring
      have hmul : (55 / 1000000 : ℝ) * Real.log (2 * (N : ℝ)) ≤
          (55 / 1000000 : ℝ) * (1000 * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlt' (by norm_num)
      linarith only [hlog2_lt, hr1, hmul]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hm : (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) * (1 / 2) ≤
        (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_ge (Nat.cast_nonneg _)
    linarith only [hm, h1, h2, hlog_bd]
  have hm1 : ((K_S : ℝ) + 10) * 1 ≤ ((K_S : ℝ) + 10) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left hr1 (by positivity)
  have h18 : ((K_S : ℝ) + 18) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) ≤
      ((K_S : ℝ) + 1004) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith only [hiota_le, hlog_le, hm1, h18]

private lemma choices_pow_rpow_le
    (N : ℕ) (k : ℕ) (c C B Y a : ℝ)
    (hC : 0 < C) (h2N_pos : 0 < 2 * (N : ℝ))
    (hY0 : 0 ≤ Y) (hY : Y ≤ B * (2 * (N : ℝ)) ^ a)
    (hc : c ≤ C * Y ^ k) :
    c ≤ C * B ^ k * (2 * (N : ℝ)) ^ (a * (k : ℝ)) := by
  have hp1 : Y ^ k ≤ (B * (2 * (N : ℝ)) ^ a) ^ k := pow_le_pow_left₀ hY0 hY k
  have hp2 : (B * (2 * (N : ℝ)) ^ a) ^ k = B ^ k * (2 * (N : ℝ)) ^ (a * (k : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ a) k, ← Real.rpow_mul h2N_pos.le]
  calc c ≤ C * Y ^ k := hc
    _ ≤ C * (B ^ k * (2 * (N : ℝ)) ^ (a * (k : ℝ))) := mul_le_mul_of_nonneg_left (hp1.trans hp2.le) hC.le
    _ = C * B ^ k * (2 * (N : ℝ)) ^ (a * (k : ℝ)) := by ring

private lemma choices_pow_rpow_pow
    (N : ℕ) (k m : ℕ) (c C B Y a : ℝ)
    (hC : 0 < C) (h2N_pos : 0 < 2 * (N : ℝ))
    (hY0 : 0 ≤ Y) (hY : Y ≤ B * (2 * (N : ℝ)) ^ a)
    (hc0 : 0 ≤ c) (hc : c ≤ C * Y ^ k) :
    c ^ m ≤ (C * B ^ k) ^ m * (2 * (N : ℝ)) ^ ((a * (k : ℝ)) * (m : ℝ)) := by
  have h1 := choices_pow_rpow_le N k c C B Y a hC h2N_pos hY0 hY hc
  have hm := pow_le_pow_left₀ hc0 h1 m
  rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (a * (k : ℝ))) m, ← Real.rpow_mul h2N_pos.le] at hm
  exact hm

private lemma choices_prod_combine
    (C1 C2 C3 C4 C_tot N x1 x2 x3 x4 x5 r1 r2 r3 r4 r5 : ℝ)
    (hC : C_tot = C1 * C2 * C3 * C4 * 9)
    (hCpos : 0 ≤ C_tot)
    (hx_pos : 0 < 2 * N)
    (hcr1 : 0 ≤ C1 * r1) (h1 : x1 ≤ C1 * r1)
    (hx2 : 0 ≤ x2) (hcr2 : 0 ≤ C2 * r2) (h2 : x2 ≤ C2 * r2)
    (hx3 : 0 ≤ x3) (hcr3 : 0 ≤ C3 * r3) (h3 : x3 ≤ C3 * r3)
    (hx4 : 0 ≤ x4) (hcr4 : 0 ≤ C4 * r4) (h4 : x4 ≤ C4 * r4)
    (hx5 : 0 ≤ x5) (h5 : x5 ≤ 9 * r5)
    (hr : r1 * r2 * r3 * r4 * r5 ≤ (2 * N) ^ (1 / 2 : ℝ))
    (hbig : 2 * 10 ^ 20 * C_tot ≤ (2 * N) ^ (1 / 2 : ℝ)) :
    x1 * x2 * x3 * x4 * x5 ≤ (1 / 10 ^ 20 : ℝ) * N := by
  have h12 : x1 * x2 ≤ (C1 * r1) * (C2 * r2) := mul_le_mul h1 h2 hx2 hcr1
  have h123 : x1 * x2 * x3 ≤ (C1 * r1) * (C2 * r2) * (C3 * r3) :=
    mul_le_mul h12 h3 hx3 (mul_nonneg hcr1 hcr2)
  have h1234 : x1 * x2 * x3 * x4 ≤ (C1 * r1) * (C2 * r2) * (C3 * r3) * (C4 * r4) :=
    mul_le_mul h123 h4 hx4 (mul_nonneg (mul_nonneg hcr1 hcr2) hcr3)
  have h12345 : x1 * x2 * x3 * x4 * x5 ≤ (C1 * r1) * (C2 * r2) * (C3 * r3) * (C4 * r4) * (9 * r5) :=
    mul_le_mul h1234 h5 hx5 (mul_nonneg (mul_nonneg (mul_nonneg hcr1 hcr2) hcr3) hcr4)
  have hrhs : (C1 * r1) * (C2 * r2) * (C3 * r3) * (C4 * r4) * (9 * r5) =
      C_tot * (r1 * r2 * r3 * r4 * r5) := by rw [hC]; ring
  have hsqrt_sq : (2 * N) ^ (1 / 2 : ℝ) * (2 * N) ^ (1 / 2 : ℝ) = 2 * N := by
    rw [← Real.rpow_add hx_pos]; norm_num
  have hC_half : C_tot ≤ (2 * N) ^ (1 / 2 : ℝ) / (2 * 10 ^ 20) := by linarith only [hbig]
  calc x1 * x2 * x3 * x4 * x5
      ≤ C_tot * (r1 * r2 * r3 * r4 * r5) := h12345.trans_eq hrhs
    _ ≤ C_tot * (2 * N) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hr hCpos
    _ ≤ ((2 * N) ^ (1 / 2 : ℝ) / (2 * 10 ^ 20)) * (2 * N) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hC_half (by positivity)
    _ = ((2 * N) ^ (1 / 2 : ℝ) * (2 * N) ^ (1 / 2 : ℝ)) / (2 * 10 ^ 20) := by ring
    _ = (1 / 10 ^ 20 : ℝ) * N := by rw [hsqrt_sq]; ring

private lemma choices_prod_err_numeric
    (K_S N : ℕ) (CS C23 Y Z iotaS cS cY cB mY mZ : ℝ)
    (hCS : 0 < CS) (hC23 : 0 < C23)
    (hN2 : 2 ≤ N)
    (hY_le : Y ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))
    (hY_ge : 5 ≤ Y)
    (hZ0 : 0 ≤ Z)
    (hZ_le : Z ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1)
    (hmY : 0 ≤ mY) (hmY_le : mY ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ))
    (hmZ : 0 ≤ mZ) (hmZ_le : mZ ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ))
    (hiota_le : iotaS ≤ (K_S : ℝ) + (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) + 4)
    (hcS : 0 ≤ cS) (hcS_le : cS ≤ CS * Y ^ 29)
    (hcY : 0 ≤ cY) (hcY_le : cY ≤ C23 * Y ^ 74)
    (hcB : 0 ≤ cB) (hcB_le : cB ≤ C23 * (Z + 1) ^ 74)
    (hbig : 2 * 10 ^ 20 * (((K_S : ℝ) + 1004) * CS * 2 ^ 29 * (C23 * 2 ^ 74) ^ 4 * (C23 * 3 ^ 74) ^ 2 * 9) ≤
      (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) :
    iotaS * cS * cY ^ 4 * cB ^ 2 * 9 * mY ^ 2 * mZ ^ 2 ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := by
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hN2R]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [h2N1]
  have hiota : iotaS ≤ ((K_S : ℝ) + 1004) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    choices_iota_bound K_S N Y iotaS hN2 hY_le hY_ge hiota_le
  have hS_bd : cS ≤ CS * 2 ^ 29 * (2 * (N : ℝ)) ^ (29 * 55 / 1000000 : ℝ) := by
    have h := choices_pow_rpow_le N 29 cS CS 2 Y (55 / 1000000) hCS h2N_pos
      (by linarith only [hY_ge]) hY_le hcS_le
    simpa only [show (55 / 1000000 : ℝ) * (29 : ℕ) = 29 * 55 / 1000000 by norm_num] using h
  have hY_bd : cY ^ 4 ≤ (C23 * 2 ^ 74) ^ 4 * (2 * (N : ℝ)) ^ (296 * 55 / 1000000 : ℝ) := by
    have h := choices_pow_rpow_pow N 74 4 cY C23 2 Y (55 / 1000000) hC23 h2N_pos
      (by linarith only [hY_ge]) hY_le hcY hcY_le
    simpa only [show ((55 / 1000000 : ℝ) * (74 : ℕ)) * (4 : ℕ) = 296 * 55 / 1000000 by norm_num] using h
  have hB_bd : cB ^ 2 ≤ (C23 * 3 ^ 74) ^ 2 * (2 * (N : ℝ)) ^ (148 * 20 / 10000 : ℝ) := by
    have hrZ1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    have hZ_p1 : Z + 1 ≤ 3 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by linarith only [hrZ1, hZ_le]
    have h := choices_pow_rpow_pow N 74 2 cB C23 3 (Z + 1) (20 / 10000) hC23 h2N_pos
      (by linarith only [hZ0]) hZ_p1 hcB hcB_le
    simpa only [show ((20 / 10000 : ℝ) * (74 : ℕ)) * (2 : ℕ) = 148 * 20 / 10000 by norm_num] using h
  have hm_bd : 9 * mY ^ 2 * mZ ^ 2 ≤ 9 * (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) := by
    have hy2 : mY ^ 2 ≤ ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) ^ 2 := pow_le_pow_left₀ hmY hmY_le 2
    have hz2 : mZ ^ 2 ≤ ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) ^ 2 := pow_le_pow_left₀ hmZ hmZ_le 2
    have hm1 := mul_le_mul hy2 hz2 (by positivity) (by positivity)
    have hr_eq : ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) ^ 2 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) ^ 2 =
        (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) := by
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) 2,
          ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) 2,
          ← Real.rpow_mul h2N_pos.le, ← Real.rpow_mul h2N_pos.le, ← Real.rpow_add h2N_pos,
          show (1 / 10000000 : ℝ) * (2 : ℕ) + (2 / 10000000 : ℝ) * (2 : ℕ) = 6 / 10000000 by norm_num]
    calc 9 * mY ^ 2 * mZ ^ 2 = 9 * (mY ^ 2 * mZ ^ 2) := by ring
      _ ≤ 9 * (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) := mul_le_mul_of_nonneg_left (hm1.trans hr_eq.le) (by norm_num)
  have hexp_le :
      (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) *
        (2 * (N : ℝ)) ^ (29 * 55 / 1000000 : ℝ) *
        (2 * (N : ℝ)) ^ (296 * 55 / 1000000 : ℝ) *
        (2 * (N : ℝ)) ^ (148 * 20 / 10000 : ℝ) *
        (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) ≤
      (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    simp only [← Real.rpow_add h2N_pos]
    exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hmain := choices_prod_combine
    ((K_S : ℝ) + 1004) (CS * 2 ^ 29) ((C23 * 2 ^ 74) ^ 4) ((C23 * 3 ^ 74) ^ 2)
    (((K_S : ℝ) + 1004) * CS * 2 ^ 29 * (C23 * 2 ^ 74) ^ 4 * (C23 * 3 ^ 74) ^ 2 * 9)
    N iotaS cS (cY ^ 4) (cB ^ 2) (9 * mY ^ 2 * mZ ^ 2)
    ((2 * (N : ℝ)) ^ (1 / 1000 : ℝ)) ((2 * (N : ℝ)) ^ (29 * 55 / 1000000 : ℝ))
    ((2 * (N : ℝ)) ^ (296 * 55 / 1000000 : ℝ)) ((2 * (N : ℝ)) ^ (148 * 20 / 10000 : ℝ))
    ((2 * (N : ℝ)) ^ (6 / 10000000 : ℝ))
    (by ring) (by positivity) h2N_pos (by positivity) hiota
    hcS (by positivity) hS_bd (pow_nonneg hcY 4) (by positivity) hY_bd
    (pow_nonneg hcB 2) (by positivity) hB_bd (by positivity) hm_bd hexp_le hbig
  calc iotaS * cS * cY ^ 4 * cB ^ 2 * 9 * mY ^ 2 * mZ ^ 2
      = iotaS * cS * cY ^ 4 * cB ^ 2 * (9 * mY ^ 2 * mZ ^ 2) := by ring
    _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := hmain


private lemma winLo_le_N_eventually : ∀ᶠ N : ℕ in Filter.atTop, winLo N ≤ N := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 99)] with N hN
  dsimp [winLo]
  apply Nat.floor_le_of_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by positivity : 0 < N)
  have h2N : (2 * (N : ℝ)) ^ (99 : ℕ) ≤ (N : ℝ) ^ (100 : ℕ) := by
    have h2 : (2 : ℝ) ^ (99 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (2 * (N : ℝ)) ^ (99 : ℕ) = (2 : ℝ) ^ (99 : ℕ) * (N : ℝ) ^ (99 : ℕ) := by rw [mul_pow]
      _ ≤ (N : ℝ) * (N : ℝ) ^ (99 : ℕ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (N : ℝ) ^ (100 : ℕ) := by ring
  have hr : ((2 * (N : ℝ)) ^ (99 : ℕ)) ^ (1 / 100 : ℝ) ≤ ((N : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h2N (by norm_num)
  have hL : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) = ((2 * (N : ℝ)) ^ (99 : ℕ)) ^ (1 / 100 : ℝ) := by
    rw [← Real.rpow_natCast (2 * (N : ℝ)) 99, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hR : ((N : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 100, ← Real.rpow_mul hN_pos.le]
    norm_num
  linarith only [hr, hL, hR]


private lemma sum_pi_powersetCard_card_le {lo hi : ℕ} (bp : ChenBrunPart lo hi)
    (s : Finset (Finset bp.ι)) :
    ∑ W ∈ s, (W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card ≤
      (ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun (x : Σ W : Finset bp.ι, ∀ i ∈ W, Finset ℕ) (i : bp.ι) =>
      if hi : i ∈ x.1 then x.2 i hi else ∅) ?_ ?_
  · intro x hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_pi] at hx
    dsimp [ErdosStraus.BrunHooley.choices, ErdosStraus.BrunHooley.smallSubsets]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter, Finset.mem_powerset]
    by_cases hi : i ∈ x.1
    · rw [dif_pos hi]
      have hpc := Finset.mem_powersetCard.mp (hx.2 i hi)
      exact ⟨hpc.1, hpc.2.le⟩
    · rw [dif_neg hi]
      exact ⟨Finset.empty_subset _, Nat.zero_le _⟩
  · rintro ⟨W₁, f₁⟩ hx₁ ⟨W₂, f₂⟩ hx₂ h_eq
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_pi] at hx₁ hx₂
    have hW : W₁ = W₂ := by
      ext i
      constructor
      · intro hi₁
        have hne : (if hi : i ∈ W₁ then f₁ i hi else ∅) ≠ ∅ := by
          rw [dif_pos hi₁]
          have hcard := (Finset.mem_powersetCard.mp (hx₁.2 i hi₁)).2
          exact (Finset.card_pos.mp (by omega)).ne_empty
        have heq_i : (if hi : i ∈ W₁ then f₁ i hi else ∅) = (if hi : i ∈ W₂ then f₂ i hi else ∅) :=
          congrFun h_eq i
        rw [heq_i] at hne
        by_contra hi₂
        rw [dif_neg hi₂] at hne
        exact hne rfl
      · intro hi₂
        have hne : (if hi : i ∈ W₂ then f₂ i hi else ∅) ≠ ∅ := by
          rw [dif_pos hi₂]
          have hcard := (Finset.mem_powersetCard.mp (hx₂.2 i hi₂)).2
          exact (Finset.card_pos.mp (by omega)).ne_empty
        have heq_i : (if hi : i ∈ W₁ then f₁ i hi else ∅) = (if hi : i ∈ W₂ then f₂ i hi else ∅) :=
          congrFun h_eq i
        rw [← heq_i] at hne
        by_contra hi₁
        rw [dif_neg hi₁] at hne
        exact hne rfl
    subst hW
    congr 1
    funext i hi
    have heq_i := congrFun h_eq i
    simpa only [dif_pos hi] using heq_i


lemma boxConv_single_prime_Ymid_diff_le_pub :
    ∀ᶠ N in Filter.atTop,
      ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
        ∀ (h : ℕ → ℝ),
          (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
          ∀ m ∈ Finset.Ioc N (2 * N),
            boxConv N
              (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                (ind_lt 5 (Y_mid N) a * ind_lt 5 (Y_mid N) (a + 2) -
                  ind_lt 5 (Y_mid N + 1) a * ind_lt 5 (Y_mid N + 1) (a + 2)))
              h m ≤ (1 / 10 ^ 18 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := by
    have ht : Filter.Tendsto (fun N : ℕ => (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with N hY hbig
    linarith only [hY.2.2.2.2.2.1, hbig]
  have hev_big : ∀ᶠ N : ℕ in Filter.atTop, (216 * 10 ^ 18 : ℝ) ≤ (2 * (N : ℝ)) ^ (544 / 10000000 : ℝ) := by
    have ht : Filter.Tendsto (fun N : ℕ => (2 * (N : ℝ)) ^ (544 / 10000000 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 544 / 10000000)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    exact ht.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [Y_mid_eventually, modelNorm5_tight_eventually, hev_ym, hev_big] with N hY hmN hY_ge hbig
  intro c₁ c₂ K hK h hh m hm
  have hN2 : 2 ≤ N := hY.1
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  have hind_nn : ∀ hi n, 0 ≤ ind_lt 5 hi n := fun hi n => by dsimp [ind_lt]; split_ifs <;> norm_num
  have hind_le1 : ∀ hi n, ind_lt 5 hi n ≤ 1 := fun hi n => by dsimp [ind_lt]; split_ifs <;> norm_num
  have hind_mono : ∀ n, ind_lt 5 (Y_mid N + 1) n ≤ ind_lt 5 (Y_mid N) n := fun n => by
    dsimp [ind_lt]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; refine h2 fun p hp => h1 p ?_
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp ⊢
      exact ⟨⟨hp.1.1, Nat.lt_succ_of_lt hp.1.2⟩, hp.2⟩
    · norm_num
    · exact le_rfl
  have hdiff_bd : ∀ a,
      0 ≤ ind_lt 5 (Y_mid N) a * ind_lt 5 (Y_mid N) (a + 2) -
          ind_lt 5 (Y_mid N + 1) a * ind_lt 5 (Y_mid N + 1) (a + 2) ∧
      ind_lt 5 (Y_mid N) a * ind_lt 5 (Y_mid N) (a + 2) -
          ind_lt 5 (Y_mid N + 1) a * ind_lt 5 (Y_mid N + 1) (a + 2) ≤
        (if Y_mid N ∣ a then (1 : ℝ) else 0) + (if Y_mid N ∣ a + 2 then (1 : ℝ) else 0) := by
    intro a
    have hnn : 0 ≤ ind_lt 5 (Y_mid N) a * ind_lt 5 (Y_mid N) (a + 2) -
        ind_lt 5 (Y_mid N + 1) a * ind_lt 5 (Y_mid N + 1) (a + 2) := by
      rw [sub_nonneg]
      exact mul_le_mul (hind_mono a) (hind_mono (a + 2)) (hind_nn _ _) (hind_nn _ _)
    refine ⟨hnn, ?_⟩
    by_cases hdiv : Y_mid N ∣ a ∨ Y_mid N ∣ a + 2
    · have hle1 : ind_lt 5 (Y_mid N) a * ind_lt 5 (Y_mid N) (a + 2) -
          ind_lt 5 (Y_mid N + 1) a * ind_lt 5 (Y_mid N + 1) (a + 2) ≤ 1 := by
        have h1 := mul_le_mul (hind_le1 (Y_mid N) a) (hind_le1 (Y_mid N) (a + 2)) (hind_nn _ _) (by norm_num)
        have h2 := mul_nonneg (hind_nn (Y_mid N + 1) a) (hind_nn (Y_mid N + 1) (a + 2))
        linarith only [h1, h2]
      rcases hdiv with ha | ha2
      · rw [if_pos ha]
        linarith only [hle1, show (0 : ℝ) ≤ if Y_mid N ∣ a + 2 then 1 else 0 from by split_ifs <;> norm_num]
      · rw [if_pos ha2]
        linarith only [hle1, show (0 : ℝ) ≤ if Y_mid N ∣ a then 1 else 0 from by split_ifs <;> norm_num]
    · push Not at hdiv
      have heq_ind : ∀ n, ¬ Y_mid N ∣ n → ind_lt 5 (Y_mid N + 1) n = ind_lt 5 (Y_mid N) n := fun n hn => by
        dsimp [ind_lt]
        by_cases h1 : ∀ q ∈ Finset.filter Nat.Prime (Finset.Ico 5 (Y_mid N)), ¬ q ∣ n
        · have h2 : ∀ q ∈ Finset.filter Nat.Prime (Finset.Ico 5 (Y_mid N + 1)), ¬ q ∣ n := by
            intro q hq
            simp only [Finset.mem_filter, Finset.mem_Ico] at hq
            rcases Nat.lt_succ_iff_lt_or_eq.mp hq.1.2 with hlt | rfl
            · exact h1 q (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq.1.1, hlt⟩, hq.2⟩)
            · exact hn
          rw [if_pos h2, if_pos h1]
        · have h2 : ¬ ∀ q ∈ Finset.filter Nat.Prime (Finset.Ico 5 (Y_mid N + 1)), ¬ q ∣ n := fun h =>
            h1 fun q hq => h q (by
              simp only [Finset.mem_filter, Finset.mem_Ico] at hq ⊢
              exact ⟨⟨hq.1.1, Nat.lt_succ_of_lt hq.1.2⟩, hq.2⟩)
          rw [if_neg h2, if_neg h1]
      rw [heq_ind a hdiv.1, heq_ind (a + 2) hdiv.2, sub_self]
      split_ifs <;> norm_num
  have hpair_le : ∀ b, pairModel N c₂ b ≤ 3 * (modelNorm5 (Z_cram N)) ^ 2 := fun b => by
    dsimp [pairModel, cramer5]
    split_ifs <;> try simp only [mul_zero, zero_mul]
    · exact le_of_eq (by ring)
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hif_nn : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun _ _ => by split_ifs <;> norm_num
  have hsum_le :
      boxConv N
        (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
          (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (ind_lt 5 (Y_mid N) a * ind_lt 5 (Y_mid N) (a + 2) -
            ind_lt 5 (Y_mid N + 1) a * ind_lt 5 (Y_mid N + 1) (a + 2)))
        h m ≤
      9 * K * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
        ∑ a ∈ Finset.Ioc 0 (2 * N), ((if Y_mid N ∣ a then (1 : ℝ) else 0) + (if Y_mid N ∣ a + 2 then (1 : ℝ) else 0)) := by
    dsimp [boxConv, boxConvOn]
    rw [Finset.mul_sum]
    have hwin_sub : winI N ⊆ Finset.Ioc 0 (2 * N) := fun a ha => by
      simp only [winI, Finset.mem_Ioc] at ha ⊢; exact ⟨by omega, ha.2⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg hwin_sub ?_ |>.trans' ?_
    · intro a _ _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg _)) (sq_nonneg _))
        (add_nonneg (hif_nn _) (hif_nn _))
    · refine Finset.sum_le_sum fun a _ => ?_
      by_cases hcond : a < m ∧ m - a ∈ winI N
      · simp only [if_pos hcond]
        have h1 : (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (ind_lt 5 (Y_mid N) a * ind_lt 5 (Y_mid N) (a + 2) -
              ind_lt 5 (Y_mid N + 1) a * ind_lt 5 (Y_mid N + 1) (a + 2)) ≤
            3 * (modelNorm5 (Y_mid N)) ^ 2 * ((if Y_mid N ∣ a then (1 : ℝ) else 0) + (if Y_mid N ∣ a + 2 then (1 : ℝ) else 0)) := by
          have hc : (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
          have ha_bd := (hdiff_bd a).2
          have hm1 : (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) ≤
              3 * (modelNorm5 (Y_mid N)) ^ 2 := by
            calc _ ≤ 1 * (3 * (modelNorm5 (Y_mid N)) ^ 2) := mul_le_mul_of_nonneg_right hc (by positivity)
              _ = _ := one_mul _
          exact mul_le_mul hm1 ha_bd (hdiff_bd a).1 (by positivity)
        have h2 : h (m - a) ≤ 3 * K * (modelNorm5 (Z_cram N)) ^ 2 :=
          (hh (m - a) hcond.2).2.trans ((mul_le_mul_of_nonneg_left (hpair_le (m - a)) hK).trans_eq (by ring))
        have hmul := mul_le_mul h1 h2 (hh (m - a) hcond.2).1
          (mul_nonneg (by positivity) (add_nonneg (hif_nn _) (hif_nn _)))
        exact hmul.trans_eq (by ring)
      · simp only [if_neg hcond]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg _)) (sq_nonneg _))
          (add_nonneg (hif_nn _) (hif_nn _))
  have hY3 : 0 < Y_mid N := by omega
  have hcnt1 : (∑ a ∈ Finset.Ioc 0 (2 * N), (if Y_mid N ∣ a then (1 : ℝ) else 0)) ≤ ((2 * N / Y_mid N : ℕ) : ℝ) := by
    rw [← Finset.sum_filter (fun a => Y_mid N ∣ a)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Ioc 0 (2 * N)).filter (fun a => Y_mid N ∣ a)).card ≤ 2 * N / Y_mid N := by
      calc _ ≤ ((Finset.Icc 1 (2 * N / Y_mid N)).image (fun k => Y_mid N * k)).card := by
            refine Finset.card_le_card fun a ha => ?_
            rw [Finset.mem_filter, Finset.mem_Ioc] at ha
            rcases ha.2 with ⟨k, rfl⟩
            refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
            · by_contra h0; have : k = 0 := by omega
              subst this; simp at ha
            · exact (Nat.le_div_iff_mul_le hY3).mpr (by rw [mul_comm]; exact ha.1.2)
        _ ≤ (Finset.Icc 1 (2 * N / Y_mid N)).card := Finset.card_image_le
        _ = 2 * N / Y_mid N := by simp [Nat.card_Icc]
    exact_mod_cast hcard
  have hcnt2 : (∑ a ∈ Finset.Ioc 0 (2 * N), (if Y_mid N ∣ a + 2 then (1 : ℝ) else 0)) ≤ (((2 * N + 2) / Y_mid N : ℕ) : ℝ) := by
    rw [← Finset.sum_filter (fun a => Y_mid N ∣ a + 2)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.Ioc 0 (2 * N)).filter (fun a => Y_mid N ∣ a + 2)).card ≤ (2 * N + 2) / Y_mid N := by
      calc _ ≤ ((Finset.Icc 1 ((2 * N + 2) / Y_mid N)).image (fun k => Y_mid N * k - 2)).card := by
            refine Finset.card_le_card fun a ha => ?_
            rw [Finset.mem_filter, Finset.mem_Ioc] at ha
            rcases ha.2 with ⟨k, hk⟩
            refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
            · by_contra h0; have : k = 0 := by omega
              subst this; simp at hk
            · exact (Nat.le_div_iff_mul_le hY3).mpr (by rw [mul_comm]; omega)
            · omega
        _ ≤ (Finset.Icc 1 ((2 * N + 2) / Y_mid N)).card := Finset.card_image_le
        _ = (2 * N + 2) / Y_mid N := by simp [Nat.card_Icc]
    exact_mod_cast hcard
  have hcnt_sum : ∑ a ∈ Finset.Ioc 0 (2 * N),
      ((if Y_mid N ∣ a then (1 : ℝ) else 0) + (if Y_mid N ∣ a + 2 then (1 : ℝ) else 0)) ≤
      (6 * (N : ℝ)) / (Y_mid N : ℝ) := by
    rw [Finset.sum_add_distrib]
    have h1R : ((2 * N / Y_mid N : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / (Y_mid N : ℝ) := by
      exact_mod_cast Nat.cast_div_le
    have h2R : (((2 * N + 2) / Y_mid N : ℕ) : ℝ) ≤ (2 * (N : ℝ) + 2) / (Y_mid N : ℝ) := by
      exact_mod_cast Nat.cast_div_le
    have h2le : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
    calc _ ≤ (2 * (N : ℝ)) / (Y_mid N : ℝ) + (2 * (N : ℝ) + 2) / (Y_mid N : ℝ) := add_le_add (hcnt1.trans h1R) (hcnt2.trans h2R)
      _ = (4 * (N : ℝ) + 2) / (Y_mid N : ℝ) := by ring
      _ ≤ (6 * (N : ℝ)) / (Y_mid N : ℝ) := div_le_div_of_nonneg_right (by linarith only [h2le]) (Nat.cast_nonneg _)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
  have hfin : 9 * K * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 * ((6 * (N : ℝ)) / (Y_mid N : ℝ)) ≤
      (1 / 10 ^ 18 : ℝ) * (K + 1) * (N : ℝ) := by
    have hm1 : (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 ≤ (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) := by
      have hy := pow_le_pow_left₀ (hm_nn _) hmN.1 2
      have hz := pow_le_pow_left₀ (hm_nn _) hmN.2.2.1 2
      have hr : ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) ^ 2 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) ^ 2 =
          (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h2N_pos.le,
            ← Real.rpow_mul h2N_pos.le, ← Real.rpow_add h2N_pos,
            show (1 / 10000000 : ℝ) * (2 : ℕ) + (2 / 10000000 : ℝ) * (2 : ℕ) = 6 / 10000000 by norm_num]
      exact (mul_le_mul hy hz (by positivity) (by positivity)).trans hr.le
    have hinvY : (Y_mid N : ℝ)⁻¹ ≤ 4 * (2 * (N : ℝ)) ^ (-(55 / 1000000 : ℝ)) := by
      rw [inv_eq_one_div, Real.rpow_neg h2N_pos.le]
      have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) hY_ge
      refine hdiv.trans_eq ?_; ring
    have hrpow : (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (-(55 / 1000000 : ℝ)) =
        ((2 * (N : ℝ)) ^ (544 / 10000000 : ℝ))⁻¹ := by
      rw [← Real.rpow_add h2N_pos, ← Real.rpow_neg h2N_pos.le]
      congr 1; norm_num
    have hinv_big : ((2 * (N : ℝ)) ^ (544 / 10000000 : ℝ))⁻¹ ≤ 1 / (216 * 10 ^ 18 : ℝ) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hbig
    have hK_le : K ≤ K + 1 := by linarith only
    calc 9 * K * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 * ((6 * (N : ℝ)) / (Y_mid N : ℝ))
        = (54 * K * (N : ℝ)) * ((modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 * (Y_mid N : ℝ)⁻¹) := by ring
      _ ≤ (54 * K * (N : ℝ)) * ((2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) * (4 * (2 * (N : ℝ)) ^ (-(55 / 1000000 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hm1 hinvY (by positivity) (by positivity)) (by positivity)
      _ = (216 * K * (N : ℝ)) * ((2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (-(55 / 1000000 : ℝ))) := by ring
      _ = (216 * K * (N : ℝ)) * ((2 * (N : ℝ)) ^ (544 / 10000000 : ℝ))⁻¹ := by rw [hrpow]
      _ ≤ (216 * K * (N : ℝ)) * (1 / (216 * 10 ^ 18 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_big (by positivity)
      _ = (1 / 10 ^ 18 : ℝ) * K * (N : ℝ) := by ring
      _ ≤ (1 / 10 ^ 18 : ℝ) * (K + 1) * (N : ℝ) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num)) (Nat.cast_nonneg _)
  calc _ ≤ 9 * K * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 * ((6 * (N : ℝ)) / (Y_mid N : ℝ)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hcnt_sum (by positivity))
    _ ≤ (1 / 10 ^ 18 : ℝ) * (K + 1) * (N : ℝ) := hfin
    _ ≤ (1 / 10 ^ 18 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m :=
        le_mul_of_one_le_right (by positivity) (one_le_singSeries5 m)


end FinalBrunCore

/-! ## Sharp Brun Error `boxConv` Bounds for `bpS N` and `bpY N` -/

section FinalBrunSharp

noncomputable def bpS_hMK :
    ∀ a b : ℕ, bpS_K0 ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4 :=
  fun a b ha hab hb =>
    DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb

noncomputable def bpS_Y (N : ℕ) (h5Y : 5 ≤ Y_mid N) : ChenBrunPart 5 (Y_mid N) :=
  chenBrunPart29_step8 bpS_K0 (le_max_left _ _) bpS_hMK 5 (Y_mid N) le_rfl h5Y

noncomputable def bpY_N (N : ℕ) (h5Y : 5 ≤ Y_mid N) : ChenBrunPart 5 (Y_mid N) :=
  chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK 5 (Y_mid N) le_rfl h5Y

lemma B_U_eq_bpS_Y {N : ℕ} (h5Y : 5 ≤ Y_mid N) (k : ℕ) :
    B_U N k = brunU_part (bpS_Y N h5Y) k := by
  unfold B_U bpS bpS_Y
  have h : ∀ (Y : ℕ) (hY : 5 ≤ Y) (_heq : Y = Y_mid N),
      brunU_part (chenBrunPart29_step8 bpS_K0 (le_max_left _ _) bpS_hMK 5 Y le_rfl hY) k =
      brunU_part (chenBrunPart29_step8 bpS_K0 (le_max_left _ _) bpS_hMK 5 (Y_mid N) le_rfl h5Y) k := by
    rintro _ _ rfl; rfl
  exact h (max 5 (Y_mid N)) (le_max_left _ _) (max_eq_right h5Y)

lemma B_L_eq_bpS_Y {N : ℕ} (h5Y : 5 ≤ Y_mid N) (k : ℕ) :
    B_L N k = brunL_part (bpS_Y N h5Y) k := by
  unfold B_L bpS bpS_Y
  have h : ∀ (Y : ℕ) (hY : 5 ≤ Y) (_heq : Y = Y_mid N),
      brunL_part (chenBrunPart29_step8 bpS_K0 (le_max_left _ _) bpS_hMK 5 Y le_rfl hY) k =
      brunL_part (chenBrunPart29_step8 bpS_K0 (le_max_left _ _) bpS_hMK 5 (Y_mid N) le_rfl h5Y) k := by
    rintro _ _ rfl; rfl
  exact h (max 5 (Y_mid N)) (le_max_left _ _) (max_eq_right h5Y)

private noncomputable def bpS_x_sharp {Y : ℕ} (bp : ChenBrunPart 5 Y) (i : bp.ι) : ℝ :=
  if (bp.P i).card < 2 * bp.r i + 1 then 0
  else (∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹) *
    (∑ p ∈ bp.P i, (10005 / 10000 : ℝ) / p) ^ (2 * bp.r i + 1) /
    ((2 * bp.r i + 1).factorial : ℝ)

private lemma bpS_x_sharp_nonneg {Y : ℕ} (bp : ChenBrunPart 5 Y) (i : bp.ι) :
    0 ≤ bpS_x_sharp bp i := by
  dsimp [bpS_x_sharp]
  split_ifs
  · exact le_rfl
  · refine div_nonneg (mul_nonneg (Finset.prod_nonneg fun p hp => ?_) (by positivity)) (by positivity)
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (bp.hprime i p hp).2.2.2
    exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)

private lemma prod_inv_one_sub_le_exp_10k (P : Finset ℕ) (hgt : ∀ p ∈ P, 10000 < p) :
    ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp ((10002 / 10000 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by
  have hpt : ∀ p ∈ P, 0 ≤ (1 - (1 : ℝ) / p)⁻¹ ∧
      (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp ((10002 / 10000 : ℝ) * ((1 : ℝ) / p)) := fun p hp => by
    have hpR : (10001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hgt p hp
    have h1p : (0 : ℝ) < 1 - (1 : ℝ) / p := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hinv : (1 - (1 : ℝ) / p)⁻¹ ≤ 1 + (10002 / 10000 : ℝ) * ((1 : ℝ) / p) := by
      rw [inv_le_iff_one_le_mul₀ h1p]
      have h1 : (1 : ℝ) / p ≤ 1 / 10001 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      have h2 : (1 + (10002 / 10000 : ℝ) * ((1 : ℝ) / p)) * (1 - (1 : ℝ) / p) =
          1 + ((1 : ℝ) / p) * (2 / 10000 - (10002 / 10000) * ((1 : ℝ) / p)) := by ring
      rw [h2]; nlinarith [show (0 : ℝ) ≤ (1 : ℝ) / p by positivity]
    exact ⟨inv_nonneg.mpr h1p.le, hinv.trans (by linarith [Real.add_one_le_exp ((10002 / 10000 : ℝ) * ((1 : ℝ) / p))])⟩
  calc ∏ p ∈ P, (1 - (1 : ℝ) / p)⁻¹
      ≤ ∏ p ∈ P, Real.exp ((10002 / 10000 : ℝ) * ((1 : ℝ) / p)) :=
        prod_le_prod_nn P _ _ (fun p hp => (hpt p hp).1) (fun p hp => (hpt p hp).2)
    _ = Real.exp (∑ p ∈ P, (10002 / 10000 : ℝ) * ((1 : ℝ) / p)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((10002 / 10000 : ℝ) * ∑ p ∈ P, (1 : ℝ) / p) := by rw [Finset.mul_sum]

private lemma exp_179_le_62 : Real.exp ((10002 / 10000 : ℝ) * (1788 / 1000 : ℝ)) ≤ 62 / 10 := by
  have hle : (10002 / 10000 : ℝ) * (1788 / 1000 : ℝ) ≤ 179 / 100 := by norm_num
  have h1 : Real.exp ((10002 / 10000 : ℝ) * (1788 / 1000 : ℝ)) ≤ Real.exp (179 / 100 : ℝ) :=
    Real.exp_le_exp.mpr hle
  have he16 : Real.exp (79 / 1600 : ℝ) ≤ (1 - 79 / 1600 : ℝ)⁻¹ := by
    rw [← inv_inv (Real.exp (79 / 1600 : ℝ)), ← Real.exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(79 / 1600 : ℝ))])
  have he79 : Real.exp (79 / 100 : ℝ) ≤ ((1 - 79 / 1600 : ℝ)⁻¹) ^ 16 := by
    rw [show (79 / 100 : ℝ) = (16 : ℕ) * (79 / 1600 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he16 16
  have he1 : Real.exp 1 ≤ 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have hsplit : Real.exp (179 / 100 : ℝ) = Real.exp 1 * Real.exp (79 / 100 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hnum : (2718281829 / 1000000000 : ℝ) * ((1 - 79 / 1600 : ℝ)⁻¹) ^ 16 ≤ 62 / 10 := by norm_num
  exact h1.trans (hsplit ▸ (mul_le_mul he1 he79 (Real.exp_pos _).le (by norm_num)).trans hnum)

private lemma exp_201_le_8 : Real.exp ((10002 / 10000 : ℝ) * 2) ≤ 8 := by
  have hle : (10002 / 10000 : ℝ) * 2 ≤ 2001 / 1000 := by norm_num
  have h1 := Real.exp_le_exp.mpr hle
  have hsp : Real.exp (2001 / 1000 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (1 / 1000 : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
  have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he0 : Real.exp (1 / 1000 : ℝ) ≤ (1 - 1 / 1000 : ℝ)⁻¹ := by
    rw [← inv_inv (Real.exp (1 / 1000 : ℝ)), ← Real.exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))])
  have hnum : (272 / 100 : ℝ) * (272 / 100 : ℝ) * (1 - 1 / 1000 : ℝ)⁻¹ ≤ 8 := by norm_num
  exact h1.trans (hsp ▸ (mul_le_mul (mul_le_mul he1 he1 (Real.exp_pos _).le (by norm_num)) he0
    (Real.exp_pos _).le (by norm_num)).trans hnum)

private lemma iterFourFifth_tendsto_atTop (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => (DraftStage1.iterFourFifth k (Y_mid N - 1) : ℝ)) atTop atTop := by
  induction k with
  | zero =>
    have hY : Filter.Tendsto (fun N : ℕ => (Y_mid N : ℝ)) atTop atTop := by
      refine Filter.tendsto_atTop_mono (fun N => Nat.le_ceil _) ?_
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    rw [Filter.tendsto_atTop] at hY ⊢
    intro b
    filter_upwards [hY (b + 1), Y_mid_ge_five_and_le_z] with N hNb ⟨hY5, _, _⟩
    dsimp [DraftStage1.iterFourFifth]
    rw [Nat.cast_sub (by omega : 1 ≤ Y_mid N), Nat.cast_one]; linarith
  | succ k ih =>
    have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp ih
    rw [Filter.tendsto_atTop] at hr ⊢
    intro b
    filter_upwards [hr (b + 1)] with N hNb
    dsimp only [Function.comp_apply] at hNb
    dsimp [DraftStage1.iterFourFifth]
    linarith [Nat.lt_floor_add_one ((DraftStage1.iterFourFifth k (Y_mid N - 1) : ℝ) ^ (4 / 5 : ℝ))]

/-- Sharp Mertens bound on the top 5 blocks (`j < 5`) of `bpS_Y N`: `∑_{p ∈ P (inr j)} 1/p ≤ 1788 / 1000`. -/
private lemma bpS_top5_block_sum_le_ev :
    ∀ᶠ N : ℕ in atTop, ∃ h5Y : 5 ≤ Y_mid N,
      ∀ j : Fin (if Y_mid N ≤ max (5 - 1) bpS_K0 + 1 then 0 else Nat.log 2 (max 1 (Y_mid N - 1)) + 2),
        (j : ℕ) < 5 →
          ∑ p ∈ (bpS_Y N h5Y).P (Sum.inr j), (1 : ℝ) / (p : ℝ) ≤ 1788 / 1000 := by
  obtain ⟨c, hc, hM⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  let K_m : ℝ := max (Real.exp (max (200000 * c) 20)) (max ((bpS_K0 : ℝ) + 10) 100000)
  filter_upwards [Y_mid_ge_five_and_le_z,
      (iterFourFifth_tendsto_atTop 40).eventually (Filter.eventually_ge_atTop K_m)] with N ⟨hY5, _, _⟩ h40
  refine ⟨hY5, fun j hj5 => ?_⟩
  -- For `x = iterFourFifth (8*j + s) (Y_mid N - 1)` (`s < 8`), `x_{s+1} ≥ iterFourFifth 40 ≥ K_m`.
  have hlog_5001 : Real.log (5001 / 4000 : ℝ) ≤ 2234 / 10000 := by
    have hsplit : (5001 / 4000 : ℝ) = (5 / 4 : ℝ) * (5001 / 5000 : ℝ) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
    -- `log(5/4) = log((1 + 1/9)/(1 - 1/9)) ≤ 2 * (1/9 + (1/9)^3 / (3 * (1 - 1/81))) = 482/2160`
    have h54 : Real.log (5 / 4 : ℝ) ≤ 22315 / 100000 := by
      have h1 := (log_div_atanh_bounds (x := 1 / 9) (by norm_num) (by norm_num) 1).2
      rw [show (1 + (1 / 9 : ℝ)) / (1 - (1 / 9 : ℝ)) = 5 / 4 by norm_num] at h1
      simp only [Finset.sum_range_one] at h1
      exact h1.trans (by norm_num)
    have h5001 : Real.log (5001 / 5000 : ℝ) ≤ 1 / 5000 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5001 / 5000)]
    linarith
  let hi1 := max 1 (Y_mid N - 1)
  have hhi1_eq : hi1 = Y_mid N - 1 := max_eq_right (by omega)
  let B := max (5 - 1) bpS_K0
  have hB_le_40 : B ≤ DraftStage1.iterFourFifth 40 (Y_mid N - 1) := by
    have h1 : (B : ℝ) ≤ K_m := by
      have : (B : ℝ) ≤ (bpS_K0 : ℝ) := by dsimp [B]; exact_mod_cast (max_le (by have := le_max_left 10000 DraftStage1.mertensSecond_K0_quarter.choose; dsimp [bpS_K0]; omega) le_rfl)
      exact this.trans ((by linarith : (bpS_K0 : ℝ) ≤ (bpS_K0 : ℝ) + 10).trans ((le_max_left _ _).trans (le_max_right _ _)))
    exact_mod_cast h1.trans h40
  have hstep_sum : ∀ s : ℕ, s < 8 →
      let a := DraftStage1.iterFourFifth (8 * (j : ℕ) + (s + 1)) hi1
      let b := DraftStage1.iterFourFifth (8 * (j : ℕ) + s) hi1
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2235 / 10000 := by
    intro s hs a b
    have ha_ge40 : DraftStage1.iterFourFifth 40 (Y_mid N - 1) ≤ a := by
      dsimp only [a]; rw [hhi1_eq]
      exact DraftStage1.iterFourFifth_le_of_le (by omega : 8 * (j : ℕ) + (s + 1) ≤ 40)
    have ha_Km : K_m ≤ (a : ℝ) := h40.trans (by exact_mod_cast ha_ge40)
    have ha_100k : 100000 ≤ a := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans ha_Km
    have ha_le_b : a ≤ b := DraftStage1.iterFourFifth_antitone hi1 (8 * (j : ℕ) + s)
    have hb_lt : (b : ℝ) ^ (4 / 5 : ℝ) < (a : ℝ) + 1 := by
      dsimp only [a, b]
      rw [show 8 * (j : ℕ) + (s + 1) = (8 * (j : ℕ) + s) + 1 by omega, DraftStage1.iterFourFifth]
      exact Nat.lt_floor_add_one _
    have hla_ge : max (200000 * c) 20 ≤ Real.log (a : ℝ) := by
      have h1 : Real.exp (max (200000 * c) 20) ≤ (a : ℝ) := (le_max_left _ _).trans ha_Km
      exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    have hla_pos : 0 < Real.log (a : ℝ) := by linarith [le_max_right (200000 * c) 20]
    have hlb_pos : 0 < Real.log (b : ℝ) :=
      hla_pos.trans_le (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast ha_le_b))
    have hlog_ratio : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 5001 / 4000 := by
      have hlb : (4 / 5 : ℝ) * Real.log (b : ℝ) ≤ Real.log ((a : ℝ) + 1) := by
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have h1 := Real.log_le_log (by positivity) hb_lt.le
        rwa [Real.log_rpow hb_pos] at h1
      have hla1 : Real.log ((a : ℝ) + 1) ≤ Real.log (a : ℝ) + 1 / (a : ℝ) := by
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        have h1 : ((a : ℝ) + 1) / (a : ℝ) = 1 + 1 / (a : ℝ) := by field_simp [ha_pos.ne']
        have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + 1) / (a : ℝ) by positivity)
        rw [Real.log_div (by positivity) ha_pos.ne', h1] at h2; linarith
      have h1a : 1 / (a : ℝ) ≤ (1 / 5000 : ℝ) * Real.log (a : ℝ) := by
        have ha_r : (100000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_100k
        have h1 : 1 / (a : ℝ) ≤ 1 / 100000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha_r
        linarith [le_max_right (200000 * c) 20]
      rw [div_le_iff₀ hla_pos]; linarith
    -- Apply `hM` to `a` and `b`!
    have hsum_eq :
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum b -
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum a := by
      unfold GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
      have hsp : GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo b =
          GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo a ∪
          (Finset.Ioc a b).filter Nat.Prime := by
        ext p
        simp only [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
          Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        by_cases hp : p.Prime <;> simp [hp]; omega
      have hdj : Disjoint
          (GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo a)
          ((Finset.Ioc a b).filter Nat.Prime) := Finset.disjoint_left.mpr fun p h1 h2 => by
        simp only [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
          Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]; ring
    rw [hsum_eq]
    have hMa := (abs_le.mp (hM a (by omega))).1
    have hMb := (abs_le.mp (hM b (by omega))).2
    have hca : c / Real.log (a : ℝ) ≤ 1 / 200000 := by
      rw [div_le_div_iff₀ hla_pos (by norm_num)]; linarith [le_max_left (200000 * c) 20]
    have hcb : c / Real.log (b : ℝ) ≤ c / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left hc.le hla_pos (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast ha_le_b))
    have hldiv : Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) =
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := (Real.log_div hlb_pos.ne' hla_pos.ne').symm
    have hlbd : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤ Real.log (5001 / 4000 : ℝ) :=
      Real.log_le_log (div_pos hlb_pos hla_pos) hlog_ratio
    linarith
  -- Cover `(bpS_Y N hY5).P (Sum.inr j)` by `⋃_{s < 8} (Ioc (iterFourFifth (8j+s+1)) (iterFourFifth (8j+s))).filter Prime`!
  have hcov : (bpS_Y N hY5).P (Sum.inr j) ⊆
      (Finset.range 8).biUnion (fun s =>
        (Finset.Ioc (DraftStage1.iterFourFifth (8 * (j : ℕ) + (s + 1)) hi1)
          (DraftStage1.iterFourFifth (8 * (j : ℕ) + s) hi1)).filter Nat.Prime) := by
    intro p hp
    change p ∈ (Finset.Ico (max B (DraftStage1.iterFourFifth (8 * ((j : ℕ) + 1)) hi1) + 1)
      (max B (DraftStage1.iterFourFifth (8 * (j : ℕ)) hi1) + 1)).filter Nat.Prime at hp
    have hp_f := Finset.mem_filter.mp hp
    have hp_ico := Finset.mem_Ico.mp hp_f.1
    have hmax1 : max B (DraftStage1.iterFourFifth (8 * ((j : ℕ) + 1)) hi1) =
        DraftStage1.iterFourFifth (8 * ((j : ℕ) + 1)) hi1 := max_eq_right (by
      rw [hhi1_eq]; exact hB_le_40.trans (DraftStage1.iterFourFifth_le_of_le (by omega)))
    have hmax0 : max B (DraftStage1.iterFourFifth (8 * (j : ℕ)) hi1) =
        DraftStage1.iterFourFifth (8 * (j : ℕ)) hi1 := max_eq_right (by
      rw [hhi1_eq]; exact hB_le_40.trans (DraftStage1.iterFourFifth_le_of_le (by omega)))
    rw [hmax1, hmax0] at hp_ico
    -- Find largest `s < 8` with `p ≤ iterFourFifth (8*j + s) hi1`!
    let S := (Finset.range 8).filter (fun s => p ≤ DraftStage1.iterFourFifth (8 * (j : ℕ) + s) hi1)
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), by simpa using Nat.le_of_lt_succ hp_ico.2⟩⟩
    let s := S.max' hSne
    have hs_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hs8 : s < 8 := Finset.mem_range.mp hs_mem.1
    refine Finset.mem_biUnion.mpr ⟨s, hs_mem.1, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hs_mem.2⟩, hp_f.2⟩⟩
    by_cases hs7 : s = 7
    · rw [hs7, show 8 * (j : ℕ) + (7 + 1) = 8 * ((j : ℕ) + 1) by omega]; omega
    · by_contra hle; push Not at hle
      have hs1_mem : s + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have := Finset.le_max' S (s + 1) hs1_mem; omega
  calc ∑ p ∈ (bpS_Y N hY5).P (Sum.inr j), (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.range 8).biUnion (fun s =>
            (Finset.Ioc (DraftStage1.iterFourFifth (8 * (j : ℕ) + (s + 1)) hi1)
              (DraftStage1.iterFourFifth (8 * (j : ℕ) + s) hi1)).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ = ∑ s ∈ Finset.range 8, ∑ p ∈ (Finset.Ioc (DraftStage1.iterFourFifth (8 * (j : ℕ) + (s + 1)) hi1)
            (DraftStage1.iterFourFifth (8 * (j : ℕ) + s) hi1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        refine Finset.sum_biUnion fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
        have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : DraftStage1.iterFourFifth (8 * (j : ℕ) + s₂) hi1 ≤
              DraftStage1.iterFourFifth (8 * (j : ℕ) + (s₁ + 1)) hi1 :=
            DraftStage1.iterFourFifth_le_of_le (by omega)
          omega
        · have : DraftStage1.iterFourFifth (8 * (j : ℕ) + s₁) hi1 ≤
              DraftStage1.iterFourFifth (8 * (j : ℕ) + (s₂ + 1)) hi1 :=
            DraftStage1.iterFourFifth_le_of_le (by omega)
          omega
    _ ≤ ∑ _s ∈ Finset.range 8, (2235 / 10000 : ℝ) := Finset.sum_le_sum fun s hs => hstep_sum s (Finset.mem_range.mp hs)
    _ = 1788 / 1000 := by simp [Finset.sum_const, nsmul_eq_mul]; norm_num

private lemma fact_step_ratio_sharp (c : ℝ) (hc0 : 0 ≤ c) (hc_sq : c ^ 2 ≤ 16) (m k : ℕ) (hm : 23 ≤ m) :
    c ^ (m + 2 * k) / ((m + 2 * k).factorial : ℝ) ≤
      (c ^ m / (m.factorial : ℝ)) * (1 / 16 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((m + 2 * (k + 1)).factorial : ℝ) =
        ((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ) * ((m + 2 * k).factorial : ℝ) := by
      rw [show m + 2 * (k + 1) = (m + 2 * k + 1) + 1 by omega, Nat.factorial_succ,
        show m + 2 * k + 1 = (m + 2 * k) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hden : (256 : ℝ) ≤ ((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ) := by
      have ha : (25 : ℝ) ≤ ((m + 2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 25 ≤ m + 2 * k + 2)
      have hb : (24 : ℝ) ≤ ((m + 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 24 ≤ m + 2 * k + 1)
      nlinarith
    have hrat : c ^ 2 / (((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    rw [hstep, show m + 2 * (k + 1) = (m + 2 * k) + 2 by omega, pow_add]
    have hrew : c ^ (m + 2 * k) * c ^ 2 /
        (((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ) * ((m + 2 * k).factorial : ℝ)) =
        (c ^ (m + 2 * k) / ((m + 2 * k).factorial : ℝ)) *
        (c ^ 2 / (((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ))) := by ring
    rw [hrew, pow_succ]
    calc _ ≤ ((c ^ m / (m.factorial : ℝ)) * (1 / 16 : ℝ) ^ k) * (1 / 16 : ℝ) :=
          mul_le_mul ih hrat (by positivity) (by positivity)
      _ = _ := by ring

private lemma geom_sixteenth_sum_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 16 : ℝ) ^ k ≤ 16 / 15 := by
  have h1 : ∑ k ∈ Finset.range n, (1 / 16 : ℝ) ^ k = (1 - (1 / 16 : ℝ) ^ n) / (1 - 1 / 16) := by
    rw [geom_sum_eq (by norm_num)]; field_simp; ring
  rw [h1, show (1 - 1 / 16 : ℝ) = 15 / 16 by norm_num]
  linarith [show (0 : ℝ) ≤ (1 / 16 : ℝ) ^ n by positivity]

private lemma bpS_x_sharp_sum_le_ev :
    ∀ᶠ N : ℕ in atTop, ∃ h5Y : 5 ≤ Y_mid N,
      ∑ i : (bpS_Y N h5Y).ι, bpS_x_sharp (bpS_Y N h5Y) i ≤ 17 / 10 ^ 17 := by
  filter_upwards [bpS_top5_block_sum_le_ev] with N ⟨h5Y, htop5⟩
  refine ⟨h5Y, ?_⟩
  let bp := bpS_Y N h5Y
  set M := if Y_mid N ≤ max (5 - 1) bpS_K0 + 1 then 0 else Nat.log 2 (max 1 (Y_mid N - 1)) + 2
  have hsum_eq : ∑ i : bp.ι, bpS_x_sharp bp i =
      (∑ q : ↥(Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) bpS_K0 + 1)))),
          bpS_x_sharp bp (Sum.inl q)) +
        ∑ j : Fin M, bpS_x_sharp bp (Sum.inr j) := by
    have h1 := @Fintype.sum_equiv bp.ι
      (↥(Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) bpS_K0 + 1)))) ⊕ Fin M)
      ℝ bp.fintype_ι inferInstance inferInstance (Equiv.refl _) (bpS_x_sharp bp) (bpS_x_sharp bp) (fun _ => rfl)
    exact h1.trans (Fintype.sum_sum_type _)
  rw [hsum_eq]
  have hleft0 : ∑ q, bpS_x_sharp bp (Sum.inl q) = 0 := Finset.sum_eq_zero fun q _ => by
    have hP : bp.P (Sum.inl q) = {(q : ℕ)} := rfl
    have hr : bp.r (Sum.inl q) = 6 := rfl
    dsimp [bpS_x_sharp]; rw [if_pos]; rw [hP, hr, Finset.card_singleton]; omega
  rw [hleft0, zero_add]
  have hterm : ∀ j : Fin M, bpS_x_sharp bp (Sum.inr j) ≤
      (if (j : ℕ) < 5 then
        (62 / 10 : ℝ) * ((179 / 100 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (j : ℕ)
      else
        8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ ((j : ℕ) - 5)) := by
    intro j
    unfold bpS_x_sharp
    by_cases hc : (bp.P (Sum.inr j)).card < 2 * bp.r (Sum.inr j) + 1
    · rw [if_pos hc]; split_ifs <;> positivity
    · rw [if_neg hc]
      have hgt : ∀ p ∈ bp.P (Sum.inr j), 10000 < p := fun p hp => by
        rcases bp.hr_small_or_gt (Sum.inr j) with ⟨hc1, hr6⟩ | hgt
        · exfalso; omega
        · exact (le_max_left 10000 DraftStage1.mertensSecond_K0_quarter.choose).trans_lt (hgt p hp)
      have hr_eq : 2 * bp.r (Sum.inr j) + 1 = 23 + 2 * (j : ℕ) := by
        change 2 * (11 + (j : ℕ)) + 1 = 23 + 2 * (j : ℕ); omega
      have hsum_mul : ∀ B : ℝ, ∑ p ∈ bp.P (Sum.inr j), (1 : ℝ) / p ≤ B →
          ∑ p ∈ bp.P (Sum.inr j), (10005 / 10000 : ℝ) / p ≤ (10005 / 10000 : ℝ) * B := fun B hB => by
        have heq : ∑ p ∈ bp.P (Sum.inr j), (10005 / 10000 : ℝ) / p =
            (10005 / 10000 : ℝ) * ∑ p ∈ bp.P (Sum.inr j), (1 : ℝ) / p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hB (by norm_num)
      by_cases hj5 : (j : ℕ) < 5
      · rw [if_pos hj5]
        have hS := htop5 j hj5
        have hprod := (prod_inv_one_sub_le_exp_10k _ hgt).trans
          ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS (by norm_num))).trans exp_179_le_62)
        have hS5 : ∑ p ∈ bp.P (Sum.inr j), (10005 / 10000 : ℝ) / p ≤ 179 / 100 :=
          (hsum_mul _ hS).trans (by norm_num)
        rw [hr_eq, mul_div_assoc]
        have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS5 (23 + 2 * (j : ℕ))
        have hrat := (div_le_div_of_nonneg_right hpow (by positivity)).trans
          (fact_step_ratio_sharp (179 / 100) (by norm_num) (by norm_num) 23 (j : ℕ) le_rfl)
        exact (mul_le_mul hprod hrat (by positivity) (by norm_num)).trans_eq (by ring)
      · rw [if_neg hj5]
        have hS : ∑ p ∈ bp.P (Sum.inr j), (1 : ℝ) / p ≤ 2 := by
          refine (bp.hblock_sum (Sum.inr j)).trans ?_
          change (((8 * ((j : ℕ) + 1) - 8 * (j : ℕ) : ℕ) : ℝ) / 4) ≤ 2
          rw [show 8 * ((j : ℕ) + 1) - 8 * (j : ℕ) = 8 by omega]; norm_num
        have hprod := (prod_inv_one_sub_le_exp_10k _ hgt).trans
          ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS (by norm_num))).trans exp_201_le_8)
        have hS5 : ∑ p ∈ bp.P (Sum.inr j), (10005 / 10000 : ℝ) / p ≤ 201 / 100 :=
          (hsum_mul _ hS).trans (by norm_num)
        have hr33 : 2 * bp.r (Sum.inr j) + 1 = 33 + 2 * ((j : ℕ) - 5) := by omega
        rw [hr33, mul_div_assoc]
        have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS5 (33 + 2 * ((j : ℕ) - 5))
        have hrat := (div_le_div_of_nonneg_right hpow (by positivity)).trans
          (fact_step_ratio_sharp (201 / 100) (by norm_num) (by norm_num) 33 ((j : ℕ) - 5) (by decide))
        exact (mul_le_mul hprod hrat (by positivity) (by norm_num)).trans_eq (by ring)
  calc ∑ j : Fin M, bpS_x_sharp bp (Sum.inr j)
      ≤ ∑ j : Fin M, (if (j : ℕ) < 5 then
          (62 / 10 : ℝ) * ((179 / 100 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (j : ℕ)
        else
          8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ ((j : ℕ) - 5)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ k ∈ Finset.range M, (if k < 5 then
          (62 / 10 : ℝ) * ((179 / 100 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ k
        else
          8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (k - 5)) :=
        Fin.sum_univ_eq_sum_range (fun k => if k < 5 then
          (62 / 10 : ℝ) * ((179 / 100 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ k
        else
          8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (k - 5)) M
    _ ≤ (∑ k ∈ Finset.range M, (62 / 10 : ℝ) * ((179 / 100 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ k) +
        (∑ k ∈ (Finset.range M).filter (fun k => 5 ≤ k),
          8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (k - 5)) := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk5 : k < 5
        · rw [if_pos hk5, if_neg (by omega), add_zero]
        · rw [if_neg hk5, if_pos (by omega)]; linarith [show (0 : ℝ) ≤ (62 / 10 : ℝ) * ((179 / 100 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ k by positivity]
    _ ≤ (62 / 10 : ℝ) * ((179 / 100 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (16 / 15) +
        8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (16 / 15) := by
        refine add_le_add ?_ ?_
        · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geom_sixteenth_sum_le M) (by positivity)
        · have hinj : ∑ k ∈ (Finset.range M).filter (fun k => 5 ≤ k),
              8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (k - 5) ≤
              ∑ m ∈ Finset.range M,
                8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ m := by
            have h1 : ∑ k ∈ (Finset.range M).filter (fun k => 5 ≤ k),
                  8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (k - 5) =
                ∑ m ∈ ((Finset.range M).filter (fun k => 5 ≤ k)).image (fun k => k - 5),
                  8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ m := by
              rw [Finset.sum_image]
              intro k₁ hk₁ k₂ hk₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
              dsimp only at heq
              omega
            rw [h1]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro m hm
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
            simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
            omega
          exact hinj.trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geom_sixteenth_sum_le M) (by positivity))
    _ ≤ 17 / 10 ^ 17 := by
        have h1 : (62 / 10 : ℝ) * ((179 / 100 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (16 / 15) ≤ 1695 / 10 ^ 19 := by
          norm_num [Nat.factorial]
        have h2 : 8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (16 / 15) ≤ 1 / 10 ^ 20 := by
          have hp : (201 / 100 : ℝ) ^ 33 ≤ (3 : ℝ) ^ 33 := pow_le_pow_left₀ (by norm_num) (by norm_num) 33
          have hd : 8 * ((201 / 100 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (16 / 15) ≤
              8 * ((3 : ℝ) ^ 33 / ((33 : ℕ).factorial : ℝ)) * (16 / 15) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (by positivity)) (by norm_num)) (by norm_num)
          exact hd.trans (by norm_num [Nat.factorial])
        linarith

private lemma bpY_x_sharp_sum_le (N : ℕ) (h5Y : 5 ≤ Y_mid N) :
    ∑ i : (bpY_N N h5Y).ι, bpS_x_sharp (bpY_N N h5Y) i ≤ 1 / 10 ^ 20 := by
  let bp := bpY_N N h5Y
  set M := if Y_mid N ≤ max (5 - 1) bpS_K0 + 1 then 0 else 2 * Nat.log 2 (max 1 (Y_mid N - 1)) + 5
  have hsum_eq : ∑ i : bp.ι, bpS_x_sharp bp i =
      (∑ q : ↥(Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) bpS_K0 + 1)))),
          bpS_x_sharp bp (Sum.inl q)) +
        ∑ j : Fin M, bpS_x_sharp bp (Sum.inr j) := by
    have h1 := @Fintype.sum_equiv bp.ι
      (↥(Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) bpS_K0 + 1)))) ⊕ Fin M)
      ℝ bp.fintype_ι inferInstance inferInstance (Equiv.refl _) (bpS_x_sharp bp) (bpS_x_sharp bp) (fun _ => rfl)
    exact h1.trans (Fintype.sum_sum_type _)
  rw [hsum_eq]
  have hleft0 : ∑ q, bpS_x_sharp bp (Sum.inl q) = 0 := Finset.sum_eq_zero fun q _ => by
    have hP : bp.P (Sum.inl q) = {(q : ℕ)} := rfl
    have hr : bp.r (Sum.inl q) = 6 := rfl
    dsimp [bpS_x_sharp]; rw [if_pos]; rw [hP, hr, Finset.card_singleton]; omega
  rw [hleft0, zero_add]
  have hterm : ∀ j : Fin M, bpS_x_sharp bp (Sum.inr j) ≤
      3 * ((1 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (j : ℕ) := by
    intro j
    unfold bpS_x_sharp
    by_cases hc : (bp.P (Sum.inr j)).card < 2 * bp.r (Sum.inr j) + 1
    · rw [if_pos hc]; positivity
    · rw [if_neg hc]
      have hgt : ∀ p ∈ bp.P (Sum.inr j), 10000 < p := fun p hp => by
        rcases bp.hr_small_or_gt (Sum.inr j) with ⟨hc1, hr6⟩ | hgt
        · exfalso; omega
        · exact (le_max_left 10000 DraftStage1.mertensSecond_K0_quarter.choose).trans_lt (hgt p hp)
      have hr_eq : 2 * bp.r (Sum.inr j) + 1 = 23 + 2 * (j : ℕ) := by
        change 2 * (11 + (j : ℕ)) + 1 = 23 + 2 * (j : ℕ); omega
      have hS : ∑ p ∈ bp.P (Sum.inr j), (1 : ℝ) / p ≤ 1 / 2 :=
        chenBrunPart23_hSum bpS_K0 (le_max_left _ _) bpS_hMK 5 (Y_mid N) le_rfl h5Y (Sum.inr j)
      have hprod : ∏ p ∈ bp.P (Sum.inr j), (1 - (1 : ℝ) / p)⁻¹ ≤ 3 := by
        have h1 := prod_inv_one_sub_le_exp_10k _ hgt
        have h2 : (10002 / 10000 : ℝ) * ∑ p ∈ bp.P (Sum.inr j), (1 : ℝ) / p ≤ 1 := by linarith
        exact h1.trans ((Real.exp_le_exp.mpr h2).trans (by linarith [Real.exp_one_lt_d9]))
      have hS5 : ∑ p ∈ bp.P (Sum.inr j), (10005 / 10000 : ℝ) / p ≤ 1 := by
        have heq : ∑ p ∈ bp.P (Sum.inr j), (10005 / 10000 : ℝ) / p =
            (10005 / 10000 : ℝ) * ∑ p ∈ bp.P (Sum.inr j), (1 : ℝ) / p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [heq]; linarith
      rw [hr_eq, mul_div_assoc]
      have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS5 (23 + 2 * (j : ℕ))
      have hrat := (div_le_div_of_nonneg_right hpow (by positivity)).trans
        (fact_step_ratio_sharp 1 (by norm_num) (by norm_num) 23 (j : ℕ) le_rfl)
      exact (mul_le_mul hprod hrat (by positivity) (by norm_num)).trans_eq (by ring)
  calc ∑ j : Fin M, bpS_x_sharp bp (Sum.inr j)
      ≤ ∑ j : Fin M, 3 * ((1 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ (j : ℕ) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = 3 * ((1 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * ∑ k ∈ Finset.range M, (1 / 16 : ℝ) ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k => 3 * ((1 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 16 : ℝ) ^ k) M,
          ← Finset.mul_sum]
    _ ≤ 3 * ((1 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (16 / 15) :=
        mul_le_mul_of_nonneg_left (geom_sixteenth_sum_le M) (by positivity)
    _ ≤ 1 / 10 ^ 20 := by norm_num [Nat.factorial]

private lemma choices_prod_err_numeric_74
    (K_S N : ℕ) (CS C23 Y Z iotaS cS cY cB mY mZ : ℝ)
    (hCS : 0 < CS) (hC23 : 0 < C23)
    (hN2 : 2 ≤ N)
    (hY_le : Y ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))
    (hY_ge : 5 ≤ Y)
    (hZ0 : 0 ≤ Z)
    (hZ_le : Z ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1)
    (hmY : 0 ≤ mY) (hmY_le : mY ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ))
    (hmZ : 0 ≤ mZ) (hmZ_le : mZ ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ))
    (hiota_le : iotaS ≤ (K_S : ℝ) + 2 * (Nat.log 2 (max 1 (Nat.floor Y)) : ℝ) + 10)
    (hcS : 0 ≤ cS) (hcS_le : cS ≤ CS * Y ^ 74)
    (hcY : 0 ≤ cY) (hcY_le : cY ≤ C23 * Y ^ 74)
    (hcB : 0 ≤ cB) (hcB_le : cB ≤ C23 * (Z + 1) ^ 74)
    (hbig : 2 * 10 ^ 20 * (((K_S : ℝ) + 1004) * CS * 2 ^ 74 * (C23 * 2 ^ 74) ^ 4 * (C23 * 3 ^ 74) ^ 2 * 9) ≤
      (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) :
    iotaS * cS * cY ^ 4 * cB ^ 2 * 9 * mY ^ 2 * mZ ^ 2 ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := by
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [hN2R]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [h2N1]
  have hiota : iotaS ≤ ((K_S : ℝ) + 1004) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    choices_iota_bound_2 K_S N Y iotaS hN2 hY_le hY_ge hiota_le
  have hS_bd : cS ≤ CS * 2 ^ 74 * (2 * (N : ℝ)) ^ (74 * 55 / 1000000 : ℝ) := by
    have h := choices_pow_rpow_le N 74 cS CS 2 Y (55 / 1000000) hCS h2N_pos
      (by linarith only [hY_ge]) hY_le hcS_le
    simpa only [show (55 / 1000000 : ℝ) * (74 : ℕ) = 74 * 55 / 1000000 by norm_num] using h
  have hY_bd : cY ^ 4 ≤ (C23 * 2 ^ 74) ^ 4 * (2 * (N : ℝ)) ^ (296 * 55 / 1000000 : ℝ) := by
    have h := choices_pow_rpow_pow N 74 4 cY C23 2 Y (55 / 1000000) hC23 h2N_pos
      (by linarith only [hY_ge]) hY_le hcY hcY_le
    simpa only [show ((55 / 1000000 : ℝ) * (74 : ℕ)) * (4 : ℕ) = 296 * 55 / 1000000 by norm_num] using h
  have hB_bd : cB ^ 2 ≤ (C23 * 3 ^ 74) ^ 2 * (2 * (N : ℝ)) ^ (148 * 20 / 10000 : ℝ) := by
    have hrZ1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    have hZ_p1 : Z + 1 ≤ 3 * (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by linarith only [hrZ1, hZ_le]
    have h := choices_pow_rpow_pow N 74 2 cB C23 3 (Z + 1) (20 / 10000) hC23 h2N_pos
      (by linarith only [hZ0]) hZ_p1 hcB hcB_le
    simpa only [show ((20 / 10000 : ℝ) * (74 : ℕ)) * (2 : ℕ) = 148 * 20 / 10000 by norm_num] using h
  have hm_bd : 9 * mY ^ 2 * mZ ^ 2 ≤ 9 * (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) := by
    have hy2 : mY ^ 2 ≤ ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) ^ 2 := pow_le_pow_left₀ hmY hmY_le 2
    have hz2 : mZ ^ 2 ≤ ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) ^ 2 := pow_le_pow_left₀ hmZ hmZ_le 2
    have hm1 := mul_le_mul hy2 hz2 (by positivity) (by positivity)
    have hr_eq : ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) ^ 2 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) ^ 2 =
        (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) := by
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) 2,
          ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) 2,
          ← Real.rpow_mul h2N_pos.le, ← Real.rpow_mul h2N_pos.le, ← Real.rpow_add h2N_pos,
          show (1 / 10000000 : ℝ) * (2 : ℕ) + (2 / 10000000 : ℝ) * (2 : ℕ) = 6 / 10000000 by norm_num]
    calc 9 * mY ^ 2 * mZ ^ 2 = 9 * (mY ^ 2 * mZ ^ 2) := by ring
      _ ≤ 9 * (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) := mul_le_mul_of_nonneg_left (hm1.trans hr_eq.le) (by norm_num)
  have hexp_le :
      (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) *
        (2 * (N : ℝ)) ^ (74 * 55 / 1000000 : ℝ) *
        (2 * (N : ℝ)) ^ (296 * 55 / 1000000 : ℝ) *
        (2 * (N : ℝ)) ^ (148 * 20 / 10000 : ℝ) *
        (2 * (N : ℝ)) ^ (6 / 10000000 : ℝ) ≤
      (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    simp only [← Real.rpow_add h2N_pos]
    exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hmain := choices_prod_combine
    ((K_S : ℝ) + 1004) (CS * 2 ^ 74) ((C23 * 2 ^ 74) ^ 4) ((C23 * 3 ^ 74) ^ 2)
    (((K_S : ℝ) + 1004) * CS * 2 ^ 74 * (C23 * 2 ^ 74) ^ 4 * (C23 * 3 ^ 74) ^ 2 * 9)
    N iotaS cS (cY ^ 4) (cB ^ 2) (9 * mY ^ 2 * mZ ^ 2)
    ((2 * (N : ℝ)) ^ (1 / 1000 : ℝ)) ((2 * (N : ℝ)) ^ (74 * 55 / 1000000 : ℝ))
    ((2 * (N : ℝ)) ^ (296 * 55 / 1000000 : ℝ)) ((2 * (N : ℝ)) ^ (148 * 20 / 10000 : ℝ))
    ((2 * (N : ℝ)) ^ (6 / 10000000 : ℝ))
    (by ring) (by positivity) h2N_pos (by positivity) hiota
    hcS (by positivity) hS_bd (pow_nonneg hcY 4) (by positivity) hY_bd
    (pow_nonneg hcB 2) (by positivity) hB_bd (by positivity) hm_bd hexp_le hbig
  calc iotaS * cS * cY ^ 4 * cB ^ 2 * 9 * mY ^ 2 * mZ ^ 2
      = iotaS * cS * cY ^ 4 * cB ^ 2 * (9 * mY ^ 2 * mZ ^ 2) := by ring
    _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := hmain

private lemma choices_prod_err_bpS_bpY_ev :
    ∀ᶠ N in Filter.atTop,
      ∃ (h5Y : 5 ≤ Y_mid N) (hYZ : Y_mid N ≤ Z_cram N + 1),
        let bpY := bpY_N N h5Y
        let bpB := chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
        (((Fintype.card (bpS_Y N h5Y).ι : ℝ) + 1) *
          ((ErdosStraus.BrunHooley.choices (bpS_Y N h5Y).P (fun i => 2 * (bpS_Y N h5Y).r i + 1)).card : ℝ) *
          ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
          ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2 *
          9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ)) ∧
        (((Fintype.card bpY.ι : ℝ) + 1) *
          ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i + 1)).card : ℝ) *
          ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
          ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2 *
          9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ)) := by
  let CS := max (chenBrunPart29_step8 bpS_K0 (le_max_left _ _) bpS_hMK 5 5 le_rfl le_rfl).Cfin
    (chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK 5 5 le_rfl le_rfl).Cfin
  let C23 := (chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK 5 5 le_rfl le_rfl).Cfin
  have hC23_pos : 0 < C23 := (chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK 5 5 le_rfl le_rfl).hCfin_pos
  have hCS_pos : 0 < CS := lt_of_lt_of_le hC23_pos (le_max_right _ _)
  let C_tot : ℝ := ((bpS_K0 : ℝ) + 1004) * CS * 2 ^ 74 * (C23 * 2 ^ 74) ^ 4 * (C23 * 3 ^ 74) ^ 2 * 9
  have hev_big : ∀ᶠ N : ℕ in Filter.atTop, (2 * 10 ^ 20 * C_tot) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)).eventually
        (Filter.eventually_ge_atTop _)
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    have : (20000 : ℝ) ≤ (Y_mid N : ℝ) := by linarith [hbig, hY.2.2.2.2.2.1]
    exact_mod_cast this
  filter_upwards [Y_mid_eventually, modelNorm5_tight_eventually, hev_big, hev_ym] with N hY hmN hbig hY20
  have h5Y : 5 ≤ Y_mid N := by omega
  have hN2 : 2 ≤ N := hY.1
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hYZ : Y_mid N ≤ Z_cram N + 1 := by
    have hZ_ge : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (Z_cram N : ℝ) := Nat.le_ceil _
    have h1 := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (55 / 1000000 : ℝ) ≤ 20 / 10000)
    have hY_pow : (Y_mid N : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))).le
    exact_mod_cast (by linarith : (Y_mid N : ℝ) ≤ (Z_cram N : ℝ) + 1)
  refine ⟨h5Y, hYZ, ?_⟩
  intro bpY bpB
  have hcard_le_aux : ∀ {lo hi : ℕ} (bp : ChenBrunPart lo hi) {C : ℝ} {e : ℕ},
      bp.Cfin ≤ C → bp.exp_bd ≤ e → 1 ≤ (hi : ℝ) →
      ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) ≤ C * (hi : ℝ) ^ e := by
    intro lo hi bp C e hC he h1
    have hnat := ErdosStraus.BrunHooley.choices_card_le_of_product_le bp.P
      (fun i p hp => (bp.hprime i p hp).1) bp.hdisj (fun i => 2 * bp.r i + 1)
      (Nat.floor (bp.Cfin * (hi : ℝ) ^ bp.exp_bd))
      (fun f hf => Nat.le_floor (bp.hprod_le f hf))
    have hle : ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) ≤
        bp.Cfin * (hi : ℝ) ^ bp.exp_bd :=
      (Nat.cast_le.mpr hnat).trans (Nat.floor_le (mul_nonneg bp.hCfin_pos.le (by positivity)))
    exact hle.trans (mul_le_mul hC (pow_le_pow_right₀ h1 he) (by positivity) (bp.hCfin_pos.le.trans hC))
  have hcard23 : ∀ {lo hi : ℕ} (bp : ChenBrunPart lo hi), bp.Cfin = C23 → bp.exp_bd = 74 →
      ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i)).card : ℝ) ≤ C23 * (hi : ℝ) ^ 74 := by
    intro lo hi bp hC hE
    have hsub : ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i) ⊆
        ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1) := by
      intro f hf
      dsimp [ErdosStraus.BrunHooley.choices, ErdosStraus.BrunHooley.smallSubsets] at hf ⊢
      rw [Fintype.mem_piFinset] at hf ⊢
      intro i; have hi_mem := Finset.mem_filter.mp (hf i)
      exact Finset.mem_filter.mpr ⟨hi_mem.1, Nat.le_succ_of_le hi_mem.2⟩
    have hnat := ErdosStraus.BrunHooley.choices_card_le_of_product_le bp.P
      (fun i p hp => (bp.hprime i p hp).1) bp.hdisj (fun i => 2 * bp.r i)
      (Nat.floor (bp.Cfin * (hi : ℝ) ^ bp.exp_bd))
      (fun f hf => Nat.le_floor (bp.hprod_le f (hsub hf)))
    have hle : ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i)).card : ℝ) ≤
        bp.Cfin * (hi : ℝ) ^ bp.exp_bd :=
      (Nat.cast_le.mpr hnat).trans (Nat.floor_le (mul_nonneg bp.hCfin_pos.le (by positivity)))
    simpa only [hC, hE] using hle
  have hcardY := hcard23 bpY rfl rfl
  have hcardB : ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ≤
      C23 * ((Z_cram N : ℝ) + 1) ^ 74 := by
    simpa [Nat.cast_add, Nat.cast_one] using hcard23 bpB rfl rfl
  have hiota_bound : ∀ {ι : Type} (inst : Fintype ι) (M : ℕ)
      (_e : ι ≃ ↥(Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) bpS_K0 + 1)))) ⊕ Fin M),
      M ≤ 2 * Nat.log 2 (max 1 (Y_mid N - 1)) + 5 →
      ((@Fintype.card ι inst : ℝ) + 1) ≤ (bpS_K0 : ℝ) + 2 * (Nat.log 2 (max 1 (Nat.floor (Y_mid N : ℝ))) : ℝ) + 10 := by
    intro ι inst M e hM_le
    have hcard_eq : @Fintype.card ι inst =
        (Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) bpS_K0 + 1)))).card + M := by
      rw [@Fintype.card_congr ι _ inst _ e, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    have h1 : (Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) bpS_K0 + 1)))).card ≤ bpS_K0 + 1 := by
      calc _ ≤ (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) bpS_K0 + 1))).card := Finset.card_filter_le _ _
        _ ≤ max (5 - 1) bpS_K0 + 1 := by rw [Nat.card_Ico]; omega
        _ = bpS_K0 + 1 := by rw [Nat.max_eq_right (by have := le_max_left 10000 DraftStage1.mertensSecond_K0_quarter.choose; dsimp [bpS_K0]; omega)]
    have h2 : M ≤ 2 * Nat.log 2 (max 1 (Nat.floor (Y_mid N : ℝ))) + 5 := by
      rw [Nat.floor_natCast]
      exact hM_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.log_mono_right (max_le_max_left 1 (Nat.sub_le _ 1)))) 5)
    have hnat : @Fintype.card ι inst + 1 ≤ bpS_K0 + 2 * Nat.log 2 (max 1 (Nat.floor (Y_mid N : ℝ))) + 10 := by omega
    exact_mod_cast hnat
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  have hZ_le : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ))).le
  have hY1 : (1 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y_mid N)
  refine ⟨?_, ?_⟩
  · exact choices_prod_err_numeric_74 bpS_K0 N CS C23 (Y_mid N) (Z_cram N)
      ((Fintype.card (bpS_Y N h5Y).ι : ℝ) + 1)
      ((ErdosStraus.BrunHooley.choices (bpS_Y N h5Y).P (fun i => 2 * (bpS_Y N h5Y).r i + 1)).card : ℝ)
      ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ)
      ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ)
      (modelNorm5 (Y_mid N)) (modelNorm5 (Z_cram N))
      hCS_pos hC23_pos hN2 hY.2.2.2.2.2.2 (by exact_mod_cast h5Y) (Nat.cast_nonneg _) hZ_le
      (hm_nn _) hmN.1 (hm_nn _) hmN.2.2.1
      (hiota_bound (bpS_Y N h5Y).fintype_ι
        (if Y_mid N ≤ max (5 - 1) bpS_K0 + 1 then 0 else Nat.log 2 (max 1 (Y_mid N - 1)) + 2)
        (Equiv.refl _) (by split_ifs <;> omega))
      (Nat.cast_nonneg _) (hcard_le_aux (bpS_Y N h5Y) (le_max_left _ _) (by show 29 ≤ 74; omega) hY1)
      (Nat.cast_nonneg _) hcardY (Nat.cast_nonneg _) hcardB hbig
  · exact choices_prod_err_numeric_74 bpS_K0 N CS C23 (Y_mid N) (Z_cram N)
      ((Fintype.card bpY.ι : ℝ) + 1)
      ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i + 1)).card : ℝ)
      ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ)
      ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ)
      (modelNorm5 (Y_mid N)) (modelNorm5 (Z_cram N))
      hCS_pos hC23_pos hN2 hY.2.2.2.2.2.2 (by exact_mod_cast h5Y) (Nat.cast_nonneg _) hZ_le
      (hm_nn _) hmN.1 (hm_nn _) hmN.2.2.1
      (hiota_bound bpY.fintype_ι
        (if Y_mid N ≤ max (5 - 1) bpS_K0 + 1 then 0 else 2 * Nat.log 2 (max 1 (Y_mid N - 1)) + 5)
        (Equiv.refl _) (by split_ifs <;> omega))
      (Nat.cast_nonneg _) (hcard_le_aux bpY (le_max_right _ _) le_rfl hY1)
      (Nat.cast_nonneg _) hcardY (Nat.cast_nonneg _) hcardB hbig

/-- Sharp `boxConv_elem_S_bound`: uses `(1001 / 1000) * N` (instead of `2 * N`) and `brunU_part bpY` on the companion slot. -/
private lemma boxConv_elem_S_bound_sharp
    (N : ℕ) (hN2 : 2 ≤ N) (hwin : winLo N ≤ N)
    (h5Y : 5 ≤ Y_mid N) (hY20 : 20000 ≤ Y_mid N) (hYZ : Y_mid N ≤ Z_cram N + 1)
    (m c₁ c₂ : ℕ) (hm : m ∈ Finset.Ioc N (2 * N))
    (S P_W : Finset ℕ) (hS_sub : S ⊆ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime)
    (hSW : S ⊆ P_W) (hPW_sub : P_W ⊆ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime)
    (swap02 : Bool) :
    let bpY := bpY_N N h5Y
    let bpB := chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
    let P_Y := (Finset.Ico 5 (Y_mid N)).filter Nat.Prime
    ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
      (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
      (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      (if swap02 then
        (if ∀ q ∈ S, q ∣ a then (1 : ℝ) else 0) *
          (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)
       else
        brunU_part bpY a * (if ∀ q ∈ S, q ∣ a + 2 then (1 : ℝ) else 0) *
          (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
      pairModel N c₂ (m - a)
    else 0) ≤
      (1001 / 1000 : ℝ) * (N : ℝ) *
        (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
        (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) *
        singSeries5 m +
      9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
        (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
          ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) := by
  classical
  intro bpY bpB P_Y
  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have hm_le2N : m ≤ 2 * N := (Finset.mem_Ioc.mp hm).2
  have hLU : winLo N ≤ m := hwin.trans (Finset.mem_Ioc.mp hm).1.le
  have hPY_sub_Z : P_Y ⊆ primes5 (Z_cram N) := fun p hp => by
    simp only [P_Y, Finset.mem_filter, Finset.mem_Ico] at hp
    simp only [primes5, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  have hpair_nn : ∀ b, 0 ≤ pairModel N c₂ b := fun b => by
    dsimp [pairModel]; split_ifs
    · refine mul_nonneg (mul_nonneg (by norm_num) ?_) ?_ <;> (dsimp [cramer5]; split_ifs <;> simp [hm_nn])
    · norm_num
  have hPW_nn : ∀ n, 0 ≤ ∏ p ∈ P_Y \ P_W, (1 - if p ∣ n then (1 : ℝ) else 0) := fun n =>
    Finset.prod_nonneg fun p _ => by split_ifs <;> norm_num
  have hbrunY_nn : ∀ n, 0 ≤ brunU_part bpY n := fun n => by
    dsimp [brunU_part, ChenBridge.brunUpper, FareyBrun.box]
    exact Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
  have hbrunB_nn : ∀ n, 0 ≤ brunU_part bpB n := fun n => by
    dsimp [brunU_part, ChenBridge.brunUpper, FareyBrun.box]
    exact Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
  have hMain_nn : 0 ≤ (1001 / 1000 : ℝ) * (N : ℝ) * (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m := by
    have h1p : ∀ p ∈ P_Y, (0 : ℝ) ≤ (1 - (1 : ℝ) / p)⁻¹ := fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5])
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun p hp => div_nonneg (pow_nonneg (h1p p (hS_sub hp)) 4) (Nat.cast_nonneg _)))
      (Finset.prod_nonneg fun p hp => h1p p (hPW_sub (Finset.mem_sdiff.mp hp).1)))
      (le_trans zero_le_one (one_le_singSeries5 m))
  have hErr_nn : 0 ≤ 9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
      (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
        ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (by positivity)
  have hSumY : ∀ i, ∑ p ∈ bpY.P i, (1 : ℝ) / p ≤ 1 / 2 :=
    chenBrunPart23_hSum bpS_K0 (le_max_left _ _) bpS_hMK 5 (Y_mid N) le_rfl h5Y
  have hSumB : ∀ j, ∑ p ∈ bpB.P j, (1 : ℝ) / p ≤ 1 / 2 :=
    chenBrunPart23_hSum bpS_K0 (le_max_left _ _) bpS_hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
  have herrY_bd : ∏ i : bpY.ι, (1 + 16 * (if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then 0
      else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ))) ≤ 1 + 1 / 10 ^ 10 :=
    (chenBrunPart23_herr bpS_K0 (le_max_left _ _) bpS_hMK 5 (Y_mid N) le_rfl h5Y (c := 16) (by norm_num) le_rfl).trans (by norm_num)
  have herrB_bd : ∏ j : bpB.ι, (1 + 4 * (if (bpB.P j).card ≤ 1 ∧ 6 ≤ bpB.r j then 0
      else 120 * (2 : ℝ) ^ (2 * bpB.r j + 1) / (((2 * bpB.r j + 1).factorial : ℕ) : ℝ))) ≤ 1 + 1 / 10 ^ 11 :=
    (chenBrunPart23_herr bpS_K0 (le_max_left _ _) bpS_hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ (c := 4) (by norm_num) (by norm_num)).trans (by norm_num)
  have hPW_to_box : ∀ n, ∏ p ∈ P_Y \ P_W, (1 - if p ∣ n then (1 : ℝ) else 0) ≤
      FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ n then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) := by
    intro n
    have hbi : P_Y \ P_W = (Finset.univ : Finset bpY.ι).biUnion (fun j => bpY.P j \ P_W) := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpY, hpW⟩; have hp_ico := Finset.mem_filter.mp hpY
        obtain ⟨j, hj⟩ := bpY.hcover p hp_ico.1 hp_ico.2; exact ⟨j, hj, hpW⟩
      · rintro ⟨j, hj, hpW⟩; have hp_pr := bpY.hprime j p hj
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_pr.2.1, hp_pr.2.2.1⟩, hp_pr.1⟩, hpW⟩
    have hdisj : ((Finset.univ : Finset (bpY.ι)) : Set bpY.ι).PairwiseDisjoint (fun j => bpY.P j \ P_W) :=
      fun i _ j _ hij => (bpY.hdisj hij).mono Finset.sdiff_subset Finset.sdiff_subset
    rw [hbi, Finset.prod_biUnion hdisj]; dsimp [FareyBrun.box]
    refine prod_le_prod_nn Finset.univ
      (fun j => ∏ p ∈ bpY.P j \ P_W, (1 - if p ∣ n then (1 : ℝ) else 0))
      (fun j => ErdosStraus.RoughEstimates.truncation (bpY.P j \ P_W) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bpY.r j))
      (fun j _ => Finset.prod_nonneg fun p _ => by split_ifs <;> norm_num)
      (fun j _ => truncation_even_ind_le (bpY.P j \ P_W) (fun p => if p ∣ n then (1 : ℝ) else 0)
        (fun p _ => by split_ifs <;> simp) (bpY.r j))
  have hpair_bd : ∀ a, a < m → pairModel N c₂ (m - a) ≤
      3 * (modelNorm5 (Z_cram N)) ^ 2 *
        (brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
          brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a)) := by
    intro a ham
    have hma : m - a + 2 = m + 2 - a := by omega
    dsimp [pairModel]; split_ifs
    · have h1 := cramer5_le_prod_two_brunU h5Y hYZ bpY bpB (n := m - a)
      have h2 := cramer5_le_prod_two_brunU h5Y hYZ bpY bpB (n := m - a + 2)
      rw [hma] at h2
      have h12 := mul_le_mul h1 h2 (by dsimp [cramer5]; split_ifs <;> simp [hm_nn])
        (mul_nonneg (hm_nn _) (mul_nonneg (hbrunY_nn _) (hbrunB_nn _)))
      have h3 := mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 3)
      rw [hma]; linarith only [h3]
    · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (hbrunY_nn _) (hbrunY_nn _)) (hbrunB_nn _)) (hbrunB_nn _))
  have hconst_le :
      ((m - winLo N : ℕ) : ℝ) / 18 * 9 *
        ((modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
          (∏ p ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 4) *
          (∏ p ∈ (Finset.Ico (Y_mid N) (Z_cram N + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 2)) *
        (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) ≤ (1001 / 1000 : ℝ) * (N : ℝ) := by
    have hm18 : ((m - winLo N : ℕ) : ℝ) / 18 * 9 ≤ (N : ℝ) := by
      have hleR : ((m - winLo N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : m - winLo N ≤ 2 * N)
      linarith only [hleR]
    have hcanc := modelNorm5_Ymid_Zcram_cancel (Y_mid N) (Z_cram N) hY20 hYZ
    have hc1 : 0 ≤ (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
        (∏ p ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 4) *
        (∏ p ∈ (Finset.Ico (Y_mid N) (Z_cram N + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 2) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_) ?_
      · exact Finset.prod_nonneg fun p hp => pow_nonneg (by
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5]) 4
      · exact Finset.prod_nonneg fun p hp => pow_nonneg (by
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h5Y.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5]) 2
    have hm2 := mul_le_mul hm18 hcanc hc1 (by positivity)
    have hnum : (N : ℝ) * (10002 / 10000 : ℝ) * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) ≤ (1001 / 1000 : ℝ) * (N : ℝ) := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _; nlinarith only [hN0]
    calc _ = (((m - winLo N : ℕ) : ℝ) / 18 * 9 *
          ((modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (∏ p ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 4) *
            (∏ p ∈ (Finset.Ico (Y_mid N) (Z_cram N + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 2))) *
          (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) := by ring
      _ ≤ ((N : ℝ) * (10002 / 10000 : ℝ)) * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 (by norm_num)) (by norm_num)
      _ = (N : ℝ) * (10002 / 10000 : ℝ) * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) := by ring
      _ ≤ (1001 / 1000 : ℝ) * (N : ℝ) := hnum
  have hsub_le_crt : ∀ (gA gB : ℕ → ℝ),
      (∀ a ∈ Finset.Ioc (winLo N) m, 0 ≤ gB a) →
      (∀ a ∈ Finset.Ioc (winLo N) m, a < m → m - a ∈ winI N →
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          gA a * pairModel N c₂ (m - a) ≤
        (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2) * gB a) →
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          gA a * pairModel N c₂ (m - a) else 0) ≤
      (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2) *
        ∑ a ∈ Finset.Ioc (winLo N) m, gB a := by
    intro gA gB hgB_nn hpt
    have hsub_set : Finset.Ioc (winLo N) m ⊆ winI N := fun a ha => by
      simp only [winI, Finset.mem_Ioc] at ha ⊢; exact ⟨ha.1, ha.2.trans hm_le2N⟩
    have hsum_eq :
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            gA a * pairModel N c₂ (m - a) else 0) =
        ∑ a ∈ Finset.Ioc (winLo N) m, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            gA a * pairModel N c₂ (m - a) else 0) := by
      refine (Finset.sum_subset hsub_set fun a ha hnot => ?_).symm
      simp only [winI, Finset.mem_Ioc] at ha hnot
      rw [if_neg (fun h => by omega)]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · rw [if_pos hcond]; exact hpt a ha hcond.1 hcond.2
    · rw [if_neg hcond]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (hgB_nn a ha)
  have hkill : ∀ (a : ℕ), a < m → (∀ p ∈ S, p ∈ P_Y) →
      (∃ p ∈ S, p ∣ m - a ∨ p ∣ m - a + 2) → pairModel N c₂ (m - a) = 0 := by
    rintro a _ hSY ⟨p, hpS, hp_dvd⟩
    have hpZ : p ∈ primes5 (Z_cram N) := hPY_sub_Z (hSY p hpS)
    have hcz : ∀ n, p ∣ n → cramer5 (Z_cram N) n = 0 := fun n hpn => by
      dsimp [cramer5]; rw [if_neg (fun h => h p hpZ hpn)]
    dsimp [pairModel]; split_ifs
    · rcases hp_dvd with hd | hd
      · rw [hcz (m - a) hd, mul_zero, zero_mul]
      · rw [hcz (m - a + 2) hd, mul_zero]
    · rfl
  have hprod_nn : 0 ≤ (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m := by
    have h1p : ∀ p ∈ P_Y, (0 : ℝ) ≤ (1 - (1 : ℝ) / p)⁻¹ := fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5])
    refine mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun p hp => div_nonneg (pow_nonneg (h1p p (hS_sub hp)) 4) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun p hp => h1p p (hPW_sub (Finset.mem_sdiff.mp hp).1)))
      (le_trans zero_le_one (one_le_singSeries5 m))
  cases swap02
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hSm : ∀ p ∈ S, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4
    · have hcrt := global_crt_block_avg_bound bpY bpB h5Y hSumY hSumB herrY_bd herrB_bd
        m (winLo N) m c₁ hLU le_rfl hm_pos S P_W hS_sub hSW hSm
      have hsub := hsub_le_crt
        (fun a => brunU_part bpY a * (if ∀ q ∈ S, q ∣ a + 2 then (1 : ℝ) else 0) *
          (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0)))
        (fun a => (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a + 2 then (1 : ℝ) else 0) *
          brunU_part bpY a *
          FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a + 2 then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
          brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
          brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a))
        (fun a _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by split_ifs <;> norm_num) (hbrunY_nn _))
          (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _))
          (hbrunY_nn _)) (hbrunY_nn _)) (hbrunB_nn _)) (hbrunB_nn _))
        (fun a _ ham _ => by
          by_cases hcS : a ≡ c₁ [MOD 18] ∧ ∀ q ∈ S, q ∣ a + 2
          · rw [if_pos hcS.1, if_pos hcS.2, if_pos hcS]
            have h1 : brunU_part bpY a * 1 * ∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0) ≤
                brunU_part bpY a * FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a + 2 then (1 : ℝ) else 0)
                  (fun j => 2 * bpY.r j) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left (hPW_to_box (a + 2)) (hbrunY_nn _)
            have h2 := mul_le_mul h1 (hpair_bd a ham) (hpair_nn _) (mul_nonneg (hbrunY_nn _)
              (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _))
            have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (modelNorm5 (Y_mid N))))
            refine (le_of_eq (by ring)).trans (h3.trans_eq (by ring))
          · have hzero : (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                (brunU_part bpY a * (if ∀ q ∈ S, q ∣ a + 2 then (1 : ℝ) else 0) *
                  (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
                pairModel N c₂ (m - a) = 0 := by
              rw [not_and_or] at hcS; rcases hcS with h | h <;> simp [h]
            rw [hzero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                (by split_ifs <;> norm_num) (hbrunY_nn _))
                (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _))
                (hbrunY_nn _)) (hbrunY_nn _)) (hbrunB_nn _)) (hbrunB_nn _)))
      have hcrt' := mul_le_mul_of_nonneg_left hcrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (modelNorm5 (Y_mid N)))) (sq_nonneg (modelNorm5 (Z_cram N))))
      rw [Finset.inter_eq_right.mpr hPW_sub] at hcrt'
      refine (hsub.trans hcrt').trans ?_
      rw [mul_add]; refine add_le_add ?_ le_rfl
      have hmain_eq :
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2) *
            (((m - winLo N : ℕ) : ℝ) / 18 *
              (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) *
              (∏ p ∈ Finset.Ico (Y_mid N) (Z_cram N + 1) with Nat.Prime p, (1 - (1 : ℝ) / p) ^ 2) *
              (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
              (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) *
              singSeries5 m * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11)) =
          (((m - winLo N : ℕ) : ℝ) / 18 * 9 *
            ((modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
              (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) *
              (∏ p ∈ Finset.Ico (Y_mid N) (Z_cram N + 1) with Nat.Prime p, (1 - (1 : ℝ) / p) ^ 2)) *
            (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11)) *
            ((∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m) := by ring
      rw [hmain_eq]
      exact (mul_le_mul_of_nonneg_right hconst_le hprod_nn).trans_eq (by ring)
    · push Not at hSm
      have hzero : ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (brunU_part bpY a * (if ∀ q ∈ S, q ∣ a + 2 then (1 : ℝ) else 0) *
            (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with hcond h1 h2
        · obtain ⟨p, hpS, hp_dvd⟩ := hSm
          have hpair0 : pairModel N c₂ (m - a) = 0 := by
            refine hkill a hcond.1 (fun q hq => hS_sub hq) ⟨p, hpS, ?_⟩
            by_cases hpm2 : p ∣ m + 2
            · left; have heq : m + 2 = (m - a) + (a + 2) := by omega
              exact (Nat.dvd_add_left (h2 p hpS)).mp (heq ▸ hpm2)
            · right; have heq : m + 4 = (m - a + 2) + (a + 2) := by omega
              exact (Nat.dvd_add_left (h2 p hpS)).mp (heq ▸ hp_dvd hpm2)
          rw [hpair0, mul_zero]
        · ring
        · ring
        · ring
        · rfl
      exact hzero.trans_le (add_nonneg hMain_nn hErr_nn)
  · simp only [↓reduceIte]
    by_cases hSm : ∀ p ∈ S, ¬ p ∣ m ∧ ¬ p ∣ m + 2
    · have hcrt := global_crt_block_avg_bound_swap bpY bpB h5Y hSumY hSumB herrY_bd herrB_bd
        m (winLo N) m c₁ hLU le_rfl hm_pos S P_W hS_sub hSW hSm
      have hsub := hsub_le_crt
        (fun a => (if ∀ q ∈ S, q ∣ a then (1 : ℝ) else 0) *
          (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2))
        (fun a => (if a ≡ c₁ [MOD 18] ∧ ∀ p ∈ S, p ∣ a then (1 : ℝ) else 0) *
          FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) *
          brunU_part bpY (a + 2) *
          brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
          brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a))
        (fun a _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by split_ifs <;> norm_num)
          (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _))
          (hbrunY_nn _)) (hbrunY_nn _)) (hbrunY_nn _)) (hbrunB_nn _)) (hbrunB_nn _))
        (fun a _ ham _ => by
          by_cases hcS : a ≡ c₁ [MOD 18] ∧ ∀ q ∈ S, q ∣ a
          · rw [if_pos hcS.1, if_pos hcS.2, if_pos hcS]
            have h1 : 1 * (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2) ≤
                FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a then (1 : ℝ) else 0)
                  (fun j => 2 * bpY.r j) * brunU_part bpY (a + 2) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right (hPW_to_box a) (hbrunY_nn _)
            have h2 := mul_le_mul h1 (hpair_bd a ham) (hpair_nn _) (mul_nonneg
              (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _)
              (hbrunY_nn _))
            have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (modelNorm5 (Y_mid N))))
            refine (le_of_eq (by ring)).trans (h3.trans_eq (by ring))
          · have hzero : (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                ((if ∀ q ∈ S, q ∣ a then (1 : ℝ) else 0) *
                  (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)) *
                pairModel N c₂ (m - a) = 0 := by
              rw [not_and_or] at hcS; rcases hcS with h | h <;> simp [h]
            rw [hzero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                (by split_ifs <;> norm_num)
                (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _))
                (hbrunY_nn _)) (hbrunY_nn _)) (hbrunY_nn _)) (hbrunB_nn _)) (hbrunB_nn _)))
      have hcrt' := mul_le_mul_of_nonneg_left hcrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (modelNorm5 (Y_mid N)))) (sq_nonneg (modelNorm5 (Z_cram N))))
      rw [Finset.inter_eq_right.mpr hPW_sub] at hcrt'
      refine (hsub.trans hcrt').trans ?_
      rw [mul_add]; refine add_le_add ?_ le_rfl
      have hmain_eq :
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2) *
            (((m - winLo N : ℕ) : ℝ) / 18 *
              (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) *
              (∏ p ∈ Finset.Ico (Y_mid N) (Z_cram N + 1) with Nat.Prime p, (1 - (1 : ℝ) / p) ^ 2) *
              (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
              (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) *
              singSeries5 m * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11)) =
          (((m - winLo N : ℕ) : ℝ) / 18 * 9 *
            ((modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
              (∏ p ∈ P_Y, (1 - (1 : ℝ) / p) ^ 4) *
              (∏ p ∈ Finset.Ico (Y_mid N) (Z_cram N + 1) with Nat.Prime p, (1 - (1 : ℝ) / p) ^ 2)) *
            (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11)) *
            ((∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m) := by ring
      rw [hmain_eq]
      exact (mul_le_mul_of_nonneg_right hconst_le hprod_nn).trans_eq (by ring)
    · push Not at hSm
      have hzero : ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          ((if ∀ q ∈ S, q ∣ a then (1 : ℝ) else 0) *
            (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)) *
          pairModel N c₂ (m - a) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with hcond h1 h2
        · obtain ⟨p, hpS, hp_dvd⟩ := hSm
          have hpair0 : pairModel N c₂ (m - a) = 0 := by
            refine hkill a hcond.1 (fun q hq => hS_sub hq) ⟨p, hpS, ?_⟩
            by_cases hpm : p ∣ m
            · left; have heq : m = (m - a) + a := by omega
              exact (Nat.dvd_add_left (h2 p hpS)).mp (heq ▸ hpm)
            · right; have heq : m + 2 = (m - a + 2) + a := by omega
              exact (Nat.dvd_add_left (h2 p hpS)).mp (heq ▸ hp_dvd hpm)
          rw [hpair0, mul_zero]
        · ring
        · ring
        · ring
        · rfl
      exact hzero.trans_le (add_nonneg hMain_nn hErr_nn)

private lemma boxConv_brun_elem_W_le_sharp
    (N : ℕ) (hN2 : 2 ≤ N) (hwin : winLo N ≤ N)
    (h5Y : 5 ≤ Y_mid N) (hY20 : 20000 ≤ Y_mid N) (hYZ : Y_mid N ≤ Z_cram N + 1)
    (bp : ChenBrunPart 5 (Y_mid N)) (hbpK : 10000 ≤ bp.K₀)
    (m c₁ c₂ : ℕ) (hm : m ∈ Finset.Ioc N (2 * N))
    (W : Finset bp.ι) (swap02 : Bool) :
    let bpY := bpY_N N h5Y
    let bpB := chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
    ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
      (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
      (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      (if swap02 then
        (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
          (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) *
          brunU_part bpY (a + 2)
       else
        brunU_part bpY a *
          (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
          (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
      pairModel N c₂ (m - a)
    else 0) ≤
      (∏ i ∈ W, bpS_x_sharp bp i) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m +
      ((W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℝ) *
        (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
          (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
            ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) := by
  classical
  intro bpY bpB
  have hRHS_nn : 0 ≤ (∏ i ∈ W, bpS_x_sharp bp i) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m +
      ((W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℝ) *
        (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
          (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
            ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) := add_nonneg
      (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => bpS_x_sharp_nonneg bp i) (by positivity))
      (le_trans zero_le_one (one_le_singSeries5 m)))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (by positivity)))
  by_cases hcard : ∀ i ∈ W, 2 * bp.r i + 1 ≤ (bp.P i).card
  · set P_Y := (Finset.Ico 5 (Y_mid N)).filter Nat.Prime
    set P_W := W.biUnion bp.P
    have hPW_sub : P_W ⊆ P_Y := fun p hp => by
      obtain ⟨i, _, hpP⟩ := Finset.mem_biUnion.mp hp
      have hp_pr := bp.hprime i p hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_pr.2.1, hp_pr.2.2.1⟩, hp_pr.1⟩
    have hgt_W : ∀ i ∈ W, ∀ p ∈ bp.P i, 10000 < p := fun i hi p hpP => by
      rcases bp.hr_small_or_gt i with ⟨hc1, hr6⟩ | hgt
      · exfalso; have := hcard i hi; omega
      · exact hbpK.trans_lt (hgt p hpP)
    have hcomp_eq : ∀ n, ∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ n then (1 : ℝ) else 0) =
        ∏ p ∈ P_Y \ P_W, (1 - if p ∣ n then (1 : ℝ) else 0) := by
      intro n
      have hbi : (Finset.univ \ W).biUnion bp.P = P_Y \ P_W := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, P_W, P_Y, Finset.mem_filter]
        constructor
        · rintro ⟨i, hiW, hpP⟩; have hp_pr := bp.hprime i p hpP
          refine ⟨⟨Finset.mem_Ico.mpr ⟨hp_pr.2.1, hp_pr.2.2.1⟩, hp_pr.1⟩, ?_⟩
          rintro ⟨j, hjW, hpj⟩
          exact (Finset.disjoint_left.mp (bp.hdisj (fun (h : i = j) => hiW (h ▸ hjW))) hpP) hpj
        · rintro ⟨⟨hico, hp_pr⟩, hnot⟩
          obtain ⟨i, hi⟩ := bp.hcover p hico hp_pr
          exact ⟨i, fun hiW => hnot ⟨i, hiW, hi⟩, hi⟩
      rw [← hbi, Finset.prod_biUnion (fun i _ j _ hij => bp.hdisj hij)]
    have helem_eq : ∀ n,
        ∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r i + 1) =
        ∑ f ∈ W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1)),
          if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ n then (1 : ℝ) else 0 := by
      intro n; dsimp [ErdosStraus.RoughEstimates.elementary]; rw [Finset.prod_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hdisj : ((W.attach : Finset W) : Set W).PairwiseDisjoint (fun i => f i.1 i.2) := by
        intro i _ j _ hij
        exact (bp.hdisj (fun h => hij (Subtype.ext h))).mono
          (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1
          (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf j.1 j.2)).1
      rw [← Finset.prod_biUnion hdisj]
      by_cases hall : ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ n
      · rw [if_pos hall]; exact Finset.prod_eq_one fun q hq => by rw [if_pos (hall q hq)]
      · rw [if_neg hall]; push Not at hall; obtain ⟨q, hq, hnq⟩ := hall
        exact Finset.prod_eq_zero hq (by rw [if_neg hnq])
    have hsplit_sum :
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then
            (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)
           else
            brunU_part bpY a *
              (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) =
        ∑ f ∈ W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1)),
          ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (if swap02 then
              (if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ a then (1 : ℝ) else 0) *
                (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)
             else
              brunU_part bpY a *
                (if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ a + 2 then (1 : ℝ) else 0) *
                (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a) else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hcond : a < m ∧ m - a ∈ winI N
      · rw [if_pos hcond]; simp only [if_pos hcond]
        cases swap02
        · simp only [Bool.false_eq_true, ↓reduceIte, helem_eq (a + 2), hcomp_eq (a + 2), Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun f _ => by ring
        · simp only [↓reduceIte, helem_eq a, hcomp_eq a, Finset.mul_sum, Finset.sum_mul]
      · simp [hcond]
    rw [hsplit_sum]
    have hinv_nn : ∀ i ∈ W, 0 ≤ ∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹ := fun i _ =>
      Finset.prod_nonneg fun p hpP => by
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (bp.hprime i p hpP).2.2.2
        exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5])
    have hf_le : ∀ f ∈ W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1)),
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then
            (if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ a then (1 : ℝ) else 0) *
              (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)
           else
            brunU_part bpY a *
              (if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ a + 2 then (1 : ℝ) else 0) *
              (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) ≤
        (∏ i ∈ W.attach, ((∏ p ∈ bp.P i.1, (1 - (1 : ℝ) / p)⁻¹) *
            ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p)) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m +
        9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
          (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
            ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) := by
      intro f hf
      set S_f := W.attach.biUnion (fun i => f i.1 i.2)
      have hSf_PW : S_f ⊆ P_W := fun p hp => by
        obtain ⟨i, _, hpf⟩ := Finset.mem_biUnion.mp hp
        exact Finset.mem_biUnion.mpr ⟨i.1, i.2, (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1 hpf⟩
      have h1 := boxConv_elem_S_bound_sharp N hN2 hwin h5Y hY20 hYZ m c₁ c₂ hm S_f P_W
        (hSf_PW.trans hPW_sub) hSf_PW hPW_sub swap02
      refine h1.trans (add_le_add ?_ le_rfl)
      have hprod_S :
          (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹) ≤
          ∏ i ∈ W.attach, ((∏ p ∈ bp.P i.1, (1 - (1 : ℝ) / p)⁻¹) *
            ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p) := by
        have hp_rew : ∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) =
            (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹) * (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ)) := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ => by ring
        rw [hp_rew]
        have hPW_sdiff : (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹) * (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹) =
            ∏ p ∈ P_W, (1 - (1 : ℝ) / p)⁻¹ := by rw [mul_comm]; exact Finset.prod_sdiff hSf_PW
        have hPW_eq : ∏ p ∈ P_W, (1 - (1 : ℝ) / p)⁻¹ = ∏ i ∈ W, ∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹ :=
          Finset.prod_biUnion (fun i _ j _ hij => bp.hdisj hij)
        have hS_bd : ∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ) ≤
            ∏ i ∈ W.attach, ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p := by
          have hdisj : ((W.attach : Finset W) : Set W).PairwiseDisjoint (fun i => f i.1 i.2) := fun i _ j _ hij =>
            (bp.hdisj (fun h => hij (Subtype.ext h))).mono
              (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1
              (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf j.1 j.2)).1
          rw [Finset.prod_biUnion hdisj]
          refine prod_le_prod_nn W.attach _ _
            (fun i _ => Finset.prod_nonneg fun p hp => by
              have hpR : (10000 : ℝ) < (p : ℝ) := by exact_mod_cast hgt_W i.1 i.2 p ((Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1 hp)
              exact div_nonneg (pow_nonneg (inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)) 3) (Nat.cast_nonneg _))
            (fun i _ => prod_le_prod_nn (f i.1 i.2) _ _
              (fun p hp => by
                have hpR : (10000 : ℝ) < (p : ℝ) := by exact_mod_cast hgt_W i.1 i.2 p ((Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1 hp)
                exact div_nonneg (pow_nonneg (inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)) 3) (Nat.cast_nonneg _))
              (fun p hp => by
                have hp_gt : 10000 < p := hgt_W i.1 i.2 p ((Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1 hp)
                have hpR : (10000 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
                have h1p : (1 : ℝ) ≤ (1 - (1 : ℝ) / p)⁻¹ := by
                  rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by linarith)]; linarith)]
                  linarith [show (0 : ℝ) ≤ 1 / p from by positivity]
                have h34 : (1 - (1 : ℝ) / p)⁻¹ ^ 3 ≤ (1 - (1 : ℝ) / p)⁻¹ ^ 4 := by
                  calc (1 - (1 : ℝ) / p)⁻¹ ^ 3 = (1 - (1 : ℝ) / p)⁻¹ ^ 3 * 1 := (mul_one _).symm
                    _ ≤ (1 - (1 : ℝ) / p)⁻¹ ^ 3 * (1 - (1 : ℝ) / p)⁻¹ := mul_le_mul_of_nonneg_left h1p (by positivity)
                    _ = (1 - (1 : ℝ) / p)⁻¹ ^ 4 := by ring
                exact div_le_div_of_nonneg_right (h34.trans (inv_one_sub_prime_pow4_le_10k hp_gt)) (Nat.cast_nonneg _)))
        have hcomb_eq :
            ((∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹) * (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ))) *
              (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹) =
            (∏ i ∈ W, ∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹) * (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ)) := by
          rw [← hPW_eq, ← hPW_sdiff]; ring
        rw [hcomb_eq]
        have hmul := mul_le_mul_of_nonneg_left hS_bd (Finset.prod_nonneg hinv_nn)
        refine hmul.trans_eq ?_
        rw [← Finset.prod_attach W (fun i => ∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹), ← Finset.prod_mul_distrib]
      have hss_nn : 0 ≤ ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m :=
        mul_nonneg (by positivity) (le_trans zero_le_one (one_le_singSeries5 m))
      calc (1001 / 1000 : ℝ) * (N : ℝ) * (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
              (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m
          = ((∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹)) *
              (((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m) := by ring
        _ ≤ (∏ i ∈ W.attach, ((∏ p ∈ bp.P i.1, (1 - (1 : ℝ) / p)⁻¹) *
              ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p)) * (((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m) :=
            mul_le_mul_of_nonneg_right hprod_S hss_nn
        _ = _ := by ring
    have hsum_f := Finset.sum_le_sum hf_le
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_f
    refine hsum_f.trans (add_le_add ?_ le_rfl)
    have hpull :
        ∑ f ∈ W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1)),
          (∏ i ∈ W.attach, ((∏ p ∈ bp.P i.1, (1 - (1 : ℝ) / p)⁻¹) *
              ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p)) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m =
        (∑ f ∈ W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1)),
          ∏ i ∈ W.attach, ((∏ p ∈ bp.P i.1, (1 - (1 : ℝ) / p)⁻¹) *
              ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p)) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m := by
      simp only [← Finset.sum_mul]
    rw [hpull]
    have hprod_sum :
        ∑ f ∈ W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1)),
          ∏ i ∈ W.attach, ((∏ p ∈ bp.P i.1, (1 - (1 : ℝ) / p)⁻¹) *
              ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p) ≤
        ∏ i ∈ W, bpS_x_sharp bp i := by
      have heq :
          ∑ f ∈ W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1)),
            ∏ i ∈ W.attach, ((∏ p ∈ bp.P i.1, (1 - (1 : ℝ) / p)⁻¹) *
                ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p) =
          ∏ i ∈ W, ((∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹) *
              ErdosStraus.RoughEstimates.elementary (bp.P i) (fun p => (10005 / 10000 : ℝ) / p) (2 * bp.r i + 1)) := by
        dsimp [ErdosStraus.RoughEstimates.elementary]; simp only [Finset.mul_sum]; rw [Finset.prod_sum]
      rw [heq]
      refine prod_le_prod_nn W _ _
        (fun i hi => mul_nonneg (hinv_nn i hi) (Finset.sum_nonneg fun u _ => Finset.prod_nonneg fun p _ => by positivity))
        (fun i hi => by
          dsimp [bpS_x_sharp]; rw [if_neg (not_lt.mpr (hcard i hi))]
          have he := elementary_le_sum_pow_div_fact (bp.P i) (fun p => (10005 / 10000 : ℝ) / p)
            (fun p _ => by positivity) (2 * bp.r i + 1)
          exact (mul_le_mul_of_nonneg_left he (hinv_nn i hi)).trans_eq (by ring))
    have hss_nn : 0 ≤ ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m :=
      mul_nonneg (by positivity) (le_trans zero_le_one (one_le_singSeries5 m))
    calc _ = (∑ f ∈ W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1)),
            ∏ i ∈ W.attach, ((∏ p ∈ bp.P i.1, (1 - (1 : ℝ) / p)⁻¹) *
                ∏ p ∈ f i.1 i.2, (10005 / 10000 : ℝ) / p)) * (((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m) := by ring
      _ ≤ (∏ i ∈ W, bpS_x_sharp bp i) * (((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m) :=
          mul_le_mul_of_nonneg_right hprod_sum hss_nn
      _ = _ := by ring
  · push Not at hcard; obtain ⟨i₀, hi0_mem, hi0_lt⟩ := hcard
    have helem0 : ∀ n, ∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i)
        (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r i + 1) = 0 := fun n => by
      refine Finset.prod_eq_zero hi0_mem ?_
      dsimp [ErdosStraus.RoughEstimates.elementary]
      rw [Finset.powersetCard_eq_empty.mpr hi0_lt, Finset.sum_empty]
    have hzero : ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then
          (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
            (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)
         else
          brunU_part bpY a *
            (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
            (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
        pairModel N c₂ (m - a) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      cases swap02 <;> simp [helem0]
    exact hzero.trans_le hRHS_nn

private lemma boxConv_brunU_sub_ind_sharp_core
    (N : ℕ) (hN2 : 2 ≤ N) (hwin : winLo N ≤ N)
    (h5Y : 5 ≤ Y_mid N) (hY20 : 20000 ≤ Y_mid N) (hYZ : Y_mid N ≤ Z_cram N + 1)
    (bp : ChenBrunPart 5 (Y_mid N)) (hbpK : 10000 ≤ bp.K₀)
    {B_x B_tot : ℝ} (hBx0 : 0 ≤ B_x) (hBx_half : B_x ≤ 1 / 1000)
    (hsum_x_bd : ∑ i : bp.ι, bpS_x_sharp bp i ≤ B_x)
    (hB_tot : B_x * (1002 / 1000 : ℝ) * (1001 / 1000 : ℝ) + 1 / 10 ^ 20 ≤ B_tot)
    (hcerr_body :
      let bpY := bpY_N N h5Y
      let bpB := chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
      ((Fintype.card bp.ι : ℝ) + 1) *
        ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) *
        ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
        ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2 *
        9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ))
    (swap02 : Bool)
    (c₁ c₂ : ℕ) {K : ℝ} (hK : 0 ≤ K) (h : ℕ → ℝ)
    (hh : ∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b)
    (m : ℕ) (hm : m ∈ Finset.Ioc N (2 * N)) :
    let bpY := bpY_N N h5Y
    boxConv N
      (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
        (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then (brunU_part bp a - ind_lt 5 (Y_mid N) a) * brunU_part bpY (a + 2)
         else brunU_part bpY a * (brunU_part bp (a + 2) - ind_lt 5 (Y_mid N) (a + 2))))
      h m ≤ B_tot * (K + 1) * (N : ℝ) * singSeries5 m := by
  intro bpY
  set bpB := chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
  have hbrunY_nn : ∀ n, 0 ≤ brunU_part bpY n := fun n => by
    dsimp [brunU_part, ChenBridge.brunUpper, FareyBrun.box]
    exact Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  have hdiff_nn : ∀ a, 0 ≤ (if swap02 then (brunU_part bp a - ind_lt 5 (Y_mid N) a) * brunU_part bpY (a + 2)
      else brunU_part bpY a * (brunU_part bp (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) := fun a => by
    cases swap02 <;> simp
    · exact mul_nonneg (hbrunY_nn _) (brunU_part_sub_ind_lt_le bp (a + 2)).1
    · exact mul_nonneg (brunU_part_sub_ind_lt_le bp a).1 (hbrunY_nn _)
  have hbox_K :
      boxConv N
        (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then (brunU_part bp a - ind_lt 5 (Y_mid N) a) * brunU_part bpY (a + 2)
           else brunU_part bpY a * (brunU_part bp (a + 2) - ind_lt 5 (Y_mid N) (a + 2)))) h m ≤
      K * ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then (brunU_part bp a - ind_lt 5 (Y_mid N) a) * brunU_part bpY (a + 2)
         else brunU_part bpY a * (brunU_part bp (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) *
        pairModel N c₂ (m - a) else 0) := by
    dsimp [boxConv, boxConvOn]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · simp only [if_pos hcond]
      have hf_nn : 0 ≤ (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then (brunU_part bp a - ind_lt 5 (Y_mid N) a) * brunU_part bpY (a + 2)
           else brunU_part bpY a * (brunU_part bp (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) :=
        mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))) (hdiff_nn a)
      exact (mul_le_mul_of_nonneg_left (hh (m - a) hcond.2).2 hf_nn).trans_eq (by ring)
    · simp only [if_neg hcond, mul_zero, le_rfl]
  have hsum_W :
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then (brunU_part bp a - ind_lt 5 (Y_mid N) a) * brunU_part bpY (a + 2)
         else brunU_part bpY a * (brunU_part bp (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) *
        pairModel N c₂ (m - a) else 0) ≤
      ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then
            (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)
           else
            brunU_part bpY a *
              (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun a _ => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · simp only [if_pos hcond]
      have hsub := brunU_part_sub_ind_lt_le bp (if swap02 then a else a + 2)
      have hpair_nn : 0 ≤ pairModel N c₂ (m - a) := by
        dsimp [pairModel]; split_ifs
        · refine mul_nonneg (mul_nonneg (by norm_num) ?_) ?_ <;> (dsimp [cramer5]; split_ifs <;> simp [hm_nn])
        · norm_num
      have hpre : 0 ≤ (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) :=
        mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
      cases swap02
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsub ⊢
        have hpull :
            ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
              (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
              (brunU_part bpY a *
                (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
                (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) * pairModel N c₂ (m - a) =
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (brunU_part bpY a * ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
              (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) * pairModel N c₂ (m - a) := by
          simp only [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun W _ => by ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub.2 (hbrunY_nn a)) hpre) hpair_nn
      · simp only [↓reduceIte] at hsub ⊢
        have hpull :
            ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
              (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
              ((∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
                (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) * brunU_part bpY (a + 2)) * pairModel N c₂ (m - a) =
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            ((∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
              (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bp.P i, (1 - if p ∣ a then (1 : ℝ) else 0))) * brunU_part bpY (a + 2)) * pairModel N c₂ (m - a) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        rw [hpull]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub.2 (hbrunY_nn (a + 2))) hpre) hpair_nn
    · simp [hcond]
  have hW_bd := Finset.sum_le_sum fun W (_ : W ∈ (Finset.univ : Finset bp.ι).powerset.filter Finset.Nonempty) =>
    boxConv_brun_elem_W_le_sharp N hN2 hwin h5Y hY20 hYZ bp hbpK m c₁ c₂ hm W swap02
  rw [Finset.sum_add_distrib] at hW_bd
  have hexp_Bx : Real.exp B_x ≤ 1002 / 1000 := by
    rw [← inv_inv (Real.exp B_x), ← Real.exp_neg]
    exact (inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-B_x)])).trans
      ((inv_anti₀ (by norm_num) (by linarith : (1 - (1 / 1000 : ℝ)) ≤ 1 - B_x)).trans (by norm_num))
  have hsum_x : ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty, ∏ i ∈ W, bpS_x_sharp bp i ≤
      B_x * (1002 / 1000 : ℝ) := by
    have hsp := (sum_nonempty_powerset_prod_le (bpS_x_sharp bp) (bpS_x_sharp_nonneg bp) (hsum_x_bd.trans (by linarith))).1
    exact hsp.trans (mul_le_mul hsum_x_bd ((Real.exp_le_exp.mpr hsum_x_bd).trans hexp_Bx) (Real.exp_pos _).le hBx0)
  have hCRT_tot :
      ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
        (∏ i ∈ W, bpS_x_sharp bp i) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m ≤
      (B_x * (1002 / 1000 : ℝ) * (1001 / 1000 : ℝ)) * (N : ℝ) * singSeries5 m := by
    have heq : ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
          (∏ i ∈ W, bpS_x_sharp bp i) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m =
        (∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty, ∏ i ∈ W, bpS_x_sharp bp i) *
          (((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m) := by simp only [mul_assoc, ← Finset.sum_mul]
    rw [heq]
    have hss_nn : 0 ≤ ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m :=
      mul_nonneg (by positivity) (le_trans zero_le_one (one_le_singSeries5 m))
    exact (mul_le_mul_of_nonneg_right hsum_x hss_nn).trans_eq (by ring)
  have hErr_tot :
      ∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
        ((W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℝ) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) ≤
      (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := by
    rw [← Finset.sum_mul]
    have hcard_le : (∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
        ((W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℝ)) ≤
        ((Fintype.card bp.ι : ℝ) + 1) * ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) := by
      have hnat : ((∑ W ∈ (Finset.univ : Finset bp.ι).powerset with W.Nonempty,
          (W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℕ) : ℝ) ≤
          ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) := by
        exact_mod_cast sum_pi_powersetCard_card_le bp _
      push_cast at hnat
      exact hnat.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ Fintype.card bp.ι from Nat.cast_nonneg _]))
    have hfac_nn : 0 ≤ 9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
        (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
          ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (pow_nonneg (Nat.cast_nonneg _) 2))
    have hmul := mul_le_mul_of_nonneg_right hcard_le hfac_nn
    have hN_nn : (0 : ℝ) ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := by positivity
    calc _ ≤ _ := hmul
      _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := (le_of_eq (by ring)).trans hcerr_body
      _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := le_mul_of_one_le_right hN_nn (one_le_singSeries5 m)
  have htot :
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then (brunU_part bp a - ind_lt 5 (Y_mid N) a) * brunU_part bpY (a + 2)
         else brunU_part bpY a * (brunU_part bp (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) *
        pairModel N c₂ (m - a) else 0) ≤
      B_tot * (N : ℝ) * singSeries5 m := by
    have hnn : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_singSeries5 m))
    calc _ ≤ _ := hsum_W.trans hW_bd
      _ ≤ (B_x * (1002 / 1000 : ℝ) * (1001 / 1000 : ℝ)) * (N : ℝ) * singSeries5 m + (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := add_le_add
            hCRT_tot hErr_tot
      _ = (B_x * (1002 / 1000 : ℝ) * (1001 / 1000 : ℝ) + 1 / 10 ^ 20) * ((N : ℝ) * singSeries5 m) := by ring
      _ ≤ B_tot * ((N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_right hB_tot hnn
      _ = _ := by ring
  have hBt_nn : 0 ≤ B_tot := le_trans (by positivity) hB_tot
  calc _ ≤ K * (B_tot * (N : ℝ) * singSeries5 m) := hbox_K.trans (mul_le_mul_of_nonneg_left htot hK)
    _ ≤ (K + 1) * (B_tot * (N : ℝ) * singSeries5 m) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hBt_nn (Nat.cast_nonneg _)) (le_trans zero_le_one (one_le_singSeries5 m)))
    _ = B_tot * (K + 1) * (N : ℝ) * singSeries5 m := by ring

/-- Public sharp bound: `boxConv` of `U_A * (B_U(a+2) - ind(a+2))` is `≤ (18 / 10^17) * (K+1) * N * singSeries5 m`. -/
lemma boxConv_bpS_BU_sub_ind_le :
    ∀ᶠ N in Filter.atTop, ∃ (h5Y : 5 ≤ Y_mid N),
      ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
        ∀ (h : ℕ → ℝ),
          (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
          ∀ m ∈ Finset.Ioc N (2 * N),
            boxConv N
              (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                brunU_part (bpY_N N h5Y) a * (B_U N (a + 2) - ind_lt 5 (Y_mid N) (a + 2)))
              h m ≤ (18 / 10 ^ 17 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    dsimp only [Function.comp_apply] at hbig
    exact_mod_cast (by linarith [hbig, hY.2.2.2.2.2.1] : (20000 : ℝ) ≤ (Y_mid N : ℝ))
  filter_upwards [Y_mid_eventually, winLo_le_N_eventually, hev_ym,
    choices_prod_err_bpS_bpY_ev, bpS_x_sharp_sum_le_ev] with N hY hwin hY20 hcerr hbx
  obtain ⟨h5Y, hYZ, hcerrS, _⟩ := hcerr
  obtain ⟨h5Y', hbx'⟩ := hbx
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  have h1 := boxConv_brunU_sub_ind_sharp_core N hY.1 hwin h5Y hY20 hYZ (bpS_Y N h5Y) (le_max_left _ _)
    (B_x := 17 / 10 ^ 17) (B_tot := 18 / 10 ^ 17) (by norm_num) (by norm_num) hbx' (by norm_num)
    hcerrS false c₁ c₂ hK h hh m hm
  simpa only [Bool.false_eq_true, ↓reduceIte, mul_assoc, B_U_eq_bpS_Y h5Y] using h1

/-- Public sharp bound (swapped): `boxConv` of `(B_U a - ind a) * U_B` is `≤ (18 / 10^17) * (K+1) * N * singSeries5 m`. -/
lemma boxConv_bpS_BU_sub_ind_swap_le :
    ∀ᶠ N in Filter.atTop, ∃ (h5Y : 5 ≤ Y_mid N),
      ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
        ∀ (h : ℕ → ℝ),
          (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
          ∀ m ∈ Finset.Ioc N (2 * N),
            boxConv N
              (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                (B_U N a - ind_lt 5 (Y_mid N) a) * brunU_part (bpY_N N h5Y) (a + 2))
              h m ≤ (18 / 10 ^ 17 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    dsimp only [Function.comp_apply] at hbig
    exact_mod_cast (by linarith [hbig, hY.2.2.2.2.2.1] : (20000 : ℝ) ≤ (Y_mid N : ℝ))
  filter_upwards [Y_mid_eventually, winLo_le_N_eventually, hev_ym,
    choices_prod_err_bpS_bpY_ev, bpS_x_sharp_sum_le_ev] with N hY hwin hY20 hcerr hbx
  obtain ⟨h5Y, hYZ, hcerrS, _⟩ := hcerr
  obtain ⟨h5Y', hbx'⟩ := hbx
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  have h1 := boxConv_brunU_sub_ind_sharp_core N hY.1 hwin h5Y hY20 hYZ (bpS_Y N h5Y) (le_max_left _ _)
    (B_x := 17 / 10 ^ 17) (B_tot := 18 / 10 ^ 17) (by norm_num) (by norm_num) hbx' (by norm_num)
    hcerrS true c₁ c₂ hK h hh m hm
  simpa only [↓reduceIte, mul_assoc, B_U_eq_bpS_Y h5Y] using h1

/-- Public sharp bound: `boxConv` of `U_A * (ind(a+2) - B_L(a+2))` is `≤ (18 / 10^17) * (K+1) * N * singSeries5 m`. -/
lemma boxConv_bpS_ind_sub_BL_le :
    ∀ᶠ N in Filter.atTop, ∃ (h5Y : 5 ≤ Y_mid N),
      ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
        ∀ (h : ℕ → ℝ),
          (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
          ∀ m ∈ Finset.Ioc N (2 * N),
            boxConv N
              (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                brunU_part (bpY_N N h5Y) a * (ind_lt 5 (Y_mid N) (a + 2) - B_L N (a + 2)))
              h m ≤ (18 / 10 ^ 17 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    dsimp only [Function.comp_apply] at hbig
    exact_mod_cast (by linarith [hbig, hY.2.2.2.2.2.1] : (20000 : ℝ) ≤ (Y_mid N : ℝ))
  filter_upwards [Y_mid_eventually, winLo_le_N_eventually, hev_ym,
    choices_prod_err_bpS_bpY_ev, bpS_x_sharp_sum_le_ev] with N hY hwin hY20 hcerr hbx
  obtain ⟨h5Y, hYZ, hcerrS, _⟩ := hcerr
  obtain ⟨_, hbx'⟩ := hbx
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  let bp := bpS_Y N h5Y
  set bpY := bpY_N N h5Y
  set bpB := chenBrunPart23 bpS_K0 (le_max_left _ _) bpS_hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
  have hbrunY_nn : ∀ n, 0 ≤ brunU_part bpY n := fun n => by
    dsimp [brunU_part, ChenBridge.brunUpper, FareyBrun.box]
    exact Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  simp_rw [B_L_eq_bpS_Y h5Y]
  have hbox_K :
      boxConv N
        (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          brunU_part bpY a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bp (a + 2))) h m ≤
      K * ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (brunU_part bpY a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bp (a + 2))) *
        pairModel N c₂ (m - a) else 0) := by
    dsimp [boxConv, boxConvOn]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · simp only [if_pos hcond]
      have hf_nn : 0 ≤ (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          brunU_part bpY a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bp (a + 2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by norm_num) (sq_nonneg _)))
          (hbrunY_nn a)) (ind_lt_sub_brunL_part_le bp (a + 2)).1
      exact (mul_le_mul_of_nonneg_left (hh (m - a) hcond.2).2 hf_nn).trans_eq (by ring)
    · simp only [if_neg hcond, mul_zero, le_rfl]
  have hsum_jV :
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (brunU_part bpY a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bp (a + 2))) * pairModel N c₂ (m - a) else 0) ≤
      ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (brunU_part bpY a *
            (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
            (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) := by
    have hsw :
        ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
          ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (brunU_part bpY a *
              (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a) else 0) =
        ∑ a ∈ winI N, ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
          (if a < m ∧ m - a ∈ winI N then
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (brunU_part bpY a *
              (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a) else 0) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hsw]; refine Finset.sum_le_sum fun a _ => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · rw [if_pos hcond]; simp only [if_pos hcond]
      have hsub := ind_lt_sub_brunL_part_le bp (a + 2)
      have hpair_nn : 0 ≤ pairModel N c₂ (m - a) := by
        dsimp [pairModel]; split_ifs
        · refine mul_nonneg (mul_nonneg (by norm_num) ?_) ?_ <;> (dsimp [cramer5]; split_ifs <;> simp [hm_nn])
        · norm_num
      have hpre : 0 ≤ (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) :=
        mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
      have hpull :
          ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (brunU_part bpY a *
              (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
              (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a) =
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (brunU_part bpY a * ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
            (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
            (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun V _ => by ring
      rw [hpull]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub.2 (hbrunY_nn a)) hpre) hpair_nn
    · simp [hcond]
  have hjV_bd :
      ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (brunU_part bpY a *
            (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bp.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bp.r i + 1)) *
            (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bp.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) ≤
      ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
        ((∏ i ∈ insert j V, bpS_x_sharp bp i) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m +
        (((insert j V).pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℝ) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2))) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun V _ => ?_
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      boxConv_brun_elem_W_le_sharp N hY.1 hwin h5Y hY20 hYZ bp (le_max_left _ _) m c₁ c₂ hm (insert j V) false
  simp only [Finset.sum_add_distrib] at hjV_bd
  have hexp17 : Real.exp (17 / 10 ^ 17 : ℝ) ≤ 10001 / 10000 := by
    rw [← inv_inv (Real.exp (17 / 10 ^ 17 : ℝ)), ← Real.exp_neg]
    have h1 : (1 - 17 / 10 ^ 17 : ℝ) ≤ Real.exp (-(17 / 10 ^ 17 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(17 / 10 ^ 17 : ℝ))]
    exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have hsum_x :
      ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset, ∏ i ∈ insert j V, bpS_x_sharp bp i ≤
      (17 / 10 ^ 17 : ℝ) * (10001 / 10000 : ℝ) := by
    have hsp := (sum_nonempty_powerset_prod_le (bpS_x_sharp bp) (bpS_x_sharp_nonneg bp) (hbx'.trans (by norm_num))).2
    exact hsp.trans (mul_le_mul hbx' ((Real.exp_le_exp.mpr hbx').trans hexp17) (Real.exp_pos _).le (by norm_num))
  have hCRT_tot :
      ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
        (∏ i ∈ insert j V, bpS_x_sharp bp i) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m ≤
      (175 / 10 ^ 18 : ℝ) * (N : ℝ) * singSeries5 m := by
    have heq :
        ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
          (∏ i ∈ insert j V, bpS_x_sharp bp i) * ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m =
        (∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset, ∏ i ∈ insert j V, bpS_x_sharp bp i) *
          (((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m) := by simp only [mul_assoc, ← Finset.sum_mul]
    rw [heq]
    have hss_nn : 0 ≤ ((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m :=
      mul_nonneg (by positivity) (le_trans zero_le_one (one_le_singSeries5 m))
    have hnum : (17 / 10 ^ 17 : ℝ) * (10001 / 10000) * (1001 / 1000) ≤ 175 / 10 ^ 18 := by norm_num
    have hnn : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_singSeries5 m))
    calc _ ≤ ((17 / 10 ^ 17 : ℝ) * (10001 / 10000)) * (((1001 / 1000 : ℝ) * (N : ℝ)) * singSeries5 m) :=
          mul_le_mul_of_nonneg_right hsum_x hss_nn
      _ = ((17 / 10 ^ 17 : ℝ) * (10001 / 10000) * (1001 / 1000)) * ((N : ℝ) * singSeries5 m) := by ring
      _ ≤ (175 / 10 ^ 18 : ℝ) * ((N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_right hnum hnn
      _ = _ := by ring
  have hErr_tot :
      ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
        (((insert j V).pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℝ) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) ≤
      (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := by
    simp only [← Finset.sum_mul]
    have hcard_j : ∀ j : bp.ι,
        ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
          (((insert j V).pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℝ) ≤
        ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) := fun j => by
      have himg : ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
          ((insert j V).pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card =
          ∑ W ∈ (((Finset.univ : Finset bp.ι).erase j).powerset.image (insert j)),
            (W.pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card := by
        rw [Finset.sum_image]
        intro V₁ hV₁ V₂ hV₂ h_eq
        have hj1 : j ∉ V₁ := fun h => (Finset.notMem_erase j Finset.univ) (Finset.mem_powerset.mp hV₁ h)
        have hj2 : j ∉ V₂ := fun h => (Finset.notMem_erase j Finset.univ) (Finset.mem_powerset.mp hV₂ h)
        rw [← Finset.erase_insert hj1, ← Finset.erase_insert hj2, h_eq]
      exact_mod_cast (himg ▸ sum_pi_powersetCard_card_le bp _)
    have hcard_tot :
        ∑ j : bp.ι, ∑ V ∈ ((Finset.univ : Finset bp.ι).erase j).powerset,
          (((insert j V).pi (fun i => (bp.P i).powersetCard (2 * bp.r i + 1))).card : ℝ) ≤
        ((Fintype.card bp.ι : ℝ) + 1) * ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) := by
      calc _ ≤ ∑ _j : bp.ι, ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) :=
            Finset.sum_le_sum fun j _ => hcard_j j
        _ = (Fintype.card bp.ι : ℝ) * ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hcard_tot
      (by positivity : 0 ≤ 9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
        (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
          ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2))
    have hN_nn : (0 : ℝ) ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := by positivity
    calc _ ≤ _ := hmul
      _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := (le_of_eq (by ring)).trans hcerrS
      _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := le_mul_of_one_le_right hN_nn (one_le_singSeries5 m)
  have htot :
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (brunU_part bpY a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bp (a + 2))) * pairModel N c₂ (m - a) else 0) ≤
      (18 / 10 ^ 17 : ℝ) * (N : ℝ) * singSeries5 m := by
    have hnn : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_singSeries5 m))
    calc _ ≤ _ := hsum_jV.trans hjV_bd
      _ ≤ (175 / 10 ^ 18 : ℝ) * (N : ℝ) * singSeries5 m + (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := add_le_add
            hCRT_tot hErr_tot
      _ ≤ (18 / 10 ^ 17 : ℝ) * (N : ℝ) * singSeries5 m := by nlinarith only [hnn]
  calc _ ≤ K * ((18 / 10 ^ 17 : ℝ) * (N : ℝ) * singSeries5 m) := hbox_K.trans (mul_le_mul_of_nonneg_left htot hK)
    _ ≤ (K + 1) * ((18 / 10 ^ 17 : ℝ) * (N : ℝ) * singSeries5 m) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_trans zero_le_one (one_le_singSeries5 m)))
    _ = (18 / 10 ^ 17 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by ring

/-- Public sharp bound for `bpY_N`: `boxConv` of `U_A * (U_B - ind(a+2))` is `≤ (1 / 10^19) * (K+1) * N * singSeries5 m`. -/
lemma boxConv_bpY_BU_sub_ind_le :
    ∀ᶠ N in Filter.atTop, ∃ (h5Y : 5 ≤ Y_mid N),
      ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
        ∀ (h : ℕ → ℝ),
          (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
          ∀ m ∈ Finset.Ioc N (2 * N),
            boxConv N
              (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                brunU_part (bpY_N N h5Y) a * (brunU_part (bpY_N N h5Y) (a + 2) - ind_lt 5 (Y_mid N) (a + 2)))
              h m ≤ (1 / 10 ^ 19 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    dsimp only [Function.comp_apply] at hbig
    exact_mod_cast (by linarith [hbig, hY.2.2.2.2.2.1] : (20000 : ℝ) ≤ (Y_mid N : ℝ))
  filter_upwards [Y_mid_eventually, winLo_le_N_eventually, hev_ym,
    choices_prod_err_bpS_bpY_ev] with N hY hwin hY20 hcerr
  obtain ⟨h5Y, hYZ, _, hcerrY⟩ := hcerr
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  have h1 := boxConv_brunU_sub_ind_sharp_core N hY.1 hwin h5Y hY20 hYZ (bpY_N N h5Y) (le_max_left _ _)
    (B_x := 1 / 10 ^ 20) (B_tot := 1 / 10 ^ 19) (by norm_num) (by norm_num) (bpY_x_sharp_sum_le N h5Y) (by norm_num)
    hcerrY false c₁ c₂ hK h hh m hm
  simpa only [Bool.false_eq_true, ↓reduceIte, mul_assoc] using h1

/-- Public sharp bound for `bpY_N` (swapped): `boxConv` of `(U_A - ind a) * U_B` is `≤ (1 / 10^19) * (K+1) * N * singSeries5 m`. -/
lemma boxConv_bpY_BU_sub_ind_swap_le :
    ∀ᶠ N in Filter.atTop, ∃ (h5Y : 5 ≤ Y_mid N),
      ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
        ∀ (h : ℕ → ℝ),
          (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
          ∀ m ∈ Finset.Ioc N (2 * N),
            boxConv N
              (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                (brunU_part (bpY_N N h5Y) a - ind_lt 5 (Y_mid N) a) * brunU_part (bpY_N N h5Y) (a + 2))
              h m ≤ (1 / 10 ^ 19 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    dsimp only [Function.comp_apply] at hbig
    exact_mod_cast (by linarith [hbig, hY.2.2.2.2.2.1] : (20000 : ℝ) ≤ (Y_mid N : ℝ))
  filter_upwards [Y_mid_eventually, winLo_le_N_eventually, hev_ym,
    choices_prod_err_bpS_bpY_ev] with N hY hwin hY20 hcerr
  obtain ⟨h5Y, hYZ, _, hcerrY⟩ := hcerr
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  have h1 := boxConv_brunU_sub_ind_sharp_core N hY.1 hwin h5Y hY20 hYZ (bpY_N N h5Y) (le_max_left _ _)
    (B_x := 1 / 10 ^ 20) (B_tot := 1 / 10 ^ 19) (by norm_num) (by norm_num) (bpY_x_sharp_sum_le N h5Y) (by norm_num)
    hcerrY true c₁ c₂ hK h hh m hm
  simpa only [↓reduceIte, mul_assoc] using h1

end FinalBrunSharp

end CompactCramer
