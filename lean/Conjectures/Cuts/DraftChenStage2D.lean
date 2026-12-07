import Conjectures.Cuts.DraftChenStage2C

noncomputable section

namespace CompactCramer

open scoped Classical BigOperators ArithmeticFunction
open Finset Filter
open Conjectures.Goldbach AnalyticLargeSieve_aux
open AnalyticNumberTheory.Sieve MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.LinearSieve

/-! ## Stage 2D Part 4: `R_M3_main`, `w_tail_sm`, `w_M3_sm`, and Chen Numeric Margin -/

section Stage2DPart4

private lemma prod_le_prod_nn_2D {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
        (Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma totientSieve_hasDimOne_2D :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ lo hi : ℕ, (hlo : 5 ≤ lo) →
      HasDimensionOneLocalProductBound (ChenBridge.totientSieve lo hi hlo) K := by
  obtain ⟨K0, _, hB⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 K0, le_max_left _ _, ?_⟩
  intro lo hi hlo z₁ z₂ hz₁ hz₁₂
  let s := (ChenBridge.totientSieve lo hi hlo).prodPrimes.primeFactors.filter
    (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)
  have hs_p : ∀ p ∈ s, Nat.Prime p ∧ 2 < p := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    have hpm := mem_primeFactors_prodPrimesIco.mp hmem.1
    exact ⟨hpm.1, by omega⟩
  have hprod : (∏ p ∈ s, (1 - (ChenBridge.totientSieve lo hi hlo).nu p)⁻¹) =
      ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr := (hs_p p hp).1
    change (1 - (if p = 0 then (0 : ℝ) else 1 / ((p.totient : ℕ) : ℝ)))⁻¹ = (1 - (1 : ℝ) / ((p : ℝ) - 1))⁻¹
    rw [if_neg hp_pr.ne_zero, Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one, one_div]
  rw [hprod]
  have hb := hB s hs_p z₁ z₂ hz₁ hz₁₂ (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hlog1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlog2 : 0 ≤ Real.log z₂ := Real.log_nonneg (by linarith)
  exact hb.trans (by gcongr; exact le_max_right _ _)

private lemma prime_recip_sum_Ioc_le :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_m / Real.log (a : ℝ) := by
  obtain ⟨c, hc, hM⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  refine ⟨2 * c, by positivity, fun a b ha hab => ?_⟩
  have hsplit : GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo b =
      GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo a ∪
        (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
      Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hp : p.Prime
    · simp only [hp, true_and, and_true]; omega
    · simp [hp]
  have hdisj : Disjoint
      (GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo a)
      ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
      Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  have hsum :
      GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum b -
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum a =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    unfold GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
    rw [hsplit, Finset.sum_union hdisj]; ring
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
  have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hMa := (abs_le.mp (hM a ha)).1
  have hMb := (abs_le.mp (hM b (le_trans ha hab))).2
  have hlog_div : Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) =
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := (Real.log_div hlb.ne' hla.ne').symm
  have hc_le : c / Real.log (b : ℝ) ≤ c / Real.log (a : ℝ) :=
    div_le_div_of_nonneg_left hc.le hla (Real.log_le_log (by linarith) (by exact_mod_cast hab))
  have hc2 : (2 * c) / Real.log (a : ℝ) = c / Real.log (a : ℝ) + c / Real.log (a : ℝ) := by ring
  rw [← hsum]
  linarith [hMa, hMb, hlog_div, hc_le, hc2]

private lemma prod_one_sub_totient_le_log_ratio_2D :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
        (Real.log (a : ℝ) / Real.log (b : ℝ)) * Real.exp (C_r / Real.log ((a - 1 : ℕ) : ℝ)) := by
  obtain ⟨c, hc, hM⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  refine ⟨2 * c + 2, by positivity, fun a b ha hab => ?_⟩
  by_cases heq : a = b
  · subst heq
    simp only [Finset.Ico_self, Finset.filter_empty, Finset.prod_empty]
    have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    rw [div_self hlog_pos.ne', one_mul]
    exact Real.one_le_exp (div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a - 1))))
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  have hprod_exp :
      ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1)) ≤
        Real.exp (- ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    have hpt : ∀ p ∈ (Finset.Ico a b).filter Nat.Prime,
        0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) ∧
        1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (-(1 : ℝ) / (p : ℝ)) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans ha (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 - (1 : ℝ) / (p : ℝ) := by linarith
      have hnn : 0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hexp := Real.add_one_le_exp (-(1 : ℝ) / (p : ℝ))
      have hneg : (-(1 : ℝ) / (p : ℝ)) = -(1 / (p : ℝ)) := neg_div _ _
      exact ⟨hnn, by linarith⟩
    have hmul := prod_le_prod_nn_2D _ _ _ (fun p hp => (hpt p hp).1) (fun p hp => (hpt p hp).2)
    simpa [← Real.exp_sum, Finset.sum_neg_distrib, neg_div, one_div] using hmul
  have hsum_eq : (∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum (b - 1) -
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum (a - 1) := by
    have hsplit : GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo (b - 1) =
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo (a - 1) ∪
          (Finset.Ico a b).filter Nat.Prime := by
      ext p
      simp only [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
        Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      by_cases hp : p.Prime
      · simp only [hp, true_and, and_true]; omega
      · simp [hp]
    have hdisj : Disjoint
        (GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo (a - 1))
        ((Finset.Ico a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
        Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
      omega
    unfold GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
    rw [hsplit, Finset.sum_union hdisj]; ring
  have ha1_2 : 2 ≤ a - 1 := by omega
  have hb1_2 : 2 ≤ b - 1 := by omega
  have ha1_pos : (0 : ℝ) < Real.log ((a - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a - 1))
  have hb1_pos : (0 : ℝ) < Real.log ((b - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b - 1))
  have ha_pos : (0 : ℝ) < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hb_pos : (0 : ℝ) < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hMa := (abs_le.mp (hM (a - 1) ha1_2)).2
  have hMb := (abs_le.mp (hM (b - 1) hb1_2)).1
  have hc_b : c / Real.log ((b - 1 : ℕ) : ℝ) ≤ c / Real.log ((a - 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hc.le ha1_pos
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a - 1 ≤ b - 1)))
  have hc2 : 2 * c / Real.log ((a - 1 : ℕ) : ℝ) =
      c / Real.log ((a - 1 : ℕ) : ℝ) + c / Real.log ((a - 1 : ℕ) : ℝ) := by ring
  have hsum_lb : Real.log (Real.log ((b - 1 : ℕ) : ℝ)) - Real.log (Real.log ((a - 1 : ℕ) : ℝ)) -
      2 * c / Real.log ((a - 1 : ℕ) : ℝ) ≤ ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [hsum_eq]; linarith
  have hexp_1 : Real.exp (- ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (Real.log ((a - 1 : ℕ) : ℝ) / Real.log ((b - 1 : ℕ) : ℝ)) *
        Real.exp (2 * c / Real.log ((a - 1 : ℕ) : ℝ)) := by
    have hle := Real.exp_le_exp.mpr (neg_le_neg hsum_lb)
    have hrew : -(Real.log (Real.log ((b - 1 : ℕ) : ℝ)) - Real.log (Real.log ((a - 1 : ℕ) : ℝ)) -
        2 * c / Real.log ((a - 1 : ℕ) : ℝ)) =
        (Real.log (Real.log ((a - 1 : ℕ) : ℝ)) - Real.log (Real.log ((b - 1 : ℕ) : ℝ))) +
        2 * c / Real.log ((a - 1 : ℕ) : ℝ) := by ring
    rw [hrew, Real.exp_add, ← Real.log_div ha1_pos.ne' hb1_pos.ne', Real.exp_log (div_pos ha1_pos hb1_pos)] at hle
    exact hle
  have hlog_a : Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < a - 1)) (by exact_mod_cast (by omega : a - 1 ≤ a))
  have hlog_b : Real.log (b : ℝ) ≤ Real.log ((b - 1 : ℕ) : ℝ) + 1 := by
    have hbr : (b : ℝ) ≤ 2 * ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ 2 * (b - 1))
    have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hl := Real.log_le_log hb_rpos hbr
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : b - 1 ≠ 0))] at hl
    linarith [Real.log_two_lt_d9]
  have hratio_b : Real.log (b : ℝ) / Real.log ((b - 1 : ℕ) : ℝ) ≤
      Real.exp (2 / Real.log ((a - 1 : ℕ) : ℝ)) := by
    have h1 : Real.log (b : ℝ) / Real.log ((b - 1 : ℕ) : ℝ) ≤ 1 + 1 / Real.log ((b - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hb1_pos]
      calc Real.log (b : ℝ) ≤ Real.log ((b - 1 : ℕ) : ℝ) + 1 := hlog_b
        _ = (1 + 1 / Real.log ((b - 1 : ℕ) : ℝ)) * Real.log ((b - 1 : ℕ) : ℝ) := by
            field_simp [hb1_pos.ne']
    have h2 : 1 / Real.log ((b - 1 : ℕ) : ℝ) ≤ 2 / Real.log ((a - 1 : ℕ) : ℝ) := by
      calc 1 / Real.log ((b - 1 : ℕ) : ℝ) ≤ 1 / Real.log ((a - 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le ha1_pos (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a - 1 ≤ b - 1)))
        _ ≤ 2 / Real.log ((a - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by norm_num) ha1_pos.le
    exact (h1.trans (by linarith)).trans (Real.add_one_le_exp _)
  calc ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))
      ≤ Real.exp (- ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := hprod_exp
    _ ≤ (Real.log ((a - 1 : ℕ) : ℝ) / Real.log ((b - 1 : ℕ) : ℝ)) *
          Real.exp (2 * c / Real.log ((a - 1 : ℕ) : ℝ)) := hexp_1
    _ ≤ (Real.log (a : ℝ) / Real.log (b : ℝ)) * (Real.log (b : ℝ) / Real.log ((b - 1 : ℕ) : ℝ)) *
          Real.exp (2 * c / Real.log ((a - 1 : ℕ) : ℝ)) := by
        have hrew : Real.log (a : ℝ) / Real.log (b : ℝ) * (Real.log (b : ℝ) / Real.log ((b - 1 : ℕ) : ℝ)) =
            Real.log (a : ℝ) / Real.log ((b - 1 : ℕ) : ℝ) := by field_simp [hb_pos.ne', hb1_pos.ne']
        rw [hrew]
        gcongr
    _ ≤ (Real.log (a : ℝ) / Real.log (b : ℝ)) * Real.exp (2 / Real.log ((a - 1 : ℕ) : ℝ)) *
          Real.exp (2 * c / Real.log ((a - 1 : ℕ) : ℝ)) := by gcongr
    _ = (Real.log (a : ℝ) / Real.log (b : ℝ)) * Real.exp ((2 * c + 2) / Real.log ((a - 1 : ℕ) : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma prod_one_sub_sq_totient_ge (a b : ℕ) (ha : 5000 ≤ a) :
    (999 / 1000 : ℝ) ≤ ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  have heul := euler_product_lower_tight ((Finset.Ico a b).filter Nat.Prime)
    (fun p => (1 : ℝ) / ((p : ℝ) - 1) ^ 2) (fun p hp => by
      have hp_ge : (5000 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans ha (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hden_pos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; nlinarith)
  have hsum_sq : ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2000 := by
    have hsub : (Finset.Ico a b).filter Nat.Prime ⊆ Finset.Ioc 4999 (max 4999 b) := fun p hp => by
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨by omega, le_trans hi.2.le (le_max_right _ _)⟩
    have h1 : (∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
        ∑ k ∈ Finset.Ioc 4999 (max 4999 b), (1 : ℝ) / ((k : ℝ) - 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have htel : ∀ M : ℕ, 4999 ≤ M →
        ∑ k ∈ Finset.Ioc 4999 M, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 4998 := by
      intro M hM
      have hstrong : ∀ m : ℕ, 4999 ≤ m →
          ∑ k ∈ Finset.Ioc 4999 m, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 4998 - 1 / ((m : ℝ) - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp only [Finset.Ioc_self, Finset.sum_empty]; norm_num
        | succ r hr ihr =>
          rw [Finset.sum_Ioc_succ_top (by omega : 4999 ≤ r)]
          have hr_r : (4999 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) - 1) ^ 2 ≤
              1 / ((r : ℝ) - 1) - 1 / (((r + 1 : ℕ) : ℝ) - 1) := by
            push_cast
            have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
            have hsub_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
            have h_eq : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
              field_simp [hr_pos.ne', hsub_pos.ne']; ring
            have hmul_le : (r : ℝ) * ((r : ℝ) - 1) ≤ (r : ℝ) ^ 2 := by
              calc (r : ℝ) * ((r : ℝ) - 1) ≤ (r : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
                _ = (r : ℝ) ^ 2 := (sq _).symm
            have hle_sq : (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
              rw [h_eq]; exact div_le_div_of_nonneg_left zero_le_one (mul_pos hr_pos hsub_pos) hmul_le
            have hr1 : (r : ℝ) + 1 - 1 = (r : ℝ) := by ring
            rw [hr1]
            linarith [hle_sq]
          linarith
      have hnn : 0 ≤ (1 : ℝ) / ((M : ℝ) - 1) := by
        have : (4999 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        exact div_nonneg zero_le_one (by linarith)
      linarith [hstrong M hM]
    exact h1.trans ((htel (max 4999 b) (le_max_left _ _)).trans (by norm_num))
  have h1 := heul (1 / 2000 : ℝ) hsum_sq
  have h2 : (1 : ℝ) - (10001 / 10000 : ℝ) * (1 / 2000 : ℝ) ≤ Real.exp (-(10001 / 10000 : ℝ) * (1 / 2000 : ℝ)) := by
    have h := Real.add_one_le_exp (-(10001 / 10000 : ℝ) * (1 / 2000 : ℝ))
    linarith
  linarith

private lemma sieveProd_Ymid_mul_modelNorm5_z_sub_le :
    ∀ᶠ N : ℕ in atTop,
      sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) *
        modelNorm5 (z_chen N - 1) ≤ (1 + 1 / 100000 : ℝ) * modelNorm5 (Y_mid N) := by
  filter_upwards [Y_mid_ge_five_and_le_z,
      rpow_ev_ge_2c (200000 : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000)] with
      N ⟨hY5, hYz1, _⟩ hY200k
  have hYbig : 200000 ≤ Y_mid N := by
    have : (200000 : ℝ) ≤ (Y_mid N : ℝ) := hY200k.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right (by omega)
  have hs_eq : sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) =
      ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [sieveProductPrimeFactors]
    refine Finset.prod_congr ?_ fun p hp => ?_
    · ext p
      simp only [Nat.mem_primeFactors, ne_eq, ChenBridge.totientSieve, hmax]
      constructor
      · rintro ⟨hp_pr, hpd, _⟩
        have hm := mem_primeFactors_prodPrimesIco.mp
          (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, prodPrimesIco_ne_zero _ _⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm.2.1, hm.2.2⟩, hm.1⟩
      · intro hp_f
        have hm := Finset.mem_filter.mp hp_f
        have hi := Finset.mem_Ico.mp hm.1
        refine ⟨hm.2, ?_, prodPrimesIco_ne_zero _ _⟩
        rw [ChenBridge.prodPrimesIco]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi, hm.2⟩)
    · have hp_pr := (Finset.mem_filter.mp hp).2
      change 1 - (if p = 0 then (0 : ℝ) else 1 / ((p.totient : ℕ) : ℝ)) = 1 - (1 : ℝ) / ((p : ℝ) - 1)
      rw [if_neg hp_pr.ne_zero, Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one, one_div]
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
  have hprod_le1 :
      ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime,
          ((1 - (1 : ℝ) / ((p : ℝ) - 1)) * (1 - ((p : ℝ))⁻¹)⁻¹) ≤ 1 := by
    exact prod_le_prod_nn_2D ((Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime) _ (fun _ => (1 : ℝ))
      (fun p hp => by
        have hp_ge : (200000 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast le_trans hYbig (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        have ha : 0 ≤ 1 - (1 : ℝ) / ((p : ℝ) - 1) := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
        have hb : 0 ≤ (1 - ((p : ℝ))⁻¹)⁻¹ := inv_nonneg.mpr (by rw [sub_nonneg, inv_le_one₀ (by linarith)]; linarith)
        exact mul_nonneg ha hb)
      (fun p hp => by
        have hp_ge : (200000 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast le_trans hYbig (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        have h1 : 1 - (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 - ((p : ℝ))⁻¹ := by
          have hlt : ((p : ℝ))⁻¹ ≤ 1 / ((p : ℝ) - 1) := by
            rw [← one_div ((p : ℝ))]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
        have hpos : 0 < 1 - ((p : ℝ))⁻¹ := by rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr (by linarith)
        calc (1 - (1 : ℝ) / ((p : ℝ) - 1)) * (1 - ((p : ℝ))⁻¹)⁻¹
            ≤ (1 - ((p : ℝ))⁻¹) * (1 - ((p : ℝ))⁻¹)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne') |>.trans_eq Finset.prod_const_one
  have hY_ratio : modelNorm5 (Y_mid N - 1) ≤ (1 + 1 / 100000 : ℝ) * modelNorm5 (Y_mid N) := by
    have hsplit_Y : modelNorm5 (Y_mid N) = modelNorm5 (Y_mid N - 1) *
        (if Nat.Prime (Y_mid N) then (1 - ((Y_mid N : ℝ))⁻¹)⁻¹ else 1) := by
      rw [modelNorm5, modelNorm5]
      by_cases hYp : Nat.Prime (Y_mid N)
      · have hpe : primes5 (Y_mid N) = insert (Y_mid N) (primes5 (Y_mid N - 1)) := by
          ext p; simp only [primes5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h5, hy⟩, hp⟩
            by_cases heq : p = Y_mid N
            · exact Or.inl heq
            · exact Or.inr ⟨⟨h5, by omega⟩, hp⟩
          · rintro (rfl | ⟨⟨h5, hy⟩, hp⟩)
            · exact ⟨⟨by omega, le_rfl⟩, hYp⟩
            · exact ⟨⟨h5, by omega⟩, hp⟩
        have hnot : Y_mid N ∉ primes5 (Y_mid N - 1) := fun h => by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega
        rw [hpe, Finset.prod_insert hnot, mul_inv, if_pos hYp]; ring
      · have hpe : primes5 (Y_mid N) = primes5 (Y_mid N - 1) := by
          ext p; simp only [primes5, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h5, hy⟩, hp⟩
            rcases lt_or_eq_of_le hy with hlt | rfl
            · exact ⟨⟨h5, by omega⟩, hp⟩
            · exact absurd hp hYp
          · rintro ⟨⟨h5, hy⟩, hp⟩; exact ⟨⟨h5, by omega⟩, hp⟩
        rw [hpe, if_neg hYp, mul_one]
    have hfac : (1 : ℝ) ≤ (if Nat.Prime (Y_mid N) then (1 - ((Y_mid N : ℝ))⁻¹)⁻¹ else 1) := by
      split_ifs
      · have hYr : (200000 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hYbig
        have hpos : (0 : ℝ) < 1 - ((Y_mid N : ℝ))⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr (by linarith)
        rw [one_le_inv₀ hpos]; exact sub_le_self 1 (inv_nonneg.mpr (Nat.cast_nonneg _))
      · exact le_rfl
    have hle1 : modelNorm5 (Y_mid N - 1) ≤ modelNorm5 (Y_mid N) := by
      rw [hsplit_Y]
      exact le_mul_of_one_le_right (modelNorm5_pos _).le hfac
    linarith [modelNorm5_pos (Y_mid N)]
  rw [hs_eq, hmn_split]
  have hprod_inv :
      (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹ =
      ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime,
        ((1 - (1 : ℝ) / ((p : ℝ) - 1)) * (1 - ((p : ℝ))⁻¹)⁻¹) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hrew : (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
        (modelNorm5 (Y_mid N - 1) *
          (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹) =
      modelNorm5 (Y_mid N - 1) *
        ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime,
          ((1 - (1 : ℝ) / ((p : ℝ) - 1)) * (1 - ((p : ℝ))⁻¹)⁻¹) := by
    rw [← hprod_inv]; ring
  rw [hrew]
  exact (mul_le_of_le_one_right (modelNorm5_pos _).le hprod_le1).trans hY_ratio

set_option maxHeartbeats 800000 in
lemma R_M3_cut_upper :
    ∀ᶠ N : ℕ in atTop,
      R_M3_main N * modelNorm5 (z_chen N - 1) ≤
        (1 + 1 / 20000 : ℝ) * (375 / 980 : ℝ) * Taske724d7d203de1af512de02c5_b3 * modelNorm5 (Y_mid N) := by
  obtain ⟨K, hK2, hK⟩ := totientSieve_hasDimOne_2D
  obtain ⟨C_r, hCr_pos, hlog_rat⟩ := prod_one_sub_totient_le_log_ratio_2D
  let ε : ℝ := Taske724d7d203de1af512de02c5_b3 * (1 / 100000 : ℝ)
  have hε_pos : 0 < ε := by unfold ε Taske724d7d203de1af512de02c5_b3; positivity
  obtain ⟨D₀, hgen⟩ := Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_upper_at_three_halves
    (K := K) (ε := ε) hK2 hε_pos
  have hrpow := rpow_ev_ge_2c (max (D₀ : ℝ) 1000) (by norm_num : (0 : ℝ) < 1 / 10)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (10000000 * (C_r + Real.log 2 + 10))
  filter_upwards [hrpow, hlog, Y_mid_ge_five_and_le_z, DM3_wM3_bounds_ev, Y_mid_le_wM3_ev,
      sieveProd_Ymid_mul_modelNorm5_z_sub_le, rpow_ev_ge_2c (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000),
      eventually_ge_atTop 100000] with
      N hrpow hlog ⟨hY5, hYz1, _⟩ hDM hY_le_w hV_z h2pow hN100k
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hD_ge_D0 : D₀ ≤ D_M3' N := by
    have h1 : (D₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := (le_max_left _ _).trans hrpow
    have h2 : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2 := by
      have h3 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (390 / 1000 : ℝ) :=
        h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      calc (2 * (N : ℝ)) ^ (1 / 10 : ℝ) = (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * 2 / 2 := by ring
        _ ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (390 / 1000 : ℝ) / 2 := by gcongr
        _ = (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2 := by
            rw [← Real.rpow_add h2Npos]; congr 2; norm_num
    have hD_lo : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2 ≤ (D_M3' N : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))
      change (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) < (D_M3' N : ℝ) + 1 at hfl
      have h2_le : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) :=
        h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      linarith
    exact_mod_cast h1.trans (h2.trans hD_lo)
  have hP1 : 5 ≤ max 5 (Y_mid N) := le_max_left _ _
  have hcut : ∀ q ∈ (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) hP1).prodPrimes.primeFactors,
      q < w_M3' N := fun q hq => (mem_primeFactors_prodPrimesIco.mp hq).2.2
  have hw2 : 2 ≤ w_M3' N := by omega
  have hgen_res := hgen (D_M3' N) hD_ge_D0 (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) hP1)
    (hK (max 5 (Y_mid N)) (w_M3' N) hP1) hw2 hcut
  have hVeq : suzukiVProduct (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) hP1) (w_M3' N : ℝ) =
      sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) hP1) := by
    unfold suzukiVProduct sieveProductPrimeFactors ChenBridge.totientSieve
    dsimp only
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro q hq hnq
    exact False.elim (hnq (Finset.mem_filter.mpr ⟨hq, Nat.cast_lt.mpr (hcut q hq)⟩))
  change R_M3_main N ≤ (Taske724d7d203de1af512de02c5_b3 + ε) *
      suzukiVProduct (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) hP1) (w_M3' N : ℝ) at hgen_res
  rw [hVeq] at hgen_res
  have hz_le_w : z_chen N ≤ w_M3' N := by
    have hz_ub : (z_chen N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hc : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    have hD_lo : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2 ≤ (D_M3' N : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))
      have h2_le : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) :=
        h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      change (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) < (D_M3' N : ℝ) + 1 at hfl; linarith
    have hw_lo : ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2) ^ (2 / 3 : ℝ) ≤ (w_M3' N : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hD_lo (by norm_num)).trans (Nat.le_ceil _)
    have hcmp : 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2) ^ (2 / 3 : ℝ) := by
      have h2d : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      have hdiv : (2 * (N : ℝ)) ^ (490 / 1500 : ℝ) / 2 ≤ ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2) ^ (2 / 3 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul h2Npos.le]
        have hmul_e : (490 / 1000 : ℝ) * (2 / 3) = 490 / 1500 := by norm_num
        rw [hmul_e]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2d
      have h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1500 - 1 / 8 : ℝ) := by
        have h1 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 500 : ℝ) := by
          have : (2 : ℝ) ^ 2 ≤ ((2 * (N : ℝ)) ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) h2pow 2
          rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2Npos.le] at this
          norm_num at this; exact this
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h2Npos.le (1 / 8 : ℝ))
      rw [← Real.rpow_add h2Npos] at hmul
      have he : (1 / 8 : ℝ) + (490 / 1500 - 1 / 8) = 490 / 1500 := by ring
      rw [he] at hmul; linarith
    exact_mod_cast hz_ub.trans (hcmp.trans hw_lo)
  have hP1_le_z : max 5 (Y_mid N) ≤ z_chen N := max_le (by omega) (by omega)
  have hsplit := prod_totient_sieve_split_local hP1 hP1_le_z hz_le_w
  have hz_ce : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
  have hz3 : 3 ≤ z_chen N := by
    have : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have h1 : (2 : ℝ) ^ 4 ≤ ((2 * (N : ℝ)) ^ (1 / 1000 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) h2pow 4
      rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2Npos.le] at h1
      norm_num at h1; exact h1.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (z_chen N : ℝ))
  have htail := hlog_rat (z_chen N) (w_M3' N) hz3 hz_le_w
  have hlog2N_big : 10000000 * (C_r + Real.log 2 + 10) ≤ Real.log (2 * (N : ℝ)) := by
    have h1 : (Real.log (N : ℝ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by linarith)
    exact hlog.trans h1
  have hlogz_pos : 0 < Real.log (z_chen N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z_chen N))
  have hlogw_pos : 0 < Real.log (w_M3' N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w_M3' N))
  have hlogz_ge : Real.log (2 * (N : ℝ)) / 8 ≤ Real.log (z_chen N : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos h2Npos _) hz_ce
    rw [Real.log_rpow h2Npos] at h; linarith
  have hlogz_ub : Real.log (z_chen N : ℝ) ≤ Real.log (2 * (N : ℝ)) / 8 + Real.log 2 := by
    have h1 : (z_chen N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hc : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1' : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N)) h1
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos h2Npos _).ne', Real.log_rpow h2Npos] at h
    linarith
  have hlogw_lo : ((2 / 3 : ℝ) * (490 / 1000 : ℝ)) * Real.log (2 * (N : ℝ)) - Real.log 2 ≤
      Real.log (w_M3' N : ℝ) := by
    have hD_lo : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2 ≤ (D_M3' N : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))
      have h2_le : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) :=
        h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      change (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) < (D_M3' N : ℝ) + 1 at hfl; linarith
    have hw_lo : ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2) ^ (2 / 3 : ℝ) ≤ (w_M3' N : ℝ) :=
      (Real.rpow_le_rpow (by positivity) hD_lo (by norm_num)).trans (Nat.le_ceil _)
    have h := Real.log_le_log (by positivity) hw_lo
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) two_ne_zero, Real.log_rpow h2Npos] at h
    have hl2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hratio_log : (Real.log (z_chen N : ℝ) / Real.log (w_M3' N : ℝ)) *
      Real.exp (C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤ (1 + 1 / 100000 : ℝ) * (375 / 980 : ℝ) := by
    have hlogz1_ge : Real.log (2 * (N : ℝ)) / 9 ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) := by
      have hz1 : (z_chen N : ℝ) / 2 ≤ ((z_chen N - 1 : ℕ) : ℝ) := by
        have hcs : (z_chen N : ℝ) - 1 = ((z_chen N - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ z_chen N), Nat.cast_one]
        have h3 : (3 : ℝ) ≤ (z_chen N : ℝ) := by exact_mod_cast hz3
        linarith
      have h := Real.log_le_log (by positivity) hz1
      rw [Real.log_div (by exact_mod_cast (by omega : z_chen N ≠ 0)) two_ne_zero] at h
      have hhl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hexp_b : Real.exp (C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤ 1 + 1 / 500000 := by
      have hlogz1_pos : 0 < Real.log ((z_chen N - 1 : ℕ) : ℝ) := by linarith
      have hCr_div : C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ 1 / 1000000 := by
        rw [div_le_iff₀ hlogz1_pos]
        have : 1000000 * C_r ≤ Real.log (2 * (N : ℝ)) / 9 := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith
        linarith
      have hneg : 1 - C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤
          Real.exp (-(C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ))) := by
        have h0 := Real.add_one_le_exp (-(C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ)))
        linarith
      have hinv : Real.exp (C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤
          (1 - C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ))⁻¹ := by
        rw [← inv_inv (Real.exp _), ← Real.exp_neg]
        exact inv_anti₀ (by linarith) hneg
      have hrec : (1 - C_r / Real.log ((z_chen N - 1 : ℕ) : ℝ))⁻¹ ≤ 1 + 1 / 500000 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith
      exact hinv.trans hrec
    have hlog_div : Real.log (z_chen N : ℝ) / Real.log (w_M3' N : ℝ) ≤ (1 + 1 / 500000 : ℝ) * (375 / 980 : ℝ) := by
      rw [div_le_iff₀ hlogw_pos]
      have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hL10m : 10000000 ≤ Real.log (2 * (N : ℝ)) := by
        have : 0 ≤ C_r := hCr_pos.le; have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith
      linarith
    have hmul := mul_le_mul hlog_div hexp_b (Real.exp_pos _).le (by positivity)
    exact hmul.trans (by norm_num)
  have hV_nn := (sieveProductPrimeFactors_totient_pos_local (lo := max 5 (Y_mid N)) (hi := z_chen N) hP1).le
  have hrm_le : R_M3_main N ≤
      (Taske724d7d203de1af512de02c5_b3 + ε) * ((1 + 1 / 100000 : ℝ) * (375 / 980 : ℝ)) *
        sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) hP1) := by
    have hcomb := htail.trans hratio_log
    have hprod_le : sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) hP1) ≤
        ((1 + 1 / 100000 : ℝ) * (375 / 980 : ℝ)) *
          sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) hP1) := by
      rw [hsplit, mul_comm (sieveProductPrimeFactors _)]
      exact mul_le_mul_of_nonneg_right hcomb hV_nn
    calc R_M3_main N
        ≤ (Taske724d7d203de1af512de02c5_b3 + ε) *
            sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) hP1) := hgen_res
      _ ≤ (Taske724d7d203de1af512de02c5_b3 + ε) * (((1 + 1 / 100000 : ℝ) * (375 / 980 : ℝ)) *
            sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) hP1)) :=
          mul_le_mul_of_nonneg_left hprod_le
            (add_nonneg (by unfold Taske724d7d203de1af512de02c5_b3; positivity) hε_pos.le)
      _ = _ := by ring
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  have h1 := mul_le_mul_of_nonneg_right hrm_le hmn_nn
  have hb3_nn : 0 ≤ Taske724d7d203de1af512de02c5_b3 := by unfold Taske724d7d203de1af512de02c5_b3; positivity
  calc R_M3_main N * modelNorm5 (z_chen N - 1)
      ≤ (Taske724d7d203de1af512de02c5_b3 + ε) * ((1 + 1 / 100000 : ℝ) * (375 / 980 : ℝ)) *
          (sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) hP1) *
            modelNorm5 (z_chen N - 1)) := by linarith only [h1]
    _ ≤ (Taske724d7d203de1af512de02c5_b3 + ε) * ((1 + 1 / 100000 : ℝ) * (375 / 980 : ℝ)) *
          ((1 + 1 / 100000 : ℝ) * modelNorm5 (Y_mid N)) := by gcongr
    _ = ((1 + 1 / 100000 : ℝ) ^ 2 * (1 + 1 / 100000 : ℝ)) * (375 / 980 : ℝ) *
          Taske724d7d203de1af512de02c5_b3 * modelNorm5 (Y_mid N) := by
        dsimp only [ε]; ring
    _ ≤ (1 + 1 / 20000 : ℝ) * (375 / 980 : ℝ) * Taske724d7d203de1af512de02c5_b3 * modelNorm5 (Y_mid N) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by norm_num) (by norm_num)) hb3_nn) (modelNorm5_pos _).le

set_option maxHeartbeats 800000 in
lemma w_tail_sm_upper :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ p ∈ hiI N,
      Real.log (2 * (N : ℝ)) * w_tail_sm N c p ≤ 51 / 10000 := by
  obtain ⟨C_m, hCm_pos, hPm⟩ := prime_recip_sum_Ioc_le
  have hlog_big := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (1000000 * (C_m + 10)) (40000 ^ 2))
  filter_upwards [hlog_big, hiI_bounds_ev, Y_mid_ge_five_and_le_z,
      rpow_ev_ge_2c (1000 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16),
      eventually_ge_atTop 100000] with
      N hlogN ⟨hLcut, hNcut2N, _⟩ ⟨_, _, hz16⟩ h16 hN100k c hc p hp
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog2N_max : max (1000000 * (C_m + 10)) (40000 ^ 2) ≤ Real.log (2 * (N : ℝ)) :=
    hlogN.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by linarith))
  have hlog2N_ge : 1000000 * (C_m + 10) ≤ Real.log (2 * (N : ℝ)) := (le_max_left _ _).trans hlog2N_max
  have hlog2N_40k : (40000 : ℝ) ^ 2 ≤ Real.log (2 * (N : ℝ)) := (le_max_right _ _).trans hlog2N_max
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := by linarith
  have hs_props : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with h0; split_ifs <;> simp
  have hs_le3 : (sOf c : ℝ) ≤ 3 := by rcases hs_props with h | h <;> rw [h] <;> norm_num
  have hs_pos : (0 : ℝ) < sOf c := by rcases hs_props with h | h <;> rw [h] <;> norm_num
  have hp_lo : N_cut N < p := (Finset.mem_Ioc.mp hp).1
  have hp_hi : p ≤ 2 * N := (Finset.mem_Ioc.mp hp).2
  -- Bounds on `Real.log (N_cut N)`
  have hNcut_ge : (2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10 - 1 ≤ (N_cut N : ℝ) := by
    have := Nat.lt_floor_add_one ((2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10)
    change (2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10 < (N_cut N : ℝ) + 1 at this
    linarith
  have hlog_p2_lo : Real.log (2 * (N : ℝ)) - 10 * Real.log (Real.log (2 * (N : ℝ))) - Real.log 2 ≤
      Real.log ((p + 2 : ℕ) : ℝ) := by
    have hnc_ge : (2 * (N : ℝ)) / (2 * (Real.log (2 * (N : ℝ))) ^ 10) ≤ (p + 2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10 / 2 := by
        have : (Real.log (2 * (N : ℝ))) ^ 10 ≤ (2 * (N : ℝ)) / 4 := by
          have hl1 : Real.log (2 * (N : ℝ)) ≤ 40 * (2 * (N : ℝ)) ^ (1 / 40 : ℝ) := by
            have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2Npos (1 / 40 : ℝ))
            rw [Real.log_rpow h2Npos] at h0
            linarith [Real.rpow_nonneg h2Npos.le (1 / 40 : ℝ)]
          have hp10 : (Real.log (2 * (N : ℝ))) ^ 10 ≤ (40 ^ 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
            calc _ ≤ (40 * (2 * (N : ℝ)) ^ (1 / 40 : ℝ)) ^ 10 := pow_le_pow_left₀ hlog2N_pos.le hl1 10
              _ = 40 ^ 10 * ((2 * (N : ℝ)) ^ (1 / 40 : ℝ)) ^ 10 := by ring
              _ = 40 ^ 10 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2Npos.le]; congr 2; norm_num
          have h12 : (4 * 40 ^ 10 : ℝ) ≤ (2 * (N : ℝ)) ^ (3 / 4 : ℝ) := by
            have h1' : (1000 : ℝ) ^ 10 ≤ ((2 * (N : ℝ)) ^ (1 / 16 : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) h16 10
            rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2Npos.le] at h1'
            have he : (4 * 40 ^ 10 : ℝ) ≤ 1000 ^ 10 := by norm_num
            have hexp_10 : ((2 * (N : ℝ)) ^ ((1 / 16 : ℝ) * (10 : ℕ))) ≤ (2 * (N : ℝ)) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            linarith
          calc (Real.log (2 * (N : ℝ))) ^ 10 ≤ 40 ^ 10 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := hp10
            _ = (4 * 40 ^ 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) / 4 := by ring
            _ ≤ (2 * (N : ℝ)) ^ (3 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) / 4 := by gcongr
            _ = (2 * (N : ℝ)) / 4 := by
                rw [← Real.rpow_add h2Npos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
        rw [le_div_iff₀ (by norm_num), le_div_iff₀ (pow_pos hlog2N_pos 10)]; linarith
      have hp_r : (N_cut N : ℝ) ≤ (p + 2 : ℝ) := by exact_mod_cast (by omega : N_cut N ≤ p + 2)
      have hdiv_eq : (2 * (N : ℝ)) / (2 * (Real.log (2 * (N : ℝ))) ^ 10) =
          (2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10 / 2 := by ring
      linarith
    have hlog := Real.log_le_log (by positivity) hnc_ge
    rw [Real.log_div h2Npos.ne' (by positivity), Real.log_mul (by norm_num) (pow_pos hlog2N_pos 10).ne',
      Real.log_pow] at hlog
    push_cast at hlog ⊢; linarith
  have hlog_log_small : 10 * Real.log (Real.log (2 * (N : ℝ))) + Real.log 2 + Real.log 3 + Real.log 2 ≤
      (1 / 1000 : ℝ) * Real.log (2 * (N : ℝ)) := by
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlog2N_pos (1 / 2 : ℝ))
    rw [Real.log_rpow hlog2N_pos] at hsub
    have hr : Real.log (Real.log (2 * (N : ℝ))) ≤ 2 * Real.sqrt (Real.log (2 * (N : ℝ))) := by
      rw [Real.sqrt_eq_rpow]
      linarith [Real.rpow_nonneg hlog2N_pos.le (1 / 2 : ℝ)]
    have hsq40 : (40000 : ℝ) ≤ Real.sqrt (Real.log (2 * (N : ℝ))) :=
      Real.le_sqrt_of_sq_le hlog2N_40k
    have hr1 : 20 * Real.sqrt (Real.log (2 * (N : ℝ))) ≤ (1 / 2000 : ℝ) * Real.log (2 * (N : ℝ)) := by
      calc 20 * Real.sqrt (Real.log (2 * (N : ℝ)))
          = ((1 / 2000 : ℝ) * 40000) * Real.sqrt (Real.log (2 * (N : ℝ))) := by norm_num
        _ ≤ ((1 / 2000 : ℝ) * Real.sqrt (Real.log (2 * (N : ℝ)))) * Real.sqrt (Real.log (2 * (N : ℝ))) := by
            gcongr
        _ = (1 / 2000 : ℝ) * (Real.sqrt (Real.log (2 * (N : ℝ))) * Real.sqrt (Real.log (2 * (N : ℝ)))) := by ring
        _ = (1 / 2000 : ℝ) * Real.log (2 * (N : ℝ)) := by rw [Real.mul_self_sqrt hlog2N_pos.le]
    have h23 : Real.log 2 + Real.log 3 + Real.log 2 ≤ 4 := by
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hl3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
      linarith
    linarith
  -- Split `tail_p2_set N` at `q_mid = ⌊(2 * N : ℝ) ^ (1 / 4 : ℝ)⌋₊`
  let q_mid := Nat.floor ((2 * (N : ℝ)) ^ (1 / 4 : ℝ))
  let q_hi_tail := Nat.floor ((2 * (N : ℝ)) ^ (334 / 1000 : ℝ))
  let S1 := (tail_p2_set N).filter (fun p₂ => p₂ ≤ q_mid)
  let S2 := (tail_p2_set N).filter (fun p₂ => q_mid < p₂ ∧ p₂ ≤ q_hi_tail)
  have h16_4 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 16 : ℝ) := (by norm_num : (16 : ℝ) ≤ 1000).trans h16
  have hqm_pos : 2 ≤ q_mid := by
    have h1 : (16 : ℝ) ^ 4 ≤ ((2 * (N : ℝ)) ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) h16_4 4
    rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2Npos.le] at h1
    norm_num at h1
    have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (1 / 4 : ℝ))
    have : (2 : ℝ) ≤ (q_mid : ℝ) := by linarith
    exact_mod_cast this
  have hpt_bnd : ∀ m ∈ tail_m_set N, ∀ p₂ ∈ tail_p2_set N,
      (if p₂ < (p + 2) / (sOf c * (m * p₂)) then
        1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
      else 0) ≤
      (if p₂ ≤ q_mid then (241 / 100 : ℝ) else if p₂ ≤ q_hi_tail then (301 / 100 : ℝ) else 0) /
        (Real.log (2 * (N : ℝ)) * (m : ℝ) * (p₂ : ℝ)) := by
    intro m hm p₂ hp₂
    split_ifs with hlt hq hqh
    · have hm_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      have hm_le : (m : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        have hm_r : (m : ℝ) ≤ (ChenBridge.chen10_root (2 * N) : ℝ) := Nat.cast_le.mpr hm_mem.2
        have hrt_le : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
          dsimp only [ChenBridge.chen10_root]
          refine (Nat.floor_le (by positivity)).trans_eq ?_
          push_cast; rfl
        exact hm_r.trans hrt_le
      have hp2_le : (p₂ : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
        have hp_r : (p₂ : ℝ) ≤ (q_mid : ℝ) := Nat.cast_le.mpr hq
        exact hp_r.trans (Nat.floor_le (by positivity))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hm).2.pos
      have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₂).2.pos
      have hs_nat : 0 < sOf c := by exact_mod_cast hs_pos
      have hmp_nat : 0 < sOf c * (m * p₂) :=
        Nat.mul_pos hs_nat (Nat.mul_pos (Finset.mem_filter.mp hm).2.pos (Finset.mem_filter.mp hp₂).2.pos)
      have hlog_mp2 : Real.log ((sOf c * (m * p₂) : ℕ) : ℝ) ≤
          Real.log 3 + (7 / 12 : ℝ) * Real.log (2 * (N : ℝ)) := by
        have h1 : ((sOf c * (m * p₂) : ℕ) : ℝ) ≤ 3 * (2 * (N : ℝ)) ^ (7 / 12 : ℝ) := by
          push_cast
          calc (sOf c : ℝ) * ((m : ℝ) * (p₂ : ℝ))
              ≤ 3 * ((2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)) := by gcongr
            _ = 3 * (2 * (N : ℝ)) ^ (7 / 12 : ℝ) := by
                rw [← Real.rpow_add h2Npos]; congr 2; norm_num
        have h2 := Real.log_le_log (Nat.cast_pos.mpr hmp_nat) h1
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2Npos _).ne', Real.log_rpow h2Npos] at h2
        exact h2
      have hlog_den : (100 / 241 : ℝ) * Real.log (2 * (N : ℝ)) ≤
          Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) := by
        rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr hmp_nat.ne')]
        have hcast : ((p + 2 : ℕ) : ℝ) = (p + 2 : ℝ) := by push_cast; rfl
        have hl2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        rw [← hcast]; linarith
      have hdiv : 1 / Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) ≤
          (241 / 100 : ℝ) / Real.log (2 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by linarith) hlog2N_pos]
        nlinarith
      calc 1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
          = (1 / Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ))) / ((m : ℝ) * (p₂ : ℝ)) := by
              push_cast; ring
        _ ≤ ((241 / 100 : ℝ) / Real.log (2 * (N : ℝ))) / ((m : ℝ) * (p₂ : ℝ)) :=
            div_le_div_of_nonneg_right hdiv (by positivity)
        _ = (241 / 100 : ℝ) / (Real.log (2 * (N : ℝ)) * (m : ℝ) * (p₂ : ℝ)) := by ring
    · have hm_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      have hm_le : (m : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        have hm_r : (m : ℝ) ≤ (ChenBridge.chen10_root (2 * N) : ℝ) := Nat.cast_le.mpr hm_mem.2
        have hrt_le : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
          dsimp only [ChenBridge.chen10_root]
          refine (Nat.floor_le (by positivity)).trans_eq ?_
          push_cast; rfl
        exact hm_r.trans hrt_le
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hm).2.pos
      have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₂).2.pos
      have hs_nat : 0 < sOf c := by exact_mod_cast hs_pos
      have hmp_nat : 0 < sOf c * (m * p₂) :=
        Nat.mul_pos hs_nat (Nat.mul_pos (Finset.mem_filter.mp hm).2.pos (Finset.mem_filter.mp hp₂).2.pos)
      have hp2_sq : ((m * p₂ : ℕ) : ℝ) * ((m * p₂ : ℕ) : ℝ) ≤ (m : ℝ) * ((p + 2 : ℝ) / (sOf c : ℝ)) := by
        have h1 : p₂ * (sOf c * (m * p₂)) ≤ p + 2 :=
          Nat.mul_le_of_le_div (sOf c * (m * p₂)) p₂ (p + 2) hlt.le
        have h1r : (p₂ : ℝ) * ((sOf c : ℝ) * ((m : ℝ) * (p₂ : ℝ))) ≤ (p + 2 : ℝ) := by exact_mod_cast h1
        rw [← mul_div_assoc, le_div_iff₀ hs_pos]
        have h2 := mul_le_mul_of_nonneg_left h1r hm_pos.le
        push_cast; linarith
      have hprod_le : ((sOf c * (m * p₂) : ℕ) : ℝ) ^ 2 ≤ 3 * (2 * (N : ℝ) + 2) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        have hp_le2N : (p + 2 : ℝ) ≤ 2 * (N : ℝ) + 2 := by exact_mod_cast (by omega : p + 2 ≤ 2 * N + 2)
        have h1 : ((sOf c * (m * p₂) : ℕ) : ℝ) ^ 2 = (sOf c : ℝ) * ((sOf c : ℝ) * (((m * p₂ : ℕ) : ℝ) * ((m * p₂ : ℕ) : ℝ))) := by
          push_cast; ring
        rw [h1]
        have h2 : (sOf c : ℝ) * (((m * p₂ : ℕ) : ℝ) * ((m * p₂ : ℕ) : ℝ)) ≤ (m : ℝ) * (p + 2 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hp2_sq hs_pos.le
          have heq : (sOf c : ℝ) * ((m : ℝ) * ((p + 2 : ℝ) / (sOf c : ℝ))) = (m : ℝ) * (p + 2 : ℝ) := by
            field_simp [hs_pos.ne']
          linarith
        calc (sOf c : ℝ) * ((sOf c : ℝ) * (((m * p₂ : ℕ) : ℝ) * ((m * p₂ : ℕ) : ℝ)))
            ≤ (sOf c : ℝ) * ((m : ℝ) * (p + 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 hs_pos.le
          _ ≤ 3 * ((2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ) + 2)) := by gcongr
          _ = 3 * (2 * (N : ℝ) + 2) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by ring
      have h2N2 : 3 * (2 * (N : ℝ) + 2) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ 9 * (2 * (N : ℝ)) ^ (4 / 3 : ℝ) := by
        have hle : 2 * (N : ℝ) + 2 ≤ 3 * (2 * (N : ℝ)) := by linarith
        calc 3 * (2 * (N : ℝ) + 2) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)
            ≤ 3 * (3 * (2 * (N : ℝ))) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by gcongr
          _ = 9 * ((2 * (N : ℝ)) ^ (1 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = 9 * (2 * (N : ℝ)) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add h2Npos]; norm_num
      have hlog_sq := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hmp_nat) 2) (hprod_le.trans h2N2)
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2Npos _).ne',
        Real.log_rpow h2Npos] at hlog_sq
      have hlog9 : Real.log 9 ≤ 2 * Real.log 3 := by
        have : (9 : ℝ) = 3 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      have hlog_den : (100 / 301 : ℝ) * Real.log (2 * (N : ℝ)) ≤
          Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) := by
        rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr hmp_nat.ne')]
        have hcast : ((p + 2 : ℕ) : ℝ) = (p + 2 : ℝ) := by push_cast; rfl
        have hl2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        rw [← hcast]; linarith
      have hdiv : 1 / Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) ≤
          (301 / 100 : ℝ) / Real.log (2 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by linarith) hlog2N_pos]; nlinarith
      calc 1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
          = (1 / Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ))) / ((m : ℝ) * (p₂ : ℝ)) := by
              push_cast; ring
        _ ≤ ((301 / 100 : ℝ) / Real.log (2 * (N : ℝ))) / ((m : ℝ) * (p₂ : ℝ)) :=
            div_le_div_of_nonneg_right hdiv (by positivity)
        _ = (301 / 100 : ℝ) / (Real.log (2 * (N : ℝ)) * (m : ℝ) * (p₂ : ℝ)) := by ring
    · exfalso
      have hm_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      have hm_gt : (ChenBridge.P_cut_chen N : ℝ) < (m : ℝ) := by exact_mod_cast hm_mem.1
      have hPcut_lo : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) / 2 ≤ (ChenBridge.P_cut_chen N : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))
        have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
          (by norm_num : (2 : ℝ) ≤ 16).trans (h16_4.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
        change (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) < (ChenBridge.P_cut_chen N : ℝ) + 1 at hfl; linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hm).2.pos
      have hp2_sq : ((m * p₂ : ℕ) : ℝ) * (p₂ : ℝ) ≤ (p + 2 : ℝ) := by
        have h1 : p₂ * (sOf c * (m * p₂)) ≤ p + 2 := Nat.mul_le_of_le_div _ _ _ hlt.le
        have h1r : (p₂ : ℝ) * ((sOf c : ℝ) * ((m : ℝ) * (p₂ : ℝ))) ≤ (p + 2 : ℝ) := by exact_mod_cast h1
        have hs1 : (1 : ℝ) ≤ (sOf c : ℝ) := by rcases hs_props with h | h <;> rw [h] <;> norm_num
        have h2 : (p₂ : ℝ) * ((m : ℝ) * (p₂ : ℝ)) ≤ (p₂ : ℝ) * ((sOf c : ℝ) * ((m : ℝ) * (p₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hs1) (Nat.cast_nonneg _)
        push_cast; linarith
      have hp_le2N : (p + 2 : ℝ) ≤ 3 * (2 * (N : ℝ)) := by
        have : (p + 2 : ℝ) ≤ 2 * (N : ℝ) + 2 := by exact_mod_cast (by omega : p + 2 ≤ 2 * N + 2)
        linarith
      have hp2_sq_ub : (p₂ : ℝ) ^ 2 ≤ 6 * (2 * (N : ℝ)) ^ (66732 / 100000 : ℝ) := by
        have hm_lo : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) / 2 ≤ (m : ℝ) := by linarith
        have h1 : (p₂ : ℝ) ^ 2 * ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) / 2) ≤ 3 * (2 * (N : ℝ)) := by
          calc (p₂ : ℝ) ^ 2 * ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) / 2)
              ≤ (p₂ : ℝ) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hm_lo (sq_nonneg _)
            _ = ((m * p₂ : ℕ) : ℝ) * (p₂ : ℝ) := by push_cast; ring
            _ ≤ 3 * (2 * (N : ℝ)) := hp2_sq.trans hp_le2N
        have hpos_r : 0 < (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := Real.rpow_pos_of_pos h2Npos _
        have hexp : (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (66732 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
          rw [← Real.rpow_add h2Npos, show (66732 / 100000 : ℝ) + 33268 / 100000 = 1 by norm_num, Real.rpow_one]
        have h2 : (p₂ : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤
            (6 * (2 * (N : ℝ)) ^ (66732 / 100000 : ℝ)) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
          linarith
        exact le_of_mul_le_mul_right h2 hpos_r
      have h6_le : (6 : ℝ) ≤ (2 * (N : ℝ)) ^ (68 / 100000 : ℝ) := by
        have hl6 : Real.log (6 : ℝ) ≤ 5 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)).trans (by norm_num)
        have hexp_le : Real.log (6 : ℝ) ≤ (68 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) := by linarith
        have h1 := Real.exp_le_exp.mpr hexp_le
        rw [mul_comm (68 / 100000 : ℝ)] at h1
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 6), ← Real.rpow_def_of_pos h2Npos] at h1
        exact h1
      have hp2_ub : (p₂ : ℝ) ≤ (2 * (N : ℝ)) ^ (334 / 1000 : ℝ) := by
        have hsq : (p₂ : ℝ) ^ 2 ≤ ((2 * (N : ℝ)) ^ (334 / 1000 : ℝ)) ^ 2 := by
          calc (p₂ : ℝ) ^ 2 ≤ 6 * (2 * (N : ℝ)) ^ (66732 / 100000 : ℝ) := hp2_sq_ub
            _ ≤ (2 * (N : ℝ)) ^ (68 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (66732 / 100000 : ℝ) := by gcongr
            _ = (2 * (N : ℝ)) ^ (668 / 1000 : ℝ) := by rw [← Real.rpow_add h2Npos]; congr 1; norm_num
            _ = ((2 * (N : ℝ)) ^ (334 / 1000 : ℝ)) ^ 2 := by
                rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2Npos.le]; congr 1; norm_num
        exact le_of_sq_le_sq hsq (by positivity)
      have hqhi_gt : (2 * (N : ℝ)) ^ (334 / 1000 : ℝ) < (q_hi_tail : ℝ) + 1 := Nat.lt_floor_add_one _
      have hp2_lt : p₂ < q_hi_tail + 1 := by exact_mod_cast (by linarith : (p₂ : ℝ) < (q_hi_tail : ℝ) + 1)
      exact hqh (Nat.lt_succ_iff.mp hp2_lt)
    · positivity
    · positivity
    · positivity
  have hm_sum : ∑ m ∈ tail_m_set N, (1 : ℝ) / (m : ℝ) ≤ 198 / 100000 := by
    have hPcut_ge : 2 ≤ ChenBridge.P_cut_chen N := by
      have h1 : (2 * (N : ℝ)) ^ (1 / 16 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))
      change (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) < (ChenBridge.P_cut_chen N : ℝ) + 1 at hfl
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (ChenBridge.P_cut_chen N : ℝ))
    have hle_root : ChenBridge.P_cut_chen N ≤ ChenBridge.chen10_root (2 * N) := by
      dsimp only [ChenBridge.P_cut_chen, ChenBridge.chen10_root]
      have h2N_eq : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
      rw [h2N_eq]
      exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (33268 / 100000 : ℝ) ≤ 1 / 3))
    have hp := hPm (ChenBridge.P_cut_chen N) (ChenBridge.chen10_root (2 * N)) hPcut_ge hle_root
    have hlog_P : (33268 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) - Real.log 2 ≤
        Real.log (ChenBridge.P_cut_chen N : ℝ) := by
      have h1 : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) / 2 ≤ (ChenBridge.P_cut_chen N : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))
        have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
          (by norm_num : (2 : ℝ) ≤ 16).trans (h16_4.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
        change (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) < (ChenBridge.P_cut_chen N : ℝ) + 1 at hfl; linarith
      have hl := Real.log_le_log (by positivity) h1
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow h2Npos] at hl; linarith
    have hlog_R : Real.log (ChenBridge.chen10_root (2 * N) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have h1 : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        have h2N_eq : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
        rw [← h2N_eq]
        exact Nat.floor_le (by positivity)
      have hrt_pos : 0 < ChenBridge.chen10_root (2 * N) := lt_of_lt_of_le (by omega) hle_root
      have hl := Real.log_le_log (Nat.cast_pos.mpr hrt_pos) h1
      rwa [Real.log_rpow h2Npos] at hl
    have hl2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hP_lo' : (332679 / 1000000 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log (ChenBridge.P_cut_chen N : ℝ) := by linarith
    have hp_pos : 0 < Real.log (ChenBridge.P_cut_chen N : ℝ) := by linarith
    have hrat : Real.log (ChenBridge.chen10_root (2 * N) : ℝ) / Real.log (ChenBridge.P_cut_chen N : ℝ) ≤
        1 + 197 / 100000 := by
      rw [div_le_iff₀ hp_pos]; linarith
    have hlog1 : Real.log (Real.log (ChenBridge.chen10_root (2 * N) : ℝ) / Real.log (ChenBridge.P_cut_chen N : ℝ)) ≤
        197 / 100000 := by
      have hr_pos : 0 < Real.log (ChenBridge.chen10_root (2 * N) : ℝ) := by
        have h1 : (ChenBridge.P_cut_chen N : ℝ) ≤ (ChenBridge.chen10_root (2 * N) : ℝ) := Nat.cast_le.mpr hle_root
        have h2 := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < ChenBridge.P_cut_chen N)) h1
        linarith
      exact (Real.log_le_sub_one_of_pos (div_pos hr_pos hp_pos)).trans (by linarith)
    have hCm_div : C_m / Real.log (ChenBridge.P_cut_chen N : ℝ) ≤ 1 / 100000 := by
      have hpc_ge : 100000 * C_m ≤ Real.log (ChenBridge.P_cut_chen N : ℝ) := by linarith
      rw [div_le_iff₀ hp_pos]; linarith
    exact hp.trans (by linarith)
  have hp2_S1 : ∑ p₂ ∈ S1, (1 : ℝ) / (p₂ : ℝ) ≤ 694 / 1000 := by
    have hsub : S1 ⊆ (Finset.Ioc (z_chen N - 1) q_mid).filter Nat.Prime := fun p₂ hp => by
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_Ico.mp h2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩, h2.2⟩
    have hle_m : ∑ p₂ ∈ S1, (1 : ℝ) / (p₂ : ℝ) ≤
        ∑ p₂ ∈ (Finset.Ioc (z_chen N - 1) q_mid).filter Nat.Prime, (1 : ℝ) / (p₂ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hz1_2 : 2 ≤ z_chen N - 1 := by omega
    have hzq : z_chen N - 1 ≤ q_mid := by
      have h1 : (z_chen N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
        have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ))
        change (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 at hc
        have : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      have h2 : (2 * (N : ℝ)) ^ (1 / 4 : ℝ) - 1 ≤ (q_mid : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (1 / 4 : ℝ))
        change (2 * (N : ℝ)) ^ (1 / 4 : ℝ) < (q_mid : ℝ) + 1 at hfl
        linarith
      have h3 : 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
        have ha : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
          (by norm_num : (2 : ℝ) ≤ 16).trans (h16_4.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
        have hb := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg h2Npos.le (1 / 8 : ℝ))
        rw [← Real.rpow_add h2Npos, show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num] at hb
        exact hb
      have hz_cast : ((z_chen N - 1 : ℕ) : ℝ) = (z_chen N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ z_chen N), Nat.cast_one]
      exact_mod_cast (by linarith [hz_cast] : ((z_chen N - 1 : ℕ) : ℝ) ≤ (q_mid : ℝ))
    have hp := hPm (z_chen N - 1) q_mid hz1_2 hzq
    have hlog_z1 : (1 / 8 : ℝ) * Real.log (2 * (N : ℝ)) - Real.log 2 ≤ Real.log ((z_chen N - 1 : ℕ) : ℝ) := by
      have hsub1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) / 2 ≤ ((z_chen N - 1 : ℕ) : ℝ) := by
        have hc : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
        have h16z : (16 : ℝ) ≤ (z_chen N : ℝ) := by exact_mod_cast hz16
        have hcast : ((z_chen N - 1 : ℕ) : ℝ) = (z_chen N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ z_chen N), Nat.cast_one]
        linarith [hcast, Real.one_le_rpow h2N1 (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      have hl := Real.log_le_log (by positivity) hsub1
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow h2Npos] at hl; linarith
    have hlog_q : Real.log (q_mid : ℝ) ≤ (1 / 4 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have h1 : (q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      have hqm_pos' : 0 < q_mid := lt_of_lt_of_le (by decide) hqm_pos
      have hl := Real.log_le_log (Nat.cast_pos.mpr hqm_pos') h1
      rwa [Real.log_rpow h2Npos] at hl
    have hrat : Real.log (q_mid : ℝ) / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 + 1 / 5000 := by
      have hzp : 0 < Real.log ((z_chen N - 1 : ℕ) : ℝ) := by linarith [Real.log_two_lt_d9]
      rw [div_le_iff₀ hzp]
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlog_2 : Real.log (Real.log (q_mid : ℝ) / Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤
        Real.log 2 + 1 / 10000 := by
      have hzp : 0 < Real.log ((z_chen N - 1 : ℕ) : ℝ) := by linarith [Real.log_two_lt_d9]
      have hqp : 0 < Real.log (q_mid : ℝ) := by
        have h1 : ((z_chen N - 1 : ℕ) : ℝ) ≤ (q_mid : ℝ) := Nat.cast_le.mpr hzq
        have h2 := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < z_chen N - 1)) h1
        linarith
      have h1 : Real.log (Real.log (q_mid : ℝ) / Real.log ((z_chen N - 1 : ℕ) : ℝ)) ≤ Real.log (2 + 1 / 5000) :=
        Real.log_le_log (div_pos hqp hzp) hrat
      have h2 : Real.log ((2 + 1 / 5000 : ℝ) / 2) ≤ 1 / 10000 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at h2; linarith
    have hCm_div : C_m / Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ 1 / 10000 := by
      have hzp : 0 < Real.log ((z_chen N - 1 : ℕ) : ℝ) := by linarith [Real.log_two_lt_d9]
      rw [div_le_iff₀ hzp]
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    exact hle_m.trans (hp.trans (by linarith [Real.log_two_lt_d9]))
  have hp2_S2 : ∑ p₂ ∈ S2, (1 : ℝ) / (p₂ : ℝ) ≤ 294 / 1000 := by
    have hsub : S2 ⊆ (Finset.Ioc q_mid q_hi_tail).filter Nat.Prime := fun p₂ hp => by
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1.2.1, h1.2.2⟩, h2.2⟩
    have hle_m : ∑ p₂ ∈ S2, (1 : ℝ) / (p₂ : ℝ) ≤
        ∑ p₂ ∈ (Finset.Ioc q_mid q_hi_tail).filter Nat.Prime, (1 : ℝ) / (p₂ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hqh_ge : q_mid ≤ q_hi_tail := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    have hp := hPm q_mid q_hi_tail hqm_pos hqh_ge
    have hlog_qm : (1 / 4 : ℝ) * Real.log (2 * (N : ℝ)) - Real.log 2 ≤ Real.log (q_mid : ℝ) := by
      have h1 : (2 * (N : ℝ)) ^ (1 / 4 : ℝ) / 2 ≤ (q_mid : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (1 / 4 : ℝ))
        have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
          (by norm_num : (2 : ℝ) ≤ 16).trans (h16_4.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
        linarith
      have hl := Real.log_le_log (by positivity) h1
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow h2Npos] at hl; linarith
    have hlog_qh : Real.log (q_hi_tail : ℝ) ≤ (334 / 1000 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have h1 : (q_hi_tail : ℝ) ≤ (2 * (N : ℝ)) ^ (334 / 1000 : ℝ) := Nat.floor_le (by positivity)
      have hqh_pos : 0 < q_hi_tail := lt_of_lt_of_le (by omega) hqh_ge
      have hl := Real.log_le_log (Nat.cast_pos.mpr hqh_pos) h1
      rwa [Real.log_rpow h2Npos] at hl
    have hrat : Real.log (q_hi_tail : ℝ) / Real.log (q_mid : ℝ) ≤ 1337 / 1000 := by
      have hqp : 0 < Real.log (q_mid : ℝ) := by linarith [Real.log_two_lt_d9]
      rw [div_le_iff₀ hqp]
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlog_1337 : Real.log (Real.log (q_hi_tail : ℝ) / Real.log (q_mid : ℝ)) ≤ 292 / 1000 := by
      have hqp : 0 < Real.log (q_mid : ℝ) := by linarith [Real.log_two_lt_d9]
      have hqhp : 0 < Real.log (q_hi_tail : ℝ) := by
        have h1 : (q_mid : ℝ) ≤ (q_hi_tail : ℝ) := Nat.cast_le.mpr hqh_ge
        have h2 := Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hqm_pos)) h1
        linarith
      have h1 : Real.log (Real.log (q_hi_tail : ℝ) / Real.log (q_mid : ℝ)) ≤ Real.log (1337 / 1000 : ℝ) :=
        Real.log_le_log (div_pos hqhp hqp) hrat
      have hdiv := Real.log_div_le_sum_range_add (x := (337 / 2337 : ℝ)) (by norm_num) (by norm_num) 2
      have hrew : Real.log ((1 + (337 / 2337 : ℝ)) / (1 - 337 / 2337)) = Real.log (1337 / 1000 : ℝ) := by norm_num
      rw [hrew] at hdiv
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hdiv
      norm_num at hdiv; linarith
    have hCm_div : C_m / Real.log (q_mid : ℝ) ≤ 1 / 1000 := by
      have hqp : 0 < Real.log (q_mid : ℝ) := by linarith [Real.log_two_lt_d9]
      rw [div_le_iff₀ hqp]
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    exact hle_m.trans (hp.trans (by linarith))
  have hsum_p2 : ∑ p₂ ∈ tail_p2_set N,
      (if p₂ ≤ q_mid then (241 / 100 : ℝ) else if p₂ ≤ q_hi_tail then (301 / 100 : ℝ) else 0) / (p₂ : ℝ) ≤
      257 / 100 := by
    have h1 : ∑ p₂ ∈ tail_p2_set N,
          (if p₂ ≤ q_mid then (241 / 100 : ℝ) else if p₂ ≤ q_hi_tail then (301 / 100 : ℝ) else 0) / (p₂ : ℝ) =
        (241 / 100 : ℝ) * ∑ p₂ ∈ S1, (1 : ℝ) / (p₂ : ℝ) +
          (301 / 100 : ℝ) * ∑ p₂ ∈ S2, (1 : ℝ) / (p₂ : ℝ) := by
      have hs1_eq : ∑ p₂ ∈ S1, (1 : ℝ) / (p₂ : ℝ) =
          ∑ p₂ ∈ tail_p2_set N, if p₂ ≤ q_mid then (1 : ℝ) / (p₂ : ℝ) else 0 :=
        Finset.sum_filter _ _
      have hs2_eq : ∑ p₂ ∈ S2, (1 : ℝ) / (p₂ : ℝ) =
          ∑ p₂ ∈ tail_p2_set N, if q_mid < p₂ ∧ p₂ ≤ q_hi_tail then (1 : ℝ) / (p₂ : ℝ) else 0 :=
        Finset.sum_filter _ _
      rw [hs1_eq, hs2_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      split_ifs <;> try omega
      · ring
      · ring
      · ring
    rw [h1]; nlinarith
  have hw_le : w_tail_sm N c p ≤ (198 / 100000 : ℝ) * (257 / 100 : ℝ) / Real.log (2 * (N : ℝ)) := by
    rw [w_tail_sm]
    have hstep1 : ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
          (if p₂ < (p + 2) / (sOf c * (m * p₂)) then
            1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
          else 0) ≤
        ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
          (if p₂ ≤ q_mid then (241 / 100 : ℝ) else if p₂ ≤ q_hi_tail then (301 / 100 : ℝ) else 0) /
            (Real.log (2 * (N : ℝ)) * (m : ℝ) * (p₂ : ℝ)) :=
      Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun p₂ hp₂ => hpt_bnd m hm p₂ hp₂
    have hfac : ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
          (if p₂ ≤ q_mid then (241 / 100 : ℝ) else if p₂ ≤ q_hi_tail then (301 / 100 : ℝ) else 0) /
            (Real.log (2 * (N : ℝ)) * (m : ℝ) * (p₂ : ℝ)) =
        (∑ m ∈ tail_m_set N, (1 : ℝ) / (m : ℝ)) *
          (∑ p₂ ∈ tail_p2_set N,
            (if p₂ ≤ q_mid then (241 / 100 : ℝ) else if p₂ ≤ q_hi_tail then (301 / 100 : ℝ) else 0) / (p₂ : ℝ)) /
            Real.log (2 * (N : ℝ)) := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      ring
    rw [hfac] at hstep1
    refine hstep1.trans (div_le_div_of_nonneg_right ?_ hlog2N_pos.le)
    exact mul_le_mul hm_sum hsum_p2 (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (by norm_num)
  calc Real.log (2 * (N : ℝ)) * w_tail_sm N c p
      ≤ Real.log (2 * (N : ℝ)) * ((198 / 100000 : ℝ) * (257 / 100 : ℝ) / Real.log (2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hw_le hlog2N_pos.le
    _ = (198 / 100000 : ℝ) * (257 / 100 : ℝ) := by field_simp [hlog2N_pos.ne']
    _ ≤ 51 / 10000 := by norm_num

set_option maxHeartbeats 1600000 in
lemma w_M3_sm_upper :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ p ∈ hiI N,
      Real.log (2 * (N : ℝ)) * w_M3_sm N c p ≤ 3632 / 10000 := by
  obtain ⟨c_m, hc_m_pos, hM_eq⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  obtain ⟨C_r, hCr_pos, hPm⟩ := prime_recip_sum_Ioc_le
  obtain ⟨X_in, hX_in⟩ := eventually_atTop.mp
    (Taske724d7d203de1af512de02c5_chen_triple_size_aux_inner c_m _ hc_m_pos.le hM_eq)
  obtain ⟨X_out, hX_out⟩ := eventually_atTop.mp
    (Taske724d7d203de1af512de02c5_chen_triple_size_aux_outer c_m _ hc_m_pos.le hM_eq)
  obtain ⟨X_f, hX_f⟩ := eventually_atTop.mp Taske724d7d203de1af512de02c5_chen_triple_size_aux_facts
  have hlog_big := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (10000000 * (c_m + C_r + 1000)) ((10 : ℝ) ^ 20))
  filter_upwards [hlog_big, hiI_bounds_ev,
      rpow_ev_ge_2c (1000 : ℝ) (by norm_num : (0 : ℝ) < 1 / 16),
      eventually_ge_atTop (max 100000 (max X_in (max X_out X_f)))] with
      N hlogN ⟨hLcut, hNcut2N, _⟩ h16 hbig c hc p hp
  let x := 2 * N
  have hx_cast : (x : ℝ) = 2 * (N : ℝ) := by dsimp [x]; push_cast; rfl
  have h16x : (1000 : ℝ) ≤ (x : ℝ) ^ (1 / 16 : ℝ) := by rw [hx_cast]; exact h16
  have h16x_16 : (16 : ℝ) ≤ (x : ℝ) ^ (1 / 16 : ℝ) := (by norm_num : (16 : ℝ) ≤ 1000).trans h16x
  have hx_in := hX_in x (by omega)
  have hx_out := hX_out x (by omega)
  have hx_f := hX_f x (by omega)
  obtain ⟨hxpos, hL_f, hroot4, hz4, hrootle, hzle, hrootlog, hzlog, hzr⟩ := hx_f
  have h2N1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have h2Npos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogx_ge : 10000000 * (c_m + C_r + 1000) ≤ Real.log (x : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast (by omega : N ≤ x))
    exact (le_max_left _ _).trans (hlogN.trans h1)
  have hlogx_20 : (10 : ℝ) ^ 20 ≤ Real.log (x : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast (by omega : N ≤ x))
    exact (le_max_right _ _).trans (hlogN.trans h1)
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith [hc_m_pos, hCr_pos]
  have hs_props : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with h0; split_ifs <;> simp
  have hs_le3 : (sOf c : ℝ) ≤ 3 := by rcases hs_props with h | h <;> rw [h] <;> norm_num
  have hs_pos : (0 : ℝ) < sOf c := by rcases hs_props with h | h <;> rw [h] <;> norm_num
  have hs_nat : 0 < sOf c := by rcases hs_props with h | h <;> rw [h] <;> decide
  -- Lower bound on `log ((p + 2) / sOf c)` vs `log x`
  have hlog_p2_gap : Real.log (x : ℝ) - (10 * Real.log (Real.log (x : ℝ)) + 4) ≤
      Real.log ((p + 2 : ℝ) / (sOf c : ℝ)) := by
    have hnc_ge : (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 10) ≤ (p + 2 : ℝ) := by
      have hp_lo : N_cut N < p := (Finset.mem_Ioc.mp hp).1
      have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 10)
      have hnc_eq : N_cut N = Nat.floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 10) := by
        dsimp only [N_cut]; rw [hx_cast]
      rw [← hnc_eq] at hfl
      have h1 : (1 : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 10 / 2 := by
        have : (Real.log (x : ℝ)) ^ 10 ≤ (x : ℝ) / 4 := by
          have hl1 : Real.log (x : ℝ) ≤ 40 * (x : ℝ) ^ (1 / 40 : ℝ) := by
            have h0 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2Npos (1 / 40 : ℝ))
            rw [Real.log_rpow h2Npos] at h0; linarith [Real.rpow_nonneg h2Npos.le (1 / 40 : ℝ)]
          have hp10 : (Real.log (x : ℝ)) ^ 10 ≤ (40 ^ 10 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) := by
            calc _ ≤ (40 * (x : ℝ) ^ (1 / 40 : ℝ)) ^ 10 := pow_le_pow_left₀ hlogx_pos.le hl1 10
              _ = 40 ^ 10 * ((x : ℝ) ^ (1 / 40 : ℝ)) ^ 10 := by ring
              _ = 40 ^ 10 * (x : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul h2Npos.le]; congr 2; norm_num
          have h12 : (4 * 40 ^ 10 : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) := by
            have h1' : (1000 : ℝ) ^ 10 ≤ ((x : ℝ) ^ (1 / 16 : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) h16x 10
            rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul h2Npos.le] at h1'
            have he : (4 * 40 ^ 10 : ℝ) ≤ 1000 ^ 10 := by norm_num
            have hexp_10 : ((x : ℝ) ^ ((1 / 16 : ℝ) * (10 : ℕ))) ≤ (x : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            linarith
          calc (Real.log (x : ℝ)) ^ 10 ≤ 40 ^ 10 * (x : ℝ) ^ (1 / 4 : ℝ) := hp10
            _ = (4 * 40 ^ 10 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) / 4 := by ring
            _ ≤ (x : ℝ) ^ (3 / 4 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) / 4 := by gcongr
            _ = (x : ℝ) / 4 := by
                rw [← Real.rpow_add h2Npos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
        rw [le_div_iff₀ (by norm_num), le_div_iff₀ (pow_pos hlogx_pos 10)]; linarith
      have hp_r : (N_cut N : ℝ) ≤ (p + 2 : ℝ) := by exact_mod_cast (by omega : N_cut N ≤ p + 2)
      have hdiv_eq : (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 10) = (x : ℝ) / (Real.log (x : ℝ)) ^ 10 / 2 := by ring
      linarith
    have hlog := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hnc_ge hs_pos.le)
    rw [Real.log_div (by positivity) hs_pos.ne', Real.log_div h2Npos.ne' (by positivity),
      Real.log_mul (by norm_num) (pow_pos hlogx_pos 10).ne', Real.log_pow] at hlog
    have h23 : Real.log 2 + Real.log (sOf c : ℝ) ≤ 4 := by
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hl3 : Real.log (sOf c : ℝ) ≤ 2 := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith [hs_le3])
      linarith
    push_cast at hlog ⊢; linarith
  -- Map each `(k, m)` in `w_M3_sm N c p` to `(p₁, p₂)` in `P1 × P2_all p₁`
  let P1 := (Finset.Icc (Taske724d7d203de1af512de02c5_z x) (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime
  let P2_main : ℕ → Finset ℕ := fun p₁ =>
    (Finset.Ioc (Taske724d7d203de1af512de02c5_root x) ⌊((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  let P2_extra : ℕ → Finset ℕ := fun p₁ =>
    (Finset.Ioc ⌊((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  let P2_all : ℕ → Finset ℕ := fun p₁ =>
    (Finset.Ioc (Taske724d7d203de1af512de02c5_root x)
      ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  have hz_eq : ChenBridge.chen10_z x = Taske724d7d203de1af512de02c5_z x := rfl
  have hr_eq : ChenBridge.chen10_root x = Taske724d7d203de1af512de02c5_root x := rfl
  have hlog_box_ge : ∀ p₁ ∈ P1, ∀ p₂ : ℕ, Nat.Prime p₂ →
      (p₂ : ℝ) ≤ ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) →
      ((p₁ : ℝ) * (p₂ : ℝ) ≤ (4 / 3 : ℝ) * (x : ℝ) ^ (2 / 3 : ℝ)) ∧
      ((1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ))) ∧
      ((1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) := by
    intro p₁ hp₁ p₂ hp2_pr hp2_ub
    have hp1_pr := (Finset.mem_filter.mp hp₁).2
    have hp1_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have hp1_r : (p₁ : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := (Nat.cast_le.mpr hp1_le).trans hrootle
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
    have hp12_ub : (p₁ : ℝ) * (p₂ : ℝ) ≤ (4 / 3 : ℝ) * (x : ℝ) ^ (2 / 3 : ℝ) := by
      have hmul : (p₁ : ℝ) * (p₂ : ℝ) ≤ (p₁ : ℝ) * ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hp2_ub hp1_pos.le
      have hsq : ((p₁ : ℝ) * ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 ≤
          (206 / 200 : ℝ) * (x : ℝ) ^ (4 / 3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (((206 / 200 : ℝ) * _ / _) ^ _), ← Real.rpow_mul (by positivity)]
        norm_num
        have hsimp : (p₁ : ℝ) ^ 2 * ((103 / 100 : ℝ) * (x : ℝ) / (p₁ : ℝ)) =
            (103 / 100 : ℝ) * (x : ℝ) * (p₁ : ℝ) := by field_simp [hp1_pos.ne']
        rw [hsimp]
        calc (103 / 100 : ℝ) * (x : ℝ) * (p₁ : ℝ)
            ≤ (103 / 100 : ℝ) * (x : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) := by gcongr
          _ = (103 / 100 : ℝ) * ((x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (103 / 100 : ℝ) * (x : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add h2Npos]; norm_num
      refine le_of_sq_le_sq ?_ (by positivity)
      have hx43 : (x : ℝ) ^ (4 / 3 : ℝ) = ((x : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul h2Npos.le]; norm_num
      have h2 := (pow_le_pow_left₀ (by positivity) hmul 2).trans hsq
      rw [hx43] at h2; nlinarith [sq_nonneg ((x : ℝ) ^ (2 / 3 : ℝ))]
    have hprod_le : ((sOf c * (p₁ * p₂) : ℕ) : ℝ) ≤ 4 * (x : ℝ) ^ (2 / 3 : ℝ) := by
      push_cast; calc (sOf c : ℝ) * ((p₁ : ℝ) * (p₂ : ℝ))
          ≤ 3 * ((4 / 3 : ℝ) * (x : ℝ) ^ (2 / 3 : ℝ)) := by gcongr
        _ = 4 * (x : ℝ) ^ (2 / 3 : ℝ) := by ring
    have h4log : Real.log 4 ≤ 2 := by
      have h4e : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4e, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    have hll : 10 * Real.log (Real.log (x : ℝ)) ≤ (1 / 20 : ℝ) * Real.log (x : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogx_pos (1 / 2 : ℝ))
      rw [Real.log_rpow hlogx_pos] at hsub
      have hr : Real.log (Real.log (x : ℝ)) ≤ 2 * Real.sqrt (Real.log (x : ℝ)) := by
        rw [Real.sqrt_eq_rpow]
        linarith [Real.rpow_nonneg hlogx_pos.le (1 / 2 : ℝ)]
      have hsq_ge : (1000 : ℝ) ≤ Real.sqrt (Real.log (x : ℝ)) :=
        Real.le_sqrt_of_sq_le (by linarith [hc_m_pos, hCr_pos])
      have hr1 : 20 * Real.sqrt (Real.log (x : ℝ)) ≤ (1 / 20 : ℝ) * Real.log (x : ℝ) := by
        calc 20 * Real.sqrt (Real.log (x : ℝ))
            = ((1 / 20 : ℝ) * 400) * Real.sqrt (Real.log (x : ℝ)) := by norm_num
          _ ≤ ((1 / 20 : ℝ) * Real.sqrt (Real.log (x : ℝ))) * Real.sqrt (Real.log (x : ℝ)) := by
              gcongr; linarith
          _ = (1 / 20 : ℝ) * (Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ))) := by ring
          _ = (1 / 20 : ℝ) * Real.log (x : ℝ) := by rw [Real.mul_self_sqrt hlogx_pos.le]
      linarith
    have hm12_pos : 0 < p₁ * p₂ := Nat.mul_pos hp1_pr.pos hp2_pr.pos
    have hsm_pos : 0 < sOf c * (p₁ * p₂) := Nat.mul_pos hs_nat hm12_pos
    have hlog_sub_pos : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤
        Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ)) := by
      have hlog_prod : Real.log ((sOf c * (p₁ * p₂) : ℕ) : ℝ) ≤
          Real.log 4 + (2 / 3 : ℝ) * Real.log (x : ℝ) := by
        have h := Real.log_le_log (Nat.cast_pos.mpr hsm_pos) hprod_le
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2Npos _).ne', Real.log_rpow h2Npos] at h
        exact h
      have hdiv_cast : Real.log ((p + 2 : ℝ) / (sOf c : ℝ)) = Real.log (p + 2 : ℝ) - Real.log (sOf c : ℝ) :=
        Real.log_div (by positivity) hs_pos.ne'
      have hs_nn : 0 ≤ Real.log (sOf c : ℝ) := Real.log_nonneg (by rcases hs_props with h | h <;> rw [h] <;> norm_num)
      rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr hsm_pos.ne')]
      linarith [hlog_p2_gap, hdiv_cast, hs_nn, hlog_prod, h4log, hll, hlogx_20]
    have hlog_x_pos : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤
        Real.log ((x : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) := by
      have hlp : Real.log ((p₁ * p₂ : ℕ) : ℝ) ≤ Real.log 4 + (2 / 3 : ℝ) * Real.log (x : ℝ) := by
        have h1 : ((p₁ * p₂ : ℕ) : ℝ) ≤ 4 * (x : ℝ) ^ (2 / 3 : ℝ) := by
          push_cast; linarith [hp12_ub, Real.rpow_nonneg h2Npos.le (2 / 3 : ℝ)]
        have h := Real.log_le_log (Nat.cast_pos.mpr hm12_pos) h1
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2Npos _).ne', Real.log_rpow h2Npos] at h
        exact h
      rw [Real.log_div h2Npos.ne' (Nat.cast_ne_zero.mpr hm12_pos.ne')]
      linarith
    exact ⟨hp12_ub, hlog_sub_pos, hlog_x_pos⟩
  have hterm_le : ∀ k ∈ Finset.range (ChenBridge.chen10_e3_K x), ∀ m ∈ Finset.Ioc 0 x,
      (if ChenBridge.chen10_e3_a x k m = 1 ∧ M3_p3_lo N k < (p + 2) / (sOf c * m) then
        1 / ((m : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ)))
      else 0) ≤
      ∑ p₁ ∈ P1, ∑ p₂ ∈ (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
          (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
            (fun p₂ => Nat.Prime p₂ ∧ p₁ * p₂ = m ∧
              p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊),
        (1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ)))) := by
    intro k hk m hm
    split_ifs with hcond
    · have ha1 : ChenBridge.chen10_e3_a x k m = 1 := hcond.1
      rw [ChenBridge.chen10_e3_a] at ha1
      split_ifs at ha1 with hex
      · rcases hex with ⟨p₁, p₂, hp1, hp2, hz_p1, hr_p1, hVk_p2, hVk1_p2, rfl⟩
        have hp1_mem : p₁ ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz_p1, hr_p1⟩, hp1⟩
        have hVk_ge_root : ChenBridge.chen10_root x ≤ ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k := by
          dsimp [ChenBridge.chen10_e3_V]
          exact Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
        have hr100 : 100 ≤ ChenBridge.chen10_root x := by
          have h2' : (1000 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
            have h1' : (16 : ℝ) ^ 5 ≤ ((x : ℝ) ^ (1 / 16 : ℝ)) ^ 5 := pow_le_pow_left₀ (by norm_num) h16x_16 5
            rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul h2Npos.le] at h1'
            norm_num at h1'
            exact (by norm_num : (1000 : ℝ) ≤ 1048576).trans (h1'.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
          have hfl := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 3 : ℝ))
          change (x : ℝ) ^ (1 / 3 : ℝ) < (ChenBridge.chen10_root x : ℝ) + 1 at hfl
          exact_mod_cast (by linarith : (100 : ℝ) ≤ (ChenBridge.chen10_root x : ℝ))
        have hVk_pos : 100 ≤ ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k := by omega
        have hp2_ub : p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊ := by
          have hM3_lt : ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k < (p + 2) / (sOf c * (p₁ * p₂)) :=
            lt_of_le_of_lt (le_max_right _ _) hcond.2
          have hp2_le_V : (p₂ : ℝ) ≤ (201 / 200 : ℝ) * ((ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) + 1) := by
            have h1 : (p₂ : ℝ) ≤ (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1) : ℝ) := by exact_mod_cast hVk1_p2
            have h2 := h1.trans (Nat.floor_le (by positivity))
            have hfl := Nat.lt_floor_add_one ((ChenBridge.chen10_root x : ℝ) * (201 / 200 : ℝ) ^ k)
            change (ChenBridge.chen10_root x : ℝ) * (201 / 200 : ℝ) ^ k <
              (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) + 1 at hfl
            calc (p₂ : ℝ) ≤ (ChenBridge.chen10_root x : ℝ) * (201 / 200 : ℝ) ^ (k + 1) := h2
              _ = ((ChenBridge.chen10_root x : ℝ) * (201 / 200 : ℝ) ^ k) * (201 / 200 : ℝ) := by ring
              _ ≤ ((ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) + 1) * (201 / 200 : ℝ) := by gcongr
              _ = (201 / 200 : ℝ) * ((ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) + 1) := by ring
          have hV_mul : ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k * (p₁ * p₂) ≤ x + 2 := by
            have h1 : ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k * (sOf c * (p₁ * p₂)) ≤ p + 2 :=
              Nat.mul_le_of_le_div _ _ _ hM3_lt.le
            have hp2N : p ≤ x := (Finset.mem_Ioc.mp hp).2
            calc ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k * (p₁ * p₂)
                ≤ ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k * (sOf c * (p₁ * p₂)) :=
                  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hs_nat)
              _ ≤ p + 2 := h1
              _ ≤ x + 2 := by omega
          have hVr : (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) + 1 ≤
              (101 / 100 : ℝ) * (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) := by
            have : (100 : ℝ) ≤ (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) := by exact_mod_cast hVk_pos
            linarith
          have hp2_sq : (p₂ : ℝ) ^ 2 ≤ (206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ) := by
            have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1.pos
            have hVm_r : (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) * ((p₁ : ℝ) * (p₂ : ℝ)) ≤ (x : ℝ) + 2 := by
              exact_mod_cast hV_mul
            have hx2 : (x : ℝ) + 2 ≤ (203 / 202 : ℝ) * (x : ℝ) := by
              have : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1000 ≤ x)
              linarith
            have h1 : (p₂ : ℝ) ≤ ((201 / 200 : ℝ) * (101 / 100 : ℝ)) *
                (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) := by linarith
            have hc_ub : ((201 / 200 : ℝ) * (101 / 100 : ℝ)) * (203 / 202 : ℝ) ≤ 206 / 200 := by norm_num
            calc (p₂ : ℝ) ^ 2 = (p₂ : ℝ) * (p₂ : ℝ) := by ring
              _ ≤ ((201 / 200 : ℝ) * (101 / 100 : ℝ) *
                    (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ)) * (p₂ : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
              _ = ((201 / 200 : ℝ) * (101 / 100 : ℝ)) *
                    ((ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k : ℝ) * ((p₁ : ℝ) * (p₂ : ℝ))) / (p₁ : ℝ) := by
                  field_simp [hp1_pos.ne']
              _ ≤ ((201 / 200 : ℝ) * (101 / 100 : ℝ)) * ((203 / 202 : ℝ) * (x : ℝ)) / (p₁ : ℝ) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hVm_r.trans hx2) (by norm_num)) hp1_pos.le
              _ = (((201 / 200 : ℝ) * (101 / 100 : ℝ)) * (203 / 202 : ℝ)) * (x : ℝ) / (p₁ : ℝ) := by ring
              _ ≤ (206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_ub h2Npos.le) hp1_pos.le
          have hp2_rpow : (p₂ : ℝ) ≤ ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            exact Real.le_sqrt_of_sq_le hp2_sq
          exact Nat.le_floor hp2_rpow
        have hp2_mem : p₂ ∈ (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
            (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
              (fun r => Nat.Prime r ∧ p₁ * r = p₁ * p₂ ∧
                r ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hVk_p2, hVk1_p2⟩, hp2, rfl, hp2_ub⟩
        have hsing : 1 / (((p₁ * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ))) =
            1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ))) := by
          push_cast; ring
        let g : ℕ → ℕ → ℝ := fun a q =>
          1 / ((a : ℝ) * (q : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (a * q) : ℕ) : ℝ)))
        have hg_nn : ∀ a q, a * q = p₁ * p₂ → 0 ≤ g a q := fun a q hqm => by
          dsimp only [g]
          have hden_gt : (1 : ℝ) < (p + 2 : ℝ) / ((sOf c * (a * q) : ℕ) : ℝ) := by
            rw [hqm]
            have hr_lt : ChenBridge.chen10_root x < (p + 2) / (sOf c * (p₁ * p₂)) :=
              lt_of_le_of_lt (le_max_left _ _) hcond.2
            have hmul_le : (ChenBridge.chen10_root x + 1) * (sOf c * (p₁ * p₂)) ≤ p + 2 :=
              Nat.mul_le_of_le_div _ _ _ hr_lt
            have h100 : 100 * (sOf c * (p₁ * p₂)) ≤ p + 2 :=
              (Nat.mul_le_mul_right _ (by omega)).trans hmul_le
            have h100r : (100 : ℝ) * ((sOf c * (p₁ * p₂) : ℕ) : ℝ) ≤ (p + 2 : ℝ) := by exact_mod_cast h100
            have hm_pos : (0 : ℝ) < ((sOf c * (p₁ * p₂) : ℕ) : ℝ) := by
              have : 0 < sOf c * (p₁ * p₂) := Nat.mul_pos hs_nat (Nat.mul_pos hp1.pos hp2.pos)
              exact_mod_cast this
            rw [lt_div_iff₀ hm_pos]; linarith
          have hlog_nn : 0 ≤ Real.log ((p + 2 : ℝ) / ((sOf c * (a * q) : ℕ) : ℝ)) :=
            Real.log_nonneg hden_gt.le
          positivity
        have hsum_nonneg : ∀ a ∈ P1,
            0 ≤ ∑ q ∈ (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
                (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
                  (fun r => Nat.Prime r ∧ a * r = p₁ * p₂ ∧
                    r ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (a : ℝ)) ^ (1 / 2 : ℝ)⌋₊), g a q := by
          intro a _
          exact Finset.sum_nonneg fun q hq => hg_nn a q (Finset.mem_filter.mp hq).2.2.1
        rw [hsing]
        change g p₁ p₂ ≤ _
        refine (Finset.single_le_sum (f := g p₁) (fun q hq => hg_nn p₁ q (Finset.mem_filter.mp hq).2.2.1) hp2_mem).trans ?_
        exact Finset.single_le_sum hsum_nonneg hp1_mem
      · norm_num at ha1
    · refine Finset.sum_nonneg fun p₁ hp₁ => Finset.sum_nonneg fun p₂ hp₂ => ?_
      have hp2_f := Finset.mem_filter.mp hp₂
      have hp2_ub : (p₂ : ℝ) ≤ ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) :=
        (by exact_mod_cast hp2_f.2.2.2 : (p₂ : ℝ) ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊).trans
          (Nat.floor_le (by positivity))
      have hlog_sub_pos := (hlog_box_ge p₁ hp₁ p₂ hp2_f.2.1 hp2_ub).2.1
      have hlog_nn : 0 ≤ Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ)) := by linarith
      positivity
  -- Sum over `k` and `m`, collapse `k` via pairwise disjointness of `Ioc (V k) (V (k + 1))`
  have hw_le_double : w_M3_sm N c p ≤ ∑ p₁ ∈ P1, ∑ p₂ ∈ P2_all p₁,
      1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ))) := by
    rw [w_M3_sm]
    have h1 : ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K x), ∑ m ∈ Finset.Ioc 0 x,
          (if ChenBridge.chen10_e3_a x k m = 1 ∧ M3_p3_lo N k < (p + 2) / (sOf c * m) then
            1 / ((m : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ))) else 0) ≤
        ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K x), ∑ m ∈ Finset.Ioc 0 x,
          ∑ p₁ ∈ P1, ∑ p₂ ∈ (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
              (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
                (fun p₂ => Nat.Prime p₂ ∧ p₁ * p₂ = m ∧
                  p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊),
            (1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ)))) :=
      Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => hterm_le k hk m hm
    have hswap : (∑ k ∈ Finset.range (ChenBridge.chen10_e3_K x), ∑ m ∈ Finset.Ioc 0 x,
          ∑ p₁ ∈ P1, ∑ p₂ ∈ (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
              (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
                (fun p₂ => Nat.Prime p₂ ∧ p₁ * p₂ = m ∧
                  p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊),
            (1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ))))) =
        ∑ p₁ ∈ P1, ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K x),
          ∑ p₂ ∈ (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
              (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
                (fun p₂ => Nat.Prime p₂ ∧ p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊),
            (if p₁ * p₂ ∈ Finset.Ioc 0 x then
              1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ)))
            else 0) := by
      rw [Finset.sum_comm]
      calc ∑ m ∈ Finset.Ioc 0 x, ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K x), _
          = ∑ m ∈ Finset.Ioc 0 x, ∑ p₁ ∈ P1, ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K x), _ := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = ∑ p₁ ∈ P1, ∑ m ∈ Finset.Ioc 0 x, ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K x), _ := Finset.sum_comm
        _ = ∑ p₁ ∈ P1, ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K x), ∑ m ∈ Finset.Ioc 0 x, _ := by
              refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun k _ => ?_
              have hrew : ∀ m ∈ Finset.Ioc 0 x,
                  (∑ p₂ ∈ (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
                      (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
                        (fun p₂ => Nat.Prime p₂ ∧ p₁ * p₂ = m ∧
                          p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊),
                    (1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ))))) =
                  ∑ p₂ ∈ (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
                      (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
                        (fun p₂ => Nat.Prime p₂ ∧ p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊),
                    if p₁ * p₂ = m then
                      1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ)))
                    else 0 := by
                intro m _
                rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext p₂; simp only [Finset.mem_filter]; tauto) fun _ _ => rfl
              rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
              refine Finset.sum_congr rfl fun p₂ _ => ?_
              simp only [eq_comm, Finset.sum_ite_eq', Finset.mem_Ioc]
    refine (h1.trans_eq hswap).trans ?_
    refine Finset.sum_le_sum fun p₁ hp₁ => ?_
    let Fk : ℕ → Finset ℕ := fun k =>
      (Finset.Ioc (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k)
        (ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) (k + 1))).filter
          (fun p₂ => Nat.Prime p₂ ∧ p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊)
    have hdisj : Set.PairwiseDisjoint (Finset.range (ChenBridge.chen10_e3_K x) : Set ℕ) Fk := by
      intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have hm1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1
      have hm2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1
      have hV_mono : ∀ a b : ℕ, a ≤ b →
          ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) a ≤ ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) b := by
        intro a b hab
        exact Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (Nat.cast_nonneg _))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hV_mono (k₁ + 1) k₂ (by omega); omega
      · have := hV_mono (k₂ + 1) k₁ (by omega); omega
    have hsub_u : (Finset.range (ChenBridge.chen10_e3_K x)).biUnion Fk ⊆ P2_all p₁ := by
      intro q hq
      obtain ⟨k, _, hqk⟩ := Finset.mem_biUnion.mp hq
      have hqk' := Finset.mem_filter.mp hqk
      have hm := Finset.mem_Ioc.mp hqk'.1
      have hV0 : ChenBridge.chen10_root x ≤ ChenBridge.chen10_e3_V (ChenBridge.chen10_root x) k := by
        dsimp [ChenBridge.chen10_e3_V]
        exact Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqk'.2.2⟩, hqk'.2.1⟩
    have hterm_nn : ∀ q ∈ P2_all p₁,
        0 ≤ 1 / ((p₁ : ℝ) * (q : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * q) : ℕ) : ℝ))) := fun q hq => by
      have hq' := Finset.mem_filter.mp hq
      have hq_ub : (q : ℝ) ≤ ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) :=
        (by exact_mod_cast (Finset.mem_Ioc.mp hq'.1).2 :
          (q : ℝ) ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊).trans (Nat.floor_le (by positivity))
      have hl := (hlog_box_ge p₁ hp₁ q hq'.2 hq_ub).2.1
      have hl_nn : 0 ≤ Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * q) : ℕ) : ℝ)) := by linarith
      positivity
    rw [← Finset.sum_biUnion hdisj]
    calc ∑ q ∈ (Finset.range (ChenBridge.chen10_e3_K x)).biUnion Fk,
          (if p₁ * q ∈ Finset.Ioc 0 x then
            1 / ((p₁ : ℝ) * (q : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * q) : ℕ) : ℝ)))
          else 0)
        ≤ ∑ q ∈ (Finset.range (ChenBridge.chen10_e3_K x)).biUnion Fk,
            (1 / ((p₁ : ℝ) * (q : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * q) : ℕ) : ℝ)))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          split_ifs
          · exact le_rfl
          · exact hterm_nn q (hsub_u hq)
      _ ≤ ∑ q ∈ P2_all p₁,
            1 / ((p₁ : ℝ) * (q : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * q) : ℕ) : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun q hq _ => hterm_nn q hq)
  -- Replace `log ((p+2)/(sOf c * p₁ * p₂))` by `log (x / (p₁ * p₂))`, split `P2_all = P2_main ∪ P2_extra`
  let Δ : ℝ := 10 * Real.log (Real.log (x : ℝ)) + 4
  have hΔ_nn : 0 ≤ Δ := by
    have : 1 ≤ Real.log (x : ℝ) := by linarith
    have : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg this
    dsimp [Δ]; linarith
  have hpt_replace : ∀ p₁ ∈ P1, ∀ p₂ ∈ P2_all p₁,
      1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ))) ≤
        1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)))) +
          (16 * Δ / (Real.log (x : ℝ)) ^ 2) * (1 / ((p₁ : ℝ) * (p₂ : ℝ))) := by
    intro p₁ hp₁ p₂ hp₂
    have hp1_pr := (Finset.mem_filter.mp hp₁).2
    have hp2_f := Finset.mem_filter.mp hp₂
    have hp2_ub : (p₂ : ℝ) ≤ ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) :=
      (by exact_mod_cast (Finset.mem_Ioc.mp hp2_f.1).2 :
        (p₂ : ℝ) ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊).trans (Nat.floor_le (by positivity))
    have hbox := hlog_box_ge p₁ hp₁ p₂ hp2_f.2 hp2_ub
    set A : ℝ := Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ))
    set B : ℝ := Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)))
    have hB_eq : B = Real.log ((x : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) := by dsimp [B]; push_cast; rfl
    have hA_lb : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ A := hbox.2.1
    have hB_lb : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ B := hB_eq ▸ hbox.2.2
    have hA_pos : 0 < A := by linarith
    have hB_pos : 0 < B := by linarith
    have hdiff : B - A ≤ Δ := by
      have hm_pos : 0 < sOf c * (p₁ * p₂) := Nat.mul_pos (by exact_mod_cast hs_pos) (Nat.mul_pos hp1_pr.pos hp2_f.2.pos)
      have hA_rew : A = Real.log ((p + 2 : ℝ) / (sOf c : ℝ)) - Real.log ((p₁ * p₂ : ℕ) : ℝ) := by
        dsimp [A]; rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr hm_pos.ne')]
        rw [Real.log_div (by positivity) hs_pos.ne']
        push_cast
        rw [Real.log_mul hs_pos.ne' (mul_ne_zero (Nat.cast_ne_zero.mpr hp1_pr.pos.ne')
          (Nat.cast_ne_zero.mpr hp2_f.2.pos.ne'))]
        ring
      have hB_rew : B = Real.log (x : ℝ) - Real.log ((p₁ * p₂ : ℕ) : ℝ) := by
        rw [hB_eq, Real.log_div h2Npos.ne' (Nat.cast_ne_zero.mpr (Nat.mul_pos hp1_pr.pos hp2_f.2.pos).ne')]
      rw [hB_rew, hA_rew]; linarith [hlog_p2_gap]
    have hinv_diff : 1 / A - 1 / B ≤ 16 * Δ / (Real.log (x : ℝ)) ^ 2 := by
      have heq : 1 / A - 1 / B = (B - A) / (A * B) := by field_simp [hA_pos.ne', hB_pos.ne']
      rw [heq]
      by_cases hba : 0 ≤ B - A
      · have hAB_lb : (1 / 16 : ℝ) * (Real.log (x : ℝ)) ^ 2 ≤ A * B := by
          nlinarith
        calc (B - A) / (A * B)
            ≤ Δ / (A * B) := div_le_div_of_nonneg_right hdiff (mul_pos hA_pos hB_pos).le
          _ ≤ Δ / ((1 / 16 : ℝ) * (Real.log (x : ℝ)) ^ 2) :=
              div_le_div_of_nonneg_left hΔ_nn (by positivity) hAB_lb
          _ = 16 * Δ / (Real.log (x : ℝ)) ^ 2 := by ring
      · have hneg : (B - A) / (A * B) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hA_pos hB_pos).le
        exact hneg.trans (by positivity)
    have hinv_le : 1 / A ≤ 1 / B + 16 * Δ / (Real.log (x : ℝ)) ^ 2 := by linarith
    have hp12_nn : 0 ≤ 1 / ((p₁ : ℝ) * (p₂ : ℝ)) := by positivity
    calc 1 / ((p₁ : ℝ) * (p₂ : ℝ) * A)
        = (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (1 / A) := by ring
      _ ≤ (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (1 / B + 16 * Δ / (Real.log (x : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le hp12_nn
      _ = 1 / ((p₁ : ℝ) * (p₂ : ℝ) * B) + (16 * Δ / (Real.log (x : ℝ)) ^ 2) * (1 / ((p₁ : ℝ) * (p₂ : ℝ))) := by ring
  have hsum_P1 : ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) ≤ 4 := by
    have hz5 : 5 ≤ Taske724d7d203de1af512de02c5_z x := by
      exact_mod_cast (by linarith : (5 : ℝ) ≤ (Taske724d7d203de1af512de02c5_z x : ℝ))
    have hsub : P1 ⊆ (Finset.Ioc (Taske724d7d203de1af512de02c5_z x - 1) (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime := by
      intro p₁ hp₁
      have hm := Finset.mem_filter.mp hp₁
      have hi := Finset.mem_Icc.mp hm.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hi.2⟩, hm.2⟩
    have hle : ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) ≤
        ∑ p₁ ∈ (Finset.Ioc (Taske724d7d203de1af512de02c5_z x - 1) (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime,
          (1 : ℝ) / (p₁ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hz1_ge : 2 ≤ Taske724d7d203de1af512de02c5_z x - 1 := by omega
    have hzr1 : Taske724d7d203de1af512de02c5_z x - 1 ≤ Taske724d7d203de1af512de02c5_root x := by omega
    have hp := hPm (Taske724d7d203de1af512de02c5_z x - 1) (Taske724d7d203de1af512de02c5_root x) hz1_ge hzr1
    have hz1_log : (1 / 9 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) := by
      have hcast : ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) = (Taske724d7d203de1af512de02c5_z x : ℝ) - 1 := by
        rw [Nat.cast_sub (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Taske724d7d203de1af512de02c5_z x : ℝ)))]; simp
      rw [hcast]; exact hzlog
    have hr_log : Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) ≤ (1 / 3 : ℝ) * Real.log (x : ℝ) := by
      have h1 : 0 < Taske724d7d203de1af512de02c5_root x := by
        exact_mod_cast (by linarith : (0 : ℝ) < (Taske724d7d203de1af512de02c5_root x : ℝ))
      have h2 := Real.log_le_log (by exact_mod_cast h1) hrootle
      rwa [Real.log_rpow h2Npos] at h2
    have hrat : Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) /
        Real.log ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) ≤ 3 := by
      have hzp : 0 < Real.log ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) := by linarith
      rw [div_le_iff₀ hzp]; linarith
    have hlog3 : Real.log (Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) /
        Real.log ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ)) ≤ 2 := by
      have hzp : 0 < Real.log ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) := by linarith
      have hrp : 0 < Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) := by linarith
      exact (Real.log_le_log (div_pos hrp hzp) hrat).trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
    have hcr_div : C_r / Real.log ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) ≤ 1 := by
      have hzp : 0 < Real.log ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) := by linarith
      rw [div_le_iff₀ hzp]; linarith
    exact hle.trans (hp.trans (by linarith))
  have hsum_P2_all : ∀ p₁ ∈ P1, ∑ p₂ ∈ P2_all p₁, (1 : ℝ) / (p₂ : ℝ) ≤ 3 := by
    intro p₁ hp₁
    let b := max (Taske724d7d203de1af512de02c5_root x) ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊
    have hsub : P2_all p₁ ⊆ (Finset.Ioc (Taske724d7d203de1af512de02c5_root x) b).filter Nat.Prime := by
      intro q hq
      have hm := Finset.mem_filter.mp hq
      have hi := Finset.mem_Ioc.mp hm.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, hi.2.trans (le_max_right _ _)⟩, hm.2⟩
    have hle : ∑ p₂ ∈ P2_all p₁, (1 : ℝ) / (p₂ : ℝ) ≤
        ∑ p₂ ∈ (Finset.Ioc (Taske724d7d203de1af512de02c5_root x) b).filter Nat.Prime, (1 : ℝ) / (p₂ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hrt2 : 2 ≤ Taske724d7d203de1af512de02c5_root x := by
      exact_mod_cast (by linarith : (2 : ℝ) ≤ (Taske724d7d203de1af512de02c5_root x : ℝ))
    have hp := hPm (Taske724d7d203de1af512de02c5_root x) b hrt2 (le_max_left _ _)
    have hb_le : (b : ℝ) ≤ 2 * (x : ℝ) := by
      have h1 : (Taske724d7d203de1af512de02c5_root x : ℝ) ≤ 2 * (x : ℝ) :=
        calc (Taske724d7d203de1af512de02c5_root x : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := hrootle
          _ ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
          _ = (x : ℝ) := Real.rpow_one _
          _ ≤ 2 * (x : ℝ) := by linarith
      have h2 : (⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊ : ℝ) ≤ 2 * (x : ℝ) := by
        refine (Nat.floor_le (by positivity)).trans ?_
        have hsq : ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (x : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hp1_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hp₁).2.one_lt.le
          have hdiv : (206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ) ≤ 2 * (x : ℝ) :=
            (div_le_self (by positivity) hp1_ge1).trans (by linarith)
          nlinarith
        exact hsq
      rw [show (b : ℝ) = max (Taske724d7d203de1af512de02c5_root x : ℝ)
          (⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊ : ℝ) by dsimp [b]; push_cast; rfl]
      exact max_le h1 h2
    have hlogb : Real.log (b : ℝ) ≤ (5 / 4 : ℝ) * Real.log (x : ℝ) := by
      have hb_pos : 0 < b := by omega
      have h1 := Real.log_le_log (by exact_mod_cast hb_pos) hb_le
      rw [Real.log_mul two_ne_zero h2Npos.ne'] at h1
      have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hrat : Real.log (b : ℝ) / Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) ≤ 5 := by
      have hrp : 0 < Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) := by linarith
      rw [div_le_iff₀ hrp]; linarith
    have hlog5 : Real.log (Real.log (b : ℝ) / Real.log (Taske724d7d203de1af512de02c5_root x : ℝ)) ≤ 2 := by
      have hrp : 0 < Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) := by linarith
      have hbp : 0 < Real.log (b : ℝ) := by
        have hrb : Taske724d7d203de1af512de02c5_root x ≤ b := le_max_left _ _
        have hlb := Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hrt2)) (Nat.cast_le.mpr hrb)
        linarith
      have hle5 := Real.log_le_log (div_pos hbp hrp) hrat
      have h5s : Real.log (5 : ℝ) = Real.log (5 / 4 : ℝ) + 2 * Real.log 2 := by
        rw [show (5 : ℝ) = (5 / 4 : ℝ) * 2 ^ (2 : ℕ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
      have hl54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith [Real.log_two_lt_d9]
    have hcr_div : C_r / Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) ≤ 1 := by
      have hrp : 0 < Real.log (Taske724d7d203de1af512de02c5_root x : ℝ) := by linarith
      rw [div_le_iff₀ hrp]; linarith
    exact hle.trans (hp.trans (by linarith))
  have hsum_P2_extra : ∀ p₁ ∈ P1, ∑ p₂ ∈ P2_extra p₁, (1 : ℝ) / (p₂ : ℝ) ≤
      4 * (C_r + 1) / Real.log (x : ℝ) := by
    intro p₁ hp₁
    let a := ⌊((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊
    let b := ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊
    have hp1_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
    have hp1_pr := (Finset.mem_filter.mp hp₁).2
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
    have ha_ge_root : Taske724d7d203de1af512de02c5_root x ≤ a := by
      have h1 : (x : ℝ) ^ (2 / 3 : ℝ) ≤ (x : ℝ) / (p₁ : ℝ) := by
        have hp1_r : (p₁ : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := (Nat.cast_le.mpr hp1_le).trans hrootle
        rw [le_div_iff₀ hp1_pos]
        calc (x : ℝ) ^ (2 / 3 : ℝ) * (p₁ : ℝ)
            ≤ (x : ℝ) ^ (2 / 3 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) := by gcongr
          _ = (x : ℝ) := by rw [← Real.rpow_add h2Npos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
      have h2 : (x : ℝ) ^ (1 / 3 : ℝ) ≤ ((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) := by
        have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul h2Npos.le] at h3
        norm_num at h3; exact h3
      exact Nat.le_floor (hrootle.trans h2)
    have ha_le_b : a ≤ b := Nat.floor_mono (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left h2Npos.le (by norm_num : (1 : ℝ) ≤ 206 / 200)) hp1_pos.le) (by norm_num))
    have ha2 : 2 ≤ a := by
      have : (2 : ℝ) ≤ (Taske724d7d203de1af512de02c5_root x : ℝ) := by linarith
      exact le_trans (by exact_mod_cast this) ha_ge_root
    have hlog_a_ge : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (a : ℝ) :=
      hrootlog.trans (Real.log_le_log (by exact_mod_cast (by linarith : (0 : ℝ) < (Taske724d7d203de1af512de02c5_root x : ℝ))) (by exact_mod_cast ha_ge_root))
    have hlog_a_pos : 0 < Real.log (a : ℝ) := by linarith
    have hb_le_2a : (b : ℝ) ≤ 2 * (a : ℝ) := by
      have ha_ge_10 : (10 : ℝ) ≤ (a : ℝ) := by
        have hl10 : Real.log (10 : ℝ) ≤ Real.log (a : ℝ) := by
          have : Real.log (10 : ℝ) ≤ 10 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
          linarith
        exact le_of_not_gt fun hlt => by
          have : Real.log (a : ℝ) < Real.log (10 : ℝ) :=
            Real.log_lt_log (by exact_mod_cast (by omega : 0 < a)) hlt
          linarith
      have hfl := Nat.lt_floor_add_one (((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ))
      change ((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) < (a : ℝ) + 1 at hfl
      have hsq_fac : ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) ≤
          (11 / 10 : ℝ) * ((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : (206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ) = (206 / 200 : ℝ) * ((x : ℝ) / (p₁ : ℝ)) := by ring
        rw [this]; nlinarith [div_nonneg h2Npos.le hp1_pos.le]
      calc (b : ℝ) ≤ ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (11 / 10 : ℝ) * ((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) := hsq_fac
        _ ≤ (11 / 10 : ℝ) * ((a : ℝ) + 1) := by linarith
        _ ≤ 2 * (a : ℝ) := by linarith
    have hpm_eb := hPm a b ha2 ha_le_b
    have hlog_rat : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤ 1 / Real.log (a : ℝ) := by
      have hlog_b_pos : 0 < Real.log (b : ℝ) := by
        have := Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) ha2)) (Nat.cast_le.mpr ha_le_b)
        linarith
      have hlog_b_le : Real.log (b : ℝ) ≤ Real.log (a : ℝ) + Real.log 2 := by
        have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_le_2a
        rwa [Real.log_mul two_ne_zero (by exact_mod_cast (by omega : a ≠ 0)), add_comm] at h1
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlog_b_pos hlog_a_pos)
      have h2 : Real.log (b : ℝ) / Real.log (a : ℝ) - 1 = (Real.log (b : ℝ) - Real.log (a : ℝ)) / Real.log (a : ℝ) := by
        field_simp [hlog_a_pos.ne']
      have h3 : Real.log (b : ℝ) - Real.log (a : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
      exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 hlog_a_pos.le)
    calc ∑ p₂ ∈ P2_extra p₁, (1 : ℝ) / (p₂ : ℝ)
        ≤ Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + C_r / Real.log (a : ℝ) := hpm_eb
      _ ≤ (C_r + 1) / Real.log (a : ℝ) := by rw [add_div]; linarith
      _ ≤ (C_r + 1) / ((1 / 4 : ℝ) * Real.log (x : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_a_ge
      _ = 4 * (C_r + 1) / Real.log (x : ℝ) := by ring
  have hinner_extra : ∀ p₁ ∈ P1,
      (∑ p₂ ∈ P2_extra p₁, 1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))))) ≤
        (16 * (C_r + 1) / (Real.log (x : ℝ)) ^ 2) * (1 / (p₁ : ℝ)) := by
    intro p₁ hp₁
    have hp1_pr := (Finset.mem_filter.mp hp₁).2
    have hpt : ∀ p₂ ∈ P2_extra p₁,
        1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)))) ≤
          (4 / Real.log (x : ℝ)) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) := by
      intro p₂ hp₂
      have hp2_f := Finset.mem_filter.mp hp₂
      have hp2_ub : (p₂ : ℝ) ≤ ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) :=
        (by exact_mod_cast (Finset.mem_Ioc.mp hp2_f.1).2 :
          (p₂ : ℝ) ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊).trans (Nat.floor_le (by positivity))
      have hbx := (hlog_box_ge p₁ hp₁ p₂ hp2_f.2 hp2_ub).2.2
      have hbx' : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))) := by
        convert hbx using 2; push_cast; rfl
      have hlog_inv : 1 / Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))) ≤ 4 / Real.log (x : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hlogx_pos]; nlinarith
      calc 1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))))
          = (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (1 / Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)))) := by ring
        _ ≤ (1 / ((p₁ : ℝ) * (p₂ : ℝ))) * (4 / Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_inv (by positivity)
        _ = (4 / Real.log (x : ℝ)) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) := by ring
    calc ∑ p₂ ∈ P2_extra p₁, 1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))))
        ≤ ∑ p₂ ∈ P2_extra p₁, (4 / Real.log (x : ℝ)) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = (4 / Real.log (x : ℝ)) * (1 / (p₁ : ℝ)) * ∑ p₂ ∈ P2_extra p₁, (1 / (p₂ : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 / Real.log (x : ℝ)) * (1 / (p₁ : ℝ)) * (4 * (C_r + 1) / Real.log (x : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_P2_extra p₁ hp₁) (by positivity)
      _ = (16 * (C_r + 1) / (Real.log (x : ℝ)) ^ 2) * (1 / (p₁ : ℝ)) := by ring
  have hmain_split : w_M3_sm N c p ≤
      (∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) *
        ∑ p₂ ∈ P2_main p₁, 1 / ((p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))))) +
      (16 * (C_r + 1) / (Real.log (x : ℝ)) ^ 2) * (∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ)) +
      (16 * Δ / (Real.log (x : ℝ)) ^ 2) *
        (∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) * ∑ p₂ ∈ P2_all p₁, (1 : ℝ) / (p₂ : ℝ)) := by
    refine hw_le_double.trans ?_
    calc ∑ p₁ ∈ P1, ∑ p₂ ∈ P2_all p₁, 1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (p₁ * p₂) : ℕ) : ℝ)))
        ≤ ∑ p₁ ∈ P1, ∑ p₂ ∈ P2_all p₁,
            (1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)))) +
              (16 * Δ / (Real.log (x : ℝ)) ^ 2) * (1 / ((p₁ : ℝ) * (p₂ : ℝ)))) :=
          Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun p₂ hp₂ => hpt_replace p₁ hp₁ p₂ hp₂
      _ = (∑ p₁ ∈ P1, ∑ p₂ ∈ P2_all p₁, 1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))))) +
            (16 * Δ / (Real.log (x : ℝ)) ^ 2) *
              (∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) * ∑ p₂ ∈ P2_all p₁, (1 : ℝ) / (p₂ : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p₁ _ => ?_
          refine Finset.sum_congr rfl fun p₂ _ => by ring
      _ ≤ (∑ p₁ ∈ P1, ((1 / (p₁ : ℝ)) *
              ∑ p₂ ∈ P2_main p₁, 1 / ((p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)))) +
            (16 * (C_r + 1) / (Real.log (x : ℝ)) ^ 2) * (1 / (p₁ : ℝ)))) +
            (16 * Δ / (Real.log (x : ℝ)) ^ 2) *
              (∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) * ∑ p₂ ∈ P2_all p₁, (1 : ℝ) / (p₂ : ℝ)) := by
          gcongr with p₁ hp₁
          have hsub_u : P2_all p₁ ⊆ P2_main p₁ ∪ P2_extra p₁ := fun p₂ hp₂ => by
            have hm := Finset.mem_filter.mp hp₂
            have hi := Finset.mem_Ioc.mp hm.1
            rcases le_or_gt p₂ ⌊((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊ with hle | hgt
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi.1, hle⟩, hm.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hi.2⟩, hm.2⟩)
          have hdisj : Disjoint (P2_main p₁) (P2_extra p₁) := by
            rw [Finset.disjoint_left]
            intro q h1 h2
            have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
            have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
            omega
          have hnn : ∀ p₂ ∈ P2_main p₁ ∪ P2_extra p₁,
              0 ≤ 1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)))) := fun p₂ hp₂ => by
            have hmem : Nat.Prime p₂ ∧ p₂ ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊ := by
              rcases Finset.mem_union.mp hp₂ with h1 | h2
              · have hf := Finset.mem_filter.mp h1
                have hi := Finset.mem_Ioc.mp hf.1
                have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp₁).2.pos
                have hfl : ⌊((x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊ ≤
                    ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊ :=
                  Nat.floor_mono (Real.rpow_le_rpow (by positivity)
                    (div_le_div_of_nonneg_right (le_mul_of_one_le_left h2Npos.le (by norm_num : (1 : ℝ) ≤ 206 / 200)) hp1_pos.le)
                    (by norm_num))
                exact ⟨hf.2, hi.2.trans hfl⟩
              · have hf := Finset.mem_filter.mp h2
                exact ⟨hf.2, (Finset.mem_Ioc.mp hf.1).2⟩
            have hp2_ub : (p₂ : ℝ) ≤ ((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ) :=
              (by exact_mod_cast hmem.2 :
                (p₂ : ℝ) ≤ ⌊((206 / 200 : ℝ) * (x : ℝ) / (p₁ : ℝ)) ^ (1 / 2 : ℝ)⌋₊).trans (Nat.floor_le (by positivity))
            have hbx := (hlog_box_ge p₁ hp₁ p₂ hmem.1 hp2_ub).2.2
            have hbx' : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))) := by
              convert hbx using 2; push_cast; rfl
            have : 0 ≤ Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))) := by linarith
            positivity
          have hs_u := (Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun q hq _ => hnn q hq)).trans_eq
            (Finset.sum_union hdisj)
          have hfac_main : (∑ p₂ ∈ P2_main p₁, 1 / ((p₁ : ℝ) * (p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))))) =
              (1 / (p₁ : ℝ)) * ∑ p₂ ∈ P2_main p₁, 1 / ((p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
          rw [← hfac_main]
          exact hs_u.trans (by gcongr; exact hinner_extra p₁ hp₁)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmain_inner : (∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) *
        ∑ p₂ ∈ P2_main p₁, 1 / ((p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))))) ≤
      Taske724d7d203de1af512de02c5_C / Real.log (x : ℝ) +
        ((54 * c_m + 10) + 4 * (36 * c_m + 6)) / (Real.log (x : ℝ)) ^ 2 := by
    have hstep : (∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) *
          ∑ p₂ ∈ P2_main p₁, 1 / ((p₂ : ℝ) * Real.log ((x : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))))) ≤
        ∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) *
          ((1 / (Real.log (x : ℝ) - Real.log (p₁ : ℝ))) *
              Real.log ((Real.log (x : ℝ) - Real.log (p₁ : ℝ) - Real.log (x : ℝ) / 3) /
                (Real.log (x : ℝ) / 3)) +
            (36 * c_m + 6) / (Real.log (x : ℝ)) ^ 2) := by
      refine Finset.sum_le_sum fun p₁ hp₁ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1
      exact hx_in p₁ hi.1 hi.2
    have hsep : (∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) *
          ((1 / (Real.log (x : ℝ) - Real.log (p₁ : ℝ))) *
              Real.log ((Real.log (x : ℝ) - Real.log (p₁ : ℝ) - Real.log (x : ℝ) / 3) /
                (Real.log (x : ℝ) / 3)) +
            (36 * c_m + 6) / (Real.log (x : ℝ)) ^ 2)) =
        (∑ p₁ ∈ P1, ((1 / (Real.log (x : ℝ) - Real.log (p₁ : ℝ))) *
              Real.log ((Real.log (x : ℝ) - Real.log (p₁ : ℝ) - Real.log (x : ℝ) / 3) /
                (Real.log (x : ℝ) / 3))) / (p₁ : ℝ)) +
          ((36 * c_m + 6) / (Real.log (x : ℝ)) ^ 2) * ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun p₁ _ => by ring
    rw [hsep] at hstep
    have hcm_nn : 0 ≤ 36 * c_m + 6 := by linarith [hc_m_pos]
    have h2 : ((36 * c_m + 6) / (Real.log (x : ℝ)) ^ 2) * ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) ≤
        ((36 * c_m + 6) / (Real.log (x : ℝ)) ^ 2) * 4 := by gcongr
    have hdiv_add : ((54 * c_m + 10) + 4 * (36 * c_m + 6)) / (Real.log (x : ℝ)) ^ 2 =
        (54 * c_m + 10) / (Real.log (x : ℝ)) ^ 2 + ((36 * c_m + 6) / (Real.log (x : ℝ)) ^ 2) * 4 := by ring
    linarith [hx_out]
  have hdouble_recip : ∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) * ∑ p₂ ∈ P2_all p₁, (1 : ℝ) / (p₂ : ℝ) ≤ 12 := by
    calc ∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) * ∑ p₂ ∈ P2_all p₁, (1 : ℝ) / (p₂ : ℝ)
        ≤ ∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) * 3 := Finset.sum_le_sum fun p₁ hp₁ =>
          mul_le_mul_of_nonneg_left (hsum_P2_all p₁ hp₁) (by positivity)
      _ = 3 * ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 3 * 4 := by gcongr
      _ = 12 := by norm_num
  have hll_tiny : 192 * Δ / Real.log (x : ℝ) ≤ 1 / 100000 := by
    have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogx_pos (1 / 2 : ℝ))
    rw [Real.log_rpow hlogx_pos] at hsub
    have hr : Real.log (Real.log (x : ℝ)) ≤ 2 * (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) := by linarith
    have hsq_ge : (10 : ℝ) ^ 10 ≤ Real.sqrt (Real.log (x : ℝ)) :=
      Real.le_sqrt_of_sq_le (by linarith [hlogx_20])
    rw [← Real.sqrt_eq_rpow] at hr
    have hnum : 192 * Δ ≤ 4000 * Real.sqrt (Real.log (x : ℝ)) := by
      dsimp [Δ]; nlinarith
    have hsq : Real.log (x : ℝ) = Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) :=
      (Real.mul_self_sqrt hlogx_pos.le).symm
    rw [div_le_iff₀ hlogx_pos]
    calc 192 * Δ ≤ 4000 * Real.sqrt (Real.log (x : ℝ)) := hnum
      _ = ((1 / 100000 : ℝ) * (4 * (10 : ℝ) ^ 8)) * Real.sqrt (Real.log (x : ℝ)) := by norm_num
      _ ≤ ((1 / 100000 : ℝ) * Real.sqrt (Real.log (x : ℝ))) * Real.sqrt (Real.log (x : ℝ)) := by
          gcongr; linarith [hsq_ge]
      _ = (1 / 100000 : ℝ) * (Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ))) := by ring
      _ = (1 / 100000 : ℝ) * Real.log (x : ℝ) := by rw [← hsq]
  have hrest_tiny : ((54 * c_m + 10) + 4 * (36 * c_m + 6) + 4 * (16 * (C_r + 1))) / Real.log (x : ℝ) ≤ 1 / 20000 := by
    have hnum_le : (54 * c_m + 10) + 4 * (36 * c_m + 6) + 4 * (16 * (C_r + 1)) ≤
        500 * (c_m + C_r + 1000) := by linarith [hc_m_pos, hCr_pos]
    have hlog_sub : 500 * (c_m + C_r + 1000) ≤ (1 / 20000 : ℝ) * Real.log (x : ℝ) := by
      linarith [hlogx_ge]
    rw [div_le_iff₀ hlogx_pos]; exact hnum_le.trans hlog_sub
  have hmul_log : Real.log (x : ℝ) * w_M3_sm N c p ≤
      Taske724d7d203de1af512de02c5_C +
        (((54 * c_m + 10) + 4 * (36 * c_m + 6) + 4 * (16 * (C_r + 1))) / Real.log (x : ℝ) +
          192 * Δ / Real.log (x : ℝ)) := by
    have hc1 : 16 * (C_r + 1) / (Real.log (x : ℝ)) ^ 2 * ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) ≤
        16 * (C_r + 1) / (Real.log (x : ℝ)) ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left hsum_P1 (div_nonneg (by linarith [hCr_pos]) (sq_nonneg _))
    have hc2 : 16 * Δ / (Real.log (x : ℝ)) ^ 2 *
          (∑ p₁ ∈ P1, (1 / (p₁ : ℝ)) * ∑ p₂ ∈ P2_all p₁, (1 : ℝ) / (p₂ : ℝ)) ≤
        16 * Δ / (Real.log (x : ℝ)) ^ 2 * 12 :=
      mul_le_mul_of_nonneg_left hdouble_recip (div_nonneg (mul_nonneg (by norm_num) hΔ_nn) (sq_nonneg _))
    have hcomb : w_M3_sm N c p ≤
        Taske724d7d203de1af512de02c5_C / Real.log (x : ℝ) +
          ((54 * c_m + 10) + 4 * (36 * c_m + 6)) / (Real.log (x : ℝ)) ^ 2 +
          16 * (C_r + 1) / (Real.log (x : ℝ)) ^ 2 * 4 +
          16 * Δ / (Real.log (x : ℝ)) ^ 2 * 12 := by
      linarith only [hmain_split, hmain_inner, hc1, hc2]
    have h1 := mul_le_mul_of_nonneg_left hcomb hlogx_pos.le
    refine h1.trans_eq ?_
    field_simp [hlogx_pos.ne']
    ring
  have hC_ub : Taske724d7d203de1af512de02c5_C ≤ 3631 / 10000 := Taske724d7d203de1af512de02c5_chen_numeric.2.1
  rw [← hx_cast]
  change Real.log (x : ℝ) * w_M3_sm N c p ≤ 3632 / 10000
  linarith only [hmul_log, hC_ub, hrest_tiny, hll_tiny]

private lemma prod_one_sub_sq_totient_ge_tight (a b : ℕ) (ha : 1000000 ≤ a) :
    (1 - 1 / 500000 : ℝ) ≤ ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  have heul := euler_product_lower_tight ((Finset.Ico a b).filter Nat.Prime)
    (fun p => (1 : ℝ) / ((p : ℝ) - 1) ^ 2) (fun p hp => by
      have hp_ge : (1000000 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans ha (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hden_pos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; nlinarith)
  have hsum_sq : ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 / 900000 := by
    have hsub : (Finset.Ico a b).filter Nat.Prime ⊆ Finset.Ioc 999999 (max 999999 b) := fun p hp => by
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨by omega, le_trans hi.2.le (le_max_right _ _)⟩
    have h1 : (∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
        ∑ k ∈ Finset.Ioc 999999 (max 999999 b), (1 : ℝ) / ((k : ℝ) - 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have htel : ∀ M : ℕ, 999999 ≤ M →
        ∑ k ∈ Finset.Ioc 999999 M, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 999998 := by
      intro M hM
      have hstrong : ∀ m : ℕ, 999999 ≤ m →
          ∑ k ∈ Finset.Ioc 999999 m, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / 999998 - 1 / ((m : ℝ) - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp only [Finset.Ioc_self, Finset.sum_empty]; norm_num
        | succ r hr ihr =>
          rw [Finset.sum_Ioc_succ_top (by omega : 999999 ≤ r)]
          have hr_r : (999999 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) - 1) ^ 2 ≤
              1 / ((r : ℝ) - 1) - 1 / (((r + 1 : ℕ) : ℝ) - 1) := by
            push_cast
            have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
            have hsub_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
            have h_eq : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) := by
              field_simp [hr_pos.ne', hsub_pos.ne']; ring
            have hmul_le : (r : ℝ) * ((r : ℝ) - 1) ≤ (r : ℝ) ^ 2 := by
              calc (r : ℝ) * ((r : ℝ) - 1) ≤ (r : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
                _ = (r : ℝ) ^ 2 := (sq _).symm
            have hle_sq : (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
              rw [h_eq]; exact div_le_div_of_nonneg_left zero_le_one (mul_pos hr_pos hsub_pos) hmul_le
            have hr1 : (r : ℝ) + 1 - 1 = (r : ℝ) := by ring
            rw [hr1]
            linarith [hle_sq]
          linarith
      have hnn : 0 ≤ (1 : ℝ) / ((M : ℝ) - 1) := by
        have : (999999 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        exact div_nonneg zero_le_one (by linarith)
      linarith [hstrong M hM]
    exact h1.trans ((htel (max 999999 b) (le_max_left _ _)).trans (by norm_num))
  have h1 := heul (1 / 900000 : ℝ) hsum_sq
  have h2 : (1 : ℝ) - (10001 / 10000 : ℝ) * (1 / 900000 : ℝ) ≤
      Real.exp (-(10001 / 10000 : ℝ) * (1 / 900000 : ℝ)) := by
    have h := Real.add_one_le_exp (-(10001 / 10000 : ℝ) * (1 / 900000 : ℝ))
    linarith
  linarith

lemma R_main_lower_tight (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop,
      (1 - 1 / 100000 : ℝ) * (1 - 1 / 10000 : ℝ) ^ 3 * ChenBridge.chen_a1 * modelNorm5 (Y_mid N) ≤
        R_main N * modelNorm5 (z_chen N - 1) := by
  rcases Filter.eventually_atTop.mp inps.chen_A1_lower with ⟨N₀, hN₀⟩
  filter_upwards [eventually_ge_atTop N₀, Y_mid_ge_five_and_le_z,
      rpow_ev_ge_2c (1000000 : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000)] with
      N hN0 ⟨hY5, hYz1, _⟩ h1M
  have hA1N := hN₀ (2 * N) (by omega)
  have hYbig : 1000000 ≤ Y_mid N := by
    have : (1000000 : ℝ) ≤ (Y_mid N : ℝ) := h1M.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right (by omega)
  have hz_eq : Taske724d7d203de1af512de02c5_z (2 * N) = z_chen N := by
    dsimp [Taske724d7d203de1af512de02c5_z, z_chen]; push_cast; rfl
  have hD_eq : ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊ = D_ros N := rfl
  have hYz : max 5 (Y_mid N) ≤ z_chen N := by omega
  have hA1_pt := hA1N (max 5 (Y_mid N)) (le_max_left 5 (Y_mid N)) (hz_eq ▸ hYz)
  simp only [hz_eq] at hA1_pt
  rw [hD_eq] at hA1_pt
  change _ ≤ R_main N at hA1_pt
  have hs_eq : sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) =
      ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [sieveProductPrimeFactors]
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
      change 1 - (if p = 0 then (0 : ℝ) else 1 / ((p.totient : ℕ) : ℝ)) = 1 - (1 : ℝ) / ((p : ℝ) - 1)
      rw [if_neg hp_pr.ne_zero, Nat.totient_prime hp_pr, Nat.cast_sub hp_pr.one_le, Nat.cast_one, one_div]
  have hmn_split : modelNorm5 (z_chen N - 1) = modelNorm5 (Y_mid N - 1) *
      (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹ := by
    have hsub_u : primes5 (z_chen N - 1) =
        primes5 (Y_mid N - 1) ∪ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime := by
      ext p; simp only [primes5, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h5, hz⟩, hp⟩
        by_cases hlt : p < Y_mid N
        · exact Or.inl ⟨⟨h5, by omega⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
      · rintro (⟨⟨h5, hy⟩, hp⟩ | ⟨⟨hy, hz⟩, hp⟩)
        · exact ⟨⟨h5, by omega⟩, hp⟩
        · exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj : Disjoint (primes5 (Y_mid N - 1)) ((Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [modelNorm5, modelNorm5, hsub_u, Finset.prod_union hdisj, mul_inv]
  have hprod_eq : sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) *
        modelNorm5 (z_chen N - 1) =
      modelNorm5 (Y_mid N - 1) *
        ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [hs_eq, hmn_split]
    have hprod_inv :
        (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹ =
        ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_ge : 1000000 ≤ p := le_trans hYbig (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hp_r : (1000000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
      rw [← one_div]
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      ring
    have hrew : (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
          (modelNorm5 (Y_mid N - 1) *
            (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹) =
        modelNorm5 (Y_mid N - 1) *
          ((∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1))) *
            (∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹))⁻¹) := by ring
    rw [hrew, hprod_inv]
  have hY_ratio : (1 - 1 / 500000 : ℝ) * modelNorm5 (Y_mid N) ≤ modelNorm5 (Y_mid N - 1) := by
    have hsplit_Y : modelNorm5 (Y_mid N) = modelNorm5 (Y_mid N - 1) *
        (if Nat.Prime (Y_mid N) then (1 - ((Y_mid N : ℝ))⁻¹)⁻¹ else 1) := by
      rw [modelNorm5, modelNorm5]
      by_cases hYp : Nat.Prime (Y_mid N)
      · have hpe : primes5 (Y_mid N) = insert (Y_mid N) (primes5 (Y_mid N - 1)) := by
          ext p; simp only [primes5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h5, hy⟩, hp⟩
            by_cases heq : p = Y_mid N
            · exact Or.inl heq
            · exact Or.inr ⟨⟨h5, by omega⟩, hp⟩
          · rintro (rfl | ⟨⟨h5, hy⟩, hp⟩)
            · exact ⟨⟨by omega, le_rfl⟩, hYp⟩
            · exact ⟨⟨h5, by omega⟩, hp⟩
        have hnot : Y_mid N ∉ primes5 (Y_mid N - 1) := fun h => by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega
        rw [hpe, Finset.prod_insert hnot, mul_inv, if_pos hYp]; ring
      · have hpe : primes5 (Y_mid N) = primes5 (Y_mid N - 1) := by
          ext p; simp only [primes5, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h5, hy⟩, hp⟩
            rcases lt_or_eq_of_le hy with hlt | rfl
            · exact ⟨⟨h5, by omega⟩, hp⟩
            · exact absurd hp hYp
          · rintro ⟨⟨h5, hy⟩, hp⟩; exact ⟨⟨h5, by omega⟩, hp⟩
        rw [hpe, if_neg hYp, mul_one]
    have hfac : (if Nat.Prime (Y_mid N) then (1 - ((Y_mid N : ℝ))⁻¹)⁻¹ else 1) ≤ (1 - 1 / 500000 : ℝ)⁻¹ := by
      split_ifs
      · have hYr : (1000000 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hYbig
        have hpos : (0 : ℝ) < 1 - ((Y_mid N : ℝ))⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr (by linarith)
        refine inv_anti₀ (by norm_num) ?_
        have : ((Y_mid N : ℝ))⁻¹ ≤ 1 / 1000000 := by rw [one_div]; exact inv_anti₀ (by positivity) hYr
        linarith
      · norm_num
    have hle1 : modelNorm5 (Y_mid N) ≤ (1 - 1 / 500000 : ℝ)⁻¹ * modelNorm5 (Y_mid N - 1) := by
      rw [hsplit_Y, mul_comm (1 - 1 / 500000 : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_left hfac (modelNorm5_pos _).le
    have h1 := mul_le_mul_of_nonneg_left hle1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 500000)
    rwa [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul] at h1
  have hprod_lb := prod_one_sub_sq_totient_ge_tight (Y_mid N) (z_chen N) hYbig
  have hV_z : (1 - 1 / 100000 : ℝ) * modelNorm5 (Y_mid N) ≤
      sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) *
        modelNorm5 (z_chen N - 1) := by
    rw [hprod_eq]
    calc (1 - 1 / 100000 : ℝ) * modelNorm5 (Y_mid N)
        ≤ (1 - 1 / 500000 : ℝ) * (1 - 1 / 500000 : ℝ) * modelNorm5 (Y_mid N) :=
          mul_le_mul_of_nonneg_right (by norm_num) (modelNorm5_pos _).le
      _ = ((1 - 1 / 500000 : ℝ) * modelNorm5 (Y_mid N)) * (1 - 1 / 500000 : ℝ) := by ring
      _ ≤ modelNorm5 (Y_mid N - 1) *
            ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2) :=
          mul_le_mul hY_ratio hprod_lb (by norm_num) (modelNorm5_pos _).le
  have hslack_eq : ChenBridge.chen_slack = 1 / 10000 := rfl
  have ha1_nn : 0 ≤ (1 - 1 / 10000 : ℝ) ^ 3 * ChenBridge.chen_a1 := by
    unfold ChenBridge.chen_a1 ChenBridge.chen_s0
    have : 0 < Real.log (496 / 125 - 1 : ℝ) := Real.log_pos (by norm_num)
    positivity
  calc (1 - 1 / 100000 : ℝ) * (1 - 1 / 10000 : ℝ) ^ 3 * ChenBridge.chen_a1 * modelNorm5 (Y_mid N)
      = ((1 - 1 / 10000 : ℝ) ^ 3 * ChenBridge.chen_a1) * ((1 - 1 / 100000 : ℝ) * modelNorm5 (Y_mid N)) := by ring
    _ ≤ ((1 - 1 / 10000 : ℝ) ^ 3 * ChenBridge.chen_a1) *
          (sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) *
            modelNorm5 (z_chen N - 1)) := mul_le_mul_of_nonneg_left hV_z ha1_nn
    _ = ((1 - ChenBridge.chen_slack) ^ 3 * ChenBridge.chen_a1 *
          sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _))) *
          modelNorm5 (z_chen N - 1) := by rw [hslack_eq]; ring
    _ ≤ R_main N * modelNorm5 (z_chen N - 1) :=
        mul_le_mul_of_nonneg_right hA1_pt (modelNorm5_pos _).le

lemma R_A2_cut_upper_tight :
    ∀ᶠ N : ℕ in atTop,
      R_A2_cut N * modelNorm5 (z_chen N - 1) ≤
        (1 + 1 / 100000 : ℝ) *
          (ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) *
          modelNorm5 (Y_mid N) := by
  filter_upwards [chen_A2_cut_upper, sieveProd_Ymid_mul_modelNorm5_z_sub_le] with N hA2 hVz
  have ha2_ge : 0 ≤ ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ) := by
    unfold ChenBridge.chen_a2 ChenBridge.chen_s0
    have hval : (8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3) = 371 / 61 := by norm_num
    have hlog_ge : 1 ≤ Real.log (371 / 61 : ℝ) := by
      have : Real.exp 1 ≤ 371 / 61 := by linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) this
    rw [hval]
    have hexp : 0 ≤ Real.exp Real.eulerMascheroniConstant := (Real.exp_pos _).le
    nlinarith
  calc R_A2_cut N * modelNorm5 (z_chen N - 1)
      ≤ ((ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) *
          sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _))) *
          modelNorm5 (z_chen N - 1) := mul_le_mul_of_nonneg_right hA2 (modelNorm5_pos _).le
    _ = (ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) *
          (sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) *
            modelNorm5 (z_chen N - 1)) := by ring
    _ ≤ (ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) *
          ((1 + 1 / 100000 : ℝ) * modelNorm5 (Y_mid N)) := mul_le_mul_of_nonneg_left hVz ha2_ge
    _ = _ := by ring

lemma chen_margin_with_tail :
    (513 / 1000000 : ℝ) * Real.exp Real.eulerMascheroniConstant ≤
      (1 - 1 / 100000 : ℝ) * (1 - 1 / 10000 : ℝ) ^ 3 * ChenBridge.chen_a1 -
        (1 / 2 : ℝ) * (1 + 1 / 100000 : ℝ) *
          (ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) -
        (1 / 2 : ℝ) * (1 + 1 / 20000 : ℝ) * (375 / 980 : ℝ) * Taske724d7d203de1af512de02c5_b3 *
          ((51 / 10000 : ℝ) + 3632 / 10000) := by
  have hl1 : 10878 / 10000 ≤ Real.log (ChenBridge.chen_s0 - 1) := by
    have hs : ChenBridge.chen_s0 - 1 = 371 / 125 := by dsimp [ChenBridge.chen_s0]; norm_num
    rw [hs]
    have hdiv := Real.log_div_le_sum_range_add (x := (129 / 871 : ℝ)) (by norm_num) (by norm_num) 3
    have hrew : Real.log ((1 + (129 / 871 : ℝ)) / (1 - 129 / 871)) = Real.log (500 / 371 : ℝ) := by norm_num
    rw [hrew] at hdiv
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hdiv
    have hmul : Real.log (371 / 125 : ℝ) = 2 * Real.log 2 - Real.log (500 / 371 : ℝ) := by
      have : (371 / 125 : ℝ) = (2 ^ (2 : ℕ)) / (500 / 371 : ℝ) := by norm_num
      rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
    norm_num at hdiv
    linarith [Real.log_two_gt_d9]
  have hl2 : Real.log ((8 / 3 : ℝ) * (ChenBridge.chen_s0 - 1) / (ChenBridge.chen_s0 - 8 / 3)) ≤ 18054 / 10000 := by
    have hs : (8 / 3 : ℝ) * (ChenBridge.chen_s0 - 1) / (ChenBridge.chen_s0 - 8 / 3) = 371 / 61 := by
      dsimp [ChenBridge.chen_s0]; norm_num
    rw [hs]
    have hdiv := Real.sum_range_le_log_div (x := (117 / 859 : ℝ)) (by norm_num) (by norm_num) 2
    have hrew : Real.log ((1 + (117 / 859 : ℝ)) / (1 - 117 / 859)) = Real.log (488 / 371 : ℝ) := by norm_num
    rw [hrew] at hdiv
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hdiv
    have hmul : Real.log (371 / 61 : ℝ) = 3 * Real.log 2 - Real.log (488 / 371 : ℝ) := by
      have : (371 / 61 : ℝ) = (2 ^ (3 : ℕ)) / (488 / 371 : ℝ) := by norm_num
      rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; norm_num
    norm_num at hdiv
    linarith [Real.log_two_lt_d9]
  set E := Real.exp Real.eulerMascheroniConstant
  have hE_pos : 0 < E := Real.exp_pos _
  have ha1_lb : 2 * (10878 / 10000 : ℝ) / (496 / 125 : ℝ) * E ≤ ChenBridge.chen_a1 := by
    unfold ChenBridge.chen_a1
    have hs : ChenBridge.chen_s0 = 496 / 125 := rfl
    rw [hs]
    calc 2 * (10878 / 10000 : ℝ) / (496 / 125 : ℝ) * E
        = (2 * E / (496 / 125 : ℝ)) * (10878 / 10000 : ℝ) := by ring
      _ ≤ (2 * E / (496 / 125 : ℝ)) * Real.log (ChenBridge.chen_s0 - 1) := by gcongr
      _ = 2 * E * Real.log (ChenBridge.chen_s0 - 1) / (496 / 125 : ℝ) := by ring
  have ha2_ub : ChenBridge.chen_a2 ≤ 2 * (18054 / 10000 : ℝ) / (496 / 125 : ℝ) * E := by
    unfold ChenBridge.chen_a2
    have hs : ChenBridge.chen_s0 = 496 / 125 := rfl
    rw [hs]
    calc 2 * E * Real.log ((8 / 3 : ℝ) * (ChenBridge.chen_s0 - 1) / (ChenBridge.chen_s0 - 8 / 3)) / (496 / 125 : ℝ)
        = (2 * E / (496 / 125 : ℝ)) *
            Real.log ((8 / 3 : ℝ) * (ChenBridge.chen_s0 - 1) / (ChenBridge.chen_s0 - 8 / 3)) := by ring
      _ ≤ (2 * E / (496 / 125 : ℝ)) * (18054 / 10000 : ℝ) := by gcongr
      _ = 2 * (18054 / 10000 : ℝ) / (496 / 125 : ℝ) * E := by ring
  have hb3_eq : Taske724d7d203de1af512de02c5_b3 = (4 / 3 : ℝ) * E := by
    unfold Taske724d7d203de1af512de02c5_b3; ring
  rw [hb3_eq]
  nlinarith

end Stage2DPart4

section Stage2DPart3C

lemma nat_pow3_decomp (k : ℕ) (hk : 0 < k) :
    ∃ e m : ℕ, 0 < m ∧ ¬ 3 ∣ m ∧ k = 3 ^ e * m := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h3 : 3 ∣ k
    · obtain ⟨t, rfl⟩ := h3
      have ht : 0 < t := Nat.pos_of_mul_pos_left hk
      obtain ⟨e, m, hm, hnd, heq⟩ := ih t (by omega) ht
      refine ⟨e + 1, m, hm, hnd, ?_⟩
      rw [heq]; ring
    · exact ⟨0, k, hk, h3, by ring⟩

lemma totient_three_mul_of_three_dvd {k : ℕ} (hk : 0 < k) (h3 : 3 ∣ k) :
    (3 * k).totient = 3 * k.totient := by
  obtain ⟨e, m, hm, hnd, heq⟩ := nat_pow3_decomp k hk
  have he : 1 ≤ e := by
    by_contra he0
    have : e = 0 := by omega
    subst this; simp at heq; exact hnd (heq ▸ h3)
  have h3p : Nat.Prime 3 := by decide
  have hcop : Nat.Coprime 3 m := h3p.coprime_iff_not_dvd.mpr hnd
  have hcop_e : Nat.Coprime (3 ^ e) m := Nat.Coprime.pow_left e hcop
  have hcop_e1 : Nat.Coprime (3 ^ (e + 1)) m := Nat.Coprime.pow_left (e + 1) hcop
  have h3k : 3 * k = 3 ^ (e + 1) * m := by rw [heq]; ring
  rw [h3k, Nat.totient_mul hcop_e1, heq, Nat.totient_mul hcop_e,
    Nat.totient_prime_pow h3p (Nat.succ_pos e), Nat.totient_prime_pow h3p he]
  have he_eq : e = (e - 1) + 1 := by omega
  calc 3 ^ (e + 1 - 1) * (3 - 1) * m.totient
      = 3 ^ e * 2 * m.totient := by simp
    _ = 3 * (3 ^ (e - 1) * (3 - 1) * m.totient) := by
        conv_lhs => rw [he_eq, pow_succ']
        ring

lemma totient_sOf_mul_div {c M : ℕ} (_hc : c ∈ R18) (h18 : 18 ∣ M) (hM : 0 < M) :
    M.totient = sOf c * (M / sOf c).totient := by
  have hs : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  rcases hs with h1 | h3
  · rw [h1, Nat.div_one, one_mul]
  · rw [h3]
    obtain ⟨t, rfl⟩ := dvd_trans (by decide : 9 ∣ 18) h18
    have hdiv : 9 * t / 3 = 3 * t := by omega
    rw [hdiv, show 9 * t = 3 * (3 * t) by ring]
    exact totient_three_mul_of_three_dvd (by omega) ⟨t, by ring⟩

lemma coprime_sOf_div_six {c u : ℕ} (hc : c ∈ R18) (hu : u ≡ c [MOD 18]) :
    sOf c ∣ u + 2 ∧ Nat.Coprime ((u + 2) / sOf c) 6 := by
  have hmod : u % 18 = c % 18 := hu
  have hc_cases : c = 1 ∨ c = 5 ∨ c = 11 ∨ c = 13 ∨ c = 17 := by
    simpa [R18] using hc
  have h2_3 : ∀ m : ℕ, m % 6 = 1 ∨ m % 6 = 5 → Nat.Coprime m 6 := fun m hm => by
    refine Nat.coprime_of_dvd fun p hp hpm hp6 => ?_
    have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hp6
    have hp2 : p = 2 ∨ p = 3 := by
      rcases hp.two_le with h2
      interval_cases p <;> simp_all (config := { decide := true })
    rcases hp2 with rfl | rfl <;> omega
  rcases hc_cases with rfl | rfl | rfl | rfl | rfl
  · have hs : sOf 1 = 3 := by simp [sOf]
    rw [hs]; refine ⟨⟨(u + 2) / 3, by omega⟩, h2_3 _ (by omega)⟩
  · have hs : sOf 5 = 1 := by simp [sOf]
    rw [hs, Nat.div_one]; refine ⟨one_dvd _, h2_3 _ (by omega)⟩
  · have hs : sOf 11 = 1 := by simp [sOf]
    rw [hs, Nat.div_one]; refine ⟨one_dvd _, h2_3 _ (by omega)⟩
  · have hs : sOf 13 = 3 := by simp [sOf]
    rw [hs]; refine ⟨⟨(u + 2) / 3, by omega⟩, h2_3 _ (by omega)⟩
  · have hs : sOf 17 = 1 := by simp [sOf]
    rw [hs, Nat.div_one]; refine ⟨one_dvd _, h2_3 _ (by omega)⟩

lemma lcm_adm_props {c q₀ d_b s_prod : ℕ} (hc : c ∈ R18) (hq0 : 0 < q₀)
    (hdb : 0 < d_b) (hcop18_db : Nat.Coprime 18 d_b)
    (hs : 0 < s_prod) (hcop18_s : Nat.Coprime 18 s_prod)
    (hcop_db_s : Nat.Coprime d_b s_prod) (hcop_s_q0 : Nat.Coprime s_prod q₀) :
    let M_db := Nat.lcm (18 * d_b) q₀
    let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s_prod)) q₀
    Nat.Coprime M_db s_prod ∧ M₀ = M_db * s_prod ∧
      M₀.totient = M_db.totient * s_prod.totient ∧
      M₀ / sOf c = (M_db / sOf c) * s_prod ∧
      Nat.Coprime (M_db / sOf c) s_prod ∧
      (M₀ / sOf c).totient = (M_db / sOf c).totient * s_prod.totient ∧
      M₀.totient = sOf c * (M₀ / sOf c).totient ∧
      6 ≤ M₀ / sOf c := by
  intro M_db M₀
  have h18_s : Nat.Coprime 18 s_prod := hcop18_s
  have h18db_s : Nat.Coprime (18 * d_b) s_prod := h18_s.mul_left hcop_db_s
  have hcop_Mdb_s' : Nat.Coprime M_db s_prod := by
    refine Nat.coprime_of_dvd fun p hp hpM hps => ?_
    have hdiv : p ∣ (18 * d_b) * q₀ := hpM.trans (Nat.lcm_dvd_mul _ _)
    rcases hp.dvd_mul.mp hdiv with hp18db | hpq0
    · exact hp.not_dvd_one (Nat.dvd_gcd hp18db hps |>.trans (by rw [h18db_s]))
    · exact hp.not_dvd_one (Nat.dvd_gcd hps hpq0 |>.trans (by rw [hcop_s_q0]))
  have hlcm_18 : Nat.lcm 18 (d_b * s_prod) = (18 * d_b) * s_prod := by
    rw [(hcop18_db.mul_right hcop18_s).lcm_eq_mul, mul_assoc]
  have hM0_eq : M₀ = M_db * s_prod := by
    dsimp [M₀]; rw [hlcm_18]
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.lcm_dvd ?_ ?_
      · exact mul_dvd_mul (Nat.dvd_lcm_left (18 * d_b) q₀) dvd_rfl
      · exact (Nat.dvd_lcm_right (18 * d_b) q₀).trans (dvd_mul_right _ _)
    · refine hcop_Mdb_s'.mul_dvd_of_dvd_of_dvd ?_ ?_
      · exact Nat.lcm_dvd (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
      · exact (dvd_mul_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hsOf_18 : sOf c ∣ 18 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> decide
  have hsOf_Mdb : sOf c ∣ M_db := hsOf_18.trans ((dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _))
  have hsOf_pos : 0 < sOf c := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> decide
  have h18_M0 : 18 ∣ M₀ := ((dvd_mul_right 18 (d_b * s_prod)).trans (by rw [← mul_assoc, ← hlcm_18])).trans (Nat.dvd_lcm_left _ _)
  have hMdb_pos : 0 < M_db := Nat.lcm_pos (Nat.mul_pos (by decide) hdb) hq0
  have hM0_pos : 0 < M₀ := by rw [hM0_eq]; exact Nat.mul_pos hMdb_pos hs
  have hdiv_eq : M₀ / sOf c = (M_db / sOf c) * s_prod := by
    rw [hM0_eq, Nat.div_mul_right_comm hsOf_Mdb]
  have hcop_div : Nat.Coprime (M_db / sOf c) s_prod :=
    hcop_Mdb_s'.coprime_dvd_left (Nat.div_dvd_of_dvd hsOf_Mdb)
  have hsOf_le3 : sOf c ≤ 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> decide
  have h6_le : 6 ≤ M₀ / sOf c := by
    have h18_le : 18 ≤ M₀ := Nat.le_of_dvd hM0_pos h18_M0
    calc 6 = 18 / 3 := by decide
      _ ≤ M₀ / 3 := Nat.div_le_div_right h18_le
      _ ≤ M₀ / sOf c := Nat.div_le_div_left hsOf_le3 hsOf_pos
  refine ⟨hcop_Mdb_s', hM0_eq, ?_, hdiv_eq, hcop_div, ?_, ?_, h6_le⟩
  · rw [hM0_eq, Nat.totient_mul hcop_Mdb_s']
  · rw [hdiv_eq, Nat.totient_mul hcop_div]
  · exact totient_sOf_mul_div hc h18_M0 hM0_pos

lemma crt_R18_db_s_q0_iff (c q₀ d_b s_prod r₀ : ℕ) (hq0 : 0 < q₀) (hdb : 0 < d_b) (hs : 0 < s_prod) :
    let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s_prod)) q₀
    let S_u := (Finset.range M₀).filter (fun u => u ≡ c [MOD 18] ∧ d_b * s_prod ∣ u ∧ u ≡ r₀ [MOD q₀])
    S_u.card ≤ 1 ∧
      ∀ p : ℕ, (p ≡ c [MOD 18] ∧ d_b * s_prod ∣ p ∧ p ≡ r₀ [MOD q₀]) ↔
        ∃ u ∈ S_u, p ≡ u [MOD M₀] := by
  intro M₀ S_u
  have hM0_pos : 0 < M₀ := Nat.lcm_pos (Nat.lcm_pos (by decide) (Nat.mul_pos hdb hs)) hq0
  have h18_M : 18 ∣ M₀ := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hds_M : d_b * s_prod ∣ M₀ := (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hq0_M : q₀ ∣ M₀ := Nat.dvd_lcm_right _ _
  constructor
  · rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    have h1 := Finset.mem_filter.mp hu₁
    have h2 := Finset.mem_filter.mp hu₂
    have hm1 := Finset.mem_range.mp h1.1
    have hm2 := Finset.mem_range.mp h2.1
    have hd18 : 18 ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
      rw [← Int.natCast_dvd]
      exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h1.2.1.trans h2.2.1.symm)).symm
    have hdds : d_b * s_prod ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
      rw [← Int.natCast_dvd]
      obtain ⟨k₁, hk₁⟩ := h1.2.2.1; obtain ⟨k₂, hk₂⟩ := h2.2.2.1
      refine ⟨(k₁ : ℤ) - k₂, ?_⟩
      have h1' : (u₁ : ℤ) = (d_b * s_prod : ℕ) * k₁ := by exact_mod_cast hk₁
      have h2' : (u₂ : ℤ) = (d_b * s_prod : ℕ) * k₂ := by exact_mod_cast hk₂
      linarith
    have hdq0 : q₀ ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
      rw [← Int.natCast_dvd]
      exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h1.2.2.2.trans h2.2.2.2.symm)).symm
    have hdM : M₀ ∣ Int.natAbs ((u₁ : ℤ) - u₂) := Nat.lcm_dvd (Nat.lcm_dvd hd18 hdds) hdq0
    by_contra hne
    have hpos : 0 < Int.natAbs ((u₁ : ℤ) - u₂) := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hle := Nat.le_of_dvd hpos hdM
    omega
  · intro p
    constructor
    · rintro ⟨hp18, hpds, hpq0⟩
      refine ⟨p % M₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hM0_pos), ?_⟩,
        (Nat.mod_modEq p M₀).symm⟩
      refine ⟨(Nat.ModEq.of_dvd h18_M (Nat.mod_modEq p M₀)).trans hp18, ?_,
        (Nat.ModEq.of_dvd hq0_M (Nat.mod_modEq p M₀)).trans hpq0⟩
      exact (Nat.dvd_mod_iff hds_M).mpr hpds
    · rintro ⟨u, hu, hpu⟩
      have hu' := (Finset.mem_filter.mp hu).2
      refine ⟨(hpu.of_dvd h18_M).trans hu'.1, ?_, (hpu.of_dvd hq0_M).trans hu'.2.2⟩
      exact (Nat.ModEq.dvd_iff (hpu.of_dvd hds_M) dvd_rfl).mpr hu'.2.1

lemma card_fiber_lcm_le (N q₀ M' : ℕ) (hY5 : 5 ≤ Y_mid N) (hq0 : 0 < q₀) (hM' : 0 < M')
    (c : ℕ) (hc : c ∈ R18)
    (hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b) :
    ((B_set N ×ˢ R_M3_adm_set N).filter (fun ds : ℕ × Finset ℕ =>
        Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ / sOf c = M')).card ≤
      M'.divisors.card := by
  have hS_inj : Set.InjOn (fun ds : ℕ × Finset ℕ => ds.1 * ds.2.prod id)
      ((B_set N ×ˢ R_M3_adm_set N : Finset (ℕ × Finset ℕ)) : Set (ℕ × Finset ℕ)) := by
    rintro ⟨d₁, s₁⟩ h₁ ⟨d₂, s₂⟩ h₂ heq
    dsimp only at heq
    have h₁' := Finset.mem_product.mp h₁
    have h₂' := Finset.mem_product.mp h₂
    have hd₁ := hB_prop d₁ h₁'.1
    have hd₂ := hB_prop d₂ h₂'.1
    have hs₁_sub : s₁ ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp h₁'.2).1
    have hs₂_sub : s₂ ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp h₂'.2).1
    have hs₁_pos : 0 < s₁.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs₁_sub hp)).2.pos
    have hs₂_pos : 0 < s₂.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs₂_sub hp)).2.pos
    have hcop₁ : Nat.Coprime d₁ (s₁.prod id) := by
      refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
      rcases hdvd_finset_prod_prime hp hps with ⟨r, hrs, hpr⟩
      have hr := Finset.mem_filter.mp (hs₁_sub hrs)
      rw [(Nat.prime_dvd_prime_iff_eq hp hr.2).mp hpr] at hpd
      have := (hd₁.2.2.2.1 r hpd hr.2).2; have := (Finset.mem_Ico.mp hr.1).1; omega
    have hcop₂ : Nat.Coprime d₂ (s₂.prod id) := by
      refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
      rcases hdvd_finset_prod_prime hp hps with ⟨r, hrs, hpr⟩
      have hr := Finset.mem_filter.mp (hs₂_sub hrs)
      rw [(Nat.prime_dvd_prime_iff_eq hp hr.2).mp hpr] at hpd
      have := (hd₂.2.2.2.1 r hpd hr.2).2; have := (Finset.mem_Ico.mp hr.1).1; omega
    have hs₁_pf : (s₁.prod id).primeFactors = s₁ := by
      ext p; rw [Nat.mem_primeFactors]
      refine ⟨fun ⟨hp, hpd, _⟩ => ?_, fun hp => ⟨(Finset.mem_filter.mp (hs₁_sub hp)).2,
        Finset.dvd_prod_of_mem id hp, hs₁_pos.ne'⟩⟩
      rcases hdvd_finset_prod_prime hp hpd with ⟨r, hrs, hpr⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp (hs₁_sub hrs)).2).mp hpr]
    have hs₂_pf : (s₂.prod id).primeFactors = s₂ := by
      ext p; rw [Nat.mem_primeFactors]
      refine ⟨fun ⟨hp, hpd, _⟩ => ?_, fun hp => ⟨(Finset.mem_filter.mp (hs₂_sub hp)).2,
        Finset.dvd_prod_of_mem id hp, hs₂_pos.ne'⟩⟩
      rcases hdvd_finset_prod_prime hp hpd with ⟨r, hrs, hpr⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp (hs₂_sub hrs)).2).mp hpr]
    have hs_eq : s₁ = s₂ := by
      rw [← hs₁_pf, ← hs₂_pf]; ext p
      simp only [Nat.mem_primeFactors, hs₁_pos.ne', hs₂_pos.ne', ne_eq, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hps1⟩
        have hmem : p ∈ s₁ := hs₁_pf ▸ (Nat.mem_primeFactors.mpr ⟨hp, hps1, hs₁_pos.ne'⟩)
        have hp_ge := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hs₁_sub hmem)).1).1
        have hpd : p ∣ d₂ * s₂.prod id := heq ▸ (hps1.trans (dvd_mul_left _ _))
        rcases hp.dvd_mul.mp hpd with hpd2 | hps2
        · exfalso; have := (hd₂.2.2.2.1 p hpd2 hp).2; omega
        · exact ⟨hp, hps2⟩
      · rintro ⟨hp, hps2⟩
        have hmem : p ∈ s₂ := hs₂_pf ▸ (Nat.mem_primeFactors.mpr ⟨hp, hps2, hs₂_pos.ne'⟩)
        have hp_ge := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hs₂_sub hmem)).1).1
        have hpd : p ∣ d₁ * s₁.prod id := heq.symm ▸ (hps2.trans (dvd_mul_left _ _))
        rcases hp.dvd_mul.mp hpd with hpd1 | hps1
        · exfalso; have := (hd₁.2.2.2.1 p hpd1 hp).2; omega
        · exact ⟨hp, hps1⟩
    subst hs_eq
    have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_right hs₁_pos heq
    exact Prod.ext hd_eq rfl
  refine Finset.card_le_card_of_injOn (fun ds => ds.1 * ds.2.prod id) ?_ (hS_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  intro ds hds
  have hf := Finset.mem_filter.mp hds
  have hp := Finset.mem_product.mp hf.1
  have hdb := hB_prop ds.1 hp.1
  have hs_sub : ds.2 ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hp.2).1
  have hs_pos : 0 < ds.2.prod id := Finset.prod_pos fun p hq => (Finset.mem_filter.mp (hs_sub hq)).2.pos
  let M₀ := Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀
  have h18_M0 : 18 ∣ M₀ := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
  have hsOf_18 : sOf c ∣ 18 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> decide
  have hM0_eq : M₀ = sOf c * M' := by
    rw [← hf.2]; exact (Nat.mul_div_cancel' (hsOf_18.trans h18_M0)).symm
  have hds_M0 : ds.1 * ds.2.prod id ∣ sOf c * M' := by
    rw [← hM0_eq]; exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
  have hcop_sOf : Nat.Coprime (ds.1 * ds.2.prod id) (sOf c) := by
    refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
    have hsOf_pos : 0 < sOf c := by
      dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> decide
    have hsOf_le3 : sOf c ≤ 3 := by
      dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> decide
    have hp_le : p ≤ 3 := (Nat.le_of_dvd hsOf_pos hps).trans hsOf_le3
    rcases hp.dvd_mul.mp hpd with hpd1 | hps1
    · have := (hdb.2.2.2.1 p hpd1 hp).1; omega
    · rcases hdvd_finset_prod_prime hp hps1 with ⟨r, hrs, hpr⟩
      have hr := Finset.mem_filter.mp (hs_sub hrs)
      rw [(Nat.prime_dvd_prime_iff_eq hp hr.2).mp hpr] at hp_le
      have := (Finset.mem_Ico.mp hr.1).1; omega
  exact Nat.mem_divisors.mpr ⟨hcop_sOf.dvd_of_dvd_mul_left hds_M0, hM'.ne'⟩


lemma crt_Mdb_to_M0 (c q₀ d_b s_prod r₀ : ℕ) (hc : c ∈ R18) (hq0 : 0 < q₀)
    (hdb : 0 < d_b) (hcop18_db : Nat.Coprime 18 d_b)
    (hs : 0 < s_prod) (hcop18_s : Nat.Coprime 18 s_prod)
    (hcop_db_s : Nat.Coprime d_b s_prod) (hcop_s_q0 : Nat.Coprime s_prod q₀)
    (hs_ge5 : ∀ q : ℕ, q ∣ s_prod → Nat.Prime q → 5 ≤ q) :
    let M_db := Nat.lcm (18 * d_b) q₀
    let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s_prod)) q₀
    let S_u0 := (Finset.range M_db).filter (fun u₀ => u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀])
    let S_u := (Finset.range M₀).filter (fun u => u ≡ c [MOD 18] ∧ d_b * s_prod ∣ u ∧ u ≡ r₀ [MOD q₀])
    S_u0.card ≤ 1 ∧ (S_u.Nonempty ↔ S_u0.Nonempty) ∧
      (∀ u ∈ S_u, ∀ u₀ ∈ S_u0,
        u ≡ u₀ [MOD M_db] ∧
          (Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) ↔
            Nat.Coprime ((u₀ + 2) / sOf c) (M_db / sOf c))) := by
  intro M_db M₀ S_u0 S_u
  have hlp := lcm_adm_props hc hq0 hdb hcop18_db hs hcop18_s hcop_db_s hcop_s_q0
  have hcop_Mdb_s : Nat.Coprime M_db s_prod := hlp.1
  have hM0_eq : M₀ = M_db * s_prod := hlp.2.1
  have hsOf_18 : sOf c ∣ 18 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> decide
  have hsOf_pos : 0 < sOf c := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> decide
  have hsOf_Mdb : sOf c ∣ M_db := hsOf_18.trans ((dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _))
  have hMdb_pos : 0 < M_db := Nat.lcm_pos (Nat.mul_pos (by decide) hdb) hq0
  have h18_Mdb : 18 ∣ M_db := (dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _)
  have hdb_Mdb : d_b ∣ M_db := (dvd_mul_left d_b 18).trans (Nat.dvd_lcm_left _ _)
  have hq0_Mdb : q₀ ∣ M_db := Nat.dvd_lcm_right _ _
  have hSu0_card : S_u0.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    have h1 := Finset.mem_filter.mp hu₁
    have h2 := Finset.mem_filter.mp hu₂
    have hm1 := Finset.mem_range.mp h1.1
    have hm2 := Finset.mem_range.mp h2.1
    have hd18 : 18 ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
      rw [← Int.natCast_dvd]
      exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h1.2.1.trans h2.2.1.symm)).symm
    have hddb : d_b ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
      rw [← Int.natCast_dvd]
      obtain ⟨k₁, hk₁⟩ := h1.2.2.1; obtain ⟨k₂, hk₂⟩ := h2.2.2.1
      refine ⟨(k₁ : ℤ) - k₂, ?_⟩
      have h1' : (u₁ : ℤ) = (d_b : ℤ) * k₁ := by exact_mod_cast hk₁
      have h2' : (u₂ : ℤ) = (d_b : ℤ) * k₂ := by exact_mod_cast hk₂
      linarith
    have hdq0 : q₀ ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
      rw [← Int.natCast_dvd]
      exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (h1.2.2.2.trans h2.2.2.2.symm)).symm
    have hdM : M_db ∣ Int.natAbs ((u₁ : ℤ) - u₂) :=
      Nat.lcm_dvd (hcop18_db.mul_dvd_of_dvd_of_dvd hd18 hddb) hdq0
    by_contra hne
    have hpos : 0 < Int.natAbs ((u₁ : ℤ) - u₂) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hle := Nat.le_of_dvd hpos hdM
    omega
  refine ⟨hSu0_card, ?_, ?_⟩
  · constructor
    · rintro ⟨u, hu⟩
      have hu' := (Finset.mem_filter.mp hu).2
      refine ⟨u % M_db, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hMdb_pos), ?_⟩⟩
      exact ⟨(Nat.ModEq.of_dvd h18_Mdb (Nat.mod_modEq u M_db)).trans hu'.1,
        (Nat.dvd_mod_iff hdb_Mdb).mpr (dvd_trans (dvd_mul_right d_b s_prod) hu'.2.1),
        (Nat.ModEq.of_dvd hq0_Mdb (Nat.mod_modEq u M_db)).trans hu'.2.2⟩
    · rintro ⟨u₀, hu₀⟩
      have hu₀' := (Finset.mem_filter.mp hu₀).2
      let cr := Nat.chineseRemainder hcop_Mdb_s u₀ 0
      refine ⟨cr.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
      · rw [hM0_eq]; exact Nat.chineseRemainder_lt_mul hcop_Mdb_s u₀ 0 hMdb_pos.ne' hs.ne'
      · have hmod_Mdb : cr.1 ≡ u₀ [MOD M_db] := cr.2.1
        have hmod_s : cr.1 ≡ 0 [MOD s_prod] := cr.2.2
        refine ⟨(hmod_Mdb.of_dvd h18_Mdb).trans hu₀'.1, ?_, (hmod_Mdb.of_dvd hq0_Mdb).trans hu₀'.2.2⟩
        have hdb_cr : d_b ∣ cr.1 := (Nat.ModEq.dvd_iff (hmod_Mdb.of_dvd hdb_Mdb) dvd_rfl).mpr hu₀'.2.1
        have hs_cr : s_prod ∣ cr.1 := (Nat.ModEq.dvd_iff hmod_s dvd_rfl).mpr (dvd_zero s_prod)
        exact hcop_db_s.mul_dvd_of_dvd_of_dvd hdb_cr hs_cr
  · intro u hu u₀ hu₀
    have hu' := (Finset.mem_filter.mp hu).2
    have hu₀' := (Finset.mem_filter.mp hu₀).2
    have hmod_db : u % M_db ∈ S_u0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hMdb_pos),
      (Nat.ModEq.of_dvd h18_Mdb (Nat.mod_modEq u M_db)).trans hu'.1,
      (Nat.dvd_mod_iff hdb_Mdb).mpr (dvd_trans (dvd_mul_right d_b s_prod) hu'.2.1),
      (Nat.ModEq.of_dvd hq0_Mdb (Nat.mod_modEq u M_db)).trans hu'.2.2⟩
    have heq_u0 : u % M_db = u₀ := Finset.card_le_one.mp hSu0_card _ hmod_db _ hu₀
    have humod : u ≡ u₀ [MOD M_db] := heq_u0 ▸ (Nat.mod_modEq u M_db).symm
    refine ⟨humod, ?_⟩
    rw [hlp.2.2.2.1]
    have hs_div_u : sOf c ∣ u + 2 := (coprime_sOf_div_six hc hu'.1).1
    have hs_div_u0 : sOf c ∣ u₀ + 2 := (coprime_sOf_div_six hc hu₀'.1).1
    have hcop_s : Nat.Coprime ((u + 2) / sOf c) s_prod := by
      refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
      have hp5 := hs_ge5 p hps hp
      have hp_u2 : p ∣ u + 2 := hpd.trans (Nat.div_dvd_of_dvd hs_div_u)
      have hp_u : p ∣ u := hps.trans (dvd_trans (dvd_mul_left s_prod d_b) hu'.2.1)
      have hp2 : p ∣ 2 := (Nat.dvd_add_right hp_u).mp hp_u2
      have := Nat.le_of_dvd (by decide) hp2
      omega
    have hmod_div' : (u + 2) / sOf c ≡ (u₀ + 2) / sOf c [MOD (M_db / sOf c)] := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      have hd_Z : ((M_db : ℤ)) ∣ (u₀ : ℤ) - u := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr humod)
      obtain ⟨t, ht⟩ := hd_Z
      have hu2_Z : (sOf c : ℤ) * (((u + 2) / sOf c : ℕ) : ℤ) = (u : ℤ) + 2 := by
        exact_mod_cast Nat.mul_div_cancel' hs_div_u
      have hu02_Z : (sOf c : ℤ) * (((u₀ + 2) / sOf c : ℕ) : ℤ) = (u₀ : ℤ) + 2 := by
        exact_mod_cast Nat.mul_div_cancel' hs_div_u0
      have hMdb_Z : (sOf c : ℤ) * ((M_db / sOf c : ℕ) : ℤ) = (M_db : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hsOf_Mdb
      refine ⟨t, ?_⟩
      have hsZ : (sOf c : ℤ) ≠ 0 := by exact_mod_cast hsOf_pos.ne'
      apply mul_left_cancel₀ hsZ
      rw [mul_sub, hu02_Z, hu2_Z, show ((u₀ : ℤ) + 2) - ((u : ℤ) + 2) = (u₀ : ℤ) - u by ring,
        ht, ← mul_assoc, ← hMdb_Z, mul_assoc]
    have hcop_iff_Mdb : Nat.Coprime ((u + 2) / sOf c) (M_db / sOf c) ↔
        Nat.Coprime ((u₀ + 2) / sOf c) (M_db / sOf c) :=
      ⟨fun h => modEq_coprime hmod_div'.symm h, fun h => modEq_coprime hmod_div' h⟩
    rw [Nat.coprime_mul_iff_right, hcop_iff_Mdb]
    exact ⟨fun h => h.1, fun h => ⟨h, hcop_s⟩⟩

lemma noncoprime_adm_q0_sum_le (N q₀ : ℕ) (C_t : ℝ)
    (hN100 : 100 ≤ N) (hCt_pos : 0 < C_t) (hY5 : 5 ≤ Y_mid N)
    (hY_ge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ))
    (hq0 : 0 < q₀) (hq0_2N : (q₀ : ℝ) ≤ 2 * (N : ℝ))
    (hY_le_w : max 5 (Y_mid N) ≤ w_M3' N) (hw_le_2N : w_M3' N ≤ 2 * N)
    (hCt : ∀ a b : ℕ, 5 ≤ a → a ≤ b →
      ∑ s ∈ ((Finset.Ico a b).filter Nat.Prime).powerset,
        (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) ≤ C_t * (Real.log (b : ℝ) + 1)) :
    ∑ s ∈ (R_M3_adm_set N).filter (fun s => ¬Nat.Coprime (s.prod id) q₀),
      (1 : ℝ) / ((s.prod id).totient : ℝ) ≤
      (4 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  let P_m3 := (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime
  have hP_sum : ∑ s ∈ P_m3.powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) ≤
      (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
    have hlog_w : Real.log (w_M3' N : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
      have hw_pos : 0 < w_M3' N := lt_of_lt_of_le (by omega : 0 < max 5 (Y_mid N)) hY_le_w
      have h2N_eq : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [← h2N_eq]
      exact Real.log_le_log (Nat.cast_pos.mpr hw_pos) (Nat.cast_le.mpr hw_le_2N)
    calc _ ≤ C_t * (Real.log (w_M3' N : ℝ) + 1) := hCt (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _) hY_le_w
      _ ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_left (by linarith) hCt_pos.le
      _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by gcongr; linarith
  let Q_fac := q₀.primeFactors.filter (fun r => max 5 (Y_mid N) ≤ r)
  have hQ_fac_card : (Q_fac.card : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hpow2 : 2 ^ q₀.primeFactors.card ≤ q₀ := by
      calc 2 ^ q₀.primeFactors.card = ∏ _p ∈ q₀.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q₀.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q₀ := Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q₀)
    have hpow_r : (2 : ℝ) ^ (q₀.primeFactors.card : ℝ) ≤ 2 * (N : ℝ) := by
      rw [Real.rpow_natCast]
      exact (by exact_mod_cast hpow2 : (2 : ℝ) ^ q₀.primeFactors.card ≤ (q₀ : ℝ)).trans hq0_2N
    have hlog := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_rpow (by norm_num)] at hlog
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcard_le : (Q_fac.card : ℝ) ≤ (q₀.primeFactors.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    nlinarith
  have hterm_cov : ∀ s ∈ (R_M3_adm_set N).filter (fun s => ¬Nat.Coprime (s.prod id) q₀),
      (1 : ℝ) / ((s.prod id).totient : ℝ) ≤
      ∑ r ∈ Q_fac, if r ∈ s then (1 : ℝ) / ((s.prod id).totient : ℝ) else 0 := fun s hs => by
    have hs_f := Finset.mem_filter.mp hs
    have hs_sub : s ⊆ P_m3 := Finset.mem_powerset.mp (Finset.mem_filter.mp hs_f.1).1
    obtain ⟨r, hr_pr, hrd, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hs_f.2
    rcases hdvd_finset_prod_prime hr_pr hrd with ⟨q, hqs, hrq'⟩
    have hqp := (Finset.mem_filter.mp (hs_sub hqs)).2
    have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr_pr hqp).mp hrq'
    subst hreq
    have hr_fac : r ∈ Q_fac := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr_pr, hrq, hq0.ne'⟩, (Finset.mem_Ico.mp (Finset.mem_filter.mp (hs_sub hqs)).1).1⟩
    refine (Finset.single_le_sum (fun _ _ => by positivity) hr_fac).trans' ?_
    simp [hqs]
  have hY_inv : (1 : ℝ) / ((Y_mid N : ℝ) - 1) ≤ 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
    have hY5R : (5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY5
    calc (1 : ℝ) / ((Y_mid N : ℝ) - 1) ≤ (1 : ℝ) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
          rw [show (-55 / 1000000 : ℝ) = -(55 / 1000000) by norm_num, Real.rpow_neg h2N_pos.le]; ring
  calc ∑ s ∈ (R_M3_adm_set N).filter (fun s => ¬Nat.Coprime (s.prod id) q₀),
        (1 : ℝ) / ((s.prod id).totient : ℝ)
      ≤ ∑ s ∈ (R_M3_adm_set N).filter (fun s => ¬Nat.Coprime (s.prod id) q₀),
          ∑ r ∈ Q_fac, if r ∈ s then (1 : ℝ) / ((s.prod id).totient : ℝ) else 0 :=
          Finset.sum_le_sum hterm_cov
    _ = ∑ r ∈ Q_fac, ∑ s ∈ (R_M3_adm_set N).filter (fun s => ¬Nat.Coprime (s.prod id) q₀),
          if r ∈ s then (1 : ℝ) / ((s.prod id).totient : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ r ∈ Q_fac, (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_ge : max 5 (Y_mid N) ≤ r := (Finset.mem_filter.mp hr).2
        have hr_pr : Nat.Prime r := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
        have hr_m1_le : (1 : ℝ) / ((r : ℝ) - 1) ≤ 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
          have hYr : (Y_mid N : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_max_right 5 (Y_mid N)).trans hr_ge
          have hY5R : (5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY5
          exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans hY_inv
        let S_r := ((R_M3_adm_set N).filter (fun s => ¬Nat.Coprime (s.prod id) q₀)).filter (fun s => r ∈ s)
        rw [← Finset.sum_filter]
        have htot_r : ∀ s ∈ S_r, (1 : ℝ) / ((s.prod id).totient : ℝ) =
            (1 / ((r : ℝ) - 1)) * ((1 : ℝ) / (((s.erase r).prod id).totient : ℝ)) := fun s hs => by
          have hrs : r ∈ s := (Finset.mem_filter.mp hs).2
          have hs_sub : s ⊆ P_m3 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1
          have hpr_s : ∀ q ∈ s, Nat.Prime q := fun q hq => (Finset.mem_filter.mp (hs_sub hq)).2
          have hcop : Nat.Coprime r ((s.erase r).prod id) := by
            refine Nat.Coprime.prod_right fun q hq => ?_
            have hq' := Finset.mem_erase.mp hq
            exact (hr_pr.coprime_iff_not_dvd).mpr fun hqr => hq'.1 ((Nat.prime_dvd_prime_iff_eq hr_pr (hpr_s q hq'.2)).mp hqr).symm
          have hmul : s.prod id = r * (s.erase r).prod id := (Finset.mul_prod_erase s id hrs).symm
          rw [hmul, Nat.totient_mul hcop, Nat.totient_prime hr_pr, Nat.cast_mul, Nat.cast_sub hr_pr.one_le, Nat.cast_one]
          rw [← one_div_mul_one_div]
        rw [Finset.sum_congr rfl htot_r, ← Finset.mul_sum]
        have hsub_inj : Set.InjOn (fun s : Finset ℕ => s.erase r) (S_r : Set (Finset ℕ)) := fun s₁ h₁ s₂ h₂ heq => by
          dsimp only at heq
          have hr1 : r ∈ s₁ := (Finset.mem_filter.mp h₁).2
          have hr2 : r ∈ s₂ := (Finset.mem_filter.mp h₂).2
          rw [← Finset.insert_erase hr1, ← Finset.insert_erase hr2, heq]
        have hsub_img : S_r.image (fun s => s.erase r) ⊆ P_m3.powerset := fun s' hs' => by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
          have hs_sub : s ⊆ P_m3 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1).1
          exact Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset r s) hs_sub)
        have hsum_er : ∑ s ∈ S_r, (1 : ℝ) / (((s.erase r).prod id).totient : ℝ) ≤
            (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
          rw [← Finset.sum_image (f := fun s' : Finset ℕ => (1 : ℝ) / ((s'.prod id).totient : ℝ)) (fun s₁ h₁ s₂ h₂ heq => hsub_inj h₁ h₂ heq)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity).trans hP_sum
        exact mul_le_mul hr_m1_le hsum_er (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (Q_fac.card : ℝ) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (2 * (N : ℝ)) + 1)) *
          (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := by
        gcongr
    _ = _ := by ring

lemma grh_prime_count_Ioc_le (inps : ChenGrhInputs.{0, 0}) (N L₁ U₁ : ℕ)
    (hN : 100 ≤ N) (hL3 : 3 ≤ L₁) (hLU : L₁ ≤ U₁) (hU : U₁ ≤ 2 * N) :
    |∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter Nat.Prime, Real.log (p : ℝ) -
        ((U₁ - (L₁ - 1) : ℕ) : ℝ)| ≤
      (6 * inps.grh_C + 4) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
  have hU4 : 4 ≤ U₁ ∨ U₁ = 3 := by omega
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hgrh_U := inps.grh_prog 1 0 U₁ (by decide) ((Nat.coprime_zero_left 1).mpr rfl) (by omega)
  have hgrh_L := inps.grh_prog 1 0 (L₁ - 1) (by decide) ((Nat.coprime_zero_left 1).mpr rfl) (by omega)
  have hfilt_triv : ∀ m : ℕ,
      (Finset.range (m + 1)).filter (fun k => Nat.mod k 1 = Nat.mod 0 1) = Finset.range (m + 1) := fun m =>
    Finset.filter_true_of_mem fun k _ => by change k % 1 = 0 % 1; rw [Nat.mod_one, Nat.mod_one]
  simp only [Nat.totient_one, Nat.cast_one, div_one, hfilt_triv] at hgrh_U hgrh_L
  have hIoc_rng : ∀ m : ℕ,
      ∑ p ∈ Finset.Ioc 0 m, ArithmeticFunction.vonMangoldt p =
        ∑ p ∈ Finset.range (m + 1), ArithmeticFunction.vonMangoldt p := fun m => by
    have hr : Finset.range (m + 1) = insert 0 (Finset.Ioc 0 m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hr, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have hdiff_vM : ∑ p ∈ Finset.Ioc (L₁ - 1) U₁, ArithmeticFunction.vonMangoldt p =
      (∑ p ∈ Finset.range (U₁ + 1), ArithmeticFunction.vonMangoldt p) -
        (∑ p ∈ Finset.range ((L₁ - 1) + 1), ArithmeticFunction.vonMangoldt p) := by
    rw [← hIoc_rng U₁, ← hIoc_rng (L₁ - 1)]
    have huni : Finset.Ioc 0 U₁ = Finset.Ioc 0 (L₁ - 1) ∪ Finset.Ioc (L₁ - 1) U₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ioc 0 (L₁ - 1)) (Finset.Ioc (L₁ - 1) U₁) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by rw [Finset.mem_Ioc] at h1 h2; omega
    rw [huni, Finset.sum_union hdisj]; ring
  have hU_log : Real.log (2 * 1 * (U₁ : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have h1 : 2 * (1 : ℝ) * (U₁ : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : 2 * 1 * U₁ ≤ 4 * N)
    have hle := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * 1 * U₁)) h1
    rw [show 4 * (N : ℝ) = 2 * (2 * (N : ℝ)) by ring, Real.log_mul two_ne_zero (by positivity)] at hle
    linarith [Real.log_two_lt_d9]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
  have hL_log : Real.log (2 * 1 * ((L₁ - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have h1 : 2 * (1 : ℝ) * ((L₁ - 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : 2 * 1 * (L₁ - 1) ≤ 4 * N)
    have hle := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * 1 * (L₁ - 1))) h1
    rw [show 4 * (N : ℝ) = 2 * (2 * (N : ℝ)) by ring, Real.log_mul two_ne_zero h2N_pos.ne'] at hle
    linarith [Real.log_two_lt_d9]
  have hU_log_nn : 0 ≤ Real.log (2 * (1 : ℝ) * (U₁ : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * 1 * U₁))
  have hL_log_nn : 0 ≤ Real.log (2 * (1 : ℝ) * ((L₁ - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * 1 * (L₁ - 1)))
  have hgrh_diff : |∑ p ∈ Finset.Ioc (L₁ - 1) U₁, ArithmeticFunction.vonMangoldt p -
        ((U₁ - (L₁ - 1) : ℕ) : ℝ)| ≤
      2 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    have hcast_sub : ((U₁ - (L₁ - 1) : ℕ) : ℝ) = (U₁ : ℝ) - ((L₁ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hdiff_vM, hcast_sub]
    have hrew : (∑ p ∈ Finset.range (U₁ + 1), ArithmeticFunction.vonMangoldt p -
          ∑ p ∈ Finset.range (L₁ - 1 + 1), ArithmeticFunction.vonMangoldt p) -
          ((U₁ : ℝ) - ((L₁ - 1 : ℕ) : ℝ)) =
        (∑ p ∈ Finset.range (U₁ + 1), ArithmeticFunction.vonMangoldt p - (U₁ : ℝ)) -
        (∑ p ∈ Finset.range (L₁ - 1 + 1), ArithmeticFunction.vonMangoldt p - ((L₁ - 1 : ℕ) : ℝ)) := by ring
    rw [hrew]
    have hsq_L : Real.sqrt ((L₁ - 1 : ℕ) : ℝ) ≤ Real.sqrt (U₁ : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : L₁ - 1 ≤ U₁))
    have hC_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
    have hgrh_U' : |∑ p ∈ Finset.range (U₁ + 1), ArithmeticFunction.vonMangoldt p - (U₁ : ℝ)| ≤
        inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
      hgrh_U.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU_log_nn hU_log 2)
        (mul_nonneg hC_nn (Real.sqrt_nonneg _)))
    have hgrh_L' : |∑ p ∈ Finset.range (L₁ - 1 + 1), ArithmeticFunction.vonMangoldt p - ((L₁ - 1 : ℕ) : ℝ)| ≤
        inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
      hgrh_L.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq_L hC_nn)
        (pow_le_pow_left₀ hL_log_nn hL_log 2) (by positivity) (mul_nonneg hC_nn (Real.sqrt_nonneg _)))
    exact (abs_sub _ _).trans (by linarith)
  have hpp_r : |∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
      ((if Nat.Prime p then Real.log (p : ℝ) else 0) - ArithmeticFunction.vonMangoldt p)| ≤
      4 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    rcases hU4 with hU4 | rfl
    · have hpp := prime_power_vonMangoldt_sum_le U₁ hU4
        (fun p => if p ∈ Finset.Ioc (L₁ - 1) U₁ then (1 : ℝ) else 0)
        1 zero_le_one (fun p _ => by split_ifs <;> norm_num)
      have heq_pp : ∑ p ∈ Finset.Ioc 0 U₁, (if ¬Nat.Prime p then
            ((ArithmeticFunction.vonMangoldt p * (if p ∈ Finset.Ioc (L₁ - 1) U₁ then (1 : ℝ) else 0) : ℝ) : ℂ) else 0) =
          ((∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
            (ArithmeticFunction.vonMangoldt p - (if Nat.Prime p then Real.log (p : ℝ) else 0)) : ℝ) : ℂ) := by
        have hsub : Finset.Ioc (L₁ - 1) U₁ ⊆ Finset.Ioc 0 U₁ := Finset.Ioc_subset_Ioc_left (by omega)
        rw [Complex.ofReal_sum, ← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun p hp => ?_
          by_cases hpr : Nat.Prime p <;> simp [hp, hpr, ArithmeticFunction.vonMangoldt_apply_prime]
        · intro p _ hnp; split_ifs <;> simp [hnp]
      rw [heq_pp, Complex.norm_real, Real.norm_eq_abs, ← abs_neg] at hpp
      have hneg : -(∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
            (ArithmeticFunction.vonMangoldt p - (if Nat.Prime p then Real.log (p : ℝ) else 0))) =
          ∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
            ((if Nat.Prime p then Real.log (p : ℝ) else 0) - ArithmeticFunction.vonMangoldt p) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg] at hpp
      have hnl : ((Nat.log 2 U₁ + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
        have h2pow : (2 : ℝ) ^ (Nat.log 2 U₁ : ℝ) ≤ 2 * (N : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast (Nat.pow_log_le_self 2 (by omega : U₁ ≠ 0)).trans hU
        have h1 := Real.log_le_log (by positivity) h2pow
        rw [Real.log_rpow (by norm_num)] at h1
        have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        push_cast; nlinarith
      have hnsqrt : (Nat.sqrt U₁ : ℝ) ≤ Real.sqrt (U₁ : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact_mod_cast Nat.sqrt_le' U₁
      have hlogU : Real.log (U₁ : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
        have h2N_eq : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
        have := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < U₁)) (Nat.cast_le.mpr hU)
        rw [h2N_eq] at this; linarith
      have hlogU_nn : 0 ≤ Real.log (U₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U₁))
      have hr_bd : 1 * ((Nat.log 2 U₁ + 1 : ℕ) : ℝ) * (Nat.sqrt U₁ : ℝ) * Real.log (U₁ : ℝ) ≤
          2 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
        calc 1 * ((Nat.log 2 U₁ + 1 : ℕ) : ℝ) * (Nat.sqrt U₁ : ℝ) * Real.log (U₁ : ℝ)
            ≤ 1 * (2 * (Real.log (2 * (N : ℝ)) + 1)) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
              gcongr
          _ = 2 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      exact hpp.trans (hr_bd.trans (by nlinarith [Real.sqrt_nonneg (U₁ : ℝ), sq_nonneg (Real.log (2 * (N : ℝ)) + 1)]))
    · have hL3_eq : L₁ = 3 := by omega
      subst hL3_eq
      have hIoc3 : Finset.Ioc (3 - 1) 3 = {3} := by decide
      rw [hIoc3, Finset.sum_singleton, if_pos (by decide : Nat.Prime 3),
        ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3), sub_self, abs_zero]
      positivity
  have hlog_eq : ∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter Nat.Prime, Real.log (p : ℝ) =
      ∑ p ∈ Finset.Ioc (L₁ - 1) U₁, if Nat.Prime p then Real.log (p : ℝ) else 0 :=
    Finset.sum_filter _ _
  rw [hlog_eq]
  have hsplit : (∑ p ∈ Finset.Ioc (L₁ - 1) U₁, if Nat.Prime p then Real.log (p : ℝ) else 0) - ((U₁ - (L₁ - 1) : ℕ) : ℝ) =
      (∑ p ∈ Finset.Ioc (L₁ - 1) U₁, ((if Nat.Prime p then Real.log (p : ℝ) else 0) - ArithmeticFunction.vonMangoldt p)) +
      (∑ p ∈ Finset.Ioc (L₁ - 1) U₁, ArithmeticFunction.vonMangoldt p - ((U₁ - (L₁ - 1) : ℕ) : ℝ)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by
    calc _ ≤ 4 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
            2 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := add_le_add hpp_r hgrh_diff
      _ ≤ _ := by
          have hC := inps.grh_C_pos.le
          have hs := Real.sqrt_nonneg (U₁ : ℝ)
          have hL := sq_nonneg (Real.log (2 * (N : ℝ)) + 1)
          have hsL : 0 ≤ Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := mul_nonneg hs hL
          linarith only [mul_le_mul_of_nonneg_right (by linarith : 4 + 2 * inps.grh_C ≤ 6 * inps.grh_C + 4) hsL])

lemma grh_box_conv_ap_sum (inps : ChenGrhInputs.{0, 0})
    (M L₁ U₁ Q R₀ : ℕ) (hM : 1 ≤ M) (hL3 : 3 ≤ L₁) (hLU : L₁ ≤ U₁)
    (hQ : 1 ≤ Q) (hR0 : 1 ≤ R₀) (hR0Q : R₀ ≤ Q)
    (α : ℕ → ℝ) (hα : ∀ m, |α m| ≤ 2) :
    ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
      ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
        ‖∑ n ∈ Finset.Icc 1 (M * U₁),
          (Taske724d7d203de1af512de02c5_convSeq α
            (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖ ≤
      2 * ((1 + Real.log (Q : ℝ)) ^ 2 * ((Nat.log 2 Q : ℝ) + 1) *
        (Real.sqrt (2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ)) *
            (2 * (R₀ : ℝ) *
              (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                  4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
                Real.log ((L₁ - 1 : ℕ) : ℝ)) +
              (Nat.log 2 Q : ℝ) + 2) +
          Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
              4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
              16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) *
            Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - L₁ + 1 : ℕ) : ℝ))) := by
  have hα2 : ∀ m, |α m / 2| ≤ 1 := fun m => by rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith [hα m]
  have hgrh := inps.grh_triple_twisted M L₁ U₁ Q R₀ hM hL3 hLU hQ hR0 hR0Q (fun m => α m / 2) hα2
  have hrew_seq : ∀ n : ℕ, Taske724d7d203de1af512de02c5_convSeq α
      (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n =
      2 * Taske724d7d203de1af512de02c5_convSeq (fun m => α m / 2)
        (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n := fun n => by
    unfold Taske724d7d203de1af512de02c5_convSeq
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have hlhs_eq : (∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
        ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
          ‖∑ n ∈ Finset.Icc 1 (M * U₁),
            (Taske724d7d203de1af512de02c5_convSeq α
              (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖) =
      2 * ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
        ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
          ‖∑ n ∈ Finset.Icc 1 (M * U₁),
            (Taske724d7d203de1af512de02c5_convSeq (fun m => α m / 2)
              (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖ := by
    have hper_q : ∀ q : ℕ,
        (1 / (q.totient : ℝ)) * ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
          ‖∑ n ∈ Finset.Icc 1 (M * U₁),
            (Taske724d7d203de1af512de02c5_convSeq α
              (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖ =
        2 * ((1 / (q.totient : ℝ)) * ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
          ‖∑ n ∈ Finset.Icc 1 (M * U₁),
            (Taske724d7d203de1af512de02c5_convSeq (fun m => α m / 2)
              (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖) := fun q => by
      have hterm : ∀ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
          ‖∑ n ∈ Finset.Icc 1 (M * U₁),
            (Taske724d7d203de1af512de02c5_convSeq α
              (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖ =
          2 * ‖∑ n ∈ Finset.Icc 1 (M * U₁),
            (Taske724d7d203de1af512de02c5_convSeq (fun m => α m / 2)
              (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖ := fun χ _ => by
        have hsum_c : (∑ n ∈ Finset.Icc 1 (M * U₁),
              (Taske724d7d203de1af512de02c5_convSeq α
                (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)) =
            (2 : ℂ) * ∑ n ∈ Finset.Icc 1 (M * U₁),
              (Taske724d7d203de1af512de02c5_convSeq (fun m => α m / 2)
                (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
          rw [hrew_seq n, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
        rw [hsum_c, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
    rw [Finset.sum_congr rfl (fun q _ => hper_q q), ← Finset.mul_sum]
  rw [hlhs_eq]; exact mul_le_mul_of_nonneg_left hgrh zero_le_two


lemma norm_Ex_sub_one_le_two_pi (x : ℝ) : ‖Ex x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold Ex
  rw [mul_comm (_ : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := 2 * Real.pi * x / 2)) (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring, abs_mul, abs_of_pos Real.pi_pos]
  ring_nf; rfl

lemma major_arc_interval_partition (N q₀ : ℕ) (β : ℝ)
    (hN100 : 100 ≤ N) (hNcut_lt : N_cut N < 2 * N - 2)
    (hq0_pos : 0 < q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N)
    (hQ_2N : (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ))
    (hQ2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ))
    (hNc_le : N_cut N ≤ N)
    (hβ : |β| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ))) :
    let T := Nat.floor ((2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ)) + 1
    let W := 2 * N - 2 - N_cut N
    let step := (W + T - 1) / T
    let L_t : ℕ → ℕ := fun t => N_cut N + min W (t * step)
    let U_t : ℕ → ℕ := fun t => N_cut N + min W ((t + 1) * step)
    0 < step ∧
    Finset.Ioc (N_cut N) (2 * N - 2) = (Finset.range T).biUnion (fun t => Finset.Ioc (L_t t) (U_t t)) ∧
    Set.PairwiseDisjoint (Finset.range T : Set ℕ) (fun t => Finset.Ioc (L_t t) (U_t t)) ∧
    (∀ t ∈ Finset.range T, L_t t ≤ U_t t ∧ N_cut N ≤ L_t t ∧ U_t t ≤ 2 * N - 2) ∧
    (∀ t ∈ Finset.range T, ((U_t t - L_t t : ℕ) : ℝ) ≤ 2 * (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) + 1) ∧
    ((T : ℝ) * (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (18 / 10000 : ℝ) + (q₀ : ℝ)) ∧
    (∀ t ∈ Finset.range T, ∀ p ∈ Finset.Ioc (L_t t) (U_t t),
      ‖Ex (β * (p : ℝ)) - Ex (β * (U_t t : ℝ))‖ ≤ 100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) := by
  intro T W step L_t U_t
  have hT_pos : 0 < T := Nat.succ_pos _
  have hW_pos : 0 < W := by dsimp [W]; omega
  have hstep_pos : 0 < step := Nat.div_pos (by omega) hT_pos
  have hTstep : W ≤ T * step := by
    have hmod : (W + T - 1) % T < T := Nat.mod_lt _ hT_pos
    have hdiv := Nat.div_add_mod (W + T - 1) T
    dsimp [step]; omega
  have huni : Finset.Ioc (N_cut N) (2 * N - 2) =
      (Finset.range T).biUnion (fun t => Finset.Ioc (L_t t) (U_t t)) := by
    ext p
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hp1, hp2⟩
      let d := p - N_cut N
      have hd1 : 1 ≤ d := by omega
      have hdW : d ≤ W := by dsimp [W]; omega
      let t := (d - 1) / step
      have hdm_t : t * step + (d - 1) % step = d - 1 := by
        have h := Nat.div_add_mod (d - 1) step
        dsimp [t]; rw [Nat.mul_comm] at h; exact h
      have hm_t : (d - 1) % step < step := Nat.mod_lt _ hstep_pos
      have ht_step : t * step < d := by omega
      have hdt : d ≤ (t + 1) * step := by
        have heq : (t + 1) * step = t * step + step := by ring
        omega
      have ht_lt : t < T := by
        by_contra hge
        have : T * step ≤ t * step := Nat.mul_le_mul_right step (by omega)
        omega
      refine ⟨t, ht_lt, ?_, ?_⟩
      · dsimp [L_t]; have : min W (t * step) ≤ t * step := min_le_right _ _; omega
      · dsimp [U_t]
        rcases le_total W ((t + 1) * step) with hw | hw
        · rw [min_eq_left hw]; dsimp [W] at *; omega
        · rw [min_eq_right hw]; omega
    · rintro ⟨t, _, hp1, hp2⟩
      dsimp [L_t, U_t] at hp1 hp2
      have h1 : N_cut N ≤ N_cut N + min W (t * step) := Nat.le_add_right _ _
      have h2 : N_cut N + min W ((t + 1) * step) ≤ N_cut N + W := Nat.add_le_add_left (min_le_left _ _) _
      dsimp [W] at h2; omega
  have hdisj : Set.PairwiseDisjoint (Finset.range T : Set ℕ) (fun t => Finset.Ioc (L_t t) (U_t t)) := by
    intro t₁ _ t₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ioc.mp hp1
    have h2 := Finset.mem_Ioc.mp hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : min W ((t₁ + 1) * step) ≤ min W (t₂ * step) :=
        min_le_min le_rfl (Nat.mul_le_mul_right step (by omega))
      dsimp [L_t, U_t] at h1 h2; omega
    · have hm : min W ((t₂ + 1) * step) ≤ min W (t₁ * step) :=
        min_le_min le_rfl (Nat.mul_le_mul_right step (by omega))
      dsimp [L_t, U_t] at h1 h2; omega
  have hbounds : ∀ t ∈ Finset.range T, L_t t ≤ U_t t ∧ N_cut N ≤ L_t t ∧ U_t t ≤ 2 * N - 2 := fun t _ => by
    dsimp [L_t, U_t, W]
    have hmin1 : min (2 * N - 2 - N_cut N) (t * step) ≤ min (2 * N - 2 - N_cut N) ((t + 1) * step) :=
      min_le_min le_rfl (Nat.mul_le_mul_right step (by omega))
    have hmin2 : min (2 * N - 2 - N_cut N) ((t + 1) * step) ≤ 2 * N - 2 - N_cut N := min_le_left _ _
    omega
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hq0_posR : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq0_pos
  have hT_gt : (2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ) ≤ (T : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ))
    dsimp [T]; push_cast; linarith
  have hlen : ∀ t ∈ Finset.range T,
      ((U_t t - L_t t : ℕ) : ℝ) ≤ 2 * (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) + 1 := fun t _ => by
    have hdiff_n : U_t t - L_t t ≤ step := by
      dsimp [L_t, U_t]
      rcases le_total W (t * step) with h1 | h1
      · have h2 : W ≤ (t + 1) * step := h1.trans (Nat.mul_le_mul_right step (by omega))
        rw [min_eq_left h1, min_eq_left h2]; omega
      · rw [min_eq_right h1, Nat.add_sub_add_left]
        have hmin : min W ((t + 1) * step) ≤ (t + 1) * step := min_le_right _ _
        have heq : (t + 1) * step = t * step + step := by ring
        calc min W ((t + 1) * step) - t * step
            ≤ (t + 1) * step - t * step := Nat.sub_le_sub_right hmin _
          _ = step := by rw [heq, Nat.add_sub_cancel_left]
    have hstep_le : (step : ℝ) ≤ (W : ℝ) / (T : ℝ) + 1 := by
      have hdiv : (step : ℝ) ≤ ((W + T - 1 : ℕ) : ℝ) / (T : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hT_pos)]
        exact_mod_cast Nat.div_mul_le_self (W + T - 1) T
      have hW_r : ((W + T - 1 : ℕ) : ℝ) ≤ (W : ℝ) + (T : ℝ) := by
        exact_mod_cast (by omega : W + T - 1 ≤ W + T)
      have h1 : ((W + T - 1 : ℕ) : ℝ) / (T : ℝ) ≤ (W : ℝ) / (T : ℝ) + 1 := by
        calc ((W + T - 1 : ℕ) : ℝ) / (T : ℝ) ≤ ((W : ℝ) + (T : ℝ)) / (T : ℝ) :=
              div_le_div_of_nonneg_right hW_r (Nat.cast_nonneg _)
          _ = (W : ℝ) / (T : ℝ) + (T : ℝ) / (T : ℝ) := add_div _ _ _
          _ = (W : ℝ) / (T : ℝ) + 1 := by rw [div_self (Nat.cast_ne_zero.mpr hT_pos.ne')]
      exact hdiv.trans h1
    have hW_2N : (W : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by dsimp [W]; omega : W ≤ 2 * N)
    have hWT : (W : ℝ) / (T : ℝ) ≤ (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hT_pos)]
      calc (W : ℝ) ≤ 2 * (N : ℝ) := hW_2N
        _ = (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (18 / 10000 : ℝ) := by
            rw [← Real.rpow_add h2Npos, show (1 - 18 / 10000 : ℝ) + 18 / 10000 = 1 by ring, Real.rpow_one]
        _ = (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) * ((2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ)) := by
            field_simp [hq0_posR.ne']
        _ ≤ (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) * (T : ℝ) := by gcongr
    have hle_2 : (U_t t - L_t t : ℕ) ≤ step := hdiff_n
    calc ((U_t t - L_t t : ℕ) : ℝ) ≤ (step : ℝ) := Nat.cast_le.mpr hle_2
      _ ≤ (W : ℝ) / (T : ℝ) + 1 := hstep_le
      _ ≤ 2 * (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) + 1 := by
          linarith [show 0 ≤ (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) by positivity]
  have hTq0 : (T : ℝ) * (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (18 / 10000 : ℝ) + (q₀ : ℝ) := by
    have hfl : (Nat.floor ((2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ)) : ℝ) ≤
        (2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ) := Nat.floor_le (by positivity)
    have hT_le : (T : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ) + 1 := by
      dsimp [T]; push_cast; linarith
    calc (T : ℝ) * (q₀ : ℝ) ≤ ((2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ) + 1) * (q₀ : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (18 / 10000 : ℝ) + (q₀ : ℝ) := by field_simp [hq0_posR.ne']
      _ ≤ 2 * (2 * (N : ℝ)) ^ (18 / 10000 : ℝ) + (q₀ : ℝ) := by linarith [Real.rpow_nonneg h2Npos.le (18 / 10000 : ℝ)]
  have hphase : ∀ t ∈ Finset.range T, ∀ p ∈ Finset.Ioc (L_t t) (U_t t),
      ‖Ex (β * (p : ℝ)) - Ex (β * (U_t t : ℝ))‖ ≤ 100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) := by
    intro t ht p hp
    have hp_m := Finset.mem_Ioc.mp hp
    have hdiff_eq : Ex (β * (p : ℝ)) - Ex (β * (U_t t : ℝ)) =
        Ex (β * (U_t t : ℝ)) * (Ex (β * ((p : ℝ) - (U_t t : ℝ))) - 1) := by
      have hadd : Ex (β * (U_t t : ℝ)) * Ex (β * ((p : ℝ) - (U_t t : ℝ))) = Ex (β * (p : ℝ)) := by
        rw [← Ex_add]; congr 1; ring
      rw [mul_sub, mul_one, hadd]
    rw [hdiff_eq, norm_mul, norm_Ex, one_mul]
    have hpi := norm_Ex_sub_one_le_two_pi (β * ((p : ℝ) - (U_t t : ℝ)))
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hp_m.2)), neg_sub] at hpi
    have hUp : (U_t t : ℝ) - (p : ℝ) ≤ ((U_t t - L_t t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hbounds t ht).1]; linarith [show (L_t t : ℝ) ≤ (p : ℝ) from Nat.cast_le.mpr hp_m.1.le]
    have hlen_le : ((U_t t - L_t t : ℕ) : ℝ) ≤ 3 * (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) := by
      have h1 := hlen t ht
      have h2 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq0_pos
      have h3 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      have h4 : (1 : ℝ) ≤ (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) := one_le_mul_of_one_le_of_one_le h2 h3
      linarith
    have hQ_le : (ChenBridge.Q_width N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
      have hfl := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (17 / 10000 : ℝ))
      change (ChenBridge.Q_width N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 at hfl
      have h1 : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]) (by norm_num)
      have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    have hβ_le : |β| ≤ 4 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) / ((q₀ : ℝ) * (2 * (N : ℝ))) := by
      calc |β| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ)) := hβ
        _ = 2 * (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (2 * (N : ℝ))) := by field_simp
        _ ≤ 2 * (2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) / ((q₀ : ℝ) * (2 * (N : ℝ))) := by gcongr
        _ = 4 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) / ((q₀ : ℝ) * (2 * (N : ℝ))) := by ring
    have hmul_b : |β| * ((U_t t : ℝ) - (p : ℝ)) ≤
        (4 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) / ((q₀ : ℝ) * (2 * (N : ℝ)))) *
          (3 * (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ)) :=
      mul_le_mul hβ_le (hUp.trans hlen_le)
        (by linarith [show (p : ℝ) ≤ (U_t t : ℝ) from Nat.cast_le.mpr hp_m.2])
        (div_nonneg (by positivity) (mul_nonneg hq0_posR.le h2Npos.le))
    have hsimp_r : (4 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) / ((q₀ : ℝ) * (2 * (N : ℝ)))) *
          (3 * (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ)) =
        12 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) := by
      have hrp : (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) / (2 * (N : ℝ)) =
          (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) := by
        rw [← Real.rpow_add h2Npos, show (17 / 10000 : ℝ) + (1 - 18 / 10000 : ℝ) = 1 + (-1 / 10000 : ℝ) by ring,
          Real.rpow_add h2Npos, Real.rpow_one]
        field_simp [h2Npos.ne']
      calc (4 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) / ((q₀ : ℝ) * (2 * (N : ℝ)))) *
            (3 * (q₀ : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ))
          = 12 * ((2 * (N : ℝ)) ^ (17 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 18 / 10000 : ℝ) / (2 * (N : ℝ))) := by
            field_simp [hq0_posR.ne', h2Npos.ne']; ring
        _ = 12 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) := by rw [hrp]
    rw [hsimp_r] at hmul_b
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hY_nn : 0 ≤ (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) := Real.rpow_nonneg h2Npos.le _
    calc ‖Ex (β * ((p : ℝ) - (U_t t : ℝ))) - 1‖
        ≤ 2 * Real.pi * (|β| * ((U_t t : ℝ) - (p : ℝ))) := hpi
      _ ≤ 2 * Real.pi * (12 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_b (by positivity)
      _ = (2 * Real.pi) * (12 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) := by ring
      _ ≤ (2 * 4) * (12 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith [hpi4]) (by positivity)
      _ = 96 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) := by ring
      _ ≤ 100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) hY_nn
  exact ⟨hstep_pos, huni, hdisj, hbounds, hlen, hTq0, hphase⟩

lemma major_arc_block_phase_reduce
    (N q₀ : ℕ) (a : ℤ) (β : ℝ) (f : ℕ → ℝ)
    (hN100 : 100 ≤ N) (hNcut_lt : N_cut N < 2 * N - 2)
    (hq0_pos : 0 < q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N)
    (hQ_2N : (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ))
    (hQ2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ))
    (hNc_le : N_cut N ≤ N)
    (hβ : |β| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ))) :
    let T := Nat.floor ((2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ)) + 1
    let W := 2 * N - 2 - N_cut N
    let step := (W + T - 1) / T
    let L_t : ℕ → ℕ := fun t => N_cut N + min W (t * step)
    let U_t : ℕ → ℕ := fun t => N_cut N + min W ((t + 1) * step)
    ‖∑ p ∈ Finset.Ioc (N_cut N) (2 * N),
        (f p : ℂ) * Ex (((a : ℝ) / (q₀ : ℝ) + β) * (p : ℝ))‖ ≤
      (∑ t ∈ Finset.range T, ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t),
          (f p : ℂ) * Ex (((a : ℝ) / (q₀ : ℝ)) * (p : ℝ))‖) +
      (∑ p ∈ Finset.Ioc (N_cut N) (2 * N), |f p|) * (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) +
      |f (2 * N - 1)| + |f (2 * N)| := by
  intro T W step L_t U_t
  obtain ⟨_, huni, hdisj, _, _, _, hphase⟩ :=
    major_arc_interval_partition N q₀ β hN100 hNcut_lt hq0_pos hq0_le hQ_2N hQ2 hNc_le hβ
  let φ : ℕ → ℂ := fun p => (f p : ℂ) * Ex (((a : ℝ) / (q₀ : ℝ) + β) * (p : ℝ))
  let ψ : ℕ → ℂ := fun p => (f p : ℂ) * Ex (((a : ℝ) / (q₀ : ℝ)) * (p : ℝ))
  have hblk : ∀ t ∈ Finset.range T,
      ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), φ p‖ ≤
        ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p‖ +
        (∑ p ∈ Finset.Ioc (L_t t) (U_t t), |f p|) * (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) := by
    intro t ht
    have hsplit : ∑ p ∈ Finset.Ioc (L_t t) (U_t t), φ p =
        Ex (β * (U_t t : ℝ)) * (∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p) +
        ∑ p ∈ Finset.Ioc (L_t t) (U_t t),
          ψ p * (Ex (β * (p : ℝ)) - Ex (β * (U_t t : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : Ex (((a : ℝ) / (q₀ : ℝ) + β) * (p : ℝ)) =
          Ex (((a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) * Ex (β * (p : ℝ)) := by
        rw [← Ex_add]; congr 1; ring
      dsimp only [φ, ψ]
      rw [h1]; ring
    have hA : ‖Ex (β * (U_t t : ℝ)) * (∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p)‖ =
        ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p‖ := by
      rw [norm_mul, norm_Ex, one_mul]
    have hB : ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t),
          ψ p * (Ex (β * (p : ℝ)) - Ex (β * (U_t t : ℝ)))‖ ≤
        (∑ p ∈ Finset.Ioc (L_t t) (U_t t), |f p|) * (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p ∈ Finset.Ioc (L_t t) (U_t t),
              ‖ψ p * (Ex (β * (p : ℝ)) - Ex (β * (U_t t : ℝ)))‖
          = ∑ p ∈ Finset.Ioc (L_t t) (U_t t),
              |f p| * ‖Ex (β * (p : ℝ)) - Ex (β * (U_t t : ℝ))‖ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            dsimp only [ψ]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]
        _ ≤ ∑ p ∈ Finset.Ioc (L_t t) (U_t t),
              |f p| * (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hphase t ht p hp) (abs_nonneg _)
        _ = (∑ p ∈ Finset.Ioc (L_t t) (U_t t), |f p|) *
              (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) := by
            rw [← Finset.sum_mul]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [hA]
    linarith
  have hmain : ‖∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), φ p‖ ≤
      (∑ t ∈ Finset.range T, ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p‖) +
      (∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), |f p|) *
        (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) := by
    have hmain_lhs : ∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), φ p =
        ∑ t ∈ Finset.range T, ∑ p ∈ Finset.Ioc (L_t t) (U_t t), φ p := by
      rw [huni, Finset.sum_biUnion hdisj]
    rw [hmain_lhs]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t ∈ Finset.range T, ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), φ p‖
        ≤ ∑ t ∈ Finset.range T, (‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p‖ +
            (∑ p ∈ Finset.Ioc (L_t t) (U_t t), |f p|) *
              (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ))) := Finset.sum_le_sum hblk
      _ = (∑ t ∈ Finset.range T, ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p‖) +
          (∑ t ∈ Finset.range T, ∑ p ∈ Finset.Ioc (L_t t) (U_t t), |f p|) *
            (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = (∑ t ∈ Finset.range T, ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p‖) +
          (∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), |f p|) *
            (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) := by
          have hsum_eq : ∑ t ∈ Finset.range T, ∑ p ∈ Finset.Ioc (L_t t) (U_t t), |f p| =
              ∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), |f p| := by
            rw [← Finset.sum_biUnion hdisj, huni]
          rw [hsum_eq]
  have hIoc : Finset.Ioc (N_cut N) (2 * N) =
      insert (2 * N) (insert (2 * N - 1) (Finset.Ioc (N_cut N) (2 * N - 2))) := by
    ext p; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hn1 : 2 * N ∉ insert (2 * N - 1) (Finset.Ioc (N_cut N) (2 * N - 2)) := by
    simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
  have hn2 : 2 * N - 1 ∉ Finset.Ioc (N_cut N) (2 * N - 2) := by
    simp only [Finset.mem_Ioc]; omega
  have hsum_le : ∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), |f p| ≤
      ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), |f p| := by
    rw [hIoc, Finset.sum_insert hn1, Finset.sum_insert hn2]
    linarith [abs_nonneg (f (2 * N)), abs_nonneg (f (2 * N - 1))]
  have hN1 : ‖φ (2 * N)‖ = |f (2 * N)| := by
    dsimp only [φ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]
  have hN2 : ‖φ (2 * N - 1)‖ = |f (2 * N - 1)| := by
    dsimp only [φ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]
  have hL : ‖∑ p ∈ Finset.Ioc (N_cut N) (2 * N), φ p‖ ≤
      |f (2 * N)| + |f (2 * N - 1)| + ‖∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), φ p‖ := by
    rw [hIoc, Finset.sum_insert hn1, Finset.sum_insert hn2]
    have h' : ‖φ (2 * N - 1) + ∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), φ p‖ ≤
        |f (2 * N - 1)| + ‖∑ p ∈ Finset.Ioc (N_cut N) (2 * N - 2), φ p‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [hN2]
    refine (norm_add_le _ _).trans ?_
    rw [hN1]
    linarith
  have hmul_le := mul_le_mul_of_nonneg_right hsum_le
    (by positivity : (0 : ℝ) ≤ 100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ))
  have hgoal : ‖∑ p ∈ Finset.Ioc (N_cut N) (2 * N), φ p‖ ≤
      (∑ t ∈ Finset.range T, ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t), ψ p‖) +
      (∑ p ∈ Finset.Ioc (N_cut N) (2 * N), |f p|) * (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) +
      |f (2 * N - 1)| + |f (2 * N)| := by
    linarith [hL, hmain, hmul_le]
  exact hgoal

lemma grh_prime_count_ap_Ioc_le (inps : ChenGrhInputs.{0, 0}) (L₁ U₁ q a : ℕ)
    (hL3 : 3 ≤ L₁) (hLU : L₁ ≤ U₁) (hq : 0 < q) (ha : Nat.Coprime a q) :
    |∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => Nat.Prime p ∧ p % q = a % q), Real.log (p : ℝ) -
        ((U₁ - (L₁ - 1) : ℕ) : ℝ) / (q.totient : ℝ)| ≤
      (6 * inps.grh_C + 4) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := by
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hU3R : (3 : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast hL3.trans hLU
  have hU_pos : (0 : ℝ) < (U₁ : ℝ) := by positivity
  have hlogU_nn : 0 ≤ Real.log (U₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U₁))
  have h2qU_pos : (0 : ℝ) < 2 * (q : ℝ) * (U₁ : ℝ) := by positivity
  have hlogU_le : Real.log (U₁ : ℝ) ≤ Real.log (2 * (q : ℝ) * (U₁ : ℝ)) :=
    Real.log_le_log hU_pos (by nlinarith)
  have h2qU1 : 1 ≤ Real.log (2 * (q : ℝ) * (U₁ : ℝ)) := by
    have h6 : (6 : ℝ) ≤ 2 * (q : ℝ) * (U₁ : ℝ) := by nlinarith
    have hlog6 : 1 ≤ Real.log 6 := by
      have h63 : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have h32 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
      linarith [Real.log_two_gt_d9]
    exact hlog6.trans (Real.log_le_log (by norm_num) h6)
  have h2qL_pos : (0 : ℝ) < 2 * (q : ℝ) * ((L₁ - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega : 0 < 2) hq) (by omega : 0 < L₁ - 1)
  have h2qL_ge1 : (1 : ℝ) ≤ 2 * (q : ℝ) * ((L₁ - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ L₁ - 1 := by omega
    have h2 : 1 ≤ 2 * q := by omega
    exact_mod_cast (Nat.mul_le_mul h2 h1 : 1 * 1 ≤ 2 * q * (L₁ - 1))
  have h2qL_log : Real.log (2 * (q : ℝ) * ((L₁ - 1 : ℕ) : ℝ)) ≤ Real.log (2 * (q : ℝ) * (U₁ : ℝ)) := by
    apply Real.log_le_log h2qL_pos
    have : ((L₁ - 1 : ℕ) : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast (by omega)
    nlinarith
  have h2qL_nn : 0 ≤ Real.log (2 * (q : ℝ) * ((L₁ - 1 : ℕ) : ℝ)) := Real.log_nonneg h2qL_ge1
  have hgrh_U := inps.grh_prog q a U₁ hq ha (by omega)
  have hgrh_L := inps.grh_prog q a (L₁ - 1) hq ha (by omega)
  have hIoc_rng : ∀ m : ℕ,
      ∑ k ∈ (Finset.Ioc 0 m).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k := fun m => by
    have hr : Finset.range (m + 1) = insert 0 (Finset.Ioc 0 m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hr, Finset.filter_insert]
    split_ifs
    · rw [Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    · rfl
  have hdiff_vM : ∑ k ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k =
      (∑ k ∈ (Finset.range (U₁ + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ (Finset.range ((L₁ - 1) + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) := by
    rw [← hIoc_rng U₁, ← hIoc_rng (L₁ - 1)]
    have huni : Finset.Ioc 0 U₁ = Finset.Ioc 0 (L₁ - 1) ∪ Finset.Ioc (L₁ - 1) U₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Ioc 0 (L₁ - 1)) (Finset.Ioc (L₁ - 1) U₁) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by rw [Finset.mem_Ioc] at h1 h2; omega
    have hdisj' : Disjoint ((Finset.Ioc 0 (L₁ - 1)).filter (fun k => k % q = a % q))
        ((Finset.Ioc (L₁ - 1) U₁).filter (fun k => k % q = a % q)) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rw [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
    rw [huni, Finset.filter_union, Finset.sum_union hdisj']
    ring
  have hgrh_diff : |∑ k ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k - ((U₁ - (L₁ - 1) : ℕ) : ℝ) / (q.totient : ℝ)| ≤
      2 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := by
    have hcast_sub : ((U₁ - (L₁ - 1) : ℕ) : ℝ) = (U₁ : ℝ) - ((L₁ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hdiff_vM, hcast_sub]
    have hrew : (∑ k ∈ (Finset.range (U₁ + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k -
          ∑ k ∈ (Finset.range ((L₁ - 1) + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) -
          ((U₁ : ℝ) - ((L₁ - 1 : ℕ) : ℝ)) / (q.totient : ℝ) =
        (∑ k ∈ (Finset.range (U₁ + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k -
          (U₁ : ℝ) / (q.totient : ℝ)) -
        (∑ k ∈ (Finset.range ((L₁ - 1) + 1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k -
          ((L₁ - 1 : ℕ) : ℝ) / (q.totient : ℝ)) := by ring
    rw [hrew]
    have hsq_L : Real.sqrt ((L₁ - 1 : ℕ) : ℝ) ≤ Real.sqrt (U₁ : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : L₁ - 1 ≤ U₁))
    have hC_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
    have hgrh_L' : |∑ k ∈ (Finset.range ((L₁ - 1) + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k - ((L₁ - 1 : ℕ) : ℝ) / (q.totient : ℝ)| ≤
        inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 :=
      hgrh_L.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq_L hC_nn)
        (pow_le_pow_left₀ h2qL_nn h2qL_log 2) (by positivity) (mul_nonneg hC_nn (Real.sqrt_nonneg _)))
    exact (abs_sub _ _).trans (by
      calc _ ≤ inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 +
              inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := add_le_add
              hgrh_U hgrh_L'
        _ = 2 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := by ring)
  have hpp_r : |∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
      (if ¬Nat.Prime p ∧ p % q = a % q then ArithmeticFunction.vonMangoldt p else 0)| ≤
      4 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := by
    by_cases hU4 : 4 ≤ U₁
    · let B : ℕ → ℝ := fun n => if n ∈ Finset.Ioc (L₁ - 1) U₁ ∧ n % q = a % q then (1 : ℝ) else 0
      have hpp := prime_power_vonMangoldt_sum_le U₁ hU4 B 1 zero_le_one
        (fun _ _ => by dsimp only [B]; split_ifs <;> norm_num)
      have heq : ∑ n ∈ Finset.Ioc 0 U₁, (if ¬Nat.Prime n then
            ((ArithmeticFunction.vonMangoldt n * B n : ℝ) : ℂ) else 0) =
          ((∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
            (if ¬Nat.Prime p ∧ p % q = a % q then ArithmeticFunction.vonMangoldt p else 0) : ℝ) : ℂ) := by
        have hsub : Finset.Ioc (L₁ - 1) U₁ ⊆ Finset.Ioc 0 U₁ := Finset.Ioc_subset_Ioc_left (by omega)
        rw [Complex.ofReal_sum, ← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun n hn => ?_
          by_cases hpr : Nat.Prime n
          · simp [hpr]
          · by_cases hm : n % q = a % q
            · have hB1 : B n = 1 := by dsimp only [B]; rw [if_pos ⟨hn, hm⟩]
              simp [hpr, hm, hB1]
            · have hB0 : B n = 0 := by dsimp only [B]; rw [if_neg (fun h => hm h.2)]
              simp [hpr, hm, hB0]
        · intro n _ hnp
          by_cases hpr : Nat.Prime n
          · simp [hpr]
          · have hB0 : B n = 0 := by dsimp only [B]; rw [if_neg (fun h => hnp h.1)]
            simp [hpr, hB0]
      rw [heq, Complex.norm_real, Real.norm_eq_abs] at hpp
      have hnl : ((Nat.log 2 U₁ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 * (q : ℝ) * (U₁ : ℝ)) := by
        have h2pow : (2 : ℝ) ^ (Nat.log 2 U₁ : ℝ) ≤ (U₁ : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega : U₁ ≠ 0)
        have h1 := Real.log_le_log (by positivity) h2pow
        rw [Real.log_rpow (by norm_num)] at h1
        have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hx_nn : (0 : ℝ) ≤ (Nat.log 2 U₁ : ℝ) := Nat.cast_nonneg _
        push_cast
        nlinarith
      have hnsqrt : (Nat.sqrt U₁ : ℝ) ≤ Real.sqrt (U₁ : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact_mod_cast Nat.sqrt_le' U₁
      calc |∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
              (if ¬Nat.Prime p ∧ p % q = a % q then ArithmeticFunction.vonMangoldt p else 0)|
          ≤ 1 * ((Nat.log 2 U₁ + 1 : ℕ) : ℝ) * (Nat.sqrt U₁ : ℝ) * Real.log (U₁ : ℝ) := hpp
        _ = ((Nat.log 2 U₁ + 1 : ℕ) : ℝ) * (Nat.sqrt U₁ : ℝ) * Real.log (U₁ : ℝ) := by ring
        _ ≤ (3 * Real.log (2 * (q : ℝ) * (U₁ : ℝ))) * Real.sqrt (U₁ : ℝ) *
              Real.log (2 * (q : ℝ) * (U₁ : ℝ)) :=
            mul_le_mul (mul_le_mul hnl hnsqrt (by positivity) (by positivity)) hlogU_le
              hlogU_nn (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        _ = 3 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := by ring
        _ ≤ 4 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := by gcongr; norm_num
    · have hU3 : U₁ = 3 := by omega
      have hL3' : L₁ = 3 := by omega
      subst hU3; subst hL3'
      have hIoc3 : Finset.Ioc (3 - 1) 3 = {3} := by decide
      rw [hIoc3, Finset.sum_singleton,
        if_neg (fun h : ¬Nat.Prime 3 ∧ 3 % q = a % q => h.1 (by decide : Nat.Prime 3)), abs_zero]
      have hL : 0 ≤ Real.log (2 * (q : ℝ) * ((3 : ℕ) : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * q * 3))
      positivity
  have hlog_eq : ∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => Nat.Prime p ∧ p % q = a % q), Real.log (p : ℝ) =
      ∑ p ∈ Finset.Ioc (L₁ - 1) U₁, if Nat.Prime p ∧ p % q = a % q then Real.log (p : ℝ) else 0 :=
    Finset.sum_filter _ _
  have hΛ_eq : ∑ k ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ Finset.Ioc (L₁ - 1) U₁, if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0 :=
    Finset.sum_filter _ _
  rw [hΛ_eq] at hgrh_diff
  rw [hlog_eq]
  have hsplit : (∑ p ∈ Finset.Ioc (L₁ - 1) U₁, if Nat.Prime p ∧ p % q = a % q then Real.log (p : ℝ) else 0) -
        ((U₁ - (L₁ - 1) : ℕ) : ℝ) / (q.totient : ℝ) =
      (∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
        ((if Nat.Prime p ∧ p % q = a % q then Real.log (p : ℝ) else 0) -
          (if p % q = a % q then ArithmeticFunction.vonMangoldt p else 0))) +
      (∑ p ∈ Finset.Ioc (L₁ - 1) U₁, (if p % q = a % q then ArithmeticFunction.vonMangoldt p else 0) -
        ((U₁ - (L₁ - 1) : ℕ) : ℝ) / (q.totient : ℝ)) := by
    rw [Finset.sum_sub_distrib]; ring
  have hpp_id : ∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
        ((if Nat.Prime p ∧ p % q = a % q then Real.log (p : ℝ) else 0) -
          (if p % q = a % q then ArithmeticFunction.vonMangoldt p else 0)) =
      -(∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
        (if ¬Nat.Prime p ∧ p % q = a % q then ArithmeticFunction.vonMangoldt p else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpr : Nat.Prime p
    · by_cases hm : p % q = a % q
      · simp [hpr, hm, ArithmeticFunction.vonMangoldt_apply_prime]
      · simp [hpr, hm]
    · by_cases hm : p % q = a % q
      · simp [hpr, hm]
      · simp [hpr, hm]
  rw [hsplit, hpp_id]
  have hpp_abs : |-(∑ p ∈ Finset.Ioc (L₁ - 1) U₁,
        (if ¬Nat.Prime p ∧ p % q = a % q then ArithmeticFunction.vonMangoldt p else 0))| ≤
      4 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := by
    rw [abs_neg]; exact hpp_r
  exact (abs_add_le _ _).trans (by
    calc _ ≤ 4 * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 +
            2 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := add_le_add
            hpp_abs hgrh_diff
      _ ≤ _ := by
          have hC := inps.grh_C_pos.le
          have hs := Real.sqrt_nonneg (U₁ : ℝ)
          have hL := sq_nonneg (Real.log (2 * (q : ℝ) * (U₁ : ℝ)))
          have hsL : 0 ≤ Real.sqrt (U₁ : ℝ) * (Real.log (2 * (q : ℝ) * (U₁ : ℝ))) ^ 2 := mul_nonneg hs hL
          linarith only [mul_le_mul_of_nonneg_right (by linarith : 4 + 2 * inps.grh_C ≤ 6 * inps.grh_C + 4) hsL])

lemma tail_win_eq_aux (N c : ℕ) (θ : ℝ) (hsub : hiI N ⊆ winI N) :
    realFourier (winI N) (fun p => tailSplit_sieved N c p - Surr_tail N c p) θ =
      ((Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) : ℝ) : ℂ) *
        ∑ p ∈ hiI N,
          (if p ≡ c [MOD 18] then
            ((tailSplit_core N c p -
              R_M3_main N * w_tail_sm N c p * B_U N p *
                (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)) : ℝ) : ℂ) *
              Ex (θ * (p : ℝ))
          else 0) := by
  unfold realFourier
  have hzero : ∀ p ∈ winI N, p ∉ hiI N →
      ((tailSplit_sieved N c p - Surr_tail N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) = 0 := by
    intro p _ hnp
    simp only [tailSplit_sieved, Surr_tail, hnp, false_and, ↓reduceIte, mul_zero, sub_zero,
      Complex.ofReal_zero, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hpc : p ∈ hiI N ∧ p ≡ c [MOD 18]
  · dsimp only [tailSplit_sieved, Surr_tail]
    simp only [hpc, and_self, ↓reduceIte]
    have hreal : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * tailSplit_core N c p -
        Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N * w_tail_sm N c p * B_U N p *
          (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)) =
        Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) *
          (tailSplit_core N c p - R_M3_main N * w_tail_sm N c p * B_U N p *
            (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2))) := by ring
    rw [hreal, Complex.ofReal_mul]
    ring
  · have hnc : ¬ p ≡ c [MOD 18] := fun h => hpc ⟨hp, h⟩
    dsimp only [tailSplit_sieved, Surr_tail]
    simp only [hnc, and_false, ↓reduceIte, sub_zero, Complex.ofReal_zero, zero_mul, mul_zero]

lemma M3_win_eq_aux (N c : ℕ) (θ : ℝ) (hsub : hiI N ⊆ winI N) :
    realFourier (winI N) (fun p => M3_sieved N c p - Surr_M3 N c p) θ =
      ((Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) : ℝ) : ℂ) *
        ∑ p ∈ hiI N,
          (if p ≡ c [MOD 18] then
            ((M3_core N c p -
              R_M3_main N * w_M3_sm N c p * B_U N p *
                (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)) : ℝ) : ℂ) *
              Ex (θ * (p : ℝ))
          else 0) := by
  unfold realFourier
  have hzero : ∀ p ∈ winI N, p ∉ hiI N →
      ((M3_sieved N c p - Surr_M3 N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) = 0 := by
    intro p _ hnp
    simp only [M3_sieved, Surr_M3, hnp, false_and, ↓reduceIte, mul_zero, sub_zero,
      Complex.ofReal_zero, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hpc : p ∈ hiI N ∧ p ≡ c [MOD 18]
  · dsimp only [M3_sieved, Surr_M3]
    simp only [hpc, and_self, ↓reduceIte]
    have hreal : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * M3_core N c p -
        Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N * w_M3_sm N c p * B_U N p *
          (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)) =
        Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) *
          (M3_core N c p - R_M3_main N * w_M3_sm N c p * B_U N p *
            (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2))) := by ring
    rw [hreal, Complex.ofReal_mul]
    ring
  · have hnc : ¬ p ≡ c [MOD 18] := fun h => hpc ⟨hp, h⟩
    dsimp only [M3_sieved, Surr_M3]
    simp only [hnc, and_false, ↓reduceIte, sub_zero, Complex.ofReal_zero, zero_mul, mul_zero]

lemma z_chen_eq_chen10_z (N : ℕ) : z_chen N = ChenBridge.chen10_z (2 * N) := by
  unfold z_chen ChenBridge.chen10_z
  have h : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; rfl
  rw [h]

noncomputable def T_tail (N c p : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
    if m * n = p + 2 then
      ChenBridge.chen10_S2_tail_a N m *
        if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
            ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃
        then (1 : ℝ) else 0
    else 0

noncomputable def T_M3 (N c p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
    ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
      if m * n = p + 2 then
        ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n
      else 0

noncomputable def G_tw (N c p : ℕ) : ℝ :=
  w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)

lemma tailSplit_core_eq (N c p : ℕ) :
    tailSplit_core N c p = T_tail N c p * (B_U N p * R_M3_sum N p) := rfl

lemma M3_core_eq (N c p : ℕ) :
    M3_core N c p = T_M3 N c p * (B_U N p * R_M3_sum N p) := by
  unfold M3_core T_M3 R_M3_sum
  rw [← Finset.sum_mul]

lemma tail_core_split (N c p : ℕ) :
    tailSplit_core N c p - R_M3_main N * w_tail_sm N c p * B_U N p * G_tw N c p =
      (T_tail N c p - w_tail_sm N c p * G_tw N c p) * (B_U N p * R_M3_sum N p) +
      (w_tail_sm N c p * G_tw N c p) * B_U N p * (R_M3_sum N p - R_M3_main N) := by
  rw [tailSplit_core_eq]; ring

lemma M3_core_split (N c p : ℕ) :
    M3_core N c p - R_M3_main N * w_M3_sm N c p * B_U N p * G_tw N c p =
      (T_M3 N c p - w_M3_sm N c p * G_tw N c p) * (B_U N p * R_M3_sum N p) +
      (w_M3_sm N c p * G_tw N c p) * B_U N p * (R_M3_sum N p - R_M3_main N) := by
  rw [M3_core_eq]; ring

noncomputable def tailErr (N c p : ℕ) : ℝ :=
  if p ≡ c [MOD 18] then
    tailSplit_core N c p - R_M3_main N * w_tail_sm N c p * B_U N p * G_tw N c p
  else 0

noncomputable def M3Err (N c p : ℕ) : ℝ :=
  if p ≡ c [MOD 18] then
    M3_core N c p - R_M3_main N * w_M3_sm N c p * B_U N p * G_tw N c p
  else 0

lemma tailErr_sum_eq (N c : ℕ) (θ : ℝ) :
    (∑ p ∈ hiI N,
        (if p ≡ c [MOD 18] then
          ((tailSplit_core N c p -
            R_M3_main N * w_tail_sm N c p * B_U N p *
              (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)) : ℝ) : ℂ) *
            Ex (θ * (p : ℝ))
        else 0)) =
      ∑ p ∈ hiI N, (tailErr N c p : ℂ) * Ex (θ * (p : ℝ)) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hpc : p ≡ c [MOD 18]
  · simp only [hpc, ↓reduceIte, tailErr, G_tw]
  · simp only [hpc, ↓reduceIte, tailErr, Complex.ofReal_zero, zero_mul]

lemma M3Err_sum_eq (N c : ℕ) (θ : ℝ) :
    (∑ p ∈ hiI N,
        (if p ≡ c [MOD 18] then
          ((M3_core N c p -
            R_M3_main N * w_M3_sm N c p * B_U N p *
              (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)) : ℝ) : ℂ) *
            Ex (θ * (p : ℝ))
        else 0)) =
      ∑ p ∈ hiI N, (M3Err N c p : ℂ) * Ex (θ * (p : ℝ)) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hpc : p ≡ c [MOD 18]
  · simp only [hpc, ↓reduceIte, M3Err, G_tw]
  · simp only [hpc, ↓reduceIte, M3Err, Complex.ofReal_zero, zero_mul]

lemma tail_major_arc_block_reduce
    (N c q₀ : ℕ) (a : ℤ) (β : ℝ) (hsub : hiI N ⊆ winI N)
    (hN100 : 100 ≤ N) (hNcut_lt : N_cut N < 2 * N - 2)
    (hq0_pos : 0 < q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N)
    (hQ_2N : (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ))
    (hQ2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ))
    (hNc_le : N_cut N ≤ N)
    (hβ : |β| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ))) :
    let T := Nat.floor ((2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ)) + 1
    let W := 2 * N - 2 - N_cut N
    let step := (W + T - 1) / T
    let L_t : ℕ → ℕ := fun t => N_cut N + min W (t * step)
    let U_t : ℕ → ℕ := fun t => N_cut N + min W ((t + 1) * step)
    ‖realFourier (winI N)
        (fun p => tailSplit_sieved N c p - Surr_tail N c p) ((a : ℝ) / (q₀ : ℝ) + β)‖ ≤
      (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) *
        ((∑ t ∈ Finset.range T, ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t),
            (tailErr N c p : ℂ) * Ex (((a : ℝ) / (q₀ : ℝ)) * (p : ℝ))‖) +
          (∑ p ∈ hiI N, |tailErr N c p|) * (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) +
          |tailErr N c (2 * N - 1)| + |tailErr N c (2 * N)|) := by
  intro T W step L_t U_t
  rw [tail_win_eq_aux N c _ hsub, tailErr_sum_eq N c _]
  have hL_pos : 0 < Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) :=
    mul_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))) (modelNorm5_pos _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
  refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
  have hhi : hiI N = Finset.Ioc (N_cut N) (2 * N) := rfl
  rw [hhi]
  exact major_arc_block_phase_reduce N q₀ a β (tailErr N c) hN100 hNcut_lt hq0_pos hq0_le
    hQ_2N hQ2 hNc_le hβ

lemma M3_major_arc_block_reduce
    (N c q₀ : ℕ) (a : ℤ) (β : ℝ) (hsub : hiI N ⊆ winI N)
    (hN100 : 100 ≤ N) (hNcut_lt : N_cut N < 2 * N - 2)
    (hq0_pos : 0 < q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N)
    (hQ_2N : (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ))
    (hQ2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (18 / 10000 : ℝ))
    (hNc_le : N_cut N ≤ N)
    (hβ : |β| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ))) :
    let T := Nat.floor ((2 * (N : ℝ)) ^ (18 / 10000 : ℝ) / (q₀ : ℝ)) + 1
    let W := 2 * N - 2 - N_cut N
    let step := (W + T - 1) / T
    let L_t : ℕ → ℕ := fun t => N_cut N + min W (t * step)
    let U_t : ℕ → ℕ := fun t => N_cut N + min W ((t + 1) * step)
    ‖realFourier (winI N)
        (fun p => M3_sieved N c p - Surr_M3 N c p) ((a : ℝ) / (q₀ : ℝ) + β)‖ ≤
      (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) *
        ((∑ t ∈ Finset.range T, ‖∑ p ∈ Finset.Ioc (L_t t) (U_t t),
            (M3Err N c p : ℂ) * Ex (((a : ℝ) / (q₀ : ℝ)) * (p : ℝ))‖) +
          (∑ p ∈ hiI N, |M3Err N c p|) * (100 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)) +
          |M3Err N c (2 * N - 1)| + |M3Err N c (2 * N)|) := by
  intro T W step L_t U_t
  rw [M3_win_eq_aux N c _ hsub, M3Err_sum_eq N c _]
  have hL_pos : 0 < Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) :=
    mul_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))) (modelNorm5_pos _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
  refine mul_le_mul_of_nonneg_left ?_ hL_pos.le
  have hhi : hiI N = Finset.Ioc (N_cut N) (2 * N) := rfl
  rw [hhi]
  exact major_arc_block_phase_reduce N q₀ a β (M3Err N c) hN100 hNcut_lt hq0_pos hq0_le
    hQ_2N hQ2 hNc_le hβ

end Stage2DPart3C

end CompactCramer

