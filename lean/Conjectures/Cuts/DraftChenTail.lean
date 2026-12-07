import Conjectures.Cuts.DraftChenMain

namespace CompactCramer

open scoped BigOperators Classical
open Filter Finset Conjectures.Goldbach AnalyticLargeSieve_aux
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.LinearSieve AnalyticNumberTheory.Sieve
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley FareyBrun ChenBridge

section Step3BoxConv

private lemma prod_one_sub_ind_bounds (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, w p = 0 ∨ w p = 1) :
    0 ≤ ∏ p ∈ P, (1 - w p) ∧ ∏ p ∈ P, (1 - w p) ≤ 1 := by
  induction P using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hwp : 0 ≤ 1 - w p ∧ 1 - w p ≤ 1 := by
      rcases hw p (Finset.mem_insert_self p s) with h | h <;> simp [h]
    have ihs := ih fun q hq => hw q (Finset.mem_insert_of_mem hq)
    exact ⟨mul_nonneg hwp.1 ihs.1, mul_le_one₀ hwp.2 ihs.1 ihs.2⟩

private lemma mod_p_add_two_ne {p : ℕ} (hp : 5 ≤ p) (x : ℕ) :
    x % p ≠ (x + 2) % p := by
  intro h
  have hp0 : 0 < p := by omega
  have hxp : x % p < p := Nat.mod_lt x hp0
  have h1 : (x + 2) % p = (x % p + 2 % p) % p := Nat.add_mod x 2 p
  rw [← h, Nat.mod_eq_of_lt (by omega : 2 < p)] at h1
  by_cases hlt : x % p + 2 < p
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have hle : p ≤ x % p + 2 := by omega
    have hsub_lt : x % p + 2 - p < p := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub_lt] at h1
    omega

private lemma mod_p_add_two_zero_iff {p : ℕ} (hp : 5 ≤ p) {r : ℕ} (hr : r < p) :
    (r + 2) % p = 0 ↔ r = p - 2 := by
  by_cases hlt : r + 2 < p
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsub_lt : r + 2 - p < p := by omega
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ r + 2), Nat.mod_eq_of_lt hsub_lt]; omega

private lemma mod_p_pm2_iff {p : ℕ} (hp : 5 ≤ p) (x : ℕ) :
    x % p = p - 2 ↔ p ∣ x + 2 := by
  have hp0 : 0 < p := by omega
  have hxp : x % p < p := Nat.mod_lt x hp0
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod x 2 p, Nat.mod_eq_of_lt (by omega : 2 < p)]
  by_cases hlt : x % p + 2 < p
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsub_lt : x % p + 2 - p < p := by omega
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ x % p + 2), Nat.mod_eq_of_lt hsub_lt]; omega

private lemma dvd_m_disj_m4 {p : ℕ} (hp : 5 ≤ p) {m : ℕ} (hm : p ∣ m) : ¬ p ∣ m + 4 := by
  intro h4
  rw [Nat.dvd_iff_mod_eq_zero] at hm h4
  have h := Nat.add_mod m 4 p
  rw [hm, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 4 < p)] at h
  omega

private lemma prod_one_over_prime_range_avg
    (P_blk S_blk U1 U2 U3 U4 : Finset ℕ) (m : ℕ)
    (hPr : ∀ p ∈ P_blk, Nat.Prime p ∧ 5 ≤ p)
    (hS_sub : S_blk ⊆ P_blk)
    (hSm : ∀ p ∈ S_blk, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4)
    (h1 : U1 ⊆ P_blk) (h2 : U2 ⊆ P_blk) (h3 : U3 ⊆ P_blk) (h4 : U4 ⊆ P_blk) :
    (∏ p ∈ P_blk, (p : ℝ))⁻¹ * ∑ a ∈ Finset.range (∏ p ∈ P_blk, p),
      (if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0) *
      (∏ p ∈ U1, if a % p = 0 then (1 : ℝ) else 0) *
      (∏ p ∈ U2, if (a + 2) % p = 0 then (1 : ℝ) else 0) *
      (∏ p ∈ U3, if a % p = m % p then (1 : ℝ) else 0) *
      (∏ p ∈ U4, if a % p = (m + 2) % p then (1 : ℝ) else 0) ≤
      (∏ p ∈ S_blk, (1 : ℝ) / p) *
        (if Disjoint U1 U2 ∧ Disjoint U3 U4 ∧ Disjoint (U1 ∪ U3 ∪ U4) S_blk then
          ∏ p ∈ (U1 ∪ U2 ∪ U3 ∪ U4) \ S_blk, (1 : ℝ) / p
        else 0) := by
  classical
  let Q_blk := ∏ p ∈ P_blk, p
  let w1 : ℕ → ℕ → ℝ := fun a p => if a % p = 0 then (1 : ℝ) else 0
  let w2 : ℕ → ℕ → ℝ := fun a p => if (a + 2) % p = 0 then (1 : ℝ) else 0
  let w3 : ℕ → ℕ → ℝ := fun a p => if a % p = m % p then (1 : ℝ) else 0
  let w4 : ℕ → ℕ → ℝ := fun a p => if a % p = (m + 2) % p then (1 : ℝ) else 0
  let indS : ℕ → ℝ := fun a => if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0
  have hQ_cast : (∏ p ∈ P_blk, (p : ℝ)) = (Q_blk : ℝ) := by dsimp [Q_blk]; push_cast; rfl
  rw [hQ_cast]
  change (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
      indS a * (∏ p ∈ U1, w1 a p) * (∏ p ∈ U2, w2 a p) * (∏ p ∈ U3, w3 a p) * (∏ p ∈ U4, w4 a p) ≤ _
  by_cases hcond : Disjoint U1 U2 ∧ Disjoint U3 U4 ∧ Disjoint (U1 ∪ U3 ∪ U4) S_blk
  swap
  · rw [if_neg hcond, mul_zero]
    have hzero : ∀ a ∈ Finset.range Q_blk,
        indS a * (∏ p ∈ U1, w1 a p) * (∏ p ∈ U2, w2 a p) * (∏ p ∈ U3, w3 a p) * (∏ p ∈ U4, w4 a p) = 0 := by
      intro a _
      by_contra hne
      have hind1 : ∀ p ∈ S_blk, (a + 2) % p = 0 := by
        by_contra hc; simp [indS, hc] at hne
      have hw1_all : ∀ p ∈ U1, a % p = 0 := fun p hp => by
        by_contra hc
        have h0 : ∏ q ∈ U1, w1 a q = 0 := Finset.prod_eq_zero hp (if_neg hc)
        simp [h0] at hne
      have hw2_all : ∀ p ∈ U2, (a + 2) % p = 0 := fun p hp => by
        by_contra hc
        have h0 : ∏ q ∈ U2, w2 a q = 0 := Finset.prod_eq_zero hp (if_neg hc)
        simp [h0] at hne
      have hw3_all : ∀ p ∈ U3, a % p = m % p := fun p hp => by
        by_contra hc
        have h0 : ∏ q ∈ U3, w3 a q = 0 := Finset.prod_eq_zero hp (if_neg hc)
        simp [h0] at hne
      have hw4_all : ∀ p ∈ U4, a % p = (m + 2) % p := fun p hp => by
        by_contra hc
        have h0 : ∏ q ∈ U4, w4 a q = 0 := Finset.prod_eq_zero hp (if_neg hc)
        simp [h0] at hne
      apply hcond
      refine ⟨Finset.disjoint_left.mpr fun p hp1 hp2 => ?_,
        Finset.disjoint_left.mpr fun p hp3 hp4 => ?_,
        Finset.disjoint_left.mpr fun p hp134 hpS => ?_⟩
      · have hp5 := (hPr p (h1 hp1)).2
        have h0 := hw1_all p hp1
        have h2d := hw2_all p hp2
        have hm2 := Nat.add_mod a 2 p
        rw [h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 2 < p)] at hm2
        omega
      · exact mod_p_add_two_ne (hPr p (h3 hp3)).2 m ((hw3_all p hp3).symm.trans (hw4_all p hp4))
      · have hp5 := (hPr p (hS_sub hpS)).2
        have hsm := hSm p hpS
        have hs2 := hind1 p hpS
        simp only [Finset.mem_union] at hp134
        rcases hp134 with (hp1 | hp3) | hp4
        · have h0 := hw1_all p hp1
          have hm2 := Nat.add_mod a 2 p
          rw [h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 2 < p)] at hm2
          omega
        · have hm1 := hw3_all p hp3
          have hm2 := Nat.add_mod a 2 p
          rw [hm1, ← Nat.add_mod m 2 p, hs2] at hm2
          exact hsm.1 (Nat.dvd_of_mod_eq_zero hm2.symm)
        · have hm2 := hw4_all p hp4
          have hm4 := Nat.add_mod a 2 p
          rw [hm2, ← Nat.add_mod (m + 2) 2 p, show m + 2 + 2 = m + 4 by ring, hs2] at hm4
          exact hsm.2 (Nat.dvd_of_mod_eq_zero hm4.symm)
    rw [Finset.sum_eq_zero hzero, mul_zero]
  rw [if_pos hcond]
  let g : ℕ → ℕ → ℝ := fun p r =>
    (if p ∈ S_blk then if (r + 2) % p = 0 then (1 : ℝ) else 0 else 1) *
    (if p ∈ U1 then if r % p = 0 then 1 else 0 else 1) *
    (if p ∈ U2 then if (r + 2) % p = 0 then 1 else 0 else 1) *
    (if p ∈ U3 then if r % p = m % p then 1 else 0 else 1) *
    (if p ∈ U4 then if r % p = (m + 2) % p then 1 else 0 else 1)
  have hind_rw : ∀ a : ℕ,
      indS a * (∏ p ∈ U1, w1 a p) * (∏ p ∈ U2, w2 a p) * (∏ p ∈ U3, w3 a p) * (∏ p ∈ U4, w4 a p) =
        ∏ p ∈ P_blk, g p (a % p) := fun a => by
    have hsplit : ∀ (T : Finset ℕ), T ⊆ P_blk → ∀ (f : ℕ → ℝ),
        ∏ p ∈ T, f p = ∏ p ∈ P_blk, if p ∈ T then f p else 1 := fun T hT f => by
      rw [← Finset.prod_filter_mul_prod_filter_not P_blk (fun p => p ∈ T)]
      have hflt : P_blk.filter (fun p => p ∈ T) = T := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
      have h1' : ∏ p ∈ P_blk.filter (fun p => p ∈ T), (if p ∈ T then f p else 1) = ∏ p ∈ T, f p := by
        rw [hflt]; exact Finset.prod_congr rfl fun p hp => if_pos hp
      have h2' : ∏ p ∈ P_blk.filter (fun p => p ∉ T), (if p ∈ T then f p else 1) = 1 :=
        Finset.prod_eq_one fun p hp => if_neg (Finset.mem_filter.mp hp).2
      rw [h1', h2', mul_one]
    have hs_eq : indS a = ∏ p ∈ S_blk, (if (a + 2) % p = 0 then (1 : ℝ) else 0) := by
      by_cases hs : ∀ p ∈ S_blk, (a + 2) % p = 0
      · simp only [indS, if_pos hs]
        symm; exact Finset.prod_eq_one fun p hp => by simp [hs p hp]
      · simp only [indS, if_neg hs]
        push Not at hs; obtain ⟨p, hp, hne⟩ := hs
        symm; exact Finset.prod_eq_zero hp (by simp [hne])
    rw [hs_eq, hsplit S_blk hS_sub, hsplit U1 h1, hsplit U2 h2, hsplit U3 h3, hsplit U4 h4]
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : 0 < p := (hPr p hp).1.pos
    have hmod_add : (a % p + 2) % p = (a + 2) % p := by
      rw [Nat.add_mod (a % p) 2 p, Nat.mod_mod, ← Nat.add_mod a 2 p]
    simp only [g, w1, w2, w3, w4, Nat.mod_mod_of_dvd _ dvd_rfl, hmod_add]
  simp_rw [hind_rw]
  rw [prod_primes_mod_avg P_blk (fun p hp => (hPr p hp).1) g]
  have hQ_eq : (Q_blk : ℝ)⁻¹ * ∏ p ∈ P_blk, ∑ r ∈ Finset.range p, g p r =
      ∏ p ∈ P_blk, (∑ r ∈ Finset.range p, g p r) / (p : ℝ) := by
    rw [← hQ_cast, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by ring
  rw [hQ_eq]
  have hp_le : ∀ p ∈ P_blk, (∑ r ∈ Finset.range p, g p r) / (p : ℝ) ≤
      (if p ∈ S_blk then (1 : ℝ) / p
       else if p ∈ U1 ∪ U2 ∪ U3 ∪ U4 then (1 : ℝ) / p
       else 1) := fun p hp => by
    have hpPr := (hPr p hp).1
    have hp5 := (hPr p hp).2
    by_cases hpS : p ∈ S_blk
    · simp only [hpS, ↓reduceIte]
      have hsum_le : ∑ r ∈ Finset.range p, g p r ≤ 1 := by
        calc ∑ r ∈ Finset.range p, g p r
            ≤ ∑ r ∈ Finset.range p, if r = p - 2 then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun r hr => ?_
              simp only [g, w1, w2, w3, w4, hpS, ↓reduceIte,
                mod_p_add_two_zero_iff hp5 (Finset.mem_range.mp hr)]
              split_ifs <;> norm_num
          _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)
    · rw [if_neg hpS]
      by_cases hpU : p ∈ U1 ∪ U2 ∪ U3 ∪ U4
      · rw [if_pos hpU]
        have hAtMostOne : ∃ t : ℕ, ∀ r ∈ Finset.range p, g p r ≠ 0 → r = t := by
          simp only [Finset.mem_union] at hpU
          rcases hpU with ((hpU | hpU) | hpU) | hpU
          · refine ⟨0, fun r hr hg0 => ?_⟩
            dsimp [g] at hg0; rw [if_pos hpU] at hg0
            have hmod : r % p = 0 := by by_contra hne; simp [hne] at hg0
            rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] at hmod
          · refine ⟨p - 2, fun r hr hg0 => ?_⟩
            dsimp [g] at hg0; rw [if_pos hpU] at hg0
            have hmod : (r + 2) % p = 0 := by by_contra hne; simp [hne] at hg0
            exact (mod_p_add_two_zero_iff hp5 (Finset.mem_range.mp hr)).mp hmod
          · refine ⟨m % p, fun r hr hg0 => ?_⟩
            dsimp [g] at hg0; rw [if_pos hpU] at hg0
            have hmod : r % p = m % p := by by_contra hne; simp [hne] at hg0
            rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] at hmod
          · refine ⟨(m + 2) % p, fun r hr hg0 => ?_⟩
            dsimp [g] at hg0; rw [if_pos hpU] at hg0
            have hmod : r % p = (m + 2) % p := by by_contra hne; simp [hne] at hg0
            rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] at hmod
        obtain ⟨t, ht⟩ := hAtMostOne
        have hsum_le : ∑ r ∈ Finset.range p, g p r ≤ 1 := by
          calc ∑ r ∈ Finset.range p, g p r
              ≤ ∑ r ∈ Finset.range p, if r = t then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun r hr => ?_
                by_cases hg0 : g p r = 0
                · rw [hg0]; split_ifs <;> norm_num
                · rw [if_pos (ht r hr hg0)]
                  dsimp [g]; split_ifs <;> norm_num
            _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
        exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)
      · rw [if_neg hpU]
        have hsum_le : ∑ r ∈ Finset.range p, g p r ≤ p := by
          calc ∑ r ∈ Finset.range p, g p r ≤ ∑ _r ∈ Finset.range p, (1 : ℝ) := by
                refine Finset.sum_le_sum fun r _ => ?_
                dsimp [g]; split_ifs <;> norm_num
            _ = (p : ℝ) := by simp
        exact (div_le_one (by exact_mod_cast hpPr.pos)).mpr hsum_le
  have hprod_le : ∏ p ∈ P_blk, (∑ r ∈ Finset.range p, g p r) / (p : ℝ) ≤
      ∏ p ∈ P_blk, (if p ∈ S_blk then (1 : ℝ) / p
        else if p ∈ U1 ∪ U2 ∪ U3 ∪ U4 then (1 : ℝ) / p else 1) :=
    prod_le_prod_nn _ _ _
      (fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by dsimp [g]; positivity) (Nat.cast_nonneg _))
      hp_le
  refine hprod_le.trans_eq ?_
  rw [← Finset.prod_filter_mul_prod_filter_not P_blk (fun p => p ∈ S_blk)]
  have hfltS : P_blk.filter (fun p => p ∈ S_blk) = S_blk := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
  have h1S : ∏ p ∈ P_blk.filter (fun p => p ∈ S_blk),
      (if p ∈ S_blk then (1 : ℝ) / p else if p ∈ U1 ∪ U2 ∪ U3 ∪ U4 then (1 : ℝ) / p else 1) =
      ∏ p ∈ S_blk, (1 : ℝ) / p := by
    rw [hfltS]; exact Finset.prod_congr rfl fun p hp => if_pos hp
  have hfltNS : P_blk.filter (fun p => p ∉ S_blk) = P_blk \ S_blk := by
    ext p; simp [Finset.mem_filter, Finset.mem_sdiff]
  have h2S : ∏ p ∈ P_blk.filter (fun p => p ∉ S_blk),
      (if p ∈ S_blk then (1 : ℝ) / p else if p ∈ U1 ∪ U2 ∪ U3 ∪ U4 then (1 : ℝ) / p else 1) =
      ∏ p ∈ (U1 ∪ U2 ∪ U3 ∪ U4) \ S_blk, (1 : ℝ) / p := by
    rw [hfltNS]
    have hcongr : ∏ p ∈ P_blk \ S_blk,
        (if p ∈ S_blk then (1 : ℝ) / p else if p ∈ U1 ∪ U2 ∪ U3 ∪ U4 then (1 : ℝ) / p else 1) =
        ∏ p ∈ P_blk \ S_blk, if p ∈ (U1 ∪ U2 ∪ U3 ∪ U4) \ S_blk then (1 : ℝ) / p else 1 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpNS := (Finset.mem_sdiff.mp hp).2
      rw [if_neg hpNS]
      by_cases hpU : p ∈ U1 ∪ U2 ∪ U3 ∪ U4
      · rw [if_pos hpU, if_pos (Finset.mem_sdiff.mpr ⟨hpU, hpNS⟩)]
      · rw [if_neg hpU, if_neg (fun h => hpU (Finset.mem_sdiff.mp h).1)]
    rw [hcongr, ← Finset.prod_filter_mul_prod_filter_not (P_blk \ S_blk) (fun p => p ∈ (U1 ∪ U2 ∪ U3 ∪ U4) \ S_blk)]
    have hfltU : (P_blk \ S_blk).filter (fun p => p ∈ (U1 ∪ U2 ∪ U3 ∪ U4) \ S_blk) =
        (U1 ∪ U2 ∪ U3 ∪ U4) \ S_blk := by
      ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro h; exact h.2
      · intro h; refine ⟨⟨?_, h.2⟩, h⟩
        rcases h.1 with ((hp | hp) | hp) | hp <;> [exact h1 hp; exact h2 hp; exact h3 hp; exact h4 hp]
    have htriv : ∏ p ∈ (P_blk \ S_blk).filter (fun p => p ∉ (U1 ∪ U2 ∪ U3 ∪ U4) \ S_blk),
        (if p ∈ (U1 ∪ U2 ∪ U3 ∪ U4) \ S_blk then (1 : ℝ) / p else 1) = 1 :=
      Finset.prod_eq_one fun p hp => if_neg (Finset.mem_filter.mp hp).2
    rw [htriv, mul_one, hfltU]
    exact Finset.prod_congr rfl fun p hp => if_pos hp
  rw [h1S, h2S]

private lemma four_slot_main_avg
    (P_blk S_blk P_W_blk : Finset ℕ) (m : ℕ)
    (hPr : ∀ p ∈ P_blk, Nat.Prime p ∧ 5 ≤ p)
    (hS_sub : S_blk ⊆ P_blk) (hSW : S_blk ⊆ P_W_blk)
    (hSm : ∀ p ∈ S_blk, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4) :
    let Q_blk := ∏ p ∈ P_blk, p
    let k3 : ℕ → ℝ := fun p => if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3
    let k4 : ℕ → ℝ := fun p => if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4
    (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
      (if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0) *
      (∏ p ∈ P_blk, (1 - if a % p = 0 then (1 : ℝ) else 0)) *
      (∏ p ∈ (P_blk \ P_W_blk), (1 - if (a + 2) % p = 0 then (1 : ℝ) else 0)) *
      (∏ p ∈ P_blk, (1 - if a % p = m % p then (1 : ℝ) else 0)) *
      (∏ p ∈ P_blk, (1 - if a % p = (m + 2) % p then (1 : ℝ) else 0)) =
      (∏ p ∈ S_blk, (1 : ℝ) / p) *
        ((∏ p ∈ ((P_blk ∩ P_W_blk) \ S_blk), (1 - k3 p / (p : ℝ))) *
         (∏ p ∈ (P_blk \ P_W_blk), (1 - k4 p / (p : ℝ)))) := by
  classical
  let Q_blk := ∏ p ∈ P_blk, p
  let P2 : Finset ℕ := P_blk \ P_W_blk
  let k3 : ℕ → ℝ := fun p => if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3
  let k4 : ℕ → ℝ := fun p => if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4
  let gI : ℕ → ℕ → ℝ := fun p r =>
    (if p ∈ S_blk then if (r + 2) % p = 0 then (1 : ℝ) else 0 else 1) *
    (1 - if r % p = 0 then 1 else 0) *
    (if p ∈ P2 then 1 - if (r + 2) % p = 0 then 1 else 0 else 1) *
    (1 - if r % p = m % p then 1 else 0) *
    (1 - if r % p = (m + 2) % p then 1 else 0)
  have hrew : ∀ a : ℕ,
      (if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0) *
      (∏ p ∈ P_blk, (1 - if a % p = 0 then (1 : ℝ) else 0)) *
      (∏ p ∈ P2, (1 - if (a + 2) % p = 0 then (1 : ℝ) else 0)) *
      (∏ p ∈ P_blk, (1 - if a % p = m % p then (1 : ℝ) else 0)) *
      (∏ p ∈ P_blk, (1 - if a % p = (m + 2) % p then (1 : ℝ) else 0)) =
      ∏ p ∈ P_blk, gI p (a % p) := fun a => by
    have hs_eq : (if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0) =
        ∏ p ∈ P_blk, if p ∈ S_blk then if (a + 2) % p = 0 then (1 : ℝ) else 0 else 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not P_blk (fun p => p ∈ S_blk)]
      have hflt : P_blk.filter (fun p => p ∈ S_blk) = S_blk := by
        ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
      have h1' : ∏ p ∈ P_blk.filter (fun p => p ∈ S_blk),
          (if p ∈ S_blk then if (a + 2) % p = 0 then (1 : ℝ) else 0 else 1) =
          if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0 := by
        rw [hflt]
        by_cases hs : ∀ p ∈ S_blk, (a + 2) % p = 0
        · rw [if_pos hs]; exact Finset.prod_eq_one fun p hp => by simp [hp, hs p hp]
        · rw [if_neg hs]; push Not at hs; obtain ⟨p, hp, hne⟩ := hs
          exact Finset.prod_eq_zero hp (by simp [hp, hne])
      have h2' : ∏ p ∈ P_blk.filter (fun p => p ∉ S_blk),
          (if p ∈ S_blk then if (a + 2) % p = 0 then (1 : ℝ) else 0 else 1) = 1 :=
        Finset.prod_eq_one fun p hp => if_neg (Finset.mem_filter.mp hp).2
      rw [h1', h2', mul_one]
    have hI2_eq : ∏ p ∈ P2, (1 - if (a + 2) % p = 0 then (1 : ℝ) else 0) =
        ∏ p ∈ P_blk, if p ∈ P2 then 1 - if (a + 2) % p = 0 then (1 : ℝ) else 0 else 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not P_blk (fun p => p ∈ P2)]
      have hflt : P_blk.filter (fun p => p ∈ P2) = P2 := by
        ext p; simp only [Finset.mem_filter, P2, Finset.mem_sdiff]; tauto
      have h1' : ∏ p ∈ P_blk.filter (fun p => p ∈ P2),
          (if p ∈ P2 then 1 - if (a + 2) % p = 0 then (1 : ℝ) else 0 else 1) =
          ∏ p ∈ P2, (1 - if (a + 2) % p = 0 then (1 : ℝ) else 0) := by
        rw [hflt]; exact Finset.prod_congr rfl fun p hp => if_pos hp
      have h2' : ∏ p ∈ P_blk.filter (fun p => p ∉ P2),
          (if p ∈ P2 then 1 - if (a + 2) % p = 0 then (1 : ℝ) else 0 else 1) = 1 :=
        Finset.prod_eq_one fun p hp => if_neg (Finset.mem_filter.mp hp).2
      rw [h1', h2', mul_one]
    rw [hs_eq, hI2_eq]
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : 0 < p := (hPr p hp).1.pos
    have hmod_add : (a % p + 2) % p = (a + 2) % p := by
      rw [Nat.add_mod (a % p) 2 p, Nat.mod_mod, ← Nat.add_mod a 2 p]
    simp only [gI, Nat.mod_mod_of_dvd _ dvd_rfl, hmod_add]
  have hrew_sum : ∑ a ∈ Finset.range Q_blk,
      (if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0) *
      (∏ p ∈ P_blk, (1 - if a % p = 0 then (1 : ℝ) else 0)) *
      (∏ p ∈ (P_blk \ P_W_blk), (1 - if (a + 2) % p = 0 then (1 : ℝ) else 0)) *
      (∏ p ∈ P_blk, (1 - if a % p = m % p then (1 : ℝ) else 0)) *
      (∏ p ∈ P_blk, (1 - if a % p = (m + 2) % p then (1 : ℝ) else 0)) =
      ∑ a ∈ Finset.range Q_blk, ∏ p ∈ P_blk, gI p (a % p) :=
    Finset.sum_congr rfl fun a _ => by convert hrew a
  dsimp only
  rw [hrew_sum]
  rw [prod_primes_mod_avg P_blk (fun p hp => (hPr p hp).1) gI]
  have hQ_eq : (Q_blk : ℝ)⁻¹ * ∏ p ∈ P_blk, ∑ r ∈ Finset.range p, gI p r =
      ∏ p ∈ P_blk, (∑ r ∈ Finset.range p, gI p r) / (p : ℝ) := by
    dsimp [Q_blk]; push_cast; rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by ring
  rw [hQ_eq]
  have hlocal : ∀ p ∈ P_blk, (∑ r ∈ Finset.range p, gI p r) / (p : ℝ) =
      if p ∈ S_blk then (1 : ℝ) / p
      else if p ∈ P_W_blk then 1 - k3 p / (p : ℝ)
      else 1 - k4 p / (p : ℝ) := fun p hp => by
    have hpPr := (hPr p hp).1
    have hp5 := (hPr p hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPr.pos
    have hm2_ne_pm := mod_p_add_two_ne hp5 m
    by_cases hpS : p ∈ S_blk
    · simp only [hpS, ↓reduceIte]
      have hpNW : p ∉ P2 := fun h => (Finset.mem_sdiff.mp h).2 (hSW hpS)
      have hsm := hSm p hpS
      have hsum1 : ∑ r ∈ Finset.range p, gI p r = 1 := by
        have hterm : ∀ r ∈ Finset.range p, gI p r = if r = p - 2 then 1 else 0 := fun r hr => by
          have hrp := Finset.mem_range.mp hr
          simp only [gI, hpS, hpNW, ↓reduceIte, mod_p_add_two_zero_iff hp5 hrp]
          by_cases hr2 : r = p - 2
          · subst hr2
            have hne0 : (p - 2) % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hnem : (p - 2) % p ≠ m % p := by
              rw [Nat.mod_eq_of_lt (by omega)]; intro heq; exact hsm.1 ((mod_p_pm2_iff hp5 m).mp heq.symm)
            have hnem2 : (p - 2) % p ≠ (m + 2) % p := by
              rw [Nat.mod_eq_of_lt (by omega)]; intro heq
              exact hsm.2 (by rw [show m + 4 = (m + 2) + 2 by ring]; exact (mod_p_pm2_iff hp5 (m + 2)).mp heq.symm)
            simp only [hne0, hnem, hnem2, ↓reduceIte]; norm_num
          · simp only [hr2, ↓reduceIte]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
      rw [hsum1]
    · simp only [hpS, ↓reduceIte]
      by_cases hpW : p ∈ P_W_blk
      · simp only [hpW, ↓reduceIte]
        have hpNW : p ∉ P2 := fun h => (Finset.mem_sdiff.mp h).2 hpW
        let F : Finset ℕ := {0, m % p, (m + 2) % p}
        have hFsub : F ⊆ Finset.range p := fun x hx => by
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_range.mpr hpPr.pos
          · exact Finset.mem_range.mpr (Nat.mod_lt _ hpPr.pos)
          · exact Finset.mem_range.mpr (Nat.mod_lt _ hpPr.pos)
        have hterm : ∀ r ∈ Finset.range p, gI p r = if r ∈ Finset.range p \ F then 1 else 0 := fun r hr => by
          have hrp := Finset.mem_range.mp hr
          simp only [gI, hpS, hpNW, ↓reduceIte, Nat.mod_eq_of_lt hrp]
          simp only [Finset.mem_sdiff, hr, true_and, F, Finset.mem_insert, Finset.mem_singleton, not_or]
          by_cases h0 : r = 0 <;> by_cases h1 : r = m % p <;> by_cases h2 : r = (m + 2) % p <;>
            simp [h0, h1, h2]
        have hFcard : (F.card : ℝ) = k3 p := by
          dsimp [F, k3]
          by_cases hdm : p ∣ m
          · have hm0 : m % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdm
            rw [if_pos (Or.inl hdm)]
            have hF2 : ({0, m % p, (m + 2) % p} : Finset ℕ) = {0, (m + 2) % p} := by
              rw [hm0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            have hne02 : (0 : ℕ) ≠ (m + 2) % p := by
              intro h; exact hm2_ne_pm (by rw [hm0, ← h])
            rw [hF2, Finset.card_pair hne02]; norm_num
          · by_cases hdm2 : p ∣ m + 2
            · have hm20 : (m + 2) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdm2
              rw [if_pos (Or.inr hdm2)]
              have hF2 : ({0, m % p, (m + 2) % p} : Finset ℕ) = {0, m % p} := by
                rw [hm20]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
              have hne0m : (0 : ℕ) ≠ m % p := fun h => hdm (Nat.dvd_of_mod_eq_zero h.symm)
              rw [hF2, Finset.card_pair hne0m]; norm_num
            · rw [if_neg (by push Not; exact ⟨hdm, hdm2⟩)]
              have hm0 : m % p ≠ 0 := fun h => hdm (Nat.dvd_of_mod_eq_zero h)
              have hm20 : (m + 2) % p ≠ 0 := fun h => hdm2 (Nat.dvd_of_mod_eq_zero h)
              have hne_m_m2 : m % p ≠ (m + 2) % p := hm2_ne_pm
              rw [Finset.card_insert_of_notMem (by simp [hm0.symm, hm20.symm]),
                Finset.card_pair hne_m_m2]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.card_sdiff_of_subset hFsub, Finset.card_range,
          Nat.cast_sub (Finset.card_le_card hFsub |> fun h => by simpa using h), hFcard]
        field_simp [hp_pos.ne']
      · simp only [hpW, ↓reduceIte]
        have hp2 : p ∈ P2 := Finset.mem_sdiff.mpr ⟨hp, hpW⟩
        let F : Finset ℕ := {0, p - 2, m % p, (m + 2) % p}
        have hFsub : F ⊆ Finset.range p := fun x hx => by
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_range.mpr hpPr.pos
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (Nat.mod_lt _ hpPr.pos)
          · exact Finset.mem_range.mpr (Nat.mod_lt _ hpPr.pos)
        have hterm : ∀ r ∈ Finset.range p, gI p r = if r ∈ Finset.range p \ F then 1 else 0 := fun r hr => by
          have hrp := Finset.mem_range.mp hr
          simp only [gI, hpS, hp2, ↓reduceIte, Nat.mod_eq_of_lt hrp, mod_p_add_two_zero_iff hp5 hrp]
          simp only [Finset.mem_sdiff, hr, true_and, F, Finset.mem_insert, Finset.mem_singleton, not_or]
          by_cases h0 : r = 0 <;> by_cases h2 : r = p - 2 <;> by_cases hm : r = m % p <;> by_cases hm2 : r = (m + 2) % p <;>
            simp [h0, h2, hm, hm2]
        have hFcard : (F.card : ℝ) = k4 p := by
          dsimp [F, k4]
          have hpm2_0 : (p - 2) ≠ 0 := by omega
          by_cases hd2 : p ∣ m + 2
          · rw [if_pos hd2]
            have h1' : m % p = p - 2 := (mod_p_pm2_iff hp5 m).mpr hd2
            have h2' : (m + 2) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hd2
            have hF2 : ({0, p - 2, m % p, (m + 2) % p} : Finset ℕ) = {0, p - 2} := by
              rw [h1', h2']; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [hF2, Finset.card_pair hpm2_0.symm]; norm_num
          · rw [if_neg hd2]
            have hpm_ne : m % p ≠ p - 2 := fun h => hd2 ((mod_p_pm2_iff hp5 m).mp h)
            by_cases hdm0 : p ∣ m
            · rw [if_pos (Or.inl hdm0)]
              have hm0 : m % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdm0
              have hm2_pm : (m + 2) % p ≠ p - 2 := fun h =>
                dvd_m_disj_m4 hp5 hdm0 (by rw [show m + 4 = (m + 2) + 2 by ring]; exact (mod_p_pm2_iff hp5 (m + 2)).mp h)
              have hm2_ne0 : (0 : ℕ) ≠ (m + 2) % p := fun h => hd2 (Nat.dvd_of_mod_eq_zero h.symm)
              have hF3 : ({0, p - 2, m % p, (m + 2) % p} : Finset ℕ) = {0, p - 2, (m + 2) % p} := by
                rw [hm0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
              rw [hF3, Finset.card_insert_of_notMem (by simp [hpm2_0.symm, hm2_ne0]),
                Finset.card_pair hm2_pm.symm]; norm_num
            · by_cases hdm4 : p ∣ m + 4
              · rw [if_pos (Or.inr hdm4)]
                have hm2p : (m + 2) % p = p - 2 :=
                  (mod_p_pm2_iff hp5 (m + 2)).mpr (by rwa [show (m + 2) + 2 = m + 4 by ring])
                have hm_ne0 : (0 : ℕ) ≠ m % p := fun h => hdm0 (Nat.dvd_of_mod_eq_zero h.symm)
                have hF3 : ({0, p - 2, m % p, (m + 2) % p} : Finset ℕ) = {0, p - 2, m % p} := by
                  rw [hm2p]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
                rw [hF3, Finset.card_insert_of_notMem (by simp [hpm2_0.symm, hm_ne0]),
                  Finset.card_pair hpm_ne.symm]; norm_num
              · rw [if_neg (by push Not; exact ⟨hdm0, hdm4⟩)]
                have hm_ne0 : m % p ≠ 0 := fun h => hdm0 (Nat.dvd_of_mod_eq_zero h)
                have hm2_ne0 : (m + 2) % p ≠ 0 := fun h => hd2 (Nat.dvd_of_mod_eq_zero h)
                have hm2_pm : (m + 2) % p ≠ p - 2 := fun h =>
                  hdm4 (by rw [show m + 4 = (m + 2) + 2 by ring]; exact (mod_p_pm2_iff hp5 (m + 2)).mp h)
                have hne_m_m2 : m % p ≠ (m + 2) % p := hm2_ne_pm
                rw [Finset.card_insert_of_notMem (by simp [hpm2_0.symm, hm_ne0.symm, hm2_ne0.symm]),
                  Finset.card_insert_of_notMem (by simp [hpm_ne.symm, hm2_pm.symm]),
                  Finset.card_pair hne_m_m2]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.card_sdiff_of_subset hFsub, Finset.card_range,
          Nat.cast_sub (Finset.card_le_card hFsub |> fun h => by simpa using h), hFcard]
        field_simp [hp_pos.ne']
  rw [Finset.prod_congr rfl hlocal]
  rw [← Finset.prod_filter_mul_prod_filter_not P_blk (fun p => p ∈ S_blk)]
  have hfltS : P_blk.filter (fun p => p ∈ S_blk) = S_blk := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
  have hSprod : ∏ p ∈ P_blk.filter (fun p => p ∈ S_blk),
      (if p ∈ S_blk then (1 : ℝ) / p else if p ∈ P_W_blk then 1 - k3 p / (p : ℝ) else 1 - k4 p / (p : ℝ)) =
      ∏ p ∈ S_blk, (1 : ℝ) / p := by
    rw [hfltS]; exact Finset.prod_congr rfl fun p hp => if_pos hp
  have hfltNS : P_blk.filter (fun p => p ∉ S_blk) = P_blk \ S_blk := by
    ext p; simp [Finset.mem_filter, Finset.mem_sdiff]
  have hNSprod : ∏ p ∈ P_blk.filter (fun p => p ∉ S_blk),
      (if p ∈ S_blk then (1 : ℝ) / p else if p ∈ P_W_blk then 1 - k3 p / (p : ℝ) else 1 - k4 p / (p : ℝ)) =
      (∏ p ∈ ((P_blk ∩ P_W_blk) \ S_blk), (1 - k3 p / (p : ℝ))) * (∏ p ∈ (P_blk \ P_W_blk), (1 - k4 p / (p : ℝ))) := by
    rw [hfltNS, ← Finset.prod_filter_mul_prod_filter_not (P_blk \ S_blk) (fun p => p ∈ P_W_blk)]
    have hW1 : (P_blk \ S_blk).filter (fun p => p ∈ P_W_blk) = (P_blk ∩ P_W_blk) \ S_blk := by
      ext p; simp [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hW2 : (P_blk \ S_blk).filter (fun p => p ∉ P_W_blk) = P_blk \ P_W_blk := by
      ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hs => h.2 (hSW hs)⟩, h.2⟩⟩
    rw [hW1, hW2]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => by
        have hs := (Finset.mem_sdiff.mp hp).2
        have hw := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp).1).2
        rw [if_neg hs, if_pos hw]
    · exact Finset.prod_congr rfl fun p hp => by
        have hw := (Finset.mem_sdiff.mp hp).2
        have hs : p ∉ S_blk := fun hs => hw (hSW hs)
        rw [if_neg hs, if_neg hw]
  rw [hSprod, hNSprod]

private lemma ite_elem_eq (b : Bool) (P : Finset ℕ) (w : ℕ → ℝ) (M : ℕ) :
    (if b then elementary P w M else 1) =
      ∑ u ∈ (if b then P.powersetCard M else {∅}), ∏ p ∈ u, w p := by
  cases b <;> simp [elementary]

private lemma four_slot_opt_avg
    (P_blk S_blk P_W_blk : Finset ℕ) (r m : ℕ)
    (hPr : ∀ p ∈ P_blk, Nat.Prime p ∧ 5 ≤ p)
    (hS_sub : S_blk ⊆ P_blk) (hSW : S_blk ⊆ P_W_blk)
    (hSm : ∀ p ∈ S_blk, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4)
    (hSum : ∑ p ∈ P_blk, (1 : ℝ) / p ≤ 1 / 2)
    (b1 b2 b3 b4 : Bool) (hb_any : (b1 || b2 || b3 || b4) = true) :
    let Q_blk := ∏ p ∈ P_blk, p
    let M := 2 * r + 1
    let P2 := P_blk \ P_W_blk
    let w1 : ℕ → ℕ → ℝ := fun a p => if a % p = 0 then (1 : ℝ) else 0
    let w2 : ℕ → ℕ → ℝ := fun a p => if (a + 2) % p = 0 then (1 : ℝ) else 0
    let w3 : ℕ → ℕ → ℝ := fun a p => if a % p = m % p then (1 : ℝ) else 0
    let w4 : ℕ → ℕ → ℝ := fun a p => if a % p = (m + 2) % p then (1 : ℝ) else 0
    let indS : ℕ → ℝ := fun a => if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0
    (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
      indS a *
      (if b1 then elementary P_blk (w1 a) M else 1) *
      (if b2 then elementary P2 (w2 a) M else 1) *
      (if b3 then elementary P_blk (w3 a) M else 1) *
      (if b4 then elementary P_blk (w4 a) M else 1) ≤
      (∏ p ∈ S_blk, (1 : ℝ) / p) * (if P_blk.card ≤ 1 ∧ 6 ≤ r then 0 else 8 * (2 : ℝ) ^ M / (M.factorial : ℝ)) := by
  classical
  let Q_blk := ∏ p ∈ P_blk, p
  let M := 2 * r + 1
  let P2 := P_blk \ P_W_blk
  let S1 := if b1 then P_blk.powersetCard M else {∅}
  let S2 := if b2 then P2.powersetCard M else {∅}
  let S3 := if b3 then P_blk.powersetCard M else {∅}
  let S4 := if b4 then P_blk.powersetCard M else {∅}
  let w1 : ℕ → ℕ → ℝ := fun a p => if a % p = 0 then (1 : ℝ) else 0
  let w2 : ℕ → ℕ → ℝ := fun a p => if (a + 2) % p = 0 then (1 : ℝ) else 0
  let w3 : ℕ → ℕ → ℝ := fun a p => if a % p = m % p then (1 : ℝ) else 0
  let w4 : ℕ → ℕ → ℝ := fun a p => if a % p = (m + 2) % p then (1 : ℝ) else 0
  let indS : ℕ → ℝ := fun a => if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0
  have hopt_sum : ∀ a, indS a *
      (if b1 then elementary P_blk (w1 a) M else 1) *
      (if b2 then elementary P2 (w2 a) M else 1) *
      (if b3 then elementary P_blk (w3 a) M else 1) *
      (if b4 then elementary P_blk (w4 a) M else 1) =
      ∑ u1 ∈ S1, ∑ u2 ∈ S2, ∑ u3 ∈ S3, ∑ u4 ∈ S4,
        indS a * (∏ p ∈ u1, w1 a p) * (∏ p ∈ u2, w2 a p) * (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) := fun a => by
    rw [ite_elem_eq b1 P_blk (w1 a) M, ite_elem_eq b2 P2 (w2 a) M,
      ite_elem_eq b3 P_blk (w3 a) M, ite_elem_eq b4 P_blk (w4 a) M]
    change indS a * (∑ u1 ∈ S1, ∏ p ∈ u1, w1 a p) * (∑ u2 ∈ S2, ∏ p ∈ u2, w2 a p) *
        (∑ u3 ∈ S3, ∏ p ∈ u3, w3 a p) * (∑ u4 ∈ S4, ∏ p ∈ u4, w4 a p) = _
    rw [show indS a * (∑ u1 ∈ S1, ∏ p ∈ u1, w1 a p) = ∑ u1 ∈ S1, indS a * ∏ p ∈ u1, w1 a p from Finset.mul_sum _ _ _]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [show (indS a * ∏ p ∈ u1, w1 a p) * (∑ u2 ∈ S2, ∏ p ∈ u2, w2 a p) =
        ∑ u2 ∈ S2, indS a * (∏ p ∈ u1, w1 a p) * (∏ p ∈ u2, w2 a p) from Finset.mul_sum _ _ _]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    rw [show (indS a * (∏ p ∈ u1, w1 a p) * (∏ p ∈ u2, w2 a p)) * (∑ u3 ∈ S3, ∏ p ∈ u3, w3 a p) =
        ∑ u3 ∈ S3, indS a * (∏ p ∈ u1, w1 a p) * (∏ p ∈ u2, w2 a p) * (∏ p ∈ u3, w3 a p) from Finset.mul_sum _ _ _]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u3 _ => ?_
    exact Finset.mul_sum _ _ _
  change (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
      indS a * (if b1 then elementary P_blk (w1 a) M else 1) *
      (if b2 then elementary P2 (w2 a) M else 1) *
      (if b3 then elementary P_blk (w3 a) M else 1) *
      (if b4 then elementary P_blk (w4 a) M else 1) ≤ _
  simp_rw [hopt_sum]
  have hswap : (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
      ∑ u1 ∈ S1, ∑ u2 ∈ S2, ∑ u3 ∈ S3, ∑ u4 ∈ S4,
        indS a * (∏ p ∈ u1, w1 a p) * (∏ p ∈ u2, w2 a p) * (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) =
      ∑ u1 ∈ S1, ∑ u2 ∈ S2, ∑ u3 ∈ S3, ∑ u4 ∈ S4,
        (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
          indS a * (∏ p ∈ u1, w1 a p) * (∏ p ∈ u2, w2 a p) * (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u1 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u2 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun u3 _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hswap]
  have hQ_cast : (Q_blk : ℝ) = ∏ p ∈ P_blk, (p : ℝ) := by dsimp [Q_blk]; push_cast; rfl
  have hterm_le : ∀ u1 ∈ S1, ∀ u2 ∈ S2, ∀ u3 ∈ S3, ∀ u4 ∈ S4,
      (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
        indS a * (∏ p ∈ u1, w1 a p) * (∏ p ∈ u2, w2 a p) * (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) ≤
      (∏ p ∈ S_blk, (1 : ℝ) / p) *
        ((∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p) *
         (∏ p ∈ u3 \ (u1 ∪ u2), (1 : ℝ) / p) * (∏ p ∈ u4 \ (u1 ∪ u2), (1 : ℝ) / p)) := by
    intro u1 hu1 u2 hu2 u3 hu3 u4 hu4
    have hu1s : u1 ⊆ P_blk := by dsimp [S1] at hu1; split_ifs at hu1; exact (Finset.mem_powersetCard.mp hu1).1; rw [Finset.mem_singleton.mp hu1]; exact Finset.empty_subset _
    have hu2s : u2 ⊆ P_blk := by dsimp [S2] at hu2; split_ifs at hu2; exact (Finset.mem_powersetCard.mp hu2).1.trans Finset.sdiff_subset; rw [Finset.mem_singleton.mp hu2]; exact Finset.empty_subset _
    have hu3s : u3 ⊆ P_blk := by dsimp [S3] at hu3; split_ifs at hu3; exact (Finset.mem_powersetCard.mp hu3).1; rw [Finset.mem_singleton.mp hu3]; exact Finset.empty_subset _
    have hu4s : u4 ⊆ P_blk := by dsimp [S4] at hu4; split_ifs at hu4; exact (Finset.mem_powersetCard.mp hu4).1; rw [Finset.mem_singleton.mp hu4]; exact Finset.empty_subset _
    have hu2W : Disjoint u2 S_blk := by
      dsimp [S2] at hu2; split_ifs at hu2
      · exact Finset.disjoint_left.mpr fun p hp2 hpS => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hu2).1 hp2)).2 (hSW hpS)
      · rw [Finset.mem_singleton.mp hu2]; exact Finset.disjoint_empty_left _
    have havg := prod_one_over_prime_range_avg P_blk S_blk u1 u2 u3 u4 m hPr hS_sub hSm hu1s hu2s hu3s hu4s
    rw [hQ_cast]
    refine havg.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => by positivity))
    split_ifs with hc
    · have hsdiff : (u1 ∪ u2 ∪ u3 ∪ u4) \ S_blk = u1 ∪ u2 ∪ u3 ∪ u4 := by
        apply Finset.sdiff_eq_self_of_disjoint
        have h1d : Disjoint (u1 ∪ u3 ∪ u4) S_blk := hc.2.2
        rw [Finset.disjoint_left] at h1d hu2W ⊢
        intro p hp hpS
        simp only [Finset.mem_union] at hp
        rcases hp with ((hp1 | hp2) | hp3) | hp4
        · exact h1d (by simp [hp1]) hpS
        · exact hu2W hp2 hpS
        · exact h1d (by simp [hp3]) hpS
        · exact h1d (by simp [hp4]) hpS
      rw [hsdiff]
      have hset_eq : u1 ∪ u2 ∪ u3 ∪ u4 = u1 ∪ u2 ∪ (u3 \ (u1 ∪ u2)) ∪ (u4 \ (u1 ∪ u2)) := by
        ext p; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hset_eq, Finset.prod_union, Finset.prod_union, Finset.prod_union]
      · exact hc.1
      · exact Finset.disjoint_left.mpr fun p h12 h3d => (Finset.mem_sdiff.mp h3d).2 h12
      · refine Finset.disjoint_left.mpr fun p hp123 hp4d => ?_
        have h4d := Finset.mem_sdiff.mp hp4d
        simp only [Finset.mem_union] at hp123
        rcases hp123 with (hp1 | hp2) | hp3d
        · exact h4d.2 (Finset.mem_union_left _ hp1)
        · exact h4d.2 (Finset.mem_union_right _ hp2)
        · exact Finset.disjoint_left.mp hc.2.1 (Finset.mem_sdiff.mp hp3d).1 h4d.1
    · positivity
  have hsum_all : ∑ u1 ∈ S1, ∑ u2 ∈ S2, ∑ u3 ∈ S3, ∑ u4 ∈ S4,
        (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
          indS a * (∏ p ∈ u1, w1 a p) * (∏ p ∈ u2, w2 a p) * (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) ≤
      (∏ p ∈ S_blk, (1 : ℝ) / p) *
        ∑ u1 ∈ S1, ∑ u2 ∈ S2,
          (∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p) *
          ((∑ u3 ∈ S3, ∏ p ∈ u3 \ (u1 ∪ u2), (1 : ℝ) / p) *
           (∑ u4 ∈ S4, ∏ p ∈ u4 \ (u1 ∪ u2), (1 : ℝ) / p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u1 hu1 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u2 hu2 => ?_
    have hfactor : (∏ p ∈ S_blk, (1 : ℝ) / p) * ((∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p) *
          ((∑ u3 ∈ S3, ∏ p ∈ u3 \ (u1 ∪ u2), (1 : ℝ) / p) *
           (∑ u4 ∈ S4, ∏ p ∈ u4 \ (u1 ∪ u2), (1 : ℝ) / p))) =
        ∑ u3 ∈ S3, ∑ u4 ∈ S4, (∏ p ∈ S_blk, (1 : ℝ) / p) *
          ((∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p) *
           (∏ p ∈ u3 \ (u1 ∪ u2), (1 : ℝ) / p) * (∏ p ∈ u4 \ (u1 ∪ u2), (1 : ℝ) / p)) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u3 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u4 _ => by ring
    rw [hfactor]
    exact Finset.sum_le_sum fun u3 hu3 => Finset.sum_le_sum fun u4 hu4 => hterm_le u1 hu1 u2 hu2 u3 hu3 u4 hu4
  refine hsum_all.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => by positivity))
  by_cases hsm_blk : P_blk.card ≤ 1 ∧ 6 ≤ r
  · rw [if_pos hsm_blk]
    have hM_gt : P_blk.card < M := by dsimp [M]; omega
    have hP2_gt : P2.card < M := (Finset.card_le_card Finset.sdiff_subset).trans_lt hM_gt
    have hpc1 : P_blk.powersetCard M = ∅ := Finset.powersetCard_eq_empty.mpr hM_gt
    have hpc2 : P2.powersetCard M = ∅ := Finset.powersetCard_eq_empty.mpr hP2_gt
    rcases Bool.eq_false_or_eq_true b1 with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true b2 with h2 | h2 <;>
      rcases Bool.eq_false_or_eq_true b3 with h3 | h3 <;>
      rcases Bool.eq_false_or_eq_true b4 with h4 | h4 <;>
      simp [S1, S2, S3, S4, h1, h2, h3, h4, hpc1, hpc2] at hb_any ⊢
  · rw [if_neg hsm_blk]
    have hE_blk : ∑ u ∈ P_blk.powersetCard M, ∏ p ∈ u, (1 : ℝ) / p ≤ (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) :=
      (elementary_le_sum_pow_div_factorial P_blk (fun p => (1 : ℝ) / p) (fun _ _ => by positivity) M).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hSum M) (Nat.cast_nonneg _))
    have hE_P2 : ∑ u ∈ P2.powersetCard M, ∏ p ∈ u, (1 : ℝ) / p ≤ (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) := by
      have hSum2 : ∑ p ∈ P2, (1 : ℝ) / p ≤ 1 / 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity).trans hSum
      exact (elementary_le_sum_pow_div_factorial P2 (fun p => (1 : ℝ) / p) (fun _ _ => by positivity) M).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hSum2 M) (Nat.cast_nonneg _))
    by_cases h12 : b1 = false ∧ b2 = false
    · rcases h12 with ⟨rfl, rfl⟩
      have hb34 : b3 = true ∨ b4 = true := by cases b3 <;> cases b4 <;> simp at hb_any ⊢
      have hS12 : S1 = {∅} ∧ S2 = {∅} := ⟨rfl, rfl⟩
      rw [hS12.1, hS12.2]
      simp only [Finset.sum_singleton, Finset.prod_empty, Finset.empty_union, Finset.sdiff_empty, one_mul]
      have h1M_le : (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) ≤ 1 := by
        have hnum : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hden : (1 : ℝ) ≤ (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
        exact div_le_one_of_le₀ (hnum.trans hden) (Nat.cast_nonneg _)
      have hhalf_le : (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) ≤ 8 * (2 : ℝ) ^ M / (M.factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        calc (1 / 2 : ℝ) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
          _ ≤ 8 * (2 : ℝ) ^ M := le_mul_of_one_le_left (by positivity) (by norm_num)
      by_cases h3 : b3 = true <;> by_cases h4 : b4 = true
      · simp only [S3, S4, h3, h4, ↓reduceIte]
        have hm := mul_le_mul hE_blk hE_blk (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
        have hle := (hm.trans (mul_le_mul_of_nonneg_left h1M_le (by positivity))).trans_eq (mul_one _)
        exact hle.trans hhalf_le
      · have h4f : b4 = false := Bool.eq_false_iff.mpr h4
        simp only [S3, S4, h3, h4f, Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, Finset.prod_empty, mul_one]
        exact hE_blk.trans hhalf_le
      · have h3f : b3 = false := Bool.eq_false_iff.mpr h3
        simp only [S3, S4, h3f, h4, Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, Finset.prod_empty, one_mul]
        exact hE_blk.trans hhalf_le
      · exfalso
        rcases hb34 with hb | hb
        · exact h3 hb
        · exact h4 hb
    · have h34_bd : ∀ A : Finset ℕ, (∑ u3 ∈ S3, ∏ p ∈ u3 \ A, (1 : ℝ) / p) *
            (∑ u4 ∈ S4, ∏ p ∈ u4 \ A, (1 : ℝ) / p) ≤
          (if b3 then 2 * (2 : ℝ) ^ A.card else 1) * (if b4 then 2 * (2 : ℝ) ^ A.card else 1) := fun A => by
        refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          (by split_ifs <;> positivity)
        · by_cases hb3 : b3 = true
          · dsimp [S3]; rw [if_pos hb3, if_pos hb3]; exact powersetCard_sdiff_sum_le P_blk A M hSum
          · have hb3f : b3 = false := Bool.eq_false_iff.mpr hb3
            dsimp [S3]; rw [if_neg (by simp [hb3f]), if_neg (by simp [hb3f])]; simp
        · by_cases hb4 : b4 = true
          · dsimp [S4]; rw [if_pos hb4, if_pos hb4]; exact powersetCard_sdiff_sum_le P_blk A M hSum
          · have hb4f : b4 = false := Bool.eq_false_iff.mpr hb4
            dsimp [S4]; rw [if_neg (by simp [hb4f]), if_neg (by simp [hb4f])]; simp
      have hA12_bd : ∀ u1 ∈ S1, ∀ u2 ∈ S2,
          (if b3 then 2 * (2 : ℝ) ^ (u1 ∪ u2).card else 1) * (if b4 then 2 * (2 : ℝ) ^ (u1 ∪ u2).card else 1) ≤
          (if b1 && b2 then 4 * (4 : ℝ) ^ (2 * M) else if b1 || b2 then 4 * (4 : ℝ) ^ M else 4) := fun u1 hu1 u2 hu2 => by
        have hc1 : u1.card = if b1 then M else 0 := by
          dsimp [S1] at hu1
          by_cases hb1 : b1 = true
          · rw [if_pos hb1] at hu1 ⊢; exact (Finset.mem_powersetCard.mp hu1).2
          · rw [if_neg hb1] at hu1 ⊢; rw [Finset.mem_singleton.mp hu1]; rfl
        have hc2 : u2.card = if b2 then M else 0 := by
          dsimp [S2] at hu2
          by_cases hb2 : b2 = true
          · rw [if_pos hb2] at hu2 ⊢; exact (Finset.mem_powersetCard.mp hu2).2
          · rw [if_neg hb2] at hu2 ⊢; rw [Finset.mem_singleton.mp hu2]; rfl
        have huc : (u1 ∪ u2).card ≤ u1.card + u2.card := Finset.card_union_le u1 u2
        have h34_4 : (if b3 then 2 * (2 : ℝ) ^ (u1 ∪ u2).card else 1) * (if b4 then 2 * (2 : ℝ) ^ (u1 ∪ u2).card else 1) ≤
            4 * (4 : ℝ) ^ (u1 ∪ u2).card := by
          have h2ge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (u1 ∪ u2).card := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (u1 ∪ u2).card := one_le_pow₀ (by norm_num)
            linarith
          have hsq : (2 * (2 : ℝ) ^ (u1 ∪ u2).card) * (2 * (2 : ℝ) ^ (u1 ∪ u2).card) = 4 * (4 : ℝ) ^ (u1 ∪ u2).card := by
            rw [show (4 : ℝ) ^ (u1 ∪ u2).card = ((2 : ℝ) ^ 2) ^ (u1 ∪ u2).card by norm_num, ← pow_mul, mul_comm 2]; ring
          rw [← hsq]
          exact mul_le_mul (by split_ifs <;> linarith) (by split_ifs <;> linarith) (by split_ifs <;> positivity) (by positivity)
        refine h34_4.trans ?_
        by_cases h1 : b1 = true <;> by_cases h2 : b2 = true
        · simp only [h1, h2, Bool.and_self, ↓reduceIte] at hc1 hc2 ⊢
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
        · have h2f : b2 = false := Bool.eq_false_iff.mpr h2
          simp only [h1, h2f, Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
        · have h1f : b1 = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, h2, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hc1 hc2 ⊢
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
        · have h1f : b1 = false := Bool.eq_false_iff.mpr h1
          have h2f : b2 = false := Bool.eq_false_iff.mpr h2
          simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or] at hc1 hc2 ⊢
          have : (u1 ∪ u2).card = 0 := by omega
          simp [this]
      have h2M_le : ∀ k, (2 : ℝ) ^ k / (k.factorial : ℝ) ≤ 2 := fun k => by
        induction k with
        | zero => norm_num
        | @succ n ih =>
          have hstep : (2 : ℝ) ^ (n + 1) / (((n + 1).factorial : ℕ) : ℝ) =
              ((2 : ℝ) ^ n / ((n.factorial : ℕ) : ℝ)) * (2 / ((n + 1 : ℕ) : ℝ)) := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
          rw [hstep]
          rcases eq_or_ne n 0 with rfl | hn0
          · norm_num [Nat.factorial]
          · have hle1 : (2 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 2 ≤ n + 1)
            exact (mul_le_mul ih hle1 (by positivity) (by positivity)).trans_eq (mul_one _)
      calc ∑ u1 ∈ S1, ∑ u2 ∈ S2, (∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p) *
              ((∑ u3 ∈ S3, ∏ p ∈ u3 \ (u1 ∪ u2), (1 : ℝ) / p) * (∑ u4 ∈ S4, ∏ p ∈ u4 \ (u1 ∪ u2), (1 : ℝ) / p))
          ≤ ∑ u1 ∈ S1, ∑ u2 ∈ S2, (∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p) *
              (if b1 && b2 then 4 * (4 : ℝ) ^ (2 * M) else if b1 || b2 then 4 * (4 : ℝ) ^ M else 4) := by
            refine Finset.sum_le_sum fun u1 hu1 => Finset.sum_le_sum fun u2 hu2 =>
              mul_le_mul_of_nonneg_left ((h34_bd (u1 ∪ u2)).trans (hA12_bd u1 hu1 u2 hu2)) (by positivity)
        _ = (∑ u1 ∈ S1, ∏ p ∈ u1, (1 : ℝ) / p) * (∑ u2 ∈ S2, ∏ p ∈ u2, (1 : ℝ) / p) *
              (if b1 && b2 then 4 * (4 : ℝ) ^ (2 * M) else if b1 || b2 then 4 * (4 : ℝ) ^ M else 4) := by
            have hs12 : ∑ u1 ∈ S1, ∑ u2 ∈ S2, (∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p) =
                (∑ u1 ∈ S1, ∏ p ∈ u1, (1 : ℝ) / p) * (∑ u2 ∈ S2, ∏ p ∈ u2, (1 : ℝ) / p) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u1 _ => (Finset.mul_sum _ _ _).symm
            calc ∑ u1 ∈ S1, ∑ u2 ∈ S2, (∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p) *
                    (if b1 && b2 then 4 * (4 : ℝ) ^ (2 * M) else if b1 || b2 then 4 * (4 : ℝ) ^ M else 4)
                = (∑ u1 ∈ S1, ∑ u2 ∈ S2, (∏ p ∈ u1, (1 : ℝ) / p) * (∏ p ∈ u2, (1 : ℝ) / p)) *
                    (if b1 && b2 then 4 * (4 : ℝ) ^ (2 * M) else if b1 || b2 then 4 * (4 : ℝ) ^ M else 4) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u1 _ => (Finset.sum_mul _ _ _).symm
              _ = _ := by rw [hs12]
        _ ≤ 8 * (2 : ℝ) ^ M / (M.factorial : ℝ) := by
            have hhalf_4_eq : (1 / 2 : ℝ) ^ M * (4 : ℝ) ^ M = (2 : ℝ) ^ M := by rw [← mul_pow]; norm_num
            by_cases h1 : b1 = true <;> by_cases h2 : b2 = true
            · simp only [S1, S2, h1, h2, ↓reduceIte, Bool.and_self]
              have hsq_4 : (4 : ℝ) ^ (2 * M) = (4 : ℝ) ^ M * (4 : ℝ) ^ M := by rw [two_mul, pow_add]
              calc (∑ u1 ∈ P_blk.powersetCard M, ∏ p ∈ u1, (1 : ℝ) / p) *
                    (∑ u2 ∈ P2.powersetCard M, ∏ p ∈ u2, (1 : ℝ) / p) * (4 * (4 : ℝ) ^ (2 * M))
                  ≤ ((1 / 2 : ℝ) ^ M / (M.factorial : ℝ)) * ((1 / 2 : ℝ) ^ M / (M.factorial : ℝ)) *
                      (4 * ((4 : ℝ) ^ M * (4 : ℝ) ^ M)) := by
                    rw [← hsq_4]
                    exact mul_le_mul (mul_le_mul hE_blk hE_P2 (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
                      le_rfl (by positivity) (by positivity)
                _ = 4 * ((1 / 2 : ℝ) ^ M * (4 : ℝ) ^ M / (M.factorial : ℝ)) *
                      ((1 / 2 : ℝ) ^ M * (4 : ℝ) ^ M / (M.factorial : ℝ)) := by ring
                _ = 4 * ((2 : ℝ) ^ M / (M.factorial : ℝ)) * ((2 : ℝ) ^ M / (M.factorial : ℝ)) := by
                    rw [hhalf_4_eq]
                _ ≤ 4 * 2 * ((2 : ℝ) ^ M / (M.factorial : ℝ)) := by
                    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2M_le M) (by norm_num)) (by positivity)
                _ = 8 * (2 : ℝ) ^ M / (M.factorial : ℝ) := by ring
            · have h2f : b2 = false := Bool.eq_false_iff.mpr h2
              simp only [S1, S2, h1, h2f, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.true_or,
                Finset.sum_singleton, Finset.prod_empty, mul_one]
              calc (∑ u1 ∈ P_blk.powersetCard M, ∏ p ∈ u1, (1 : ℝ) / p) * (4 * (4 : ℝ) ^ M)
                  ≤ ((1 / 2 : ℝ) ^ M / (M.factorial : ℝ)) * (4 * (4 : ℝ) ^ M) :=
                    mul_le_mul_of_nonneg_right hE_blk (by positivity)
                _ = 4 * ((1 / 2 : ℝ) ^ M * (4 : ℝ) ^ M) / (M.factorial : ℝ) := by ring
                _ = 4 * (2 : ℝ) ^ M / (M.factorial : ℝ) := by rw [hhalf_4_eq]
                _ ≤ 8 * (2 : ℝ) ^ M / (M.factorial : ℝ) := by
                    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
                    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity]
            · have h1f : b1 = false := Bool.eq_false_iff.mpr h1
              simp only [S1, S2, h1f, h2, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or,
                Finset.sum_singleton, Finset.prod_empty, one_mul]
              calc (∑ u2 ∈ P2.powersetCard M, ∏ p ∈ u2, (1 : ℝ) / p) * (4 * (4 : ℝ) ^ M)
                  ≤ ((1 / 2 : ℝ) ^ M / (M.factorial : ℝ)) * (4 * (4 : ℝ) ^ M) :=
                    mul_le_mul_of_nonneg_right hE_P2 (by positivity)
                _ = 4 * ((1 / 2 : ℝ) ^ M * (4 : ℝ) ^ M) / (M.factorial : ℝ) := by ring
                _ = 4 * (2 : ℝ) ^ M / (M.factorial : ℝ) := by rw [hhalf_4_eq]
                _ ≤ 8 * (2 : ℝ) ^ M / (M.factorial : ℝ) := by
                    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
                    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ M by positivity]
            · exfalso; exact h12 ⟨Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2⟩

lemma four_slot_block_error_bound
    (P_blk S_blk P_W_blk : Finset ℕ) (r m : ℕ)
    (hPr : ∀ p ∈ P_blk, Nat.Prime p ∧ 5 ≤ p)
    (hS_sub : S_blk ⊆ P_blk) (hSW : S_blk ⊆ P_W_blk)
    (hSm : ∀ p ∈ S_blk, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4)
    (hSum : ∑ p ∈ P_blk, (1 : ℝ) / p ≤ 1 / 2) :
    let Q_blk := ∏ p ∈ P_blk, p
    let w1 : ℕ → ℕ → ℝ := fun a p => if a % p = 0 then (1 : ℝ) else 0
    let w2 : ℕ → ℕ → ℝ := fun a p => if (a + 2) % p = 0 then (1 : ℝ) else 0
    let w3 : ℕ → ℕ → ℝ := fun a p => if a % p = m % p then (1 : ℝ) else 0
    let w4 : ℕ → ℕ → ℝ := fun a p => if a % p = (m + 2) % p then (1 : ℝ) else 0
    let indS : ℕ → ℝ := fun a => if ∀ p ∈ S_blk, (a + 2) % p = 0 then (1 : ℝ) else 0
    let k3 : ℕ → ℝ := fun p => if p ∣ m ∨ p ∣ m + 2 then (2 : ℝ) else 3
    let k4 : ℕ → ℝ := fun p => if p ∣ m + 2 then (2 : ℝ) else if p ∣ m ∨ p ∣ m + 4 then 3 else 4
    let M := 2 * r + 1
    let errB : ℝ := if P_blk.card ≤ 1 ∧ 6 ≤ r then 0 else 120 * (2 : ℝ) ^ M / (M.factorial : ℝ)
    (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
      indS a * truncation P_blk (w1 a) (2 * r) * truncation (P_blk \ P_W_blk) (w2 a) (2 * r) *
        truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r) ≤
      (∏ p ∈ S_blk, (1 : ℝ) / p) *
        ((∏ p ∈ ((P_blk ∩ P_W_blk) \ S_blk), (1 - k3 p / (p : ℝ))) *
         (∏ p ∈ (P_blk \ P_W_blk), (1 - k4 p / (p : ℝ))) + errB) := by
  classical
  intro Q_blk w1 w2 w3 w4 indS k3 k4 M errB
  have hQ_pos : (0 : ℝ) < (Q_blk : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => (hPr p hp).1.pos
  let P2 : Finset ℕ := P_blk \ P_W_blk
  let I1 : ℕ → ℝ := fun a => ∏ p ∈ P_blk, (1 - w1 a p)
  let I2 : ℕ → ℝ := fun a => ∏ p ∈ P2, (1 - w2 a p)
  let I3 : ℕ → ℝ := fun a => ∏ p ∈ P_blk, (1 - w3 a p)
  let I4 : ℕ → ℝ := fun a => ∏ p ∈ P_blk, (1 - w4 a p)
  let E1 : ℕ → ℝ := fun a => elementary P_blk (w1 a) M
  let E2 : ℕ → ℝ := fun a => elementary P2 (w2 a) M
  let E3 : ℕ → ℝ := fun a => elementary P_blk (w3 a) M
  let E4 : ℕ → ℝ := fun a => elementary P_blk (w4 a) M
  have hbon_bound : ∀ (P : Finset ℕ) (w : ℕ → ℝ) (I E : ℝ),
      (∀ p ∈ P, w p = 0 ∨ w p = 1) →
      I = ∏ p ∈ P, (1 - w p) → E = elementary P w M →
      0 ≤ truncation P w (2 * r) ∧ truncation P w (2 * r) ≤ I + E ∧ 0 ≤ I ∧ I ≤ 1 ∧ 0 ≤ E := by
    intro P w I E hw hI hE
    have hw01 : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1 := fun p hp => by rcases hw p hp with h | h <;> simp [h]
    have hb := bonferroni P w hw01 (2 * r)
    simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
    have hIb := prod_one_sub_ind_bounds P w hw
    have hEnn : 0 ≤ E := hE ▸ elementary_nonneg P w (fun p hp => (hw01 p hp).1) M
    refine ⟨by linarith [hb.1, hIb.1, hI], by linarith [hb.2, hI, hE], hI ▸ hIb.1, hI ▸ hIb.2, hEnn⟩
  have hpoint : ∀ a, indS a * truncation P_blk (w1 a) (2 * r) * truncation P2 (w2 a) (2 * r) *
        truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r) ≤
      indS a * I1 a * I2 a * I3 a * I4 a +
        (indS a * (if true then E1 a else 1) * (if false then E2 a else 1) * (if false then E3 a else 1) * (if false then E4 a else 1) +
         indS a * (if false then E1 a else 1) * (if true then E2 a else 1) * (if false then E3 a else 1) * (if false then E4 a else 1) +
         indS a * (if true then E1 a else 1) * (if true then E2 a else 1) * (if false then E3 a else 1) * (if false then E4 a else 1) +
         indS a * (if false then E1 a else 1) * (if false then E2 a else 1) * (if true then E3 a else 1) * (if false then E4 a else 1) +
         indS a * (if false then E1 a else 1) * (if false then E2 a else 1) * (if false then E3 a else 1) * (if true then E4 a else 1) +
         indS a * (if false then E1 a else 1) * (if false then E2 a else 1) * (if true then E3 a else 1) * (if true then E4 a else 1) +
         indS a * (if true then E1 a else 1) * (if false then E2 a else 1) * (if true then E3 a else 1) * (if false then E4 a else 1) +
         indS a * (if true then E1 a else 1) * (if false then E2 a else 1) * (if false then E3 a else 1) * (if true then E4 a else 1) +
         indS a * (if true then E1 a else 1) * (if false then E2 a else 1) * (if true then E3 a else 1) * (if true then E4 a else 1) +
         indS a * (if false then E1 a else 1) * (if true then E2 a else 1) * (if true then E3 a else 1) * (if false then E4 a else 1) +
         indS a * (if false then E1 a else 1) * (if true then E2 a else 1) * (if false then E3 a else 1) * (if true then E4 a else 1) +
         indS a * (if false then E1 a else 1) * (if true then E2 a else 1) * (if true then E3 a else 1) * (if true then E4 a else 1) +
         indS a * (if true then E1 a else 1) * (if true then E2 a else 1) * (if true then E3 a else 1) * (if false then E4 a else 1) +
         indS a * (if true then E1 a else 1) * (if true then E2 a else 1) * (if false then E3 a else 1) * (if true then E4 a else 1) +
         indS a * (if true then E1 a else 1) * (if true then E2 a else 1) * (if true then E3 a else 1) * (if true then E4 a else 1)) := fun a => by
    have hb1 := hbon_bound P_blk (w1 a) (I1 a) (E1 a) (fun p _ => by dsimp [w1]; split_ifs <;> simp) rfl rfl
    have hb2 := hbon_bound P2 (w2 a) (I2 a) (E2 a) (fun p _ => by dsimp [w2]; split_ifs <;> simp) rfl rfl
    have hb3 := hbon_bound P_blk (w3 a) (I3 a) (E3 a) (fun p _ => by dsimp [w3]; split_ifs <;> simp) rfl rfl
    have hb4 := hbon_bound P_blk (w4 a) (I4 a) (E4 a) (fun p _ => by dsimp [w4]; split_ifs <;> simp) rfl rfl
    have hs : 0 ≤ indS a := by dsimp [indS]; split_ifs <;> norm_num
    have hprod_4 : truncation P_blk (w1 a) (2 * r) * truncation P2 (w2 a) (2 * r) *
          truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r) ≤
        ((I1 a + E1 a) * (I2 a + E2 a)) * ((I3 a + E3 a) * (I4 a + E4 a)) := by
      have h12 := mul_le_mul hb1.2.1 hb2.2.1 hb2.1 (by linarith [hb1.2.2.1, hb1.2.2.2.2])
      have h3 := mul_le_mul h12 hb3.2.1 hb3.1 (mul_nonneg (by linarith [hb1.2.2.1, hb1.2.2.2.2]) (by linarith [hb2.2.2.1, hb2.2.2.2.2]))
      have h4 := mul_le_mul h3 hb4.2.1 hb4.1 (mul_nonneg (mul_nonneg (by linarith [hb1.2.2.1, hb1.2.2.2.2]) (by linarith [hb2.2.2.1, hb2.2.2.2.2])) (by linarith [hb3.2.2.1, hb3.2.2.2.2]))
      exact h4.trans_eq (by ring)
    have h12_1 : I1 a * I2 a ≤ 1 := mul_le_one₀ hb1.2.2.2.1 hb2.2.2.1 hb2.2.2.2.1
    have hA : (I1 a + E1 a) * (I2 a + E2 a) ≤ I1 a * I2 a + (E1 a + E2 a + E1 a * E2 a) := by
      have hI1E2 : I1 a * E2 a ≤ E2 a := mul_le_of_le_one_left hb2.2.2.2.2 hb1.2.2.2.1
      have hE1I2 : E1 a * I2 a ≤ E1 a := mul_le_of_le_one_right hb1.2.2.2.2 hb2.2.2.2.1
      linarith
    have hB : (I3 a + E3 a) * (I4 a + E4 a) ≤ I3 a * I4 a + (E3 a + E4 a + E3 a * E4 a) := by
      have hI3E4 : I3 a * E4 a ≤ E4 a := mul_le_of_le_one_left hb4.2.2.2.2 hb3.2.2.2.1
      have hE3I4 : E3 a * I4 a ≤ E3 a := mul_le_of_le_one_right hb3.2.2.2.2 hb4.2.2.2.1
      linarith
    have hA_nn : 0 ≤ I1 a * I2 a + (E1 a + E2 a + E1 a * E2 a) := by
      have hI12_nn := mul_nonneg hb1.2.2.1 hb2.2.2.1
      have hE12_nn := mul_nonneg hb1.2.2.2.2 hb2.2.2.2.2
      linarith [hb1.2.2.2.2, hb2.2.2.2.2]
    have hB_nn : 0 ≤ (I3 a + E3 a) * (I4 a + E4 a) :=
      mul_nonneg (by linarith [hb3.2.2.1, hb3.2.2.2.2]) (by linarith [hb4.2.2.1, hb4.2.2.2.2])
    have hAB := hprod_4.trans (mul_le_mul hA hB hB_nn hA_nn)
    have hI34_1 : I3 a * I4 a ≤ 1 := mul_le_one₀ hb3.2.2.2.1 hb4.2.2.1 hb4.2.2.2.1
    have hE34_nn : 0 ≤ E3 a + E4 a + E3 a * E4 a := by
      have := mul_nonneg hb3.2.2.2.2 hb4.2.2.2.2; linarith [hb3.2.2.2.2, hb4.2.2.2.2]
    have hE12_nn : 0 ≤ E1 a + E2 a + E1 a * E2 a := by
      have := mul_nonneg hb1.2.2.2.2 hb2.2.2.2.2; linarith [hb1.2.2.2.2, hb2.2.2.2.2]
    have hI12_err : (I1 a * I2 a) * (E3 a + E4 a + E3 a * E4 a) ≤ E3 a + E4 a + E3 a * E4 a :=
      mul_le_of_le_one_left hE34_nn h12_1
    have hA_err : (E1 a + E2 a + E1 a * E2 a) * (I3 a * I4 a + (E3 a + E4 a + E3 a * E4 a)) ≤
        (E1 a + E2 a + E1 a * E2 a) * (1 + E3 a + E4 a + E3 a * E4 a) :=
      mul_le_mul_of_nonneg_left (by linarith [hI34_1]) hE12_nn
    have hAB_exp : (I1 a * I2 a + (E1 a + E2 a + E1 a * E2 a)) * (I3 a * I4 a + (E3 a + E4 a + E3 a * E4 a)) =
        I1 a * I2 a * I3 a * I4 a + (I1 a * I2 a) * (E3 a + E4 a + E3 a * E4 a) +
          (E1 a + E2 a + E1 a * E2 a) * (I3 a * I4 a + (E3 a + E4 a + E3 a * E4 a)) := by ring
    have hstep : truncation P_blk (w1 a) (2 * r) * truncation P2 (w2 a) (2 * r) *
          truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r) ≤
        I1 a * I2 a * I3 a * I4 a +
          (E1 a + E2 a + E1 a * E2 a) * (1 + E3 a + E4 a + E3 a * E4 a) + (E3 a + E4 a + E3 a * E4 a) := by
      linarith [hAB, hAB_exp, hI12_err, hA_err]
    have hexpand : indS a * (I1 a * I2 a * I3 a * I4 a +
          (E1 a + E2 a + E1 a * E2 a) * (1 + E3 a + E4 a + E3 a * E4 a) + (E3 a + E4 a + E3 a * E4 a)) =
        indS a * I1 a * I2 a * I3 a * I4 a +
        (indS a * E1 a * 1 * 1 * 1 + indS a * 1 * E2 a * 1 * 1 + indS a * E1 a * E2 a * 1 * 1 +
         indS a * 1 * 1 * E3 a * 1 + indS a * 1 * 1 * 1 * E4 a + indS a * 1 * 1 * E3 a * E4 a +
         indS a * E1 a * 1 * E3 a * 1 + indS a * E1 a * 1 * 1 * E4 a + indS a * E1 a * 1 * E3 a * E4 a +
         indS a * 1 * E2 a * E3 a * 1 + indS a * 1 * E2 a * 1 * E4 a + indS a * 1 * E2 a * E3 a * E4 a +
         indS a * E1 a * E2 a * E3 a * 1 + indS a * E1 a * E2 a * 1 * E4 a + indS a * E1 a * E2 a * E3 a * E4 a) := by ring
    have hmul_s := (mul_le_mul_of_nonneg_left hstep hs).trans_eq hexpand
    calc indS a * truncation P_blk (w1 a) (2 * r) * truncation P2 (w2 a) (2 * r) *
          truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r)
        = indS a * (truncation P_blk (w1 a) (2 * r) * truncation P2 (w2 a) (2 * r) *
            truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r)) := by ring
      _ ≤ _ := hmul_s
      _ = _ := by simp only [Bool.false_eq_true, ↓reduceIte]
  have hsum_le : (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
        indS a * truncation P_blk (w1 a) (2 * r) * truncation P2 (w2 a) (2 * r) *
          truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r) ≤
      (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, indS a * I1 a * I2 a * I3 a * I4 a +
        15 * ((∏ p ∈ S_blk, (1 : ℝ) / p) * (if P_blk.card ≤ 1 ∧ 6 ≤ r then 0 else 8 * (2 : ℝ) ^ M / (M.factorial : ℝ))) := by
    have hpt := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range Q_blk) fun a _ => hpoint a) (inv_nonneg.mpr hQ_pos.le)
    simp only [Finset.sum_add_distrib, mul_add, Bool.false_eq_true, ↓reduceIte, mul_one] at hpt
    refine hpt.trans (add_le_add le_rfl ?_)
    have ho : ∀ b1 b2 b3 b4 : Bool, (b1 || b2 || b3 || b4) = true →
        (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
          indS a * (if b1 = true then E1 a else 1) * (if b2 = true then E2 a else 1) *
            (if b3 = true then E3 a else 1) * (if b4 = true then E4 a else 1) ≤
          (∏ p ∈ S_blk, (1 : ℝ) / p) * (if P_blk.card ≤ 1 ∧ 6 ≤ r then 0 else 8 * (2 : ℝ) ^ M / (M.factorial : ℝ)) :=
      fun b1 b2 b3 b4 hb => four_slot_opt_avg P_blk S_blk P_W_blk r m hPr hS_sub hSW hSm hSum b1 b2 b3 b4 hb
    have o1 := ho true false false false (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o1
    have o2 := ho false true false false (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o2
    have o3 := ho true true false false (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o3
    have o4 := ho false false true false (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o4
    have o5 := ho false false false true (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o5
    have o6 := ho false false true true (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o6
    have o7 := ho true false true false (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o7
    have o8 := ho true false false true (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o8
    have o9 := ho true false true true (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o9
    have o10 := ho false true true false (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o10
    have o11 := ho false true false true (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o11
    have o12 := ho false true true true (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o12
    have o13 := ho true true true false (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o13
    have o14 := ho true true false true (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o14
    have o15 := ho true true true true (by decide); simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at o15
    linarith [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15]
  refine hsum_le.trans ?_
  rw [four_slot_main_avg P_blk S_blk P_W_blk m hPr hS_sub hSW hSm]
  have h15_8 : 15 * ((∏ p ∈ S_blk, (1 : ℝ) / p) * (if P_blk.card ≤ 1 ∧ 6 ≤ r then 0 else 8 * (2 : ℝ) ^ M / (M.factorial : ℝ))) =
      (∏ p ∈ S_blk, (1 : ℝ) / p) * errB := by
    dsimp [errB]; split_ifs <;> ring
  rw [h15_8, ← mul_add]

lemma two_slot_block_error_bound
    (P_blk : Finset ℕ) (r m : ℕ)
    (hPr : ∀ p ∈ P_blk, Nat.Prime p ∧ 5 ≤ p)
    (hSum : ∑ p ∈ P_blk, (1 : ℝ) / p ≤ 1 / 2) :
    let Q_blk := ∏ p ∈ P_blk, p
    let w3 : ℕ → ℕ → ℝ := fun a p => if a % p = m % p then (1 : ℝ) else 0
    let w4 : ℕ → ℕ → ℝ := fun a p => if a % p = (m + 2) % p then (1 : ℝ) else 0
    let M := 2 * r + 1
    let errB : ℝ := if P_blk.card ≤ 1 ∧ 6 ≤ r then 0 else 120 * (2 : ℝ) ^ M / (M.factorial : ℝ)
    (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk,
      truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r) ≤
      (∏ p ∈ P_blk, (1 - (2 : ℝ) / (p : ℝ))) + errB := by
  classical
  intro Q_blk w3 w4 M errB
  have hQ_pos : (0 : ℝ) < (Q_blk : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => (hPr p hp).1.pos
  have hQ_cast : (Q_blk : ℝ) = ∏ p ∈ P_blk, (p : ℝ) := by dsimp [Q_blk]; push_cast; rfl
  let I3 : ℕ → ℝ := fun a => ∏ p ∈ P_blk, (1 - w3 a p)
  let I4 : ℕ → ℝ := fun a => ∏ p ∈ P_blk, (1 - w4 a p)
  let E3 : ℕ → ℝ := fun a => elementary P_blk (w3 a) M
  let E4 : ℕ → ℝ := fun a => elementary P_blk (w4 a) M
  have hmain2 : (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, I3 a * I4 a = ∏ p ∈ P_blk, (1 - (2 : ℝ) / (p : ℝ)) := by
    let g2 : ℕ → ℕ → ℝ := fun p r => (1 - if r % p = m % p then (1 : ℝ) else 0) * (1 - if r % p = (m + 2) % p then 1 else 0)
    have hrew : ∀ a, I3 a * I4 a = ∏ p ∈ P_blk, g2 p (a % p) := fun a => by
      dsimp [I3, I4, w3, w4, g2]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 := (hPr p hp).1.pos
      simp only [Nat.mod_mod_of_dvd _ dvd_rfl]
    simp_rw [hrew]; rw [prod_primes_mod_avg P_blk (fun p hp => (hPr p hp).1) g2]
    have hQ_eq : (Q_blk : ℝ)⁻¹ * ∏ p ∈ P_blk, ∑ r ∈ Finset.range p, g2 p r =
        ∏ p ∈ P_blk, (∑ r ∈ Finset.range p, g2 p r) / (p : ℝ) := by
      rw [hQ_cast, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => by ring
    rw [hQ_eq]; refine Finset.prod_congr rfl fun p hp => ?_
    have hpPr := (hPr p hp).1; have hp5 := (hPr p hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpPr.pos
    have hm_ne := mod_p_add_two_ne hp5 m
    let F : Finset ℕ := {m % p, (m + 2) % p}
    have hFsub : F ⊆ Finset.range p := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hpPr.pos)
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (Nat.mod_lt _ hpPr.pos)
    have hterm : ∀ r ∈ Finset.range p, g2 p r = if r ∈ Finset.range p \ F then 1 else 0 := fun r hr => by
      dsimp [g2]; rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      simp only [Finset.mem_sdiff, hr, true_and, F, Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases h1 : r = m % p <;> by_cases h2 : r = (m + 2) % p <;> simp [h1, h2]
    have hFcard2 : F.card = 2 := Finset.card_pair hm_ne
    have h2lep : 2 ≤ p := by
      have hc := Finset.card_le_card hFsub
      rwa [Finset.card_range, hFcard2] at hc
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.card_sdiff_of_subset hFsub, Finset.card_range,
      hFcard2, Nat.cast_sub h2lep]
    push_cast; field_simp [hp_pos.ne']
  have herr34 : (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (E3 a + E4 a + E3 a * E4 a) ≤ errB := by
    have hpair : ∀ (b3 b4 : Bool), (b3 || b4) = true →
        (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (if b3 then E3 a else 1) * (if b4 then E4 a else 1) ≤
          if P_blk.card ≤ 1 ∧ 6 ≤ r then 0 else (2 : ℝ) ^ M / (M.factorial : ℝ) := fun b3 b4 hb34 => by
      let S3 := if b3 then P_blk.powersetCard M else {∅}
      let S4 := if b4 then P_blk.powersetCard M else {∅}
      have hrew : ∀ a, (if b3 then E3 a else 1) * (if b4 then E4 a else 1) =
          ∑ u3 ∈ S3, ∑ u4 ∈ S4, (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) := fun a => by
        rw [ite_elem_eq b3 P_blk (w3 a) M, ite_elem_eq b4 P_blk (w4 a) M]
        change (∑ u3 ∈ S3, ∏ p ∈ u3, w3 a p) * (∑ u4 ∈ S4, ∏ p ∈ u4, w4 a p) = _
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u3 _ => Finset.mul_sum _ _ _
      simp_rw [hrew]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hswap2 : ∀ u3, (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, ∑ u4 ∈ S4, (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) =
          ∑ u4 ∈ S4, (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) := fun u3 => by
        rw [Finset.sum_comm, Finset.mul_sum]
      have hswap_all : ∑ u3 ∈ S3, (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, ∑ u4 ∈ S4, (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) =
          ∑ u3 ∈ S3, ∑ u4 ∈ S4, (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) :=
        Finset.sum_congr rfl fun u3 _ => hswap2 u3
      rw [hswap_all]
      have hterm : ∀ u3 ∈ S3, ∀ u4 ∈ S4,
          (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) ≤
            (∏ p ∈ u3, (1 : ℝ) / p) * (∏ p ∈ u4, (1 : ℝ) / p) := fun u3 hu3 u4 hu4 => by
        have hu3s : u3 ⊆ P_blk := by dsimp [S3] at hu3; split_ifs at hu3; exact (Finset.mem_powersetCard.mp hu3).1; rw [Finset.mem_singleton.mp hu3]; exact Finset.empty_subset _
        have hu4s : u4 ⊆ P_blk := by dsimp [S4] at hu4; split_ifs at hu4; exact (Finset.mem_powersetCard.mp hu4).1; rw [Finset.mem_singleton.mp hu4]; exact Finset.empty_subset _
        have havg := prod_one_over_prime_range_avg P_blk ∅ ∅ ∅ u3 u4 m hPr (Finset.empty_subset _)
          (fun p hp => False.elim (Finset.notMem_empty p hp)) (Finset.empty_subset _) (Finset.empty_subset _) hu3s hu4s
        simp only [Finset.prod_empty, one_mul, Finset.empty_union, Finset.sdiff_empty,
          Finset.disjoint_empty_right, true_and] at havg
        have heq_l : (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) =
            (∏ p ∈ P_blk, (p : ℝ))⁻¹ * ∑ a ∈ Finset.range (∏ p ∈ P_blk, p),
              (if ∀ p ∈ (∅ : Finset ℕ), (a + 2) % p = 0 then (1 : ℝ) else 0) * 1 * 1 * (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) := by
          rw [hQ_cast]; congr 1; congr 1; ext a; simp
        refine (heq_l.trans_le havg).trans ?_
        split_ifs with hd
        · rw [Finset.prod_union hd.1]
        · positivity
      have hsum_bd : ∑ u3 ∈ S3, ∑ u4 ∈ S4,
            (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (∏ p ∈ u3, w3 a p) * (∏ p ∈ u4, w4 a p) ≤
          ∑ u3 ∈ S3, ∑ u4 ∈ S4, (∏ p ∈ u3, (1 : ℝ) / p) * (∏ p ∈ u4, (1 : ℝ) / p) :=
        Finset.sum_le_sum fun u3 hu3 => Finset.sum_le_sum fun u4 hu4 => hterm u3 hu3 u4 hu4
      refine hsum_bd.trans ?_
      have hfact : ∑ u3 ∈ S3, ∑ u4 ∈ S4, (∏ p ∈ u3, (1 : ℝ) / p) * (∏ p ∈ u4, (1 : ℝ) / p) =
          (∑ u3 ∈ S3, ∏ p ∈ u3, (1 : ℝ) / p) * (∑ u4 ∈ S4, ∏ p ∈ u4, (1 : ℝ) / p) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hfact]
      by_cases hsm : P_blk.card ≤ 1 ∧ 6 ≤ r
      · simp only [eq_true hsm, ↓reduceIte]
        have hpc : P_blk.powersetCard M = ∅ := Finset.powersetCard_eq_empty.mpr (by dsimp [M]; omega)
        cases b3 <;> cases b4 <;> simp [S3, S4, hpc] at hb34 ⊢
      · simp only [eq_false hsm, ↓reduceIte]
        have hE_blk : ∑ u ∈ P_blk.powersetCard M, ∏ p ∈ u, (1 : ℝ) / p ≤ (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) :=
          (elementary_le_sum_pow_div_factorial P_blk (fun p => (1 : ℝ) / p) (fun _ _ => by positivity) M).trans
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hSum M) (Nat.cast_nonneg _))
        have h1M : (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) ≤ 1 := by
          have : (1 / 2 : ℝ) ^ M ≤ (M.factorial : ℝ) := (pow_le_one₀ (by norm_num) (by norm_num)).trans (by exact_mod_cast Nat.factorial_pos M)
          exact div_le_one_of_le₀ this (Nat.cast_nonneg _)
        have hle2 : (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) ≤ (2 : ℝ) ^ M / (M.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) M) (Nat.cast_nonneg _)
        cases b3 <;> cases b4
        · exfalso; simp at hb34
        · simp only [S3, S4, Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, Finset.prod_empty, one_mul]
          exact hE_blk.trans hle2
        · simp only [S3, S4, Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, Finset.prod_empty, mul_one]
          exact hE_blk.trans hle2
        · simp only [S3, S4, ↓reduceIte]
          have hsq := mul_le_mul hE_blk hE_blk (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
          exact (hsq.trans ((mul_le_mul_of_nonneg_left h1M (by positivity)).trans_eq (mul_one _))).trans hle2
    have h1 := hpair true false (by decide)
    have h2 := hpair false true (by decide)
    have h3 := hpair true true (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul] at h1 h2 h3
    simp only [Finset.sum_add_distrib, mul_add]
    dsimp [errB]
    have h120 : 3 * ((2 : ℝ) ^ M / (M.factorial : ℝ)) ≤ 120 * (2 : ℝ) ^ M / (M.factorial : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    split_ifs with hsm
    · simp only [eq_true hsm, ↓reduceIte] at h1 h2 h3; linarith [h1, h2, h3]
    · simp only [eq_false hsm, ↓reduceIte] at h1 h2 h3; linarith [h1, h2, h3, h120]
  have hpt : ∀ a, truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r) ≤
      I3 a * I4 a + (E3 a + E4 a + E3 a * E4 a) := fun a => by
    have hb3 := bonferroni P_blk (w3 a) (fun p _ => by dsimp [w3]; split_ifs <;> norm_num) (2 * r)
    have hb4 := bonferroni P_blk (w4 a) (fun p _ => by dsimp [w4]; split_ifs <;> norm_num) (2 * r)
    simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb3 hb4
    have h3b := prod_one_sub_ind_bounds P_blk (w3 a) (fun p _ => by dsimp [w3]; split_ifs <;> simp)
    have h4b := prod_one_sub_ind_bounds P_blk (w4 a) (fun p _ => by dsimp [w4]; split_ifs <;> simp)
    have hE3_nn : 0 ≤ E3 a := elementary_nonneg _ _ (fun p _ => by dsimp [w3]; split_ifs <;> norm_num) M
    have hE4_nn : 0 ≤ E4 a := elementary_nonneg _ _ (fun p _ => by dsimp [w4]; split_ifs <;> norm_num) M
    have ht3 : 0 ≤ truncation P_blk (w3 a) (2 * r) ∧ truncation P_blk (w3 a) (2 * r) ≤ I3 a + E3 a :=
      ⟨by linarith [hb3.1, h3b.1], by linarith [hb3.2]⟩
    have ht4 : 0 ≤ truncation P_blk (w4 a) (2 * r) ∧ truncation P_blk (w4 a) (2 * r) ≤ I4 a + E4 a :=
      ⟨by linarith [hb4.1, h4b.1], by linarith [hb4.2]⟩
    have hm := mul_le_mul ht3.2 ht4.2 ht4.1 (by linarith [h3b.1, hE3_nn])
    have hI3E4 : I3 a * E4 a ≤ E4 a := mul_le_of_le_one_left hE4_nn h3b.2
    have hE3I4 : E3 a * I4 a ≤ E3 a := mul_le_of_le_one_right hE3_nn h4b.2
    linarith
  calc (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, truncation P_blk (w3 a) (2 * r) * truncation P_blk (w4 a) (2 * r)
      ≤ (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (I3 a * I4 a + (E3 a + E4 a + E3 a * E4 a)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hpt a) (inv_nonneg.mpr hQ_pos.le)
    _ = (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, I3 a * I4 a +
        (Q_blk : ℝ)⁻¹ * ∑ a ∈ Finset.range Q_blk, (E3 a + E4 a + E3 a * E4 a) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ (∏ p ∈ P_blk, (1 - (2 : ℝ) / (p : ℝ))) + errB := add_le_add (le_of_eq hmain2) herr34


end Step3BoxConv

section Step3B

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

private lemma inv_one_sub_prime_pow4_le {p : ℕ} (hp : 30000 < p) :
    (1 - (1 : ℝ) / p)⁻¹ ^ 4 ≤ 10002 / 10000 := by
  have hpR : (30001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1p : (0 : ℝ) < 1 - (1 : ℝ) / p := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hle : (1 - (1 : ℝ) / p)⁻¹ ≤ (1 - (1 : ℝ) / 30001)⁻¹ := by
    refine inv_anti₀ (by norm_num) (sub_le_sub_left ?_ 1)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
  calc (1 - (1 : ℝ) / p)⁻¹ ^ 4
      ≤ (1 - (1 : ℝ) / 30001)⁻¹ ^ 4 := pow_le_pow_left₀ (inv_nonneg.mpr h1p.le) hle 4
    _ ≤ 10002 / 10000 := by norm_num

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
  have hp := prod_one_sub_ind_bounds P w hw
  linarith [hb.1, hp.1]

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

private lemma chenBrunPart29_block_inv_le
    (K_S : ℕ) (hKS : 30000 ≤ K_S) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (lo hi : ℕ) (hlo5 : 5 ≤ lo) (hlohi : lo ≤ hi)
    (i : (chenBrunPart29 K_S hKS1 hMK lo hi hlo5 hlohi).ι) :
    ∏ p ∈ (chenBrunPart29 K_S hKS1 hMK lo hi hlo5 hlohi).P i, (1 - (1 : ℝ) / p)⁻¹ ≤ 5 := by
  let bp := chenBrunPart29 K_S hKS1 hMK lo hi hlo5 hlohi
  rcases bp.hr_small_or_gt i with ⟨hcard, _⟩ | hgt
  · by_cases hem : (bp.P i).Nonempty
    · have hcard1 : (bp.P i).card = 1 :=
        Nat.le_antisymm hcard (Finset.card_pos.mpr hem)
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (bp.hprime i p (by rw [hp_eq]; exact Finset.mem_singleton_self p)).2.2.2
      rw [hp_eq, Finset.prod_singleton]
      have h1p : (4 / 5 : ℝ) ≤ 1 - (1 : ℝ) / p := by
        rw [le_sub_iff_add_le]
        have hle5 : (1 : ℝ) / p ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hp5
        linarith
      exact (inv_anti₀ (by norm_num) h1p).trans (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.prod_empty]; norm_num
  · have hsum_le : ∑ p ∈ bp.P i, (1 : ℝ) / p ≤ 3 / 2 := by
      have h1 := bp.hblock_sum i
      refine h1.trans ?_
      change Sum.casesOn (motive := fun _ => ℝ) i (fun q => (1 : ℝ) / (q : ℕ))
        (fun j => (((if (j : ℕ) + 1 = 0 then 0 else 5 + 6 * ((j : ℕ) + 1 - 1)) -
          (if (j : ℕ) = 0 then 0 else 5 + 6 * ((j : ℕ) - 1)) : ℕ) : ℝ) / 4) ≤ 3 / 2
      rcases i with q | j
      · have hq5 : (5 : ℝ) ≤ ((q : ℕ) : ℝ) := by
          have hm := (Finset.mem_Ico.mp (Finset.mem_filter.mp q.prop).1).1
          exact_mod_cast hlo5.trans hm
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      · have hdiff : (if (j : ℕ) + 1 = 0 then 0 else 5 + 6 * ((j : ℕ) + 1 - 1)) -
            (if (j : ℕ) = 0 then 0 else 5 + 6 * ((j : ℕ) - 1)) ≤ 6 := by
          rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
          · simp [hj]
          · have h1 : (j : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
            have h2 : (j : ℕ) ≠ 0 := hj.ne'
            simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
            have hjp : (j : ℕ) = ((j : ℕ) - 1) + 1 := by omega
            have heq : 5 + 6 * (j : ℕ) = 5 + 6 * ((j : ℕ) - 1) + 6 := by
              conv_lhs => rw [hjp]
              ring
            omega
        have hd : (((if (j : ℕ) + 1 = 0 then 0 else 5 + 6 * ((j : ℕ) + 1 - 1)) -
            (if (j : ℕ) = 0 then 0 else 5 + 6 * ((j : ℕ) - 1)) : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hdiff
        linarith
    have hK_eq : bp.K₀ = K_S := rfl
    have hprod_le : ∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹ ≤
        Real.exp ((30001 / 30000 : ℝ) * ∑ p ∈ bp.P i, (1 : ℝ) / p) := by
      have hstep : ∀ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹ ≤ Real.exp ((30001 / 30000 : ℝ) * ((1 : ℝ) / p)) := fun p hp => by
        have hp_gt : 30000 < p := hKS.trans_lt (hK_eq ▸ hgt p hp)
        have hpR : (30001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt
        have hinv_le : (1 - (1 : ℝ) / p)⁻¹ ≤ 1 + (30001 / 30000 : ℝ) * ((1 : ℝ) / p) := by
          rw [inv_le_iff_one_le_mul₀' (by rw [sub_pos, div_lt_one (by linarith)]; linarith)]
          have : (1 - (1 : ℝ) / p) * (1 + (30001 / 30000 : ℝ) * ((1 : ℝ) / p)) =
              1 + (1 / p) * ((1 / 30000) - (30001 / 30000) * (1 / p)) := by ring
          rw [this]
          have hnonneg : 0 ≤ (1 / 30000 : ℝ) - (30001 / 30000 : ℝ) * (1 / p) := by
            rw [sub_nonneg, mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) hnonneg)
        exact hinv_le.trans (by linarith [Real.add_one_le_exp ((30001 / 30000 : ℝ) * ((1 : ℝ) / p))])
      calc ∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)⁻¹
          ≤ ∏ p ∈ bp.P i, Real.exp ((30001 / 30000 : ℝ) * ((1 : ℝ) / p)) :=
            prod_le_prod_nn (bp.P i) (fun p => (1 - (1 : ℝ) / p)⁻¹)
              (fun p => Real.exp ((30001 / 30000 : ℝ) * ((1 : ℝ) / p)))
              (fun p hp => by
                have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (bp.hprime i p hp).2.2.2
                exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)) hstep
        _ = Real.exp (∑ p ∈ bp.P i, (30001 / 30000 : ℝ) * ((1 : ℝ) / p)) := (Real.exp_sum _ _).symm
        _ = Real.exp ((30001 / 30000 : ℝ) * ∑ p ∈ bp.P i, (1 : ℝ) / p) := by rw [Finset.mul_sum]
    have hexp_le : Real.exp ((30001 / 30000 : ℝ) * (3 / 2 : ℝ)) ≤ 5 := by
      have he : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp 3 < 20.1 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 3 < (2.7183 : ℝ) ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          _ < 20.1 := by norm_num
      have hrem : Real.exp ((30001 / 30000 : ℝ) * 3 - 3) ≤ 1.1 := by
        have hpos : (0 : ℝ) ≤ (30001 / 30000 : ℝ) * 3 - 3 := by norm_num
        have hlt1 : (30001 / 30000 : ℝ) * 3 - 3 < 1 := by norm_num
        calc Real.exp ((30001 / 30000 : ℝ) * 3 - 3) ≤ (1 - ((30001 / 30000 : ℝ) * 3 - 3))⁻¹ := by
              rw [← inv_inv (Real.exp _), ← Real.exp_neg]
              exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-((30001 / 30000 : ℝ) * 3 - 3))])
          _ ≤ 1.1 := by norm_num
      have hsq : (Real.exp ((30001 / 30000 : ℝ) * (3 / 2 : ℝ))) ^ 2 ≤ 5 ^ 2 := by
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((30001 / 30000 : ℝ) * (3 / 2 : ℝ)) =
            3 + ((30001 / 30000 : ℝ) * 3 - 3) by ring, Real.exp_add]
        nlinarith [Real.exp_pos 3, Real.exp_pos ((30001 / 30000 : ℝ) * 3 - 3)]
      nlinarith [Real.exp_pos ((30001 / 30000 : ℝ) * (3 / 2 : ℝ))]
    exact hprod_le.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (by norm_num))).trans hexp_le)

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

private lemma choices_prod_err_le
    (K_S : ℕ) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4) :
    ∀ᶠ N in Filter.atTop,
      ∃ (h5Y : 5 ≤ Y_mid N) (hYZ : Y_mid N ≤ Z_cram N + 1),
        let bpS := chenBrunPart29 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
        let bpY := chenBrunPart23 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
        let bpB := chenBrunPart23 K_S hKS1 hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
        ((Fintype.card bpS.ι : ℝ) + 1) *
          ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) *
          ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
          ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2 *
          9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 ≤
          (1 / 10 ^ 20 : ℝ) * (N : ℝ) := by
  let CS := (chenBrunPart29 K_S hKS1 hMK 5 5 le_rfl le_rfl).Cfin
  let C23 := (chenBrunPart23 K_S hKS1 hMK 5 5 le_rfl le_rfl).Cfin
  have hCS_pos : 0 < CS := (chenBrunPart29 K_S hKS1 hMK 5 5 le_rfl le_rfl).hCfin_pos
  have hC23_pos : 0 < C23 := (chenBrunPart23 K_S hKS1 hMK 5 5 le_rfl le_rfl).hCfin_pos
  let C_tot : ℝ := ((K_S : ℝ) + 1004) * CS * 2 ^ 29 * (C23 * 2 ^ 74) ^ 4 * (C23 * 3 ^ 74) ^ 2 * 9
  have hev_big : ∀ᶠ N : ℕ in Filter.atTop, (2 * 10 ^ 20 * C_tot) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have ht : Filter.Tendsto (fun N : ℕ => (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    exact ht.eventually (Filter.eventually_ge_atTop _)
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    have : (20001 : ℝ) ≤ (Y_mid N : ℝ) + 1 := hbig.trans hY.2.2.2.2.2.1
    have : (20000 : ℝ) ≤ (Y_mid N : ℝ) := by linarith
    exact_mod_cast this
  filter_upwards [Y_mid_eventually, modelNorm5_tight_eventually, hev_big, hev_ym] with N hY hmN hbig hY20
  have h5Y : 5 ≤ Y_mid N := by omega
  have hN2 : 2 ≤ N := hY.1
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have hYZ : Y_mid N ≤ Z_cram N + 1 := by
    have hZ_ge : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (Z_cram N : ℝ) := Nat.le_ceil _
    have h1 : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hY_pow : (Y_mid N : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))).le
    have : (Y_mid N : ℝ) ≤ (Z_cram N : ℝ) + 1 := by linarith
    exact_mod_cast this
  refine ⟨h5Y, hYZ, ?_⟩
  intro bpS bpY bpB
  have hCS_eq : bpS.Cfin = CS := rfl
  have hCY_eq : bpY.Cfin = C23 := rfl
  have hCB_eq : bpB.Cfin = C23 := rfl
  have hExpS : bpS.exp_bd = 29 := rfl
  have hExpY : bpY.exp_bd = 74 := rfl
  have hExpB : bpB.exp_bd = 74 := rfl
  have hcardS : ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) ≤
      CS * (Y_mid N : ℝ) ^ 29 := by
    have hnat := ErdosStraus.BrunHooley.choices_card_le_of_product_le bpS.P
      (fun i p hp => (bpS.hprime i p hp).1) bpS.hdisj (fun i => 2 * bpS.r i + 1)
      (Nat.floor (bpS.Cfin * (Y_mid N : ℝ) ^ bpS.exp_bd))
      (fun f hf => Nat.le_floor (bpS.hprod_le f hf))
    have hle : ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) ≤
        bpS.Cfin * (Y_mid N : ℝ) ^ bpS.exp_bd :=
      (Nat.cast_le.mpr hnat).trans (Nat.floor_le (mul_nonneg bpS.hCfin_pos.le (by positivity)))
    simpa only [hCS_eq, hExpS] using hle
  have hcard23 : ∀ {lo hi : ℕ}
      (bp : ChenBrunPart lo hi) (hC : bp.Cfin = C23) (hE : bp.exp_bd = 74),
      ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i)).card : ℝ) ≤ C23 * (hi : ℝ) ^ 74 := by
    intro lo hi bp hC hE
    have hsub : ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i) ⊆
        ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1) := by
      intro f hf
      dsimp [ErdosStraus.BrunHooley.choices, ErdosStraus.BrunHooley.smallSubsets] at hf ⊢
      rw [Fintype.mem_piFinset] at hf ⊢
      intro i
      have hi_mem := Finset.mem_filter.mp (hf i)
      exact Finset.mem_filter.mpr ⟨hi_mem.1, Nat.le_succ_of_le hi_mem.2⟩
    have hnat := ErdosStraus.BrunHooley.choices_card_le_of_product_le bp.P
      (fun i p hp => (bp.hprime i p hp).1) bp.hdisj (fun i => 2 * bp.r i)
      (Nat.floor (bp.Cfin * (hi : ℝ) ^ bp.exp_bd))
      (fun f hf => Nat.le_floor (bp.hprod_le f (hsub hf)))
    have hle : ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i)).card : ℝ) ≤
        bp.Cfin * (hi : ℝ) ^ bp.exp_bd :=
      (Nat.cast_le.mpr hnat).trans (Nat.floor_le (mul_nonneg bp.hCfin_pos.le (by positivity)))
    simpa only [hC, hE] using hle
  have hcardY := hcard23 bpY hCY_eq hExpY
  have hcardB := hcard23 bpB hCB_eq hExpB
  have hcard_le : Fintype.card bpS.ι ≤ K_S + (Nat.log 2 (max 1 (Nat.floor (Y_mid N : ℝ))) + 3) := by
    have hcard_eq : @Fintype.card bpS.ι bpS.fintype_ι =
        @Fintype.card (↥(Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) K_S + 1)))) ⊕
          Fin (if Y_mid N ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y_mid N - 1)) + 2)) inferInstance :=
      Fintype.card_congr (Equiv.refl _)
    change @Fintype.card bpS.ι bpS.fintype_ι ≤ _
    rw [hcard_eq, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    have h1 : (Finset.filter Nat.Prime (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) K_S + 1)))).card ≤ K_S + 1 := by
      calc _ ≤ (Finset.Ico 5 (min (Y_mid N) (max (5 - 1) K_S + 1))).card := Finset.card_filter_le _ _
        _ ≤ max (5 - 1) K_S + 1 := by rw [Nat.card_Ico]; omega
        _ = K_S + 1 := by rw [Nat.max_eq_right (by omega)]
    have h2 : (if Y_mid N ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y_mid N - 1)) + 2) ≤
        Nat.log 2 (max 1 (Nat.floor (Y_mid N : ℝ))) + 2 := by
      have hfl : Nat.floor (Y_mid N : ℝ) = Y_mid N := Nat.floor_natCast _
      rw [hfl]
      split_ifs
      · omega
      · exact Nat.add_le_add_right (Nat.log_mono_right (max_le_max_left 1 (Nat.sub_le _ 1))) 2
    omega
  have hiota_le : ((Fintype.card bpS.ι : ℝ) + 1) ≤ (K_S : ℝ) + (Nat.log 2 (max 1 (Nat.floor (Y_mid N : ℝ))) : ℝ) + 4 := by
    exact_mod_cast (by omega : Fintype.card bpS.ι + 1 ≤ K_S + Nat.log 2 (max 1 (Nat.floor (Y_mid N : ℝ))) + 4)
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  have hZ_le : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ))).le
  have hB' : ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ≤
      C23 * ((Z_cram N : ℝ) + 1) ^ 74 := by
    simpa [Nat.cast_add, Nat.cast_one] using hcardB
  exact choices_prod_err_numeric K_S N CS C23 (Y_mid N) (Z_cram N)
    ((Fintype.card bpS.ι : ℝ) + 1)
    ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ)
    ((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ)
    ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ)
    (modelNorm5 (Y_mid N)) (modelNorm5 (Z_cram N))
    hCS_pos hC23_pos hN2 hY.2.2.2.2.2.2 (by exact_mod_cast h5Y) (Nat.cast_nonneg _) hZ_le
    (hm_nn _) hmN.1 (hm_nn _) hmN.2.2.1 hiota_le
    (Nat.cast_nonneg _) hcardS (Nat.cast_nonneg _) hcardY (Nat.cast_nonneg _) hB' hbig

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

private noncomputable def bpS_x {Y : ℕ} (bp : ChenBrunPart 5 Y) (i : bp.ι) : ℝ :=
  if (bp.P i).card < 2 * bp.r i + 1 then 0
  else 5 * (∑ p ∈ bp.P i, (10002 / 10000 : ℝ) / p) ^ (2 * bp.r i + 1) /
    ((2 * bp.r i + 1).factorial : ℝ)

private lemma bpS_x_nonneg {Y : ℕ} (bp : ChenBrunPart 5 Y) (i : bp.ι) : 0 ≤ bpS_x bp i := by
  dsimp [bpS_x]
  split_ifs <;> positivity

private lemma geom_half_pow_sum_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  induction n with
  | zero => simp
  | succ m hm =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ (x + 1) =
        (1 / 2 : ℝ) * ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ x := by
      simp only [pow_succ', Finset.mul_sum]
    rw [hmul, pow_zero]
    linarith only [hm]

private lemma rpow_23_2j_fact_le (j : ℕ) :
    (8 / 5 : ℝ) ^ (23 + 2 * j) / ((23 + 2 * j).factorial : ℝ) ≤
      ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ k hk =>
    have heq : 23 + 2 * (k + 1) = (23 + 2 * k) + 2 := by ring
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    have hge25 : (600 : ℝ) ≤ ((23 + 2 * k + 1 + 1 : ℕ) : ℝ) * ((23 + 2 * k + 1 : ℕ) : ℝ) := by
      have h1 : (25 : ℝ) ≤ ((23 + 2 * k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 25 ≤ 23 + 2 * k + 1 + 1)
      have h2 : (24 : ℝ) ≤ ((23 + 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 24 ≤ 23 + 2 * k + 1)
      nlinarith only [h1, h2]
    have hstep : (8 / 5 : ℝ) ^ 2 / (((23 + 2 * k + 1 + 1 : ℕ) : ℝ) * ((23 + 2 * k + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith only [hge25]) (by norm_num)]
      linarith only [hge25]
    have hrew : (8 / 5 : ℝ) ^ (23 + 2 * k + 2) /
          ((((23 + 2 * k + 1 + 1) * ((23 + 2 * k + 1) * (23 + 2 * k).factorial) : ℕ) : ℝ)) =
        ((8 / 5 : ℝ) ^ (23 + 2 * k) / ((23 + 2 * k).factorial : ℝ)) *
          ((8 / 5 : ℝ) ^ 2 / (((23 + 2 * k + 1 + 1 : ℕ) : ℝ) * ((23 + 2 * k + 1 : ℕ) : ℝ))) := by
      rw [show (((23 + 2 * k + 1 + 1) * ((23 + 2 * k + 1) * (23 + 2 * k).factorial) : ℕ) : ℝ) =
          ((23 + 2 * k + 1 + 1 : ℕ) : ℝ) * ((23 + 2 * k + 1 : ℕ) : ℝ) * ((23 + 2 * k).factorial : ℝ) by
        push_cast; ring]
      rw [pow_add]; ring
    rw [hrew, pow_succ]
    calc _ ≤ (((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) :=
          mul_le_mul hk hstep (by positivity) (by positivity)
      _ = ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ)) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by ring

private lemma bpS_x_sum_le
    (K_S : ℕ) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (Y : ℕ) (h5Y : 5 ≤ Y) :
    let bpS := chenBrunPart29 K_S hKS1 hMK 5 Y le_rfl h5Y
    ∑ i : bpS.ι, bpS_x bpS i ≤ 47 / 10 ^ 16 := by
  intro bpS
  have hsum_eq : ∑ i : bpS.ι, bpS_x bpS i =
      (∑ q : ↥(Finset.filter Nat.Prime (Finset.Ico 5 (min Y (max (5 - 1) K_S + 1)))),
          bpS_x bpS (Sum.inl q)) +
        ∑ j : Fin (if Y ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y - 1)) + 2),
          bpS_x bpS (Sum.inr j) := by
    have h1 := @Fintype.sum_equiv bpS.ι
      (↥(Finset.filter Nat.Prime (Finset.Ico 5 (min Y (max (5 - 1) K_S + 1)))) ⊕
        Fin (if Y ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y - 1)) + 2))
      ℝ bpS.fintype_ι inferInstance inferInstance (Equiv.refl _) (bpS_x bpS) (bpS_x bpS) (fun _ => rfl)
    exact h1.trans (Fintype.sum_sum_type _)
  rw [hsum_eq]
  have hleft0 : ∑ q, bpS_x bpS (Sum.inl q) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    have hP : bpS.P (Sum.inl q) = {(q : ℕ)} := rfl
    have hr : bpS.r (Sum.inl q) = 6 := rfl
    dsimp [bpS_x]
    rw [if_pos]
    rw [hP, hr, Finset.card_singleton]; omega
  rw [hleft0, zero_add]
  have hr_inr : ∀ j : Fin (if Y ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y - 1)) + 2),
      bpS.r (Sum.inr j) = if (j : ℕ) = 0 then 9 else if (j : ℕ) ≤ 2 then 10 else 8 + (j : ℕ) := fun _ => rfl
  have hP_sum0 : ∀ j : Fin (if Y ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y - 1)) + 2),
      (j : ℕ) = 0 → ∑ p ∈ bpS.P (Sum.inr j), (1 : ℝ) / p ≤ 5 / 4 := by
    intro j hj0
    have h1 := bpS.hblock_sum (Sum.inr j)
    refine h1.trans ?_
    change (((if (j : ℕ) + 1 = 0 then 0 else 5 + 6 * ((j : ℕ) + 1 - 1)) -
        (if (j : ℕ) = 0 then 0 else 5 + 6 * ((j : ℕ) - 1)) : ℕ) : ℝ) / 4 ≤ 5 / 4
    simp [hj0]
  have hP_sum : ∀ j : Fin (if Y ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y - 1)) + 2),
      ∑ p ∈ bpS.P (Sum.inr j), (1 : ℝ) / p ≤ 3 / 2 := by
    intro j
    have h1 := bpS.hblock_sum (Sum.inr j)
    refine h1.trans ?_
    change (((if (j : ℕ) + 1 = 0 then 0 else 5 + 6 * ((j : ℕ) + 1 - 1)) -
        (if (j : ℕ) = 0 then 0 else 5 + 6 * ((j : ℕ) - 1)) : ℕ) : ℝ) / 4 ≤ 3 / 2
    have hdiff : (if (j : ℕ) + 1 = 0 then 0 else 5 + 6 * ((j : ℕ) + 1 - 1)) -
        (if (j : ℕ) = 0 then 0 else 5 + 6 * ((j : ℕ) - 1)) ≤ 6 := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
      · simp [hj]
      · have h1n : (j : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
        have h2n : (j : ℕ) ≠ 0 := hj.ne'
        simp only [h1n, h2n, ↓reduceIte, Nat.add_sub_cancel]
        have hjp : (j : ℕ) = ((j : ℕ) - 1) + 1 := by omega
        have heq : 5 + 6 * (j : ℕ) = 5 + 6 * ((j : ℕ) - 1) + 6 := by
          conv_lhs => rw [hjp]
          ring
        omega
    have hd : (((if (j : ℕ) + 1 = 0 then 0 else 5 + 6 * ((j : ℕ) + 1 - 1)) -
        (if (j : ℕ) = 0 then 0 else 5 + 6 * ((j : ℕ) - 1)) : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hdiff
    linarith only [hd]
  have hterm : ∀ j : Fin (if Y ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y - 1)) + 2),
      bpS_x bpS (Sum.inr j) ≤
        (if (j : ℕ) = 0 then (34 / 10 ^ 16 : ℝ) else 0) +
        (if (j : ℕ) = 1 ∨ (j : ℕ) = 2 then (6 / 10 ^ 16 : ℝ) else 0) +
        (if 3 ≤ (j : ℕ) then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) else 0) := by
    intro j
    have hs_mul : ∀ B : ℝ, ∑ p ∈ bpS.P (Sum.inr j), (1 : ℝ) / p ≤ B →
        ∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p ≤ (10002 / 10000 : ℝ) * B := fun B hB => by
      have hm : ∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p =
          (10002 / 10000 : ℝ) * ∑ p ∈ bpS.P (Sum.inr j), (1 : ℝ) / p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [hm]
      exact mul_le_mul_of_nonneg_left hB (by norm_num)
    dsimp [bpS_x]
    by_cases hlt : (bpS.P (Sum.inr j)).card < 2 * bpS.r (Sum.inr j) + 1
    · have hlt_ite : (if (bpS.P (Sum.inr j)).card < 2 * bpS.r (Sum.inr j) + 1 then (0 : ℝ) else
          5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * bpS.r (Sum.inr j) + 1) /
            ((2 * bpS.r (Sum.inr j) + 1).factorial : ℝ)) = 0 := if_pos hlt
      rw [hlt_ite]
      have hn0 : 0 ≤ (if (j : ℕ) = 0 then (34 / 10 ^ 16 : ℝ) else 0) := by
        by_cases h0 : (j : ℕ) = 0 <;> simp [h0] <;> norm_num
      have hn12 : 0 ≤ (if (j : ℕ) = 1 ∨ (j : ℕ) = 2 then (6 / 10 ^ 16 : ℝ) else 0) := by
        by_cases h12 : (j : ℕ) = 1 ∨ (j : ℕ) = 2 <;> simp [h12] <;> norm_num
      have hn3 : 0 ≤ (if 3 ≤ (j : ℕ) then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) else 0) := by
        by_cases h3 : 3 ≤ (j : ℕ) <;> simp [h3]; positivity
      exact add_nonneg (add_nonneg hn0 hn12) hn3
    · rw [if_neg hlt]
      rcases Nat.lt_or_ge (j : ℕ) 3 with hj3 | hj3
      · by_cases hj0 : (j : ℕ) = 0
        · have hr0 : bpS.r (Sum.inr j) = 9 := by rw [hr_inr j, if_pos hj0]
          have hs0 : ∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p ≤ 63 / 50 := by
            have := hs_mul (5 / 4) (hP_sum0 j hj0)
            linarith only [this]
          have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity) hs0 19
          have h1 : 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * bpS.r (Sum.inr j) + 1) /
              ((2 * bpS.r (Sum.inr j) + 1).factorial : ℝ) ≤ 34 / 10 ^ 16 := by
            rw [hr0]
            have h29 : 2 * 9 + 1 = 19 := rfl
            rw [h29]
            have hnum : 5 * (63 / 50 : ℝ) ^ 19 / ((19 : ℕ).factorial : ℝ) ≤ 34 / 10 ^ 16 := by norm_num
            calc 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ 19 / ((19 : ℕ).factorial : ℝ)
                ≤ 5 * (63 / 50 : ℝ) ^ 19 / ((19 : ℕ).factorial : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
              _ ≤ 34 / 10 ^ 16 := hnum
          have h1' : (if (j : ℕ) = 0 then (34 / 10 ^ 16 : ℝ) else 0) = 34 / 10 ^ 16 := if_pos hj0
          have h2' : (if (j : ℕ) = 1 ∨ (j : ℕ) = 2 then (6 / 10 ^ 16 : ℝ) else 0) = 0 := if_neg (by omega)
          have h3' : (if 3 ≤ (j : ℕ) then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) else 0) = 0 := if_neg (by omega)
          calc 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * bpS.r (Sum.inr j) + 1) /
                ((2 * bpS.r (Sum.inr j) + 1).factorial : ℝ) ≤ 34 / 10 ^ 16 := h1
            _ = _ := by rw [h1', h2', h3', add_zero, add_zero]
        · have hj12 : (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
          have hr12 : bpS.r (Sum.inr j) = 10 := by
            rw [hr_inr j, if_neg hj0, if_pos (by omega)]
          have hs12 : ∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p ≤ 151 / 100 := by
            have := hs_mul (3 / 2) (hP_sum j)
            linarith only [this]
          have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity) hs12 21
          have h1 : 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * bpS.r (Sum.inr j) + 1) /
              ((2 * bpS.r (Sum.inr j) + 1).factorial : ℝ) ≤ 6 / 10 ^ 16 := by
            rw [hr12]
            have h210 : 2 * 10 + 1 = 21 := rfl
            rw [h210]
            have hnum : 5 * (151 / 100 : ℝ) ^ 21 / ((21 : ℕ).factorial : ℝ) ≤ 6 / 10 ^ 16 := by norm_num
            calc 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ 21 / ((21 : ℕ).factorial : ℝ)
                ≤ 5 * (151 / 100 : ℝ) ^ 21 / ((21 : ℕ).factorial : ℝ) :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
              _ ≤ 6 / 10 ^ 16 := hnum
          have h1' : (if (j : ℕ) = 0 then (34 / 10 ^ 16 : ℝ) else 0) = 0 := if_neg hj0
          have h2' : (if (j : ℕ) = 1 ∨ (j : ℕ) = 2 then (6 / 10 ^ 16 : ℝ) else 0) = 6 / 10 ^ 16 := if_pos hj12
          have h3' : (if 3 ≤ (j : ℕ) then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) else 0) = 0 := if_neg (by omega)
          calc 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * bpS.r (Sum.inr j) + 1) /
                ((2 * bpS.r (Sum.inr j) + 1).factorial : ℝ) ≤ 6 / 10 ^ 16 := h1
            _ = _ := by rw [h1', h2', h3', zero_add, add_zero]
      · have hj0 : (j : ℕ) ≠ 0 := by omega
        have hj2 : ¬ (j : ℕ) ≤ 2 := by omega
        have hr3 : bpS.r (Sum.inr j) = 8 + (j : ℕ) := by rw [hr_inr j, if_neg hj0, if_neg hj2]
        have hs3 : ∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p ≤ 8 / 5 := by
          have := hs_mul (3 / 2) (hP_sum j)
          linarith only [this]
        have hidx : 2 * bpS.r (Sum.inr j) + 1 = 23 + 2 * ((j : ℕ) - 3) := by rw [hr3]; omega
        have hpow := pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity) hs3 (23 + 2 * ((j : ℕ) - 3))
        have h1 : 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * bpS.r (Sum.inr j) + 1) /
            ((2 * bpS.r (Sum.inr j) + 1).factorial : ℝ) ≤
            (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) := by
          rw [hidx]
          have ha : 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (23 + 2 * ((j : ℕ) - 3)) /
              ((23 + 2 * ((j : ℕ) - 3)).factorial : ℝ) ≤
              5 * ((8 / 5 : ℝ) ^ (23 + 2 * ((j : ℕ) - 3)) / ((23 + 2 * ((j : ℕ) - 3)).factorial : ℝ)) := by
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
          have hb := mul_le_mul_of_nonneg_left (rpow_23_2j_fact_le ((j : ℕ) - 3)) (by norm_num : (0 : ℝ) ≤ 5)
          exact ha.trans (hb.trans_eq (by ring))
        have h1' : (if (j : ℕ) = 0 then (34 / 10 ^ 16 : ℝ) else 0) = 0 := if_neg hj0
        have h2' : (if (j : ℕ) = 1 ∨ (j : ℕ) = 2 then (6 / 10 ^ 16 : ℝ) else 0) = 0 := if_neg (by omega)
        have h3' : (if 3 ≤ (j : ℕ) then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) else 0) =
            (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) := if_pos hj3
        calc 5 * (∑ p ∈ bpS.P (Sum.inr j), (10002 / 10000 : ℝ) / p) ^ (2 * bpS.r (Sum.inr j) + 1) /
              ((2 * bpS.r (Sum.inr j) + 1).factorial : ℝ) ≤
              (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) := h1
          _ = _ := by rw [h1', h2', h3', zero_add, zero_add]
  set M := if Y ≤ max (5 - 1) K_S + 1 then 0 else Nat.log 2 (max 1 (Y - 1)) + 2
  calc ∑ j : Fin M, bpS_x bpS (Sum.inr j)
      ≤ ∑ j : Fin M, ((if (j : ℕ) = 0 then (34 / 10 ^ 16 : ℝ) else 0) +
          (if (j : ℕ) = 1 ∨ (j : ℕ) = 2 then (6 / 10 ^ 16 : ℝ) else 0) +
          (if 3 ≤ (j : ℕ) then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ ((j : ℕ) - 3) else 0)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ k ∈ Finset.range M, ((if k = 0 then (34 / 10 ^ 16 : ℝ) else 0) +
          (if k = 1 ∨ k = 2 then (6 / 10 ^ 16 : ℝ) else 0) +
          (if 3 ≤ k then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k - 3) else 0)) := by
        exact (Fin.sum_univ_eq_sum_range (fun k : ℕ =>
          (if k = 0 then (34 / 10 ^ 16 : ℝ) else 0) +
          (if k = 1 ∨ k = 2 then (6 / 10 ^ 16 : ℝ) else 0) +
          (if 3 ≤ k then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k - 3) else 0)) M)
    _ = (∑ k ∈ Finset.range M, if k = 0 then (34 / 10 ^ 16 : ℝ) else 0) +
        (∑ k ∈ Finset.range M, if k = 1 ∨ k = 2 then (6 / 10 ^ 16 : ℝ) else 0) +
        (∑ k ∈ Finset.range M, if 3 ≤ k then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k - 3) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (34 / 10 ^ 16 : ℝ) + (12 / 10 ^ 16 : ℝ) + (1 / 10 ^ 16 : ℝ) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · have h0 : ∑ k ∈ Finset.range M, (if k = 0 then (34 / 10 ^ 16 : ℝ) else 0) ≤
              ∑ k ∈ ({0} : Finset ℕ), (34 / 10 ^ 16 : ℝ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_singleton] at hk ⊢; exact hk.2) (fun _ _ _ => by norm_num)
          simpa using h0
        · have h12 : ∑ k ∈ Finset.range M, (if k = 1 ∨ k = 2 then (6 / 10 ^ 16 : ℝ) else 0) ≤
              ∑ k ∈ ({1, 2} : Finset ℕ), (6 / 10 ^ 16 : ℝ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hk ⊢; exact hk.2) (fun _ _ _ => by norm_num)
          have hpair : ∑ k ∈ ({1, 2} : Finset ℕ), (6 / 10 ^ 16 : ℝ) = 12 / 10 ^ 16 := by norm_num
          exact h12.trans hpair.le
        · have h3sum : ∑ k ∈ Finset.range M,
              (if 3 ≤ k then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k - 3) else 0) ≤
              (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ m := by
            rw [Finset.mul_sum]
            calc ∑ k ∈ Finset.range M,
                  (if 3 ≤ k then (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k - 3) else 0)
                = ∑ k ∈ (Finset.range M).filter (fun k => 3 ≤ k),
                    (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ (k - 3) := by
                  rw [Finset.sum_filter]
              _ ≤ ∑ m ∈ Finset.range M,
                    (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * (1 / 2 : ℝ) ^ m := by
                  refine Finset.sum_le_sum_of_injOn (fun k => k - 3) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
                  · intro k₁ hk₁ k₂ hk₂ h_eq
                    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
                    dsimp only at h_eq; omega
                  · intro m hm
                    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hm ⊢
                    rcases hm with ⟨k, ⟨hkM, _⟩, rfl⟩
                    omega
          have hnum : (5 * ((8 / 5 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ))) * 2 ≤ 1 / 10 ^ 16 := by norm_num
          exact h3sum.trans ((mul_le_mul_of_nonneg_left (geom_half_pow_sum_le M) (by positivity)).trans hnum)
    _ = 47 / 10 ^ 16 := by norm_num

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

private lemma boxConv_elem_S_bound
    (K_S : ℕ) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (N : ℕ) (hN2 : 2 ≤ N) (hwin : winLo N ≤ N)
    (h5Y : 5 ≤ Y_mid N) (hY20 : 20000 ≤ Y_mid N) (hYZ : Y_mid N ≤ Z_cram N + 1)
    (m c₁ c₂ : ℕ) (hm : m ∈ Finset.Ioc N (2 * N))
    (S P_W : Finset ℕ) (hS_sub : S ⊆ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime)
    (hSW : S ⊆ P_W) (hPW_sub : P_W ⊆ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime)
    (swap02 : Bool) :
    let bpY := chenBrunPart23 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
    let bpB := chenBrunPart23 K_S hKS1 hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
    let P_Y := (Finset.Ico 5 (Y_mid N)).filter Nat.Prime
    ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
      (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
      (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      (if swap02 then
        (if ∀ q ∈ S, q ∣ a then (1 : ℝ) else 0) *
          (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * ind_lt 5 (Y_mid N) (a + 2)
       else
        ind_lt 5 (Y_mid N) a * (if ∀ q ∈ S, q ∣ a + 2 then (1 : ℝ) else 0) *
          (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
      pairModel N c₂ (m - a)
    else 0) ≤
      2 * (N : ℝ) *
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
  have hPY_sub_Z : P_Y ⊆ primes5 (Z_cram N) := by
    intro p hp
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
  have hind_nn : ∀ n, 0 ≤ ind_lt 5 (Y_mid N) n := fun n => by
    dsimp [ind_lt]; split_ifs <;> norm_num
  have hPW_nn : ∀ n, 0 ≤ ∏ p ∈ P_Y \ P_W, (1 - if p ∣ n then (1 : ℝ) else 0) := fun n =>
    Finset.prod_nonneg fun p _ => by split_ifs <;> norm_num
  have hbrunY_nn : ∀ n, 0 ≤ brunU_part bpY n := fun n => by
    dsimp [brunU_part, ChenBridge.brunUpper, FareyBrun.box]
    exact Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
  have hbrunB_nn : ∀ n, 0 ≤ brunU_part bpB n := fun n => by
    dsimp [brunU_part, ChenBridge.brunUpper, FareyBrun.box]
    exact Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
  have hMain_nn : 0 ≤ 2 * (N : ℝ) * (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
      (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m := by
    have h1p : ∀ p ∈ P_Y, (0 : ℝ) ≤ (1 - (1 : ℝ) / p)⁻¹ := fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5])
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun p hp => div_nonneg (pow_nonneg (h1p p (hS_sub hp)) 4) (Nat.cast_nonneg _)))
      (Finset.prod_nonneg fun p hp => h1p p (hPW_sub (Finset.mem_sdiff.mp hp).1)))
      (le_trans zero_le_one (one_le_singSeries5 m))
  have hErr_nn : 0 ≤ 9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
      (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
        ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (by positivity)
  have hSumY : ∀ i, ∑ p ∈ bpY.P i, (1 : ℝ) / p ≤ 1 / 2 :=
    chenBrunPart23_hSum K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
  have hSumB : ∀ j, ∑ p ∈ bpB.P j, (1 : ℝ) / p ≤ 1 / 2 :=
    chenBrunPart23_hSum K_S hKS1 hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
  have herrY_bd : ∏ i : bpY.ι, (1 + 16 * (if (bpY.P i).card ≤ 1 ∧ 6 ≤ bpY.r i then 0
      else 120 * (2 : ℝ) ^ (2 * bpY.r i + 1) / (((2 * bpY.r i + 1).factorial : ℕ) : ℝ))) ≤ 1 + 1 / 10 ^ 10 := by
    have := chenBrunPart23_herr K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y (c := 16) (by norm_num) le_rfl
    exact this.trans (by norm_num)
  have herrB_bd : ∏ j : bpB.ι, (1 + 4 * (if (bpB.P j).card ≤ 1 ∧ 6 ≤ bpB.r j then 0
      else 120 * (2 : ℝ) ^ (2 * bpB.r j + 1) / (((2 * bpB.r j + 1).factorial : ℕ) : ℝ))) ≤ 1 + 1 / 10 ^ 11 := by
    have := chenBrunPart23_herr K_S hKS1 hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ (c := 4) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have hPW_to_box : ∀ n, ∏ p ∈ P_Y \ P_W, (1 - if p ∣ n then (1 : ℝ) else 0) ≤
      FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ n then (1 : ℝ) else 0) (fun j => 2 * bpY.r j) := by
    intro n
    have hbi : P_Y \ P_W = (Finset.univ : Finset bpY.ι).biUnion (fun j => bpY.P j \ P_W) := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpY, hpW⟩
        have hp_ico := Finset.mem_filter.mp hpY
        obtain ⟨j, hj⟩ := bpY.hcover p hp_ico.1 hp_ico.2
        exact ⟨j, hj, hpW⟩
      · rintro ⟨j, hj, hpW⟩
        have hp_pr := bpY.hprime j p hj
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_pr.2.1, hp_pr.2.2.1⟩, hp_pr.1⟩, hpW⟩
    have hdisj : ((Finset.univ : Finset (bpY.ι)) : Set bpY.ι).PairwiseDisjoint (fun j => bpY.P j \ P_W) := by
      intro i _ j _ hij
      exact (bpY.hdisj hij).mono Finset.sdiff_subset Finset.sdiff_subset
    rw [hbi, Finset.prod_biUnion hdisj]
    dsimp [FareyBrun.box]
    refine prod_le_prod_nn Finset.univ
      (fun j => ∏ p ∈ bpY.P j \ P_W, (1 - if p ∣ n then (1 : ℝ) else 0))
      (fun j => ErdosStraus.RoughEstimates.truncation (bpY.P j \ P_W) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bpY.r j))
      (fun j _ => Finset.prod_nonneg fun p _ => by split_ifs <;> norm_num)
      (fun j _ => truncation_even_ind_le (bpY.P j \ P_W) (fun p => if p ∣ n then (1 : ℝ) else 0)
        (fun p _ => by split_ifs <;> simp) (bpY.r j))
  have hind_to_brun : ∀ n, ind_lt 5 (Y_mid N) n ≤ brunU_part bpY n := fun n => by
    linarith only [(brunU_part_sub_ind_lt_le bpY n).1]
  have hpair_bd : ∀ a, a < m → pairModel N c₂ (m - a) ≤
      3 * (modelNorm5 (Z_cram N)) ^ 2 *
        (brunU_part bpY (m - a) * brunU_part bpY (m + 2 - a) *
          brunU_part bpB (m - a) * brunU_part bpB (m + 2 - a)) := by
    intro a ham
    have hma : m - a + 2 = m + 2 - a := by omega
    dsimp [pairModel]
    split_ifs
    · have h1 := cramer5_le_prod_two_brunU h5Y hYZ bpY bpB (n := m - a)
      have h2 := cramer5_le_prod_two_brunU h5Y hYZ bpY bpB (n := m - a + 2)
      rw [hma] at h2
      have h12 := mul_le_mul h1 h2 (by dsimp [cramer5]; split_ifs <;> simp [hm_nn])
        (mul_nonneg (hm_nn _) (mul_nonneg (hbrunY_nn _) (hbrunB_nn _)))
      have h3 := mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 3)
      set mZ := modelNorm5 (Z_cram N)
      set u1 := brunU_part bpY (m - a)
      set u2 := brunU_part bpY (m + 2 - a)
      set v1 := brunU_part bpB (m - a)
      set v2 := brunU_part bpB (m + 2 - a)
      rw [hma]
      calc (3 * cramer5 (Z_cram N) (m - a) * cramer5 (Z_cram N) (m + 2 - a))
          = 3 * (cramer5 (Z_cram N) (m - a) * cramer5 (Z_cram N) (m + 2 - a)) := by ring
        _ ≤ 3 * ((mZ * (u1 * v1)) * (mZ * (u2 * v2))) := h3
        _ = 3 * mZ ^ 2 * (u1 * u2 * v1 * v2) := by ring
    · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (hbrunY_nn _) (hbrunY_nn _)) (hbrunB_nn _)) (hbrunB_nn _))
  have hconst_le :
      ((m - winLo N : ℕ) : ℝ) / 18 * 9 *
        ((modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
          (∏ p ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 4) *
          (∏ p ∈ (Finset.Ico (Y_mid N) (Z_cram N + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 2)) *
        (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) ≤ 2 * (N : ℝ) := by
    have hm18 : ((m - winLo N : ℕ) : ℝ) / 18 * 9 ≤ (N : ℝ) := by
      have hle : (m - winLo N : ℕ) ≤ 2 * N := by omega
      have hleR : ((m - winLo N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hle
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
    have hnum : (N : ℝ) * (10002 / 10000 : ℝ) * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) ≤ 2 * (N : ℝ) := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      nlinarith only [hN0]
    calc _ = (((m - winLo N : ℕ) : ℝ) / 18 * 9 *
          ((modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (∏ p ∈ (Finset.Ico 5 (Y_mid N)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 4) *
            (∏ p ∈ (Finset.Ico (Y_mid N) (Z_cram N + 1)).filter Nat.Prime, (1 - (1 : ℝ) / p) ^ 2))) *
          (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) := by ring
      _ ≤ ((N : ℝ) * (10002 / 10000 : ℝ)) * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 (by norm_num)) (by norm_num)
      _ = (N : ℝ) * (10002 / 10000 : ℝ) * (1 + 1 / 10 ^ 10) * (1 + 1 / 10 ^ 11) := by ring
      _ ≤ 2 * (N : ℝ) := hnum
  have hsub_le_crt : ∀ (P_pred : ℕ → Prop) [DecidablePred P_pred]
      (gA gB : ℕ → ℝ),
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
    intro P_pred _ gA gB hgB_nn hpt
    have hsub_set : Finset.Ioc (winLo N) m ⊆ winI N := fun a ha => by
      simp only [winI, Finset.mem_Ioc] at ha ⊢
      exact ⟨ha.1, ha.2.trans hm_le2N⟩
    have hsum_eq :
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            gA a * pairModel N c₂ (m - a) else 0) =
        ∑ a ∈ Finset.Ioc (winLo N) m, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            gA a * pairModel N c₂ (m - a) else 0) := by
      refine (Finset.sum_subset hsub_set fun a ha hnot => ?_).symm
      simp only [winI, Finset.mem_Ioc] at ha hnot
      have hm_le : m < a := by omega
      rw [if_neg (fun h => by omega)]
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · rw [if_pos hcond]
      exact hpt a ha hcond.1 hcond.2
    · rw [if_neg hcond]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (hgB_nn a ha)
  have hkill : ∀ (a : ℕ), a < m →
      (∀ p ∈ S, p ∈ P_Y) →
      (∃ p ∈ S, p ∣ m - a ∨ p ∣ m - a + 2) →
      pairModel N c₂ (m - a) = 0 := by
    rintro a _ hSY ⟨p, hpS, hp_dvd⟩
    have hpZ : p ∈ primes5 (Z_cram N) := hPY_sub_Z (hSY p hpS)
    have hcz : ∀ n, p ∣ n → cramer5 (Z_cram N) n = 0 := fun n hpn => by
      dsimp [cramer5]
      rw [if_neg (fun h => h p hpZ hpn)]
    dsimp [pairModel]
    split_ifs
    · rcases hp_dvd with hd | hd
      · rw [hcz (m - a) hd, mul_zero, zero_mul]
      · rw [hcz (m - a + 2) hd, mul_zero]
    · rfl
  cases swap02
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hSm : ∀ p ∈ S, ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4
    · have hcrt := global_crt_block_avg_bound bpY bpB h5Y hSumY hSumB herrY_bd herrB_bd
        m (winLo N) m c₁ hLU le_rfl hm_pos S P_W hS_sub hSW hSm
      have hsub := hsub_le_crt (fun _ => True)
        (fun a => ind_lt 5 (Y_mid N) a * (if ∀ q ∈ S, q ∣ a + 2 then (1 : ℝ) else 0) *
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
            have h1 : ind_lt 5 (Y_mid N) a * 1 * ∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0) ≤
                brunU_part bpY a * FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a + 2 then (1 : ℝ) else 0)
                  (fun j => 2 * bpY.r j) := by
              rw [mul_one]
              exact mul_le_mul (hind_to_brun a) (hPW_to_box (a + 2)) (hPW_nn _) (hbrunY_nn _)
            have h2 := mul_le_mul h1 (hpair_bd a ham) (hpair_nn _) (mul_nonneg (hbrunY_nn _)
              (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _))
            have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (modelNorm5 (Y_mid N))))
            refine (le_of_eq (by ring)).trans (h3.trans_eq (by ring))
          · have hzero : (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                (ind_lt 5 (Y_mid N) a * (if ∀ q ∈ S, q ∣ a + 2 then (1 : ℝ) else 0) *
                  (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
                pairModel N c₂ (m - a) = 0 := by
              rw [not_and_or] at hcS
              rcases hcS with h | h
              · simp [h]
              · simp [h]
            rw [hzero]
            refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) ?_
            refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
            · split_ifs <;> norm_num
            · exact hbrunY_nn _
            · exact Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
            · exact hbrunY_nn _
            · exact hbrunY_nn _
            · exact hbrunB_nn _
            · exact hbrunB_nn _)
      have hcrt' := mul_le_mul_of_nonneg_left hcrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (modelNorm5 (Y_mid N)))) (sq_nonneg (modelNorm5 (Z_cram N))))
      have hinter : (P_Y ∩ P_W) \ S = P_W \ S := by
        rw [Finset.inter_eq_right.mpr hPW_sub]
      rw [hinter] at hcrt'
      have hcomb := hsub.trans hcrt'
      refine hcomb.trans ?_
      rw [mul_add]
      refine add_le_add ?_ le_rfl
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
      have hprod_nn : 0 ≤ (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m := by
        have h1p : ∀ p ∈ P_Y, (0 : ℝ) ≤ (1 - (1 : ℝ) / p)⁻¹ := fun p hp => by
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5])
        refine mul_nonneg (mul_nonneg
          (Finset.prod_nonneg fun p hp => div_nonneg (pow_nonneg (h1p p (hS_sub hp)) 4) (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun p hp => h1p p (hPW_sub (Finset.mem_sdiff.mp hp).1)))
          (le_trans zero_le_one (one_le_singSeries5 m))
      exact (mul_le_mul_of_nonneg_right hconst_le hprod_nn).trans_eq (by ring)
    · push Not at hSm
      have hzero : ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (ind_lt 5 (Y_mid N) a * (if ∀ q ∈ S, q ∣ a + 2 then (1 : ℝ) else 0) *
            (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with hcond h1 h2
        · obtain ⟨p, hpS, hp_dvd⟩ := hSm
          have hpair0 : pairModel N c₂ (m - a) = 0 := by
            refine hkill a hcond.1 (fun q hq => hS_sub hq) ⟨p, hpS, ?_⟩
            by_cases hpm2 : p ∣ m + 2
            · left
              have ha2 := h2 p hpS
              have heq : m + 2 = (m - a) + (a + 2) := by omega
              exact (Nat.dvd_add_left ha2).mp (heq ▸ hpm2)
            · right
              have hpm4 : p ∣ m + 4 := hp_dvd hpm2
              have ha2 := h2 p hpS
              have heq : m + 4 = (m - a + 2) + (a + 2) := by omega
              exact (Nat.dvd_add_left ha2).mp (heq ▸ hpm4)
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
      have hsub := hsub_le_crt (fun _ => True)
        (fun a => (if ∀ q ∈ S, q ∣ a then (1 : ℝ) else 0) *
          (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * ind_lt 5 (Y_mid N) (a + 2))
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
            have h1 : 1 * (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * ind_lt 5 (Y_mid N) (a + 2) ≤
                FareyBrun.box (fun j => bpY.P j \ P_W) (fun p => if p ∣ a then (1 : ℝ) else 0)
                  (fun j => 2 * bpY.r j) * brunU_part bpY (a + 2) := by
              rw [one_mul]
              exact mul_le_mul (hPW_to_box a) (hind_to_brun (a + 2)) (hind_nn _)
                (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _)
            have h2 := mul_le_mul h1 (hpair_bd a ham) (hpair_nn _) (mul_nonneg
              (Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _)
              (hbrunY_nn _))
            have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (modelNorm5 (Y_mid N))))
            refine (le_of_eq (by ring)).trans (h3.trans_eq (by ring))
          · have hzero : (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                ((if ∀ q ∈ S, q ∣ a then (1 : ℝ) else 0) *
                  (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * ind_lt 5 (Y_mid N) (a + 2)) *
                pairModel N c₂ (m - a) = 0 := by
              rw [not_and_or] at hcS
              rcases hcS with h | h
              · simp [h]
              · simp [h]
            rw [hzero]
            refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) ?_
            refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
            · split_ifs <;> norm_num
            · exact Finset.prod_nonneg fun _ _ => truncation_even_nonneg _ _ (fun _ _ => by split_ifs <;> simp) _
            · exact hbrunY_nn _
            · exact hbrunY_nn _
            · exact hbrunY_nn _
            · exact hbrunB_nn _
            · exact hbrunB_nn _)
      have hcrt' := mul_le_mul_of_nonneg_left hcrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (sq_nonneg (modelNorm5 (Y_mid N)))) (sq_nonneg (modelNorm5 (Z_cram N))))
      have hinter : (P_Y ∩ P_W) \ S = P_W \ S := by
        rw [Finset.inter_eq_right.mpr hPW_sub]
      rw [hinter] at hcrt'
      have hcomb := hsub.trans hcrt'
      refine hcomb.trans ?_
      rw [mul_add]
      refine add_le_add ?_ le_rfl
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
      have hprod_nn : 0 ≤ (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m := by
        have h1p : ∀ p ∈ P_Y, (0 : ℝ) ≤ (1 - (1 : ℝ) / p)⁻¹ := fun p hp => by
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5])
        refine mul_nonneg (mul_nonneg
          (Finset.prod_nonneg fun p hp => div_nonneg (pow_nonneg (h1p p (hS_sub hp)) 4) (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun p hp => h1p p (hPW_sub (Finset.mem_sdiff.mp hp).1)))
          (le_trans zero_le_one (one_le_singSeries5 m))
      exact (mul_le_mul_of_nonneg_right hconst_le hprod_nn).trans_eq (by ring)
    · push Not at hSm
      have hzero : ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          ((if ∀ q ∈ S, q ∣ a then (1 : ℝ) else 0) *
            (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * ind_lt 5 (Y_mid N) (a + 2)) *
          pairModel N c₂ (m - a) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with hcond h1 h2
        · obtain ⟨p, hpS, hp_dvd⟩ := hSm
          have hpair0 : pairModel N c₂ (m - a) = 0 := by
            refine hkill a hcond.1 (fun q hq => hS_sub hq) ⟨p, hpS, ?_⟩
            by_cases hpm : p ∣ m
            · left
              have ha := h2 p hpS
              have heq : m = (m - a) + a := by omega
              exact (Nat.dvd_add_left ha).mp (heq ▸ hpm)
            · right
              have hpm2 : p ∣ m + 2 := hp_dvd hpm
              have ha := h2 p hpS
              have heq : m + 2 = (m - a + 2) + a := by omega
              exact (Nat.dvd_add_left ha).mp (heq ▸ hpm2)
          rw [hpair0, mul_zero]
        · ring
        · ring
        · ring
        · rfl
      exact hzero.trans_le (add_nonneg hMain_nn hErr_nn)

private lemma boxConv_brun_elem_W_le
    (K_S : ℕ) (hKS : 30000 ≤ K_S) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (N : ℕ) (hN2 : 2 ≤ N) (hwin : winLo N ≤ N)
    (h5Y : 5 ≤ Y_mid N) (hY20 : 20000 ≤ Y_mid N) (hYZ : Y_mid N ≤ Z_cram N + 1)
    (m c₁ c₂ : ℕ) (hm : m ∈ Finset.Ioc N (2 * N))
    (W : Finset (chenBrunPart29 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y).ι)
    (swap02 : Bool) :
    let bpS := chenBrunPart29 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
    let bpY := chenBrunPart23 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
    let bpB := chenBrunPart23 K_S hKS1 hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
    ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
      (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
      (3 * (modelNorm5 (Y_mid N)) ^ 2) *
      (if swap02 then
        (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
          (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) *
          ind_lt 5 (Y_mid N) (a + 2)
       else
        ind_lt 5 (Y_mid N) a *
          (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
          (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
      pairModel N c₂ (m - a)
    else 0) ≤
      (∏ i ∈ W, bpS_x bpS i) * (2 * (N : ℝ)) * singSeries5 m +
      ((W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ) *
        (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
          (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
            ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) := by
  classical
  intro bpS bpY bpB
  have hRHS_nn : 0 ≤ (∏ i ∈ W, bpS_x bpS i) * (2 * (N : ℝ)) * singSeries5 m +
      ((W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ) *
        (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
          (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
            ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) := by
    refine add_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => bpS_x_nonneg bpS i) (by positivity))
      (le_trans zero_le_one (one_le_singSeries5 m))) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (by positivity)))
  by_cases hcard : ∀ i ∈ W, 2 * bpS.r i + 1 ≤ (bpS.P i).card
  · set P_Y := (Finset.Ico 5 (Y_mid N)).filter Nat.Prime
    set P_W := W.biUnion bpS.P
    have hPW_sub : P_W ⊆ P_Y := by
      intro p hp
      obtain ⟨i, _, hpP⟩ := Finset.mem_biUnion.mp hp
      have hp_pr := bpS.hprime i p hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_pr.2.1, hp_pr.2.2.1⟩, hp_pr.1⟩
    have hK_eq : bpS.K₀ = K_S := rfl
    have hgt_W : ∀ i ∈ W, ∀ p ∈ bpS.P i, 30000 < p := by
      intro i hi p hpP
      rcases bpS.hr_small_or_gt i with ⟨hc1, hr6⟩ | hgt
      · exfalso; have := hcard i hi; omega
      · exact hKS.trans_lt (hK_eq ▸ hgt p hpP)
    have hPW_gt : ∀ p ∈ P_W, 30000 < p := fun p hp => by
      obtain ⟨i, hiW, hpP⟩ := Finset.mem_biUnion.mp hp
      exact hgt_W i hiW p hpP
    have hcomp_eq : ∀ n, ∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ n then (1 : ℝ) else 0) =
        ∏ p ∈ P_Y \ P_W, (1 - if p ∣ n then (1 : ℝ) else 0) := by
      intro n
      have hbi : (Finset.univ \ W).biUnion bpS.P = P_Y \ P_W := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and, P_W, P_Y, Finset.mem_filter]
        constructor
        · rintro ⟨i, hiW, hpP⟩
          have hp_pr := bpS.hprime i p hpP
          refine ⟨⟨Finset.mem_Ico.mpr ⟨hp_pr.2.1, hp_pr.2.2.1⟩, hp_pr.1⟩, ?_⟩
          rintro ⟨j, hjW, hpj⟩
          have hij : i ≠ j := fun h => hiW (h ▸ hjW)
          exact (Finset.disjoint_left.mp (bpS.hdisj hij) hpP) hpj
        · rintro ⟨⟨hico, hp_pr⟩, hnot⟩
          obtain ⟨i, hi⟩ := bpS.hcover p hico hp_pr
          exact ⟨i, fun hiW => hnot ⟨i, hiW, hi⟩, hi⟩
      have hdisj : ((Finset.univ \ W : Finset bpS.ι) : Set bpS.ι).PairwiseDisjoint bpS.P :=
        fun i _ j _ hij => bpS.hdisj hij
      rw [← hbi, Finset.prod_biUnion hdisj]
    have helem_eq : ∀ n,
        ∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bpS.r i + 1) =
        ∑ f ∈ W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1)),
          if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ n then (1 : ℝ) else 0 := by
      intro n
      dsimp [ErdosStraus.RoughEstimates.elementary]
      rw [Finset.prod_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hdisj : ((W.attach : Finset W) : Set W).PairwiseDisjoint (fun i => f i.1 i.2) := by
        intro i _ j _ hij
        have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        have hf_i := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1
        have hf_j := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf j.1 j.2)).1
        exact (bpS.hdisj hij').mono hf_i hf_j
      rw [← Finset.prod_biUnion hdisj]
      by_cases hall : ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ n
      · rw [if_pos hall]
        exact Finset.prod_eq_one fun q hq => by rw [if_pos (hall q hq)]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨q, hq, hnq⟩ := hall
        exact Finset.prod_eq_zero hq (by rw [if_neg hnq])
    have hsplit_sum :
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then
            (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) *
              ind_lt 5 (Y_mid N) (a + 2)
           else
            ind_lt 5 (Y_mid N) a *
              (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a)
        else 0) =
        ∑ f ∈ W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1)),
          ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (if swap02 then
              (if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ a then (1 : ℝ) else 0) *
                (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * ind_lt 5 (Y_mid N) (a + 2)
             else
              ind_lt 5 (Y_mid N) a *
                (if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ a + 2 then (1 : ℝ) else 0) *
                (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a)
          else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hcond : a < m ∧ m - a ∈ winI N
      · rw [if_pos hcond]
        simp only [if_pos hcond]
        cases swap02
        · simp only [Bool.false_eq_true, ↓reduceIte, helem_eq (a + 2), hcomp_eq (a + 2)]
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun f _ => by ring
        · simp only [↓reduceIte, helem_eq a, hcomp_eq a]
          simp only [Finset.mul_sum, Finset.sum_mul]
      · simp [hcond]
    rw [hsplit_sum]
    have hf_le : ∀ f ∈ W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1)),
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then
            (if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ a then (1 : ℝ) else 0) *
              (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a then (1 : ℝ) else 0)) * ind_lt 5 (Y_mid N) (a + 2)
           else
            ind_lt 5 (Y_mid N) a *
              (if ∀ q ∈ W.attach.biUnion (fun i => f i.1 i.2), q ∣ a + 2 then (1 : ℝ) else 0) *
              (∏ p ∈ P_Y \ P_W, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a)
        else 0) ≤
        (∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p)) * (2 * (N : ℝ)) * singSeries5 m +
        9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
          (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
            ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2) := by
      intro f hf
      set S_f := W.attach.biUnion (fun i => f i.1 i.2)
      have hSf_PW : S_f ⊆ P_W := by
        intro p hp
        obtain ⟨i, _, hpf⟩ := Finset.mem_biUnion.mp hp
        have hsub := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1
        exact Finset.mem_biUnion.mpr ⟨i.1, i.2, hsub hpf⟩
      have hSf_PY : S_f ⊆ P_Y := hSf_PW.trans hPW_sub
      have h1 := boxConv_elem_S_bound K_S hKS1 hMK N hN2 hwin h5Y hY20 hYZ m c₁ c₂ hm S_f P_W
        hSf_PY hSf_PW hPW_sub swap02
      refine h1.trans ?_
      refine add_le_add ?_ le_rfl
      have hprod_S :
          (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹) ≤
          ∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p) := by
        have hp_rew : ∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ) =
            (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹) * (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => ?_; ring
        rw [hp_rew]
        have hPW_sdiff : (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹) * (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹) =
            ∏ p ∈ P_W, (1 - (1 : ℝ) / p)⁻¹ := by
          rw [mul_comm]; exact Finset.prod_sdiff hSf_PW
        have hPW_eq : ∏ p ∈ P_W, (1 - (1 : ℝ) / p)⁻¹ = ∏ i ∈ W, ∏ p ∈ bpS.P i, (1 - (1 : ℝ) / p)⁻¹ :=
          Finset.prod_biUnion (fun i _ j _ hij => bpS.hdisj hij)
        have hPW_bd : ∏ p ∈ P_W, (1 - (1 : ℝ) / p)⁻¹ ≤ ∏ i ∈ W, (5 : ℝ) := by
          rw [hPW_eq]
          refine prod_le_prod_nn W (fun i => ∏ p ∈ bpS.P i, (1 - (1 : ℝ) / p)⁻¹) (fun _ => (5 : ℝ))
            (fun i _ => Finset.prod_nonneg fun p hpP => by
              have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (bpS.hprime i p hpP).2.2.2
              exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hp5])]; linarith only [hp5]))
            (fun i _ => chenBrunPart29_block_inv_le K_S hKS hKS1 hMK 5 (Y_mid N) le_rfl h5Y i)
        have hS_bd : ∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ) ≤
            ∏ i ∈ W.attach, ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p := by
          have hdisj : ((W.attach : Finset W) : Set W).PairwiseDisjoint (fun i => f i.1 i.2) := by
            intro i _ j _ hij
            have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
            have hf_i := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1
            have hf_j := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf j.1 j.2)).1
            exact (bpS.hdisj hij').mono hf_i hf_j
          rw [Finset.prod_biUnion hdisj]
          refine prod_le_prod_nn W.attach
            (fun i => ∏ p ∈ f i.1 i.2, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ))
            (fun i => ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p)
            (fun i _ => Finset.prod_nonneg fun p hp => by
              have hsub := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1
              have hp_gt : 30000 < p := hgt_W i.1 i.2 p (hsub hp)
              have hpR : (30000 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
              have hinv_nn : 0 ≤ (1 - (1 : ℝ) / p)⁻¹ :=
                inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hpR])]; linarith only [hpR])
              exact div_nonneg (pow_nonneg hinv_nn 3) (Nat.cast_nonneg _))
            (fun i _ => prod_le_prod_nn (f i.1 i.2)
              (fun p => (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ))
              (fun p => (10002 / 10000 : ℝ) / p)
              (fun p hp => by
                have hsub := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1
                have hp_gt : 30000 < p := hgt_W i.1 i.2 p (hsub hp)
                have hpR : (30000 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
                have hinv_nn : 0 ≤ (1 - (1 : ℝ) / p)⁻¹ :=
                  inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hpR])]; linarith only [hpR])
                exact div_nonneg (pow_nonneg hinv_nn 3) (Nat.cast_nonneg _))
              (fun p hp => by
                have hsub := (Finset.mem_powersetCard.mp (Finset.mem_pi.mp hf i.1 i.2)).1
                have hp_gt : 30000 < p := hgt_W i.1 i.2 p (hsub hp)
                have hpR : (30000 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
                have h1p : (1 : ℝ) ≤ (1 - (1 : ℝ) / p)⁻¹ := by
                  rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by linarith only [hpR])]; linarith only [hpR])]
                  linarith only [show (0 : ℝ) ≤ 1 / p from by positivity]
                have h34 : (1 - (1 : ℝ) / p)⁻¹ ^ 3 ≤ (1 - (1 : ℝ) / p)⁻¹ ^ 4 := by
                  calc (1 - (1 : ℝ) / p)⁻¹ ^ 3 = (1 - (1 : ℝ) / p)⁻¹ ^ 3 * 1 := (mul_one _).symm
                    _ ≤ (1 - (1 : ℝ) / p)⁻¹ ^ 3 * (1 - (1 : ℝ) / p)⁻¹ :=
                        mul_le_mul_of_nonneg_left h1p (by positivity)
                    _ = (1 - (1 : ℝ) / p)⁻¹ ^ 4 := by ring
                have h4 := inv_one_sub_prime_pow4_le hp_gt
                exact div_le_div_of_nonneg_right (h34.trans h4) (Nat.cast_nonneg _)))
        have hcomb_eq :
            ((∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹) * (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ))) *
              (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹) =
            (∏ p ∈ P_W, (1 - (1 : ℝ) / p)⁻¹) * (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 3 / (p : ℝ)) := by
          rw [← hPW_sdiff]; ring
        rw [hcomb_eq]
        have hmul := mul_le_mul hPW_bd hS_bd (Finset.prod_nonneg fun p hp => by
          have hpR : (30000 : ℝ) < (p : ℝ) := by exact_mod_cast hPW_gt p (hSf_PW hp)
          have hinv_nn : 0 ≤ (1 - (1 : ℝ) / p)⁻¹ :=
            inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by linarith only [hpR])]; linarith only [hpR])
          exact div_nonneg (pow_nonneg hinv_nn 3) (Nat.cast_nonneg _)) (by positivity)
        refine hmul.trans_eq ?_
        rw [← Finset.prod_attach W (fun _ => (5 : ℝ)), ← Finset.prod_mul_distrib]
      have hss_nn : 0 ≤ (2 * (N : ℝ)) * singSeries5 m :=
        mul_nonneg (by positivity) (le_trans zero_le_one (one_le_singSeries5 m))
      calc 2 * (N : ℝ) * (∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) *
              (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹) * singSeries5 m
          = ((∏ p ∈ S_f, (1 - (1 : ℝ) / p)⁻¹ ^ 4 / (p : ℝ)) * (∏ p ∈ P_W \ S_f, (1 - (1 : ℝ) / p)⁻¹)) *
              ((2 * (N : ℝ)) * singSeries5 m) := by ring
        _ ≤ (∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p)) *
              ((2 * (N : ℝ)) * singSeries5 m) := mul_le_mul_of_nonneg_right hprod_S hss_nn
        _ = (∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p)) *
              (2 * (N : ℝ)) * singSeries5 m := by ring
    have hsum_f := Finset.sum_le_sum hf_le
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_f
    refine hsum_f.trans (add_le_add ?_ le_rfl)
    have hpull :
        ∑ f ∈ W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1)),
          (∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p)) * (2 * (N : ℝ)) * singSeries5 m =
        (∑ f ∈ W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1)),
          ∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p)) * (2 * (N : ℝ)) * singSeries5 m := by
      simp only [← Finset.sum_mul]
    rw [hpull]
    have hss_nn : 0 ≤ (2 * (N : ℝ)) * singSeries5 m :=
      mul_nonneg (by positivity) (le_trans zero_le_one (one_le_singSeries5 m))
    have hprod_sum :
        ∑ f ∈ W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1)),
          ∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p) ≤
        ∏ i ∈ W, bpS_x bpS i := by
      have heq :
          ∑ f ∈ W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1)),
            ∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p) =
          ∏ i ∈ W, (5 * ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun p => (10002 / 10000 : ℝ) / p) (2 * bpS.r i + 1)) := by
        dsimp [ErdosStraus.RoughEstimates.elementary]
        simp only [Finset.mul_sum]
        rw [Finset.prod_sum]
      rw [heq]
      refine prod_le_prod_nn W
        (fun i => 5 * ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun p => (10002 / 10000 : ℝ) / p) (2 * bpS.r i + 1))
        (fun i => bpS_x bpS i)
        (fun i _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.prod_nonneg fun p _ => by positivity))
        (fun i hi => by
          dsimp [bpS_x]
          rw [if_neg (not_lt.mpr (hcard i hi))]
          have he := elementary_le_sum_pow_div_fact (bpS.P i) (fun p => (10002 / 10000 : ℝ) / p)
            (fun p _ => by positivity) (2 * bpS.r i + 1)
          have hm := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 5)
          exact hm.trans_eq (by ring))
    calc _ = (∑ f ∈ W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1)),
            ∏ i ∈ W.attach, (5 * ∏ p ∈ f i.1 i.2, (10002 / 10000 : ℝ) / p)) * ((2 * (N : ℝ)) * singSeries5 m) := by ring
      _ ≤ (∏ i ∈ W, bpS_x bpS i) * ((2 * (N : ℝ)) * singSeries5 m) :=
          mul_le_mul_of_nonneg_right hprod_sum hss_nn
      _ = (∏ i ∈ W, bpS_x bpS i) * (2 * (N : ℝ)) * singSeries5 m := by ring
  · push Not at hcard
    obtain ⟨i₀, hi0_mem, hi0_lt⟩ := hcard
    have helem0 : ∀ n, ∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i)
        (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bpS.r i + 1) = 0 := fun n => by
      refine Finset.prod_eq_zero hi0_mem ?_
      dsimp [ErdosStraus.RoughEstimates.elementary]
      rw [Finset.powersetCard_eq_empty.mpr hi0_lt, Finset.sum_empty]
    have hzero : ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then
          (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
            (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) *
            ind_lt 5 (Y_mid N) (a + 2)
         else
          ind_lt 5 (Y_mid N) a *
            (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
            (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
        pairModel N c₂ (m - a) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      cases swap02 <;> simp [helem0]
    exact hzero.trans_le hRHS_nn

private lemma boxConv_brunU_sub_ind_lt_gen
    (K_S : ℕ) (hKS : 30000 ≤ K_S) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (swap02 : Bool) :
    ∀ᶠ N in Filter.atTop,
      ∃ (h5Y : 5 ≤ Y_mid N),
        ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
          ∀ (h : ℕ → ℝ),
            (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
            ∀ m ∈ Finset.Ioc N (2 * N),
              let bpS := chenBrunPart29 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
              boxConv N
                (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                  (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                  (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
                   else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2))))
                h m ≤ (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    have : (20001 : ℝ) ≤ (Y_mid N : ℝ) + 1 := hbig.trans hY.2.2.2.2.2.1
    have : (20000 : ℝ) ≤ (Y_mid N : ℝ) := by linarith only [this]
    exact_mod_cast this
  filter_upwards [Y_mid_eventually, winLo_le_N_eventually, hev_ym,
    choices_prod_err_le K_S hKS1 hMK] with N hY hwin hY20 hcerr
  obtain ⟨h5Y, hYZ, hcerr_body⟩ := hcerr
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  intro bpS
  set bpY := chenBrunPart23 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
  set bpB := chenBrunPart23 K_S hKS1 hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  have hN2 : 2 ≤ N := hY.1
  have hind_nn : ∀ n, 0 ≤ ind_lt 5 (Y_mid N) n := fun n => by dsimp [ind_lt]; split_ifs <;> norm_num
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  have hdiff_nn : ∀ a, 0 ≤ (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
      else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) := fun a => by
    cases swap02 <;> simp
    · exact mul_nonneg (hind_nn _) (brunU_part_sub_ind_lt_le bpS (a + 2)).1
    · exact mul_nonneg (brunU_part_sub_ind_lt_le bpS a).1 (hind_nn _)
  have hbox_K :
      boxConv N
        (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
          (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
           else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2))))
        h m ≤
      K * ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
         else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) *
        pairModel N c₂ (m - a) else 0) := by
    dsimp [boxConv, boxConvOn]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · simp only [if_pos hcond]
      have hf_nn : 0 ≤ (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
           else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) :=
        mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))) (hdiff_nn a)
      have hb := (hh (m - a) hcond.2).2
      calc ((if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
             else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2)))) * h (m - a)
          ≤ ((if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
             else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2)))) *
              (K * pairModel N c₂ (m - a)) := mul_le_mul_of_nonneg_left hb hf_nn
        _ = K * ((if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
             else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) *
              pairModel N c₂ (m - a)) := by ring
    · simp only [if_neg hcond, mul_zero, le_rfl]
  have hsum_W :
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
         else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) *
        pairModel N c₂ (m - a) else 0) ≤
      ∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (if swap02 then
            (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) *
              ind_lt 5 (Y_mid N) (a + 2)
           else
            ind_lt 5 (Y_mid N) a *
              (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
              (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · simp only [if_pos hcond]
      have hsub := brunU_part_sub_ind_lt_le bpS (if swap02 then a else a + 2)
      have hpair_nn : 0 ≤ pairModel N c₂ (m - a) := by
        dsimp [pairModel]; split_ifs
        · refine mul_nonneg (mul_nonneg (by norm_num) ?_) ?_ <;> (dsimp [cramer5]; split_ifs <;> simp [hm_nn])
        · norm_num
      have hpre : 0 ≤ (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) :=
        mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
      cases swap02
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsub ⊢
        have hpull :
            ∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
              (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
              (ind_lt 5 (Y_mid N) a *
                (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
                (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
              pairModel N c₂ (m - a) =
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (ind_lt 5 (Y_mid N) a *
              ∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
                (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
                (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun W _ => by ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsub.2 (hind_nn a)) hpre) hpair_nn
      · simp only [↓reduceIte] at hsub ⊢
        have hpull :
            ∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
              (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
              ((∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
                (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a then (1 : ℝ) else 0)) *
                ind_lt 5 (Y_mid N) (a + 2)) *
              pairModel N c₂ (m - a) =
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            ((∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
                (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
                (∏ i ∈ Finset.univ \ W, ∏ p ∈ bpS.P i, (1 - if p ∣ a then (1 : ℝ) else 0))) *
              ind_lt 5 (Y_mid N) (a + 2)) *
            pairModel N c₂ (m - a) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        rw [hpull]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsub.2 (hind_nn (a + 2))) hpre) hpair_nn
    · simp [hcond]
  have hW_bd := Finset.sum_le_sum fun W (_ : W ∈ (Finset.univ : Finset bpS.ι).powerset.filter Finset.Nonempty) =>
    boxConv_brun_elem_W_le K_S hKS hKS1 hMK N hN2 hwin h5Y hY20 hYZ m c₁ c₂ hm W swap02
  rw [Finset.sum_add_distrib] at hW_bd
  have hsum_x : ∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty, ∏ i ∈ W, bpS_x bpS i ≤
      (47 / 10 ^ 16 : ℝ) * Real.exp (47 / 10 ^ 16) := by
    have hx_sum := bpS_x_sum_le K_S hKS1 hMK (Y_mid N) h5Y
    dsimp only at hx_sum
    have hsp := (sum_nonempty_powerset_prod_le (bpS_x bpS) (bpS_x_nonneg bpS) (hx_sum.trans (by norm_num))).1
    exact hsp.trans (mul_le_mul hx_sum (Real.exp_le_exp.mpr hx_sum) (by positivity) (by positivity))
  have hexp16 : Real.exp (47 / 10 ^ 16 : ℝ) ≤ 10001 / 10000 := by
    have h1 : (1 - (47 / 10 ^ 16 : ℝ))⁻¹ ≤ 10001 / 10000 := by norm_num
    rw [← inv_inv (Real.exp (47 / 10 ^ 16 : ℝ)), ← Real.exp_neg]
    exact (inv_anti₀ (by linarith only [Real.add_one_le_exp (-(47 / 10 ^ 16 : ℝ))])
      (by linarith only [Real.add_one_le_exp (-(47 / 10 ^ 16 : ℝ))])).trans h1
  have hCRT_tot :
      ∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
        (∏ i ∈ W, bpS_x bpS i) * (2 * (N : ℝ)) * singSeries5 m ≤
      (95 / 10 ^ 16 : ℝ) * (N : ℝ) * singSeries5 m := by
    have hss_nn : 0 ≤ (2 * (N : ℝ)) * singSeries5 m :=
      mul_nonneg (by positivity) (le_trans zero_le_one (one_le_singSeries5 m))
    have heq : ∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
          (∏ i ∈ W, bpS_x bpS i) * (2 * (N : ℝ)) * singSeries5 m =
        (∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty, ∏ i ∈ W, bpS_x bpS i) *
          ((2 * (N : ℝ)) * singSeries5 m) := by
      simp only [mul_assoc, ← Finset.sum_mul]
    rw [heq]
    have h47 : ((47 / 10 ^ 16 : ℝ) * (10001 / 10000)) * 2 ≤ 95 / 10 ^ 16 := by norm_num
    calc _ ≤ ((47 / 10 ^ 16 : ℝ) * (10001 / 10000)) * ((2 * (N : ℝ)) * singSeries5 m) :=
          mul_le_mul_of_nonneg_right (hsum_x.trans (mul_le_mul_of_nonneg_left hexp16 (by positivity))) hss_nn
      _ ≤ (95 / 10 ^ 16 : ℝ) * (N : ℝ) * singSeries5 m := by
          have hnn : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_singSeries5 m))
          have hmul := mul_le_mul_of_nonneg_right h47 hnn
          exact hmul.trans_eq' (by ring) |>.trans (by ring_nf; exact le_rfl)
  have hErr_tot :
      ∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
        ((W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) ≤
      (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := by
    rw [← Finset.sum_mul]
    have hcard_le : (∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
        ((W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ)) ≤
        ((Fintype.card bpS.ι : ℝ) + 1) *
          ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) := by
      have hnat : ((∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
          (W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℕ) : ℝ) ≤
          ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) := by
        exact_mod_cast sum_pi_powersetCard_card_le bpS _
      push_cast at hnat
      have h1 : (1 : ℝ) ≤ (Fintype.card bpS.ι : ℝ) + 1 := by linarith only [show (0 : ℝ) ≤ Fintype.card bpS.ι from Nat.cast_nonneg _]
      calc _ ≤ 1 * ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) := by linarith only [hnat]
        _ ≤ ((Fintype.card bpS.ι : ℝ) + 1) *
              ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have hmul :
        (∑ W ∈ (Finset.univ : Finset bpS.ι).powerset with W.Nonempty,
          ((W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ)) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) ≤
        ((Fintype.card bpS.ι : ℝ) + 1) *
          ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hcard_le
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (pow_nonneg (Nat.cast_nonneg _) 2)))
    have hc := hcerr_body
    dsimp only at hc
    have hN_nn : (0 : ℝ) ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := by positivity
    calc _ ≤ _ := hmul
      _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := (le_of_eq (by ring)).trans hc
      _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := le_mul_of_one_le_right hN_nn (one_le_singSeries5 m)
  have htot :
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (if swap02 then (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2)
         else ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2))) *
        pairModel N c₂ (m - a) else 0) ≤
      (1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m := by
    calc _ ≤ _ := hsum_W
      _ ≤ _ := hW_bd
      _ ≤ (95 / 10 ^ 16 : ℝ) * (N : ℝ) * singSeries5 m + (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := add_le_add
            hCRT_tot hErr_tot
      _ ≤ (1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m := by
          have hnn : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_singSeries5 m))
          nlinarith only [hnn]
  have hK1 : K ≤ K + 1 := by linarith only
  have hres := mul_le_mul_of_nonneg_left htot hK
  have hres2 := hbox_K.trans hres
  have hns_nn : 0 ≤ (1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_trans zero_le_one (one_le_singSeries5 m))
  calc _ ≤ K * ((1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m) := hres2
    _ ≤ (K + 1) * ((1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_right hK1 hns_nn
    _ = (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by ring

private lemma boxConv_brunU_sub_ind_lt_le
    (K_S : ℕ) (hKS : 30000 ≤ K_S) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4) :
    ∀ᶠ N in Filter.atTop,
      ∃ (h5Y : 5 ≤ Y_mid N),
        ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
          ∀ (h : ℕ → ℝ),
            (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
            ∀ m ∈ Finset.Ioc N (2 * N),
              let bpS := chenBrunPart29 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
              boxConv N
                (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                  (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                  ind_lt 5 (Y_mid N) a * (brunU_part bpS (a + 2) - ind_lt 5 (Y_mid N) (a + 2)))
                h m ≤ (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  filter_upwards [boxConv_brunU_sub_ind_lt_gen K_S hKS hKS1 hMK false] with N hN
  rcases hN with ⟨h5Y, hbody⟩
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  simpa only [Bool.false_eq_true, ↓reduceIte, mul_assoc] using hbody c₁ c₂ hK h hh m hm

private lemma boxConv_brunU_sub_ind_lt_swap_le
    (K_S : ℕ) (hKS : 30000 ≤ K_S) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4) :
    ∀ᶠ N in Filter.atTop,
      ∃ (h5Y : 5 ≤ Y_mid N),
        ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
          ∀ (h : ℕ → ℝ),
            (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
            ∀ m ∈ Finset.Ioc N (2 * N),
              let bpS := chenBrunPart29 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
              boxConv N
                (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                  (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                  (brunU_part bpS a - ind_lt 5 (Y_mid N) a) * ind_lt 5 (Y_mid N) (a + 2))
                h m ≤ (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  filter_upwards [boxConv_brunU_sub_ind_lt_gen K_S hKS hKS1 hMK true] with N hN
  rcases hN with ⟨h5Y, hbody⟩
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  simpa only [↓reduceIte, mul_assoc] using hbody c₁ c₂ hK h hh m hm

private lemma boxConv_ind_lt_sub_brunL_le
    (K_S : ℕ) (hKS : 30000 ≤ K_S) (hKS1 : 10000 ≤ K_S)
    (hMK : ∀ a b : ℕ, K_S ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 4) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4) :
    ∀ᶠ N in Filter.atTop,
      ∃ (h5Y : 5 ≤ Y_mid N),
        ∀ (c₁ c₂ : ℕ) {K : ℝ}, 0 ≤ K →
          ∀ (h : ℕ → ℝ),
            (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
            ∀ m ∈ Finset.Ioc N (2 * N),
              let bpS := chenBrunPart29 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
              boxConv N
                (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
                  (3 * (modelNorm5 (Y_mid N)) ^ 2) *
                  ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2)))
                h m ≤ (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  have hev_ym : ∀ᶠ N : ℕ in Filter.atTop, 20000 ≤ Y_mid N := by
    have ht : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
          (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop))
    filter_upwards [Y_mid_eventually, ht.eventually (Filter.eventually_ge_atTop (20001 : ℝ))] with N hY hbig
    have : (20001 : ℝ) ≤ (Y_mid N : ℝ) + 1 := hbig.trans hY.2.2.2.2.2.1
    have : (20000 : ℝ) ≤ (Y_mid N : ℝ) := by linarith only [this]
    exact_mod_cast this
  filter_upwards [Y_mid_eventually, winLo_le_N_eventually, hev_ym,
    choices_prod_err_le K_S hKS1 hMK] with N hY hwin hY20 hcerr
  obtain ⟨h5Y, hYZ, hcerr_body⟩ := hcerr
  refine ⟨h5Y, fun c₁ c₂ K hK h hh m hm => ?_⟩
  intro bpS
  set bpY := chenBrunPart23 K_S hKS1 hMK 5 (Y_mid N) le_rfl h5Y
  set bpB := chenBrunPart23 K_S hKS1 hMK (Y_mid N) (Z_cram N + 1) h5Y hYZ
  have hm_nn : ∀ M : ℕ, 0 ≤ modelNorm5 M := fun M =>
    inv_nonneg.mpr (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
      exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega : 1 ≤ p))))
  have hN2 : 2 ≤ N := hY.1
  have hind_nn : ∀ n, 0 ≤ ind_lt 5 (Y_mid N) n := fun n => by dsimp [ind_lt]; split_ifs <;> norm_num
  have hbox_K :
      boxConv N
        (fun a => (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) *
          (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2)))
        h m ≤
      K * ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2))) *
        pairModel N c₂ (m - a) else 0) := by
    dsimp [boxConv, boxConvOn]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · simp only [if_pos hcond]
      have hf_nn : 0 ≤ (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by norm_num) (sq_nonneg _)))
          (hind_nn a)) (ind_lt_sub_brunL_part_le bpS (a + 2)).1
      have hb := (hh (m - a) hcond.2).2
      calc ((if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2))) * h (m - a)
          ≤ ((if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2))) *
              (K * pairModel N c₂ (m - a)) := mul_le_mul_of_nonneg_left hb hf_nn
        _ = K * ((if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2))) *
              pairModel N c₂ (m - a)) := by ring
    · simp only [if_neg hcond, mul_zero, le_rfl]
  have hsum_jV :
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2))) *
        pairModel N c₂ (m - a) else 0) ≤
      ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (ind_lt 5 (Y_mid N) a *
            (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
            (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) := by
    have hsw :
        ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
          ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (ind_lt 5 (Y_mid N) a *
              (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
              (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a) else 0) =
        ∑ a ∈ winI N, ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
          (if a < m ∧ m - a ∈ winI N then
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (ind_lt 5 (Y_mid N) a *
              (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
              (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hcond : a < m ∧ m - a ∈ winI N
    · rw [if_pos hcond]
      simp only [if_pos hcond]
      have hsub := ind_lt_sub_brunL_part_le bpS (a + 2)
      have hpair_nn : 0 ≤ pairModel N c₂ (m - a) := by
        dsimp [pairModel]; split_ifs
        · refine mul_nonneg (mul_nonneg (by norm_num) ?_) ?_ <;> (dsimp [cramer5]; split_ifs <;> simp [hm_nn])
        · norm_num
      have hpre : 0 ≤ (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) :=
        mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
      have hpull :
          ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
            (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
            (ind_lt 5 (Y_mid N) a *
              (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
              (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
            pairModel N c₂ (m - a) =
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (ind_lt 5 (Y_mid N) a *
            ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
              (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
              (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun V _ => by ring
      rw [hpull]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsub.2 (hind_nn a)) hpre) hpair_nn
    · simp [hcond]
  have hjV_bd :
      ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
        ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
          (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
          (ind_lt 5 (Y_mid N) a *
            (∏ i ∈ insert j V, ErdosStraus.RoughEstimates.elementary (bpS.P i) (fun q => if q ∣ a + 2 then (1 : ℝ) else 0) (2 * bpS.r i + 1)) *
            (∏ i ∈ Finset.univ \ insert j V, ∏ p ∈ bpS.P i, (1 - if p ∣ a + 2 then (1 : ℝ) else 0))) *
          pairModel N c₂ (m - a) else 0) ≤
      ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
        ((∏ i ∈ insert j V, bpS_x bpS i) * (2 * (N : ℝ)) * singSeries5 m +
        (((insert j V).pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2))) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun V _ => ?_
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      boxConv_brun_elem_W_le K_S hKS hKS1 hMK N hN2 hwin h5Y hY20 hYZ m c₁ c₂ hm (insert j V) false
  simp only [Finset.sum_add_distrib] at hjV_bd
  have hsum_x :
      ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
        ∏ i ∈ insert j V, bpS_x bpS i ≤
      (47 / 10 ^ 16 : ℝ) * Real.exp (47 / 10 ^ 16) := by
    have hx_sum := bpS_x_sum_le K_S hKS1 hMK (Y_mid N) h5Y
    dsimp only at hx_sum
    have hsp := (sum_nonempty_powerset_prod_le (bpS_x bpS) (bpS_x_nonneg bpS) (hx_sum.trans (by norm_num))).2
    exact hsp.trans (mul_le_mul hx_sum (Real.exp_le_exp.mpr hx_sum) (by positivity) (by positivity))
  have hexp16 : Real.exp (47 / 10 ^ 16 : ℝ) ≤ 10001 / 10000 := by
    have h1 : (1 - (47 / 10 ^ 16 : ℝ))⁻¹ ≤ 10001 / 10000 := by norm_num
    rw [← inv_inv (Real.exp (47 / 10 ^ 16 : ℝ)), ← Real.exp_neg]
    exact (inv_anti₀ (by linarith only [Real.add_one_le_exp (-(47 / 10 ^ 16 : ℝ))])
      (by linarith only [Real.add_one_le_exp (-(47 / 10 ^ 16 : ℝ))])).trans h1
  have hCRT_tot :
      ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
        (∏ i ∈ insert j V, bpS_x bpS i) * (2 * (N : ℝ)) * singSeries5 m ≤
      (95 / 10 ^ 16 : ℝ) * (N : ℝ) * singSeries5 m := by
    have hss_nn : 0 ≤ (2 * (N : ℝ)) * singSeries5 m :=
      mul_nonneg (by positivity) (le_trans zero_le_one (one_le_singSeries5 m))
    have heq :
        ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
          (∏ i ∈ insert j V, bpS_x bpS i) * (2 * (N : ℝ)) * singSeries5 m =
        (∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
          ∏ i ∈ insert j V, bpS_x bpS i) * ((2 * (N : ℝ)) * singSeries5 m) := by
      simp only [mul_assoc, ← Finset.sum_mul]
    rw [heq]
    have h47 : ((47 / 10 ^ 16 : ℝ) * (10001 / 10000)) * 2 ≤ 95 / 10 ^ 16 := by norm_num
    calc _ ≤ ((47 / 10 ^ 16 : ℝ) * (10001 / 10000)) * ((2 * (N : ℝ)) * singSeries5 m) :=
          mul_le_mul_of_nonneg_right (hsum_x.trans (mul_le_mul_of_nonneg_left hexp16 (by positivity))) hss_nn
      _ ≤ (95 / 10 ^ 16 : ℝ) * (N : ℝ) * singSeries5 m := by
          have hnn : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_singSeries5 m))
          have hmul := mul_le_mul_of_nonneg_right h47 hnn
          exact hmul.trans_eq' (by ring) |>.trans (by ring_nf; exact le_rfl)
  have hErr_tot :
      ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
        (((insert j V).pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) ≤
      (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := by
    simp only [← Finset.sum_mul]
    have hcard_j : ∀ j : bpS.ι,
        ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
          (((insert j V).pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ) ≤
        ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) := by
      intro j
      have himg : ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
          ((insert j V).pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card =
          ∑ W ∈ (((Finset.univ : Finset bpS.ι).erase j).powerset.image (insert j)),
            (W.pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card := by
        rw [Finset.sum_image]
        intro V₁ hV₁ V₂ hV₂ h_eq
        have hj1 : j ∉ V₁ := fun h => (Finset.notMem_erase j Finset.univ) (Finset.mem_powerset.mp hV₁ h)
        have hj2 : j ∉ V₂ := fun h => (Finset.notMem_erase j Finset.univ) (Finset.mem_powerset.mp hV₂ h)
        rw [← Finset.erase_insert hj1, ← Finset.erase_insert hj2, h_eq]
      exact_mod_cast (himg ▸ sum_pi_powersetCard_card_le bpS _)
    have hcard_tot :
        ∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
          (((insert j V).pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ) ≤
        ((Fintype.card bpS.ι : ℝ) + 1) *
          ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) := by
      calc _ ≤ ∑ _j : bpS.ι, ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) :=
            Finset.sum_le_sum fun j _ => hcard_j j
        _ = (Fintype.card bpS.ι : ℝ) *
              ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((Fintype.card bpS.ι : ℝ) + 1) *
              ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only) (Nat.cast_nonneg _)
    have hmul :
        (∑ j : bpS.ι, ∑ V ∈ ((Finset.univ : Finset bpS.ι).erase j).powerset,
          (((insert j V).pi (fun i => (bpS.P i).powersetCard (2 * bpS.r i + 1))).card : ℝ)) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) ≤
        ((Fintype.card bpS.ι : ℝ) + 1) *
          ((ErdosStraus.BrunHooley.choices bpS.P (fun i => 2 * bpS.r i + 1)).card : ℝ) *
          (9 * (modelNorm5 (Y_mid N)) ^ 2 * (modelNorm5 (Z_cram N)) ^ 2 *
            (((ErdosStraus.BrunHooley.choices bpY.P (fun i => 2 * bpY.r i)).card : ℝ) ^ 4 *
              ((ErdosStraus.BrunHooley.choices bpB.P (fun j => 2 * bpB.r j)).card : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hcard_tot
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) (pow_nonneg (Nat.cast_nonneg _) 2)))
    have hc := hcerr_body
    dsimp only at hc
    have hN_nn : (0 : ℝ) ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := by positivity
    calc _ ≤ _ := hmul
      _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) := (le_of_eq (by ring)).trans hc
      _ ≤ (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := le_mul_of_one_le_right hN_nn (one_le_singSeries5 m)
  have htot :
      ∑ a ∈ winI N, (if a < m ∧ m - a ∈ winI N then
        (if a ≡ c₁ [MOD 18] then (1 : ℝ) else 0) * (3 * (modelNorm5 (Y_mid N)) ^ 2) *
        (ind_lt 5 (Y_mid N) a * (ind_lt 5 (Y_mid N) (a + 2) - brunL_part bpS (a + 2))) *
        pairModel N c₂ (m - a) else 0) ≤
      (1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m := by
    calc _ ≤ _ := hsum_jV
      _ ≤ _ := hjV_bd
      _ ≤ (95 / 10 ^ 16 : ℝ) * (N : ℝ) * singSeries5 m + (1 / 10 ^ 20 : ℝ) * (N : ℝ) * singSeries5 m := add_le_add
            hCRT_tot hErr_tot
      _ ≤ (1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m := by
          have hnn : 0 ≤ (N : ℝ) * singSeries5 m := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_singSeries5 m))
          nlinarith only [hnn]
  have hK1 : K ≤ K + 1 := by linarith only
  have hres := mul_le_mul_of_nonneg_left htot hK
  have hres2 := hbox_K.trans hres
  have hns_nn : 0 ≤ (1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_trans zero_le_one (one_le_singSeries5 m))
  calc _ ≤ K * ((1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m) := hres2
    _ ≤ (K + 1) * ((1 / 10 ^ 14 : ℝ) * (N : ℝ) * singSeries5 m) := mul_le_mul_of_nonneg_right hK1 hns_nn
    _ = (1 / 10 ^ 14 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by ring

private lemma boxConv_single_prime_Ymid_diff_le :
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

end Step3B

end CompactCramer
