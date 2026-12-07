import Mathlib
import Statements
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Cuts.Taske501a766669a89fff4ee44e7
import Conjectures.Cuts.Task1a7e94ca94d6edbbbfe77fd8

/-!
# Almost-all Chen pairs in all even residue classes

This proof establishes the power-saving exceptional set bound `X^(1 - 1/10000)`
for Goldbach-type representations `n = p + q` where both `p` and `q` are primes
greater than `3` with `9 ∤ p + 2` and `((p + 2)/s(p))` having at most `2` prime
factors with multiplicity (and similarly for `q`).

Architecture and credits:
- Unconditional GRH for Dirichlet L-functions via `Main` (`grh_show_term` by lsernau)
  and its progression error `Conjectures.Goldbach.GrhProgressionError`.
- Linear sieve density bounds and Mertens / triple switching numerics via
  `Conjectures.Goldbach.RoughFifthMass` and `Conjectures.Cuts.Taske724d7d203de1af512de02c5`
  (adapting subfish-zhou/goldbach-lean and OAI/LargePrimeGaps).
- Brun geometric-block sieve via `Conjectures.Goldbach.FareyInitialSieveLower` (`FareyBrun`).
- Analytic large sieve via `Conjectures.Goldbach.AnalyticLargeSieve`.
- Residue mod 18 characterization via `Conjectures.Cuts.Taske501a766669a89fff4ee44e7`
  and small-range bound via `Conjectures.Cuts.Task1a7e94ca94d6edbbbfe77fd8`.
-/

namespace Task73ba2e7b574_proof

open scoped BigOperators Classical
open Finset Filter

section Section1Arithmetic

def chenStar (p : ℕ) : Prop :=
  3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p + 2 ∧
    ((p + 2) / if 3 ∣ p + 2 then 3 else 1).primeFactorsList.length ≤ 2

def R18 : Finset ℕ := {1, 5, 11, 13, 17}

def sOf (c : ℕ) : ℕ := if c % 3 = 1 then 3 else 1

lemma sOf_pos (c : ℕ) : 0 < sOf c := by
  unfold sOf; split_ifs <;> omega

lemma sOf_eq_one_or_three (c : ℕ) : sOf c = 1 ∨ sOf c = 3 := by
  unfold sOf; split_ifs <;> simp

lemma mem_R18_coprime_18 {c : ℕ} (hc : c ∈ R18) : Nat.Coprime c 18 := by
  fin_cases hc <;> decide

lemma mem_R18_strip {c p : ℕ} (hc : c ∈ R18) (hmod : Nat.ModEq 18 p c) :
    ¬ 9 ∣ p + 2 ∧ (if 3 ∣ p + 2 then 3 else 1) = sOf c ∧
      Nat.Coprime ((p + 2) / sOf c) 6 := by
  have h18 : p % 18 = c := by
    have hlt : c < 18 := by fin_cases hc <;> omega
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hmod
  have hp9 : ¬ 9 ∣ p + 2 := by
    intro hd
    have hm : (p + 2) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    fin_cases hc <;> omega
  have h3eq : (if 3 ∣ p + 2 then 3 else 1) = sOf c := by
    unfold sOf
    have h3 : (3 ∣ p + 2) ↔ c % 3 = 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    by_cases hc3 : c % 3 = 1
    · simp [h3.mpr hc3, hc3]
    · simp [mt h3.mp hc3, hc3]
  have hs_dvd : sOf c ∣ p + 2 := by
    unfold sOf
    by_cases hc3 : c % 3 = 1
    · simp only [hc3, ↓reduceIte]; omega
    · simp only [hc3, ↓reduceIte]; exact one_dvd _
  have hcop6 : Nat.Coprime ((p + 2) / sOf c) 6 := by
    have h2 : ¬ 2 ∣ ((p + 2) / sOf c) := by
      intro hd
      have hd2 : 2 ∣ p + 2 := hd.trans (Nat.div_dvd_of_dvd hs_dvd)
      have hm2 : (p + 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
      fin_cases hc <;> omega
    have hnot3 : ¬ 3 ∣ ((p + 2) / sOf c) := by
      intro hd
      rcases sOf_eq_one_or_three c with hs1 | hs3
      · rw [hs1, Nat.div_one] at hd
        have hc3 : c % 3 = 1 := by
          have : (p + 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
          omega
        unfold sOf at hs1
        simp [hc3] at hs1
      · rw [hs3] at hd
        have hd3 : 3 ∣ p + 2 := by
          unfold sOf at hs3
          by_cases hc3 : c % 3 = 1
          · omega
          · simp [hc3] at hs3
        have h9 : 9 ∣ p + 2 := by
          have := (Nat.dvd_div_iff_mul_dvd hd3).mp hd
          simpa [show (3 : ℕ) * 3 = 9 by norm_num] using this
        exact hp9 h9
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let g := Nat.gcd ((p + 2) / sOf c) 6
    have hgt : 1 < g :=
      Nat.lt_of_le_of_ne (Nat.gcd_pos_of_pos_right _ (by decide)) (Ne.symm hne)
    have hmin : g.minFac.Prime := g.minFac_prime hgt.ne'
    have hdvd_gcd : g.minFac ∣ g := Nat.minFac_dvd g
    have hdvd_a : g.minFac ∣ (p + 2) / sOf c := hdvd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hdvd_6 : g.minFac ∣ 6 := hdvd_gcd.trans (Nat.gcd_dvd_right _ _)
    have hle : g.minFac ≤ 6 := Nat.le_of_dvd (by decide) hdvd_6
    have hge2 : 2 ≤ g.minFac := hmin.two_le
    rcases (by omega : g.minFac = 2 ∨ g.minFac = 3 ∨ g.minFac = 4 ∨
        g.minFac = 5 ∨ g.minFac = 6) with h2v | h3v | h4v | h5v | h6v
    · exact h2 (h2v ▸ hdvd_a)
    · exact hnot3 (h3v ▸ hdvd_a)
    · exact absurd (h4v ▸ hmin) (by decide)
    · rw [h5v] at hdvd_6; norm_num at hdvd_6
    · exact absurd (h6v ▸ hmin) (by decide)
  exact ⟨hp9, h3eq, hcop6⟩

lemma dvd_stripped_iff {c p d : ℕ} (hc : c ∈ R18) (hmod : Nat.ModEq 18 p c)
    (hd6 : Nat.Coprime d 6) :
    d ∣ (p + 2) / sOf c ↔ d ∣ p + 2 := by
  have h18 : p % 18 = c := by
    have hlt : c < 18 := by fin_cases hc <;> omega
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hmod
  have hs_dvd : sOf c ∣ p + 2 := by
    unfold sOf
    by_cases hc3 : c % 3 = 1
    · simp only [hc3, ↓reduceIte]; omega
    · simp only [hc3, ↓reduceIte]; exact one_dvd _
  have hds : Nat.Coprime d (sOf c) := by
    rcases sOf_eq_one_or_three c with hs1 | hs3
    · rw [hs1]; exact Nat.coprime_one_right d
    · rw [hs3]; exact hd6.coprime_dvd_right (by decide : 3 ∣ 6)
  constructor
  · intro h
    exact h.trans (Nat.div_dvd_of_dvd hs_dvd)
  · intro h
    exact Nat.dvd_div_of_mul_dvd (hds.symm.mul_dvd_of_dvd_of_dvd hs_dvd h)

lemma crt_mod18_dvd {c d : ℕ} (hc : c ∈ R18) (hd6 : Nat.Coprime d 6) :
    ∃ a : ℕ, Nat.Coprime a (18 * d) ∧
      ∀ n : ℕ, (Nat.ModEq 18 n c ∧ d ∣ n + 2) ↔ Nat.ModEq (18 * d) n a := by
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, Nat.coprime_zero_left] at hd6
    omega
  have hd18 : Nat.Coprime 18 d := by
    have h18 : (18 : ℕ) = 2 * 3 * 3 := by norm_num
    rw [h18]
    exact ((hd6.symm.coprime_dvd_left (by decide : 2 ∣ 6)).mul_left
      (hd6.symm.coprime_dvd_left (by decide : 3 ∣ 6))).mul_left
      (hd6.symm.coprime_dvd_left (by decide : 3 ∣ 6))
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨c, by simpa using mem_R18_coprime_18 hc, fun n => ?_⟩
    simp [mul_one]
  · have hd5 : 5 ≤ d := by
      have h2 : ¬ 2 ∣ d := fun h => by
        have := Nat.dvd_gcd h (by decide : 2 ∣ 6)
        rw [hd6.gcd_eq_one] at this; omega
      have h3 : ¬ 3 ∣ d := fun h => by
        have := Nat.dvd_gcd h (by decide : 3 ∣ 6)
        rw [hd6.gcd_eq_one] at this; omega
      omega
    let b := d - 2
    obtain ⟨a, ha18, had⟩ := Nat.chineseRemainder hd18 c b
    have hcop18 : Nat.Coprime a 18 := by
      rw [Nat.ModEq] at ha18
      have hlt : c < 18 := by fin_cases hc <;> omega
      rw [Nat.mod_eq_of_lt hlt] at ha18
      rw [Nat.coprime_iff_gcd_eq_one]
      let g := Nat.gcd a 18
      have hga : g ∣ a := Nat.gcd_dvd_left a 18
      have hg18 : g ∣ 18 := Nat.gcd_dvd_right a 18
      have hdeq : a = 18 * (a / 18) + c := by rw [← ha18, Nat.div_add_mod]
      have hgc : g ∣ c := (Nat.dvd_add_right (hg18.mul_right _)).mp (hdeq ▸ hga)
      have hdiv := Nat.dvd_gcd hgc hg18
      rw [(mem_R18_coprime_18 hc).gcd_eq_one] at hdiv
      exact Nat.eq_one_of_dvd_one hdiv
    have hcopd : Nat.Coprime a d := by
      rw [Nat.ModEq] at had
      rw [Nat.mod_eq_of_lt (by omega : b < d)] at had
      have h2 : Nat.Coprime 2 d := hd6.symm.coprime_dvd_left (by decide : 2 ∣ 6)
      rw [Nat.coprime_iff_gcd_eq_one]
      let g := Nat.gcd a d
      have hga : g ∣ a := Nat.gcd_dvd_left a d
      have hgd : g ∣ d := Nat.gcd_dvd_right a d
      have hdeq : a = d * (a / d) + b := by rw [← had, Nat.div_add_mod]
      have hgb : g ∣ b := (Nat.dvd_add_right (hgd.mul_right _)).mp (hdeq ▸ hga)
      have hg2 : g ∣ 2 := by
        simpa [b, show d - (d - 2) = 2 by omega] using Nat.dvd_sub hgd hgb
      have hdiv := Nat.dvd_gcd hg2 hgd
      rw [h2.gcd_eq_one] at hdiv
      exact Nat.eq_one_of_dvd_one hdiv
    refine ⟨a, hcop18.mul_right hcopd, fun n => ?_⟩
    have hdvd_iff : d ∣ n + 2 ↔ Nat.ModEq d n b := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : b < d)]
      constructor
      · intro ⟨k, hk⟩
        have hkpos : 1 ≤ k := by
          by_contra h0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk
          omega
        have hmul : d * k = d * (k - 1) + d := by
          calc d * k = d * ((k - 1) + 1) := by rw [Nat.sub_add_cancel hkpos]
            _ = d * (k - 1) + d := by rw [mul_add, mul_one]
        have : n = d * (k - 1) + b := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : b < d)]
      · intro hm
        have h1 : n = d * (n / d) + b := by rw [← hm, Nat.div_add_mod]
        refine ⟨n / d + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
    rw [hdvd_iff]
    constructor
    · intro ⟨h1, h2⟩
      exact (Nat.modEq_and_modEq_iff_modEq_mul hd18).mp
        ⟨h1.trans ha18.symm, h2.trans had.symm⟩
    · intro h
      have hpair := (Nat.modEq_and_modEq_iff_modEq_mul hd18).mpr h
      exact ⟨hpair.1.trans ha18, hpair.2.trans had⟩

lemma even_split_mod18 {n : ℕ} (hn : Even n) :
    ∃ c₁ ∈ R18, ∃ c₂ ∈ R18, Nat.ModEq 18 n (c₁ + c₂) := by
  obtain ⟨k, hk⟩ := hn
  have hlt : n % 18 < 18 := Nat.mod_lt n (by decide)
  have he : (n % 18) % 2 = 0 := by omega
  rcases (by omega : n % 18 = 0 ∨ n % 18 = 2 ∨ n % 18 = 4 ∨ n % 18 = 6 ∨
      n % 18 = 8 ∨ n % 18 = 10 ∨ n % 18 = 12 ∨ n % 18 = 14 ∨ n % 18 = 16) with
    h | h | h | h | h | h | h | h | h
  · exact ⟨1, by decide, 17, by decide, by rw [Nat.ModEq, h]⟩
  · exact ⟨1, by decide, 1, by decide, by rw [Nat.ModEq, h]⟩
  · exact ⟨5, by decide, 17, by decide, by rw [Nat.ModEq, h]⟩
  · exact ⟨1, by decide, 5, by decide, by rw [Nat.ModEq, h]⟩
  · exact ⟨13, by decide, 13, by decide, by rw [Nat.ModEq, h]⟩
  · exact ⟨5, by decide, 5, by decide, by rw [Nat.ModEq, h]⟩
  · exact ⟨1, by decide, 11, by decide, by rw [Nat.ModEq, h]⟩
  · exact ⟨1, by decide, 13, by decide, by rw [Nat.ModEq, h]⟩
  · exact ⟨5, by decide, 11, by decide, by rw [Nat.ModEq, h]⟩

lemma dyadic_rec_aux {δ Ctot r K : ℝ} {N₀ : ℕ} {E : ℕ → ℕ}
    (h1δ : 0 < 1 - δ) (hr : r = (1 / 2 : ℝ) ^ (1 - δ))
    (hN0 : 4 ≤ N₀) (hK : 0 < K) (h2CK : 2 * Ctot ≤ (1 - r) * K)
    (hEsmall : ∀ M : ℕ, M ≤ 2 * N₀ → (E M : ℝ) ≤ K) (hE0 : E 0 = 0)
    (hEstep : ∀ M : ℕ, 2 * N₀ < M →
      (E M : ℝ) ≤ (E (M / 2) : ℝ) + 2 * Ctot * (M : ℝ) ^ (1 - δ)) :
    ∀ M : ℕ, (E M : ℝ) ≤ K * (M : ℝ) ^ (1 - δ) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hsmall : M ≤ 2 * N₀
    · by_cases hM0 : M = 0
      · subst hM0; rw [hE0]; simp only [Nat.cast_zero]
        exact mul_nonneg hK.le (Real.rpow_nonneg (le_refl 0) _)
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      exact (hEsmall M hsmall).trans
        (le_mul_of_one_le_right hK.le (Real.one_le_rpow hM1 h1δ.le))
    · have hMN₀ : 2 * N₀ < M := by omega
      let N := M / 2
      have hNM : N < M := Nat.div_lt_self (by omega) (by decide)
      have hEN : (E N : ℝ) ≤ K * (N : ℝ) ^ (1 - δ) := ih N hNM
      have hNle_halfM : (N : ℝ) ≤ (1 / 2 : ℝ) * (M : ℝ) := by
        have h2N : (2 * N : ℕ) ≤ M := Nat.mul_div_le M 2
        have : (2 : ℝ) * (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2N
        linarith
      have hNrpow : (N : ℝ) ^ (1 - δ) ≤ r * (M : ℝ) ^ (1 - δ) := by
        calc (N : ℝ) ^ (1 - δ)
            ≤ ((1 / 2 : ℝ) * (M : ℝ)) ^ (1 - δ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hNle_halfM h1δ.le
          _ = r * (M : ℝ) ^ (1 - δ) := by
              rw [hr]; exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      have hstepK : r * K + 2 * Ctot ≤ K := by linarith
      calc (E M : ℝ)
          ≤ (E N : ℝ) + 2 * Ctot * (M : ℝ) ^ (1 - δ) := hEstep M hMN₀
        _ ≤ K * (N : ℝ) ^ (1 - δ) + 2 * Ctot * (M : ℝ) ^ (1 - δ) := add_le_add
              hEN le_rfl
        _ ≤ K * (r * (M : ℝ) ^ (1 - δ)) + 2 * Ctot * (M : ℝ) ^ (1 - δ) := add_le_add
              (mul_le_mul_of_nonneg_left hNrpow hK.le) le_rfl
        _ = (r * K + 2 * Ctot) * (M : ℝ) ^ (1 - δ) := by ring
        _ ≤ K * (M : ℝ) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right hstepK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem dyadic_exception_reduction {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hblock : ∀ c₁ ∈ R18, ∀ c₂ ∈ R18,
      ∃ (C₁ : ℝ) (N₀ : ℕ), 0 < C₁ ∧ ∀ N : ℕ, N₀ ≤ N →
        (((Ioc N (2 * N)).filter (fun n => Nat.ModEq 18 n (c₁ + c₂) ∧
          ¬ ∃ p ∈ range (n + 1), chenStar p ∧ chenStar (n - p))).card : ℝ) ≤
          C₁ * (N : ℝ) ^ (1 - δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Icc 4 (X / 2)).filter (fun n => Even n ∧
        ¬ ∃ p ∈ range (n + 1), chenStar p ∧ chenStar (n - p))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  classical
  have hwrap : ∀ p : ℕ × ℕ, ∃ (C₁ : ℝ) (N₀ : ℕ), 0 < C₁ ∧
      (p.1 ∈ R18 → p.2 ∈ R18 → ∀ N : ℕ, N₀ ≤ N →
        (((Ioc N (2 * N)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
          ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card : ℝ) ≤
          C₁ * (N : ℝ) ^ (1 - δ)) := fun p =>
    if hp : p.1 ∈ R18 ∧ p.2 ∈ R18 then
      let ⟨C₁, N₀, hC, hB⟩ := hblock p.1 hp.1 p.2 hp.2
      ⟨C₁, N₀, hC, fun _ _ => hB⟩
    else ⟨1, 0, one_pos, fun h1 h2 => False.elim (hp ⟨h1, h2⟩)⟩
  choose Cfun Nfun hCpos hNbound using hwrap
  let N₀ := max 4 ((R18 ×ˢ R18).sup Nfun)
  let Ctot := ∑ p ∈ R18 ×ˢ R18, Cfun p
  let r : ℝ := (1 / 2 : ℝ) ^ (1 - δ)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) h1δ
  let K : ℝ := Ctot * 2 / (1 - r) + 2 * (N₀ : ℝ)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr
  have hCtot_nn : 0 ≤ Ctot := sum_nonneg fun p _ => (hCpos p).le
  have hK : 0 < K := by
    have : 0 ≤ Ctot * 2 / (1 - r) := by positivity
    have hN4 : (4 : ℝ) ≤ N₀ := by exact_mod_cast le_max_left 4 _
    dsimp only [K]; linarith
  have h2CK : 2 * Ctot ≤ (1 - r) * K := by
    have hNnn : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    dsimp only [K]
    rw [mul_add, mul_div_cancel₀ _ h1mr.ne']
    linarith [mul_nonneg h1mr.le hNnn]
  refine ⟨K, hK, fun X _ => ?_⟩
  let E : ℕ → ℕ := fun M =>
    ((Icc 4 M).filter (fun n => Even n ∧
      ¬ ∃ p ∈ range (n + 1), chenStar p ∧ chenStar (n - p))).card
  have hEsmall : ∀ M : ℕ, M ≤ 2 * N₀ → (E M : ℝ) ≤ K := by
    intro M hM
    have hle : E M ≤ M := by
      apply (card_le_card (filter_subset _ _)).trans
      simp only [Nat.card_Icc]; omega
    have hleR : (E M : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hle.trans hM
    have : 0 ≤ Ctot * 2 / (1 - r) := by positivity
    dsimp only [K]; linarith
  have hE0 : E 0 = 0 := by
    simp only [E, card_eq_zero, filter_eq_empty_iff, mem_Icc]
    intro n hn; omega
  have hEstep : ∀ M : ℕ, 2 * N₀ < M →
      (E M : ℝ) ≤ (E (M / 2) : ℝ) + 2 * Ctot * (M : ℝ) ^ (1 - δ) := by
    intro M hMN₀
    let N := M / 2
    have hN_ge : N₀ ≤ N := by omega
    have hsplit : E M ≤ E N + ∑ p ∈ R18 ×ˢ R18,
        ((Ioc N (2 * N + 1)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
          ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card := by
      have hsub : (Icc 4 M).filter (fun n => Even n ∧
          ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q)) ⊆
          (Icc 4 N).filter (fun n => Even n ∧
            ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q)) ∪
          (R18 ×ˢ R18).biUnion (fun p =>
            (Ioc N (2 * N + 1)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
              ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))) := by
        intro n hn
        obtain ⟨hnI, hev, hmiss⟩ := mem_filter.mp hn
        obtain ⟨hn4, hnM⟩ := mem_Icc.mp hnI
        by_cases hnN : n ≤ N
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn4, hnN⟩, hev, hmiss⟩)
        · refine mem_union_right _ (mem_biUnion.mpr ?_)
          obtain ⟨c₁, hc₁, c₂, hc₂, hmod⟩ := even_split_mod18 hev
          refine ⟨(c₁, c₂), mem_product.mpr ⟨hc₁, hc₂⟩, ?_⟩
          refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hmod, hmiss⟩
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    have hshell : ∀ p ∈ R18 ×ˢ R18,
        ((Ioc N (2 * N + 1)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
          ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card ≤
        ((Ioc N (2 * N)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
          ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card +
        ((Ioc (N + 1) (2 * (N + 1))).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
          ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card := by
      intro p _
      have hsub : Ioc N (2 * N + 1) ⊆ Ioc N (2 * N) ∪ Ioc (N + 1) (2 * (N + 1)) := by
        intro n hn
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
        by_cases h2n : n ≤ 2 * N
        · exact mem_union_left _ (mem_Ioc.mpr ⟨h1, h2n⟩)
        · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega, by omega⟩)
      calc _ ≤ (((Ioc N (2 * N) ∪ Ioc (N + 1) (2 * (N + 1))).filter _).card) :=
          card_le_card (filter_subset_filter _ hsub)
        _ ≤ _ := by rw [filter_union]; exact card_union_le _ _
    have hNp : ∀ p ∈ R18 ×ˢ R18, Nfun p ≤ N := fun p hp =>
      ((le_sup (f := Nfun) hp).trans (le_max_right 4 _)).trans hN_ge
    have hsum_shells : (∑ p ∈ R18 ×ˢ R18,
        (((Ioc N (2 * N + 1)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
          ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card : ℝ)) ≤
        2 * Ctot * (M : ℝ) ^ (1 - δ) := by
      have hper : ∀ p ∈ R18 ×ˢ R18,
          (((Ioc N (2 * N + 1)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
            ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card : ℝ) ≤
          2 * Cfun p * (M : ℝ) ^ (1 - δ) := by
        intro p hp
        have h1 := hNbound p (mem_product.mp hp).1 (mem_product.mp hp).2 N (hNp p hp)
        have h2 := hNbound p (mem_product.mp hp).1 (mem_product.mp hp).2 (N + 1)
          ((hNp p hp).trans (Nat.le_succ N))
        have hNM1 : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : N ≤ M)
        have hNM2 : ((N + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ M)
        have hp1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hNM1 h1δ.le
        have hp2 := Real.rpow_le_rpow (Nat.cast_nonneg _) hNM2 h1δ.le
        have hc : (((Ioc N (2 * N + 1)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
            ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card : ℝ) ≤
            (((Ioc N (2 * N)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
              ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card : ℝ) +
            (((Ioc (N + 1) (2 * (N + 1))).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
              ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card : ℝ) := by
          exact_mod_cast hshell p hp
        calc (((Ioc N (2 * N + 1)).filter _).card : ℝ)
            ≤ Cfun p * (N : ℝ) ^ (1 - δ) + Cfun p * ((N + 1 : ℕ) : ℝ) ^ (1 - δ) :=
              hc.trans (add_le_add h1 h2)
          _ ≤ Cfun p * (M : ℝ) ^ (1 - δ) + Cfun p * (M : ℝ) ^ (1 - δ) := add_le_add
                (mul_le_mul_of_nonneg_left hp1 (hCpos p).le)
                (mul_le_mul_of_nonneg_left hp2 (hCpos p).le)
          _ = 2 * Cfun p * (M : ℝ) ^ (1 - δ) := by ring
      calc (∑ p ∈ R18 ×ˢ R18, _)
          ≤ ∑ p ∈ R18 ×ˢ R18, 2 * Cfun p * (M : ℝ) ^ (1 - δ) :=
            sum_le_sum fun p hp => hper p hp
        _ = 2 * Ctot * (M : ℝ) ^ (1 - δ) := by
            simp only [Ctot, ← mul_sum, ← sum_mul]
    have hsplitR : (E M : ℝ) ≤ (E N : ℝ) +
        ∑ p ∈ R18 ×ˢ R18,
          (((Ioc N (2 * N + 1)).filter (fun n => Nat.ModEq 18 n (p.1 + p.2) ∧
            ¬ ∃ q ∈ range (n + 1), chenStar q ∧ chenStar (n - q))).card : ℝ) := by
      exact_mod_cast hsplit
    exact hsplitR.trans (add_le_add le_rfl hsum_shells)
  have hrec := dyadic_rec_aux h1δ rfl (le_max_left 4 _) hK h2CK hEsmall hE0 hEstep
  have hXhalf : (X / 2 : ℕ) ≤ X := Nat.div_le_self X 2
  calc (E (X / 2) : ℝ) ≤ K * ((X / 2 : ℕ) : ℝ) ^ (1 - δ) := hrec (X / 2)
    _ ≤ K * (X : ℝ) ^ (1 - δ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hXhalf) h1δ.le) hK.le

end Section1Arithmetic

section Section2SieveModel

open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley FareyBrun

noncomputable def brunUpper {ι α : Type*} [Fintype ι] [DecidableEq α]
    (P : ι → Finset α) (w : α → ℝ) (r : ι → ℕ) : ℝ :=
  FareyBrun.box P w (fun j => 2 * r j)

lemma brunUpper_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α]
    (P : ι → Finset α) (w : α → ℝ) (r : ι → ℕ)
    (hw : ∀ j, ∀ p ∈ P j, 0 ≤ w p ∧ w p ≤ 1) :
    0 ≤ brunUpper P w r := by
  unfold brunUpper FareyBrun.box
  exact Finset.prod_nonneg (fun j _ => even_truncation_nonneg (P j) w (hw j) (r j))

lemma brunUpper_ge_indicator {ι α : Type*} [Fintype ι] [DecidableEq α]
    (P : ι → Finset α) (hit : α → Prop) [DecidablePred hit] (r : ι → ℕ) :
    (if ∀ j, ∀ p ∈ P j, ¬ hit p then (1 : ℝ) else 0) ≤
      brunUpper P (fun p => if hit p then 1 else 0) r := by
  unfold brunUpper FareyBrun.box
  convert sift_indicator_le_weight P hit r

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hprod0 : 0 ≤ ∏ i ∈ s, g i :=
      Finset.prod_nonneg (fun i hi =>
        (hf i (Finset.mem_insert_of_mem hi)).trans (hfg i (Finset.mem_insert_of_mem hi)))
    exact mul_le_mul hag
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (ha0.trans hag)

lemma brunUpper_model {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : ι → Finset α) (r : ι → ℕ) (w : α → ℝ)
    (hw : ∀ j, ∀ p ∈ P j, 0 ≤ w p ∧ w p < 1)
    {e : ℝ} (he0 : 0 ≤ e) (heHalf : e ≤ 1 / 2)
    (he : ∑ j, (∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ) /
        (∏ p ∈ P j, (1 - w p)) ≤ e) :
    brunUpper P w r ≤ (∏ j, ∏ p ∈ P j, (1 - w p)) * (1 + 2 * e) := by
  unfold brunUpper FareyBrun.box
  have hVpos : ∀ j : ι, 0 < ∏ p ∈ P j, (1 - w p) := fun j =>
    Finset.prod_pos (fun p hp => sub_pos.mpr (hw j p hp).2)
  have hTle : ∀ j : ι,
      truncation (P j) w (2 * r j) ≤
        (∏ p ∈ P j, (1 - w p)) *
          Real.exp ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ) /
            (∏ p ∈ P j, (1 - w p))) := by
    intro j
    have hb := block_truncation_upper (P j) w
      (fun p hp => ⟨(hw j p hp).1, (hw j p hp).2.le⟩) (r j)
    set Vj := ∏ p ∈ P j, (1 - w p)
    set Rj := (∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ)
    have hVj : 0 < Vj := hVpos j
    have h1 : Vj + Rj = Vj * (1 + Rj / Vj) := by field_simp [hVj.ne']
    have h2 : 1 + Rj / Vj ≤ Real.exp (Rj / Vj) := by
      linarith [Real.add_one_le_exp (Rj / Vj)]
    calc truncation (P j) w (2 * r j) ≤ Vj + Rj := hb
      _ = Vj * (1 + Rj / Vj) := h1
      _ ≤ Vj * Real.exp (Rj / Vj) := mul_le_mul_of_nonneg_left h2 hVj.le
  have hprod : ∏ j : ι, truncation (P j) w (2 * r j) ≤
      ∏ j : ι, ((∏ p ∈ P j, (1 - w p)) *
        Real.exp ((∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ) /
          (∏ p ∈ P j, (1 - w p)))) := by
    apply finset_prod_le_prod_real
    · intro j _
      exact even_truncation_nonneg (P j) w (fun p hp => ⟨(hw j p hp).1, (hw j p hp).2.le⟩) (r j)
    · intro j _; exact hTle j
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
  have hexp_le : Real.exp e ≤ 1 + 2 * e := by
    have htan := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-e)) (Real.exp_pos e).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htan
    have h1me : 0 < 1 - e := by linarith
    have hexp_inv : Real.exp e ≤ (1 - e)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1me]
      linarith
    have hinv_le : (1 - e)⁻¹ ≤ 1 + 2 * e := by
      rw [inv_eq_one_div, div_le_iff₀ h1me]
      nlinarith
    exact hexp_inv.trans hinv_le
  calc ∏ j : ι, truncation (P j) w (2 * r j)
      ≤ (∏ j : ι, ∏ p ∈ P j, (1 - w p)) *
          Real.exp (∑ j, (∑ p ∈ P j, w p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ) /
            (∏ p ∈ P j, (1 - w p))) := hprod
    _ ≤ (∏ j : ι, ∏ p ∈ P j, (1 - w p)) * Real.exp e :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
          (Finset.prod_nonneg (fun j _ => (hVpos j).le))
    _ ≤ (∏ j : ι, ∏ p ∈ P j, (1 - w p)) * (1 + 2 * e) :=
        mul_le_mul_of_nonneg_left hexp_le (Finset.prod_nonneg (fun j _ => (hVpos j).le))

noncomputable def brunWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (d : ℕ) : ℝ :=
  ∑ f ∈ (choices P r).filter (fun f => selectedProduct f = d), sign f

lemma brunWeights_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ)
    (hPrime : ∀ j, ∀ p ∈ P j, Nat.Prime p)
    (hDisj : Pairwise (fun j k => Disjoint (P j) (P k))) (d : ℕ) :
    |brunWeights P r d| ≤ 1 := by
  unfold brunWeights
  have hinj := choices_product_injOn P hPrime hDisj r
  have hsub : ((choices P r).filter (fun f => selectedProduct f = d)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f hf g hg
    rw [Finset.mem_filter] at hf hg
    exact hinj hf.1 hg.1 (hf.2.trans hg.2.symm)
  calc |∑ f ∈ (choices P r).filter (fun f => selectedProduct f = d), sign f|
      ≤ ∑ f ∈ (choices P r).filter (fun f => selectedProduct f = d), |sign f| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _f ∈ (choices P r).filter (fun f => selectedProduct f = d), (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro f _; exact abs_sign f
    _ ≤ 1 := by simpa using hsub

lemma box_indicator_eq_sum_divisors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ)
    (hPrime : ∀ j, ∀ p ∈ P j, Nat.Prime p)
    {n : ℕ} (hn : 0 < n) :
    FareyBrun.box P (fun p => if p ∣ n then (1 : ℝ) else 0) r =
      ∑ d ∈ n.divisors, brunWeights P r d := by
  unfold FareyBrun.box
  rw [prod_truncation_eq_sum_choices]
  have hterm : ∀ f ∈ choices P r,
      sign f * ∏ j, ∏ p ∈ f j, (if p ∣ n then (1 : ℝ) else 0) =
        if selectedProduct f ∣ n then sign f else 0 := by
    intro f hf
    have hprod_ind : (∏ j, ∏ p ∈ f j, (if p ∣ n then (1 : ℝ) else 0)) =
        if selectedProduct f ∣ n then (1 : ℝ) else 0 := by
      have hp_f : ∀ p ∈ selected f, Nat.Prime p := selected_primes hPrime hf
      by_cases hd : selectedProduct f ∣ n
      · simp only [hd, ↓reduceIte]
        apply Finset.prod_eq_one; intro j _
        apply Finset.prod_eq_one; intro p hp
        have hpsel : p ∈ selected f := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩
        have hpdvd : p ∣ selectedProduct f := Finset.dvd_prod_of_mem _ hpsel
        simp only [hpdvd.trans hd, ↓reduceIte]
      · simp only [hd, ↓reduceIte]
        have hex : ∃ p ∈ selected f, ¬ p ∣ n := by
          by_contra hall
          push Not at hall
          apply hd
          unfold selectedProduct
          generalize hs : selected f = s at hp_f hall ⊢
          clear hs
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.prod_insert has]
            have ha_dvd : a ∣ n := hall a (Finset.mem_insert_self a s)
            have hs_dvd : (∏ x ∈ s, x) ∣ n :=
              ih (fun p hp => hp_f p (Finset.mem_insert_of_mem hp))
                (fun p hp => hall p (Finset.mem_insert_of_mem hp))
            have hcop : Nat.Coprime a (∏ x ∈ s, x) := by
              refine Nat.Coprime.prod_right (fun x hx => ?_)
              have ha_p := hp_f a (Finset.mem_insert_self a s)
              have hx_p := hp_f x (Finset.mem_insert_of_mem hx)
              exact (Nat.coprime_primes ha_p hx_p).mpr (fun h => has (h ▸ hx))
            exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
        obtain ⟨p, hps, hpnd⟩ := hex
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hps
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact Finset.prod_eq_zero hpj (by simp [hpnd])
    rw [hprod_ind]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  have hswap : ∑ f ∈ choices P r, (if selectedProduct f ∣ n then sign f else 0) =
      ∑ d ∈ n.divisors, ∑ f ∈ (choices P r).filter (fun f => selectedProduct f = d), sign f := by
    rw [← Finset.sum_filter (p := fun f => selectedProduct f ∣ n)]
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr
      · ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hf, hd⟩; exact ⟨selectedProduct f, ⟨hd, hn.ne'⟩, hf, rfl⟩
        · rintro ⟨d, ⟨hd, _⟩, hf, rfl⟩; exact ⟨hf, hd⟩
      · intro _ _; rfl
    · intro d₁ _ d₂ _ hne
      exact Finset.disjoint_left.mpr fun f hf1 hf2 => by
        rw [Finset.mem_filter] at hf1 hf2
        exact hne (hf1.2.symm.trans hf2.2)
  exact hswap

noncomputable def brunLowerWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (d : ℕ) : ℝ :=
  let k := fun j => 2 * r j
  (1 - (Fintype.card ι : ℝ)) * brunWeights P k d +
    ∑ j, brunWeights P (Function.update k j (k j + 1)) d

lemma lower_indicator_eq_sum_divisors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ)
    (hPrime : ∀ j, ∀ p ∈ P j, Nat.Prime p)
    {n : ℕ} (hn : 0 < n) :
    FareyBrun.lower P (fun p => if p ∣ n then (1 : ℝ) else 0) r =
      ∑ d ∈ n.divisors, brunLowerWeights P r d := by
  unfold FareyBrun.lower brunLowerWeights
  dsimp only
  set k := fun j => 2 * r j
  have hk0 : FareyBrun.box P (fun p => if p ∣ n then (1 : ℝ) else 0) k =
      ∑ d ∈ n.divisors, brunWeights P k d :=
    box_indicator_eq_sum_divisors P k hPrime hn
  have hupd : ∀ j, FareyBrun.box P (fun p => if p ∣ n then (1 : ℝ) else 0)
      (Function.update k j (2 * r j + 1)) =
      ∑ d ∈ n.divisors, brunWeights P (Function.update k j (2 * r j + 1)) d :=
    fun j => box_indicator_eq_sum_divisors P (Function.update k j (2 * r j + 1)) hPrime hn
  have hsub :
      ∑ j : ι, (FareyBrun.box P (fun p => if p ∣ n then (1 : ℝ) else 0) k -
        FareyBrun.box P (fun p => if p ∣ n then (1 : ℝ) else 0)
          (Function.update k j (k j + 1))) =
      ∑ j : ι, ((∑ d ∈ n.divisors, brunWeights P k d) -
        ∑ d ∈ n.divisors, brunWeights P (Function.update k j (2 * r j + 1)) d) :=
    Finset.sum_congr rfl (fun j _ => by rw [hk0, hupd j])
  rw [hsub, hk0]
  calc (∑ d ∈ n.divisors, brunWeights P k d) -
          ∑ _j : ι, (∑ d ∈ n.divisors, brunWeights P k d -
            ∑ d ∈ n.divisors, brunWeights P (Function.update k _j (2 * r _j + 1)) d)
      = (∑ d ∈ n.divisors, brunWeights P k d) -
          (∑ _j : ι, ∑ d ∈ n.divisors, brunWeights P k d) +
          ∑ j : ι, ∑ d ∈ n.divisors, brunWeights P (Function.update k j (2 * r j + 1)) d := by
          rw [Finset.sum_sub_distrib]; ring
    _ = (1 - (Fintype.card ι : ℝ)) * (∑ d ∈ n.divisors, brunWeights P k d) +
          ∑ j : ι, ∑ d ∈ n.divisors, brunWeights P (Function.update k j (2 * r j + 1)) d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ = ∑ d ∈ n.divisors, ((1 - (Fintype.card ι : ℝ)) * brunWeights P k d +
          ∑ j : ι, brunWeights P (Function.update k j (2 * r j + 1)) d) := by
          rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]

lemma brunLowerWeights_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ)
    (hPrime : ∀ j, ∀ p ∈ P j, Nat.Prime p)
    (hDisj : Pairwise (fun j k => Disjoint (P j) (P k))) (d : ℕ) :
    |brunLowerWeights P r d| ≤ 1 + 2 * (Fintype.card ι : ℝ) := by
  unfold brunLowerWeights
  dsimp only
  set k := fun j => 2 * r j
  have hk := brunWeights_abs_le_one P k hPrime hDisj d
  have hupd : ∀ j, |brunWeights P (Function.update k j (k j + 1)) d| ≤ 1 :=
    fun j => brunWeights_abs_le_one P (Function.update k j (k j + 1)) hPrime hDisj d
  calc |(1 - (Fintype.card ι : ℝ)) * brunWeights P k d +
          ∑ j, brunWeights P (Function.update k j (k j + 1)) d|
      ≤ |(1 - (Fintype.card ι : ℝ)) * brunWeights P k d| +
          |∑ j, brunWeights P (Function.update k j (k j + 1)) d| := abs_add_le _ _
    _ ≤ |1 - (Fintype.card ι : ℝ)| * |brunWeights P k d| +
          ∑ j : ι, |brunWeights P (Function.update k j (k j + 1)) d| := by
        rw [abs_mul]
        exact add_le_add le_rfl
          (Finset.abs_sum_le_sum_abs (fun j : ι => brunWeights P (Function.update k j (k j + 1)) d)
            Finset.univ)
    _ ≤ (1 + (Fintype.card ι : ℝ)) * 1 + (Fintype.card ι : ℝ) := by
        have h1m : |1 - (Fintype.card ι : ℝ)| ≤ 1 + (Fintype.card ι : ℝ) := by
          calc |1 - (Fintype.card ι : ℝ)| ≤ |(1 : ℝ)| + |(Fintype.card ι : ℝ)| :=
              abs_sub (1 : ℝ) (Fintype.card ι : ℝ)
            _ = 1 + (Fintype.card ι : ℝ) := by simp
        have hsum : ∑ _j : ι, |brunWeights P (Function.update k _j (k _j + 1)) d| ≤
            (Fintype.card ι : ℝ) := by
          calc ∑ j : ι, |brunWeights P (Function.update k j (k j + 1)) d|
              ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hupd j)
            _ = (Fintype.card ι : ℝ) := by simp
        exact add_le_add (mul_le_mul h1m hk (abs_nonneg _) (by positivity)) hsum
    _ = 1 + 2 * (Fintype.card ι : ℝ) := by ring

section PrimeBlocks

open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

lemma nat_sqrt_le_half {x : ℕ} (hx : 2 ≤ x) : Nat.sqrt x ≤ x / 2 := by
  have hlt : x < (x / 2 + 1) * (x / 2 + 1) := by
    rcases (by omega : x = 2 ∨ x = 3 ∨ 4 ≤ x) with rfl | rfl | hx4
    · norm_num
    · norm_num
    · have h1 : x ≤ 2 * (x / 2) + 1 := by omega
      nlinarith
  exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by simpa [sq, Nat.succ_eq_add_one] using hlt))

def iterSqrt : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => Nat.sqrt (iterSqrt j n)

lemma iterSqrt_antitone (n : ℕ) : ∀ j, iterSqrt (j + 1) n ≤ iterSqrt j n :=
  fun _ => Nat.sqrt_le_self _

lemma iterSqrt_le_of_le {n : ℕ} : ∀ {j k : ℕ}, j ≤ k → iterSqrt k n ≤ iterSqrt j n := by
  intro j k hjk
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact (iterSqrt_antitone n _).trans ih

lemma iterSqrt_sq_le (n : ℕ) : ∀ j, (iterSqrt (j + 1) n) ^ 2 ≤ iterSqrt j n :=
  fun j => by dsimp [iterSqrt]; simpa [sq] using Nat.sqrt_le (iterSqrt j n)

lemma iterSqrt_lt_succ_sq (n : ℕ) : ∀ j, iterSqrt j n < (iterSqrt (j + 1) n + 1) ^ 2 :=
  fun j => by dsimp [iterSqrt]; simpa [sq] using Nat.lt_succ_sqrt (iterSqrt j n)

lemma iterSqrt_real_le {n : ℕ} : ∀ j, (iterSqrt j n : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) ^ j) := by
  intro j
  induction j with
  | zero => simp [iterSqrt]
  | @succ j ih =>
    have hsq : ((iterSqrt (j + 1) n : ℝ)) ^ 2 ≤ (iterSqrt j n : ℝ) := by
      exact_mod_cast iterSqrt_sq_le n j
    have hpow : (iterSqrt (j + 1) n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 / 2 : ℝ) ^ j)) := hsq.trans ih
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (iterSqrt (j + 1) n : ℝ) ≤ ((n : ℝ) ^ ((1 / 2 : ℝ) ^ j)) ^ (1 / 2 : ℝ) := by
      calc (iterSqrt (j + 1) n : ℝ)
          = ((iterSqrt (j + 1) n : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ ((n : ℝ) ^ ((1 / 2 : ℝ) ^ j)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    rw [← Real.rpow_mul hn0] at h1
    simpa [pow_succ] using h1

lemma iterSqrt_le_div_two_pow {n : ℕ} : ∀ j, iterSqrt j n ≤ max 1 (n / 2 ^ j) := by
  intro j
  induction j with
  | zero =>
    simp only [iterSqrt, pow_zero, Nat.div_one]
    exact le_max_right _ _
  | @succ j ih =>
    by_cases h1 : iterSqrt j n ≤ 1
    · have h2 : iterSqrt (j + 1) n ≤ 1 := (iterSqrt_antitone n j).trans h1
      exact h2.trans (le_max_left _ _)
    · have hge2 : 2 ≤ iterSqrt j n := by omega
      have hsq : iterSqrt (j + 1) n ≤ iterSqrt j n / 2 := nat_sqrt_le_half hge2
      rcases le_max_iff.mp ih with hle1 | hdiv
      · omega
      · have : iterSqrt j n / 2 ≤ (n / 2 ^ j) / 2 := Nat.div_le_div_right hdiv
        rw [Nat.div_div_eq_div_mul, ← pow_succ] at this
        exact (hsq.trans this).trans (le_max_right _ _)

lemma iterSqrt_terminates (n : ℕ) : iterSqrt (Nat.log 2 n + 2) n ≤ 1 := by
  have h := iterSqrt_le_div_two_pow (n := n) (Nat.log 2 n + 2)
  have hlt : n < 2 ^ (Nat.log 2 n + 2) := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h2 : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (Nat.log 2 n + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  rw [Nat.div_eq_of_lt hlt] at h
  simpa using h

lemma mertensSecond_K0 :
    ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ a b : ℕ, K₀ ≤ a → a ≤ b → b ≤ (a + 1) ^ 2 →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 3 / 4 := by
  obtain ⟨C, hC0, hC⟩ := mertensSecond
  let K₀ := max 100 (Nat.ceil (Real.exp (50 * C)) + 1)
  refine ⟨K₀, le_max_left _ _, ?_⟩
  intro a b ha hab hba
  have ha100 : 100 ≤ a := (le_max_left _ _).trans ha
  have haR : (K₀ : ℝ) ≤ a := by exact_mod_cast ha
  have hexp_le : Real.exp (50 * C) ≤ a := by
    have h1 : Real.exp (50 * C) ≤ (Nat.ceil (Real.exp (50 * C)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (50 * C)) + 1 : ℝ) ≤ K₀ := by
      exact_mod_cast le_max_right 100 (Nat.ceil (Real.exp (50 * C)) + 1)
    linarith
  have hlog_a_ge : 50 * C ≤ Real.log a := by
    calc 50 * C = Real.log (Real.exp (50 * C)) := (Real.log_exp _).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos _) hexp_le
  have ha2 : (2 : ℝ) ≤ a := by
    have : (100 : ℝ) ≤ a := by exact_mod_cast ha100
    linarith
  have hb2 : (2 : ℝ) ≤ b := le_trans ha2 (by exact_mod_cast hab)
  have hlog_a_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlog_b_pos : 0 < Real.log b := Real.log_pos (by linarith)
  have hMa := hC a ha2
  have hMb := hC b hb2
  rw [Nat.floor_natCast] at hMa hMb
  have hsum_eq : ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p =
      primeReciprocalSum b - primeReciprocalSum a := by
    unfold primeReciprocalSum primesUpTo
    have hsub : (Finset.range (a + 1)).filter Nat.Prime ⊆
        (Finset.range (b + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hsdiff : ((Finset.range (b + 1)).filter Nat.Prime) \
        ((Finset.range (a + 1)).filter Nat.Prime) =
        (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hpb, hpp⟩, hna⟩
        refine ⟨⟨?_, hpb⟩, hpp⟩
        by_contra hlt
        exact hna ⟨by omega, hpp⟩
      · rintro ⟨⟨hpa, hpb⟩, hpp⟩
        exact ⟨⟨hpb, hpp⟩, fun h => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  rw [hsum_eq]
  have hCa : primeReciprocalSum a ≥ Real.log (Real.log a) + mertensSecondConstant - C / Real.log a :=
    by linarith [(abs_le.mp hMa).1]
  have hCb : primeReciprocalSum b ≤ Real.log (Real.log b) + mertensSecondConstant + C / Real.log b :=
    by linarith [(abs_le.mp hMb).2]
  have hCb_a : C / Real.log b ≤ C / Real.log a :=
    div_le_div_of_nonneg_left hC0.le hlog_a_pos (Real.log_le_log (by linarith) (by exact_mod_cast hab))
  have h2C : 2 * C / Real.log a ≤ 1 / 25 := by
    rw [div_le_iff₀ hlog_a_pos]
    linarith
  have ha_plus : ((a + 1 : ℕ) : ℝ) ≤ (a : ℝ) ^ ((101 : ℝ) / 100) := by
    have ha100r : (100 : ℝ) ≤ a := by exact_mod_cast ha100
    have hratio : ((a : ℝ) + 1) / a ≤ 101 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpow : (101 / 100 : ℝ) ≤ (100 : ℝ) ^ (1 / 100 : ℝ) := by
      have h1 : ((101 / 100 : ℝ)) ^ 100 ≤ 100 := by norm_num
      calc (101 / 100 : ℝ) = ((101 / 100 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (100 : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hpow_a : (100 : ℝ) ^ (1 / 100 : ℝ) ≤ (a : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) ha100r (by norm_num)
    have hdiv : ((a : ℝ) + 1) / a ≤ (a : ℝ) ^ (1 / 100 : ℝ) := hratio.trans (hpow.trans hpow_a)
    calc ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
      _ = ((a : ℝ) + 1) / a * a := by field_simp
      _ ≤ (a : ℝ) ^ (1 / 100 : ℝ) * (a : ℝ) ^ (1 : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (a : ℝ) ^ ((101 : ℝ) / 100) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
  have hb_rpow : (b : ℝ) ≤ (a : ℝ) ^ ((202 : ℝ) / 100) := by
    have hbaR : (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hba
    calc (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (2 : ℕ) := hbaR
      _ ≤ ((a : ℝ) ^ ((101 : ℝ) / 100)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) ha_plus 2
      _ = (a : ℝ) ^ ((202 : ℝ) / 100) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hlogb_le : Real.log b ≤ (202 / 100 : ℝ) * Real.log a := by
    have h := Real.log_le_log (by positivity) hb_rpow
    rw [Real.log_rpow (by positivity)] at h
    exact h
  have hlog_ratio : Real.log (Real.log b) - Real.log (Real.log a) ≤ 71 / 100 := by
    rw [← Real.log_div hlog_b_pos.ne' hlog_a_pos.ne']
    have hdiv_le : Real.log b / Real.log a ≤ 202 / 100 :=
      (div_le_iff₀ hlog_a_pos).mpr (by linarith)
    have hlog_sub : Real.log (202 / 100 : ℝ) = Real.log 2 + Real.log (101 / 100 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h101 : Real.log (101 / 100 : ℝ) ≤ 1 / 100 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
    have hlog2 : Real.log 2 < 6932 / 10000 := lt_trans Real.log_two_lt_d9 (by norm_num)
    calc Real.log (Real.log b / Real.log a)
        ≤ Real.log (202 / 100 : ℝ) :=
          Real.log_le_log (div_pos hlog_b_pos hlog_a_pos) hdiv_le
      _ = Real.log 2 + Real.log (101 / 100 : ℝ) := hlog_sub
      _ ≤ 6932 / 10000 + 1 / 100 := by linarith
      _ ≤ 71 / 100 := by norm_num
  have h2C' : C / Real.log a + C / Real.log a ≤ 1 / 25 := by
    have hsum : C / Real.log a + C / Real.log a = 2 * C / Real.log a := by ring
    linarith
  linarith [hCa, hCb, hCb_a, h2C', hlog_ratio]

private lemma tel_inv_Icc (M : ℕ) (hM : 4 ≤ M) :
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

lemma sum_inv_mul_sub_one_le {s : Finset ℕ} (hs : ∀ p ∈ s, 5 ≤ p) :
    ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 4 := by
  by_cases hne : s.Nonempty
  · let M := s.sup' hne id
    have hsub : s ⊆ Finset.Icc 5 M := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨hs p hp, Finset.le_sup' id hp⟩
    have hle : ∑ p ∈ s, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ p ∈ Finset.Icc 5 M, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      have hpos : 0 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      exact div_nonneg zero_le_one hpos
    have htel : ∑ p ∈ Finset.Icc 5 M, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 4 := by
      have hterm : ∀ p ∈ Finset.Icc 5 M,
          (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
        intro p hp
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hpm1]
        ring
      rw [Finset.sum_congr rfl hterm]
      obtain ⟨p₀, hp₀⟩ := hne
      have hm5 : 5 ≤ M := (hs p₀ hp₀).trans (Finset.le_sup' id hp₀)
      rw [tel_inv_Icc M (by omega)]
      have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      linarith [div_pos one_pos hMpos]
    exact hle.trans htel
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    norm_num

lemma one_sub_sum_le_prod_one_sub {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1) :
    1 - ∑ x ∈ s, w x ≤ ∏ x ∈ s, (1 - w x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have ha := hw a (Finset.mem_insert_self a s)
    have ih' := ih (fun x hx => hw x (Finset.mem_insert_of_mem hx))
    have hmul : (1 - w a) * (1 - ∑ x ∈ s, w x) ≤ (1 - w a) * ∏ x ∈ s, (1 - w x) :=
      mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr ha.2)
    have hsum0 : 0 ≤ ∑ x ∈ s, w x :=
      Finset.sum_nonneg (fun x hx => (hw x (Finset.mem_insert_of_mem hx)).1)
    nlinarith [mul_nonneg ha.1 hsum0]

lemma sum_linear_half_pow_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (15 + 2 * (j : ℝ)) * (1 / 2 : ℝ) ^ j ≤ 34 := by
  have hterm : ∀ j : ℕ,
      (15 + 2 * (j : ℝ)) * (1 / 2 : ℝ) ^ j =
        (34 + 4 * (j : ℝ)) * (1 / 2 : ℝ) ^ j -
          (34 + 4 * ((j + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) := by
    intro j; push_cast; rw [pow_succ]; ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  have htel : ∀ M : ℕ,
      ∑ j ∈ Finset.range M,
        ((34 + 4 * (j : ℝ)) * (1 / 2 : ℝ) ^ j -
          (34 + 4 * ((j + 1 : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ (j + 1)) =
      34 - (34 + 4 * (M : ℝ)) * (1 / 2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | @succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  rw [htel J]
  have hnn : 0 ≤ (34 + 4 * (J : ℝ)) * (1 / 2 : ℝ) ^ J := by positivity
  linarith

lemma sum_geom_nine_sixteenth_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (9 / 16 : ℝ) ^ j ≤ 16 / 7 := by
  have hterm : ∀ j : ℕ,
      (9 / 16 : ℝ) ^ j = (16 / 7 : ℝ) * ((9 / 16 : ℝ) ^ j - (9 / 16 : ℝ) ^ (j + 1)) := by
    intro j; rw [pow_succ]; ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
  have htel : ∀ M : ℕ,
      ∑ j ∈ Finset.range M, ((9 / 16 : ℝ) ^ j - (9 / 16 : ℝ) ^ (j + 1)) =
        1 - (9 / 16 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | @succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel J]
  have hnn : 0 ≤ (9 / 16 : ℝ) ^ J := by positivity
  nlinarith

private lemma nat_interval_cut_cover (cut : ℕ → ℕ) (p : ℕ) :
    ∀ m : ℕ, cut m + 1 ≤ p → p < cut 0 + 1 →
      ∃ j < m, cut (j + 1) + 1 ≤ p ∧ p < cut j + 1
  | 0, h0, hlt0 => by omega
  | m + 1, hm1, h0 =>
    if hm : cut m + 1 ≤ p then
      let ⟨j, hj, h1, h2⟩ := nat_interval_cut_cover cut p m hm h0
      ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    else ⟨m, Nat.lt_succ_self m, hm1, by omega⟩

private lemma one_le_finset_prod_real {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ s, 1 ≤ g x) : 1 ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha := hg a (Finset.mem_insert_self a s)
    have hs := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    exact one_le_mul_of_one_le_of_one_le ha hs

lemma brun_block_partition :
    ∃ (K₀ : ℕ) (Cfin : ℝ), 100 ≤ K₀ ∧ 0 < Cfin ∧
      ∀ (lo hi : ℕ), 5 ≤ lo → lo ≤ hi →
        ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (P : ι → Finset ℕ) (r : ι → ℕ),
          (Fintype.card ι : ℕ) ≤ K₀ + Nat.log 2 (max 1 (hi - 1)) + 2 ∧
          (∀ i, ∀ p ∈ P i, Nat.Prime p ∧ lo ≤ p ∧ p < hi ∧ 5 ≤ p) ∧
          Pairwise (fun i₁ i₂ => Disjoint (P i₁) (P i₂)) ∧
          (∀ p ∈ Finset.Ico lo hi, Nat.Prime p → ∃ i, p ∈ P i) ∧
          (∑ i, (∑ p ∈ P i, 1 / (p : ℝ)) ^ (2 * r i + 1) / ((2 * r i + 1).factorial : ℝ) /
              (∏ p ∈ P i, (1 - 1 / (p : ℝ))) ≤ 1 / 2000000000000) ∧
          (∀ f ∈ choices P (fun i => 2 * r i + 1),
              (selectedProduct f : ℝ) ≤ Cfin * (hi : ℝ) ^ (34 : ℕ)) := by
  obtain ⟨K₀, hK100, hMK⟩ := mertensSecond_K0
  let Cfin : ℝ := ∏ p ∈ (Finset.Icc 5 K₀).filter Nat.Prime, (p : ℝ) ^ 13
  have hCfin_pos : 0 < Cfin := Finset.prod_pos (fun p hp => by
    have : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    positivity)
  refine ⟨K₀, Cfin, hK100, hCfin_pos, ?_⟩
  intro lo hi hlo5 hlohi
  let hi1 : ℕ := max 1 (hi - 1)
  let B : ℕ := max (lo - 1) K₀
  let smallPrimes : Finset ℕ := (Finset.Ico lo (min hi (B + 1))).filter Nat.Prime
  let J : ℕ := Nat.log 2 hi1 + 2
  let cut : ℕ → ℕ := fun j => max B (iterSqrt j hi1)
  let ι := {p : ℕ // p ∈ smallPrimes} ⊕ Fin J
  let P : ι → Finset ℕ := Sum.elim (fun p => {p.1})
    (fun j => (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime)
  let r : ι → ℕ := Sum.elim (fun _ => 6) (fun j => 7 + j.1)
  have hdisj_i : Pairwise (fun i₁ i₂ => Disjoint (P i₁) (P i₂)) := by
    intro i₁ i₂ hne
    rcases i₁ with ⟨q₁, hq₁⟩ | j₁ <;> rcases i₂ with ⟨q₂, hq₂⟩ | j₂
    · simp only [P, Sum.elim_inl, Finset.disjoint_singleton_left, Finset.mem_singleton]
      intro h; apply hne; exact congrArg Sum.inl (Subtype.ext h)
    · simp only [P, Sum.elim_inl, Sum.elim_inr, Finset.disjoint_singleton_left,
        Finset.mem_filter, Finset.mem_Ico]
      rw [Finset.mem_filter, Finset.mem_Ico] at hq₁
      rintro ⟨⟨h1, _⟩, _⟩
      have hB1 : B ≤ cut (j₂.1 + 1) := le_max_left _ _
      omega
    · simp only [P, Sum.elim_inr, Sum.elim_inl, Finset.disjoint_singleton_right,
        Finset.mem_filter, Finset.mem_Ico]
      rw [Finset.mem_filter, Finset.mem_Ico] at hq₂
      rintro ⟨⟨h1, _⟩, _⟩
      have hB1 : B ≤ cut (j₁.1 + 1) := le_max_left _ _
      omega
    · simp only [P, Sum.elim_inr, Finset.disjoint_left, Finset.mem_filter, Finset.mem_Ico]
      intro p hp1 hp2
      have hjne : j₁.1 ≠ j₂.1 := fun h => hne (congrArg Sum.inr (Fin.ext h))
      rcases lt_or_gt_of_ne hjne with hlt | hlt
      · have hle : cut j₂.1 ≤ cut (j₁.1 + 1) :=
          max_le_max_left B (iterSqrt_le_of_le (by omega))
        omega
      · have hle : cut j₁.1 ≤ cut (j₂.1 + 1) :=
          max_le_max_left B (iterSqrt_le_of_le (by omega))
        omega
  refine ⟨ι, inferInstance, inferInstance, P, r, ?_, ?_, hdisj_i, ?_, ?_, ?_⟩
  · -- card ι
    have hsm_sub : smallPrimes ⊆ Finset.Icc 5 K₀ := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ico] at hp
      have hnot_big : lo - 1 ≤ K₀ := by
        by_contra hbig
        have hBeq : B = lo - 1 := max_eq_left (by omega)
        have : min hi (B + 1) ≤ lo := min_le_of_right_le (by omega)
        omega
      have hBeqK : B = K₀ := max_eq_right hnot_big
      exact Finset.mem_Icc.mpr ⟨le_trans hlo5 hp.1.1, by omega⟩
    have hsm_card : Fintype.card {p : ℕ // p ∈ smallPrimes} ≤ K₀ := by
      rw [Fintype.card_coe]
      calc smallPrimes.card ≤ (Finset.Icc 5 K₀).card := Finset.card_le_card hsm_sub
        _ = K₀ + 1 - 5 := Nat.card_Icc 5 K₀
        _ ≤ K₀ := by omega
    simp only [ι, Fintype.card_sum, Fintype.card_fin]
    dsimp [J, hi1]
    omega
  · -- prime and range
    intro i p hp
    rcases i with ⟨q, hq⟩ | j
    · simp only [P, Sum.elim_inl, Finset.mem_singleton] at hp
      subst hp
      rw [Finset.mem_filter, Finset.mem_Ico] at hq
      exact ⟨hq.2, hq.1.1, lt_of_lt_of_le hq.1.2 (min_le_left _ _), le_trans hlo5 hq.1.1⟩
    · simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp
      have hcut_lo : lo ≤ cut (j.1 + 1) + 1 := by
        have hB_lo : lo - 1 ≤ B := le_max_left _ _
        have hc : B ≤ cut (j.1 + 1) := le_max_left _ _
        omega
      have hcut_hi : cut j.1 + 1 ≤ hi := by
        have hcB : cut (j.1 + 1) < cut j.1 := by omega
        have hnot : ¬ iterSqrt j.1 hi1 ≤ B := by
          intro hle
          have h1' : cut j.1 = B := max_eq_left hle
          have h2' : cut (j.1 + 1) = B := max_eq_left ((iterSqrt_antitone hi1 j.1).trans hle)
          omega
        have hcut_eq : cut j.1 = iterSqrt j.1 hi1 := max_eq_right (Nat.le_of_not_ge hnot)
        have hj_le : iterSqrt j.1 hi1 ≤ hi1 := iterSqrt_le_of_le (Nat.zero_le _)
        have hhi5 : 5 ≤ hi := le_trans hlo5 hlohi
        have hhi1_eq : hi1 = hi - 1 := max_eq_right (by omega)
        omega
      exact ⟨hp.2, by omega, by omega, by omega⟩
  · -- coverage
    intro p hp hpp
    rw [Finset.mem_Ico] at hp
    by_cases hpB : p ≤ B
    · refine ⟨Sum.inl ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.1, lt_min hp.2 (by omega)⟩, hpp⟩⟩, ?_⟩
      simp [P]
    · have hp_gt_B : B < p := Nat.lt_of_not_ge hpB
      have hcut0 : p < cut 0 + 1 := by
        have hhi1 : p ≤ hi1 := by simp only [hi1]; omega
        have h0 : iterSqrt 0 hi1 ≤ cut 0 := le_max_right _ _
        change hi1 ≤ cut 0 at h0
        omega
      have hcutJ : cut J ≤ B := by
        have hterm := iterSqrt_terminates hi1
        have hBK : 1 ≤ B := le_trans (by omega : 1 ≤ 100) (hK100.trans (le_max_right _ _))
        exact max_le le_rfl (hterm.trans hBK)
      have hcutJp : cut J + 1 ≤ p := by omega
      obtain ⟨j, hj, h1, h2⟩ := nat_interval_cut_cover cut p J hcutJp hcut0
      exact ⟨Sum.inr ⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hpp⟩⟩
  · -- tail bound
    rw [Fintype.sum_sum_type]
    have hsm_tail :
        ∑ q : {p : ℕ // p ∈ smallPrimes},
          (∑ p ∈ P (Sum.inl q), 1 / (p : ℝ)) ^ (2 * r (Sum.inl q) + 1) /
            ((2 * r (Sum.inl q) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inl q), (1 - 1 / (p : ℝ))) ≤ 1 / 4000000000000 := by
      have hterm_sm : ∀ q : {p : ℕ // p ∈ smallPrimes},
          (∑ p ∈ P (Sum.inl q), 1 / (p : ℝ)) ^ (2 * r (Sum.inl q) + 1) /
            ((2 * r (Sum.inl q) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inl q), (1 - 1 / (p : ℝ))) ≤
          (1 / 1000000000000000 : ℝ) * (1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1))) := by
        intro q
        have hq_mem := q.2
        rw [Finset.mem_filter, Finset.mem_Ico] at hq_mem
        have hq5 : 5 ≤ q.1 := le_trans hlo5 hq_mem.1.1
        have hq5r : (5 : ℝ) ≤ q.1 := by exact_mod_cast hq5
        simp only [P, r, Sum.elim_inl, Finset.sum_singleton, Finset.prod_singleton]
        norm_num only [Nat.reduceMul, Nat.reduceAdd]
        have hq0 : (q.1 : ℝ) ≠ 0 := by linarith
        have hqm1 : (q.1 : ℝ) - 1 ≠ 0 := by linarith
        have h1mq : 1 - 1 / (q.1 : ℝ) = ((q.1 : ℝ) - 1) / q.1 := by field_simp [hq0]
        rw [h1mq]
        have hfact : ((Nat.factorial 13 : ℕ) : ℝ) = 6227020800 := by norm_num [Nat.factorial]
        have hdiv_eq : (1 / (q.1 : ℝ)) ^ 13 / 6227020800 / (((q.1 : ℝ) - 1) / q.1) =
            (1 / ((q.1 : ℝ) ^ 11 * 6227020800)) * (1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1))) := by
          field_simp [hq0, hqm1]
        rw [hdiv_eq]
        have hpos_term : 0 ≤ 1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1)) := by
          have : 0 < (q.1 : ℝ) * ((q.1 : ℝ) - 1) := by nlinarith
          exact div_nonneg zero_le_one this.le
        apply mul_le_mul_of_nonneg_right _ hpos_term
        have hq11 : (5 : ℝ) ^ 11 ≤ (q.1 : ℝ) ^ 11 := pow_le_pow_left₀ (by positivity) hq5r 11
        have hden : (1000000000000000 : ℝ) ≤ (q.1 : ℝ) ^ 11 * 6227020800 := by nlinarith
        exact one_div_le_one_div_of_le (by norm_num) hden
      calc ∑ q : {p : ℕ // p ∈ smallPrimes},
              (∑ p ∈ P (Sum.inl q), 1 / (p : ℝ)) ^ (2 * r (Sum.inl q) + 1) /
                ((2 * r (Sum.inl q) + 1).factorial : ℝ) /
                (∏ p ∈ P (Sum.inl q), (1 - 1 / (p : ℝ)))
          ≤ ∑ q : {p : ℕ // p ∈ smallPrimes},
              (1 / 1000000000000000 : ℝ) * (1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1))) :=
            Finset.sum_le_sum (fun q _ => hterm_sm q)
        _ = (1 / 1000000000000000 : ℝ) * ∑ p ∈ smallPrimes, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.univ_eq_attach]
            exact Finset.sum_attach smallPrimes (fun p => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        _ ≤ (1 / 1000000000000000 : ℝ) * (1 / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply sum_inv_mul_sub_one_le
            intro p hp
            rw [Finset.mem_filter, Finset.mem_Ico] at hp
            exact le_trans hlo5 hp.1.1
        _ ≤ 1 / 4000000000000 := by norm_num
    have hlg_tail :
        ∑ j : Fin J,
          (∑ p ∈ P (Sum.inr j), 1 / (p : ℝ)) ^ (2 * r (Sum.inr j) + 1) /
            ((2 * r (Sum.inr j) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inr j), (1 - 1 / (p : ℝ))) ≤ 1 / 4000000000000 := by
      have hterm_lg : ∀ j : Fin J,
          (∑ p ∈ P (Sum.inr j), 1 / (p : ℝ)) ^ (2 * r (Sum.inr j) + 1) /
            ((2 * r (Sum.inr j) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inr j), (1 - 1 / (p : ℝ))) ≤
          (1 / 10000000000000 : ℝ) * (9 / 16 : ℝ) ^ j.1 := by
        intro j
        simp only [P, r, Sum.elim_inr]
        have hsum_le : ∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            (1 : ℝ) / p ≤ 3 / 4 := by
          apply hMK (cut (j.1 + 1)) (cut j.1)
            (le_trans (le_max_right _ _) (le_max_left _ _))
          · exact max_le_max_left B (iterSqrt_antitone hi1 j.1)
          · have hlt : iterSqrt j.1 hi1 < (iterSqrt (j.1 + 1) hi1 + 1) ^ 2 :=
              iterSqrt_lt_succ_sq hi1 j.1
            have h1 : B ≤ (cut (j.1 + 1) + 1) ^ 2 := by
              have hc : B ≤ cut (j.1 + 1) := le_max_left _ _
              nlinarith
            have h2 : iterSqrt j.1 hi1 ≤ (cut (j.1 + 1) + 1) ^ 2 := by
              have hc : iterSqrt (j.1 + 1) hi1 ≤ cut (j.1 + 1) := le_max_right _ _
              have : (iterSqrt (j.1 + 1) hi1 + 1) ^ 2 ≤ (cut (j.1 + 1) + 1) ^ 2 :=
                Nat.pow_le_pow_left (by omega) 2
              omega
            exact max_le h1 h2
        have hsum_nonneg : 0 ≤ ∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            (1 : ℝ) / p := Finset.sum_nonneg (fun _ _ => by positivity)
        have hw_mem : ∀ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 := by
          intro p hp
          have hp_pos : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
          exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact hp_pos⟩
        have hprod_ge : 1 / 4 ≤ ∏ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            (1 - (1 : ℝ) / p) := by
          have := one_sub_sum_le_prod_one_sub _ _ hw_mem
          linarith
        have hnum : (∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            (1 : ℝ) / p) ^ (2 * (7 + j.1) + 1) ≤ (3 / 4 : ℝ) ^ (15 + 2 * j.1) := by
          have heq : 2 * (7 + j.1) + 1 = 15 + 2 * j.1 := by ring
          rw [heq]
          exact pow_le_pow_left₀ hsum_nonneg hsum_le _
        have hfact_ge : ((Nat.factorial 15 : ℕ) : ℝ) ≤ ((Nat.factorial (2 * (7 + j.1) + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hfact_pos : (0 : ℝ) < ((Nat.factorial 15 : ℕ) : ℝ) := by positivity
        have hpow_eq : (3 / 4 : ℝ) ^ (15 + 2 * j.1) = (3 / 4 : ℝ) ^ 15 * (9 / 16 : ℝ) ^ j.1 := by
          rw [pow_add, pow_mul]
          norm_num
        have hdiv1 : (∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            (1 : ℝ) / p) ^ (2 * (7 + j.1) + 1) / ((Nat.factorial (2 * (7 + j.1) + 1) : ℕ) : ℝ) /
            (∏ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
            ((3 / 4 : ℝ) ^ 15 * (9 / 16 : ℝ) ^ j.1) / (Nat.factorial 15 : ℝ) / (1 / 4) := by
          have hnum_div : (∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
              (1 : ℝ) / p) ^ (2 * (7 + j.1) + 1) / ((Nat.factorial (2 * (7 + j.1) + 1) : ℕ) : ℝ) ≤
              ((3 / 4 : ℝ) ^ 15 * (9 / 16 : ℝ) ^ j.1) / (Nat.factorial 15 : ℝ) := by
            rw [← hpow_eq]
            exact div_le_div₀ (by positivity) hnum hfact_pos hfact_ge
          calc _ ≤ ((3 / 4 : ℝ) ^ 15 * (9 / 16 : ℝ) ^ j.1) / (Nat.factorial 15 : ℝ) /
                  (∏ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) :=
                div_le_div_of_nonneg_right hnum_div (by linarith)
            _ ≤ ((3 / 4 : ℝ) ^ 15 * (9 / 16 : ℝ) ^ j.1) / (Nat.factorial 15 : ℝ) / (1 / 4) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod_ge
        have hconst : (3 / 4 : ℝ) ^ 15 / (Nat.factorial 15 : ℝ) / (1 / 4) ≤ 1 / 10000000000000 := by
          norm_num [Nat.factorial]
        calc _ ≤ ((3 / 4 : ℝ) ^ 15 * (9 / 16 : ℝ) ^ j.1) / (Nat.factorial 15 : ℝ) / (1 / 4) := hdiv1
          _ = ((3 / 4 : ℝ) ^ 15 / (Nat.factorial 15 : ℝ) / (1 / 4)) * (9 / 16 : ℝ) ^ j.1 := by ring
          _ ≤ (1 / 10000000000000 : ℝ) * (9 / 16 : ℝ) ^ j.1 :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
      calc ∑ j : Fin J,
              (∑ p ∈ P (Sum.inr j), 1 / (p : ℝ)) ^ (2 * r (Sum.inr j) + 1) /
                ((2 * r (Sum.inr j) + 1).factorial : ℝ) /
                (∏ p ∈ P (Sum.inr j), (1 - 1 / (p : ℝ)))
          ≤ ∑ j : Fin J, (1 / 10000000000000 : ℝ) * (9 / 16 : ℝ) ^ j.1 :=
            Finset.sum_le_sum (fun j _ => hterm_lg j)
        _ = (1 / 10000000000000 : ℝ) * ∑ j ∈ Finset.range J, (9 / 16 : ℝ) ^ j := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
        _ ≤ (1 / 10000000000000 : ℝ) * (16 / 7) :=
            mul_le_mul_of_nonneg_left (sum_geom_nine_sixteenth_le J) (by norm_num)
        _ ≤ 1 / 4000000000000 := by norm_num
    exact (add_le_add hsm_tail hlg_tail).trans (by norm_num)
  · -- selectedProduct bound
    intro f hf
    rw [mem_choices] at hf
    unfold selectedProduct
    have hdisj_f : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (f i₁) (f i₂) := by
      intro i₁ i₂ hne
      exact (hdisj_i hne).mono (hf i₁).1 (hf i₂).1
    have hprod_split : (∏ p ∈ selected f, p) = ∏ i : ι, ∏ p ∈ f i, p := by
      unfold selected
      exact Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hdisj_f i₁ i₂ hne)
    rw [hprod_split, Nat.cast_prod, Fintype.prod_sum_type]
    have hsm_prod : (∏ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ))) ≤ Cfin := by
      have hterm : ∀ q : {p : ℕ // p ∈ smallPrimes},
          (∏ p ∈ f (Sum.inl q), (p : ℝ)) ≤ (q.1 : ℝ) ^ 13 := by
        intro q
        have hsub : f (Sum.inl q) ⊆ {q.1} := (hf (Sum.inl q)).1
        have hcard : (f (Sum.inl q)).card ≤ 13 := by
          simpa [r] using (hf (Sum.inl q)).2
        have hle1 : (∏ p ∈ f (Sum.inl q), (p : ℝ)) ≤ (q.1 : ℝ) ^ (f (Sum.inl q)).card := by
          have : ∀ p ∈ f (Sum.inl q), (p : ℝ) ≤ (q.1 : ℝ) := fun p hp => by
            rw [Finset.mem_singleton.mp (hsub hp)]
          calc ∏ p ∈ f (Sum.inl q), (p : ℝ)
              ≤ ∏ _p ∈ f (Sum.inl q), (q.1 : ℝ) :=
                finset_prod_le_prod_real _ _ _ (fun _ _ => by positivity) this
            _ = (q.1 : ℝ) ^ (f (Sum.inl q)).card := by simp
        have hq1 : (1 : ℝ) ≤ q.1 := by
          have := (Finset.mem_filter.mp q.2).2.one_lt
          exact_mod_cast this.le
        exact hle1.trans (pow_le_pow_right₀ hq1 hcard)
      have hprod_sm : (∏ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ))) ≤
          ∏ q : {p : ℕ // p ∈ smallPrimes}, (q.1 : ℝ) ^ 13 :=
        finset_prod_le_prod_real _ _ _ (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
          (fun q _ => hterm q)
      have hsub_K : smallPrimes ⊆ (Finset.Icc 5 K₀).filter Nat.Prime := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Ico] at hp
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hnot_big : lo - 1 ≤ K₀ := by
          by_contra hbig
          have hBeq : B = lo - 1 := max_eq_left (by omega)
          have : min hi (B + 1) ≤ lo := min_le_of_right_le (by omega)
          omega
        have hBeqK : B = K₀ := max_eq_right hnot_big
        exact ⟨⟨le_trans hlo5 hp.1.1, by omega⟩, hp.2⟩
      calc _ ≤ ∏ q : {p : ℕ // p ∈ smallPrimes}, (q.1 : ℝ) ^ 13 := hprod_sm
        _ = ∏ p ∈ smallPrimes, (p : ℝ) ^ 13 := by
            rw [Finset.univ_eq_attach]
            exact Finset.prod_attach smallPrimes (fun p => (p : ℝ) ^ 13)
        _ ≤ Cfin := by
            have hprod_split_K : Cfin =
                (∏ p ∈ smallPrimes, (p : ℝ) ^ 13) *
                  (∏ p ∈ ((Finset.Icc 5 K₀).filter Nat.Prime \ smallPrimes), (p : ℝ) ^ 13) := by
              have hs := Finset.prod_sdiff (f := fun p : ℕ => (p : ℝ) ^ 13) hsub_K
              exact hs.symm.trans (mul_comm _ _)
            have hge1 : 1 ≤ ∏ p ∈ ((Finset.Icc 5 K₀).filter Nat.Prime \ smallPrimes), (p : ℝ) ^ 13 := by
              apply one_le_finset_prod_real
              intro p hp
              have hp_mem := (Finset.mem_sdiff.mp hp).1
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.one_lt.le
              exact one_le_pow₀ hp1
            have hnn_sm : 0 ≤ ∏ p ∈ smallPrimes, (p : ℝ) ^ 13 :=
              Finset.prod_nonneg (fun _ _ => by positivity)
            calc ∏ p ∈ smallPrimes, (p : ℝ) ^ 13
                = (∏ p ∈ smallPrimes, (p : ℝ) ^ 13) * 1 := (mul_one _).symm
              _ ≤ (∏ p ∈ smallPrimes, (p : ℝ) ^ 13) *
                    (∏ p ∈ ((Finset.Icc 5 K₀).filter Nat.Prime \ smallPrimes), (p : ℝ) ^ 13) :=
                  mul_le_mul_of_nonneg_left hge1 hnn_sm
              _ = Cfin := hprod_split_K.symm
    have hlg_prod : (∏ j : Fin J, (∏ p ∈ f (Sum.inr j), (p : ℝ))) ≤ (hi : ℝ) ^ (34 : ℕ) := by
      have hterm : ∀ j : Fin J,
          (∏ p ∈ f (Sum.inr j), (p : ℝ)) ≤
            ((hi : ℝ) ^ ((1 / 2 : ℝ) ^ j.1)) ^ (15 + 2 * j.1) := by
        intro j
        by_cases hne : (f (Sum.inr j)).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          have hp₀_mem := (hf (Sum.inr j)).1 hp₀
          simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp₀_mem
          have hB_lt : B < cut j.1 := by
            have hc : B ≤ cut (j.1 + 1) := le_max_left _ _
            omega
          have hcut_eq : cut j.1 = iterSqrt j.1 hi1 :=
            max_eq_right (Nat.le_of_not_ge (fun h => by simp [cut, max_eq_left h] at hB_lt))
          have hi1_le_hi : (hi1 : ℝ) ≤ hi := by
            have : 5 ≤ hi := le_trans hlo5 hlohi
            exact_mod_cast (show max 1 (hi - 1) ≤ hi by omega)
          have hple : ∀ p ∈ f (Sum.inr j), (p : ℝ) ≤ (hi : ℝ) ^ ((1 / 2 : ℝ) ^ j.1) := by
            intro p hp
            have hpmem := (hf (Sum.inr j)).1 hp
            simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hpmem
            have hp_cut : (p : ℝ) ≤ iterSqrt j.1 hi1 := by
              rw [← hcut_eq]
              exact_mod_cast (by omega : p ≤ cut j.1)
            calc (p : ℝ) ≤ iterSqrt j.1 hi1 := hp_cut
              _ ≤ (hi1 : ℝ) ^ ((1 / 2 : ℝ) ^ j.1) := iterSqrt_real_le j.1
              _ ≤ (hi : ℝ) ^ ((1 / 2 : ℝ) ^ j.1) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hi1_le_hi (by positivity)
          have hprod_le : (∏ p ∈ f (Sum.inr j), (p : ℝ)) ≤
              ((hi : ℝ) ^ ((1 / 2 : ℝ) ^ j.1)) ^ (f (Sum.inr j)).card := by
            calc ∏ p ∈ f (Sum.inr j), (p : ℝ)
                ≤ ∏ _p ∈ f (Sum.inr j), (hi : ℝ) ^ ((1 / 2 : ℝ) ^ j.1) :=
                  finset_prod_le_prod_real _ _ _ (fun _ _ => by positivity) hple
              _ = _ := by simp
          have hhi_ge1 : (1 : ℝ) ≤ (hi : ℝ) ^ ((1 / 2 : ℝ) ^ j.1) := by
            have : (1 : ℝ) ≤ hi := by exact_mod_cast (le_trans (by decide : 1 ≤ 5) (le_trans hlo5 hlohi))
            exact Real.one_le_rpow this (by positivity)
          have hcard : (f (Sum.inr j)).card ≤ 15 + 2 * j.1 := by
            have hc := (hf (Sum.inr j)).2
            simp only [r, Sum.elim_inr] at hc
            omega
          exact hprod_le.trans (pow_le_pow_right₀ hhi_ge1 hcard)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
          have : (1 : ℝ) ≤ (hi : ℝ) ^ ((1 / 2 : ℝ) ^ j.1) := by
            have : (1 : ℝ) ≤ hi := by exact_mod_cast (le_trans (by decide : 1 ≤ 5) (le_trans hlo5 hlohi))
            exact Real.one_le_rpow this (by positivity)
          exact one_le_pow₀ this
      have hprod_rpow : (∏ j : Fin J, (∏ p ∈ f (Sum.inr j), (p : ℝ))) ≤
          ∏ j : Fin J, (hi : ℝ) ^ ((15 + 2 * (j.1 : ℝ)) * (1 / 2 : ℝ) ^ j.1) := by
        apply finset_prod_le_prod_real
        · intro j _; exact Finset.prod_nonneg (fun _ _ => by positivity)
        · intro j _
          have h1 := hterm j
          have hhi0 : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
          have heq : ((hi : ℝ) ^ ((1 / 2 : ℝ) ^ j.1)) ^ (15 + 2 * j.1) =
              (hi : ℝ) ^ ((15 + 2 * (j.1 : ℝ)) * (1 / 2 : ℝ) ^ j.1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hhi0]
            congr 1; push_cast; ring
          exact h1.trans_eq heq
      have hhipos : (0 : ℝ) < hi := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 5) (le_trans hlo5 hlohi))
      rw [← Real.rpow_sum_of_pos hhipos] at hprod_rpow
      have hsum34 : ∑ j : Fin J, (15 + 2 * (j.1 : ℝ)) * (1 / 2 : ℝ) ^ j.1 ≤ 34 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (15 + 2 * (j : ℝ)) * (1 / 2 : ℝ) ^ j) J]
        exact sum_linear_half_pow_le J
      have hhi1 : (1 : ℝ) ≤ hi := by
        exact_mod_cast (le_trans (by decide : 1 ≤ 5) (le_trans hlo5 hlohi))
      calc _ ≤ (hi : ℝ) ^ (∑ j : Fin J, (15 + 2 * (j.1 : ℝ)) * (1 / 2 : ℝ) ^ j.1) := hprod_rpow
        _ ≤ (hi : ℝ) ^ (34 : ℝ) := Real.rpow_le_rpow_of_exponent_le hhi1 hsum34
        _ = (hi : ℝ) ^ (34 : ℕ) := Real.rpow_natCast (hi : ℝ) 34
    have hsm_nn : 0 ≤ ∏ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ)) :=
      Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    have hlg_nn : 0 ≤ ∏ j : Fin J, (∏ p ∈ f (Sum.inr j), (p : ℝ)) :=
      Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    simp only [Nat.cast_prod] at hsm_prod hlg_prod hsm_nn hlg_nn ⊢
    exact mul_le_mul hsm_prod hlg_prod hlg_nn hCfin_pos.le

end PrimeBlocks

section ChenSieveSetup

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple AnalyticNumberTheory.Sieve

noncomputable def prodPrimesIco (lo hi : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, p

private lemma squarefree_finset_prod_of_prime (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : Nat.Prime a := hs a (Finset.mem_insert_self a s)
    have hsq : Squarefree (∏ p ∈ s, p) := ih (fun _ hp => hs _ (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right (fun x hx => ?_)
      have hx_p := hs x (Finset.mem_insert_of_mem hx)
      exact (Nat.coprime_primes ha hx_p).mpr (fun h => has (h ▸ hx))
    exact Nat.squarefree_mul_iff.mpr ⟨hcop, ha.squarefree, hsq⟩

lemma prodPrimesIco_squarefree (lo hi : ℕ) : Squarefree (prodPrimesIco lo hi) :=
  squarefree_finset_prod_of_prime _ (fun _ hp => (Finset.mem_filter.mp hp).2)

lemma prodPrimesIco_ne_zero (lo hi : ℕ) : prodPrimesIco lo hi ≠ 0 := by
  unfold prodPrimesIco
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => (Finset.mem_filter.mp hp).2.ne_zero)

private lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q ↔ ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    simp

lemma mem_primeFactors_prodPrimesIco {lo hi p : ℕ}
    (hp : p ∈ (prodPrimesIco lo hi).primeFactors) :
    Nat.Prime p ∧ lo ≤ p ∧ p < hi := by
  have h1 : p ∈ (Finset.Ico lo hi).filter Nat.Prime := by
    unfold prodPrimesIco at hp
    have hnd : ∀ q ∈ (Finset.Ico lo hi).filter Nat.Prime, Nat.Prime q :=
      fun q hq => (Finset.mem_filter.mp hq).2
    have hprod_ne : (∏ q ∈ (Finset.Ico lo hi).filter Nat.Prime, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq => (hnd q hq).ne_zero)
    have hpf := (Nat.mem_primeFactors_of_ne_zero hprod_ne).mp hp
    have hpr : p.Prime := hpf.1
    obtain ⟨q, hq, hpdq⟩ := (prime_dvd_finset_prod_iff hpr _).mp hpf.2
    have hqp := (Nat.prime_dvd_prime_iff_eq hpr (hnd q hq)).mp hpdq
    rwa [hqp]
  rw [Finset.mem_filter, Finset.mem_Ico] at h1
  exact ⟨h1.2, h1.1.1, h1.1.2⟩

lemma mem_primeFactors_prodPrimesIco_mpr {lo hi p : ℕ}
    (hp : Nat.Prime p) (hlo : lo ≤ p) (hhi : p < hi) :
    p ∈ (prodPrimesIco lo hi).primeFactors := by
  unfold prodPrimesIco
  have hmem : p ∈ (Finset.Ico lo hi).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hp⟩
  exact Nat.mem_primeFactors.mpr ⟨hp, Finset.dvd_prod_of_mem _ hmem,
    Finset.prod_ne_zero_iff.mpr (fun q hq => (Finset.mem_filter.mp hq).2.ne_zero)⟩

lemma prodPrimesIco_coprime_six {lo hi : ℕ} (hlo5 : 5 ≤ lo) :
    Nat.Coprime (prodPrimesIco lo hi) 6 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let g := Nat.gcd (prodPrimesIco lo hi) 6
  have hgt : 1 < g :=
    Nat.lt_of_le_of_ne (Nat.gcd_pos_of_pos_right _ (by decide)) (Ne.symm hne)
  have hmin : g.minFac.Prime := g.minFac_prime hgt.ne'
  have hdvd : g.minFac ∣ g := Nat.minFac_dvd g
  have hd1 : g.minFac ∣ prodPrimesIco lo hi := hdvd.trans (Nat.gcd_dvd_left _ _)
  have hd6 : g.minFac ∣ 6 := hdvd.trans (Nat.gcd_dvd_right _ _)
  have hm := mem_primeFactors_prodPrimesIco
    (Nat.mem_primeFactors.mpr ⟨hmin, hd1, prodPrimesIco_ne_zero lo hi⟩)
  have hle6 : g.minFac ≤ 6 := Nat.le_of_dvd (by decide) hd6
  have hge5 : 5 ≤ g.minFac := le_trans hlo5 hm.2.1
  rcases (by omega : g.minFac = 5 ∨ g.minFac = 6) with h5 | h6
  · rw [h5] at hd6; norm_num at hd6
  · exact absurd (h6 ▸ hmin) (by decide)

lemma coprime_prodPrimesIco_iff {lo hi q : ℕ} (hq : 0 < q) :
    Nat.Coprime q (prodPrimesIco lo hi) ↔
      ∀ p ∈ Finset.Ico lo hi, Nat.Prime p → ¬ p ∣ q := by
  constructor
  · intro hcop p hp hpp hpd
    have hpd2 : p ∣ prodPrimesIco lo hi :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpp⟩)
    exact hpp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd hpd2)
  · intro hall
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let g := Nat.gcd q (prodPrimesIco lo hi)
    have hgt : 1 < g :=
      Nat.lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ hq) (Ne.symm hne)
    have hmin : g.minFac.Prime := g.minFac_prime hgt.ne'
    have hdvd : g.minFac ∣ g := Nat.minFac_dvd g
    have hdq : g.minFac ∣ q := hdvd.trans (Nat.gcd_dvd_left _ _)
    have hdp : g.minFac ∣ prodPrimesIco lo hi := hdvd.trans (Nat.gcd_dvd_right _ _)
    have hm := mem_primeFactors_prodPrimesIco
      (Nat.mem_primeFactors.mpr ⟨hmin, hdp, prodPrimesIco_ne_zero lo hi⟩)
    exact hall g.minFac (Finset.mem_Ico.mpr ⟨hm.2.1, hm.2.2⟩) hm.1 hdq

noncomputable def totientNu : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else 1 / (n.totient : ℝ)
  map_zero' := by simp

lemma totientNu_isMultiplicative : totientNu.IsMultiplicative := by
  refine ⟨by simp [totientNu], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · simp [totientNu, hm]
  by_cases hn : n = 0
  · simp [totientNu, hn]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [totientNu, ArithmeticFunction.coe_mk, hm, hn, hmn0, ↓reduceIte]
  rw [Nat.totient_mul hmn, Nat.cast_mul]
  ring

lemma totientNu_prime {p : ℕ} (hp : Nat.Prime p) :
    totientNu p = 1 / ((p : ℝ) - 1) := by
  simp only [totientNu, ArithmeticFunction.coe_mk, hp.ne_zero, ↓reduceIte,
    Nat.totient_prime hp]
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]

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
    rw [totientNu_prime hp]
    have hpf := mem_primeFactors_prodPrimesIco
      (Nat.mem_primeFactors.mpr ⟨hp, hdvd, prodPrimesIco_ne_zero lo hi⟩)
    have hden : 0 < (p : ℝ) - 1 := by
      have hp2 : (2 : ℝ) < p := by exact_mod_cast (by omega : 2 < p)
      linarith
    exact div_pos one_pos hden
  nu_lt_one_of_prime := fun p hp hdvd => by
    rw [totientNu_prime hp]
    have hpf := mem_primeFactors_prodPrimesIco
      (Nat.mem_primeFactors.mpr ⟨hp, hdvd, prodPrimesIco_ne_zero lo hi⟩)
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    rw [div_lt_one (by linarith)]
    linarith

lemma totientSieve_hasDimOne :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ lo hi : ℕ, (hlo : 5 ≤ lo) →
      HasDimensionOneLocalProductBound (totientSieve lo hi hlo) K := by
  obtain ⟨K0, _, hB⟩ :=
    RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 K0, le_max_left _ _, ?_⟩
  intro lo hi hlo z₁ z₂ hz₁ hz₁₂
  let s : Finset ℕ := (totientSieve lo hi hlo).prodPrimes.primeFactors.filter
    (fun (p : ℕ) => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂)
  have hs_p : ∀ p ∈ s, Nat.Prime p ∧ 2 < p := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hpm := mem_primeFactors_prodPrimesIco hmem.1
    exact ⟨hpm.1, by omega⟩
  have hs_int : ∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂ := fun p hp =>
    (Finset.mem_filter.mp hp).2
  have hprod_eq : (∏ p ∈ (totientSieve lo hi hlo).prodPrimes.primeFactors.filter
      (fun (p : ℕ) => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - (totientSieve lo hi hlo).nu p)⁻¹) =
      ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp_prime := (hs_p p hp).1
    dsimp [totientSieve]
    rw [totientNu_prime hp_prime]
  change (∏ p ∈ (totientSieve lo hi hlo).prodPrimes.primeFactors.filter
      (fun (p : ℕ) => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - (totientSieve lo hi hlo).nu p)⁻¹) ≤ _
  rw [hprod_eq]
  have hbound := hB s hs_p z₁ z₂ hz₁ hz₁₂ hs_int
  have hlog_nn : 0 ≤ Real.log z₂ / Real.log z₁ := by
    have hz1_pos : 0 < Real.log z₁ := Real.log_pos (by linarith)
    have hz2_pos : 0 < Real.log z₂ := Real.log_pos (by linarith)
    exact div_nonneg hz2_pos.le hz1_pos.le
  have hK : 1 + K0 / Real.log z₁ ≤ 1 + max 2 K0 / Real.log z₁ := by
    have hz1_pos : 0 < Real.log z₁ := Real.log_pos (by linarith)
    gcongr
    exact le_max_right _ _
  exact hbound.trans (mul_le_mul_of_nonneg_left hK hlog_nn)

def isE3 (z y q : ℕ) : Prop :=
  ∃ p1 p2 p3 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ Nat.Prime p3 ∧
    z ≤ p1 ∧ p1 ≤ y ∧ y < p2 ∧ p2 ≤ p3 ∧ q = p1 * p2 * p3

private lemma list_prod_ge_pow (l : List ℕ) (b : ℕ) (hb : ∀ p ∈ l, b ≤ p) :
    b ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hb a (by simp)) (ih (fun p hp => hb p (by simp [hp])))

private lemma list_sublist_prod_dvd :
    ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ → l₁.prod ∣ l₂.prod := by
  intro l₁ l₂ h
  induction h with
  | slnil => simp
  | cons a _ ih => exact Nat.dvd_trans ih (dvd_mul_left _ _)
  | cons_cons a _ ih => simpa [List.prod_cons] using mul_dvd_mul_left a ih

private lemma primeFactorsList_nodup_of_squarefree {q : ℕ} (hqpos : 0 < q) (hsq : Squarefree q) :
    q.primeFactorsList.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro p
  by_contra hlt
  have h2 : 2 ≤ q.primeFactorsList.count p := by omega
  have hmem : p ∈ q.primeFactorsList := List.count_pos_iff.mp (by omega)
  have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hmem
  have hp2 : p * p ∣ q := by
    have hsub : [p, p].Sublist q.primeFactorsList := by
      have hl : (List.replicate 2 p).Sublist q.primeFactorsList :=
        List.replicate_sublist_iff.mpr h2
      simpa using hl
    have hd := list_sublist_prod_dvd hsub
    rw [Nat.prod_primeFactorsList hqpos.ne'] at hd
    simpa [List.prod_cons, List.prod_nil, mul_one] using hd
  exact hpr.not_isUnit (hsq p hp2)

lemma chen_pointwise_lower {M z y q : ℕ}
    (hyM : M + 2 < (y + 1) ^ 3)
    (hzM : M + 2 < z * (y + 1) ^ 3) (hqle : q ≤ M + 2) (hqpos : 0 < q)
    (hsq : Squarefree q) (hcop6 : Nat.Coprime q 6)
    (hrough : ∀ p ∈ Finset.Ico 5 z, Nat.Prime p → ¬ p ∣ q) :
    (if _ : ∀ p ∈ Finset.Ico 5 z, Nat.Prime p → ¬ p ∣ q then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * ∑ p1 ∈ (Finset.Icc z y).filter Nat.Prime,
          (if p1 ∣ q then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) * (if isE3 z y q then (1 : ℝ) else 0) ≤
      if q.primeFactorsList.length ≤ 2 then (1 : ℝ) else 0 := by
  have hdite1 : (if _ : ∀ p ∈ Finset.Ico 5 z, Nat.Prime p → ¬ p ∣ q then (1 : ℝ) else 0) = 1 := by
    split_ifs; rfl
  rw [hdite1]
  by_cases hlen : q.primeFactorsList.length ≤ 2
  · simp only [hlen, ↓reduceIte]
    have hsum_nn : 0 ≤ ∑ p1 ∈ (Finset.Icc z y).filter Nat.Prime,
        (if p1 ∣ q then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hE_nn : 0 ≤ (if isE3 z y q then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    linarith
  · simp only [hlen, ↓reduceIte]
    have hlen3 : 3 ≤ q.primeFactorsList.length := by omega
    have hmem_ge : ∀ p ∈ q.primeFactorsList, z ≤ p ∧ Nat.Prime p := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactorsList hp
      have hpd : p ∣ q := Nat.dvd_of_mem_primeFactorsList hp
      have hp5 : 5 ≤ p := by
        by_contra hlt
        have hp_le4 : p ≤ 4 := by omega
        rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl | rfl | rfl
        · exact absurd hpr (by decide)
        · exact absurd hpr (by decide)
        · exact hpr.not_dvd_one (hcop6 ▸ Nat.dvd_gcd hpd (by decide : 2 ∣ 6))
        · exact hpr.not_dvd_one (hcop6 ▸ Nat.dvd_gcd hpd (by decide : 3 ∣ 6))
        · exact absurd hpr (by decide)
      have hpz : z ≤ p := by
        by_contra hlt
        exact hrough p (Finset.mem_Ico.mpr ⟨hp5, by omega⟩) hpr hpd
      exact ⟨hpz, hpr⟩
    have hnodup : q.primeFactorsList.Nodup := primeFactorsList_nodup_of_squarefree hqpos hsq
    have hprod_eq : q.primeFactorsList.prod = q := Nat.prod_primeFactorsList hqpos.ne'
    let mids := q.primeFactorsList.filter (fun p => decide (p ≤ y))
    have hmids_ne : mids ≠ [] := by
      intro hemp
      have hall_gt : ∀ p ∈ q.primeFactorsList, y + 1 ≤ p := by
        intro p hp
        by_contra hle
        have hmem : p ∈ mids := List.mem_filter.mpr ⟨hp, decide_eq_true (by omega)⟩
        rw [hemp] at hmem
        simp at hmem
      have hprod_ge : (y + 1) ^ q.primeFactorsList.length ≤ q.primeFactorsList.prod :=
        list_prod_ge_pow q.primeFactorsList (y + 1) hall_gt
      have hpow3 : (y + 1) ^ 3 ≤ (y + 1) ^ q.primeFactorsList.length :=
        Nat.pow_le_pow_right (by omega) hlen3
      omega
    have hmids_sub : mids.toFinset ⊆ (Finset.Icc z y).filter Nat.Prime := by
      intro p hp
      rw [List.mem_toFinset, List.mem_filter] at hp
      have hm := hmem_ge p hp.1
      have hpy : p ≤ y := by simpa using hp.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm.1, hpy⟩, hm.2⟩
    have hmids_nodup : mids.Nodup := hnodup.filter _
    have hmids_card : mids.toFinset.card = mids.length := List.toFinset_card_of_nodup hmids_nodup
    have hmids_pos : 1 ≤ mids.length := by
      rcases List.exists_mem_of_ne_nil mids hmids_ne with ⟨x, hx⟩
      exact List.length_pos_of_mem hx
    have hsum_ge_mids : (mids.length : ℝ) ≤
        ∑ p1 ∈ (Finset.Icc z y).filter Nat.Prime, (if p1 ∣ q then (1 : ℝ) else 0) := by
      have hsum_sub : ∑ p1 ∈ mids.toFinset, (if p1 ∣ q then (1 : ℝ) else 0) ≤
          ∑ p1 ∈ (Finset.Icc z y).filter Nat.Prime, (if p1 ∣ q then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hmids_sub
        intro _ _ _; split_ifs <;> norm_num
      have hsum_eq : ∑ p1 ∈ mids.toFinset, (if p1 ∣ q then (1 : ℝ) else 0) = (mids.length : ℝ) := by
        have h1 : ∀ p1 ∈ mids.toFinset, (if p1 ∣ q then (1 : ℝ) else 0) = 1 := by
          intro p1 hp1
          rw [List.mem_toFinset, List.mem_filter] at hp1
          simp only [Nat.dvd_of_mem_primeFactorsList hp1.1, ↓reduceIte]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hmids_card]
      linarith
    by_cases hmids2 : 2 ≤ mids.length
    · have hmids2R : (2 : ℝ) ≤ mids.length := by exact_mod_cast hmids2
      have hE_nn : 0 ≤ (if isE3 z y q then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
    · have hmids1 : mids.length = 1 := by omega
      let bigs := q.primeFactorsList.filter (fun p => decide (y < p))
      have hperm : q.primeFactorsList.Perm (mids ++ bigs) := by
        have hpart : ∀ l : List ℕ, l.Perm (l.filter (fun p => decide (p ≤ y)) ++ l.filter (fun p => decide (y < p))) := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih =>
            by_cases ha : a ≤ y
            · have ha_n : ¬ y < a := by omega
              simp only [List.filter_cons, decide_eq_true ha, decide_eq_false ha_n]
              exact ih.cons a
            · have ha_gt : y < a := by omega
              simp only [List.filter_cons, decide_eq_false ha, decide_eq_true ha_gt]
              exact (ih.cons a).trans (List.perm_middle.symm)
        exact hpart q.primeFactorsList
      have hbigs_len : bigs.length = 2 := by
        have hlen_eq : q.primeFactorsList.length = mids.length + bigs.length := by
          simpa [List.length_append] using hperm.length_eq
        have hbigs_le2 : bigs.length ≤ 2 := by
          by_contra h3
          have hbig3 : 3 ≤ bigs.length := by omega
          have hall_gt : ∀ p ∈ bigs, y + 1 ≤ p := by
            intro p hp
            have : y < p := by simpa [bigs] using (List.mem_filter.mp hp).2
            omega
          have hbig_prod : (y + 1) ^ bigs.length ≤ bigs.prod :=
            list_prod_ge_pow bigs (y + 1) hall_gt
          have hpow3 : (y + 1) ^ 3 ≤ bigs.prod :=
            (Nat.pow_le_pow_right (by omega) hbig3).trans hbig_prod
          obtain ⟨p1, hp1_mem⟩ := List.exists_mem_of_ne_nil mids hmids_ne
          have hp1_z : z ≤ p1 := (hmem_ge p1 (List.mem_filter.mp hp1_mem).1).1
          have hmids_prod_ge : z ≤ mids.prod := by
            rcases List.length_eq_one_iff.mp hmids1 with ⟨a, ha⟩
            rw [ha] at hp1_mem ⊢
            simp only [List.mem_singleton] at hp1_mem
            subst hp1_mem; simp [hp1_z]
          have hq_prod_eq : mids.prod * bigs.prod = q := by
            rw [← List.prod_append, ← hperm.prod_eq, hprod_eq]
          have hbig_bound : z * (y + 1) ^ 3 ≤ q := by
            calc z * (y + 1) ^ 3 ≤ mids.prod * bigs.prod := Nat.mul_le_mul hmids_prod_ge hpow3
              _ = q := hq_prod_eq
          omega
        omega
      rcases List.length_eq_one_iff.mp hmids1 with ⟨p1, hp1_eq⟩
      rcases List.length_eq_two.mp hbigs_len with ⟨a, b, hbigs_eq⟩
      have hq_prod : q = p1 * (a * b) := by
        have h1 : q = (mids ++ bigs).prod := hprod_eq.symm.trans hperm.prod_eq
        rw [hp1_eq, hbigs_eq] at h1
        simpa [List.prod_cons, List.prod_nil, mul_assoc] using h1
      have hp1_mem : p1 ∈ q.primeFactorsList :=
        (List.mem_filter.mp (hp1_eq ▸ by simp : p1 ∈ mids)).1
      have ha_mem : a ∈ q.primeFactorsList :=
        (List.mem_filter.mp (hbigs_eq ▸ by simp : a ∈ bigs)).1
      have hb_mem : b ∈ q.primeFactorsList :=
        (List.mem_filter.mp (hbigs_eq ▸ by simp : b ∈ bigs)).1
      have hp1_y : p1 ≤ y := by
        have := (List.mem_filter.mp (hp1_eq ▸ by simp : p1 ∈ mids)).2
        simpa using this
      have ha_y : y < a := by
        have := (List.mem_filter.mp (hbigs_eq ▸ by simp : a ∈ bigs)).2
        simpa using this
      have hb_y : y < b := by
        have := (List.mem_filter.mp (hbigs_eq ▸ by simp : b ∈ bigs)).2
        simpa using this
      have hE3 : isE3 z y q := by
        by_cases hab : a ≤ b
        · exact ⟨p1, a, b, (hmem_ge p1 hp1_mem).2, (hmem_ge a ha_mem).2, (hmem_ge b hb_mem).2,
            (hmem_ge p1 hp1_mem).1, hp1_y, ha_y, hab, by rw [hq_prod, mul_assoc]⟩
        · exact ⟨p1, b, a, (hmem_ge p1 hp1_mem).2, (hmem_ge b hb_mem).2, (hmem_ge a ha_mem).2,
            (hmem_ge p1 hp1_mem).1, hp1_y, hb_y, by omega, by rw [hq_prod]; ring⟩
      simp only [hE3, ↓reduceIte]
      have hmids1R : (1 : ℝ) ≤ mids.length := by exact_mod_cast hmids_pos
      linarith

end ChenSieveSetup

section ChenMainSieveBounds

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple AnalyticNumberTheory.Sieve
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

lemma prod_one_sub_totient_le_log_ratio :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℕ, 5 ≤ a → a ≤ b →
      ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)) ≤
        (Real.log a / Real.log b) * Real.exp (C / Real.log a) := by
  obtain ⟨CM, hCMpos, hCM⟩ := mertensSecond
  refine ⟨2 * CM + 1, by linarith, ?_⟩
  intro a b ha hab
  by_cases heq : a = b
  · subst heq
    simp only [Finset.Ico_self, Finset.filter_empty, Finset.prod_empty]
    have ha1 : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
    have hlog_pos : 0 < Real.log a := Real.log_pos ha1
    rw [div_self hlog_pos.ne', one_mul]
    exact Real.one_le_exp (by positivity)
  have hlt : a < b := lt_of_le_of_ne hab heq
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hbm1_ge2 : (2 : ℝ) ≤ (b - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ b - 1)
  have hMa := hCM a ha2
  have hMb := hCM (b - 1 : ℕ) hbm1_ge2
  rw [Nat.floor_natCast] at hMa hMb
  have hlog_a_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlog_b_pos : 0 < Real.log b := Real.log_pos (by linarith)
  have hbm1_pos : (0 : ℝ) < (b - 1 : ℕ) := by linarith
  have hlog_bm1_pos : 0 < Real.log ((b - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hprod_le_exp : ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)) ≤
      Real.exp (- ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / p) := by
    have hterm : ∀ p ∈ (Finset.Ico a b).filter Nat.Prime,
        1 - 1 / ((p : ℝ) - 1) ≤ Real.exp (-((1 : ℝ) / p)) := by
      intro p hp
      have hp5 : 5 ≤ p := le_trans ha (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hp5r : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have h1 : 1 - 1 / ((p : ℝ) - 1) ≤ 1 - ((1 : ℝ) / p) := by
        have hrec : (1 : ℝ) / p ≤ 1 / ((p : ℝ) - 1) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        linarith
      have h2 : 1 - ((1 : ℝ) / p) ≤ Real.exp (-((1 : ℝ) / p)) := by
        have hex := Real.add_one_le_exp (-((1 : ℝ) / p))
        linarith
      exact h1.trans h2
    have hexp_prod : Real.exp (- ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, ((1 : ℝ) / p)) =
        ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, Real.exp (-((1 : ℝ) / p)) := by
      have hneg : - ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, ((1 : ℝ) / p) =
          ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, -((1 : ℝ) / p) := by
        rw [Finset.sum_neg_distrib]
      rw [hneg, Real.exp_sum]
    rw [hexp_prod]
    apply finset_prod_le_prod_real
    · intro p hp
      have hp5 : (5 : ℝ) ≤ p := by
        exact_mod_cast le_trans ha (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hrec : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · intro p hp; exact hterm p hp
  have hsum_eq : ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / p =
      primeReciprocalSum (b - 1) - primeReciprocalSum (a - 1) := by
    unfold primeReciprocalSum primesUpTo
    have hsub : (Finset.range a).filter Nat.Prime ⊆ (Finset.range b).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hsdiff : ((Finset.range b).filter Nat.Prime) \ ((Finset.range a).filter Nat.Prime) =
        (Finset.Ico a b).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hpb, hpp⟩, hna⟩; exact ⟨⟨by by_contra hlt2; exact hna ⟨by omega, hpp⟩, hpb⟩, hpp⟩
      · rintro ⟨⟨hpa, hpb⟩, hpp⟩; exact ⟨⟨hpb, hpp⟩, fun h => by omega⟩
    have hb_eq : b - 1 + 1 = b := by omega
    have ha_eq : a - 1 + 1 = a := by omega
    rw [hb_eq, ha_eq, ← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hMa' : primeReciprocalSum (a - 1) ≤ primeReciprocalSum a := by
    unfold primeReciprocalSum primesUpTo
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp; rw [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩
    · intro _ _ _; positivity
  have hCa : primeReciprocalSum a ≤ Real.log (Real.log a) + mertensSecondConstant + CM / Real.log a :=
    by linarith [(abs_le.mp hMa).2]
  have hCb : primeReciprocalSum (b - 1) ≥
      Real.log (Real.log ((b - 1 : ℕ) : ℝ)) + mertensSecondConstant - CM / Real.log ((b - 1 : ℕ) : ℝ) :=
    by linarith [(abs_le.mp hMb).1]
  have hCM_ab : CM / Real.log ((b - 1 : ℕ) : ℝ) ≤ CM / Real.log a := by
    apply div_le_div_of_nonneg_left hCMpos.le hlog_a_pos
    apply Real.log_le_log (by linarith)
    exact_mod_cast (by omega : a ≤ b - 1)
  have hlog_b_bm1 : Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((b - 1 : ℕ) : ℝ)) ≤
      (1 : ℝ) / Real.log a := by
    have hbratio : (b : ℝ) / ((b - 1 : ℕ) : ℝ) ≤ 1 + 1 / ((b - 1 : ℕ) : ℝ) := by
      have hb_cast : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : b = b - 1 + 1)
      rw [hb_cast, add_div, div_self hbm1_pos.ne']
    have hlog_diff : Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ) ≤ 1 / ((b - 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by linarith) hbm1_pos.ne']
      calc Real.log ((b : ℝ) / ((b - 1 : ℕ) : ℝ))
          ≤ (b : ℝ) / ((b - 1 : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hbm1_pos)
        _ ≤ 1 / ((b - 1 : ℕ) : ℝ) := by linarith
    have hlog_div : Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((b - 1 : ℕ) : ℝ)) ≤
        (1 / ((b - 1 : ℕ) : ℝ)) / Real.log ((b - 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hlog_b_pos.ne' hlog_bm1_pos.ne']
      calc Real.log (Real.log (b : ℝ) / Real.log ((b - 1 : ℕ) : ℝ))
          ≤ Real.log (b : ℝ) / Real.log ((b - 1 : ℕ) : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hlog_b_pos hlog_bm1_pos)
        _ = (Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ)) / Real.log ((b - 1 : ℕ) : ℝ) := by
            field_simp [hlog_bm1_pos.ne']
        _ ≤ (1 / ((b - 1 : ℕ) : ℝ)) / Real.log ((b - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hlog_diff hlog_bm1_pos.le
    have hbm1_ge_a : (a : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ b - 1)
    have h1 : (1 / ((b - 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one hbm1_pos]; linarith
    calc Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((b - 1 : ℕ) : ℝ))
        ≤ (1 / ((b - 1 : ℕ) : ℝ)) / Real.log ((b - 1 : ℕ) : ℝ) := hlog_div
      _ ≤ 1 / Real.log ((b - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 hlog_bm1_pos.le
      _ ≤ 1 / Real.log a :=
          div_le_div_of_nonneg_left zero_le_one hlog_a_pos (Real.log_le_log (by linarith) hbm1_ge_a)
  have hexp_bound : - ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log a / Real.log b) + (2 * CM + 1) / Real.log a := by
    rw [Real.log_div hlog_a_pos.ne' hlog_b_pos.ne']
    have hadd : (2 * CM + 1) / Real.log a = CM / Real.log a + CM / Real.log a + 1 / Real.log a := by ring
    linarith [hsum_eq, hMa', hCa, hCb, hCM_ab, hlog_b_bm1]
  calc ∏ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))
      ≤ Real.exp (- ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / p) := hprod_le_exp
    _ ≤ Real.exp (Real.log (Real.log a / Real.log b) + (2 * CM + 1) / Real.log a) :=
        Real.exp_le_exp.mpr hexp_bound
    _ = (Real.log a / Real.log b) * Real.exp ((2 * CM + 1) / Real.log a) := by
        rw [Real.exp_add, Real.exp_log (div_pos hlog_a_pos hlog_b_pos)]

lemma prod_totient_sieve_split {lo mid hi : ℕ} (hlo : 5 ≤ lo) (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    sieveProductPrimeFactors (totientSieve lo hi hlo) =
      sieveProductPrimeFactors (totientSieve lo mid hlo) *
        ∏ p ∈ (Finset.Ico mid hi).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)) := by
  unfold sieveProductPrimeFactors totientSieve
  dsimp only
  have hpf1 : (prodPrimesIco lo hi).primeFactors = (Finset.Ico lo hi).filter Nat.Prime := by
    ext p
    exact ⟨fun hp => by have h := mem_primeFactors_prodPrimesIco hp; exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.2.1, h.2.2⟩, h.1⟩,
           fun hp => by rw [Finset.mem_filter, Finset.mem_Ico] at hp; exact mem_primeFactors_prodPrimesIco_mpr hp.2 hp.1.1 hp.1.2⟩
  have hpf2 : (prodPrimesIco lo mid).primeFactors = (Finset.Ico lo mid).filter Nat.Prime := by
    ext p
    exact ⟨fun hp => by have h := mem_primeFactors_prodPrimesIco hp; exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.2.1, h.2.2⟩, h.1⟩,
           fun hp => by rw [Finset.mem_filter, Finset.mem_Ico] at hp; exact mem_primeFactors_prodPrimesIco_mpr hp.2 hp.1.1 hp.1.2⟩
  rw [hpf1, hpf2]
  have hpart : (Finset.Ico lo hi).filter Nat.Prime =
      (Finset.Ico lo mid).filter Nat.Prime ∪ (Finset.Ico mid hi).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico hlm hmh]
  have hdisj : Disjoint ((Finset.Ico lo mid).filter Nat.Prime) ((Finset.Ico mid hi).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2
    omega
  rw [hpart, Finset.prod_union hdisj]
  congr 1
  exact Finset.prod_congr rfl (fun p hp => by rw [totientNu_prime (Finset.mem_filter.mp hp).2])

lemma sieveProductPrimeFactors_totient_pos {lo hi : ℕ} (hlo : 5 ≤ lo) :
    0 < sieveProductPrimeFactors (totientSieve lo hi hlo) := by
  unfold sieveProductPrimeFactors totientSieve
  dsimp only
  apply Finset.prod_pos
  intro p hp
  have hm := mem_primeFactors_prodPrimesIco hp
  rw [totientNu_prime hm.1]
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
  have h1 : 1 / ((p : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

lemma mainSum_totientSieve_eq_Icc (lo hi D : ℕ) (hlo : 5 ≤ lo) (w : ℕ → ℝ)
    (hw : ∀ d, d ∣ prodPrimesIco lo hi → ¬ d < D → w d = 0) :
    BoundingSieve.mainSum (s := totientSieve lo hi hlo) w =
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ prodPrimesIco lo hi), w d * totientNu d := by
  unfold BoundingSieve.mainSum totientSieve
  dsimp only
  have hsub : (prodPrimesIco lo hi).divisors.filter (fun d => d < D) ⊆
      (Finset.Icc 1 D).filter (fun d => d ∣ prodPrimesIco lo hi) := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero (prodPrimesIco_ne_zero lo hi))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hd.2.le⟩, hd.1.1⟩
  have hzero1 : ∀ d ∈ (prodPrimesIco lo hi).divisors,
      d ∉ (prodPrimesIco lo hi).divisors.filter (fun d => d < D) → w d * totientNu d = 0 := by
    intro d hd hnd
    rw [Finset.mem_filter] at hnd
    have hnd2 : ¬ d < D := fun hlt => hnd ⟨hd, hlt⟩
    rw [hw d (Nat.mem_divisors.mp hd).1 hnd2, zero_mul]
  have hzero2 : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ prodPrimesIco lo hi),
      d ∉ (prodPrimesIco lo hi).divisors.filter (fun d => d < D) → w d * totientNu d = 0 := by
    intro d hd hnd
    rw [Finset.mem_filter] at hd hnd
    have hnd2 : ¬ d < D := fun hlt => hnd ⟨Nat.mem_divisors.mpr ⟨hd.2, prodPrimesIco_ne_zero lo hi⟩, hlt⟩
    rw [hw d hd.2 hnd2, zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero1,
      ← Finset.sum_subset hsub hzero2]


end ChenMainSieveBounds

end Section2SieveModel

section Section3FourierException

open Conjectures.Goldbach AnalyticLargeSieve_aux OAI.Problem337 MeasureTheory

noncomputable def expSum (S : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ S, (f k : ℂ) * Ex ((k : ℝ) * t)

noncomputable def pairValue (n : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (n + 1), u a * v (n - a)

lemma lower_sieve_pair_asym (n : ℕ) (ν₁ ν₂ m₁ m₂ u₁ u₂ v₁ v₂ : ℕ → ℝ)
    (hν₂ : ∀ a, 0 ≤ ν₂ a) (hm₁ : ∀ a, 0 ≤ m₁ a)
    (h1 : ∀ a, m₁ a + u₁ a - v₁ a ≤ ν₁ a)
    (h2 : ∀ a, m₂ a + u₂ a - v₂ a ≤ ν₂ a) :
    pairValue n m₁ m₂ + pairValue n u₁ ν₂ + pairValue n m₁ u₂ -
        pairValue n v₁ ν₂ - pairValue n m₁ v₂ ≤
      pairValue n ν₁ ν₂ := by
  have hL : pairValue n m₁ ν₂ + pairValue n u₁ ν₂ - pairValue n v₁ ν₂ ≤ pairValue n ν₁ ν₂ := by
    simp only [pairValue, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by
      simpa only [add_mul, sub_mul] using mul_le_mul_of_nonneg_right (h1 a) (hν₂ (n - a))
  have hR : pairValue n m₁ m₂ + pairValue n m₁ u₂ - pairValue n m₁ v₂ ≤ pairValue n m₁ ν₂ := by
    simp only [pairValue, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by
      simpa only [mul_add, mul_sub] using mul_le_mul_of_nonneg_left (h2 (n - a)) (hm₁ a)
  linarith

lemma expSum_mul_eq_conv (N : ℕ) (f g : ℕ → ℝ)
    (hf : ∀ k, N ≤ k → f k = 0) (hg : ∀ k, N ≤ k → g k = 0) (t : ℝ) :
    expSum (Finset.range N) f t * expSum (Finset.range N) g t =
      ∑ n ∈ Finset.range (2 * N), (pairValue n f g : ℂ) * Ex ((n : ℝ) * t) := by
  classical
  unfold expSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
      (f a : ℂ) * Ex ((a : ℝ) * t) * ((g b : ℂ) * Ex ((b : ℝ) * t)) =
        ((f a * g b : ℝ) : ℂ) * Ex (((a + b : ℕ) : ℝ) * t) := by
    intro a _ b _
    have hmul : Ex ((a : ℝ) * t) * Ex ((b : ℝ) * t) = Ex (((a + b : ℕ) : ℝ) * t) := by
      rw [← Ex_add]
      push_cast
      congr 1; ring
    calc (f a : ℂ) * Ex ((a : ℝ) * t) * ((g b : ℂ) * Ex ((b : ℝ) * t))
        = ((f a : ℂ) * (g b : ℂ)) * (Ex ((a : ℝ) * t) * Ex ((b : ℝ) * t)) := by ring
      _ = ((f a * g b : ℝ) : ℂ) * Ex (((a + b : ℕ) : ℝ) * t) := by
          rw [hmul]; push_cast; ring
  calc ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        (f a : ℂ) * Ex ((a : ℝ) * t) * ((g b : ℂ) * Ex ((b : ℝ) * t))
      = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          ((f a * g b : ℝ) : ℂ) * Ex (((a + b : ℕ) : ℝ) * t) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
    _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ((f p.1 * g p.2 : ℝ) : ℂ) * Ex (((p.1 + p.2 : ℕ) : ℝ) * t) :=
        (Finset.sum_product (Finset.range N) (Finset.range N)
          (fun p : ℕ × ℕ => ((f p.1 * g p.2 : ℝ) : ℂ) * Ex (((p.1 + p.2 : ℕ) : ℝ) * t))).symm
    _ = ∑ n ∈ Finset.range (2 * N),
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 = n),
            ((f p.1 * g p.2 : ℝ) : ℂ) * Ex (((p.1 + p.2 : ℕ) : ℝ) * t) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
        rw [Finset.mem_range] at ha hb ⊢
        omega
    _ = ∑ n ∈ Finset.range (2 * N), (pairValue n f g : ℂ) * Ex ((n : ℝ) * t) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hinj : ∀ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 = n),
            ((f p.1 * g p.2 : ℝ) : ℂ) * Ex (((p.1 + p.2 : ℕ) : ℝ) * t) =
              ((f p.1 * g (n - p.1) : ℝ) : ℂ) * Ex ((n : ℝ) * t) := by
          intro p hp
          have hpn : p.1 + p.2 = n := (Finset.mem_filter.mp hp).2
          have hp2 : p.2 = n - p.1 := by omega
          rw [hpn, hp2]
        rw [Finset.sum_congr rfl hinj]
        let fib := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 = n)
        have hbij : ∑ p ∈ fib, ((f p.1 * g (n - p.1) : ℝ) : ℂ) * Ex ((n : ℝ) * t) =
            ∑ a ∈ (Finset.range (n + 1)).filter (fun a => a < N ∧ n - a < N),
              ((f a * g (n - a) : ℝ) : ℂ) * Ex ((n : ℝ) * t) := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp
            obtain ⟨hpab, hpn⟩ := Finset.mem_filter.mp hp
            obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpab
            rw [Finset.mem_range] at ha hb
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ hpeq
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            ext <;> [exact hpeq; omega]
          · intro a ha
            obtain ⟨ha1, haN, hnaN⟩ := Finset.mem_filter.mp ha
            rw [Finset.mem_range] at ha1
            refine ⟨(a, n - a), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr haN, Finset.mem_range.mpr hnaN⟩,
                by omega⟩, rfl⟩
          · intro p _; rfl
        rw [hbij]
        have hsub : ∑ a ∈ (Finset.range (n + 1)).filter (fun a => a < N ∧ n - a < N),
              ((f a * g (n - a) : ℝ) : ℂ) * Ex ((n : ℝ) * t) =
            ∑ a ∈ Finset.range (n + 1), ((f a * g (n - a) : ℝ) : ℂ) * Ex ((n : ℝ) * t) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => ?_
          rw [Finset.mem_filter] at hna
          have hnot : ¬ (a < N ∧ n - a < N) := fun h => hna ⟨ha, h⟩
          by_cases haN : a < N
          · have hnaN : N ≤ n - a := by
              by_contra hlt
              exact hnot ⟨haN, by omega⟩
            simp [hg _ hnaN]
          · have haN' : N ≤ a := by omega
            simp [hf _ haN']
        rw [hsub, ← Finset.sum_mul]
        congr 1
        unfold pairValue
        push_cast
        rfl

lemma l2_conv_bound (M N : ℕ) (hMN : M ≤ 2 * N) (f g : ℕ → ℝ)
    (hf : ∀ k, N ≤ k → f k = 0) (hg : ∀ k, N ≤ k → g k = 0)
    (B : ℝ) (_hB : 0 ≤ B)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖expSum (Finset.range N) f t‖ ≤ B) :
    ∑ n ∈ Finset.range M, (pairValue n f g) ^ 2 ≤ B ^ 2 * ∑ k ∈ Finset.range N, (g k) ^ 2 := by
  have hsub : Finset.range M ⊆ Finset.range (2 * N) := Finset.range_mono hMN
  have h1 : (∑ n ∈ Finset.range M, (pairValue n f g) ^ 2) ≤
      ∑ n ∈ Finset.range (2 * N), ‖(pairValue n f g : ℂ)‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) ?_
    refine le_of_eq (Finset.sum_congr rfl fun n _ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpar1 : (∑ n ∈ Finset.range (2 * N), ‖(pairValue n f g : ℂ)‖ ^ 2) =
      ∫ t in (0 : ℝ)..(0 + 1 : ℝ),
        ‖∑ n ∈ Finset.range (2 * N), (pairValue n f g : ℂ) * Ex ((n : ℝ) * t)‖ ^ 2 :=
    (parseval (Finset.range (2 * N)) (fun n => (pairValue n f g : ℂ)) 0).symm
  have heq : (∫ t in (0 : ℝ)..(0 + 1 : ℝ),
        ‖∑ n ∈ Finset.range (2 * N), (pairValue n f g : ℂ) * Ex ((n : ℝ) * t)‖ ^ 2) =
      ∫ t in (0 : ℝ)..(0 + 1 : ℝ),
        ‖expSum (Finset.range N) f t * expSum (Finset.range N) g t‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [expSum_mul_eq_conv N f g hf hg t]
  have hcontF : Continuous (fun t : ℝ => expSum (Finset.range N) f t) := by
    unfold expSum Ex
    fun_prop
  have hcontG : Continuous (fun t : ℝ => expSum (Finset.range N) g t) := by
    unfold expSum Ex
    fun_prop
  have hintL : IntervalIntegrable (fun t : ℝ => ‖expSum (Finset.range N) f t * expSum (Finset.range N) g t‖ ^ 2) volume 0 (0 + 1) :=
    ((hcontF.mul hcontG).norm.pow 2).intervalIntegrable _ _
  have hintR : IntervalIntegrable (fun t : ℝ => B ^ 2 * ‖expSum (Finset.range N) g t‖ ^ 2) volume 0 (0 + 1) :=
    (continuous_const.mul (hcontG.norm.pow 2)).intervalIntegrable _ _
  have hint_le : (∫ t in (0 : ℝ)..(0 + 1 : ℝ),
        ‖expSum (Finset.range N) f t * expSum (Finset.range N) g t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..(0 + 1 : ℝ), B ^ 2 * ‖expSum (Finset.range N) g t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hintL hintR fun t ht => ?_
    rw [norm_mul, mul_pow]
    have hft : ‖expSum (Finset.range N) f t‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hF t (by simpa using ht)) 2
    exact mul_le_mul_of_nonneg_right hft (sq_nonneg _)
  have hpar2 : (∫ t in (0 : ℝ)..(0 + 1 : ℝ), B ^ 2 * ‖expSum (Finset.range N) g t‖ ^ 2) =
      B ^ 2 * ∑ k ∈ Finset.range N, (g k) ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have hp := parseval (Finset.range N) (fun k => (g k : ℂ)) 0
    unfold expSum
    rw [hp]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact h1.trans (by rw [hpar1, heq]; exact hint_le.trans_eq hpar2)

lemma abel_sum_Ioc_bound (L U : ℕ) (hLU : L ≤ U) (a w : ℕ → ℂ)
    (W_sup W_var E : ℝ) (hW0 : 0 ≤ W_sup) (_hV0 : 0 ≤ W_var) (hE0 : 0 ≤ E)
    (hw_sup : ∀ k ∈ Finset.Icc L U, ‖w k‖ ≤ W_sup)
    (hw_var : ∑ k ∈ Finset.Ico L U, ‖w k - w (k + 1)‖ ≤ W_var)
    (hA : ∀ y ∈ Finset.Icc L U, ‖∑ k ∈ Finset.Ioc L y, a k‖ ≤ E) :
    ‖∑ k ∈ Finset.Ioc L U, w k * a k‖ ≤ (W_sup + W_var) * E := by
  let S : ℕ → ℂ := fun y => ∑ k ∈ Finset.Ioc L y, a k
  have hid : ∀ m : ℕ, (∑ k ∈ Finset.Ioc L (L + m), w k * a k) =
      w (L + m) * S (L + m) + ∑ k ∈ Finset.Ico L (L + m), (w k - w (k + 1)) * S k := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      have hIoc : Finset.Ioc L (L + (m + 1)) = insert (L + m + 1) (Finset.Ioc L (L + m)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : L + m + 1 ∉ Finset.Ioc L (L + m) := by simp
      have hIco : Finset.Ico L (L + (m + 1)) = insert (L + m) (Finset.Ico L (L + m)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot' : L + m ∉ Finset.Ico L (L + m) := by simp
      have ha_step : a (L + m + 1) = S (L + m + 1) - S (L + m) := by
        change a (L + m + 1) = (∑ k ∈ Finset.Ioc L (L + (m + 1)), a k) - ∑ k ∈ Finset.Ioc L (L + m), a k
        rw [hIoc, Finset.sum_insert hnot]
        ring
      rw [hIoc, Finset.sum_insert hnot, ih, hIco, Finset.sum_insert hnot', ha_step]
      have hLm : L + (m + 1) = L + m + 1 := by omega
      rw [hLm]
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hLU
  rw [hid m]
  have h1 : ‖w (L + m) * S (L + m)‖ ≤ W_sup * E := by
    rw [norm_mul]
    exact mul_le_mul (hw_sup (L + m) (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))
      (hA (L + m) (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)) (norm_nonneg _) hW0
  have h2 : ‖∑ k ∈ Finset.Ico L (L + m), (w k - w (k + 1)) * S k‖ ≤ W_var * E := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Ico L (L + m), ‖(w k - w (k + 1)) * S k‖
        = ∑ k ∈ Finset.Ico L (L + m), ‖w k - w (k + 1)‖ * ‖S k‖ := by
          refine Finset.sum_congr rfl fun k _ => norm_mul _ _
      _ ≤ ∑ k ∈ Finset.Ico L (L + m), ‖w k - w (k + 1)‖ * E := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_Ico.mp hk
          exact mul_le_mul_of_nonneg_left
            (hA k (Finset.mem_Icc.mpr ⟨hk'.1, hk'.2.le⟩)) (norm_nonneg _)
      _ = (∑ k ∈ Finset.Ico L (L + m), ‖w k - w (k + 1)‖) * E := (Finset.sum_mul _ _ _).symm
      _ ≤ W_var * E := mul_le_mul_of_nonneg_right hw_var hE0
  calc ‖w (L + m) * S (L + m) + ∑ k ∈ Finset.Ico L (L + m), (w k - w (k + 1)) * S k‖
      ≤ ‖w (L + m) * S (L + m)‖ + ‖∑ k ∈ Finset.Ico L (L + m), (w k - w (k + 1)) * S k‖ := norm_add_le _ _
    _ ≤ W_sup * E + W_var * E := add_le_add h1 h2
    _ = (W_sup + W_var) * E := by ring

lemma prime_power_vonMangoldt_sub_log_le (X : ℕ) (hX : 2 ≤ X) :
    ∑ k ∈ Finset.Ioc 0 X, |ArithmeticFunction.vonMangoldt k -
        (if Nat.Prime k then Real.log (k : ℝ) else 0)| ≤
      (Nat.sqrt X : ℝ) * ((Nat.log 2 X : ℝ) + 1) * Real.log (X : ℝ) := by
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hterm : ∀ k ∈ Finset.Ioc 0 X,
      |ArithmeticFunction.vonMangoldt k - (if Nat.Prime k then Real.log (k : ℝ) else 0)| ≤
        if (IsPrimePow k ∧ ¬ Nat.Prime k) then Real.log (X : ℝ) else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ioc.mp hk).1
    have hkX : k ≤ X := (Finset.mem_Ioc.mp hk).2
    by_cases hp : Nat.Prime k
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp only [hp, ↓reduceIte, sub_zero]
      by_cases hpp : IsPrimePow k
      · simp only [hpp, and_true, ↓reduceIte, not_false_eq_true]
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkX))
      · have hv0 : ArithmeticFunction.vonMangoldt k = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simp [hv0, hpp]
  refine (Finset.sum_le_sum hterm).trans ?_
  let pairs := (Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X + 1))
  have hsub : (Finset.Ioc 0 X).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k) ⊆
      pairs.image (fun p => p.1 ^ p.2) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨hkI, hpp, hnp⟩ := hk
    obtain ⟨p, m, hp_pr', hm_pos, hpm⟩ := hpp
    have hp_pr : Nat.Prime p := Nat.prime_iff.mpr hp_pr'
    have hp2 : 2 ≤ p := hp_pr.two_le
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by omega
      subst hm1
      rw [pow_one] at hpm
      exact hnp (hpm ▸ hp_pr)
    have hkX : k ≤ X := (Finset.mem_Ioc.mp hkI).2
    have hp_sq : p ^ 2 ≤ k := by
      rw [← hpm]
      exact Nat.pow_le_pow_right hp_pr.pos hm2
    have hp_sqrt : p ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by simpa [sq] using hp_sq.trans hkX)
    have h2m : 2 ^ m ≤ X := by
      calc 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp2 m
        _ = k := hpm
        _ ≤ X := hkX
    have hm_log : m ≤ Nat.log 2 X + 1 := by
      by_contra hgt
      have hm_lt : Nat.log 2 X + 1 < m := by omega
      have hX_lt : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
      have hpow_le : 2 ^ (Nat.log 2 X + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_lt.le
      omega
    exact Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp2, hp_sqrt⟩, Finset.mem_Icc.mpr ⟨hm2, hm_log⟩⟩, hpm⟩
  calc ∑ k ∈ Finset.Ioc 0 X, (if (IsPrimePow k ∧ ¬ Nat.Prime k) then Real.log (X : ℝ) else 0)
      = (((Finset.Ioc 0 X).filter (fun k => IsPrimePow k ∧ ¬ Nat.Prime k)).card : ℝ) * Real.log (X : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    _ ≤ ((pairs.image (fun p => p.1 ^ p.2)).card : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hlogX
    _ ≤ (pairs.card : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) hlogX
    _ ≤ ((Nat.sqrt X : ℝ) * ((Nat.log 2 X : ℝ) + 1)) * Real.log (X : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlogX
        dsimp [pairs]
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.cast_mul]
        have h1 : ((Nat.sqrt X + 1 - 2 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast (by omega : Nat.sqrt X + 1 - 2 ≤ Nat.sqrt X)
        have h2 : ((Nat.log 2 X + 1 + 1 - 2 : ℕ) : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by
          exact_mod_cast (by omega : Nat.log 2 X + 1 + 1 - 2 ≤ Nat.log 2 X + 1)
        exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma norm_Ex_sub_one_le (β : ℝ) : ‖Ex β - 1‖ ≤ 2 * Real.pi * |β| := by
  unfold Ex
  have hex : Complex.exp (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) - 1 =
      (((Real.cos (2 * Real.pi * β) - 1 : ℝ) : ℂ) + (Real.sin (2 * Real.pi * β) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hex]
  have hnsq : Complex.normSq
      (((Real.cos (2 * Real.pi * β) - 1 : ℝ) : ℂ) + (Real.sin (2 * Real.pi * β) : ℂ) * Complex.I) =
      (2 * Real.sin (Real.pi * β)) ^ 2 := by
    rw [Complex.normSq_add_mul_I]
    have hc : Real.cos (2 * Real.pi * β) = 1 - 2 * (Real.sin (Real.pi * β)) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * β)
      have h2 : 2 * (Real.pi * β) = 2 * Real.pi * β := by ring
      rw [h2, Real.cos_sq'] at this
      linarith
    have hs : Real.sin (2 * Real.pi * β) = 2 * Real.sin (Real.pi * β) * Real.cos (Real.pi * β) := by
      have := Real.sin_two_mul (Real.pi * β)
      have h2 : 2 * (Real.pi * β) = 2 * Real.pi * β := by ring
      rw [h2] at this
      exact this
    have hcs : (Real.cos (Real.pi * β)) ^ 2 + (Real.sin (Real.pi * β)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    rw [hc, hs]
    calc (1 - 2 * (Real.sin (Real.pi * β)) ^ 2 - 1) ^ 2 +
          (2 * Real.sin (Real.pi * β) * Real.cos (Real.pi * β)) ^ 2
        = 4 * (Real.sin (Real.pi * β)) ^ 2 *
            ((Real.cos (Real.pi * β)) ^ 2 + (Real.sin (Real.pi * β)) ^ 2) := by ring
      _ = 4 * (Real.sin (Real.pi * β)) ^ 2 * 1 := by rw [hcs]
      _ = (2 * Real.sin (Real.pi * β)) ^ 2 := by ring
  rw [Complex.norm_def, hnsq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hsin : |Real.sin (Real.pi * β)| ≤ Real.pi * |β| := by
    calc |Real.sin (Real.pi * β)| ≤ |Real.pi * β| := Real.abs_sin_le_abs
      _ = Real.pi * |β| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  linarith

lemma grh_prime_twisted_sum (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hbound : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (q.totient : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (L U q a : ℕ) (hL2 : 2 ≤ L) (hLU : L ≤ U) (hq : 0 < q) (hcop : Nat.Coprime a q)
    (β : ℝ) :
    ‖(∑ p ∈ (Finset.Ioc L U).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), Ex ((p : ℝ) * β)) -
        (1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Ioc L U, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)‖ ≤
      ((2 + 2 * Real.pi * |β| * (U : ℝ)) * (2 * C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2) +
        (Nat.sqrt U : ℝ) * ((Nat.log 2 U : ℝ) + 1) * Real.log (U : ℝ)) / Real.log (L : ℝ) := by
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  let w : ℕ → ℂ := fun k => ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)
  let aseq : ℕ → ℂ := fun k =>
    (((if Nat.mod k q = Nat.mod a q then ArithmeticFunction.vonMangoldt k else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ)
  have hw_sup : ∀ k ∈ Finset.Icc L U, ‖w k‖ ≤ 1 / Real.log (L : ℝ) := by
    intro k hk
    have hkL : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hlogk : Real.log (L : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hLpos hkL
    have hlogk0 : 0 < Real.log (k : ℝ) := hlogL.trans_le hlogk
    dsimp [w]
    rw [norm_mul, norm_Ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hlogk0)]
    exact one_div_le_one_div_of_le hlogL hlogk
  have hw_var : ∑ k ∈ Finset.Ico L U, ‖w k - w (k + 1)‖ ≤
      (1 + 2 * Real.pi * |β| * (U : ℝ)) / Real.log (L : ℝ) := by
    have hstep : ∀ k ∈ Finset.Ico L U,
        ‖w k - w (k + 1)‖ ≤
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
            (2 * Real.pi * |β| / Real.log (L : ℝ)) := by
      intro k hk
      have hkL : L ≤ k := (Finset.mem_Ico.mp hk).1
      have hkLr : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkL
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hkpos : (0 : ℝ) < (k : ℝ) := hLpos.trans_le hkLr
      have hk1r : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ k)
      have hlogk0 : 0 < Real.log (k : ℝ) := hlogL.trans_le (Real.log_le_log hLpos hkLr)
      have hlogk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log hkpos hk1r
      have hlogk10 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlogk0.trans_le hlogk1
      have hrec : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) :=
        one_div_le_one_div_of_le hlogk0 hlogk1
      have hdiff_ex : ‖Ex ((k : ℝ) * β) - Ex (((k + 1 : ℕ) : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
        have hid : Ex ((k : ℝ) * β) - Ex (((k + 1 : ℕ) : ℝ) * β) =
            Ex ((k : ℝ) * β) * (1 - Ex β) := by
          have hex : Ex (((k + 1 : ℕ) : ℝ) * β) = Ex ((k : ℝ) * β) * Ex β := by
            rw [← Ex_add]
            push_cast
            congr 1; ring
          rw [hex]; ring
        rw [hid, norm_mul, norm_Ex, one_mul, norm_sub_rev]
        exact norm_Ex_sub_one_le β
      have hsplit : w k - w (k + 1) =
          (((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)) +
          (((1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (Ex ((k : ℝ) * β) - Ex (((k + 1 : ℕ) : ℝ) * β))) := by
        dsimp [w]
        push_cast
        ring
      rw [hsplit]
      calc ‖_‖ ≤ ‖((1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)‖ +
              ‖((1 / Real.log ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (Ex ((k : ℝ) * β) - Ex (((k + 1 : ℕ) : ℝ) * β))‖ :=
            norm_add_le _ _
        _ = (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
              (1 / Real.log ((k + 1 : ℕ) : ℝ)) * ‖Ex ((k : ℝ) * β) - Ex (((k + 1 : ℕ) : ℝ) * β)‖ := by
            rw [norm_mul, norm_mul, norm_Ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr hrec), Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (one_div_pos.mpr hlogk10)]
        _ ≤ (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
              (1 / Real.log (L : ℝ)) * (2 * Real.pi * |β|) := by
            refine add_le_add le_rfl ?_
            exact mul_le_mul (one_div_le_one_div_of_le hlogL
              (Real.log_le_log hLpos (hkLr.trans hk1r))) hdiff_ex (norm_nonneg _) (by positivity)
        _ = (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) + 2 * Real.pi * |β| / Real.log (L : ℝ) := by
            ring
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib]
    have htel : ∀ f : ℕ → ℝ, ∀ m : ℕ,
        ∑ k ∈ Finset.Ico L (L + m), (f k - f (k + 1)) = f L - f (L + m) := by
      intro f m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIco : Finset.Ico L (L + (m + 1)) = insert (L + m) (Finset.Ico L (L + m)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ih]
        have hLm : L + (m + 1) = L + m + 1 := by omega
        rw [hLm]
        ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hLU
    rw [htel (fun k => 1 / Real.log (k : ℝ)) m, Finset.sum_const, Nat.card_Ico,
        show L + m - L = m by omega, nsmul_eq_mul]
    have hsub_le : 1 / Real.log (L : ℝ) - 1 / Real.log ((L + m : ℕ) : ℝ) ≤ 1 / Real.log (L : ℝ) := by
      have hlogLm : 0 < Real.log ((L + m : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < L + m) : (1 : ℝ) < ((L + m : ℕ) : ℝ))
      have : 0 ≤ 1 / Real.log ((L + m : ℕ) : ℝ) := by positivity
      linarith
    have hm_le : (m : ℝ) ≤ ((L + m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ L + m)
    have hmul_le : (m : ℝ) * (2 * Real.pi * |β| / Real.log (L : ℝ)) ≤
        ((L + m : ℕ) : ℝ) * (2 * Real.pi * |β| / Real.log (L : ℝ)) :=
      mul_le_mul_of_nonneg_right hm_le (by positivity)
    linarith [show (1 / Real.log (L : ℝ)) + ((L + m : ℕ) : ℝ) * (2 * Real.pi * |β| / Real.log (L : ℝ)) =
      (1 + 2 * Real.pi * |β| * ((L + m : ℕ) : ℝ)) / Real.log (L : ℝ) by ring]
  let E_grh := 2 * C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2
  have hE0 : 0 ≤ E_grh := by
    have hlog2 : 0 ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ 2 * q * U))
    positivity
  have hA : ∀ y ∈ Finset.Icc L U, ‖∑ k ∈ Finset.Ioc L y, aseq k‖ ≤ E_grh := by
    intro y hy
    have hyL := (Finset.mem_Icc.mp hy).1
    have hyU := (Finset.mem_Icc.mp hy).2
    have hIoc_sub : ∀ f : ℕ → ℝ, (∑ k ∈ Finset.Ioc L y, f k) =
        (∑ k ∈ Finset.Ioc 0 y, f k) - ∑ k ∈ Finset.Ioc 0 L, f k := by
      intro f
      have hU : Finset.Ioc 0 y = Finset.Ioc 0 L ∪ Finset.Ioc L y := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      rw [hU, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
        have := (Finset.mem_Ioc.mp hk1).2
        have := (Finset.mem_Ioc.mp hk2).1
        omega), add_sub_cancel_left]
    have hsum_eq : ∑ k ∈ Finset.Ioc L y, aseq k =
        (((((∑ k ∈ (Finset.range (y + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
              ArithmeticFunction.vonMangoldt k) - (y : ℝ) / (q.totient : ℝ)) -
            ((∑ k ∈ (Finset.range (L + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
              ArithmeticFunction.vonMangoldt k) - (L : ℝ) / (q.totient : ℝ))) : ℝ) : ℂ) := by
      have hsub (z : ℕ) : ∑ k ∈ Finset.Ioc 0 z, (if Nat.mod k q = Nat.mod a q then ArithmeticFunction.vonMangoldt k else 0) =
          ∑ k ∈ (Finset.range (z + 1)).filter (fun k => Nat.mod k q = Nat.mod a q), ArithmeticFunction.vonMangoldt k := by
        rw [Finset.sum_filter]
        have hrg : Finset.range (z + 1) = insert 0 (Finset.Ioc 0 z) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hrg, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, ite_self, zero_add]
      have hreal : ∑ k ∈ Finset.Ioc L y, ((if Nat.mod k q = Nat.mod a q then ArithmeticFunction.vonMangoldt k else 0) - 1 / (q.totient : ℝ)) =
          ((∑ k ∈ (Finset.range (y + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
            ArithmeticFunction.vonMangoldt k) - (y : ℝ) / (q.totient : ℝ)) -
          ((∑ k ∈ (Finset.range (L + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
            ArithmeticFunction.vonMangoldt k) - (L : ℝ) / (q.totient : ℝ)) := by
        rw [Finset.sum_sub_distrib, hIoc_sub, hsub y, hsub L]
        have hconst : ∑ _k ∈ Finset.Ioc L y, (1 / (q.totient : ℝ)) =
            (y : ℝ) / (q.totient : ℝ) - (L : ℝ) / (q.totient : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hyL]
          ring
        rw [hconst]
        ring
      dsimp [aseq]
      rw [← Complex.ofReal_sum, hreal]
    rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs]
    have hby := hbound q a y hq hcop (hL2.trans hyL)
    have hbL := hbound q a L hq hcop hL2
    have hmono (z : ℕ) (hzL : L ≤ z) (hzU : z ≤ U) :
        C_grh * Real.sqrt (z : ℝ) * (Real.log (2 * (q : ℝ) * (z : ℝ))) ^ 2 ≤
          C_grh * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 := by
      have hz1 : 1 ≤ 2 * (q : ℝ) * (z : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ 2 * q * z)
      have hlogz0 : 0 ≤ Real.log (2 * (q : ℝ) * (z : ℝ)) := Real.log_nonneg hz1
      have hlogz : Real.log (2 * (q : ℝ) * (z : ℝ)) ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) :=
        Real.log_le_log (by positivity) (by gcongr)
      gcongr
    have hy_le := hby.trans (hmono y hyL hyU)
    have hL_le := hbL.trans (hmono L le_rfl hLU)
    calc |(_ - _)| ≤ |_| + |_| := abs_sub _ _
      _ ≤ _ := add_le_add hy_le hL_le
      _ = E_grh := by dsimp [E_grh]; ring
  have habel := abel_sum_Ioc_bound L U hLU aseq w (1 / Real.log (L : ℝ))
    ((1 + 2 * Real.pi * |β| * (U : ℝ)) / Real.log (L : ℝ)) E_grh
    (by positivity) (by positivity) hE0 hw_sup hw_var hA
  have hdiff_pp : ‖(∑ p ∈ (Finset.Ioc L U).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), Ex ((p : ℝ) * β)) -
      ∑ k ∈ Finset.Ioc L U, w k * (if Nat.mod k q = Nat.mod a q then (ArithmeticFunction.vonMangoldt k : ℂ) else 0)‖ ≤
      ((Nat.sqrt U : ℝ) * ((Nat.log 2 U : ℝ) + 1) * Real.log (U : ℝ)) / Real.log (L : ℝ) := by
    have hleft : ∑ p ∈ (Finset.Ioc L U).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), Ex ((p : ℝ) * β) =
        ∑ k ∈ Finset.Ioc L U, w k * (if Nat.mod k q = Nat.mod a q then
          (if k.Prime then (Real.log (k : ℝ) : ℂ) else 0) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkL := (Finset.mem_Ioc.mp hk).1
      have hlogk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      by_cases hp : k.Prime <;> by_cases hmod : Nat.mod k q = Nat.mod a q
      · simp only [hp, hmod, ↓reduceIte, and_self, w]
        rw [mul_right_comm ((1 / Real.log (k : ℝ) : ℝ) : ℂ) (Ex ((k : ℝ) * β)) _,
            ← Complex.ofReal_mul, one_div_mul_cancel hlogk, Complex.ofReal_one, one_mul]
      · simp [w, hp, hmod]
      · simp [w, hp, hmod]
      · simp [w, hp, hmod]
    rw [hleft, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Ioc L U, ‖w k * (if Nat.mod k q = Nat.mod a q then (if k.Prime then (Real.log (k : ℝ) : ℂ) else 0) else 0) -
          w k * (if Nat.mod k q = Nat.mod a q then (ArithmeticFunction.vonMangoldt k : ℂ) else 0)‖
        ≤ ∑ k ∈ Finset.Ioc L U, (1 / Real.log (L : ℝ)) *
            |ArithmeticFunction.vonMangoldt k - (if k.Prime then Real.log (k : ℝ) else 0)| := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_Ioc.mp hk
          have hwk := hw_sup k (Finset.mem_Icc.mpr ⟨hk'.1.le, hk'.2⟩)
          rw [← mul_sub, norm_mul]
          refine mul_le_mul hwk ?_ (norm_nonneg _) (by positivity)
          by_cases hmod : Nat.mod k q = Nat.mod a q
          · simp only [hmod, ↓reduceIte]
            have : (if k.Prime then (Real.log (k : ℝ) : ℂ) else 0) - (ArithmeticFunction.vonMangoldt k : ℂ) =
                -(((ArithmeticFunction.vonMangoldt k - if k.Prime then Real.log (k : ℝ) else 0 : ℝ) : ℂ)) := by
              split_ifs <;> push_cast <;> ring
            rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          · simp [hmod]
      _ = (1 / Real.log (L : ℝ)) * ∑ k ∈ Finset.Ioc L U,
            |ArithmeticFunction.vonMangoldt k - (if k.Prime then Real.log (k : ℝ) else 0)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Real.log (L : ℝ)) * ∑ k ∈ Finset.Ioc 0 U,
            |ArithmeticFunction.vonMangoldt k - (if k.Prime then Real.log (k : ℝ) else 0)| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ioc_subset_Ioc_left (Nat.zero_le L)) fun _ _ _ => abs_nonneg _) (by positivity)
      _ ≤ (1 / Real.log (L : ℝ)) * ((Nat.sqrt U : ℝ) * ((Nat.log 2 U : ℝ) + 1) * Real.log (U : ℝ)) :=
          mul_le_mul_of_nonneg_left (prime_power_vonMangoldt_sub_log_le U (hL2.trans hLU)) (by positivity)
      _ = _ := by ring
  have habel_rw : ∑ k ∈ Finset.Ioc L U, w k * aseq k =
      (∑ k ∈ Finset.Ioc L U, w k * (if Nat.mod k q = Nat.mod a q then (ArithmeticFunction.vonMangoldt k : ℂ) else 0)) -
      (1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Ioc L U, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β) := by
    have hterm : ∀ k ∈ Finset.Ioc L U, w k * aseq k =
        w k * (if Nat.mod k q = Nat.mod a q then (ArithmeticFunction.vonMangoldt k : ℂ) else 0) -
        (1 / (q.totient : ℂ)) * (((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)) := by
      intro k _
      dsimp [w, aseq]
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have habel' : ‖(∑ k ∈ Finset.Ioc L U, w k * (if Nat.mod k q = Nat.mod a q then (ArithmeticFunction.vonMangoldt k : ℂ) else 0)) -
      (1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Ioc L U, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)‖ ≤
      ((2 + 2 * Real.pi * |β| * (U : ℝ)) * E_grh) / Real.log (L : ℝ) := by
    rw [← habel_rw]
    refine habel.trans_eq ?_
    ring
  have htri : ‖(∑ p ∈ (Finset.Ioc L U).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), Ex ((p : ℝ) * β)) -
      (1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Ioc L U, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)‖ ≤
      ‖(∑ p ∈ (Finset.Ioc L U).filter (fun p => p.Prime ∧ Nat.mod p q = Nat.mod a q), Ex ((p : ℝ) * β)) -
        ∑ k ∈ Finset.Ioc L U, w k * (if Nat.mod k q = Nat.mod a q then (ArithmeticFunction.vonMangoldt k : ℂ) else 0)‖ +
      ‖(∑ k ∈ Finset.Ioc L U, w k * (if Nat.mod k q = Nat.mod a q then (ArithmeticFunction.vonMangoldt k : ℂ) else 0)) -
        (1 / (q.totient : ℂ)) * ∑ k ∈ Finset.Ioc L U, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * β)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc _ ≤ _ := htri
    _ ≤ ((Nat.sqrt U : ℝ) * ((Nat.log 2 U : ℝ) + 1) * Real.log (U : ℝ)) / Real.log (L : ℝ) +
          ((2 + 2 * Real.pi * |β| * (U : ℝ)) * E_grh) / Real.log (L : ℝ) := add_le_add hdiff_pp habel'
    _ = _ := by dsimp [E_grh]; ring

lemma divisor_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C_div : ℝ, 0 < C_div ∧ ∀ m : ℕ, 1 ≤ m → ((Nat.divisors m).card : ℝ) ≤ C_div * (m : ℝ) ^ ε := by
  let K : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  let η : ℝ := min 1 ((2 : ℝ) ^ ε - 1)
  have hpow2_gt1 : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hη_pos : 0 < η := lt_min zero_lt_one (sub_pos.mpr hpow2_gt1)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le_rpow : 1 + η ≤ (2 : ℝ) ^ ε := by
    have := min_le_right (1 : ℝ) ((2 : ℝ) ^ ε - 1)
    linarith
  let c0 : ℝ := 1 / η
  have hc0_ge1 : 1 ≤ c0 := one_le_one_div hη_pos hη_le1
  refine ⟨c0 ^ K, pow_pos (by positivity) K, ?_⟩
  have hcard_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (Nat.divisors (a * b)).card ≤ (Nat.divisors a).card * (Nat.divisors b).card := by
    intro a b ha hb
    have hsub : Nat.divisors (a * b) ⊆ (Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ => p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      let g := Nat.gcd d a
      have hg_d : g ∣ d := Nat.gcd_dvd_left d a
      have hg_a : g ∣ a := Nat.gcd_dvd_right d a
      let d₂ := d / g
      have hd_eq : g * d₂ = d := Nat.mul_div_cancel' hg_d
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (by omega)
      have hdvd_ab : g * d₂ ∣ g * ((a / g) * b) := by
        calc g * d₂ = d := hd_eq
          _ ∣ a * b := hd.1
          _ = (g * (a / g)) * b := by rw [Nat.mul_div_cancel' hg_a]
          _ = g * ((a / g) * b) := by ring
      have hd2_dvd_mul : d₂ ∣ (a / g) * b := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_ab
      have hcop : Nat.Coprime d₂ (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hd₂ : d₂ ∣ b := hcop.dvd_of_dvd_mul_left hd2_dvd_mul
      exact Finset.mem_image.mpr ⟨(g, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hg_a, by omega⟩, Nat.mem_divisors.mpr ⟨hd₂, by omega⟩⟩, hd_eq⟩
    calc (Nat.divisors (a * b)).card
        ≤ ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ => p.1 * p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (Nat.divisors a ×ˢ Nat.divisors b).card := Finset.card_image_le
      _ = (Nat.divisors a).card * (Nat.divisors b).card := Finset.card_product _ _
  have hcard_ppow : ∀ p k : ℕ, Nat.Prime p → (Nat.divisors (p ^ k)).card ≤ k + 1 := by
    intro p k hp
    have hsub : Nat.divisors (p ^ k) ⊆ (Finset.range (k + 1)).image (fun i => p ^ i) := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd).1
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    calc (Nat.divisors (p ^ k)).card
        ≤ ((Finset.range (k + 1)).image (fun i => p ^ i)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (k + 1)).card := Finset.card_image_le
      _ = k + 1 := Finset.card_range _
  have hsmall_k : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ c0 * ((2 : ℝ) ^ ((k : ℝ) * ε)) := by
    intro k
    have hpow_ge : (1 + η) ^ k ≤ (2 : ℝ) ^ ((k : ℝ) * ε) := by
      calc (1 + η) ^ k ≤ ((2 : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by linarith) hη_le_rpow _
        _ = (2 : ℝ) ^ ((k : ℝ) * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    have hbern : 1 + (k : ℝ) * η ≤ (1 + η) ^ k := one_add_mul_le_pow (by linarith) k
    have hlin : η * ((k + 1 : ℕ) : ℝ) ≤ 1 + (k : ℝ) * η := by push_cast; nlinarith
    have hmul : ((k + 1 : ℕ) : ℝ) ≤ c0 * (1 + η) ^ k := by
      dsimp [c0]; rw [one_div_mul_eq_div, le_div_iff₀' hη_pos]; exact hlin.trans hbern
    exact hmul.trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
  have hstrong : ∀ m : ℕ, ∀ S : Finset ℕ, 1 ≤ m →
      (∀ q : ℕ, q ∣ m → Nat.Prime q → q ≤ K → q ∈ S) →
      ((Nat.divisors m).card : ℝ) ≤ c0 ^ S.card * (m : ℝ) ^ ε := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hm hS
      by_cases hm1 : m = 1
      · subst hm1
        simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one]
        exact one_le_pow₀ hc0_ge1
      · have hm2 : 2 ≤ m := by omega
        let p : ℕ := m.minFac
        have hp_pr : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ m := Nat.minFac_dvd m
        let k : ℕ := m.factorization p
        have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp_pr (by omega) hp_dvd
        let m' : ℕ := m / p ^ k
        have hm_eq : p ^ k * m' = m := Nat.ordProj_mul_ordCompl_eq_self m p
        have hm'_pos : 1 ≤ m' := by
          by_contra h0
          have hm0 : m' = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
          rw [hm0, mul_zero] at hm_eq
          exact absurd hm_eq.symm (by omega)
        have hm'_lt : m' < m := by
          have hp2 : 2 ≤ p ^ k := le_trans hp_pr.two_le (Nat.le_self_pow (by omega) p)
          nlinarith [hm_eq]
        have hp_not_dvd : ¬ p ∣ m' := by
          intro hpm'
          have hdvd_succ : p ^ (k + 1) ∣ m := by
            rw [← hm_eq, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpm'
          have hk_le := (hp_pr.pow_dvd_iff_le_factorization (by omega)).mp hdvd_succ
          exact absurd hk_le (by dsimp only [k]; omega)
        have hdiv_step : ((Nat.divisors m).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((Nat.divisors m').card : ℝ) := by
          have h1 := hcard_mul (p ^ k) m' (pow_pos hp_pr.pos k) hm'_pos
          rw [hm_eq] at h1
          have h2 := hcard_ppow p k hp_pr
          exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
        have hrpow_m : (m : ℝ) ^ ε = ((p ^ k : ℕ) : ℝ) ^ ε * (m' : ℝ) ^ ε := by
          rw [← hm_eq, Nat.cast_mul]
          exact Real.mul_rpow (by positivity) (by positivity)
        by_cases hpK : p ≤ K
        · have hpS : p ∈ S := hS p hp_dvd hp_pr hpK
          let S' := S.erase p
          have hS_card : S.card = S'.card + 1 := (Finset.card_erase_add_one hpS).symm
          have hS' : ∀ q : ℕ, q ∣ m' → Nat.Prime q → q ≤ K → q ∈ S' := by
            intro q hqm' hq_pr hqK
            have hqm : q ∣ m := hqm'.trans ⟨p ^ k, by rw [← hm_eq]; ring⟩
            have hq_ne : q ≠ p := fun heq => hp_not_dvd (heq ▸ hqm')
            exact Finset.mem_erase.mpr ⟨hq_ne, hS q hqm hq_pr hqK⟩
          have hih := ih m' hm'_lt S' hm'_pos hS'
          have hpk_r : ((k + 1 : ℕ) : ℝ) ≤ c0 * ((p ^ k : ℕ) : ℝ) ^ ε := by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
            have h1 : (2 : ℝ) ^ ((k : ℝ) * ε) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
              exact Real.rpow_le_rpow (by positivity) hp2 (by positivity)
            exact (hsmall_k k).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          rw [hrpow_m, hS_card, pow_succ']
          calc ((Nat.divisors m).card : ℝ)
              ≤ ((k + 1 : ℕ) : ℝ) * ((Nat.divisors m').card : ℝ) := hdiv_step
            _ ≤ (c0 * ((p ^ k : ℕ) : ℝ) ^ ε) * (c0 ^ S'.card * (m' : ℝ) ^ ε) :=
                mul_le_mul hpk_r hih (by positivity) (by positivity)
            _ = (c0 * c0 ^ S'.card) * (((p ^ k : ℕ) : ℝ) ^ ε * (m' : ℝ) ^ ε) := by ring
        · have hK_lt : K < p := lt_of_not_ge hpK
          have hS' : ∀ q : ℕ, q ∣ m' → Nat.Prime q → q ≤ K → q ∈ S := by
            intro q hqm' hq_pr hqK
            exact hS q (hqm'.trans ⟨p ^ k, by rw [← hm_eq]; ring⟩) hq_pr hqK
          have hih := ih m' hm'_lt S hm'_pos hS'
          have hK_ge : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
          have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ p := hK_ge.trans (by exact_mod_cast hK_lt.le)
          have hpε_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
            have h1 := Real.rpow_le_rpow (by positivity) hp_ge hε.le
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
            exact h1
          have hnat : k + 1 ≤ 2 ^ k := by
            clear * -
            induction k with
            | zero => norm_num
            | succ t ih_t =>
              have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
              rw [pow_succ']
              omega
          have hpk_r : ((k + 1 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
            calc ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
              _ = (2 : ℝ) ^ k := by push_cast; ring
              _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) hpε_ge2 k
              _ = (p : ℝ) ^ (ε * (k : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              _ = (p : ℝ) ^ ((k : ℝ) * ε) := by rw [mul_comm]
              _ = ((p ^ k : ℕ) : ℝ) ^ ε := by
                  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          rw [hrpow_m]
          calc ((Nat.divisors m).card : ℝ)
              ≤ ((k + 1 : ℕ) : ℝ) * ((Nat.divisors m').card : ℝ) := hdiv_step
            _ ≤ ((p ^ k : ℕ) : ℝ) ^ ε * (c0 ^ S.card * (m' : ℝ) ^ ε) :=
                mul_le_mul hpk_r hih (by positivity) (by positivity)
            _ = c0 ^ S.card * (((p ^ k : ℕ) : ℝ) ^ ε * (m' : ℝ) ^ ε) := by ring
  intro m hm
  let S0 : Finset ℕ := (Finset.Icc 1 K).filter Nat.Prime
  have hS0_card : S0.card ≤ K := by
    calc S0.card ≤ (Finset.Icc 1 K).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = K := by simp
  have hS0_mem : ∀ q : ℕ, q ∣ m → Nat.Prime q → q ≤ K → q ∈ S0 := fun q _ hq_pr hqK =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_lt.le, hqK⟩, hq_pr⟩
  exact (hstrong m S0 hm hS0_mem).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc0_ge1 hS0_card) (by positivity))

lemma geom_shift_progression_le_truncatedInv (α β0 : ℝ) (L U step a0 : ℕ) (hstep : 0 < step)
    (cap : ℝ) (hcap : (U : ℝ) / (step : ℝ) + 1 ≤ cap) :
    ‖∑ k ∈ (Finset.Ioc L U).filter (fun k => Nat.mod k step = Nat.mod a0 step),
      Ex (α * (k : ℝ) + β0)‖ ≤
        OAI.Problem337.RationalPhaseSpacing.truncatedInv cap
          (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (step : ℝ))) := by
  have hstepR : (0 : ℝ) < step := by exact_mod_cast hstep
  have hcap0 : 0 ≤ cap := le_trans (by positivity) hcap
  have htr_nn : 0 ≤ OAI.Problem337.RationalPhaseSpacing.truncatedInv cap
      (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (step : ℝ))) :=
    OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg hcap0
      (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)
  let r0 : ℕ := Nat.mod a0 step
  have hr0 : r0 < step := Nat.mod_lt a0 hstep
  by_cases hUr0 : U < r0
  · have hemp : (Finset.Ioc L U).filter (fun k => Nat.mod k step = r0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk hmod
      have hkU := (Finset.mem_Ioc.mp hk).2
      have hkr : r0 ≤ k := by
        calc r0 = Nat.mod k step := hmod.symm
          _ ≤ k := Nat.mod_le k step
      omega
    rw [hemp, Finset.sum_empty, norm_zero]
    exact htr_nn
  · have hr0U : r0 ≤ U := Nat.le_of_not_gt hUr0
    let qlo : ℕ := if L < r0 then 0 else (L - r0) / step + 1
    let qhi : ℕ := (U - r0) / step + 1
    have hq_mem : ∀ k : ℕ, (k ∈ (Finset.Ioc L U).filter (fun k => Nat.mod k step = r0)) ↔
        ∃ q ∈ Finset.Ico qlo qhi, q * step + r0 = k := by
      intro k
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hkL, hkU⟩, hmod⟩
        have hk_eq : (k / step) * step + Nat.mod k step = k := by
          rw [mul_comm]; exact Nat.div_add_mod k step
        rw [hmod] at hk_eq
        refine ⟨k / step, ⟨?_, ?_⟩, ?_⟩
        · dsimp [qlo]
          split_ifs with hLr0
          · exact Nat.zero_le _
          · have h1 : L - r0 < (k / step) * step := by omega
            have := (Nat.div_lt_iff_lt_mul hstep).mpr h1
            omega
        · have h1 : (k / step) * step ≤ U - r0 := by omega
          have := (Nat.le_div_iff_mul_le hstep).mpr h1
          omega
        · exact hk_eq
      · rintro ⟨q, ⟨hqlo, hqhi⟩, rfl⟩
        have hmod : Nat.mod (q * step + r0) step = r0 := by
          rw [add_comm]
          exact (Nat.add_mul_mod_self_right r0 q step).trans (Nat.mod_eq_of_lt hr0)
        have hgtL : L < q * step + r0 := by
          dsimp [qlo] at hqlo
          split_ifs at hqlo with hLr0
          · omega
          · have h1 : (L - r0) / step < q := by omega
            have h2 := (Nat.div_lt_iff_lt_mul hstep).mp h1
            omega
        have hleU : q * step + r0 ≤ U := by
          have h1 : q ≤ (U - r0) / step := by omega
          have h2 := (Nat.le_div_iff_mul_le hstep).mp h1
          omega
        exact ⟨⟨hgtL, hleU⟩, hmod⟩
    let M : ℕ := qhi - qlo
    have hsum_eq : ∑ k ∈ (Finset.Ioc L U).filter (fun k => Nat.mod k step = r0),
        Ex (α * (k : ℝ) + β0) =
        ∑ j ∈ Finset.range M,
          OAI.Problem337.RealPhase.phase ((α * (step : ℝ)) * ((qlo : ℝ) + (j : ℝ)) +
            (α * (r0 : ℝ) + β0)) := by
      symm
      apply Finset.sum_nbij' (fun j => (qlo + j) * step + r0) (fun k => k / step - qlo)
      · intro j hj
        have hjM := Finset.mem_range.mp hj
        exact (hq_mem _).mpr ⟨qlo + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      · intro k hk
        obtain ⟨q, hq_mem', hqk⟩ := (hq_mem k).mp hk
        have hqm := Finset.mem_Ico.mp hq_mem'
        have hdiv : k / step = q := by
          rw [← hqk, add_comm, Nat.add_mul_div_right _ _ hstep, Nat.div_eq_of_lt hr0, zero_add]
        rw [hdiv]
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        have hdiv : ((qlo + j) * step + r0) / step = qlo + j := by
          rw [add_comm, Nat.add_mul_div_right _ _ hstep, Nat.div_eq_of_lt hr0, zero_add]
        rw [hdiv]
        omega
      · intro k hk
        obtain ⟨q, hq_mem', hqk⟩ := (hq_mem k).mp hk
        have hqm := Finset.mem_Ico.mp hq_mem'
        have hdiv : k / step = q := by
          rw [← hqk, add_comm, Nat.add_mul_div_right _ _ hstep, Nat.div_eq_of_lt hr0, zero_add]
        rw [hdiv, show qlo + (q - qlo) = q by omega, hqk]
      · intro j _
        unfold Ex OAI.Problem337.RealPhase.phase
        congr 1
        push_cast
        ring
    have hM_le : (M : ℝ) ≤ cap := by
      have hM_nat : M ≤ (U - r0) / step + 1 := Nat.sub_le qhi qlo
      have hdiv_le : (((U - r0) / step : ℕ) : ℝ) ≤ (U : ℝ) / (step : ℝ) := by
        calc (((U - r0) / step : ℕ) : ℝ) ≤ ((U - r0 : ℕ) : ℝ) / (step : ℝ) := Nat.cast_div_le
          _ ≤ (U : ℝ) / (step : ℝ) := by
            gcongr
            exact Nat.sub_le U r0
      calc (M : ℝ) ≤ (((U - r0) / step + 1 : ℕ) : ℝ) := by exact_mod_cast hM_nat
        _ = (((U - r0) / step : ℕ) : ℝ) + 1 := by push_cast; ring
        _ ≤ (U : ℝ) / (step : ℝ) + 1 := by linarith
        _ ≤ cap := hcap
    rw [hsum_eq]
    exact (OAI.Problem337.RealPhase.norm_sum_shift_phase_le_envelope
      (α * (step : ℝ)) (α * (r0 : ℝ) + β0) (qlo : ℝ) M).trans
      (OAI.Problem337.RealTypeI.geometric_envelope_le_truncated_real (α * (step : ℝ)) M cap hM_le)

lemma abel_weighted_progression_le (α β0 : ℝ) (L U step a0 : ℕ) (hLU : L ≤ U) (hstep : 0 < step)
    (f : ℕ → ℝ) (B_f V_f : ℝ) (hB : 0 ≤ B_f) (hV : 0 ≤ V_f)
    (hf_sup : ∀ k ∈ Finset.Icc L U, |f k| ≤ B_f)
    (hf_var : ∑ k ∈ Finset.Ico L U, |f k - f (k + 1)| ≤ V_f) :
    ‖∑ k ∈ (Finset.Ioc L U).filter (fun k => Nat.mod k step = Nat.mod a0 step),
      (f k : ℂ) * Ex (α * (k : ℝ) + β0)‖ ≤
        (B_f + V_f) *
          OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / (step : ℝ) + 1)
            (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (step : ℝ))) := by
  let aseq : ℕ → ℂ := fun k => if Nat.mod k step = Nat.mod a0 step then Ex (α * (k : ℝ) + β0) else 0
  let w : ℕ → ℂ := fun k => (f k : ℂ)
  have hsum_eq : ∑ k ∈ (Finset.Ioc L U).filter (fun k => Nat.mod k step = Nat.mod a0 step),
      (f k : ℂ) * Ex (α * (k : ℝ) + β0) = ∑ k ∈ Finset.Ioc L U, w k * aseq k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [w, aseq]
    split_ifs <;> ring
  have hw_sup : ∀ k ∈ Finset.Icc L U, ‖w k‖ ≤ B_f := fun k hk => by
    dsimp [w]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf_sup k hk
  have hw_var : ∑ k ∈ Finset.Ico L U, ‖w k - w (k + 1)‖ ≤ V_f := by
    have heq : ∑ k ∈ Finset.Ico L U, ‖w k - w (k + 1)‖ =
        ∑ k ∈ Finset.Ico L U, |f k - f (k + 1)| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [w]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]
    exact hf_var
  have hM0 : 0 ≤ OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / (step : ℝ) + 1)
      (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (step : ℝ))) :=
    OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
      (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)
  have hA : ∀ y ∈ Finset.Icc L U, ‖∑ k ∈ Finset.Ioc L y, aseq k‖ ≤
      OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / (step : ℝ) + 1)
        (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (step : ℝ))) := by
    intro y hy
    have hyU := (Finset.mem_Icc.mp hy).2
    have hsub : ∑ k ∈ Finset.Ioc L y, aseq k =
        ∑ k ∈ (Finset.Ioc L y).filter (fun k => Nat.mod k step = Nat.mod a0 step),
          Ex (α * (k : ℝ) + β0) := by
      rw [Finset.sum_filter]
    rw [hsub]
    apply geom_shift_progression_le_truncatedInv α β0 L y step a0 hstep
    have : (y : ℝ) ≤ U := by exact_mod_cast hyU
    gcongr
  rw [hsum_eq]
  exact abel_sum_Ioc_bound L U hLU aseq w B_f V_f _ hB hV hM0 hw_sup hw_var hA

lemma truncatedInv_add_one_le (X d : ℝ) :
    OAI.Problem337.RationalPhaseSpacing.truncatedInv (X + 1) d ≤
      OAI.Problem337.RationalPhaseSpacing.truncatedInv X d + 1 := by
  unfold OAI.Problem337.RationalPhaseSpacing.truncatedInv
  split_ifs
  · linarith
  · simp only [min_def]
    split_ifs <;> linarith

lemma sieved_typeI_progression_bound
    (α : ℝ) (a' : ℤ) (q' : ℕ) (hq' : 0 < q') (hcop : IsCoprime a' (q' : ℤ))
    (happrox : |(18 : ℝ) * α - (a' : ℝ) / q'| ≤ 1 / (q' : ℝ) ^ 2)
    (U A D : ℕ) (hU : 1 ≤ U) (hA : 1 ≤ A) (hD : 1 ≤ D) (hq'U : q' ≤ U) (hADU : A * D ≤ U)
    (C_div : ℝ) (hC_div : 0 ≤ C_div)
    (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ A * D →
      ((Nat.divisors m).card : ℝ) ≤ C_div * ((A * D : ℕ) : ℝ) ^ (1 / 50000 : ℝ))
    (c : ℕ → ℕ → ℝ) (B_c : ℝ) (hBc : 0 ≤ B_c) (hc : ∀ a ∈ Finset.Ioc 0 A, ∀ d ∈ Finset.Ioc 0 D, |c a d| ≤ B_c)
    (L_b U_b b0 : ℕ → ℕ → ℕ) (hLU_b : ∀ a d, L_b a d ≤ U_b a d ∧ U_b a d ≤ U / a)
    (f : ℕ → ℕ → ℕ → ℝ) (B_f V_f : ℝ) (hBf : 0 ≤ B_f) (hVf : 0 ≤ V_f)
    (hf_sup : ∀ a d, ∀ k ∈ Finset.Icc (L_b a d) (U_b a d), |f a d k| ≤ B_f)
    (hf_var : ∀ a d, ∑ k ∈ Finset.Ico (L_b a d) (U_b a d), |f a d k - f a d (k + 1)| ≤ V_f) :
    ∑ a ∈ Finset.Ioc 0 A, ∑ d ∈ Finset.Ioc 0 D,
      |c a d| * ‖∑ b ∈ (Finset.Ioc (L_b a d) (U_b a d)).filter
        (fun b => Nat.mod b (18 * d) = Nat.mod (b0 a d) (18 * d)),
          (f a d b : ℂ) * Ex (α * (a : ℝ) * (b : ℝ))‖ ≤
      B_c * (B_f + V_f) * C_div * ((A * D : ℕ) : ℝ) ^ (1 / 50000 : ℝ) *
        (8 * ((U : ℝ) / (q' : ℝ) + ((A * D : ℕ) : ℝ) + (q' : ℝ)) * (1 + Real.log (2 * (U : ℝ))) +
          ((A * D : ℕ) : ℝ)) := by
  have hterm : ∀ a ∈ Finset.Ioc 0 A, ∀ d ∈ Finset.Ioc 0 D,
      |c a d| * ‖∑ b ∈ (Finset.Ioc (L_b a d) (U_b a d)).filter
        (fun b => Nat.mod b (18 * d) = Nat.mod (b0 a d) (18 * d)),
          (f a d b : ℂ) * Ex (α * (a : ℝ) * (b : ℝ))‖ ≤
        B_c * (B_f + V_f) *
          (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / ((a * d : ℕ) : ℝ))
            (OAI.Problem337.RationalPhaseSpacing.intDistance (((18 : ℝ) * α) * ((a * d : ℕ) : ℝ))) + 1) := by
    intro a ha d hd
    have ha0 : 0 < a := (Finset.mem_Ioc.mp ha).1
    have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hstep : 0 < 18 * d := by omega
    have hLU' := (hLU_b a d).1
    have hUb_le : U_b a d ≤ U / a := (hLU_b a d).2
    have habel := abel_weighted_progression_le (α * (a : ℝ)) 0 (L_b a d) (U_b a d) (18 * d)
      (b0 a d) hLU' hstep (f a d) B_f V_f hBf hVf (hf_sup a d) (hf_var a d)
    have hnorm_eq :
        (∑ b ∈ (Finset.Ioc (L_b a d) (U_b a d)).filter
          (fun b => Nat.mod b (18 * d) = Nat.mod (b0 a d) (18 * d)),
            (f a d b : ℂ) * Ex (α * (a : ℝ) * (b : ℝ))) =
          ∑ b ∈ (Finset.Ioc (L_b a d) (U_b a d)).filter
            (fun b => Nat.mod b (18 * d) = Nat.mod (b0 a d) (18 * d)),
              (f a d b : ℂ) * Ex ((α * (a : ℝ)) * (b : ℝ) + 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [mul_assoc]
    have hphase_eq : (α * (a : ℝ)) * ((18 * d : ℕ) : ℝ) = ((18 : ℝ) * α) * ((a * d : ℕ) : ℝ) := by
      push_cast; ring
    have hcap_le : (U_b a d : ℝ) / ((18 * d : ℕ) : ℝ) + 1 ≤ (U : ℝ) / ((a * d : ℕ) : ℝ) + 1 := by
      have haR : (0 : ℝ) < a := by exact_mod_cast ha0
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
      have hUbR : (U_b a d : ℝ) ≤ (U : ℝ) / (a : ℝ) :=
        (by exact_mod_cast hUb_le : (U_b a d : ℝ) ≤ ((U / a : ℕ) : ℝ)).trans Nat.cast_div_le
      have hdiv : (U_b a d : ℝ) / ((18 * d : ℕ) : ℝ) ≤ (U : ℝ) / ((a * d : ℕ) : ℝ) := by
        calc (U_b a d : ℝ) / ((18 * d : ℕ) : ℝ)
            ≤ ((U : ℝ) / (a : ℝ)) / ((18 * d : ℕ) : ℝ) := by gcongr
          _ = (U : ℝ) / ((18 : ℝ) * (a : ℝ) * (d : ℝ)) := by push_cast; ring
          _ ≤ (U : ℝ) / ((a : ℝ) * (d : ℝ)) := by
            exact div_le_div_of_nonneg_left (by positivity) (mul_pos haR hdR)
              (by nlinarith [mul_pos haR hdR])
          _ = (U : ℝ) / ((a * d : ℕ) : ℝ) := by push_cast; ring
      linarith
    have htr_mono : OAI.Problem337.RationalPhaseSpacing.truncatedInv
        ((U_b a d : ℝ) / ((18 * d : ℕ) : ℝ) + 1)
        (OAI.Problem337.RationalPhaseSpacing.intDistance (((18 : ℝ) * α) * ((a * d : ℕ) : ℝ))) ≤
        OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / ((a * d : ℕ) : ℝ))
          (OAI.Problem337.RationalPhaseSpacing.intDistance (((18 : ℝ) * α) * ((a * d : ℕ) : ℝ))) + 1 := by
      have hm := OAI.Problem337.RationalPhaseSpacing.truncatedInv_mono_cap hcap_le
        (OAI.Problem337.RationalPhaseSpacing.intDistance (((18 : ℝ) * α) * ((a * d : ℕ) : ℝ)))
      exact hm.trans (truncatedInv_add_one_le _ _)
    rw [hnorm_eq]
    rw [hphase_eq] at habel
    have hnorm_le : ‖∑ b ∈ (Finset.Ioc (L_b a d) (U_b a d)).filter
        (fun b => Nat.mod b (18 * d) = Nat.mod (b0 a d) (18 * d)),
          (f a d b : ℂ) * Ex ((α * (a : ℝ)) * (b : ℝ) + 0)‖ ≤
        (B_f + V_f) *
          (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / ((a * d : ℕ) : ℝ))
            (OAI.Problem337.RationalPhaseSpacing.intDistance (((18 : ℝ) * α) * ((a * d : ℕ) : ℝ))) + 1) :=
      habel.trans (mul_le_mul_of_nonneg_left htr_mono (by positivity))
    calc |c a d| * _ ≤ B_c * ((B_f + V_f) * _) :=
          mul_le_mul (hc a ha d hd) hnorm_le (norm_nonneg _) hBc
      _ = B_c * (B_f + V_f) * _ := by ring
  let g : ℕ → ℝ := fun m =>
    OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / (m : ℝ))
      (OAI.Problem337.RationalPhaseSpacing.intDistance (((18 : ℝ) * α) * (m : ℝ))) + 1
  have hg_nn : ∀ m, 0 ≤ g m := fun m => by
    dsimp [g]
    have := OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg
      (show (0 : ℝ) ≤ (U : ℝ) / (m : ℝ) by positivity)
      (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg (((18 : ℝ) * α) * (m : ℝ)))
    linarith
  have hsum_ad : ∑ a ∈ Finset.Ioc 0 A, ∑ d ∈ Finset.Ioc 0 D, g (a * d) ≤
      C_div * ((A * D : ℕ) : ℝ) ^ (1 / 50000 : ℝ) * ∑ m ∈ Finset.Ioc 0 (A * D), g m := by
    have hprod : ∑ a ∈ Finset.Ioc 0 A, ∑ d ∈ Finset.Ioc 0 D, g (a * d) =
        ∑ m ∈ Finset.Ioc 0 (A * D),
          (((Finset.Ioc 0 A ×ˢ Finset.Ioc 0 D).filter (fun p => p.1 * p.2 = m)).card : ℝ) * g m := by
      have hfiber : ∀ p ∈ (Finset.Ioc 0 A ×ˢ Finset.Ioc 0 D), p.1 * p.2 ∈ Finset.Ioc 0 (A * D) := by
        intro p hp
        have hp1 := Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1
        have hp2 := Finset.mem_Ioc.mp (Finset.mem_product.mp hp).2
        exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp1.1 hp2.1, Nat.mul_le_mul hp1.2 hp2.2⟩
      rw [← Finset.sum_product']
      rw [← Finset.sum_fiberwise_of_maps_to hfiber (fun p => g (p.1 * p.2))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hprod]
    calc ∑ m ∈ Finset.Ioc 0 (A * D),
          (((Finset.Ioc 0 A ×ˢ Finset.Ioc 0 D).filter (fun p => p.1 * p.2 = m)).card : ℝ) * g m
        ≤ ∑ m ∈ Finset.Ioc 0 (A * D), ((Nat.divisors m).card : ℝ) * g m := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm0 : 0 < m := (Finset.mem_Ioc.mp hm).1
          refine mul_le_mul_of_nonneg_right ?_ (hg_nn m)
          exact_mod_cast (Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
            (fun p hp => by
              have hp' := Finset.mem_filter.mp hp
              exact Nat.mem_divisors.mpr ⟨⟨p.2, hp'.2.symm⟩, hm0.ne'⟩)
            (fun p₁ hp₁ p₂ hp₂ heq => by
              dsimp only at heq
              have h1 := (Finset.mem_filter.mp hp₁).2
              have h2 := (Finset.mem_filter.mp hp₂).2
              have hp1_pos : 0 < p₁.1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
              have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [h1, ← h2, heq]
              have hd_eq : p₁.2 = p₂.2 := mul_left_cancel₀ hp1_pos.ne' hmul
              exact Prod.ext heq hd_eq))
      _ ≤ ∑ m ∈ Finset.Ioc 0 (A * D), (C_div * ((A * D : ℕ) : ℝ) ^ (1 / 50000 : ℝ)) * g m := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm' := Finset.mem_Ioc.mp hm
          exact mul_le_mul_of_nonneg_right (hdiv m hm'.1 hm'.2) (hg_nn m)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hhyp : ∑ m ∈ Finset.Ioc 0 (A * D), g m ≤
      8 * ((U : ℝ) / (q' : ℝ) + ((A * D : ℕ) : ℝ) + (q' : ℝ)) * (1 + Real.log (2 * (U : ℝ))) +
        ((A * D : ℕ) : ℝ) := by
    have hsum1 : ∑ m ∈ Finset.Ioc 0 (A * D),
        OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / (m : ℝ))
          (OAI.Problem337.RationalPhaseSpacing.intDistance (((18 : ℝ) * α) * (m : ℝ))) ≤
        OAI.Problem337.RealTypeI.hyperbolicCost (U : ℝ) (A * D) q' :=
      OAI.Problem337.VaughanHyperbolic.sum_variable_reciprocal_Ioc_le
        ((18 : ℝ) * α) a' q' hq' hcop happrox U (A * D)
    have hmin_eq : min (A * D) U = A * D := min_eq_left hADU
    have hcost := OAI.Problem337.VaughanHyperbolic.hyperbolicCost_min_le U (A * D) q' hU hq' hq'U
    rw [hmin_eq] at hcost
    calc ∑ m ∈ Finset.Ioc 0 (A * D), g m
        = (∑ m ∈ Finset.Ioc 0 (A * D),
            OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / (m : ℝ))
              (OAI.Problem337.RationalPhaseSpacing.intDistance (((18 : ℝ) * α) * (m : ℝ)))) +
          ∑ _m ∈ Finset.Ioc 0 (A * D), (1 : ℝ) := by
            dsimp [g]; rw [Finset.sum_add_distrib]
      _ ≤ OAI.Problem337.RealTypeI.hyperbolicCost (U : ℝ) (A * D) q' + ((A * D : ℕ) : ℝ) := by
            gcongr
            simp [Nat.card_Ioc]
      _ ≤ _ := add_le_add hcost le_rfl
  calc ∑ a ∈ Finset.Ioc 0 A, ∑ d ∈ Finset.Ioc 0 D,
        |c a d| * ‖∑ b ∈ (Finset.Ioc (L_b a d) (U_b a d)).filter
          (fun b => Nat.mod b (18 * d) = Nat.mod (b0 a d) (18 * d)),
            (f a d b : ℂ) * Ex (α * (a : ℝ) * (b : ℝ))‖
      ≤ ∑ a ∈ Finset.Ioc 0 A, ∑ d ∈ Finset.Ioc 0 D, (B_c * (B_f + V_f)) * g (a * d) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun d hd => hterm a ha d hd
    _ = B_c * (B_f + V_f) * ∑ a ∈ Finset.Ioc 0 A, ∑ d ∈ Finset.Ioc 0 D, g (a * d) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ B_c * (B_f + V_f) * (C_div * ((A * D : ℕ) : ℝ) ^ (1 / 50000 : ℝ) * ∑ m ∈ Finset.Ioc 0 (A * D), g m) :=
        mul_le_mul_of_nonneg_left hsum_ad (by positivity)
    _ ≤ B_c * (B_f + V_f) * (C_div * ((A * D : ℕ) : ℝ) ^ (1 / 50000 : ℝ) *
          (8 * ((U : ℝ) / (q' : ℝ) + ((A * D : ℕ) : ℝ) + (q' : ℝ)) * (1 + Real.log (2 * (U : ℝ))) +
            ((A * D : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhyp (by positivity)) (by positivity)
    _ = _ := by ring

lemma sum_Ioc_le_dyadic (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (Q : ℕ) :
    ∑ r ∈ Finset.Ioc 1 Q, f r ≤
      ∑ j ∈ Finset.range (Nat.log 2 Q + 1), ∑ r ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), f r := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ => hf r)
    intro r hr
    have hr' := Finset.mem_Ioc.mp hr
    have hr2 : 2 ≤ r := hr'.1
    have hlog_pos : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hlog_lt : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by decide) r
    have hlogQ : Nat.log 2 r ≤ Nat.log 2 Q := Nat.log_mono_right hr'.2
    have hr_gt : 2 ^ (Nat.log 2 r) < r ∨ 2 ^ (Nat.log 2 r) = r := eq_or_lt_of_le hlog_pos |>.symm
    rcases hr_gt with hlt | heq
    · exact Finset.mem_biUnion.mpr ⟨Nat.log 2 r, Finset.mem_range.mpr (by omega),
        Finset.mem_Ioc.mpr ⟨hlt, by rw [pow_succ'] at hlog_lt; omega⟩⟩
    · have hj1 : 1 ≤ Nat.log 2 r := by
        by_contra h0
        have : Nat.log 2 r = 0 := by omega
        rw [this, pow_zero] at heq
        omega
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 r - 1, Finset.mem_range.mpr (by omega),
        Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · have : 2 ^ (Nat.log 2 r - 1) < 2 ^ Nat.log 2 r :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      · have hpow : 2 * 2 ^ (Nat.log 2 r - 1) = 2 ^ Nat.log 2 r := by
          rw [← pow_succ', show Nat.log 2 r - 1 + 1 = Nat.log 2 r by omega]
        omega
  · intro j₁ _ j₂ _ hne
    change Disjoint (Finset.Ioc (2 ^ j₁) (2 * 2 ^ j₁)) (Finset.Ioc (2 ^ j₂) (2 * 2 ^ j₂))
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have h1 := Finset.mem_Ioc.mp hr₁
    have h2 := Finset.mem_Ioc.mp hr₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
        calc 2 * 2 ^ j₁ = 2 ^ (j₁ + 1) := (pow_succ' 2 j₁).symm
          _ ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
        calc 2 * 2 ^ j₂ = 2 ^ (j₂ + 1) := (pow_succ' 2 j₂).symm
          _ ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by decide) hlt
      omega

lemma harmonic_nonneg_real (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  exact_mod_cast (Finset.sum_nonneg fun i _ => by positivity : (0 : ℚ) ≤ harmonic n)

lemma harmonic_mono_real {m n : ℕ} (h : m ≤ n) : (harmonic m : ℝ) ≤ (harmonic n : ℝ) := by
  exact_mod_cast (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun i _ _ => by positivity : harmonic m ≤ harmonic n)

private lemma grh_triple_char_bound
    (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hbound : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
          ArithmeticFunction.vonMangoldt k - (X : ℝ) / (q.totient : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (L₁ U₁ Q R₀ s r : ℕ) (hL1 : 3 ≤ L₁) (hLU1 : L₁ ≤ U₁)
    (hs1 : 1 ≤ s) (hsQ : s ≤ Q) (hr1 : 1 < r) (hr2R0 : r ≤ 2 * R₀)
    (hR0 : 1 ≤ R₀)
    (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    ‖Taske724d7d203de1af512de02c5_coprimeSum
        (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) U₁ s r χ‖ ≤
      2 * (R₀ : ℝ) *
        (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
            4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
          Real.log ((L₁ - 1 : ℕ) : ℝ)) +
        (Nat.log 2 Q : ℝ) + 2 := by
  let β := Taske724d7d203de1af512de02c5_primeInd L₁ U₁
  have hL1_2 : 2 ≤ L₁ - 1 := by omega
  have hr0 : 0 < r := by omega
  have hneZ : NeZero r := ⟨hr0.ne'⟩
  have hχ_ne1 : χ ≠ 1 := by
    intro h
    subst h
    have hcond : (1 : DirichletCharacter ℂ r).conductor = 1 := DirichletCharacter.conductor_one
    change (1 : DirichletCharacter ℂ r).conductor = r at hχ
    rw [hcond] at hχ
    omega
  have hU_ge1 : 1 ≤ U₁ := by omega
  have h4RU : (1 : ℝ) ≤ 4 * (R₀ : ℝ) * (U₁ : ℝ) := by
    have : 1 ≤ 4 * R₀ * U₁ := Nat.mul_pos (Nat.mul_pos (by decide) hR0) hU_ge1
    exact_mod_cast this
  have hlog4RU_nn : 0 ≤ Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ)) := Real.log_nonneg h4RU
  have hlogL_pos : 0 < Real.log ((L₁ - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < L₁ - 1))
  have hcs_diff : ‖Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ -
      ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r)‖ ≤
      (Nat.log 2 Q : ℝ) + 2 := by
    have hsub_eq : Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ -
        ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r) =
        ∑ k ∈ Finset.Icc L₁ U₁,
          (if k.Prime ∧ ¬ Nat.Coprime k s then -(χ (k : ZMod r)) else 0) := by
      unfold Taske724d7d203de1af512de02c5_coprimeSum
      have hsubIcc : Finset.Icc L₁ U₁ ⊆ Finset.Icc 1 U₁ :=
        Finset.Icc_subset_Icc_left (by omega)
      have hrew : ∑ k ∈ Finset.Icc 1 U₁, ((β k : ℂ) * if k.Coprime s then 1 else 0) * χ (k : ZMod r) =
          ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (if k.Coprime s then χ (k : ZMod r) else 0) else 0) := by
        rw [← Finset.sum_subset hsubIcc (fun k _ hk => by
          have hk' : ¬ (L₁ ≤ k ∧ k ≤ U₁) := fun h => hk (Finset.mem_Icc.mpr h)
          have hβ0 : β k = 0 := by
            dsimp [β, Taske724d7d203de1af512de02c5_primeInd]
            split_ifs with h
            · exact absurd ⟨h.1, h.2.1⟩ hk'
            · rfl
          rw [hβ0]
          simp)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        dsimp [β, Taske724d7d203de1af512de02c5_primeInd]
        by_cases hp : k.Prime <;> by_cases hc : k.Coprime s <;> simp [hk'.1, hk'.2, hp, hc]
      rw [hrew, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : k.Prime <;> by_cases hc : k.Coprime s
      · have h1 : (if k.Coprime s then χ (k : ZMod r) else 0) = χ (k : ZMod r) :=
          ite_eq_left_iff.mpr fun h => False.elim (h hc)
        have h2 : (if k.Prime ∧ ¬ k.Coprime s then -(χ (k : ZMod r)) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => False.elim (h.2 hc)
        rw [h1, h2]
        simp only [hp, ite_true, one_mul, sub_self]
      · have h1 : (if k.Coprime s then χ (k : ZMod r) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => False.elim (hc h)
        have h2 : (if k.Prime ∧ ¬ k.Coprime s then -(χ (k : ZMod r)) else 0) = -(χ (k : ZMod r)) :=
          ite_eq_left_iff.mpr fun h => False.elim (h ⟨hp, hc⟩)
        rw [h1, h2]
        simp only [hp, ite_true, one_mul, zero_sub]
      · simp only [hp, ite_false, false_and, zero_mul, sub_zero]
      · simp only [hp, ite_false, false_and, zero_mul, sub_zero]
    rw [hsub_eq]
    have htri := norm_sum_le (Finset.Icc L₁ U₁)
      (fun k => if k.Prime ∧ ¬ Nat.Coprime k s then -(χ (k : ZMod r)) else 0)
    have hbad_le : ∑ k ∈ Finset.Icc L₁ U₁,
        ‖if k.Prime ∧ ¬ Nat.Coprime k s then -(χ (k : ZMod r)) else 0‖ ≤
        ((s.primeFactors.card : ℕ) : ℝ) := by
      have hpt : ∀ k ∈ Finset.Icc L₁ U₁,
          ‖if k.Prime ∧ ¬ Nat.Coprime k s then -(χ (k : ZMod r)) else 0‖ ≤
            if k ∈ s.primeFactors then (1 : ℝ) else 0 := by
        intro k _
        by_cases h : k.Prime ∧ ¬ Nat.Coprime k s
        · have hdvd : k ∣ s := by
            rw [h.1.coprime_iff_not_dvd, not_not] at h
            exact h.2
          have hmem : k ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨h.1, hdvd, by omega⟩
          rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd hmem hn), norm_neg]
          exact DirichletCharacter.norm_le_one χ _
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), norm_zero]
          split_ifs <;> norm_num
      have hsub_f : (Finset.Icc L₁ U₁).filter (fun k => k ∈ s.primeFactors) ⊆ s.primeFactors :=
        fun _ hk => (Finset.mem_filter.mp hk).2
      calc ∑ k ∈ Finset.Icc L₁ U₁,
            ‖if k.Prime ∧ ¬ Nat.Coprime k s then -(χ (k : ZMod r)) else 0‖
          ≤ ∑ k ∈ Finset.Icc L₁ U₁, (if k ∈ s.primeFactors then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ = (((Finset.Icc L₁ U₁).filter (fun k => k ∈ s.primeFactors)).card : ℝ) := by
            rw [Finset.sum_boole]
        _ ≤ (s.primeFactors.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_f
    have hcard_s : s.primeFactors.card ≤ Nat.log 2 Q + 2 := by
      have hpow : 2 ^ s.primeFactors.card ≤ s := by
        have hprod1 : 2 ^ s.primeFactors.card = ∏ _p ∈ s.primeFactors, 2 := by simp
        have hprod2 : (∏ _p ∈ s.primeFactors, 2) ≤ ∏ p ∈ s.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        exact (hprod1.trans_le hprod2).trans (Nat.le_of_dvd hs1 (Nat.prod_primeFactors_dvd s))
      have hpowQ : 2 ^ s.primeFactors.card ≤ Q := hpow.trans hsQ
      have hlt : s.primeFactors.card < Nat.log 2 Q + 1 := by
        by_contra hge
        have : Nat.log 2 Q + 1 ≤ s.primeFactors.card := by omega
        have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q
        have h2 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 ^ s.primeFactors.card :=
          Nat.pow_le_pow_right (by decide) this
        omega
      omega
    exact htri.trans (hbad_le.trans (by exact_mod_cast hcard_s))
  have hmain_sum : ‖∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r)‖ ≤
      2 * (R₀ : ℝ) *
        (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
            4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
          Real.log ((L₁ - 1 : ℕ) : ℝ)) := by
    have hsplit_a : ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r) =
        ∑ a ∈ Finset.range r, χ (a : ZMod r) *
          ∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => p.Prime ∧ Nat.mod p r = Nat.mod a r), (1 : ℂ) := by
      have hIcc_eq : Finset.Icc L₁ U₁ = Finset.Ioc (L₁ - 1) U₁ := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hIcc_eq]
      have hmod_sum : ∀ k ∈ Finset.Ioc (L₁ - 1) U₁,
          (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r) =
            ∑ a ∈ Finset.range r, χ (a : ZMod r) *
              (if k.Prime ∧ Nat.mod k r = Nat.mod a r then (1 : ℂ) else 0) := by
        intro k _
        have hkr : Nat.mod k r ∈ Finset.range r := Finset.mem_range.mpr (Nat.mod_lt k hr0)
        have huniq : ∑ a ∈ Finset.range r, χ (a : ZMod r) *
            (if k.Prime ∧ Nat.mod k r = Nat.mod a r then (1 : ℂ) else 0) =
            χ ((Nat.mod k r : ℕ) : ZMod r) * (if k.Prime then (1 : ℂ) else 0) := by
          rw [Finset.sum_eq_single (Nat.mod k r)]
          · have hmod_self : Nat.mod (Nat.mod k r) r = Nat.mod k r :=
              Nat.mod_eq_of_lt (Nat.mod_lt k hr0)
            rw [hmod_self]
            by_cases hp : k.Prime <;> simp [hp]
          · intro a ha hne
            have ha_lt := Finset.mem_range.mp ha
            have : Nat.mod a r = a := Nat.mod_eq_of_lt ha_lt
            simp [this, Ne.symm hne]
          · intro hnot; exact absurd hkr hnot
        rw [huniq]
        have hz : ((Nat.mod k r : ℕ) : ZMod r) = (k : ZMod r) := ZMod.natCast_mod k r
        rw [hz, mul_comm]
      rw [Finset.sum_congr rfl hmod_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum, Finset.sum_filter]
    have hsum_char0 : ∑ a ∈ Finset.range r, (if Nat.Coprime a r then χ (a : ZMod r) else 0) = 0 := by
      have huniv : ∑ a : ZMod r, χ a = 0 := MulChar.sum_eq_zero_of_ne_one hχ_ne1
      conv_rhs => rw [← huniv]
      refine Finset.sum_nbij' (fun a => (a : ZMod r)) ZMod.val ?_ ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_univ _
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro a ha; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)
      · intro x _; exact ZMod.natCast_zmod_val x
      · intro a _
        by_cases hc : Nat.Coprime a r
        · simp [hc]
        · have hnu : ¬ IsUnit (a : ZMod r) := (ZMod.isUnit_iff_coprime a r).not.mpr hc
          rw [ite_eq_right_iff.mpr (fun h => absurd h hc), MulChar.map_nonunit χ hnu]
    let mainLog : ℂ := ∑ k ∈ Finset.Ioc (L₁ - 1) U₁, ((1 / Real.log (k : ℝ) : ℝ) : ℂ)
    have hdiff_eq : ∑ a ∈ Finset.range r, χ (a : ZMod r) *
          ∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => p.Prime ∧ Nat.mod p r = Nat.mod a r), (1 : ℂ) =
        ∑ a ∈ Finset.range r, if Nat.Coprime a r then
          χ (a : ZMod r) *
            ((∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => p.Prime ∧ Nat.mod p r = Nat.mod a r),
                (1 : ℂ)) - (1 / (r.totient : ℂ)) * mainLog) else 0 := by
      have hzero : (∑ a ∈ Finset.range r, if Nat.Coprime a r then
          χ (a : ZMod r) * ((1 / (r.totient : ℂ)) * mainLog) else 0) = 0 := by
        have : (∑ a ∈ Finset.range r, if Nat.Coprime a r then
            χ (a : ZMod r) * ((1 / (r.totient : ℂ)) * mainLog) else 0) =
            (∑ a ∈ Finset.range r, if Nat.Coprime a r then χ (a : ZMod r) else 0) *
              ((1 / (r.totient : ℂ)) * mainLog) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
        rw [this, hsum_char0, zero_mul]
      conv_lhs => rw [← sub_zero (∑ a ∈ Finset.range r, _), ← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : Nat.Coprime a r
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn), ite_eq_left_iff.mpr (fun hn => absurd hc hn), ← mul_sub]
      · have hnu : ¬ IsUnit (a : ZMod r) := (ZMod.isUnit_iff_coprime a r).not.mpr hc
        have hchi0 : χ (a : ZMod r) = 0 := MulChar.map_nonunit χ hnu
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hc), ite_eq_right_iff.mpr (fun hp => absurd hp hc), hchi0, zero_mul, sub_zero]
    rw [hsplit_a, hdiff_eq]
    have hEx0 : ∀ k : ℕ, Ex ((k : ℝ) * 0) = (1 : ℂ) := fun k => by simp [Ex]
    have hgrh_a : ∀ a ∈ Finset.range r, Nat.Coprime a r →
        ‖χ (a : ZMod r) *
          ((∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => p.Prime ∧ Nat.mod p r = Nat.mod a r),
              (1 : ℂ)) - (1 / (r.totient : ℂ)) * mainLog)‖ ≤
          ((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
              4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
            Real.log ((L₁ - 1 : ℕ) : ℝ) := by
      intro a _ hcop_a
      have hchi_le : ‖χ (a : ZMod r)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hgrh := grh_prime_twisted_sum C_grh hC_grh hbound (L₁ - 1) U₁ r a hL1_2 (by omega) hr0 hcop_a 0
      have hLHS : ∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => p.Prime ∧ Nat.mod p r = Nat.mod a r),
            Ex ((p : ℝ) * 0) - (1 / (r.totient : ℂ)) *
            ∑ k ∈ Finset.Ioc (L₁ - 1) U₁, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * 0) =
          ∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => p.Prime ∧ Nat.mod p r = Nat.mod a r),
            (1 : ℂ) - (1 / (r.totient : ℂ)) * mainLog := by
        congr 1
        · refine Finset.sum_congr rfl fun p _ => hEx0 p
        · congr 1
          dsimp [mainLog]
          refine Finset.sum_congr rfl fun k _ => by rw [hEx0 k, mul_one]
      have hRHS : ((2 + 2 * Real.pi * |0| * (U₁ : ℝ)) *
              (2 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (r : ℝ) * (U₁ : ℝ))) ^ 2) +
            (Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ)) / Real.log ((L₁ - 1 : ℕ) : ℝ) =
          ((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
              4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (r : ℝ) * (U₁ : ℝ))) ^ 2) /
            Real.log ((L₁ - 1 : ℕ) : ℝ) := by
        rw [abs_zero]; ring
      rw [hLHS, hRHS] at hgrh
      have h2rU_pos : (0 : ℝ) < 2 * (r : ℝ) * (U₁ : ℝ) := by positivity
      have h2rU_ge1 : (1 : ℝ) ≤ 2 * (r : ℝ) * (U₁ : ℝ) := by
        have : 1 ≤ 2 * r * U₁ := Nat.mul_pos (Nat.mul_pos (by decide) hr0) hU_ge1
        exact_mod_cast this
      have hlog_r : Real.log (2 * (r : ℝ) * (U₁ : ℝ)) ≤ Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ)) := by
        apply Real.log_le_log h2rU_pos
        have hr2R0 : (r : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hr2R0
        calc 2 * (r : ℝ) * (U₁ : ℝ) = (2 * (r : ℝ)) * (U₁ : ℝ) := by ring
          _ ≤ (4 * (R₀ : ℝ)) * (U₁ : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have hlog_nn : 0 ≤ Real.log (2 * (r : ℝ) * (U₁ : ℝ)) := Real.log_nonneg h2rU_ge1
      have hgrh' : ((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
              4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (r : ℝ) * (U₁ : ℝ))) ^ 2) /
            Real.log ((L₁ - 1 : ℕ) : ℝ) ≤
          ((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
              4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
            Real.log ((L₁ - 1 : ℕ) : ℝ) := by
        gcongr
      rw [norm_mul]
      calc ‖χ (a : ZMod r)‖ * ‖_‖
          ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right hchi_le (norm_nonneg _)
        _ = ‖_‖ := one_mul _
        _ ≤ _ := hgrh.trans hgrh'
    have htri := norm_sum_le (Finset.range r) (fun a => if Nat.Coprime a r then
        χ (a : ZMod r) * ((∑ p ∈ (Finset.Ioc (L₁ - 1) U₁).filter (fun p => p.Prime ∧ Nat.mod p r = Nat.mod a r),
            (1 : ℂ)) - (1 / (r.totient : ℂ)) * mainLog) else 0)
    calc ‖∑ a ∈ Finset.range r, if Nat.Coprime a r then _ else 0‖
        ≤ ∑ a ∈ Finset.range r, ‖if Nat.Coprime a r then _ else 0‖ := htri
      _ ≤ ∑ _a ∈ Finset.range r,
            ((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
              Real.log ((L₁ - 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          by_cases hc : Nat.Coprime a r
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hc hn)]
            exact hgrh_a a ha hc
          · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hc), norm_zero]
            positivity
      _ = (r : ℝ) *
            (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
              Real.log ((L₁ - 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (R₀ : ℝ)) *
            (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
              Real.log ((L₁ - 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hr2R0) ?_
          positivity
  have heq : Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ =
      (Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ -
          ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r)) +
        ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r) := by ring
  have htri_cs : ‖Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ‖ ≤
      ‖Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ -
          ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r)‖ +
        ‖∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r)‖ := by
    calc ‖Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ‖
        = ‖(Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ -
              ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r)) +
            ∑ k ∈ Finset.Icc L₁ U₁, (if k.Prime then (1 : ℂ) else 0) * χ (k : ZMod r)‖ :=
          congrArg norm heq
      _ ≤ _ := norm_add_le _ _
  linarith

lemma grh_triple_twisted_sum
    (C_grh : ℝ) (hC_grh : 0 < C_grh)
    (hbound : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |∑ k ∈ (Finset.range (X + 1)).filter (fun k => Nat.mod k q = Nat.mod a q),
          ArithmeticFunction.vonMangoldt k - (X : ℝ) / (q.totient : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (M L₁ U₁ Q R₀ : ℕ) (hM : 1 ≤ M) (hL1 : 3 ≤ L₁) (hLU1 : L₁ ≤ U₁)
    (hQ : 1 ≤ Q) (hR0 : 1 ≤ R₀) (_hR0_le : R₀ ≤ Q)
    (α : ℕ → ℝ) (hα : ∀ m, |α m| ≤ 1) :
    ∑ q ∈ Finset.Icc 1 Q, (1 / (q.totient : ℝ)) *
      ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
        ‖∑ n ∈ Finset.Icc 1 (M * U₁),
          (Taske724d7d203de1af512de02c5_convSeq α
            (Taske724d7d203de1af512de02c5_primeInd L₁ U₁) M U₁ n : ℂ) * χ (n : ZMod q)‖ ≤
      (1 + Real.log (Q : ℝ)) ^ 2 * ((Nat.log 2 Q : ℝ) + 1) *
        (Real.sqrt (2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ)) *
            (2 * (R₀ : ℝ) *
              (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                  4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
                Real.log ((L₁ - 1 : ℕ) : ℝ)) +
              (Nat.log 2 Q : ℝ) + 2) +
          Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
              4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
              16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) *
            Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - L₁ + 1 : ℕ) : ℝ)) := by
  let β := Taske724d7d203de1af512de02c5_primeInd L₁ U₁
  have hM_sum : ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2 ≤ (M : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2
        ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun m _ =>
          sq_le_one_iff_abs_le_one (α m) |>.mpr (hα m)
      _ = (M : ℝ) := by simp
  have hU_sum : ∑ k ∈ Finset.Icc 1 U₁, (β k) ^ 2 ≤ ((U₁ - L₁ + 1 : ℕ) : ℝ) := by
    have hle : ∑ k ∈ Finset.Icc 1 U₁, (β k) ^ 2 ≤
        ∑ _k ∈ Finset.Icc L₁ U₁, (1 : ℝ) := by
      have hsub : Finset.Icc L₁ U₁ ⊆ Finset.Icc 1 U₁ := Finset.Icc_subset_Icc_left (by omega)
      rw [← Finset.sum_subset hsub (fun k _ hk => by
        have hk' : ¬ (L₁ ≤ k ∧ k ≤ U₁) := fun h => hk (Finset.mem_Icc.mpr h)
        dsimp [β, Taske724d7d203de1af512de02c5_primeInd]
        rw [ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, h.2.1⟩ hk')]
        ring)]
      refine Finset.sum_le_sum fun k _ => ?_
      dsimp [β, Taske724d7d203de1af512de02c5_primeInd]
      split_ifs <;> norm_num
    refine hle.trans_eq ?_
    calc ∑ _k ∈ Finset.Icc L₁ U₁, (1 : ℝ) = ((Finset.Icc L₁ U₁).card : ℝ) := by simp
      _ = ((U₁ + 1 - L₁ : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ = ((U₁ - L₁ + 1 : ℕ) : ℝ) := by congr 1; omega
  let E_sm : ℝ := 2 * (R₀ : ℝ) *
      (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
          4 * C_grh * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
        Real.log ((L₁ - 1 : ℕ) : ℝ)) +
      (Nat.log 2 Q : ℝ) + 2
  let G_sm : ℝ := Real.sqrt (2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ)) * E_sm
  let G_lg : ℝ := Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
      4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
      16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) *
    Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - L₁ + 1 : ℕ) : ℝ)
  have hE_sm_nn : 0 ≤ E_sm := by
    dsimp [E_sm]
    have h4RU : (1 : ℝ) ≤ 4 * (R₀ : ℝ) * (U₁ : ℝ) := by
      have : 1 ≤ 4 * R₀ * U₁ := Nat.mul_pos (Nat.mul_pos (by decide) hR0) (by omega)
      exact_mod_cast this
    have : 0 ≤ Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ)) := Real.log_nonneg h4RU
    have : 0 < Real.log ((L₁ - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < L₁ - 1))
    positivity
  have hG_sm_nn : 0 ≤ G_sm := by
    dsimp [G_sm]
    exact mul_nonneg (Real.sqrt_nonneg _) hE_sm_nn
  have hG_lg_nn : 0 ≤ G_lg := by
    dsimp [G_lg]
    positivity
  have hblock_j : ∀ s : ℕ, 1 ≤ s → s ≤ Q → ∀ j : ℕ, j ∈ Finset.range (Nat.log 2 Q + 1) →
      ∑ r ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (1 / (r.totient : ℝ)) *
        Taske724d7d203de1af512de02c5_primMass α β M U₁ s r ≤ G_sm + G_lg := by
    intro s hs1 hsQ j hj
    let R : ℕ := 2 ^ j
    have hR1 : 1 ≤ R := Nat.one_le_two_pow
    by_cases hsm : R ≤ R₀
    · have hE_char : ∀ r ∈ Finset.Ioc R (2 * R), ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
          ‖Taske724d7d203de1af512de02c5_coprimeSum β U₁ s r χ‖ ≤ E_sm := by
        intro r hr χ hχ
        have hr' := Finset.mem_Ioc.mp hr
        exact grh_triple_char_bound C_grh hC_grh hbound L₁ U₁ Q R₀ s r hL1 hLU1
          hs1 hsQ (by omega) (by omega) hR0 χ hχ
      have hcb := Taske724d7d203de1af512de02c5_conv_block_small α β M U₁ R s hR1 E_sm hE_sm_nn hE_char
      have hsm_le : Real.sqrt (((((M + 1 : ℕ) : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2 * (harmonic ((2 * R) ^ 2) : ℝ)) *
            ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) / (R : ℝ)) * Real.sqrt (2 * (R : ℝ) * E_sm ^ 2) ≤ G_sm := by
        have hharm_nn1 : (0 : ℝ) ≤ (harmonic ((2 * R) ^ 2) : ℝ) := harmonic_nonneg_real _
        have hharm_nn2 : (0 : ℝ) ≤ (harmonic ((2 * R₀) ^ 2) : ℝ) := harmonic_nonneg_real _
        have hsqrt_prod : Real.sqrt (((((M + 1 : ℕ) : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2 * (harmonic ((2 * R) ^ 2) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) / (R : ℝ)) * Real.sqrt (2 * (R : ℝ) * E_sm ^ 2) =
            Real.sqrt (2 * (((M + 1 : ℕ) : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2 * (harmonic ((2 * R) ^ 2) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) * E_sm := by
          have hR_ne : (R : ℝ) ≠ 0 := by positivity
          rw [Real.sqrt_mul (by positivity) (E_sm ^ 2), Real.sqrt_sq hE_sm_nn, ← mul_assoc,
            ← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp [hR_ne]
        rw [hsqrt_prod]
        refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hE_sm_nn
        have h2R : 2 * R ≤ 2 * R₀ := by omega
        have hharm : (harmonic ((2 * R) ^ 2) : ℝ) ≤ (harmonic ((2 * R₀) ^ 2) : ℝ) :=
          harmonic_mono_real (Nat.pow_le_pow_left h2R 2)
        have h2R_r : ((2 * R : ℕ) : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast h2R
        have h1 : (((M + 1 : ℕ) : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2 * (harmonic ((2 * R) ^ 2) : ℝ)) ≤
            ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) := by
          push_cast
          gcongr
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc 2 * (((M + 1 : ℕ) : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2 * (harmonic ((2 * R) ^ 2) : ℝ)) *
              ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2
            ≤ 2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) *
                ∑ m ∈ Finset.Icc 1 M, (α m) ^ 2 := by gcongr
          _ ≤ 2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ) := by
              gcongr
      exact hcb.trans (hsm_le.trans (le_add_of_nonneg_right hG_lg_nn))
    · have hR_gt : R₀ < R := lt_of_not_ge hsm
      have hR_le_Q : R ≤ Q := by
        have hlt : j ≤ Nat.log 2 Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt).trans (Nat.pow_log_le_self 2 (by omega))
      have hcb := Taske724d7d203de1af512de02c5_conv_block_bilinear α β M U₁ R s hR1
      have hbl_le : (1 / (R : ℝ)) * OAI.LargePrimeGaps.sieveBilinearConstant (2 * R) (M + 1) (U₁ + 1) *
            Real.sqrt (∑ m ∈ Finset.Icc 1 M, (α m) ^ 2) *
            Real.sqrt (∑ k ∈ Finset.Icc 1 U₁, (β k) ^ 2) ≤ G_lg := by
        dsimp [G_lg]
        have h2RQ : 2 * R ≤ 2 * Q := by omega
        have hharm_nn : (0 : ℝ) ≤ (harmonic ((2 * R) ^ 2) : ℝ) := harmonic_nonneg_real _
        have hharm : (harmonic ((2 * R) ^ 2) : ℝ) ≤ (harmonic ((2 * Q) ^ 2) : ℝ) :=
          harmonic_mono_real (Nat.pow_le_pow_left h2RQ 2)
        have hbil_eq : (1 / (R : ℝ)) * OAI.LargePrimeGaps.sieveBilinearConstant (2 * R) (M + 1) (U₁ + 1) =
            Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R : ℝ) ^ 2 +
              4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * R) ^ 2) : ℝ) +
              16 * (R : ℝ) ^ 2 * (harmonic ((2 * R) ^ 2) : ℝ) ^ 2) := by
          unfold OAI.LargePrimeGaps.sieveBilinearConstant
          have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
          have h1R : 1 / (R : ℝ) = Real.sqrt (1 / (R : ℝ) ^ 2) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hR_pos.le]
          rw [h1R, mul_assoc, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
          congr 1
          push_cast
          field_simp [hR_pos.ne']
          ring
        have hbil_le : (1 / (R : ℝ)) * OAI.LargePrimeGaps.sieveBilinearConstant (2 * R) (M + 1) (U₁ + 1) ≤
            Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
              4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
              16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) := by
          rw [hbil_eq]
          refine Real.sqrt_le_sqrt ?_
          have hR0_R : (R₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_gt.le
          have hRQ : (R : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hR_le_Q
          have hR0_sq : (R₀ : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by nlinarith
          have hharm_sq : (harmonic ((2 * R) ^ 2) : ℝ) ^ 2 ≤ (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2 := by
            nlinarith
          have hRQ_sq : (R : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := by nlinarith
          gcongr
        have hsm := Real.sqrt_le_sqrt hM_sum
        have hsu := Real.sqrt_le_sqrt hU_sum
        gcongr
      exact hcb.trans (hbl_le.trans (le_add_of_nonneg_left hG_sm_nn))
  have hG_all : ∀ s : ℕ, 1 ≤ s → s ≤ Q →
      ∑ r ∈ Finset.Ioc 1 Q, (1 / (r.totient : ℝ)) *
        Taske724d7d203de1af512de02c5_primMass α β M U₁ s r ≤
      ((Nat.log 2 Q : ℝ) + 1) * (G_sm + G_lg) := by
    intro s hs1 hsQ
    have hnn : ∀ r : ℕ, 0 ≤ (1 / (r.totient : ℝ)) *
        Taske724d7d203de1af512de02c5_primMass α β M U₁ s r := fun r => by
      unfold Taske724d7d203de1af512de02c5_primMass
      positivity
    calc ∑ r ∈ Finset.Ioc 1 Q, _
        ≤ ∑ j ∈ Finset.range (Nat.log 2 Q + 1),
            ∑ r ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), (1 / (r.totient : ℝ)) *
              Taske724d7d203de1af512de02c5_primMass α β M U₁ s r :=
          sum_Ioc_le_dyadic _ hnn Q
      _ ≤ ∑ _j ∈ Finset.range (Nat.log 2 Q + 1), (G_sm + G_lg) :=
          Finset.sum_le_sum fun j hj => hblock_j s hs1 hsQ j hj
      _ = ((Nat.log 2 Q : ℝ) + 1) * (G_sm + G_lg) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
  have hmain := Taske724d7d203de1af512de02c5_conv_char_reduce α β M U₁ Q hQ
    (((Nat.log 2 Q : ℝ) + 1) * (G_sm + G_lg)) hG_all
  refine hmain.trans_eq ?_
  dsimp [G_sm, G_lg, E_sm]
  ring

end Section3FourierException

namespace Section3MinorArcs

open scoped ComplexConjugate
open Conjectures.Goldbach AnalyticLargeSieve_aux OAI.Problem337

noncomputable def P_minor (X : ℕ) : ℝ := ((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)

noncomputable def Q_arc (X : ℕ) : ℕ := Nat.ceil ((X : ℝ) ^ (17 / 10000 : ℝ))

noncomputable def Q_width (X : ℕ) : ℕ := Nat.ceil ((X : ℝ) ^ (17 / 10000 : ℝ))

def IsMajorArc (X : ℕ) (t : ℝ) : Prop :=
  ∃ (q₀ : ℕ) (a : ℤ), 1 ≤ q₀ ∧ q₀ ≤ Q_arc X ∧ IsCoprime a (q₀ : ℤ) ∧
    |t - (a : ℝ) / (q₀ : ℝ)| ≤ (Q_width X : ℝ) / ((q₀ : ℝ) * (X : ℝ))

lemma minor_arc_dirichlet (X : ℕ) (hX : 1 ≤ X) (hXQ : Q_width X ≤ X) (t : ℝ) (hmin : ¬ IsMajorArc X t) :
    ∃ (q₀ : ℕ) (a : ℤ), Q_arc X < q₀ ∧ q₀ ≤ X / Q_width X ∧ IsCoprime a (q₀ : ℤ) ∧
      |t - (a : ℝ) / (q₀ : ℝ)| ≤ 1 / ((q₀ : ℝ) ^ 2) ∧
      |t - (a : ℝ) / (q₀ : ℝ)| ≤ (Q_width X : ℝ) / ((q₀ : ℝ) * (X : ℝ)) := by
  have hQw_pos : 0 < Q_width X := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hX) _)
  let B : ℕ := X / Q_width X
  have hB : 0 < B := Nat.div_pos hXQ hQw_pos
  obtain ⟨s, hs_le, hs_den⟩ := Real.exists_rat_abs_sub_le_and_den_le t hB
  have hcop : IsCoprime s.num (s.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr s.reduced
  have hden_pos : (0 : ℝ) < (s.den : ℝ) := Nat.cast_pos.mpr s.pos
  have hQw_r : (0 : ℝ) < (Q_width X : ℝ) := Nat.cast_pos.mpr hQw_pos
  have hX_lt : X < Q_width X * (B + 1) := by
    have hdiv := Nat.div_add_mod X (Q_width X)
    have hmod := Nat.mod_lt X hQw_pos
    dsimp [B]
    nlinarith
  have hX_r : (X : ℝ) ≤ (Q_width X : ℝ) * ((B : ℝ) + 1) := by exact_mod_cast hX_lt.le
  have hQw_bound : |t - (s.num : ℝ) / (s.den : ℝ)| ≤ (Q_width X : ℝ) / ((s.den : ℝ) * (X : ℝ)) := by
    have hden_le : (s.den : ℝ) * ((X : ℝ) / (Q_width X : ℝ)) ≤ ((B : ℝ) + 1) * (s.den : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hQw_r]
      nlinarith
    calc |t - (s.num : ℝ) / (s.den : ℝ)|
        = |t - (s : ℝ)| := by rw [Rat.cast_def]
      _ ≤ 1 / (((B : ℝ) + 1) * (s.den : ℝ)) := hs_le
      _ ≤ 1 / ((s.den : ℝ) * ((X : ℝ) / (Q_width X : ℝ))) :=
          one_div_le_one_div_of_le (by positivity) hden_le
      _ = (Q_width X : ℝ) / ((s.den : ℝ) * (X : ℝ)) := by
          have hXr : (X : ℝ) ≠ 0 := by positivity
          field_simp [hden_pos.ne', hXr]
  have hq2_bound : |t - (s.num : ℝ) / (s.den : ℝ)| ≤ 1 / ((s.den : ℝ) ^ 2) := by
    have hqB : (s.den : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast hs_den.trans (Nat.le_succ B)
    calc |t - (s.num : ℝ) / (s.den : ℝ)|
        = |t - (s : ℝ)| := by rw [Rat.cast_def]
      _ ≤ 1 / (((B : ℝ) + 1) * (s.den : ℝ)) := hs_le
      _ ≤ 1 / ((s.den : ℝ) ^ 2) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine ⟨s.den, s.num, ?_, hs_den, hcop, hq2_bound, hQw_bound⟩
  by_contra hle
  exact hmin ⟨s.den, s.num, s.pos, not_lt.mp hle, hcop, hQw_bound⟩

lemma Ex_eq_realPhase (x : ℝ) : Ex x = RealPhase.phase x := by
  unfold Ex RealPhase.phase
  rw [mul_comm Complex.I]

end Section3MinorArcs

end Task73ba2e7b574_proof
