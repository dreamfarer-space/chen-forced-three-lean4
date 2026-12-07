import Conjectures.Cuts.DraftChenTail

noncomputable section

namespace CompactCramer

open scoped Classical BigOperators ArithmeticFunction
open Finset Filter

section Step4A

open Finset Filter

structure Step4ExtraInputs : Type 1 where
  minor_sieved_prime19 : ∀ K_max : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ (D_ros D_b P₁ L_low U_hi c : ℕ) (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
      (P1_set B_set P_prime_set : Finset ℕ) (w_b sign_ros : ℕ → ℝ) (α : ℝ),
      ¬ChenBridge.IsMajorArc X α →
      c ∈ R18 →
      ChenBridge.L_cut X ≤ L_low →
      L_low ≤ U_hi →
      U_hi ≤ 2 * X →
      0 < D_ros →
      0 < D_b →
      5 ≤ P₁ →
      (D_ros : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) →
      (D_b : ℝ) ≤ (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) →
      (if use_p1 = true then
          ∀ p₁ ∈ P1_set, Nat.Prime p₁ ∧ P₁ ≤ p₁ ∧ p₁ ≤ min D_ros (ChenBridge.P_cut_chen X)
        else P1_set = {1}) →
      (∀ d_b ∈ B_set, 1 ≤ d_b ∧ d_b ≤ D_b ∧ ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < P₁) →
      (∀ d_b ∈ B_set, |w_b d_b| ≤ 1) →
      (∀ k : ℕ, |sign_ros k| ≤ 1) →
      (∀ p₁ ∈ P1_set, cap p₁ * (if use_p1 = true then p₁ else 1) ≤ D_ros) →
      (∀ p ∈ P_prime_set, Nat.Prime p ∧ P₁ ≤ p ∧
        (if use_p1 = true then ∀ p₁ ∈ P1_set, p < p₁ else True)) →
      (∀ s ∈ P_prime_set.powerset, ∀ p₁ ∈ P1_set, s.prod id < cap p₁ →
        (let ps := s.sort (fun x1 x2 => x1 ≥ x2);
         ∀ i < ps.length, activeStep i = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁) →
        s.card ≤ K_max ∧ ChenBridge.capacity id (cap p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2))) →
      ‖∑ q ∈ Finset.Ioc L_low U_hi,
          if Nat.Prime q ∧ q ≡ c [MOD 18] then
            (ChenBridge.rosserSieveVal use_p1 activeStep cap P1_set B_set P_prime_set w_b sign_ros (q + 2) : ℂ) *
              Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex (α * (q : ℝ))
          else 0‖ ≤ (X : ℝ) ^ (1 - 52 / 1000000 : ℝ)
  minor_sieved_prime19_minusTwo : ∀ᶠ X : ℕ in atTop,
    ∀ (D_b P₁ L_low U_hi c s : ℕ) (B_set : Finset ℕ) (w_b : ℕ → ℝ) (α : ℝ),
      ¬ChenBridge.IsMajorArc X α →
      c ∈ R18 →
      (s = 1 ∨ s = 3) →
      ChenBridge.L_cut X / 4 ≤ L_low →
      L_low ≤ U_hi →
      s * U_hi ≤ 2 * X + 2 →
      0 < D_b →
      5 ≤ P₁ →
      (D_b : ℝ) ≤ (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) →
      (∀ d_b ∈ B_set, 1 ≤ d_b ∧ d_b ≤ D_b ∧ ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < P₁) →
      (∀ d_b ∈ B_set, |w_b d_b| ≤ 1) →
      ‖∑ q ∈ Finset.Ioc L_low U_hi,
          if Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18] then
            ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
              Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex (α * ((s * q - 2 : ℕ) : ℝ))
          else 0‖ ≤ (X : ℝ) ^ (1 - 52 / 1000000 : ℝ)
  minor_tailSplit19 : ∃ (K₀ : ℕ) (Cfin : ℝ), 100 ≤ K₀ ∧ 0 < Cfin ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (P₁ D_ros D_b wM3 : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
      P₁ = max 5 (Y_mid X) →
      P₁ ≤ wM3 →
      wM3 ≤ ChenBridge.chen10_wM3 (2 * X) →
      0 < D_ros →
      D_ros ≤ ChenBridge.chen10_D (2 * X) →
      D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) →
      (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
      Pairwise (fun j k => Disjoint (P j) (P k)) →
      (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
        ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
      ∀ (L_low U_hi c : ℕ) (α : ℝ),
        ¬ChenBridge.IsMajorArc X α → c ∈ R18 →
        ChenBridge.L_cut X ≤ L_low → L_low ≤ U_hi → U_hi ≤ 2 * X →
        ‖∑ p ∈ Finset.Ioc L_low U_hi, if p ≡ c [MOD 18] then
          (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
            if m * n = p + 2 then
              (ChenBridge.chen10_S2_tail_a X m : ℂ) *
              ((if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
                  ChenBridge.chen10_z (2 * X) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃ then (1 : ℝ) else 0) : ℂ) *
              ((ChenBridge.brunUpper P (fun q => if q ∣ p then 1 else 0) r *
                ∑ d ∈ (ChenBridge.prodPrimesIco P₁ wM3).divisors,
                  if d ∣ p then MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                    (ChenBridge.prodPrimesIco P₁ wM3) D_ros d else 0 : ℝ) : ℂ)
            else 0) * Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex (α * (p : ℝ))
        else 0‖ ≤ (X : ℝ) ^ (1 - 56 / 1000000 : ℝ)
  minor_S3_19 : ∃ (K₀ : ℕ) (Cfin : ℝ), 100 ≤ K₀ ∧ 0 < Cfin ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (P₁ D_ros D_b wM3 : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
      P₁ = max 5 (Y_mid X) →
      P₁ ≤ wM3 →
      wM3 ≤ ChenBridge.chen10_wM3 (2 * X) →
      0 < D_ros →
      D_ros ≤ ChenBridge.chen10_D (2 * X) →
      D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) →
      (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
      Pairwise (fun j k => Disjoint (P j) (P k)) →
      (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
        ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
      ∀ (L_low U_hi c : ℕ) (α : ℝ),
        ¬ChenBridge.IsMajorArc X α → c ∈ R18 →
        ChenBridge.L_cut X ≤ L_low → L_low ≤ U_hi → U_hi ≤ 2 * X →
        ‖∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * X)),
          ∑ p ∈ Finset.Ioc L_low U_hi, if p ≡ c [MOD 18] then
            (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
              if m * n = p + 2 then
                (ChenBridge.chen10_e3_a (2 * X) k m : ℂ) * (ChenBridge.chen10_e3_b (2 * X) c k n : ℂ) *
                ((ChenBridge.brunUpper P (fun q => if q ∣ p then 1 else 0) r *
                  ∑ d ∈ (ChenBridge.prodPrimesIco P₁ wM3).divisors,
                    if d ∣ p then MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                      (ChenBridge.prodPrimesIco P₁ wM3) D_ros d else 0 : ℝ) : ℂ)
              else 0) * Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex (α * (p : ℝ))
          else 0‖ ≤ (X : ℝ) ^ (1 - 56 / 1000000 : ℝ)
  brun_upper_Bset_gen : ∀ {ι : Type u_1} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (P₁ D_b : ℕ),
    (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
    Pairwise (fun j k => Disjoint (P j) (P k)) →
    (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
      ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
    ∀ {q : ℕ}, 0 < q →
      ChenBridge.brunUpper P (fun p => if p ∣ q then 1 else 0) r =
        ∑ d ∈ (Finset.Icc 1 D_b).filter (fun d => d ∣ ChenBridge.prodPrimesIco 5 P₁),
          if d ∣ q then ChenBridge.brunWeights P (fun j => 2 * r j) d else 0
  brun_lower_Bset_gen : ∀ {ι : Type u_2} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (P₁ D_b : ℕ),
    (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
    Pairwise (fun j k => Disjoint (P j) (P k)) →
    (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
      ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
    ∀ {q : ℕ}, 0 < q →
      FareyBrun.lower P (fun p => if p ∣ q then 1 else 0) r =
        ∑ d ∈ (Finset.Icc 1 D_b).filter (fun d => d ∣ ChenBridge.prodPrimesIco 5 P₁),
          if d ∣ q then ChenBridge.brunLowerWeights P r d else 0
  minor_bilinear_mod18_caseA : ∀ K_max : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ (D_ros D_b P₁ L_low U_hi A_lo A_hi B_lo B_hi c : ℕ)
      (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
      (P1_set B_set P_prime_set : Finset ℕ) (w_b sign_ros : ℕ → ℝ) (α A_max B_max : ℝ),
      ¬ChenBridge.IsMajorArc X α →
      c ∈ R18 →
      1 ≤ A_lo → A_lo ≤ A_hi → A_hi ≤ 2 * X →
      1 ≤ B_lo → B_lo ≤ B_hi → B_hi ≤ 2 * X →
      U_hi ≤ 2 * X →
      32 * (((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ (A_lo : ℝ) →
      32 * (((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ (B_lo : ℝ) →
      0 < D_ros → 0 < D_b → 5 ≤ P₁ →
      D_ros ≤ 2 * X → D_ros * D_b ≤ 2 * X →
      512 * (D_ros : ℝ) ^ 2 * (D_b : ℝ) ^ 2 * ((((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2 ≤ 2 * (X : ℝ) →
      64 * (D_ros : ℝ) * (D_b : ℝ) ^ 2 * min (A_hi : ℝ) (B_hi : ℝ) * (((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (X : ℝ) →
      0 ≤ A_max → 0 ≤ B_max →
      (if use_p1 = true then
          ∀ p₁ ∈ P1_set, Nat.Prime p₁ ∧ P₁ ≤ p₁ ∧
            p₁ ≤ min D_ros (Nat.floor (min ((A_lo : ℝ) / 2) ((B_lo : ℝ) / 2) / (8 * (((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4)))
        else P1_set = {1}) →
      (∀ d_b ∈ B_set, 1 ≤ d_b ∧ d_b ≤ D_b ∧ ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < P₁) →
      (∀ d_b ∈ B_set, |w_b d_b| ≤ 1) →
      (∀ k : ℕ, |sign_ros k| ≤ 1) →
      (∀ p₁ ∈ P1_set, cap p₁ * (if use_p1 = true then p₁ else 1) ≤ D_ros) →
      (∀ p ∈ P_prime_set, Nat.Prime p ∧ P₁ ≤ p ∧
        (if use_p1 = true then ∀ p₁ ∈ P1_set, p < p₁ else True)) →
      (∀ s ∈ P_prime_set.powerset, ∀ p₁ ∈ P1_set, s.prod id < cap p₁ →
        (let ps := s.sort (fun x1 x2 => x1 ≥ x2)
         ∀ i < ps.length, activeStep i = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁) →
        s.card ≤ K_max ∧ ChenBridge.capacity id (cap p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2))) →
      ∀ (a b : ℕ → ℂ),
        (∀ m ∈ Finset.Ioc A_lo A_hi, ‖a m‖ ≤ A_max) →
        (∀ n ∈ Finset.Ioc B_lo B_hi, ‖b n‖ ≤ B_max) →
        ‖∑ p₁ ∈ P1_set, ∑ d_b ∈ B_set, (w_b d_b : ℂ) *
            ∑ s ∈ P_prime_set.powerset,
              have ps := s.sort (fun x1 x2 => x1 ≥ x2)
              if s.prod id < cap p₁ ∧
                  ∀ i < ps.length, activeStep i = true →
                    (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁ then
                (sign_ros s.card : ℂ) *
                  ∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
                    if L_low < m * n ∧ m * n ≤ U_hi ∧ Nat.ModEq 18 (m * n) c ∧
                        (d_b * (if use_p1 = true then p₁ else 1)) * s.prod id ∣ m * n + 2 then
                      a m * b n * Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex (α * ((m * n : ℕ) : ℝ))
                    else 0
              else 0‖ ≤
          324 * A_max * B_max * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ)
  minor_bilinear_mod18_caseA_minusTwo : ∀ K_max : ℕ, ∀ᶠ X : ℕ in atTop,
    ∀ (D_ros D_b P₁ L_low U_hi A_lo A_hi B_lo B_hi c : ℕ)
      (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
      (P1_set B_set P_prime_set : Finset ℕ) (w_b sign_ros : ℕ → ℝ) (α A_max B_max : ℝ),
      ¬ChenBridge.IsMajorArc X α →
      c ∈ R18 →
      1 ≤ A_lo → A_lo ≤ A_hi → A_hi ≤ 2 * X →
      1 ≤ B_lo → B_lo ≤ B_hi → B_hi ≤ 2 * X →
      U_hi ≤ 2 * X →
      32 * (((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ (A_lo : ℝ) →
      32 * (((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ (B_lo : ℝ) →
      0 < D_ros → 0 < D_b → 5 ≤ P₁ →
      D_ros ≤ 2 * X → D_ros * D_b ≤ 2 * X →
      512 * (D_ros : ℝ) ^ 2 * (D_b : ℝ) ^ 2 * ((((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2 ≤ 2 * (X : ℝ) →
      64 * (D_ros : ℝ) * (D_b : ℝ) ^ 2 * min (A_hi : ℝ) (B_hi : ℝ) * (((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (X : ℝ) →
      0 ≤ A_max → 0 ≤ B_max →
      (if use_p1 = true then
          ∀ p₁ ∈ P1_set, Nat.Prime p₁ ∧ P₁ ≤ p₁ ∧
            p₁ ≤ min D_ros (Nat.floor (min ((A_lo : ℝ) / 2) ((B_lo : ℝ) / 2) / (8 * (((4 * X : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4)))
        else P1_set = {1}) →
      (∀ d_b ∈ B_set, 1 ≤ d_b ∧ d_b ≤ D_b ∧ ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < P₁) →
      (∀ d_b ∈ B_set, |w_b d_b| ≤ 1) →
      (∀ k : ℕ, |sign_ros k| ≤ 1) →
      (∀ p₁ ∈ P1_set, cap p₁ * (if use_p1 = true then p₁ else 1) ≤ D_ros) →
      (∀ p ∈ P_prime_set, Nat.Prime p ∧ P₁ ≤ p ∧
        (if use_p1 = true then ∀ p₁ ∈ P1_set, p < p₁ else True)) →
      (∀ s ∈ P_prime_set.powerset, ∀ p₁ ∈ P1_set, s.prod id < cap p₁ →
        (let ps := s.sort (fun x1 x2 => x1 ≥ x2)
         ∀ i < ps.length, activeStep i = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁) →
        s.card ≤ K_max ∧ ChenBridge.capacity id (cap p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2))) →
      ∀ (a b : ℕ → ℂ),
        (∀ m ∈ Finset.Ioc A_lo A_hi, ‖a m‖ ≤ A_max) →
        (∀ n ∈ Finset.Ioc B_lo B_hi, ‖b n‖ ≤ B_max) →
        ‖∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
          if L_low < m * n ∧ m * n ≤ U_hi ∧ Nat.ModEq 18 (m * n - 2) c then
            a m * b n *
              (ChenBridge.rosserSieveVal use_p1 activeStep cap P1_set B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
              Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex (α * ((m * n - 2 : ℕ) : ℝ))
          else 0‖ ≤
          324 * A_max * B_max * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ)

lemma exp_bound_two_step8 : Real.exp ((10001 / 10000 : ℝ) * 2) ≤ 8 := by
  have h1 : Real.exp (20002 / 10000 : ℝ) = Real.exp (1 + 1 + 2 / 10000 : ℝ) := by ring_nf
  rw [show (10001 / 10000 : ℝ) * 2 = 20002 / 10000 by norm_num, h1,
    Real.exp_add, Real.exp_add]
  have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have he0 : Real.exp (2 / 10000 : ℝ) ≤ 101 / 100 := by
    have hneg : 1 - (2 / 10000 : ℝ) ≤ Real.exp (-(2 / 10000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(2 / 10000 : ℝ))]
    rw [Real.exp_neg] at hneg
    have hexp_pos : 0 < Real.exp (2 / 10000 : ℝ) := Real.exp_pos _
    have hmul : (9998 / 10000 : ℝ) * Real.exp (2 / 10000 : ℝ) ≤ 1 := by
      calc (9998 / 10000 : ℝ) * Real.exp (2 / 10000 : ℝ)
          ≤ (Real.exp (2 / 10000 : ℝ))⁻¹ * Real.exp (2 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hexp_pos.le
        _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
    linarith
  have h1p : 0 ≤ Real.exp 1 := (Real.exp_pos _).le
  have h2p : 0 ≤ Real.exp (2 / 10000 : ℝ) := (Real.exp_pos _).le
  have hm1 := mul_le_mul he1 he1 h1p (by norm_num)
  have hm2 := mul_le_mul hm1 he0 h2p (by norm_num)
  linarith

lemma step8_fact_ratio (c : ℝ) (hc0 : 0 ≤ c) (hc4 : c ^ 2 ≤ 64) (m k : ℕ) (hm : 16 ≤ m) :
    c ^ (m + 2 * k) / ((Nat.factorial (m + 2 * k) : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) ^ k * (c ^ m / ((Nat.factorial m : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | @succ k ih =>
    have hstep : ((Nat.factorial (m + 2 * (k + 1)) : ℕ) : ℝ) =
        ((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ) * ((Nat.factorial (m + 2 * k) : ℕ) : ℝ) := by
      rw [show m + 2 * (k + 1) = (m + 2 * k + 1) + 1 by omega, Nat.factorial_succ,
        show m + 2 * k + 1 = (m + 2 * k) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hf_pos : (0 : ℝ) < (Nat.factorial (m + 2 * k) : ℕ) := by exact_mod_cast Nat.factorial_pos _
    have h256_le : (4 * c ^ 2 : ℝ) ≤ ((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ) := by
      have ha : (16 : ℝ) ≤ ((m + 2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ m + 2 * k + 2)
      have hb : (16 : ℝ) ≤ ((m + 2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 16 ≤ m + 2 * k + 1)
      calc 4 * c ^ 2 ≤ 4 * 64 := by linarith only [hc4]
        _ = 16 * 16 := by norm_num
        _ ≤ _ := mul_le_mul ha hb (by norm_num) (by positivity)
    have hterm : c ^ (m + 2 * (k + 1)) / ((Nat.factorial (m + 2 * (k + 1)) : ℕ) : ℝ) ≤
        (1 / 4 : ℝ) * (c ^ (m + 2 * k) / ((Nat.factorial (m + 2 * k) : ℕ) : ℝ)) := by
      have hrhs : (1 / 4 : ℝ) * (c ^ (m + 2 * k) / ((Nat.factorial (m + 2 * k) : ℕ) : ℝ)) =
          c ^ (m + 2 * k) / (4 * ((Nat.factorial (m + 2 * k) : ℕ) : ℝ)) := by ring
      rw [hstep, show m + 2 * (k + 1) = (m + 2 * k) + 2 by omega, pow_add, hrhs]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hc2nn : 0 ≤ c ^ (m + 2 * k) := pow_nonneg hc0 _
      have hnum : c ^ (m + 2 * k) * c ^ 2 * (4 * ((Nat.factorial (m + 2 * k) : ℕ) : ℝ)) =
          (4 * c ^ 2) * (c ^ (m + 2 * k) * ((Nat.factorial (m + 2 * k) : ℕ) : ℝ)) := by ring
      have hden : c ^ (m + 2 * k) *
          (((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ) * ((Nat.factorial (m + 2 * k) : ℕ) : ℝ)) =
          (((m + 2 * k + 2 : ℕ) : ℝ) * ((m + 2 * k + 1 : ℕ) : ℝ)) *
            (c ^ (m + 2 * k) * ((Nat.factorial (m + 2 * k) : ℕ) : ℝ)) := by ring
      rw [hnum, hden]
      exact mul_le_mul_of_nonneg_right h256_le (mul_nonneg hc2nn hf_pos.le)
    calc c ^ (m + 2 * (k + 1)) / ((Nat.factorial (m + 2 * (k + 1)) : ℕ) : ℝ)
        ≤ (1 / 4 : ℝ) * (c ^ (m + 2 * k) / ((Nat.factorial (m + 2 * k) : ℕ) : ℝ)) := hterm
      _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * (c ^ m / ((Nat.factorial m : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 4 : ℝ) ^ (k + 1) * (c ^ m / ((Nat.factorial m : ℕ) : ℝ)) := by rw [pow_succ']; ring

lemma step8_geom_quarter_sum (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
  have h1 : ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j =
      ((1 : ℝ) - (1 / 4 : ℝ) ^ J) / (1 - 1 / 4) := by
    rw [geom_sum_eq (by norm_num)]
    have hne : (1 / 4 : ℝ) - 1 ≠ 0 := by norm_num
    field_simp; ring
  rw [h1]
  have hp : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
  calc ((1 : ℝ) - (1 / 4 : ℝ) ^ J) / (1 - 1 / 4)
      ≤ 1 / (1 - 1 / 4 : ℝ) := div_le_div_of_nonneg_right (by linarith) (by norm_num)
    _ = 4 / 3 := by norm_num

noncomputable def mk_step8_chenBrunPart
    (r0 exp_bd : ℕ) (hr0 : 8 ≤ r0)
    (e_tail e_dvd : ℝ)
    (hexp : ((2 * (r0 : ℝ) + 1) * (1 - (65536 / 390625 : ℝ)) + 2 * (65536 / 390625 : ℝ)) /
        (1 - (65536 / 390625 : ℝ)) ^ 2 ≤ (exp_bd : ℝ))
    (het : 32 / 3 * ((2 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ)) ≤ e_tail)
    (hed : 8 / 3 * ((5001 / 2500 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ)) ≤ e_dvd)
    (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (lo hi : ℕ) (hlo5 : 5 ≤ lo) (hlohi : lo ≤ hi) : ChenBrunPart lo hi := by
  let stepStart : ℕ → ℕ := fun j => 8 * j
  let r_fn : ℕ → ℕ := fun j => r0 + j
  have hs0 : stepStart 0 = 0 := rfl
  have hs_mono : Monotone stepStart := fun _ _ h => Nat.mul_le_mul_left 8 h
  have hs_term : ∀ hi1, 4 * Nat.log 2 hi1 + 10 ≤ stepStart (Nat.log 2 hi1 + 2) := fun hi1 => by
    dsimp [stepStart]; omega
  have hr_sum : ∀ J, ∑ j ∈ Finset.range J,
      (2 * (r_fn j : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j ≤ (exp_bd : ℝ) := fun J => by
    let q : ℝ := 65536 / 390625
    let B : ℝ := 2 / (1 - q)
    let A : ℝ := ((2 * (r0 : ℝ) + 1) * (1 - q) + 2 * q) / (1 - q) ^ 2
    have hq1 : 1 - q ≠ 0 := by dsimp [q]; norm_num
    have hterm_eq : ∀ j : ℕ, (2 * (r_fn j : ℝ) + 1) * (4 / 5 : ℝ) ^ stepStart j =
        (A + B * (j : ℝ)) * q ^ j - (A + B * ((j + 1 : ℕ) : ℝ)) * q ^ (j + 1) := fun j => by
      dsimp [r_fn, stepStart, A, B]
      rw [pow_mul (4 / 5 : ℝ) 8 j, show ((4 / 5 : ℝ) ^ 8) = q by dsimp [q]; norm_num]
      push_cast; rw [pow_succ]; field_simp [hq1]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm_eq j]
    have htel : ∑ j ∈ Finset.range J, ((A + B * (j : ℝ)) * q ^ j - (A + B * ((j + 1 : ℕ) : ℝ)) * q ^ (j + 1)) =
        A - (A + B * (J : ℝ)) * q ^ J := by
      induction J with | zero => simp | @succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htel]
    have hnn : 0 ≤ (A + B * (J : ℝ)) * q ^ J := by dsimp [A, B, q]; positivity
    have hA_le : A ≤ (exp_bd : ℝ) := hexp
    linarith
  have he_tail_fn : ∀ J, ∑ j ∈ Finset.range J,
      (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) /
        Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ≤ e_tail := fun J => by
    have hterm : ∀ j, (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) /
        Real.exp (-(10001 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ≤
        8 * ((1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ))) := by
      intro j
      have hdiff : (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) = 2 := by
        dsimp [stepStart]; rw [show 8 * (j + 1) - 8 * j = 8 by omega]; norm_num
      rw [hdiff, neg_mul, Real.exp_neg, div_inv_eq_mul]
      have hrat := step8_fact_ratio 2 (by norm_num) (by norm_num) (2 * r0 + 1) j (by omega)
      rw [show (2 * r0 + 1) + 2 * j = 2 * r_fn j + 1 by dsimp [r_fn]; omega] at hrat
      calc ((2 : ℝ) ^ (2 * r_fn j + 1) / ((2 * r_fn j + 1).factorial : ℝ)) * Real.exp ((10001 / 10000 : ℝ) * 2)
          ≤ ((1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ))) * 8 :=
            mul_le_mul hrat exp_bound_two_step8 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    calc ∑ j ∈ Finset.range J, _ ≤ ∑ j ∈ Finset.range J,
          8 * ((1 / 4 : ℝ) ^ j * ((2 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 8 * ((2 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ 8 * ((2 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ)) * (4 / 3) :=
          mul_le_mul_of_nonneg_left (step8_geom_quarter_sum J) (by positivity)
      _ = 32 / 3 * ((2 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ)) := by ring
      _ ≤ e_tail := het
  have he_dvd_fn : ∀ J, ∑ j ∈ Finset.range J,
      2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) ≤ e_dvd := fun J => by
    have hterm : ∀ j, 2 * ((10002 / 10000 : ℝ) * (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4)) ^ (2 * r_fn j + 1) /
        ((2 * r_fn j + 1).factorial : ℝ) ≤
        2 * ((1 / 4 : ℝ) ^ j * ((5001 / 2500 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ))) := by
      intro j
      have hdiff : (((stepStart (j + 1) - stepStart j : ℕ) : ℝ) / 4) = 2 := by
        dsimp [stepStart]; rw [show 8 * (j + 1) - 8 * j = 8 by omega]; norm_num
      rw [hdiff, show (10002 / 10000 : ℝ) * 2 = 5001 / 2500 by norm_num, mul_div_assoc]
      have hrat := step8_fact_ratio (5001 / 2500) (by norm_num) (by norm_num) (2 * r0 + 1) j (by omega)
      rw [show (2 * r0 + 1) + 2 * j = 2 * r_fn j + 1 by dsimp [r_fn]; omega] at hrat
      exact mul_le_mul_of_nonneg_left hrat (by norm_num)
    calc ∑ j ∈ Finset.range J, _ ≤ ∑ j ∈ Finset.range J,
          2 * ((1 / 4 : ℝ) ^ j * ((5001 / 2500 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 2 * ((5001 / 2500 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ 2 * ((5001 / 2500 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ)) * (4 / 3) :=
          mul_le_mul_of_nonneg_left (step8_geom_quarter_sum J) (by positivity)
      _ = 8 / 3 * ((5001 / 2500 : ℝ) ^ (2 * r0 + 1) / ((Nat.factorial (2 * r0 + 1) : ℕ) : ℝ)) := by ring
      _ ≤ e_dvd := hed
  exact mk_chenBrunPart K₀ hK₀ hMK stepStart r_fn (fun hi1 => Nat.log 2 hi1 + 2) exp_bd e_tail e_dvd
    hs0 hs_mono hs_term hr_sum he_tail_fn he_dvd_fn
    (le_trans (by positivity) het) (le_trans (by positivity) hed) lo hi hlo5 hlohi

noncomputable def chenBrunPart29_step8 :=
  mk_step8_chenBrunPart 11 29 (by decide) (4 / 10 ^ 15) (1 / 10 ^ 15)
    (by norm_num)
    (by rw [show 2 * 11 + 1 = 23 by rfl]; norm_num [Nat.factorial])
    (by rw [show 2 * 11 + 1 = 23 by rfl]; norm_num [Nat.factorial])

noncomputable def chenBrunPart21 :=
  mk_step8_chenBrunPart 8 21 (by decide) (4 / 10 ^ 9) (1 / 10 ^ 9)
    (by norm_num)
    (by rw [show 2 * 8 + 1 = 17 by rfl]; norm_num [Nat.factorial])
    (by rw [show 2 * 8 + 1 = 17 by rfl]; norm_num [Nat.factorial])

noncomputable def chenBrunPart36 :=
  mk_step8_chenBrunPart 14 36 (by decide) (1 / 10 ^ 21) (1 / 10 ^ 21)
    (by norm_num)
    (by rw [show 2 * 14 + 1 = 29 by rfl]; norm_num [Nat.factorial])
    (by rw [show 2 * 14 + 1 = 29 by rfl]; norm_num [Nat.factorial])

noncomputable def N_cut (N : ℕ) : ℕ :=
  ⌊(2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10⌋₊

noncomputable def hiI (N : ℕ) : Finset ℕ :=
  Finset.Ioc (N_cut N) (2 * N)

noncomputable def loI (N : ℕ) : Finset ℕ :=
  Finset.Ioc (winLo N) (N_cut N)

lemma hiI_subset_winI : ∀ᶠ N : ℕ in atTop, hiI N ⊆ winI N := by
  have hlog : ∀ᶠ N : ℕ in atTop,
      1 ≤ (2 * (N : ℝ)) ^ (1 / 200 : ℝ) ∧ (Real.log (2 * (N : ℝ))) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 200 : ℝ) := by
    have h1' : ∀ᶠ N : ℕ in atTop, 1 ≤ (2 * (N : ℝ)) ^ (1 / 200 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)
    have h2 : ∀ᶠ N : ℕ in atTop, Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 2000 : ℝ) := by
      have hp : ∀ᶠ N : ℕ in atTop, (2 * (N : ℝ)) ^ (1 / 4000 : ℝ) ≥ 4000 := by
        filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4000]
          with N hN
        have : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
        exact hN.trans (Real.rpow_le_rpow (Nat.cast_nonneg N) this (by norm_num))
      filter_upwards [hp, eventually_ge_atTop 2] with N hN hN2
      have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      have hsub : Real.log ((2 * (N : ℝ)) ^ (1 / 4000 : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 4000 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2Npos _)).trans (by linarith)
      rw [Real.log_rpow h2Npos] at hsub
      have hmul : Real.log (2 * (N : ℝ)) ≤ 4000 * (2 * (N : ℝ)) ^ (1 / 4000 : ℝ) := by linarith
      calc Real.log (2 * (N : ℝ))
          ≤ (2 * (N : ℝ)) ^ (1 / 4000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4000 : ℝ) := by
            have := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg h2Npos.le (1 / 4000 : ℝ))
            linarith
        _ = (2 * (N : ℝ)) ^ (1 / 2000 : ℝ) := by rw [← Real.rpow_add h2Npos]; norm_num
    filter_upwards [h1', h2, eventually_ge_atTop 2] with N h1N h2N hN2
    have hln : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
    refine ⟨h1N, ?_⟩
    calc (Real.log (2 * (N : ℝ))) ^ 10 ≤ ((2 * (N : ℝ)) ^ (1 / 2000 : ℝ)) ^ 10 := pow_le_pow_left₀ hln h2N 10
      _ = (2 * (N : ℝ)) ^ (1 / 200 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        congr 1; norm_num
  filter_upwards [hlog, eventually_ge_atTop 4] with N ⟨hN1, hN2⟩ hN4
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hwinLo_le : winLo N ≤ N_cut N := by
    rw [winLo, N_cut]
    apply Nat.floor_mono
    rw [le_div_iff₀ (pow_pos hlog_pos 10)]
    have hsplit : 2 * (N : ℝ) = (2 * (N : ℝ)) ^ (99 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add h2Npos]; norm_num
    have h100 : (2 * (N : ℝ)) ^ (1 / 200 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)
    calc (2 * (N : ℝ)) ^ (99 / 100 : ℝ) * (Real.log (2 * (N : ℝ))) ^ 10
        ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left hN2 (Real.rpow_nonneg h2Npos.le _)
      _ ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left h100 (Real.rpow_nonneg h2Npos.le _)
      _ = 2 * (N : ℝ) := hsplit.symm
  intro p hp
  have hp' := mem_Ioc.mp hp
  exact mem_Ioc.mpr ⟨hwinLo_le.trans_lt hp'.1, hp'.2⟩

noncomputable def bpS_K0 : ℕ :=
  max 10000 DraftStage1.mertensSecond_K0_quarter.choose

noncomputable def bpS (N : ℕ) : ChenBrunPart 5 (max 5 (Y_mid N)) :=
  have hK0 : 10000 ≤ bpS_K0 := le_max_left _ _
  have hM : ∀ a b : ℕ, bpS_K0 ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ Finset.Ico (a + 1) (b + 1) with Nat.Prime p, (1 : ℝ) / p ≤ 1 / 4 := fun a b ha hab hb =>
    DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb
  chenBrunPart29_step8 bpS_K0 hK0 hM 5 (max 5 (Y_mid N)) (le_rfl) (le_max_left _ _)

noncomputable def B_U (N k : ℕ) : ℝ := brunU_part (bpS N) k
noncomputable def B_L (N k : ℕ) : ℝ := brunL_part (bpS N) k

noncomputable def R_L_sum (N q : ℕ) : ℝ :=
  ∑ d ∈ (ChenBridge.prodPrimesIco (Y_mid N) (z_chen N)).divisors,
    if d ∣ q then
      MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
        (ChenBridge.prodPrimesIco (Y_mid N) (z_chen N)) ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊ d
    else 0

lemma Y_mid_ge_five_and_le_z :
    ∀ᶠ N : ℕ in atTop, 5 ≤ Y_mid N ∧ Y_mid N + 1 ≤ z_chen N ∧ 16 ≤ z_chen N := by
  have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 55 / 1000000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 5
  have h2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  filter_upwards [h1, h2, eventually_ge_atTop 16] with N h1N h2N hN16
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have h1' : (5 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) :=
    h1N.trans (Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by norm_num))
  have h2' : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
    h2N.trans (Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by norm_num))
  have hY5 : 5 ≤ Y_mid N := by
    have hceil : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := by rw [Y_mid]; exact Nat.le_ceil _
    have hlt : (4 : ℝ) < (Y_mid N : ℝ) := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast hlt)
  have hz16 : 16 ≤ z_chen N := by
    have hceil : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := by rw [z_chen]; exact Nat.le_ceil _
    have hlt : (15 : ℝ) < (z_chen N : ℝ) := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast hlt)
  have hYz1 : Y_mid N + 1 ≤ z_chen N := by
    have hY_lt : (Y_mid N : ℝ) < (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    have hgap : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 2 ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have h16_r : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := h2'
      have h55_le : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have hsq : ((2 * (N : ℝ)) ^ (1 / 16 : ℝ)) ^ 2 = (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; norm_num
      have h16_4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 16 : ℝ) := by
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) (1 / 16 : ℝ), h16_r, hsq]
      nlinarith [h55_le, hsq, h16_4]
    have hceil_z : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := by rw [z_chen]; exact Nat.le_ceil _
    have hlt_z : (Y_mid N : ℝ) + 1 < (z_chen N : ℝ) := by linarith
    exact_mod_cast hlt_z.le
  exact ⟨hY5, hYz1, hz16⟩

lemma prodPrimesIco_squarefree (lo hi : ℕ) : Squarefree (ChenBridge.prodPrimesIco lo hi) := by
  unfold ChenBridge.prodPrimesIco
  have hsq : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → Squarefree (∏ p ∈ s, p) := by
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hap : Nat.Prime a := hs a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hap (hs p (Finset.mem_insert_of_mem hp))).mpr (fun h => ha (h ▸ hp))
      exact (Nat.squarefree_mul hcop).mpr ⟨hap.squarefree, ih fun p hp => hs p (Finset.mem_insert_of_mem hp)⟩
  exact hsq _ fun p hp => (mem_filter.mp hp).2

lemma hdvd_finset_prod_prime {p : ℕ} {s : Finset ℕ} (hp : Nat.Prime p) (h : p ∣ ∏ r ∈ s, r) :
    ∃ r ∈ s, p ∣ r := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.dvd_one] at h; exact absurd h hp.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with ha' | hs'
    · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
    · obtain ⟨r, hr, hpr⟩ := ih hs'; exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩

lemma R_L_sum_le_ind_lt :
    ∀ᶠ N : ℕ in atTop, ∀ {q : ℕ}, 0 < q → R_L_sum N q ≤ ind_lt (Y_mid N) (z_chen N) q := by
  filter_upwards [Y_mid_ge_five_and_le_z] with N ⟨_, _, hz16⟩ q hq
  let P := ChenBridge.prodPrimesIco (Y_mid N) (z_chen N)
  let D := ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊
  have hP0 : P ≠ 0 := ChenBridge.prodPrimesIco_ne_zero _ _
  have hsq : Squarefree P := prodPrimesIco_squarefree _ _
  have hD_lt : ∀ p ∈ P.primeFactors, p < D := by
    intro p hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    change p ∣ ∏ r ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, r at hp_dvd
    obtain ⟨r, hr, hpr⟩ := hdvd_finset_prod_prime hp_pr hp_dvd
    have hr_pr := (mem_filter.mp hr).2
    have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hp_pr hr_pr).mp hpr
    have hz1 : (1 : ℝ) < z_chen N := by exact_mod_cast (by omega : 1 < z_chen N)
    have hlt_z : (p : ℝ) < (z_chen N : ℝ) := by
      exact_mod_cast (hpr_eq ▸ (mem_Ico.mp (mem_filter.mp hr).1).2)
    have hs0 : 1 ≤ ChenBridge.chen_s0 := by norm_num [ChenBridge.chen_s0]
    have hz_le : (z_chen N : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz1.le hs0
    exact_mod_cast hlt_z.trans_le (hz_le.trans (Nat.le_ceil _))
  have hcert := MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight_certificate hsq hP0 hD_lt
  let g := Nat.gcd q P
  have hg_dvd : g ∣ P := Nat.gcd_dvd_right q P
  have hg_ne0 : g ≠ 0 := fun h0 => hP0 (zero_dvd_iff.mp (h0 ▸ hg_dvd))
  have hsum_eq : R_L_sum N q = ∑ d ∈ g.divisors, MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight P D d := by
    rw [R_L_sum, ← Finset.sum_filter]
    apply Finset.sum_congr
    · ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hg_ne0, not_false_eq_true, and_true]
      exact ⟨fun ⟨hd, hdq⟩ => Nat.dvd_gcd hdq (by simpa [P] using hd.1),
        fun hd => ⟨⟨by simpa [P] using hd.trans hg_dvd, hP0⟩, hd.trans (Nat.gcd_dvd_left _ _)⟩⟩
    · intro d _; rfl
  rw [hsum_eq]
  have hros := MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight_divisor_sum hcert hg_dvd
  apply hros.trans_eq
  have hind_iff : g = 1 ↔ ∀ r ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, ¬r ∣ q := by
    rw [← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro hcop r hr hrd
      have hrP : r ∣ P := by
        change r ∣ ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, p
        exact Finset.dvd_prod_of_mem _ hr
      have h1 : r ∣ Nat.gcd q P := Nat.dvd_gcd hrd hrP
      rw [hcop.gcd_eq_one] at h1
      exact (mem_filter.mp hr).2.ne_one (Nat.dvd_one.mp h1)
    · intro hall
      by_contra hnc
      have hne1 : Nat.gcd q P ≠ 1 := fun h => hnc h
      obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
      have hrP : r ∣ ∏ p ∈ (Finset.Ico (Y_mid N) (z_chen N)).filter Nat.Prime, p :=
        hr_dvd.trans (Nat.gcd_dvd_right q P)
      obtain ⟨p, hp, hrp⟩ := hdvd_finset_prod_prime hr_pr hrP
      have hpeq : r = p := (Nat.prime_dvd_prime_iff_eq hr_pr (mem_filter.mp hp).2).mp hrp
      exact hall p hp (hpeq ▸ hr_dvd.trans (Nat.gcd_dvd_left q P))
  unfold ind_lt
  by_cases hg : g = 1
  · simp only [hg, ↓reduceIte]
    split_ifs with ha
    · rfl
    · exact absurd (hind_iff.mp hg) ha
  · simp only [hg, ↓reduceIte]
    split_ifs with ha
    · exact absurd (hind_iff.mpr ha) hg
    · rfl

lemma B_U_mul_R_L_add_diff_le :
    ∀ᶠ N : ℕ in atTop, ∀ {q : ℕ}, 0 < q →
      B_U N q * R_L_sum N q + (B_L N q - B_U N q) ≤ ind_lt 5 (z_chen N) q := by
  filter_upwards [Y_mid_ge_five_and_le_z, R_L_sum_le_ind_lt] with N ⟨hY5, hYz1, _⟩ hR q hq
  have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right hY5
  have hBU := brunU_part_sub_ind_lt_le (bpS N) q
  have hBL := brunL_part_le_ind_lt (bpS N) q
  have hind_eq : ind_lt 5 (max 5 (Y_mid N)) q = ind_lt 5 (Y_mid N) q := by rw [hmax]
  have hBU0 : 0 ≤ B_U N q - ind_lt 5 (Y_mid N) q := hind_eq ▸ hBU.1
  have hBL_le : B_L N q ≤ ind_lt 5 (Y_mid N) q := hind_eq ▸ hBL
  have hR_le : R_L_sum N q ≤ ind_lt (Y_mid N) (z_chen N) q := hR hq
  have hind2_le : ind_lt (Y_mid N) (z_chen N) q ≤ 1 := by unfold ind_lt; split <;> norm_num
  have hind1_nn : 0 ≤ ind_lt 5 (Y_mid N) q := by unfold ind_lt; split <;> norm_num
  have hYz : Y_mid N ≤ z_chen N := by omega
  have hprod_eq : ind_lt 5 (Y_mid N) q * ind_lt (Y_mid N) (z_chen N) q = ind_lt 5 (z_chen N) q := by
    have hite : ∀ {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R],
        (R ↔ P ∧ Q) →
        (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = if R then (1 : ℝ) else 0 := by
      intro P Q R _ _ _ hiff
      rcases Classical.em P with hP | hP <;>
        rcases Classical.em Q with hQ | hQ <;>
        rcases Classical.em R with hR | hR <;>
        simp_all
    unfold ind_lt
    refine hite ?_
    simp only [mem_filter, mem_Ico]
    exact ⟨fun h => ⟨fun r ⟨⟨h1, h2⟩, hp⟩ => h r ⟨⟨h1, lt_of_lt_of_le h2 hYz⟩, hp⟩,
        fun r ⟨⟨h1, h2⟩, hp⟩ => h r ⟨⟨hY5.trans h1, h2⟩, hp⟩⟩,
      fun ⟨hA, hB⟩ r ⟨⟨h1, h2⟩, hp⟩ =>
        if hlt : r < Y_mid N then hA r ⟨⟨h1, hlt⟩, hp⟩ else hB r ⟨⟨not_lt.mp hlt, h2⟩, hp⟩⟩
  have h1 : B_U N q * R_L_sum N q + (B_L N q - B_U N q) ≤ ind_lt 5 (Y_mid N) q * R_L_sum N q := by
    by_cases hRnn : 0 ≤ R_L_sum N q
    · have := mul_le_mul_of_nonneg_left (hR_le.trans hind2_le) hBU0
      linarith
    · have hneg : R_L_sum N q ≤ 0 := (not_le.mp hRnn).le
      have := mul_nonpos_of_nonneg_of_nonpos hBU0 hneg
      linarith
  exact h1.trans ((mul_le_mul_of_nonneg_left hR_le hind1_nn).trans_eq hprod_eq)

noncomputable def A1_only (N c p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p then
    Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) *
      (B_U N (p + 2) * R_L_sum N (p + 2) + (B_L N (p + 2) - B_U N (p + 2)))
  else 0

noncomputable def tinyF_chen (N c p : ℕ) : ℝ :=
  if p ∈ winI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p ∧ ∀ q ∈ primes5 (Y_mid N), ¬q ∣ p + 2 then
    Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
  else 0

lemma A1_only_le_tinyF_chen : ∀ᶠ N : ℕ in atTop, ∀ c p : ℕ, A1_only N c p ≤ tinyF_chen N c p := by
  filter_upwards [hiI_subset_winI, Y_mid_ge_five_and_le_z, B_U_mul_R_L_add_diff_le, eventually_ge_atTop 2]
    with N hsub ⟨hY5, hYz1, _⟩ hBR hN2 c p
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos (z_chen N - 1)).le
  have htf_nn : 0 ≤ tinyF_chen N c p := by
    unfold tinyF_chen
    split_ifs
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))) hmn_nn
    · exact le_rfl
  by_cases hp : p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p
  · have hbr := hBR (q := p + 2) (by omega)
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.2.pos
      have hp2N : (p : ℝ) ≤ 2 * (N : ℝ) := by
        have := (mem_Ioc.mp hp.1).2
        exact_mod_cast (by omega : p ≤ 2 * N)
      exact Real.log_le_log hp0 hp2N
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.2.one_le)
    rw [A1_only]; split_ifs
    by_cases hcov : ∀ q ∈ primes5 (Y_mid N), ¬q ∣ p + 2
    · rw [tinyF_chen]; split_ifs with ht
      · have hind_le : ind_lt 5 (z_chen N) (p + 2) ≤ 1 := by unfold ind_lt; split <;> norm_num
        calc Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) * _
            ≤ Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) * 1 :=
              mul_le_mul_of_nonneg_left (hbr.trans hind_le) (mul_nonneg hlog_nn hmn_nn)
          _ ≤ Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right hlog_le hmn_nn
      · exact absurd ⟨hsub hp.1, hp.2.1, hp.2.2, hcov⟩ ht
    · push Not at hcov
      obtain ⟨q, hq, hqd⟩ := hcov
      have hq_mem : q ∈ (Finset.Ico 5 (z_chen N)).filter Nat.Prime := by
        rw [primes5] at hq
        have h1 := mem_filter.mp hq
        have h1' := mem_Ico.mp h1.1
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1'.1, lt_of_lt_of_le h1'.2 hYz1⟩, h1.2⟩
      have hind0 : ind_lt 5 (z_chen N) (p + 2) = 0 := by
        unfold ind_lt; split_ifs with h
        · exact absurd hqd (h q hq_mem)
        · rfl
      have hzero : B_U N (p + 2) * R_L_sum N (p + 2) + (B_L N (p + 2) - B_U N (p + 2)) ≤ 0 := hind0 ▸ hbr
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlog_nn hmn_nn) hzero).trans htf_nn
  · rw [A1_only]; split_ifs
    exact htf_nn

lemma modelNorm5_le_of_mertens :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → modelNorm5 X ≤ C * Real.log (X : ℝ) := by
  obtain ⟨c_m, hc_m, hmert⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  let M0 := GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant
  let B := |M0| + c_m / Real.log 2 + 1
  refine ⟨Real.exp (B + 2), Real.exp_pos _, ?_⟩
  intro X hX2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  have hlogX_pos : 0 < Real.log (X : ℝ) := hlog2.trans_le hlogX
  have hm := (abs_le.mp (hmert X hX2)).2
  have hsum_rec : (∑ p ∈ primes5 X, (1 : ℝ) / p) ≤ Real.log (Real.log (X : ℝ)) + B := by
    have hsub : primes5 X ⊆ GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo X := by
      intro p hp
      rw [primes5] at hp
      have h1 := mem_filter.mp hp
      have h1' := mem_Ico.mp h1.1
      rw [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo]
      exact mem_filter.mpr ⟨mem_range.mpr h1'.2, h1.2⟩
    have hprs : ∑ p ∈ primes5 X, (1 : ℝ) / p ≤
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum X := by
      rw [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
    have hdiv : c_m / Real.log (X : ℝ) ≤ c_m / Real.log 2 :=
      div_le_div_of_nonneg_left hc_m.le hlog2 hlogX
    have hM0 : M0 ≤ |M0| := le_abs_self M0
    linarith [hprs, hm, hdiv, hM0]
  have hsum_sq : (∑ p ∈ primes5 X, 2 * ((p : ℝ)⁻¹) ^ 2) ≤ 2 := by
    have hsub : primes5 X ⊆ Finset.Ioc 1 X := by
      intro p hp
      rw [primes5] at hp
      have h1 := mem_Ico.mp (mem_filter.mp hp).1
      exact mem_Ioc.mpr ⟨by omega, Nat.lt_succ_iff.mp h1.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 2 * ((p : ℝ)⁻¹) ^ 2)
      hsub (fun _ _ _ => by positivity)
    have hsub_ind : ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Finset.Ico 2 (m + 1), ((n : ℝ)⁻¹) ^ 2 ≤ 1 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ r hr ihr =>
        rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ r + 1)]
        have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
        have hr1 : (0 : ℝ) < (r + 1 : ℝ) := by positivity
        have hinv : (((r + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          push_cast
          rw [inv_eq_one_div, div_pow, one_pow, div_sub_div _ _ hr0.ne' hr1.ne',
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        push_cast at hinv ⊢
        linarith [ihr, hinv]
    have htel : ∑ n ∈ Finset.Ioc 1 X, ((n : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have hX1 : 0 ≤ 1 / (X : ℝ) := by positivity
      have hIoc : Finset.Ioc 1 X = Finset.Ico 2 (X + 1) := rfl
      rw [hIoc]
      linarith [hsub_ind X (by omega), hX1]
    have h2 : ∑ n ∈ Finset.Ioc 1 X, 2 * ((n : ℝ)⁻¹) ^ 2 ≤ 2 * (1 : ℝ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left htel (by norm_num)
    exact h1.trans (h2.trans (by norm_num))
  have hprod_le : modelNorm5 X ≤ Real.exp (∑ p ∈ primes5 X, ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2)) := by
    rw [modelNorm5.eq_1, ← Finset.prod_inv_distrib, Real.exp_sum]
    have hprod_le_fn : ∀ s : Finset ℕ, (∀ p ∈ s, 5 ≤ p) →
        ∏ p ∈ s, (1 - (p : ℝ)⁻¹)⁻¹ ≤ ∏ p ∈ s, Real.exp ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha5 : 5 ≤ a := hs a (Finset.mem_insert_self a s)
        have ha_inv : (a : ℝ)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast ha5)
        have hsub : 0 < 1 - (a : ℝ)⁻¹ := by linarith
        have hmul : 1 ≤ (1 - (a : ℝ)⁻¹) * (1 + ((a : ℝ)⁻¹ + 2 * ((a : ℝ)⁻¹) ^ 2)) := by
          have hpos_sq : 0 ≤ ((a : ℝ)⁻¹) ^ 2 * (1 - 2 * (a : ℝ)⁻¹) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith [sq_nonneg ((a : ℝ)⁻¹), hpos_sq]
        have hinv : (1 - (a : ℝ)⁻¹)⁻¹ ≤ 1 + ((a : ℝ)⁻¹ + 2 * ((a : ℝ)⁻¹) ^ 2) := by
          rw [inv_eq_one_div, div_le_iff₀ hsub]
          linarith [hmul]
        have h1 : (1 - (a : ℝ)⁻¹)⁻¹ ≤ Real.exp ((a : ℝ)⁻¹ + 2 * ((a : ℝ)⁻¹) ^ 2) :=
          hinv.trans ((add_comm 1 _).le.trans (Real.add_one_le_exp _))
        exact mul_le_mul h1 (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
          (Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by
            have hp5 := hs p (Finset.mem_insert_of_mem hp)
            have : (p : ℝ)⁻¹ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp5)
            linarith)) (Real.exp_pos _).le
    exact hprod_le_fn (primes5 X) fun p hp => by rw [primes5] at hp; exact (mem_Ico.mp (mem_filter.mp hp).1).1
  have hexp_le : (∑ p ∈ primes5 X, ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2)) ≤ Real.log (Real.log (X : ℝ)) + (B + 2) := by
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ p ∈ primes5 X, (p : ℝ)⁻¹ = ∑ p ∈ primes5 X, (1 : ℝ) / p := by simp_rw [one_div]
    linarith [hsum_rec, hsum_sq]
  calc modelNorm5 X ≤ Real.exp (∑ p ∈ primes5 X, ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2)) := hprod_le
    _ ≤ Real.exp (Real.log (Real.log (X : ℝ)) + (B + 2)) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (Real.log (Real.log (X : ℝ))) * Real.exp (B + 2) := Real.exp_add _ _
    _ = Real.exp (B + 2) * Real.log (X : ℝ) := by rw [Real.exp_log hlogX_pos, mul_comm]

lemma tinyF_chen_le_tinyPairModel :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ b ∈ winI N,
      0 ≤ tinyF_chen N c b ∧ tinyF_chen N c b ≤ K₀ * tinyPairModel N c b := by
  obtain ⟨C, hC, hCm⟩ := modelNorm5_le_of_mertens
  let K₀ := (10 ^ 12 : ℝ) * C
  refine ⟨K₀, by positivity, ?_⟩
  filter_upwards [Y_mid_ge_five_and_le_z, eventually_ge_atTop 16] with N ⟨hY5, hYz1, hz16⟩ hN16 c _ b hb
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos (z_chen N - 1)).le
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have htf_nn : 0 ≤ tinyF_chen N c b := by
    unfold tinyF_chen
    split_ifs
    · exact mul_nonneg (Real.log_nonneg h2N1) hmn_nn
    · exact le_rfl
  refine ⟨htf_nn, ?_⟩
  by_cases hcond : b ∈ winI N ∧ b ≡ c [MOD 18] ∧ Nat.Prime b ∧ ∀ q ∈ primes5 (Y_mid N), ¬q ∣ b + 2
  · have hb_gt : Y_mid N < b := by
      have hwin := (mem_Ioc.mp hcond.1).1
      have h2N_32 : (32 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 32 ≤ 2 * N)
      have h1 : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) + 1 := by
        have := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (55 / 1000000 : ℝ) ≤ 1 / 2)
        linarith
      have h2 : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * 2 ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by
        have h24 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (49 / 100 : ℝ) := by
          have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 32) h2N_32 (by norm_num : (0 : ℝ) ≤ 49 / 100)
          have h32 : (2 : ℝ) ≤ (32 : ℝ) ^ (49 / 100 : ℝ) := by
            have h32_eq : (32 : ℝ) = 2 ^ (5 : ℝ) := by norm_num
            rw [h32_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 5 * (49 / 100))
          exact h32.trans this
        calc (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * 2
            ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (49 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left h24 (Real.rpow_nonneg (by positivity) _)
          _ = (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      have h3 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      have hceil_le_floor : Y_mid N ≤ winLo N := by
        have hY_lt : (Y_mid N : ℝ) < (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 :=
          Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
        have hwin_gt : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) < (winLo N : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hlt_r : (Y_mid N : ℝ) < (winLo N : ℝ) + 1 := by linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt_r)
      omega
    have hb_cram : cramer5 (Y_mid N) b = modelNorm5 (Y_mid N) := by
      unfold cramer5; split_ifs with hq
      · rfl
      · push Not at hq
        obtain ⟨q, hq, hqd⟩ := hq
        rw [primes5] at hq
        have hq_pr := (mem_filter.mp hq).2
        have hq_lt : q ≤ Y_mid N := Nat.lt_succ_iff.mp (mem_Ico.mp (mem_filter.mp hq).1).2
        rcases hcond.2.2.1.eq_one_or_self_of_dvd q hqd with rfl | rfl
        · exact absurd rfl hq_pr.ne_one
        · omega
    have hb2_cram : cramer5 (Y_mid N) (b + 2) = modelNorm5 (Y_mid N) := by
      unfold cramer5; split_ifs with h
      · rfl
      · exact absurd hcond.2.2.2 h
    have htp_eq : tinyPairModel N c b = 3 * modelNorm5 (Y_mid N) ^ 2 := by
      unfold tinyPairModel; split_ifs with h
      · rw [hb_cram, hb2_cram]; ring
      · exact absurd ⟨hcond.1, hcond.2.1⟩ h
    have hlog_cmp : Real.log (2 * (N : ℝ)) ≤ 10 ^ 5 * modelNorm5 (Y_mid N) := by
      have hm_lb := real_log_div_three_le_modelNorm5 (Y_mid N)
      have hm_nn : 0 ≤ modelNorm5 (Y_mid N) := (modelNorm5_pos (Y_mid N)).le
      have h2NY : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) + 1 := by
        rw [Y_mid]; exact (Nat.le_ceil _).trans (by linarith only)
      have hlogY : (55 / 1000000 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log ((Y_mid N : ℝ) + 1) := by
        rw [← Real.log_rpow (by positivity)]
        exact Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) h2NY
      linarith [hm_lb, hlogY, hm_nn]
    have hmz_le : modelNorm5 (z_chen N - 1) ≤ C * Real.log (2 * (N : ℝ)) := by
      have hz2 : 2 ≤ z_chen N - 1 := by omega
      have hzl : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have hz_le : z_chen N ≤ 2 * N := by
          rw [z_chen]; exact Nat.ceil_le.mpr (by
            have := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 8 : ℝ) ≤ 1)
            simpa only [Real.rpow_one, Nat.cast_mul, Nat.cast_ofNat] using this)
        have hnat : z_chen N - 1 ≤ 2 * N := by omega
        exact_mod_cast hnat
      have h1 := hCm (z_chen N - 1) hz2
      have h2 := Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hzl
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
    rw [tinyF_chen]; split_ifs
    rw [htp_eq]
    calc Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
        ≤ Real.log (2 * (N : ℝ)) * (C * Real.log (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hmz_le (Real.log_nonneg h2N1)
      _ = C * Real.log (2 * (N : ℝ)) ^ 2 := by ring
      _ ≤ C * (10 ^ 5 * modelNorm5 (Y_mid N)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h2N1) hlog_cmp 2) hC.le
      _ ≤ (10 ^ 12 * C) * (3 * modelNorm5 (Y_mid N) ^ 2) := by
          have : 0 ≤ C * modelNorm5 (Y_mid N) ^ 2 := by positivity
          nlinarith
  · rw [tinyF_chen]; split_ifs
    have htp_nn : 0 ≤ tinyPairModel N c b := by
      unfold tinyPairModel
      split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds _ _).1) (cramer5_bounds _ _).1
      · exact le_rfl
    exact mul_nonneg (by positivity) htp_nn

lemma boxConv_loI_tinyPairModel_le :
    ∀ᶠ N : ℕ in atTop, ∀ c₁ c₂ m : ℕ, m ≤ 2 * N → 0 < m →
      ∀ {K : ℝ}, 0 ≤ K → ∀ h : ℕ → ℝ,
        (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * tinyPairModel N c₂ b) →
          ∑ a ∈ loI N with m - a ∈ winI N, tinyPairModel N c₁ a * h (m - a) ≤
            (1 / 10 ^ 15 : ℝ) * (K + 1) * (N : ℝ) * singSeries5 m := by
  obtain ⟨C, hC, hCm⟩ := modelNorm5_le_of_mertens
  have hlog : ∀ᶠ N : ℕ in atTop, (2 * 144 * 10 ^ 15 * C ^ 4 : ℝ) ≤ (Real.log (2 * (N : ℝ))) ^ 6 := by
    have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 6)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop
      (2 * 144 * 10 ^ 15 * C ^ 4)
    filter_upwards [h1, eventually_ge_atTop 2] with N hN hN2
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    dsimp only [Function.comp_def] at hN
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast (by omega : N ≤ 2 * N))
    have hrp : Real.log (N : ℝ) ^ (6 : ℝ) ≤ Real.log (2 * (N : ℝ)) ^ (6 : ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg h1N) hlog_le (by norm_num)
    exact hN.trans (by simpa only [Real.rpow_ofNat] using hrp)
  filter_upwards [Y_mid_ge_five_and_le_z, hlog, eventually_ge_atTop 4] with N ⟨hY5, _, _⟩ hlogN hN4 c₁ c₂ m hm2N hm0 K hK h hh
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hsing : 1 ≤ singSeries5 m := singSeries5_ge_one m
  have hY2N : Y_mid N ≤ 2 * N := by
    rw [Y_mid]; exact Nat.ceil_le.mpr (by
      have := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (55 / 1000000 : ℝ) ≤ 1)
      simpa only [Real.rpow_one, Nat.cast_mul, Nat.cast_ofNat] using this)
  have hmY : modelNorm5 (Y_mid N) ≤ C * Real.log (2 * (N : ℝ)) := by
    have h1 := hCm (Y_mid N) (by omega)
    have h2 : Real.log (Y_mid N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Y_mid N)) (by exact_mod_cast hY2N)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
  have htp_ub : ∀ c a, tinyPairModel N c a ≤ 3 * C ^ 2 * (Real.log (2 * (N : ℝ))) ^ 2 := by
    intro c a
    unfold tinyPairModel
    split_ifs
    · have hc1 := (cramer5_bounds (Y_mid N) a).2.trans hmY
      have hc2 := (cramer5_bounds (Y_mid N) (a + 2)).2.trans hmY
      have hmul := mul_le_mul hc1 hc2 (cramer5_bounds _ _).1 (by positivity)
      calc 3 * cramer5 (Y_mid N) a * cramer5 (Y_mid N) (a + 2)
          ≤ 3 * ((C * Real.log (2 * (N : ℝ))) * (C * Real.log (2 * (N : ℝ)))) := by linarith only [hmul]
        _ = 3 * C ^ 2 * (Real.log (2 * (N : ℝ))) ^ 2 := by ring
    · positivity
  have hterm : ∀ a ∈ (loI N).filter (fun a => m - a ∈ winI N),
      tinyPairModel N c₁ a * h (m - a) ≤ (K + 1) * (9 * C ^ 4 * (Real.log (2 * (N : ℝ))) ^ 4) := by
    intro a ha
    have ha_w := (mem_filter.mp ha).2
    have h0 := (hh (m - a) ha_w).1
    have hle := (hh (m - a) ha_w).2
    have ha1 := htp_ub c₁ a
    have ha2 := (hle.trans (mul_le_mul_of_nonneg_left (htp_ub c₂ (m - a)) hK))
    have htp1_nn : 0 ≤ tinyPairModel N c₁ a := by
      unfold tinyPairModel; split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds _ _).1) (cramer5_bounds _ _).1
      · exact le_rfl
    have hK_le : K ≤ K + 1 := by linarith only
    calc tinyPairModel N c₁ a * h (m - a)
        ≤ (3 * C ^ 2 * (Real.log (2 * (N : ℝ))) ^ 2) * (K * (3 * C ^ 2 * (Real.log (2 * (N : ℝ))) ^ 2)) :=
          mul_le_mul ha1 ha2 h0 (by positivity)
      _ ≤ (K + 1) * (9 * C ^ 4 * (Real.log (2 * (N : ℝ))) ^ 4) := by
          have : 0 ≤ C ^ 4 * (Real.log (2 * (N : ℝ))) ^ 4 := by positivity
          nlinarith [hK_le]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (((loI N).filter (fun a => m - a ∈ winI N)).card : ℝ) ≤ (2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10 := by
    have hs := Finset.card_le_card (Finset.filter_subset (fun a => m - a ∈ winI N) (loI N))
    have hc : (loI N).card ≤ N_cut N := by rw [loI, Nat.card_Ioc]; omega
    exact ((Nat.cast_le.mpr (hs.trans hc)).trans (Nat.floor_le (by positivity)))
  have hcoeff : ((2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10) * ((K + 1) * (9 * C ^ 4 * (Real.log (2 * (N : ℝ))) ^ 4)) ≤
      (1 / 10 ^ 15 : ℝ) * (K + 1) * (N : ℝ) := by
    rw [show ((2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10) * ((K + 1) * (9 * C ^ 4 * (Real.log (2 * (N : ℝ))) ^ 4)) =
        (18 * C ^ 4 / (Real.log (2 * (N : ℝ))) ^ 6) * ((K + 1) * (N : ℝ)) by
      have hne : Real.log (2 * (N : ℝ)) ≠ 0 := hlog_pos.ne'
      field_simp; ring]
    have h18_le : 18 * C ^ 4 / (Real.log (2 * (N : ℝ))) ^ 6 ≤ (1 / 10 ^ 15 : ℝ) := by
      rw [div_le_iff₀ (pow_pos hlog_pos 6)]
      have hC4 : (0 : ℝ) ≤ C ^ 4 := by positivity
      linarith [hlogN]
    exact (mul_le_mul_of_nonneg_right h18_le (by positivity)).trans_eq (by ring)
  exact hsum.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans
    (hcoeff.trans (le_mul_of_one_le_right (by positivity) hsing)))

lemma h_l2_from_tinyPairModel :
    ∀ᶠ N : ℕ in atTop, ∀ c₂ ∈ R18, ∀ {K : ℝ}, 0 ≤ K → ∀ h : ℕ → ℝ,
      (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * tinyPairModel N c₂ b) →
        ∑ b ∈ winI N, h b ^ 2 ≤ ((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (1 + 8 / 10000000 : ℝ) := by
  filter_upwards [modelNorm5_tight_eventually, eventually_ge_atTop 2] with N ⟨hmY, _, _, _⟩ hN2 c₂ _ K hK h hh
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hmY_nn : 0 ≤ modelNorm5 (Y_mid N) := (modelNorm5_pos (Y_mid N)).le
  have hpt : ∀ b ∈ winI N, h b ^ 2 ≤ ((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) := by
    intro b hb
    obtain ⟨hb0, hble⟩ := hh b hb
    have htp : tinyPairModel N c₂ b ≤ 3 * modelNorm5 (Y_mid N) ^ 2 := by
      unfold tinyPairModel
      split_ifs
      · have hcb := (cramer5_bounds (Y_mid N) b).2
        have hcb2 := (cramer5_bounds (Y_mid N) (b + 2)).2
        have hmul := mul_le_mul hcb hcb2 (cramer5_bounds _ _).1 (by positivity)
        nlinarith only [hmul]
      · positivity
    have hb_ub : h b ≤ (K + 1) * 3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
      have hm2 : modelNorm5 (Y_mid N) ^ 2 ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
        calc modelNorm5 (Y_mid N) ^ 2
            ≤ ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) ^ 2 := pow_le_pow_left₀ hmY_nn hmY 2
          _ = (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
              rw [← Real.rpow_mul_natCast h2Npos.le]; congr 1; norm_num
      have hK_le : K ≤ K + 1 := by linarith only
      calc h b ≤ K * tinyPairModel N c₂ b := hble
        _ ≤ K * (3 * modelNorm5 (Y_mid N) ^ 2) := mul_le_mul_of_nonneg_left htp hK
        _ ≤ (K + 1) * (3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) :=
            mul_le_mul hK_le (mul_le_mul_of_nonneg_left hm2 (by norm_num)) (by positivity) (by positivity)
        _ = (K + 1) * 3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by ring
    calc h b ^ 2 ≤ ((K + 1) * 3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) ^ 2 := pow_le_pow_left₀ hb0 hb_ub 2
      _ = ((K + 1) * 3) ^ 2 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) ^ 2 := by ring
      _ = ((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) := by
          rw [← Real.rpow_mul_natCast h2Npos.le]; congr 2; norm_num
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((winI N).card : ℝ) ≤ 2 * (N : ℝ) := by
    rw [winI, Nat.card_Ioc]; exact_mod_cast (by omega : 2 * N - winLo N ≤ 2 * N)
  have hrp4 : (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  calc ∑ b ∈ winI N, h b ^ 2
      ≤ ((winI N).card : ℝ) * (((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ)) := hsum
    _ ≤ (2 * (N : ℝ)) * (((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left hrp4 (by positivity)) (by positivity) h2Npos.le
    _ = ((K + 1) * 3) ^ 2 * ((2 * (N : ℝ)) ^ (1 : ℝ) * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) := by
        rw [Real.rpow_one]; ring
    _ = ((K + 1) * 3) ^ 2 * (2 * (N : ℝ)) ^ (1 + 8 / 10000000 : ℝ) := by
        rw [← Real.rpow_add h2Npos]

end Step4A

section Step4B

open Conjectures.Goldbach.AnalyticLargeSieve_aux

noncomputable def D_ros (N : ℕ) : ℕ :=
  ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊

noncomputable def D_b (N : ℕ) : ℕ :=
  Nat.floor ((2 * (N : ℝ)) ^ (16 / 10000 : ℝ))

noncomputable def B_set (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (D_b N)).filter (fun d => d ∣ ChenBridge.prodPrimesIco 5 (max 5 (Y_mid N)))

noncomputable def w_U (N d : ℕ) : ℝ :=
  ChenBridge.brunWeights (bpS N).P (fun j => 2 * (bpS N).r j) d

noncomputable def w_L (N d : ℕ) : ℝ :=
  ChenBridge.brunLowerWeights (bpS N).P (bpS N).r d

noncomputable def R_main (N : ℕ) : ℝ :=
  BoundingSieve.mainSum (s := ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _))
    (MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
      (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)) (D_ros N))

noncomputable def Surr_A1_lam (N c p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] then
    modelNorm5 (z_chen N - 1) * ArithmeticFunction.vonMangoldt p *
      (R_main N * B_U N (p + 2) + (B_L N (p + 2) - B_U N (p + 2)))
  else 0

lemma Ioc_self_empty (a : ℕ) : Finset.Ioc a a = ∅ := by ext x; simp

lemma Ioc_succ_eq_insert (a b : ℕ) (h : a ≤ b) :
    Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
  ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega

lemma abel_Ioc_log_bound (L U : ℕ) (hL2 : 2 ≤ L) (hLU : L ≤ U)
    (g : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ k ∈ Finset.Ioc L U, ‖∑ p ∈ Finset.Ioc L k, g p‖ ≤ B) :
    ‖∑ p ∈ Finset.Ioc L U, ((Real.log (p : ℝ) : ℝ) : ℂ) * g p‖ ≤ 2 * Real.log (U : ℝ) * B := by
  let S : ℕ → ℂ := fun k => ∑ p ∈ Finset.Ioc L k, g p
  have hid : ∀ m : ℕ, L ≤ m →
      ∑ p ∈ Finset.Ioc L m, ((Real.log (p : ℝ) : ℝ) : ℂ) * g p =
        ((Real.log (m : ℝ) : ℝ) : ℂ) * S m -
          ∑ k ∈ Finset.Ico L m, ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [S, Ioc_self_empty]
    | succ k hk ih =>
      rw [Ioc_succ_eq_insert L k hk, Finset.sum_insert (by simp), ih, Finset.sum_Ico_succ_top hk]
      have hg_eq : g (k + 1) = S (k + 1) - S k := by
        dsimp only [S]
        rw [Ioc_succ_eq_insert L k hk, Finset.sum_insert (by simp), add_sub_cancel_right]
      rw [hg_eq]
      push_cast
      ring
  rw [hid U hLU]
  have hS_U : ‖S U‖ ≤ B := by
    by_cases hlt : L < U
    · exact hg U (mem_Ioc.mpr ⟨hlt, le_rfl⟩)
    · have : U = L := by omega
      subst this; simpa [S, Ioc_self_empty] using hB
  have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hterm1 : ‖((Real.log (U : ℝ) : ℝ) : ℂ) * S U‖ ≤ Real.log (U : ℝ) * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogU_nn]
    exact mul_le_mul_of_nonneg_left hS_U hlogU_nn
  have hterm2 : ‖∑ k ∈ Finset.Ico L U, ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k‖ ≤
      (Real.log (U : ℝ) - Real.log (L : ℝ)) * B := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ k ∈ Finset.Ico L U,
        ‖((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k‖ ≤
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * B := by
      intro k hk
      have hk' := mem_Ico.mp hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hdiff_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log hk0 (by exact_mod_cast (by omega : k ≤ k + 1)))
      have hSk : ‖S k‖ ≤ B := by
        by_cases hLk : L < k
        · exact hg k (mem_Ioc.mpr ⟨hLk, hk'.2.le⟩)
        · have : k = L := by omega
          subst this; simpa [S, Ioc_self_empty] using hB
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_left hSk hdiff_nn
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul, Finset.sum_Ico_eq_sub _ hLU, Finset.sum_range_sub (fun k => Real.log (k : ℝ)) U,
      Finset.sum_range_sub (fun k => Real.log (k : ℝ)) L]
    ring_nf
    exact le_rfl
  calc ‖((Real.log (U : ℝ) : ℝ) : ℂ) * S U - _‖
      ≤ ‖((Real.log (U : ℝ) : ℝ) : ℂ) * S U‖ +
          ‖∑ k ∈ Finset.Ico L U, ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * S k‖ :=
        norm_sub_le _ _
    _ ≤ Real.log (U : ℝ) * B + (Real.log (U : ℝ) - Real.log (L : ℝ)) * B := add_le_add hterm1 hterm2
    _ ≤ Real.log (U : ℝ) * B + Real.log (U : ℝ) * B := by
        have : 0 ≤ Real.log (L : ℝ) * B := mul_nonneg hlogL_nn hB
        linarith
    _ = 2 * Real.log (U : ℝ) * B := by ring

lemma abel_Ioc_Ex_bound (L U : ℕ) (hLU : L ≤ U) (β : ℝ)
    (a b : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hab : ∀ k ∈ Finset.Ioc L U, ‖∑ p ∈ Finset.Ioc L k, (a p - b p)‖ ≤ B) :
    ‖∑ p ∈ Finset.Ioc L U, (a p - b p) * Ex (β * (p : ℝ))‖ ≤
      (1 + 2 * Real.pi * |β| * ((U - L : ℕ) : ℝ)) * B := by
  let S : ℕ → ℂ := fun k => ∑ p ∈ Finset.Ioc L k, (a p - b p)
  have hid : ∀ m : ℕ, L ≤ m →
      ∑ p ∈ Finset.Ioc L m, (a p - b p) * Ex (β * (p : ℝ)) =
        Ex (β * (m : ℝ)) * S m -
          ∑ k ∈ Finset.Ico L m, (Ex (β * ((k + 1 : ℕ) : ℝ)) - Ex (β * (k : ℝ))) * S k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [S, Ioc_self_empty]
    | succ k hk ih =>
      rw [Ioc_succ_eq_insert L k hk, Finset.sum_insert (by simp), ih, Finset.sum_Ico_succ_top hk]
      have hd : a (k + 1) - b (k + 1) = S (k + 1) - S k := by
        dsimp only [S]
        rw [Ioc_succ_eq_insert L k hk, Finset.sum_insert (by simp), add_sub_cancel_right]
      rw [hd]; ring
  rw [hid U hLU]
  have hS_U : ‖S U‖ ≤ B := by
    by_cases hlt : L < U
    · exact hab U (mem_Ioc.mpr ⟨hlt, le_rfl⟩)
    · have : U = L := by omega
      subst this; simpa [S, Ioc_self_empty] using hB
  have ht1 : ‖Ex (β * (U : ℝ)) * S U‖ ≤ B := by
    rw [norm_mul, norm_Ex, one_mul]; exact hS_U
  have hEx_step : ∀ k : ℕ, ‖Ex (β * ((k + 1 : ℕ) : ℝ)) - Ex (β * (k : ℝ))‖ ≤ 2 * Real.pi * |β| := by
    intro k
    have hmul : (β * ((k + 1 : ℕ) : ℝ)) = β * (k : ℝ) + β := by push_cast; ring
    rw [hmul, Ex_add, show Ex (β * (k : ℝ)) * Ex β - Ex (β * (k : ℝ)) = Ex (β * (k : ℝ)) * (Ex β - 1) by ring,
      norm_mul, norm_Ex, one_mul]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s => Ex (β * s)) (Ex (β * t) * (↑(2 * Real.pi * β) * Complex.I)) t :=
      fun t => hasDerivAt_Ex β t
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => Ex (β * s)) (f' := fun t => Ex (β * t) * (↑(2 * Real.pi * β) * Complex.I))
      (s := Set.Icc 0 1) (C := 2 * Real.pi * |β|)
      (fun t _ => (hderiv t).hasDerivWithinAt)
      (fun t _ => by
        rw [norm_mul, norm_Ex, one_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos])
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rw [mul_one, mul_zero, show Ex 0 = 1 by simpa using Ex_int 0,
      show ‖(1 : ℝ) - 0‖ = 1 by simp, mul_one] at hmv
    exact hmv
  have ht2 : ‖∑ k ∈ Finset.Ico L U, (Ex (β * ((k + 1 : ℕ) : ℝ)) - Ex (β * (k : ℝ))) * S k‖ ≤
      ((U - L : ℕ) : ℝ) * (2 * Real.pi * |β| * B) := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ k ∈ Finset.Ico L U,
        ‖(Ex (β * ((k + 1 : ℕ) : ℝ)) - Ex (β * (k : ℝ))) * S k‖ ≤ 2 * Real.pi * |β| * B := by
      intro k hk
      have hk' := mem_Ico.mp hk
      have hSk : ‖S k‖ ≤ B := by
        by_cases hLk : L < k
        · exact hab k (mem_Ioc.mpr ⟨hLk, hk'.2.le⟩)
        · have : k = L := by omega
          subst this; simpa [S, Ioc_self_empty] using hB
      rw [norm_mul]
      exact mul_le_mul (hEx_step k) hSk (norm_nonneg _) (by positivity)
    exact (Finset.sum_le_sum hpt).trans (by simp [Finset.sum_const, nsmul_eq_mul])
  calc ‖Ex (β * (U : ℝ)) * S U - _‖
      ≤ ‖Ex (β * (U : ℝ)) * S U‖ +
          ‖∑ k ∈ Finset.Ico L U, (Ex (β * ((k + 1 : ℕ) : ℝ)) - Ex (β * (k : ℝ))) * S k‖ :=
        norm_sub_le _ _
    _ ≤ B + ((U - L : ℕ) : ℝ) * (2 * Real.pi * |β| * B) := add_le_add ht1 ht2
    _ = (1 + 2 * Real.pi * |β| * ((U - L : ℕ) : ℝ)) * B := by ring

lemma abs_brunWeights_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (hprime : ∀ j p, p ∈ P j → Nat.Prime p)
    (hdisj : Pairwise fun j k => Disjoint (P j) (P k)) (r : ι → ℕ) (d : ℕ) :
    |ChenBridge.brunWeights P r d| ≤ 1 := by
  rw [ChenBridge.brunWeights]
  have hinj := ErdosStraus.BrunHooley.choices_product_injOn P hprime hdisj r
  have hcard : ((ErdosStraus.BrunHooley.choices P r).filter
      (fun f => ErdosStraus.BrunHooley.selectedProduct f = d)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f₁ hf₁ f₂ hf₂
    rw [Finset.mem_filter] at hf₁ hf₂
    exact hinj hf₁.1 hf₂.1 (hf₁.2.trans hf₂.2.symm)
  calc |∑ f ∈ ErdosStraus.BrunHooley.choices P r with ErdosStraus.BrunHooley.selectedProduct f = d,
          ErdosStraus.BrunHooley.sign f|
      ≤ ∑ f ∈ ErdosStraus.BrunHooley.choices P r with ErdosStraus.BrunHooley.selectedProduct f = d,
          |ErdosStraus.BrunHooley.sign f| := Finset.abs_sum_le_sum_abs _ _
    _ = ((ErdosStraus.BrunHooley.choices P r).filter
          (fun f => ErdosStraus.BrunHooley.selectedProduct f = d)).card * (1 : ℝ) := by
        simp_rw [ErdosStraus.BrunHooley.abs_sign, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le_one
    _ = 1 := mul_one 1

lemma abs_brunLowerWeights_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (hprime : ∀ j p, p ∈ P j → Nat.Prime p)
    (hdisj : Pairwise fun j k => Disjoint (P j) (P k)) (r : ι → ℕ) (d : ℕ) :
    |ChenBridge.brunLowerWeights P r d| ≤ 2 * (Fintype.card ι : ℝ) + 1 := by
  rw [ChenBridge.brunLowerWeights]
  dsimp only
  have h1 := abs_brunWeights_le_one P hprime hdisj (fun j => 2 * r j) d
  have h2 : ∀ j : ι, |ChenBridge.brunWeights P (Function.update (fun j => 2 * r j) j (2 * r j + 1)) d| ≤ 1 :=
    fun j => abs_brunWeights_le_one P hprime hdisj _ d
  have hc : |(1 - (Fintype.card ι : ℝ)) * ChenBridge.brunWeights P (fun j => 2 * r j) d| ≤
      (Fintype.card ι : ℝ) + 1 := by
    rw [abs_mul]
    have ha : |1 - (Fintype.card ι : ℝ)| ≤ (Fintype.card ι : ℝ) + 1 := by
      have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul ha h1 (abs_nonneg _) (by positivity)).trans (by linarith)
  have hs : |∑ j : ι, ChenBridge.brunWeights P (Function.update (fun j => 2 * r j) j (2 * r j + 1)) d| ≤
      (Fintype.card ι : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun j _ => h2 j).trans (by simp)
  exact (abs_add_le _ _).trans (by linarith)

lemma chenBrunPart29_step8_ι_eq (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ Finset.Ico (a + 1) (b + 1) with Nat.Prime p, (1 : ℝ) / p ≤ 1 / 4)
    (hi : ℕ) (h1 : 5 ≤ hi) :
    (chenBrunPart29_step8 K₀ hK₀ hMK 5 hi (le_refl 5) h1).ι =
      (↥(@Finset.filter Nat Nat.Prime Nat.decidablePrime (Finset.Ico 5 (min hi (max (5 - 1) K₀ + 1)))) ⊕
        Fin (@ite Nat (hi ≤ max (5 - 1) K₀ + 1) (Nat.decLe _ _) 0 (Nat.log 2 (max 1 (hi - 1)) + 2))) := rfl

lemma chenBrunPart29_step8_Cfin_eq (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ Finset.Ico (a + 1) (b + 1) with Nat.Prime p, (1 : ℝ) / p ≤ 1 / 4)
    (hi₁ hi₂ : ℕ) (h1 : 5 ≤ hi₁) (h2 : 5 ≤ hi₂) :
    (chenBrunPart29_step8 K₀ hK₀ hMK 5 hi₁ (le_refl 5) h1).Cfin =
      (chenBrunPart29_step8 K₀ hK₀ hMK 5 hi₂ (le_refl 5) h2).Cfin := rfl

lemma card_bpS_ι_le :
    ∀ᶠ N : ℕ in atTop, (Fintype.card (bpS N).ι : ℝ) ≤ (bpS_K0 : ℝ) + 4 + 2 * Real.log (2 * (N : ℝ)) := by
  filter_upwards [Y_mid_ge_five_and_le_z, eventually_ge_atTop 4] with N ⟨hY5, _, _⟩ hN4
  have hι := chenBrunPart29_step8_ι_eq bpS_K0 (le_max_left _ _)
    (fun a b ha hab hb => DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb)
    (max 5 (Y_mid N)) (le_max_left _ _)
  have hcard : Fintype.card (bpS N).ι ≤ (bpS_K0 + 1) + (Nat.log 2 (2 * N) + 2) := by
    rw [← Nat.card_eq_fintype_card, show (bpS N).ι =
      (chenBrunPart29_step8 bpS_K0 (le_max_left _ _)
        (fun a b ha hab hb => DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb)
        5 (max 5 (Y_mid N)) (le_refl 5) (le_max_left _ _)).ι from rfl, hι, Nat.card_sum,
      Nat.card_eq_fintype_card, Fintype.card_coe]
    have ha : (@Finset.filter Nat Nat.Prime Nat.decidablePrime
        (Finset.Ico 5 (min (max 5 (Y_mid N)) (max (5 - 1) bpS_K0 + 1)))).card ≤
        bpS_K0 + 1 := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [Nat.card_Ico]
      omega
    have hY2N : Y_mid N ≤ 2 * N := by
      rw [Y_mid]; exact Nat.ceil_le.mpr (by
        have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
        simpa only [Real.rpow_one, Nat.cast_mul, Nat.cast_ofNat] using
          Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (55 / 1000000 : ℝ) ≤ 1))
    have hb : Nat.card (Fin (@ite Nat (max 5 (Y_mid N) ≤ max (5 - 1) bpS_K0 + 1) (Nat.decLe _ _)
        0 (Nat.log 2 (max 1 (max 5 (Y_mid N) - 1)) + 2))) ≤ Nat.log 2 (2 * N) + 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      split_ifs
      · omega
      · have hm : max 1 (max 5 (Y_mid N) - 1) ≤ 2 * N := by omega
        exact Nat.add_le_add_right (Nat.log_mono_right hm) 2
    exact Nat.add_le_add ha hb
  have hlog2 : (Nat.log 2 (2 * N) : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) + 1 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * N)) ≤ (2 * N : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * N ≠ 0)
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hl
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * N))]
  have hrc : (Fintype.card (bpS N).ι : ℝ) ≤ (bpS_K0 + 1 : ℕ) + ((Nat.log 2 (2 * N) : ℕ) + 2 : ℝ) := by
    exact_mod_cast hcard
  push_cast at hrc
  linarith [hrc, hlog2]

lemma bpS_Cfin_le_Db :
    ∀ᶠ N : ℕ in atTop, (bpS N).Cfin * (max 5 (Y_mid N) : ℝ) ^ 29 ≤ (D_b N : ℝ) := by
  have hC_eq : ∀ N : ℕ, (bpS N).Cfin = (bpS 0).Cfin := fun N =>
    chenBrunPart29_step8_Cfin_eq bpS_K0 (le_max_left _ _)
      (fun a b ha hab hb => DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb)
      (max 5 (Y_mid N)) (max 5 (Y_mid 0)) (le_max_left _ _) (le_max_left _ _)
  let C0 := (bpS 0).Cfin
  have hC0 : 0 < C0 := (bpS 0).hCfin_pos
  have hpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 1000000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * 2 ^ 29 * C0 + 4)
  filter_upwards [Y_mid_ge_five_and_le_z, hpow, eventually_ge_atTop 4] with N ⟨hY5, _, _⟩ hgap hN4
  rw [hC_eq N]
  have hmax : max (5 : ℝ) (Y_mid N : ℝ) = (Y_mid N : ℝ) := max_eq_right (by exact_mod_cast hY5)
  rw [hmax]
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hY_ub : (Y_mid N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by
    have hlt : (Y_mid N : ℝ) < (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 := by
      rw [Y_mid]; exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    have hge1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    linarith
  have hY29 : (Y_mid N : ℝ) ^ 29 ≤ 2 ^ 29 * (2 * (N : ℝ)) ^ (1595 / 1000000 : ℝ) := by
    calc (Y_mid N : ℝ) ^ 29 ≤ (2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ^ 29 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hY_ub 29
      _ = 2 ^ 29 * ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ^ 29 := by ring
      _ = 2 ^ 29 * (2 * (N : ℝ)) ^ (1595 / 1000000 : ℝ) := by
          rw [← Real.rpow_mul_natCast (by positivity)]; congr 2; norm_num
  have hgap2N : 4 * 2 ^ 29 * C0 + 4 ≤ (2 * (N : ℝ)) ^ (5 / 1000000 : ℝ) := by
    have hle : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
    exact hgap.trans (Real.rpow_le_rpow (Nat.cast_nonneg N) hle (by norm_num))
  have hDb_lb : (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) - 1 < (D_b N : ℝ) := by
    rw [D_b]
    have := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (16 / 10000 : ℝ))
    push_cast at this ⊢
    linarith
  have hmul : C0 * (2 ^ 29 * (2 * (N : ℝ)) ^ (1595 / 1000000 : ℝ)) + 1 ≤
      (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1595 / 1000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    have hprod : (2 * (N : ℝ)) ^ (1595 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (5 / 1000000 : ℝ) =
        (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hgap2N (Real.rpow_nonneg (zero_le_one.trans h2N1) (1595 / 1000000 : ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left hY29 hC0.le]

lemma prodPrimesIco_ne_zero (lo hi : ℕ) : ChenBridge.prodPrimesIco lo hi ≠ 0 := by
  rw [ChenBridge.prodPrimesIco, Finset.prod_ne_zero_iff]
  intro p hp
  exact (Finset.mem_filter.mp hp).2.ne_zero

lemma mem_primeFactors_prodPrimesIco {lo hi p : ℕ} :
    p ∈ (ChenBridge.prodPrimesIco lo hi).primeFactors ↔ Nat.Prime p ∧ lo ≤ p ∧ p < hi := by
  rw [Nat.mem_primeFactors, ChenBridge.prodPrimesIco]
  constructor
  · rintro ⟨hp, hd, _⟩
    rcases hdvd_finset_prod_prime hp hd with ⟨q, hq, hpq⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hq
    rw [(Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq]
    exact ⟨hq.2, hq.1.1, hq.1.2⟩
  · rintro ⟨hp, hlo, hhi⟩
    refine ⟨hp, ?_, ?_⟩
    · exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hp⟩)
    · rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact (Finset.mem_filter.mp hq).2.ne_zero

lemma powerset_prod_injOn (P_set : Finset ℕ) (hP : ∀ p ∈ P_set, Nat.Prime p) :
    Set.InjOn (fun s : Finset ℕ => s.prod id) (P_set.powerset : Set (Finset ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hsub : ∀ a b : Finset ℕ, a ∈ P_set.powerset → b ∈ P_set.powerset → a.prod id = b.prod id → a ⊆ b := by
    intro a b ha hb hab p hp
    have hp_pr : Nat.Prime p := hP p (Finset.mem_powerset.mp ha hp)
    have hdvd : p ∣ b.prod id := hab ▸ Finset.dvd_prod_of_mem id hp
    rcases hdvd_finset_prod_prime hp_pr hdvd with ⟨q, hqb, hpq⟩
    have hq_pr : Nat.Prime q := hP q (Finset.mem_powerset.mp hb hqb)
    rwa [(Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq]
  exact Finset.Subset.antisymm (hsub s₁ s₂ hs₁ hs₂ heq) (hsub s₂ s₁ hs₂ hs₁ heq.symm)

lemma divisors_prodPrimesIco_eq_image (lo hi : ℕ) :
    (ChenBridge.prodPrimesIco lo hi).divisors =
      (((Finset.Ico lo hi).filter Nat.Prime).powerset).image (fun s : Finset ℕ => s.prod id) := by
  ext d
  rw [Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨hd, _⟩
    have hsq : Squarefree d := (prodPrimesIco_squarefree lo hi).squarefree_of_dvd hd
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hpf : p ∈ (ChenBridge.prodPrimesIco lo hi).primeFactors :=
        Nat.primeFactors_mono hd (prodPrimesIco_ne_zero lo hi) hp
      have hm := mem_primeFactors_prodPrimesIco.mp hpf
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm.2.1, hm.2.2⟩, hm.1⟩
    · exact Nat.prod_primeFactors_of_squarefree hsq
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, prodPrimesIco_ne_zero lo hi⟩
    rw [ChenBridge.prodPrimesIco]
    exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp hs)

lemma B_U_eq_Bset (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ {q : ℕ}, 0 < q →
      B_U N q = ∑ d ∈ B_set N, if d ∣ q then w_U N d else 0 := by
  filter_upwards [Y_mid_ge_five_and_le_z, bpS_Cfin_le_Db] with N ⟨hY5, _, _⟩ hDb q hq
  rw [B_U, brunU_part]
  have hP_elem : ∀ j, ∀ p ∈ (bpS N).P j, Nat.Prime p ∧ 5 ≤ p ∧ p < max 5 (Y_mid N) ∧ 5 ≤ p :=
    fun j p hp => let h := (bpS N).hprime j p hp; ⟨h.1, h.2.2.2, h.2.2.1, h.2.2.2⟩
  have hchoices : ∀ f ∈ @ErdosStraus.BrunHooley.choices (bpS N).ι ℕ (bpS N).fintype_ι (bpS N).decEq_ι
      (bpS N).P (fun j => 2 * (bpS N).r j + 1),
      ErdosStraus.BrunHooley.selectedProduct f ≤ D_b N := by
    intro f hf
    have hexp : (bpS N).exp_bd = 29 := rfl
    have hprodR := (hexp ▸ (bpS N).hprod_le f hf :
      (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ (bpS N).Cfin * ((max 5 (Y_mid N) : ℕ) : ℝ) ^ 29)
    have hDb' : (bpS N).Cfin * ((max 5 (Y_mid N) : ℕ) : ℝ) ^ 29 ≤ (D_b N : ℝ) := by
      simpa only [Nat.cast_max, Nat.cast_ofNat] using hDb
    exact_mod_cast hprodR.trans hDb'
  have hbr := @Step4ExtraInputs.brun_upper_Bset_gen exps (bpS N).ι (bpS N).fintype_ι (bpS N).decEq_ι
    (bpS N).P (bpS N).r (max 5 (Y_mid N)) (D_b N) hP_elem (bpS N).hdisj hchoices q hq
  simpa only [B_set, w_U] using hbr

lemma B_L_eq_Bset (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ {q : ℕ}, 0 < q →
      B_L N q = ∑ d ∈ B_set N, if d ∣ q then w_L N d else 0 := by
  filter_upwards [Y_mid_ge_five_and_le_z, bpS_Cfin_le_Db] with N ⟨hY5, _, _⟩ hDb q hq
  rw [B_L, brunL_part]
  have hP_elem : ∀ j, ∀ p ∈ (bpS N).P j, Nat.Prime p ∧ 5 ≤ p ∧ p < max 5 (Y_mid N) ∧ 5 ≤ p :=
    fun j p hp => let h := (bpS N).hprime j p hp; ⟨h.1, h.2.2.2, h.2.2.1, h.2.2.2⟩
  have hchoices : ∀ f ∈ @ErdosStraus.BrunHooley.choices (bpS N).ι ℕ (bpS N).fintype_ι (bpS N).decEq_ι
      (bpS N).P (fun j => 2 * (bpS N).r j + 1),
      ErdosStraus.BrunHooley.selectedProduct f ≤ D_b N := by
    intro f hf
    have hexp : (bpS N).exp_bd = 29 := rfl
    have hprodR := (hexp ▸ (bpS N).hprod_le f hf :
      (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ (bpS N).Cfin * ((max 5 (Y_mid N) : ℕ) : ℝ) ^ 29)
    have hDb' : (bpS N).Cfin * ((max 5 (Y_mid N) : ℕ) : ℝ) ^ 29 ≤ (D_b N : ℝ) := by
      simpa only [Nat.cast_max, Nat.cast_ofNat] using hDb
    exact_mod_cast hprodR.trans hDb'
  have hbr := @Step4ExtraInputs.brun_lower_Bset_gen exps (bpS N).ι (bpS N).fintype_ι (bpS N).decEq_ι
    (bpS N).P (bpS N).r (max 5 (Y_mid N)) (D_b N) hP_elem (bpS N).hdisj hchoices q hq
  simpa only [B_set, w_L] using hbr

lemma bodd_true_iff_not_even (i : ℕ) : i.bodd = true ↔ ¬Even i := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Nat.bodd_succ, Nat.even_add_one, not_not]
    by_cases hb : n.bodd = true
    · simp [hb, ih.mp hb]
    · simp only [Bool.not_eq_true] at hb
      simp [hb]
      by_contra he
      exact Bool.false_ne_true (hb.symm.trans (ih.mpr he))

lemma R_L_rosser_eq (N q : ℕ) (hY5 : 5 ≤ Y_mid N) (hYz : Y_mid N ≤ z_chen N) :
    R_L_sum N q =
      ∑ s ∈ ((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime).powerset,
        have ps := s.sort (fun x1 x2 => x1 ≥ x2)
        if s.prod id < D_ros N ∧
            ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N then
          (if Even s.card then (1 : ℝ) else -1) * (if s.prod id ∣ q then 1 else 0)
        else 0 := by
  rw [R_L_sum, max_eq_right hY5, divisors_prodPrimesIco_eq_image,
    Finset.sum_image (powerset_prod_injOn _ (fun p hp => (Finset.mem_filter.mp hp).2))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_sub := Finset.mem_powerset.mp hs
  have hP : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2
  have hne : s.prod id ≠ 0 := (Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero)
  have hmem_div : s.prod id ∈ (ChenBridge.prodPrimesIco (Y_mid N) (z_chen N)).divisors := by
    rw [divisors_prodPrimesIco_eq_image, Finset.mem_image]
    exact ⟨s, hs, rfl⟩
  have hpf : (s.prod id).primeFactors = s := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, _⟩
      rcases hdvd_finset_prod_prime hp hd with ⟨r, hrs, hpr⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp (hP r hrs)).mp hpr]
    · intro hp
      exact ⟨hP p hp, Finset.dvd_prod_of_mem id hp, hne⟩
  rw [MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight, D_ros]
  have hcond_eq : (s.prod id ∈ (ChenBridge.prodPrimesIco (Y_mid N) (z_chen N)).divisors ∧
      s.prod id < ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊ ∧
      MathlibNt.SieveTheory.LinearSieve.LowerRosserAdmissible ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊ (s.prod id)) ↔
      (s.prod id < ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊ ∧
        ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, i.bodd = true →
          ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
            (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊) := by
    simp only [hmem_div, true_and, MathlibNt.SieveTheory.LinearSieve.LowerRosserAdmissible, hpf,
      MathlibNt.SieveTheory.LinearSieve.lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt]
    constructor
    · rintro ⟨hlt, hadm⟩
      refine ⟨hlt, fun i hi hb => ?_⟩
      have hne_even : ¬Even i := (bodd_true_iff_not_even i).mp hb
      have hsub := hadm i hi hne_even
      have htake : (s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1) =
          (s.sort (fun x1 x2 => x1 ≥ x2)).take i ++ [(s.sort (fun x1 x2 => x1 ≥ x2))[i]] :=
        List.take_succ_eq_append_getElem hi
      rw [htake, List.prod_append, List.prod_singleton, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]
      dsimp only [Option.getD_some]
      nlinarith [hsub]
    · rintro ⟨hlt, hstep⟩
      refine ⟨hlt, fun i hi hne_even => ?_⟩
      have hb : i.bodd = true := (bodd_true_iff_not_even i).mpr hne_even
      have hsub := hstep i hi hb
      have htake : (s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1) =
          (s.sort (fun x1 x2 => x1 ≥ x2)).take i ++ [(s.sort (fun x1 x2 => x1 ≥ x2))[i]] :=
        List.take_succ_eq_append_getElem hi
      rw [htake, List.prod_append, List.prod_singleton, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi] at hsub
      dsimp only [Option.getD_some] at hsub
      nlinarith [hsub]
  by_cases hdq : s.prod id ∣ q
  · rw [if_pos hdq, if_pos hdq]
    by_cases h1 : s.prod id < ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊ ∧
        ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, i.bodd = true →
          ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
            (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < ⌈(z_chen N : ℝ) ^ ChenBridge.chen_s0⌉₊
    · rw [if_pos (hcond_eq.mpr h1), if_pos h1, hpf, mul_one]
    · rw [if_neg (fun h => h1 (hcond_eq.mp h)), if_neg h1]
  · rw [if_neg hdq, if_neg hdq, mul_zero, ite_self]

lemma capacity_of_bodd_prefix (D : ℕ) (l : List ℕ)
    (hsort : l.Pairwise (· ≥ ·))
    (hpos : ∀ p ∈ l, 1 ≤ p)
    (hstep : ∀ i < l.length, i.bodd = true → (l.take (i + 1)).prod * l.getD i 0 ^ 2 < D)
    (hsq0 : ∀ p ∈ l, p ^ 2 ≤ D) :
    ∀ (k : ℕ) (hk : k ≤ l.length),
      ChenBridge.capacity id D (l.take k).prod (l.drop k) := by
  have hrem : ∀ m k : ℕ, l.length - k = m → k ≤ l.length →
      ChenBridge.capacity id D (l.take k).prod (l.drop k) := by
    intro m
    induction m with
    | zero =>
      intro k hmk hk
      have hkl : k = l.length := by omega
      subst hkl
      rw [List.drop_length]
      trivial
    | succ m ih =>
      intro k hmk hk
      have hkl : k < l.length := by omega
      rw [List.drop_eq_getElem_cons hkl]
      unfold ChenBridge.capacity
      dsimp only [id]
      have hstep_k : (l.take k).prod * l[k] ^ 2 ≤ D := by
        by_cases hk0 : k = 0
        · subst hk0; simp; exact hsq0 l[0] (List.getElem_mem hkl)
        · by_cases hkb : k.bodd = true
          · have hsub := hstep k hkl hkb
            have htake : l.take (k + 1) = l.take k ++ [l[k]] := List.take_succ_eq_append_getElem hkl
            rw [htake, List.prod_append, List.prod_singleton, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hkl] at hsub
            dsimp only [Option.getD_some] at hsub
            have hp1 : 1 ≤ l[k] := hpos l[k] (List.getElem_mem hkl)
            nlinarith [sq_nonneg l[k]]
          · have hk1 : k - 1 < l.length := by omega
            have hb1 : (k - 1).bodd = true := by
              by_contra hnot
              have hne : ¬Even (k - 1) := by
                have hevk : Even k := by
                  by_contra hok
                  exact hkb ((bodd_true_iff_not_even k).mpr hok)
                obtain ⟨t, ht⟩ := hevk
                intro hev1
                obtain ⟨s, hs⟩ := hev1
                omega
              exact hnot ((bodd_true_iff_not_even (k - 1)).mpr hne)
            have hsub := hstep (k - 1) hk1 hb1
            have htake1 : l.take ((k - 1) + 1) = l.take k := by congr 1; omega
            rw [htake1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1] at hsub
            dsimp only [Option.getD_some] at hsub
            have hge : l[k] ≤ l[k - 1] := List.pairwise_iff_getElem.mp hsort (k - 1) k hk1 hkl (by omega)
            have hsq_le : l[k] ^ 2 ≤ l[k - 1] ^ 2 := Nat.pow_le_pow_left hge 2
            exact le_trans (Nat.mul_le_mul_left _ hsq_le) hsub.le
      refine ⟨hstep_k, ?_⟩
      have htake_next : (l.take k).prod * l[k] = (l.take (k + 1)).prod := by
        rw [List.take_succ_eq_append_getElem hkl, List.prod_append, List.prod_singleton]
      rw [htake_next]
      exact ih (k + 1) (by omega) (by omega)
  intro k hk
  exact hrem (l.length - k) k rfl hk
lemma D_ros_bounds_ev :
    ∀ᶠ N : ℕ in atTop,
      0 < D_ros N ∧
      (z_chen N : ℝ) ^ 2 ≤ (D_ros N : ℝ) ∧
      (D_ros N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ∧
      (D_ros N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
  have hpow1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 10
  have hpow2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 1000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hpow3 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 496 / 1000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
  filter_upwards [Y_mid_ge_five_and_le_z, hpow1, hpow2, hpow3, eventually_ge_atTop 10] with N ⟨_, _, hz16⟩ h10 h4 h100 hN10
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have h10x : (10 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
    h10.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  have h4x : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (4 / 1000 : ℝ) :=
    h4.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  have h100x : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) :=
    h100.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  have hD_pos : 0 < D_ros N := by
    rw [D_ros]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < z_chen N)) _)
  have hz_sq : (z_chen N : ℝ) ^ 2 ≤ (D_ros N : ℝ) := by
    rw [D_ros]
    refine le_trans ?_ (Nat.le_ceil _)
    have hz1 : (1 : ℝ) ≤ (z_chen N : ℝ) := by exact_mod_cast (by omega : 1 ≤ z_chen N)
    rw [← Real.rpow_natCast (z_chen N : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num [ChenBridge.chen_s0])
  have hzc_ub : (z_chen N : ℝ) ≤ (11 / 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
    have hlt : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := by
      rw [z_chen]; exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have hD_ub : (D_ros N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
    have hceil : (D_ros N : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 + 1 := by
      rw [D_ros]; exact (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le
    have hs0 : (z_chen N : ℝ) ^ ChenBridge.chen_s0 ≤ (15 / 10 : ℝ) * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
      calc (z_chen N : ℝ) ^ ChenBridge.chen_s0
          ≤ ((11 / 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ ChenBridge.chen_s0 :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hzc_ub (by norm_num [ChenBridge.chen_s0])
        _ = (11 / 10 : ℝ) ^ ChenBridge.chen_s0 * ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ ChenBridge.chen_s0 :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (15 / 10 : ℝ) * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
            have h1 : (11 / 10 : ℝ) ^ ChenBridge.chen_s0 ≤ (11 / 10 : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [ChenBridge.chen_s0])
            have h1' : (11 / 10 : ℝ) ^ (4 : ℝ) ≤ 15 / 10 := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            have h2 : ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ ChenBridge.chen_s0 = (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; congr 1; norm_num [ChenBridge.chen_s0]
            rw [h2]; exact mul_le_mul_of_nonneg_right (h1.trans h1') (by positivity)
    linarith
  have hD_sqrt : (D_ros N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    calc (D_ros N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := hD_ub
      _ ≤ (2 * (N : ℝ)) ^ (4 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
  exact ⟨hD_pos, hz_sq, hD_ub, hD_sqrt⟩

lemma rosser_subset_card_le :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ ((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime).powerset,
        s.prod id < D_ros N → s.card ≤ 18182 := by
  filter_upwards [Y_mid_ge_five_and_le_z, D_ros_bounds_ev, eventually_ge_atTop 2] with N ⟨hY5, _, _⟩ ⟨_, _, _, hD_sqrt⟩ hN2 s hs hlt
  have hsub := Finset.mem_powerset.mp hs
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hY_ge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := by
    rw [Y_mid]; exact Nat.le_ceil _
  have hprod_ge : ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ^ s.card ≤ ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) := by
    calc ((2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) ^ s.card
        ≤ (Y_mid N : ℝ) ^ s.card := pow_le_pow_left₀ (by positivity) hY_ge s.card
      _ = ∏ _p ∈ s, (Y_mid N : ℝ) := by simp [Finset.prod_const]
      _ ≤ ∏ p ∈ s, (p : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
          have hm := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub hp)).1).1
          exact_mod_cast (le_max_right 5 (Y_mid N)).trans hm
      _ = ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) := by push_cast; rfl
  have hlt_r : ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) < (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hlt) hD_sqrt
  have hcmp : (2 * (N : ℝ)) ^ ((s.card : ℝ) * (55 / 1000000 : ℝ)) < (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [mul_comm (s.card : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact hprod_ge.trans_lt hlt_r
  by_contra hbig
  push_neg at hbig
  have hexp : (1 / 2 : ℝ) ≤ (s.card : ℝ) * (55 / 1000000 : ℝ) := by
    have : (18183 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hbig
    linarith
  have hge := Real.rpow_le_rpow_of_exponent_le h2N1 hexp
  linarith

lemma R_L_capacity :
    ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ ((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime).powerset,
        s.prod id < D_ros N →
        (let ps := s.sort (fun x1 x2 => x1 ≥ x2);
         ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N) →
        s.card ≤ 20000 ∧ ChenBridge.capacity id (D_ros N) 1 (s.sort (fun x1 x2 => x1 ≥ x2)) := by
  filter_upwards [D_ros_bounds_ev, rosser_subset_card_le] with N ⟨_, hz_sq, _, _⟩ hcard s hs hlt hstep
  refine ⟨(hcard s hs hlt).trans (by norm_num), ?_⟩
  let ps := s.sort (fun x1 x2 => x1 ≥ x2)
  have hsort : ps.Pairwise (· ≥ ·) := s.pairwise_sort (fun x1 x2 => x1 ≥ x2)
  have hs_sub := Finset.mem_powerset.mp hs
  have hmem : ∀ p ∈ ps, p ∈ s := fun p hp => (Finset.mem_sort (fun x1 x2 => x1 ≥ x2)).mp hp
  have hpos : ∀ p ∈ ps, 1 ≤ p := fun p hp =>
    (Finset.mem_filter.mp (hs_sub (hmem p hp))).2.one_lt.le
  have hsq0 : ∀ p ∈ ps, p ^ 2 ≤ D_ros N := by
    intro p hp
    have hltz : p < z_chen N := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hs_sub (hmem p hp))).1).2
    have hpr : (p : ℝ) ^ 2 ≤ (D_ros N : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hltz.le) 2).trans hz_sq
    exact_mod_cast hpr
  have hcap := capacity_of_bodd_prefix (D_ros N) ps hsort hpos hstep hsq0 0 (Nat.zero_le _)
  simpa only [List.take_zero, List.prod_nil, List.drop_zero] using hcap

lemma sOf_c_props (c : ℕ) (hc : c ∈ R18) (q : ℕ) (hq : q ≡ c [MOD 18]) :
    let s := if c % 3 = 1 then 3 else 1
    q + 2 = s * ((q + 2) / s) ∧ (∀ p : ℕ, p ∣ s → Nat.Prime p → p < 5) ∧ 0 < s := by
  intro s
  have hc' : c ∈ ({1, 5, 11, 13, 17} : Finset ℕ) := hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
  refine ⟨?_, ?_, by dsimp [s]; split_ifs <;> norm_num⟩
  · have hdvd : s ∣ q + 2 := by
      have hmod3 : (q + 2) % 3 = (c + 2) % 3 := by
        have h3 := (Nat.ModEq.add_right 2 hq).of_dvd (by decide : 3 ∣ 18)
        exact h3
      dsimp [s]
      rcases hc' with rfl | rfl | rfl | rfl | rfl
      · norm_num at hmod3 ⊢; exact Nat.dvd_of_mod_eq_zero hmod3
      · norm_num
      · norm_num
      · norm_num at hmod3 ⊢; exact Nat.dvd_of_mod_eq_zero hmod3
      · norm_num
    exact (Nat.mul_div_cancel' hdvd).symm
  · intro p hps _
    dsimp [s] at hps
    split_ifs at hps
    · exact (Nat.le_of_dvd (by decide) hps).trans_lt (by decide)
    · rw [Nat.dvd_one.mp hps]; decide

lemma dvd_div_sOf_iff (c q d : ℕ) (hc : c ∈ R18) (hq : q ≡ c [MOD 18])
    (hd5 : ∀ p : ℕ, p ∣ d → Nat.Prime p → 5 ≤ p) :
    d ∣ (q + 2) / (if c % 3 = 1 then 3 else 1) ↔ d ∣ q + 2 := by
  obtain ⟨hmul, hs_lt5, _⟩ := sOf_c_props c hc q hq
  have hcop : Nat.Coprime d (if c % 3 = 1 then 3 else 1) := by
    refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
    have := hd5 p hpd hp
    have := hs_lt5 p hps hp
    omega
  constructor
  · intro hd
    rw [hmul]
    exact dvd_mul_of_dvd_right hd _
  · intro hd
    rw [hmul] at hd
    exact hcop.dvd_of_dvd_mul_left hd

lemma hiI_bounds_ev :
    ∀ᶠ N : ℕ in atTop,
      ChenBridge.L_cut N ≤ N_cut N ∧ N_cut N ≤ 2 * N ∧ 10 ≤ N_cut N := by
  have hpow1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2000 ^ 10)
  have hpow2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 20
  filter_upwards [eventually_ge_atTop 100, hpow1, hpow2] with N hN100 hpow1 h20
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have h2000 : (2000 : ℝ) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 200 : ℝ) :=
    hpow1.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  have hlog_le : Real.log (2 * (N : ℝ)) ≤ 2000 * (2 * (N : ℝ)) ^ (1 / 2000 : ℝ) := by
    have hl := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * N) (by norm_num : (0 : ℝ) < 1 / 2000)
    linarith
  have hlog10_le : (Real.log (2 * (N : ℝ))) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
    have hl0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    calc (Real.log (2 * (N : ℝ))) ^ 10
        ≤ (2000 * (2 * (N : ℝ)) ^ (1 / 2000 : ℝ)) ^ 10 := pow_le_pow_left₀ hl0 hlog_le 10
      _ = 2000 ^ 10 * ((2 * (N : ℝ)) ^ (1 / 2000 : ℝ)) ^ 10 := by ring
      _ = 2000 ^ 10 * (2 * (N : ℝ)) ^ (1 / 200 : ℝ) := by
          rw [← Real.rpow_mul_natCast (by positivity)]; congr 2; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (1 / 200 : ℝ) * (2 * (N : ℝ)) ^ (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_right h2000 (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : Real.exp 1 ≤ 2 * (N : ℝ) := by
      have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      exact this.le.trans (by exact_mod_cast (by omega : 4 ≤ 2 * N))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) h4
  have hlog10_ge1 : 1 ≤ (Real.log (2 * (N : ℝ))) ^ 10 := one_le_pow₀ hlog1
  have hL_le : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) ≤ 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    calc (2 * (N : ℝ)) ^ (99 / 100 : ℝ) * (Real.log (2 * (N : ℝ))) ^ 10
        ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog10_le (by positivity)
      _ = 2 * (N : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
  have hLcut_Ncut : ChenBridge.L_cut N ≤ N_cut N := by
    rw [ChenBridge.L_cut, N_cut]
    exact Nat.floor_mono hL_le
  have hNcut_2N : N_cut N ≤ 2 * N := by
    rw [N_cut]
    refine Nat.floor_le_of_le ?_
    have hdiv : 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 ≤ 2 * (N : ℝ) :=
      div_le_self (by positivity) hlog10_ge1
    exact_mod_cast hdiv
  have h10 : 10 ≤ ChenBridge.L_cut N := by
    rw [ChenBridge.L_cut]
    have h99 : (20 : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) :=
      h20.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
    exact Nat.le_floor (by linarith)
  exact ⟨hLcut_Ncut, hNcut_2N, h10.trans hLcut_Ncut⟩

lemma log_le_rpow_ev (C : ℝ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C * (Real.log (2 * (N : ℝ)) + 1) ^ k ≤ (2 * (N : ℝ)) ^ ε := by
  let δ : ℝ := ε / (2 * ((k : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let A : ℝ := (max 0 C + 1) * (1 / δ + 1) ^ k
  have hpos := ((tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop A
  filter_upwards [hpos, eventually_ge_atTop 2] with N hpow hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hpow2 : A ≤ (2 * (N : ℝ)) ^ (ε / 2) :=
    hpow.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by positivity))
  have hl := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 2 * N) hδ
  have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ δ := Real.one_le_rpow h2N1 hδ.le
  have hl1 : Real.log (2 * (N : ℝ)) + 1 ≤ (1 / δ + 1) * (2 * (N : ℝ)) ^ δ := by
    nlinarith [hl, hr1, show (2 * (N : ℝ)) ^ δ / δ = (1 / δ) * (2 * (N : ℝ)) ^ δ by ring]
  have hll : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    linarith [Real.log_nonneg h2N1]
  have hpow_k : (Real.log (2 * (N : ℝ)) + 1) ^ k ≤ (1 / δ + 1) ^ k * (2 * (N : ℝ)) ^ (ε / 2) := by
    calc (Real.log (2 * (N : ℝ)) + 1) ^ k
        ≤ ((1 / δ + 1) * (2 * (N : ℝ)) ^ δ) ^ k := pow_le_pow_left₀ hll hl1 k
      _ = (1 / δ + 1) ^ k * ((2 * (N : ℝ)) ^ δ) ^ k := mul_pow _ _ k
      _ = (1 / δ + 1) ^ k * (2 * (N : ℝ)) ^ (δ * (k : ℝ)) := by
          rw [← Real.rpow_mul_natCast (by positivity)]
      _ ≤ (1 / δ + 1) ^ k * (2 * (N : ℝ)) ^ (ε / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 ?_) (by positivity)
          dsimp [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  calc C * (Real.log (2 * (N : ℝ)) + 1) ^ k
      ≤ (max 0 C + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ k :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_right 0 C]) (pow_nonneg hll k)
    _ ≤ (max 0 C + 1) * ((1 / δ + 1) ^ k * (2 * (N : ℝ)) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hpow_k (by positivity)
    _ = A * (2 * (N : ℝ)) ^ (ε / 2) := by dsimp [A]; ring
    _ ≤ (2 * (N : ℝ)) ^ (ε / 2) * (2 * (N : ℝ)) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right hpow2 (by positivity)
    _ = (2 * (N : ℝ)) ^ ε := by rw [← Real.rpow_add (by positivity)]; congr 1; ring

lemma prime_power_vonMangoldt_sum_le (X : ℕ) (hX : 4 ≤ X) (B : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ n ∈ Finset.Ioc 0 X, |B n| ≤ M) :
    ‖∑ n ∈ Finset.Ioc 0 X, if ¬Nat.Prime n then ((ArithmeticFunction.vonMangoldt n * B n : ℝ) : ℂ) else 0‖ ≤
      M * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) := by
  let S_pp := (Finset.Icc 2 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)
  have hfilt : (Finset.Ioc 0 X).filter (fun n => ¬Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ S_pp := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnnp, hvnz⟩
    rcases Finset.mem_Ioc.mp hnI with ⟨hn0, hnX⟩
    have hpp : IsPrimePow n := by
      by_contra hnot
      exact hvnz (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
    rw [isPrimePow_def] at hpp
    rcases hpp with ⟨p, k, hp, hk, rfl⟩
    have hp_pr : Nat.Prime p := hp.nat_prime
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have : k = 1 := by omega
      subst this
      exact hnnp (by simpa using hp_pr)
    have hp_sqrt : p ≤ Nat.sqrt X :=
      Nat.le_sqrt.mpr (le_trans (by simpa only [sq] using Nat.pow_le_pow_right hp_pr.pos hk2) hnX)
    have hk_log : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by omega) (le_trans (Nat.pow_le_pow_left hp_pr.two_le k) hnX)
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_sqrt⟩, Finset.mem_Icc.mpr ⟨hk2, hk_log⟩⟩, rfl⟩
  have hcard : ((Finset.Ioc 0 X).filter (fun n => ¬Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
      Nat.sqrt X * (Nat.log 2 X + 1) := by
    calc _ ≤ S_pp.card := Finset.card_le_card hfilt
      _ ≤ (Finset.Icc 2 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)).card := Finset.card_image_le
      _ = (Finset.Icc 2 (Nat.sqrt X)).card * (Finset.Icc 2 (Nat.log 2 X)).card := Finset.card_product _ _
      _ ≤ Nat.sqrt X * (Nat.log 2 X + 1) := by
          rw [Nat.card_Icc, Nat.card_Icc]
          exact Nat.mul_le_mul (by omega) (by omega)
  have hsum_eq : (∑ n ∈ Finset.Ioc 0 X, if ¬Nat.Prime n then ((ArithmeticFunction.vonMangoldt n * B n : ℝ) : ℂ) else 0) =
      ∑ n ∈ (Finset.Ioc 0 X).filter (fun n => ¬Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ((ArithmeticFunction.vonMangoldt n * B n : ℝ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnp : ¬Nat.Prime n <;> by_cases hv : ArithmeticFunction.vonMangoldt n = 0 <;> simp [hnp, hv]
  rw [hsum_eq]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ n ∈ (Finset.Ioc 0 X).filter (fun n => ¬Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
      ‖((ArithmeticFunction.vonMangoldt n * B n : ℝ) : ℂ)‖ ≤ M * Real.log (X : ℝ) := by
    intro n hn
    have hnI := (Finset.mem_filter.mp hn).1
    have hn0 : 0 < n := (Finset.mem_Ioc.mp hnI).1
    have hnX : n ≤ X := (Finset.mem_Ioc.mp hnI).2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hvm : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hnX))
    have hbn := hB n hnI
    calc ArithmeticFunction.vonMangoldt n * |B n|
        ≤ Real.log (X : ℝ) * M :=
          mul_le_mul hvm hbn (abs_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))
      _ = M * Real.log (X : ℝ) := mul_comm _ _
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcr : (((Finset.Ioc 0 X).filter (fun n => ¬Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) ≤
      (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have hnonneg : 0 ≤ M * Real.log (X : ℝ) :=
    mul_nonneg hM (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X)))
  calc (((Finset.Ioc 0 X).filter _).card : ℝ) * (M * Real.log (X : ℝ))
      ≤ ((Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ)) * (M * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hcr hnonneg
    _ = M * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) := by ring

lemma sum_inv_Icc_le (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / d ≤ Real.log (max 1 M : ℝ) + 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have ih' : ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / d ≤ Real.log (m : ℝ) + 1 := by
        simpa only [max_eq_right (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)] using ih
      have hstep : (1 : ℝ) / (m + 1 : ℕ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) := by
          have := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
          have hsub : -(1 / ((m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          linarith
        have hlog := Real.log_le_log (by positivity) hexp
        rw [Real.log_exp, Real.log_div hmpos.ne' (by positivity)] at hlog
        push_cast at hlog ⊢
        linarith
      have hmax : max (1 : ℝ) ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ m + 1))
      rw [hmax]
      linarith

lemma rosser_div_totient_ge :
    ∀ᶠ N : ℕ in atTop,
      ∀ d : ℕ, d ∣ ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N) → d < D_ros N →
        (d : ℝ) ≤ 3 * (d.totient : ℝ) := by
  have hlogY := log_le_rpow_ev 4 1 (55 / 1000000 : ℝ) (by norm_num)
  filter_upwards [Y_mid_ge_five_and_le_z, D_ros_bounds_ev, hlogY, eventually_ge_atTop 10] with
      N ⟨hY5, _, _⟩ ⟨_, _, _, hD_sqrt⟩ hlogY_N hN10 d hd hlt
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hsq : Squarefree d := (prodPrimesIco_squarefree _ _).squarefree_of_dvd hd
  have hd_eq : d.primeFactors.prod id = d := Nat.prod_primeFactors_of_squarefree hsq
  have hd0 : d ≠ 0 := hsq.ne_zero
  have hd_le2N : d ≤ 2 * N := by
    have h1 : (D_ros N : ℝ) ≤ 2 * (N : ℝ) := hD_sqrt.trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 2 : ℝ) ≤ 1))
    have hlt_r : (d : ℝ) < (D_ros N : ℝ) := by exact_mod_cast hlt
    exact_mod_cast (lt_of_lt_of_le hlt_r h1).le
  have hpow2 : 2 ^ d.primeFactors.card ≤ d := by
    calc 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp [Finset.prod_const]
      _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ = d := hd_eq
  have hcard_log : d.primeFactors.card ≤ Nat.log 2 (2 * N) :=
    Nat.le_log_of_pow_le (by omega) (hpow2.trans hd_le2N)
  have hlog2_le : (Nat.log 2 (2 * N) : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hp : (2 : ℝ) ^ Nat.log 2 (2 * N) ≤ (2 * N : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * N ≠ 0)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hl
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    nlinarith
  have hY_ge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := by rw [Y_mid]; exact Nat.le_ceil _
  have hcard_le_Ym1 : (d.primeFactors.card : ℝ) ≤ (Y_mid N : ℝ) - 1 := by
    have h4 : 4 * (Real.log (2 * (N : ℝ)) + 1) ≤ (Y_mid N : ℝ) := by
      have := hlogY_N
      simpa only [pow_one] using this.trans hY_ge
    have hc : (d.primeFactors.card : ℝ) ≤ (Nat.log 2 (2 * N) : ℝ) := by exact_mod_cast hcard_log
    have hY5r : (5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY5
    linarith
  have htot_eq : d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
    calc d.totient = (d.primeFactors.prod id).totient := by rw [hd_eq]
      _ = ∏ p ∈ d.primeFactors, (p - 1) := by
          have hind : ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
              (s.prod id).totient = ∏ p ∈ s, (p - 1) := by
            intro s hs
            induction s using Finset.induction with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have ha_p : Nat.Prime a := hs a (Finset.mem_insert_self a s)
              have hcop : Nat.Coprime a (s.prod id) := by
                refine ha_p.coprime_iff_not_dvd.mpr ?_
                intro hdvd
                rcases hdvd_finset_prod_prime ha_p hdvd with ⟨q, hqs, hqd⟩
                exact ha ((Nat.prime_dvd_prime_iff_eq ha_p (hs q (Finset.mem_insert_of_mem hqs))).mp hqd ▸ hqs)
              rw [show (id a * ∏ x ∈ s, id x) = a * s.prod id from rfl,
                Nat.totient_mul hcop, Nat.totient_prime ha_p,
                ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]
          exact hind _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hYm1_pos : (0 : ℝ) < (Y_mid N : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY5
    linarith
  have hprod_le : (d : ℝ) / (d.totient : ℝ) ≤ Real.exp 1 := by
    have hfrac_eq : (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
      have hden : (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p - 1 : ℕ) : ℝ) := by
        rw [htot_eq, Nat.cast_prod]
      have hnum : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← hd_eq]
        rw [Nat.cast_prod]; rfl
      rw [hnum, hden, Finset.prod_div_distrib]
    rw [hfrac_eq]
    have hpt : ∀ p ∈ d.primeFactors, (p : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((Y_mid N : ℝ) - 1)) := by
      intro p hp
      have hm := mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono hd (prodPrimesIco_ne_zero _ _) hp)
      have hpY : (Y_mid N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_right 5 (Y_mid N)).trans hm.2.1
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_trans hY5 ((le_max_right 5 (Y_mid N)).trans hm.2.1))
      have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_of_lt (by omega : 0 < p))]; simp
      rw [hpm1]
      have h1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      have h2 : 1 + 1 / ((p : ℝ) - 1) ≤ 1 + 1 / ((Y_mid N : ℝ) - 1) := by
        have := one_div_le_one_div_of_le hYm1_pos (by linarith : (Y_mid N : ℝ) - 1 ≤ (p : ℝ) - 1)
        linarith
      exact (h1 ▸ h2).trans (by linarith [Real.add_one_le_exp (1 / ((Y_mid N : ℝ) - 1))])
    calc ∏ p ∈ d.primeFactors, (p : ℝ) / ((p - 1 : ℕ) : ℝ)
        ≤ ∏ _p ∈ d.primeFactors, Real.exp (1 / ((Y_mid N : ℝ) - 1)) := by
          exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hpt
      _ = Real.exp ((d.primeFactors.card : ℝ) * (1 / ((Y_mid N : ℝ) - 1))) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          rw [mul_one_div, div_le_one hYm1_pos]
          exact hcard_le_Ym1
  have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hle3 : (d : ℝ) / (d.totient : ℝ) ≤ 3 := hprod_le.trans hexp3
  exact (div_le_iff₀ htot_pos).mp hle3

lemma R_main_abs_le :
    ∀ᶠ N : ℕ in atTop, |R_main N| ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by
  filter_upwards [Y_mid_ge_five_and_le_z, D_ros_bounds_ev, rosser_div_totient_ge, eventually_ge_atTop 2] with
      N ⟨hY5, _, _⟩ ⟨hDpos, _, _, hD_sqrt⟩ htot hN2
  rw [R_main, BoundingSieve.mainSum]
  have hsum_le :
      |∑ d ∈ (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)).prodPrimes.divisors,
          MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
            (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)) (D_ros N) d *
          (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)).nu d| ≤
        ∑ d ∈ Finset.Icc 1 (D_ros N), (3 : ℝ) / d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ d ∈ (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)).prodPrimes.divisors,
        |MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
            (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)) (D_ros N) d *
          (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)).nu d| ≤
          if d ∈ Finset.Icc 1 (D_ros N) then (3 : ℝ) / d else 0 := by
      intro d hd
      change d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)).divisors at hd
      have hd_dvd : d ∣ ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N) := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero (prodPrimesIco_ne_zero _ _)))
      rw [MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight]
      by_cases hcond : d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)).divisors ∧
          d < D_ros N ∧ MathlibNt.SieveTheory.LinearSieve.LowerRosserAdmissible (D_ros N) d
      · rw [if_pos hcond, if_pos (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, hcond.2.1.le⟩)]
        have hnu : (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)).nu d = 1 / (d.totient : ℝ) := by
          change ChenBridge.totientNu d = _
          rw [ChenBridge.totientNu]
          exact if_neg hd0
        rw [hnu, abs_mul]
        have hw1 : |(if Even d.primeFactors.card then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
        have htot_d := htot d hd_dvd hcond.2.1
        have htot_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
        have h1dt : (0 : ℝ) ≤ 1 / (d.totient : ℝ) := by positivity
        calc |(if Even d.primeFactors.card then (1 : ℝ) else -1)| * |1 / (d.totient : ℝ)|
            ≤ 1 * (1 / (d.totient : ℝ)) := by
              rw [abs_of_nonneg h1dt]; exact mul_le_mul_of_nonneg_right hw1 h1dt
          _ = 1 / (d.totient : ℝ) := one_mul _
          _ ≤ (3 : ℝ) / d := by
              rw [div_le_div_iff₀ htot_pos (by exact_mod_cast Nat.pos_of_ne_zero hd0)]
              linarith
      · rw [if_neg hcond, zero_mul, abs_zero]
        split_ifs <;> positivity
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    exact (Finset.mem_filter.mp hd).2
  refine hsum_le.trans ?_
  have hsum_eq : (∑ d ∈ Finset.Icc 1 (D_ros N), (3 : ℝ) / d) =
      (3 : ℝ) * ∑ d ∈ Finset.Icc 1 (D_ros N), (1 : ℝ) / d := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  rw [hsum_eq]
  have hharm := sum_inv_Icc_le (D_ros N)
  have hD_le_2N : max (1 : ℝ) (D_ros N : ℝ) ≤ 2 * (N : ℝ) := by
    refine max_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) ?_
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    exact hD_sqrt.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hlog_le : Real.log (max (1 : ℝ) (D_ros N : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by positivity) hD_le_2N
  exact mul_le_mul_of_nonneg_left (hharm.trans (by linarith)) (by positivity)

lemma Db_bounds_ev16 :
    ∀ᶠ N : ℕ in atTop, 0 < D_b N ∧ (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) := by
  have hpow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 16 / 10000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hpow, eventually_ge_atTop 2] with N h2 hN2
  have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have h2x : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) :=
    h2.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  simp only [D_b]
  refine ⟨Nat.floor_pos.mpr (by linarith), ?_⟩
  exact Nat.floor_le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * N) (16 / 10000 : ℝ))

lemma Db_bounds_ev :
    ∀ᶠ N : ℕ in atTop, 0 < D_b N ∧ (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) := by
  filter_upwards [Db_bounds_ev16, eventually_ge_atTop 2] with N ⟨hpos, h16⟩ hN2
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  exact ⟨hpos, h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))⟩

lemma abs_B_U_le (N q : ℕ) (hB : B_U N q = ∑ d ∈ B_set N, if d ∣ q then w_U N d else 0)
    (hY5 : 5 ≤ Y_mid N) :
    |B_U N q| ≤ (D_b N : ℝ) := by
  rw [hB]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ d ∈ B_set N, |if d ∣ q then w_U N d else 0| ≤ 1 := by
    intro d _
    split_ifs
    · rw [w_U]; exact abs_brunWeights_le_one _ (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj _ d
    · norm_num
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : B_set N ⊆ Finset.Icc 1 (D_b N) := Finset.filter_subset _ _
  have hcard : (B_set N).card ≤ D_b N := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  exact_mod_cast hcard

lemma abs_B_L_le (N q : ℕ) (hB : B_L N q = ∑ d ∈ B_set N, if d ∣ q then w_L N d else 0) :
    |B_L N q| ≤ (2 * (Fintype.card (bpS N).ι : ℝ) + 1) * (D_b N : ℝ) := by
  rw [hB]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ d ∈ B_set N, |if d ∣ q then w_L N d else 0| ≤ 2 * (Fintype.card (bpS N).ι : ℝ) + 1 := by
    intro d _
    split_ifs
    · rw [w_L]; exact abs_brunLowerWeights_le _ (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj _ d
    · positivity
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : B_set N ⊆ Finset.Icc 1 (D_b N) := Finset.filter_subset _ _
  have hcard : (B_set N).card ≤ D_b N := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)).trans_eq (mul_comm _ _)

lemma minor_brun_sum_le (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (L U c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ),
        ¬ChenBridge.IsMajorArc N θ →
        c ∈ R18 →
        ChenBridge.L_cut N ≤ L →
        L ≤ U →
        U ≤ 2 * N →
        0 < C_b →
        (∀ d ∈ B_set N, |w_b d| ≤ C_b) →
        ‖∑ q ∈ Finset.Ioc L U,
            if Nat.Prime q ∧ q ≡ c [MOD 18] then
              ((∑ d ∈ B_set N, if d ∣ q + 2 then w_b d else 0 : ℝ) : ℂ) * Ex (θ * (q : ℝ))
            else 0‖ ≤
          C_b * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
  filter_upwards [exps.minor_sieved_prime19 20000, Y_mid_ge_five_and_le_z, D_ros_bounds_ev, Db_bounds_ev16,
      eventually_ge_atTop 2] with
      N hmin_N ⟨hY5, _, _⟩ ⟨hDpos, _, hD_ub, _⟩ ⟨hDb_pos, hDb_ub⟩ hN2
  intro L U c θ w_b C_b hmin hcR18 hLcut hLU hU2N hCb hw_b
  let wb_norm : ℕ → ℝ := fun d => w_b d / C_b
  let sign_ros : ℕ → ℝ := fun k => if Even k then 1 else -1
  have hDb_ub' : (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) := by exact_mod_cast hDb_ub
  have hD_ub' : (D_ros N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by exact_mod_cast hD_ub
  have hsum_eq :
      (∑ q ∈ Finset.Ioc L U,
          if Nat.Prime q ∧ q ≡ c [MOD 18] then
            ((∑ d ∈ B_set N, if d ∣ q + 2 then w_b d else 0 : ℝ) : ℂ) * Ex (θ * (q : ℝ))
          else 0) =
        (C_b : ℂ) * ∑ q ∈ Finset.Ioc L U,
          if Nat.Prime q ∧ q ≡ c [MOD 18] then
            (ChenBridge.rosserSieveVal false (fun _ => false) (fun _ => 2) {1} (B_set N) ∅
              wb_norm sign_ros (q + 2) : ℂ) * Ex (θ * (q : ℝ))
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · have hbridge := inps.rosser_bridge (max 5 (Y_mid N)) (D_b N) (if c % 3 = 1 then 3 else 1) (q + 2)
        false (fun _ => false) (fun _ => 2) {1} ∅ wb_norm 1
        (le_max_left _ _) (sOf_c_props c hcR18 q hq.2).1 (sOf_c_props c hcR18 q hq.2).2.1 rfl
        (fun _ hp => by simp at hp)
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, Finset.powerset_empty,
        Finset.prod_empty, Nat.one_dvd, mul_one, Finset.sort_empty, List.length_nil, not_lt_zero,
        IsEmpty.forall_iff, implies_true, and_true, one_mul] at hbridge
      have hs0 : sign_ros 0 = 1 := if_pos (by decide : Even 0)
      have hCb_mul : (∑ d ∈ B_set N, if d ∣ q + 2 then w_b d else 0) =
          C_b * ∑ d ∈ B_set N, if d ∣ (q + 2) / (if c % 3 = 1 then 3 else 1) then wb_norm d else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd5 : ∀ p : ℕ, p ∣ d → Nat.Prime p → 5 ≤ p := by
          intro p hpd hp
          have hm := (Finset.mem_filter.mp hd).2
          have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          exact (mem_primeFactors_prodPrimesIco.mp
            (Nat.primeFactors_mono hm (prodPrimesIco_ne_zero _ _) (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdpos.ne'⟩))).2.1
        simp only [dvd_div_sOf_iff c q d hcR18 hq.2 hd5]
        dsimp [wb_norm]
        by_cases hdq : d ∣ q + 2
        · rw [if_pos hdq, if_pos hdq]; field_simp [hCb.ne']
        · rw [if_neg hdq, if_neg hdq, mul_zero]
      have heq_r : (∑ d ∈ B_set N, if d ∣ q + 2 then w_b d else 0) =
          C_b * ChenBridge.rosserSieveVal false (fun _ => false) (fun _ => 2) {1} (B_set N) ∅
            wb_norm sign_ros (q + 2) := by
        simp only [show (1 : ℕ) < 2 by decide, ↓reduceIte, hs0, mul_one,
          Finset.card_empty, (by decide : Even 0)] at hbridge
        dsimp only [B_set] at hCb_mul ⊢
        rw [hCb_mul]
        exact congrArg (C_b * ·) hbridge.symm
      rw [heq_r, Complex.ofReal_mul]
      ring
    · simp
  rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hCb.le]
  have hDros_max : ((max 2 (D_ros N) : ℕ) : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have h2le : ((2 : ℕ) : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
      norm_num
      linarith [Real.one_le_rpow h2N1 (by norm_num : (0 : ℝ) ≤ 496 / 1000)]
    rw [Nat.cast_max]
    exact max_le h2le hD_ub'
  have hS_app := hmin_N (max 2 (D_ros N)) (D_b N) (max 5 (Y_mid N)) L U c
    false (fun _ => false) (fun _ => 2) {1} (B_set N) ∅ wb_norm sign_ros θ
    hmin hcR18 hLcut hLU hU2N (by omega) hDb_pos (le_max_left _ _)
    hDros_max
    hDb_ub' rfl
    (fun d hd => by
      have hm := Finset.mem_filter.mp hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hm.1).1
      refine ⟨hdpos, (Finset.mem_Icc.mp hm.1).2, fun p hpd hp => ?_⟩
      exact (mem_primeFactors_prodPrimesIco.mp
        (Nat.primeFactors_mono hm.2 (prodPrimesIco_ne_zero _ _) (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdpos.ne'⟩))).2)
    (fun d hd => by
      dsimp [wb_norm]
      rw [abs_div, abs_of_pos hCb]
      exact div_le_one_of_le₀ (hw_b d hd) hCb.le)
    (fun k => by dsimp [sign_ros]; split_ifs <;> norm_num)
    (fun p1 hp1 => by rw [Finset.mem_singleton] at hp1; subst hp1; simp)
    (fun _ hp => by simp at hp)
    (fun s hs p1 hp1 _ _ => by
      rw [Finset.powerset_empty, Finset.mem_singleton] at hs; subst hs
      rw [Finset.mem_singleton] at hp1; subst hp1
      refine ⟨by simp, ?_⟩
      simp [ChenBridge.capacity])
  exact mul_le_mul_of_nonneg_left hS_app hCb.le

lemma minor_rosser_B_U_sum_le (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (L U c : ℕ) (θ : ℝ),
        ¬ChenBridge.IsMajorArc N θ →
        c ∈ R18 →
        ChenBridge.L_cut N ≤ L →
        L ≤ U →
        U ≤ 2 * N →
        ‖∑ q ∈ Finset.Ioc L U,
            if Nat.Prime q ∧ q ≡ c [MOD 18] then
              ((B_U N (q + 2) * R_L_sum N (q + 2) : ℝ) : ℂ) * Ex (θ * (q : ℝ))
            else 0‖ ≤
          (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
  filter_upwards [exps.minor_sieved_prime19 20000, B_U_eq_Bset exps, Y_mid_ge_five_and_le_z,
      D_ros_bounds_ev, Db_bounds_ev16, R_L_capacity] with
      N hmin_N hBU_N ⟨hY5, hYz, hz16⟩ ⟨hDpos, _, hD_ub, _⟩ ⟨hDb_pos, hDb_ub⟩ hcap
  intro L U c θ hmin hcR18 hLcut hLU hU2N
  let P_prime_set := (Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime
  let sign_ros : ℕ → ℝ := fun k => if Even k then 1 else -1
  have hsum_eq :
      (∑ q ∈ Finset.Ioc L U,
          if Nat.Prime q ∧ q ≡ c [MOD 18] then
            ((B_U N (q + 2) * R_L_sum N (q + 2) : ℝ) : ℂ) * Ex (θ * (q : ℝ))
          else 0) =
        ∑ q ∈ Finset.Ioc L U,
          if Nat.Prime q ∧ q ≡ c [MOD 18] then
            (ChenBridge.rosserSieveVal false (fun i => i.bodd) (fun _ => D_ros N)
              {1} (B_set N) P_prime_set (w_U N) sign_ros (q + 2) : ℂ) * Ex (θ * (q : ℝ))
          else 0 := by
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with hq
    · have hbridge := inps.rosser_bridge (max 5 (Y_mid N)) (D_b N) (if c % 3 = 1 then 3 else 1) (q + 2)
        false (fun i => i.bodd) (fun _ => D_ros N) {1} P_prime_set (w_U N) 1
        (le_max_left _ _) (sOf_c_props c hcR18 q hq.2).1 (sOf_c_props c hcR18 q hq.2).2.1 rfl
        (fun p hp => ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1, trivial⟩)
      simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, one_mul] at hbridge
      have hBUq : B_U N (q + 2) = ∑ d ∈ B_set N, if d ∣ (q + 2) / (if c % 3 = 1 then 3 else 1) then w_U N d else 0 := by
        rw [hBU_N (by omega)]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd5 : ∀ p : ℕ, p ∣ d → Nat.Prime p → 5 ≤ p := by
          intro p hpd hp
          have hm := (Finset.mem_filter.mp hd).2
          have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          exact (mem_primeFactors_prodPrimesIco.mp
            (Nat.primeFactors_mono hm (prodPrimesIco_ne_zero _ _) (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdpos.ne'⟩))).2.1
        simp only [dvd_div_sOf_iff c q d hcR18 hq.2 hd5]
      have hRLq : R_L_sum N (q + 2) =
          ∑ s ∈ P_prime_set.powerset,
            have ps := s.sort (fun x1 x2 => x1 ≥ x2)
            if s.prod id < D_ros N ∧
                ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N then
              sign_ros s.card * (if s.prod id ∣ (q + 2) / (if c % 3 = 1 then 3 else 1) then 1 else 0)
            else 0 := by
        rw [R_L_rosser_eq N (q + 2) hY5 (by omega)]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hd5 : ∀ p : ℕ, p ∣ s.prod id → Nat.Prime p → 5 ≤ p := by
          intro p hpd hp
          rcases hdvd_finset_prod_prime hp hpd with ⟨r, hrs, hpr⟩
          have hr := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hrs)).1).1
          have hr_pr := (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hrs)).2
          rw [(Nat.prime_dvd_prime_iff_eq hp hr_pr).mp hpr]
          exact (le_max_left 5 (Y_mid N)).trans hr
        simp only [dvd_div_sOf_iff c q (s.prod id) hcR18 hq.2 hd5, sign_ros]
      rw [hBUq, hRLq]
      dsimp only [B_set, sign_ros]
      exact congrArg (fun r : ℝ => (r : ℂ) * Ex (θ * (q : ℝ))) (by convert hbridge.symm)
    · simp
  rw [hsum_eq]
  exact hmin_N (D_ros N) (D_b N) (max 5 (Y_mid N)) L U c
    false (fun i => i.bodd) (fun _ => D_ros N) {1} (B_set N) P_prime_set (w_U N) sign_ros θ
    hmin hcR18 hLcut hLU hU2N hDpos hDb_pos (le_max_left _ _)
    (by exact_mod_cast hD_ub) (by exact_mod_cast hDb_ub) rfl
    (fun d hd => by
      have hm := Finset.mem_filter.mp hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hm.1).1
      refine ⟨hdpos, (Finset.mem_Icc.mp hm.1).2, fun p hpd hp => ?_⟩
      exact (mem_primeFactors_prodPrimesIco.mp
        (Nat.primeFactors_mono hm.2 (prodPrimesIco_ne_zero _ _) (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdpos.ne'⟩))).2)
    (fun d _ => by
      rw [w_U]; exact abs_brunWeights_le_one _ (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj _ d)
    (fun k => by dsimp [sign_ros]; split_ifs <;> norm_num)
    (fun p1 hp1 => by rw [Finset.mem_singleton] at hp1; subst hp1; simp)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1, trivial⟩)
    (fun s hs p1 hp1 hlt hstep => by
      rw [Finset.mem_singleton] at hp1; subst hp1
      exact hcap s hs hlt hstep)

lemma norm_add_sub_le_sum (a b c : ℂ) (x y z : ℝ)
    (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) (hc : ‖c‖ ≤ z) :
    ‖a + b - c‖ ≤ x + y + z := by
  have h1 : ‖a + b‖ ≤ x + y := (norm_add_le a b).trans (add_le_add ha hb)
  have h2 : ‖a + b - c‖ ≤ ‖a + b‖ + ‖c‖ := norm_sub_le (a + b) c
  linarith [h1, h2, hc]

lemma abs_Bpp_bound (mn rm bu bl Db C_L_val M_b : ℝ)
    (hmn : 0 ≤ mn) (hbu : |bu| ≤ Db) (hbl : |bl| ≤ C_L_val * Db)
    (hMb : M_b = |rm| + C_L_val + 2) :
    |mn * (rm * bu + (bl - bu))| ≤ mn * (M_b * Db) := by
  have hDb : 0 ≤ Db := le_trans (abs_nonneg _) hbu
  have hrm : |rm * bu| ≤ |rm| * Db := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbu (abs_nonneg _)
  have hsub_tri : |bl - bu| ≤ |bl| + |bu| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le bl 0 bu
  have htri : |rm * bu + (bl - bu)| ≤ (|rm| + C_L_val + 1) * Db := by
    have ha := abs_add_le (rm * bu) (bl - bu)
    linarith [ha, hrm, hsub_tri, hbl, hbu]
  have hle : (|rm| + C_L_val + 1) * Db ≤ M_b * Db := by
    rw [hMb]; nlinarith
  rw [abs_mul, abs_of_nonneg hmn]
  exact mul_le_mul_of_nonneg_left (htri.trans hle) hmn

lemma prime_power_Bfn_norm_le (M : ℕ) (hM : 4 ≤ M) (θ : ℝ)
    (Bfn : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (hBfn : ∀ p ∈ Finset.Ioc 0 M, |Bfn p| ≤ K) :
    ‖∑ p ∈ Finset.Ioc 0 M,
        if ¬Nat.Prime p then ((ArithmeticFunction.vonMangoldt p * Bfn p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0‖ ≤
      K * ((Nat.log 2 M + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ) * Real.log (M : ℝ) := by
  have htri : ‖∑ p ∈ Finset.Ioc 0 M,
        if ¬Nat.Prime p then ((ArithmeticFunction.vonMangoldt p * Bfn p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0‖ ≤
      ∑ p ∈ Finset.Ioc 0 M, if ¬Nat.Prime p then ArithmeticFunction.vonMangoldt p * |Bfn p| else 0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    by_cases hnp : ¬Nat.Prime p
    · rw [if_pos hnp, if_pos hnp, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    · rw [if_neg hnp, if_neg hnp, norm_zero]
  have hpp := prime_power_vonMangoldt_sum_le M hM (fun p => |Bfn p|) K hK
    (fun p hp => by rw [abs_abs]; exact hBfn p hp)
  have hrhs : ∑ p ∈ Finset.Ioc 0 M, (if ¬Nat.Prime p then ArithmeticFunction.vonMangoldt p * |Bfn p| else 0) =
      ‖∑ p ∈ Finset.Ioc 0 M, if ¬Nat.Prime p then ((ArithmeticFunction.vonMangoldt p * |Bfn p| : ℝ) : ℂ) else 0‖ := by
    have hnn : 0 ≤ ∑ p ∈ Finset.Ioc 0 M, if ¬Nat.Prime p then ArithmeticFunction.vonMangoldt p * |Bfn p| else 0 :=
      Finset.sum_nonneg fun p _ => by by_cases hnp : ¬Nat.Prime p <;> simp [hnp, mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _)]
    have hcr : (∑ p ∈ Finset.Ioc 0 M, if ¬Nat.Prime p then ((ArithmeticFunction.vonMangoldt p * |Bfn p| : ℝ) : ℂ) else 0) =
        ((∑ p ∈ Finset.Ioc 0 M, if ¬Nat.Prime p then ArithmeticFunction.vonMangoldt p * |Bfn p| else 0 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hnp : ¬Nat.Prime p <;> simp [hnp]
    rw [hcr, Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [← hrhs] at hpp
  exact htri.trans hpp

lemma nat_log2_le_real_log (M : ℕ) (hM : 1 ≤ M) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 2 * Real.log (M : ℝ) + 2 := by
  have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg h1
  push_cast
  nlinarith

lemma stage1_minor_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ¬ChenBridge.IsMajorArc N θ →
        ‖realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖ ≤
          (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  have hlog_ev := log_le_rpow_ev (4 * ((bpS_K0 : ℝ) + 15)) 4 (1 / 10000000 : ℝ) (by norm_num)
  have hlog_pp := log_le_rpow_ev (2 * ((bpS_K0 : ℝ) + 15)) 4 (1 / 100000 : ℝ) (by norm_num)
  filter_upwards [minor_brun_sum_le inps exps, minor_rosser_B_U_sum_le inps exps, B_U_eq_Bset exps, B_L_eq_Bset exps,
      Y_mid_ge_five_and_le_z, hiI_bounds_ev, Db_bounds_ev, card_bpS_ι_le, R_main_abs_le,
      modelNorm5_tight_eventually, hlog_ev, hlog_pp, eventually_ge_atTop 10] with
      N hbr_min hros_min hBU_N hBL_N ⟨hY5, _, _⟩ ⟨hLcut, hNcut2N, hNcut10⟩ ⟨hDb_pos, hDb_ub⟩
      hcard_ι hRm_le hnorm5 hlog_sm hlog_pp' hN10
  intro c hcR18 θ hmin
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hmn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  have hmn_ub : modelNorm5 (z_chen N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := hnorm5.2.2.2
  let C_L : ℝ := 2 * (Fintype.card (bpS N).ι : ℝ) + 1
  have hCL_pos : 0 < C_L := by positivity
  let M_b : ℝ := |R_main N| + C_L + 2
  have hMb_pos : 0 < M_b := by positivity
  have hw_L_bnd : ∀ d ∈ B_set N, |w_L N d| ≤ C_L := fun d _ => by
    rw [w_L]; exact abs_brunLowerWeights_le _ (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj _ d
  have hw_U_bnd : ∀ d ∈ B_set N, |w_U N d| ≤ 1 := fun d _ => by
    rw [w_U]; exact abs_brunWeights_le_one _ (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj _ d
  -- 1) Bound A1_only via Abel + minor_sieved_prime
  let gA1 : ℕ → ℂ := fun p =>
    if Nat.Prime p ∧ p ≡ c [MOD 18] then
      ((B_U N (p + 2) * R_L_sum N (p + 2) + (B_L N (p + 2) - B_U N (p + 2)) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
    else 0
  have hA1_eq : realFourier (hiI N) (A1_only N c) θ =
      ((modelNorm5 (z_chen N - 1) : ℝ) : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), ((Real.log (p : ℝ) : ℝ) : ℂ) * gA1 p := by
    rw [realFourier, Finset.mul_sum]
    change ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (A1_only N c p : ℂ) * Ex (θ * (p : ℝ)) = _
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpI : p ∈ hiI N := hp
    rw [A1_only]
    by_cases h18 : p ≡ c [MOD 18] <;> by_cases hpr : Nat.Prime p
    · rw [if_pos ⟨hpI, h18, hpr⟩]; dsimp [gA1]; rw [if_pos ⟨hpr, h18⟩]; push_cast; ring
    · rw [if_neg (fun h => hpr h.2.2)]; dsimp [gA1]; rw [if_neg (fun h => hpr h.1)]; simp
    · rw [if_neg (fun h => h18 h.2.1)]; dsimp [gA1]; rw [if_neg (fun h => h18 h.2)]; simp
    · rw [if_neg (fun h => h18 h.2.1)]; dsimp [gA1]; rw [if_neg (fun h => h18 h.2)]; simp
  have hgA1_bnd : ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
      ‖∑ p ∈ Finset.Ioc (N_cut N) k, gA1 p‖ ≤ (C_L + 2) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
    intro k hk
    have hk_le : k ≤ 2 * N := (Finset.mem_Ioc.mp hk).2
    have hsplit : (∑ p ∈ Finset.Ioc (N_cut N) k, gA1 p) =
        (∑ p ∈ Finset.Ioc (N_cut N) k,
          if Nat.Prime p ∧ p ≡ c [MOD 18] then ((B_U N (p + 2) * R_L_sum N (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) +
        (∑ p ∈ Finset.Ioc (N_cut N) k,
          if Nat.Prime p ∧ p ≡ c [MOD 18] then ((∑ d ∈ B_set N, if d ∣ p + 2 then w_L N d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
        (∑ p ∈ Finset.Ioc (N_cut N) k,
          if Nat.Prime p ∧ p ≡ c [MOD 18] then ((∑ d ∈ B_set N, if d ∣ p + 2 then w_U N d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hppos : 0 < p + 2 := by omega
      dsimp [gA1]
      split_ifs
      · rw [hBU_N hppos, hBL_N hppos]; push_cast; ring
      · simp
    rw [hsplit]
    have h1 := hros_min (N_cut N) k c θ hmin hcR18 hLcut (Finset.mem_Ioc.mp hk).1.le hk_le
    have h2 := hbr_min (N_cut N) k c θ (w_L N) C_L hmin hcR18 hLcut (Finset.mem_Ioc.mp hk).1.le hk_le hCL_pos hw_L_bnd
    have h3 := hbr_min (N_cut N) k c θ (w_U N) 1 hmin hcR18 hLcut (Finset.mem_Ioc.mp hk).1.le hk_le one_pos hw_U_bnd
    exact (norm_add_sub_le_sum _ _ _ _ _ _ h1 h2 h3).trans_eq (by ring)
  have hA1_norm : ‖realFourier (hiI N) (A1_only N c) θ‖ ≤
      modelNorm5 (z_chen N - 1) * (2 * Real.log (2 * (N : ℝ)) * ((C_L + 2) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ))) := by
    rw [hA1_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmn]
    refine mul_le_mul_of_nonneg_left ?_ hmn
    have habel := abel_Ioc_log_bound (N_cut N) (2 * N) (by omega) hNcut2N gA1
      ((C_L + 2) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) (by positivity) hgA1_bnd
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using habel
  -- 2) Bound Surr_A1_lam prime part + prime-power part
  let gSurr : ℕ → ℂ := fun p =>
    if Nat.Prime p ∧ p ≡ c [MOD 18] then
      ((R_main N * B_U N (p + 2) + (B_L N (p + 2) - B_U N (p + 2)) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
    else 0
  have hSurr_split : realFourier (hiI N) (Surr_A1_lam N c) θ =
      ((modelNorm5 (z_chen N - 1) : ℝ) : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), ((Real.log (p : ℝ) : ℝ) : ℂ) * gSurr p +
      ∑ p ∈ Finset.Ioc 0 (2 * N),
        if ¬Nat.Prime p then
          ((ArithmeticFunction.vonMangoldt p *
            (if p ∈ hiI N ∧ p ≡ c [MOD 18] then
              modelNorm5 (z_chen N - 1) * (R_main N * B_U N (p + 2) + (B_L N (p + 2) - B_U N (p + 2)))
            else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
        else 0 := by
    rw [realFourier]
    have hhiI_eq : hiI N = Finset.Ioc (N_cut N) (2 * N) := rfl
    have hsub : hiI N ⊆ Finset.Ioc 0 (2 * N) := by rw [hhiI_eq]; exact Finset.Ioc_subset_Ioc_left (Nat.zero_le _)
    have hpp_eq : (∑ p ∈ Finset.Ioc 0 (2 * N),
        if ¬Nat.Prime p then
          ((ArithmeticFunction.vonMangoldt p *
            (if p ∈ hiI N ∧ p ≡ c [MOD 18] then
              modelNorm5 (z_chen N - 1) * (R_main N * B_U N (p + 2) + (B_L N (p + 2) - B_U N (p + 2)))
            else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
        else 0) =
        ∑ p ∈ hiI N,
          if ¬Nat.Prime p ∧ p ≡ c [MOD 18] then (Surr_A1_lam N c p : ℂ) * Ex (θ * (p : ℝ)) else 0 := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [Surr_A1_lam]
        by_cases hnp : ¬Nat.Prime p <;> by_cases h18 : p ≡ c [MOD 18]
        · rw [if_pos hnp, if_pos ⟨hp, h18⟩, if_pos ⟨hnp, h18⟩, if_pos ⟨hp, h18⟩]; push_cast; ring
        · rw [if_pos hnp, if_neg (fun h => h18 h.2), if_neg (fun h => h18 h.2)]; simp
        · rw [if_neg hnp, if_neg (fun h => hnp h.1)]
        · rw [if_neg hnp, if_neg (fun h => hnp h.1)]
      · intro p _ hpni
        have hpni' : ¬(p ∈ hiI N ∧ p ≡ c [MOD 18]) := fun h => hpni h.1
        by_cases hnp : ¬Nat.Prime p
        · rw [if_pos hnp, if_neg hpni', mul_zero, Complex.ofReal_zero, zero_mul]
        · rw [if_neg hnp]
    rw [hpp_eq, Finset.mul_sum, show ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), ((modelNorm5 (z_chen N - 1) : ℝ) : ℂ) *
        (((Real.log (p : ℝ) : ℝ) : ℂ) * gSurr p) = ∑ p ∈ hiI N, ((modelNorm5 (z_chen N - 1) : ℝ) : ℂ) *
        (((Real.log (p : ℝ) : ℝ) : ℂ) * gSurr p) from rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Surr_A1_lam]
    by_cases hpr : Nat.Prime p <;> by_cases h18 : p ≡ c [MOD 18]
    · dsimp [gSurr]
      rw [if_pos ⟨hp, h18⟩, if_pos ⟨hpr, h18⟩, if_neg (fun h => h.1 hpr), add_zero,
        ArithmeticFunction.vonMangoldt_apply_prime hpr]
      push_cast; ring
    · dsimp [gSurr]
      rw [if_neg (fun h => h18 h.2), if_neg (fun h => h18 h.2), if_neg (fun h => h18 h.2)]; simp
    · dsimp [gSurr]
      rw [if_pos ⟨hp, h18⟩, if_neg (fun h => hpr h.1), if_pos ⟨hpr, h18⟩]; simp
    · dsimp [gSurr]
      rw [if_neg (fun h => h18 h.2), if_neg (fun h => hpr h.1), if_neg (fun h => h18 h.2)]; simp
  have hgSurr_bnd : ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
      ‖∑ p ∈ Finset.Ioc (N_cut N) k, gSurr p‖ ≤ (|R_main N| + C_L + 1) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
    intro k hk
    have hk_le : k ≤ 2 * N := (Finset.mem_Ioc.mp hk).2
    have hsplit : (∑ p ∈ Finset.Ioc (N_cut N) k, gSurr p) =
        ((R_main N : ℝ) : ℂ) * (∑ p ∈ Finset.Ioc (N_cut N) k,
          if Nat.Prime p ∧ p ≡ c [MOD 18] then ((∑ d ∈ B_set N, if d ∣ p + 2 then w_U N d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) +
        (∑ p ∈ Finset.Ioc (N_cut N) k,
          if Nat.Prime p ∧ p ≡ c [MOD 18] then ((∑ d ∈ B_set N, if d ∣ p + 2 then w_L N d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
        (∑ p ∈ Finset.Ioc (N_cut N) k,
          if Nat.Prime p ∧ p ≡ c [MOD 18] then ((∑ d ∈ B_set N, if d ∣ p + 2 then w_U N d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [gSurr]
      split_ifs with hq
      · have hppos : 0 < p + 2 := by omega
        rw [hBU_N hppos, hBL_N hppos]; push_cast; ring
      · simp
    rw [hsplit]
    have h1 := hbr_min (N_cut N) k c θ (w_U N) 1 hmin hcR18 hLcut (Finset.mem_Ioc.mp hk).1.le hk_le one_pos hw_U_bnd
    have h2 := hbr_min (N_cut N) k c θ (w_L N) C_L hmin hcR18 hLcut (Finset.mem_Ioc.mp hk).1.le hk_le hCL_pos hw_L_bnd
    have h1n : ‖((R_main N : ℝ) : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) k,
          if Nat.Prime p ∧ p ≡ c [MOD 18] then
            ((∑ d ∈ B_set N, if d ∣ p + 2 then w_U N d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0‖ ≤ |R_main N| * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |R_main N| * ‖∑ p ∈ Finset.Ioc (N_cut N) k,
              if Nat.Prime p ∧ p ≡ c [MOD 18] then
                ((∑ d ∈ B_set N, if d ∣ p + 2 then w_U N d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ))
              else 0‖
          ≤ |R_main N| * (1 * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |R_main N| * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by ring
    exact (norm_add_sub_le_sum _ _ _ _ _ _ h1n h2 h1).trans_eq (by ring)
  have hSurr_prime_norm :
      ‖((modelNorm5 (z_chen N - 1) : ℝ) : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), ((Real.log (p : ℝ) : ℝ) : ℂ) * gSurr p‖ ≤
        modelNorm5 (z_chen N - 1) * (2 * Real.log (2 * (N : ℝ)) * ((|R_main N| + C_L + 1) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmn]
    refine mul_le_mul_of_nonneg_left ?_ hmn
    have habel := abel_Ioc_log_bound (N_cut N) (2 * N) (by omega) hNcut2N gSurr
      ((|R_main N| + C_L + 1) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) (by positivity) hgSurr_bnd
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using habel
  -- 2b) Prime-power part of Surr_A1_lam
  let Bpp : ℕ → ℝ := fun p =>
    if p ∈ hiI N ∧ p ≡ c [MOD 18] then
      modelNorm5 (z_chen N - 1) * (R_main N * B_U N (p + 2) + (B_L N (p + 2) - B_U N (p + 2)))
    else 0
  have hBpp_bnd : ∀ p ∈ Finset.Ioc 0 (2 * N), |Bpp p| ≤ modelNorm5 (z_chen N - 1) * (M_b * (D_b N : ℝ)) := by
    intro p _
    dsimp [Bpp]
    by_cases hcond : p ∈ hiI N ∧ p ≡ c [MOD 18]
    · rw [if_pos hcond]
      have hppos : 0 < p + 2 := by omega
      exact abs_Bpp_bound _ _ _ _ (D_b N : ℝ) C_L M_b hmn
        (abs_B_U_le N (p + 2) (hBU_N hppos) hY5)
        (abs_B_L_le N (p + 2) (hBL_N hppos)) rfl
    · rw [if_neg hcond, abs_zero]
      exact mul_nonneg hmn (mul_nonneg hMb_pos.le (Nat.cast_nonneg _))
  have hSurr_pp_norm :
      ‖∑ p ∈ Finset.Ioc 0 (2 * N),
          if ¬Nat.Prime p then ((ArithmeticFunction.vonMangoldt p * Bpp p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0‖ ≤
        modelNorm5 (z_chen N - 1) * (M_b * (D_b N : ℝ)) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
          (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) := by
    have hK_nn : 0 ≤ modelNorm5 (z_chen N - 1) * (M_b * (D_b N : ℝ)) :=
      mul_nonneg hmn (mul_nonneg hMb_pos.le (Nat.cast_nonneg _))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      prime_power_Bfn_norm_le (2 * N) (by omega) θ Bpp
        (modelNorm5 (z_chen N - 1) * (M_b * (D_b N : ℝ))) hK_nn hBpp_bnd
  -- Combine A1_only + Surr_A1_lam
  have hcomb : ‖realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖ ≤
      ‖realFourier (hiI N) (A1_only N c) θ‖ + ‖realFourier (hiI N) (Surr_A1_lam N c) θ‖ := by
    have hsub : realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ =
        realFourier (hiI N) (A1_only N c) θ - realFourier (hiI N) (Surr_A1_lam N c) θ := by
      rw [realFourier, realFourier, realFourier, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by push_cast; ring
    rw [hsub]
    exact norm_sub_le _ _
  have hSurr_norm : ‖realFourier (hiI N) (Surr_A1_lam N c) θ‖ ≤
      modelNorm5 (z_chen N - 1) * (2 * Real.log (2 * (N : ℝ)) * ((|R_main N| + C_L + 1) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ))) +
      modelNorm5 (z_chen N - 1) * (M_b * (D_b N : ℝ)) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
        (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) := by
    rw [hSurr_split]
    exact (norm_add_le _ _).trans (add_le_add hSurr_prime_norm hSurr_pp_norm)
  have hlog2_le : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) + 2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using nat_log2_le_real_log (2 * N) (by omega)
  have hCL_le : C_L ≤ 2 * ((bpS_K0 : ℝ) + 4 + 2 * Real.log (2 * (N : ℝ))) + 1 := by
    dsimp [C_L]; linarith
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) := by
    have h1 : (2 : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ^ 2 ≤ 2 * N)
    have hl := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow] at hl
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast at hl
    linarith
  have hMb_le : M_b ≤ ((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1) := by
    dsimp [M_b]
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have hK0_nn : (0 : ℝ) ≤ bpS_K0 := Nat.cast_nonneg _
    have hK0_le : (bpS_K0 : ℝ) ≤ (bpS_K0 : ℝ) * Real.log (2 * (N : ℝ)) :=
      le_mul_of_one_le_right hK0_nn hlog1
    linarith [hRm_le, hCL_le, hK0_le, hlog_nn]
  have hN_le_2N : (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]) (by norm_num)
  have hsqrt_le : (Nat.sqrt (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have : ((Nat.sqrt (2 * N) : ℝ) ^ 2) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sqrt_le' (2 * N)
    calc (Nat.sqrt (2 * N) : ℝ) = ((Nat.sqrt (2 * N) : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
  have htermA :
      modelNorm5 (z_chen N - 1) * (2 * Real.log (2 * (N : ℝ)) * ((C_L + 2) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ))) +
      modelNorm5 (z_chen N - 1) * (2 * Real.log (2 * (N : ℝ)) * ((|R_main N| + C_L + 1) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ))) ≤
        (2 * (N : ℝ)) ^ (1 - 517 / 10000000 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have hge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
    have hpow24 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
      pow_le_pow_right₀ hge1 (by norm_num)
    have hcoeff : 2 * Real.log (2 * (N : ℝ)) * ((C_L + 2) + (|R_main N| + C_L + 1)) ≤
        (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by
      have hsum_c : (C_L + 2) + (|R_main N| + C_L + 1) ≤
          2 * ((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1) := by
        have hK0_nn : (0 : ℝ) ≤ bpS_K0 := Nat.cast_nonneg _
        have hK0_le : (bpS_K0 : ℝ) ≤ (bpS_K0 : ℝ) * Real.log (2 * (N : ℝ)) :=
          le_mul_of_one_le_right hK0_nn hlog1
        linarith [hRm_le, hCL_le, hK0_le, hlog_nn]
      calc 2 * Real.log (2 * (N : ℝ)) * ((C_L + 2) + (|R_main N| + C_L + 1))
          ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) * (2 * ((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1)) :=
            mul_le_mul (by linarith) hsum_c (by positivity) (by positivity)
        _ = 4 * ((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
        _ ≤ 4 * ((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left hpow24 (by positivity)
        _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := hlog_sm
    calc _ = modelNorm5 (z_chen N - 1) * (2 * Real.log (2 * (N : ℝ)) * ((C_L + 2) + (|R_main N| + C_L + 1))) *
            (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) *
            (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := by
          gcongr
      _ = (2 * (N : ℝ)) ^ (1 - 517 / 10000000 : ℝ) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; norm_num
  have htermB :
      modelNorm5 (z_chen N - 1) * (M_b * (D_b N : ℝ)) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
        (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) ≤
        (2 * (N : ℝ)) ^ (1 - 517 / 10000000 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have hge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
    have hpow34 : (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
      pow_le_pow_right₀ hge1 (by norm_num)
    have hcoeff : M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) ≤
        (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
      have hlog_le_p1 : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
      have hge1_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := zero_le_one.trans hge1
      have hmul1 : M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤
          (((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1)) * (2 * (Real.log (2 * (N : ℝ)) + 1)) :=
        mul_le_mul hMb_le (by linarith [hlog2_le]) (Nat.cast_nonneg _)
          (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) hge1_nn)
      have hmul2 : M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) ≤
          (((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1)) *
            (2 * (Real.log (2 * (N : ℝ)) + 1)) * (Real.log (2 * (N : ℝ)) + 1) :=
        mul_le_mul hmul1 hlog_le_p1 hlog_nn
          (mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (by norm_num)) hge1_nn) (mul_nonneg zero_le_two hge1_nn))
      calc M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))
          ≤ (((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1)) *
              (2 * (Real.log (2 * (N : ℝ)) + 1)) * (Real.log (2 * (N : ℝ)) + 1) := hmul2
        _ = 2 * ((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by ring
        _ ≤ 2 * ((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left hpow34 (by positivity)
        _ ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := hlog_pp'
    have hpow_19 : (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) := by exact_mod_cast hDb_ub
    have hcoeff_nn : 0 ≤ M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) :=
      mul_nonneg (mul_nonneg hMb_pos.le (Nat.cast_nonneg _)) hlog_nn
    have hm_12 : modelNorm5 (z_chen N - 1) * (M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))) ≤
        (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) :=
      mul_le_mul hmn_ub hcoeff hcoeff_nn (Real.rpow_nonneg (by positivity) _)
    have hm_123 : modelNorm5 (z_chen N - 1) * (M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))) *
          (D_b N : ℝ) ≤
        (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) :=
      mul_le_mul hm_12 hpow_19 (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
    have hm_1234 : modelNorm5 (z_chen N - 1) * (M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))) *
          (D_b N : ℝ) * (Nat.sqrt (2 * N) : ℝ) ≤
        (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) *
          (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      mul_le_mul hm_123 hsqrt_le (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg (by positivity) _))
    calc modelNorm5 (z_chen N - 1) * (M_b * (D_b N : ℝ)) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
            (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ))
        = modelNorm5 (z_chen N - 1) * (M_b * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))) *
            (D_b N : ℝ) * (Nat.sqrt (2 * N) : ℝ) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) *
            (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := hm_1234
      _ = (2 * (N : ℝ)) ^ (1 / 2 + 19 / 10000 + 1 / 100000 + 2 / 10000000 : ℝ) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
          congr 1; ring
      _ ≤ (2 * (N : ℝ)) ^ (1 - 517 / 10000000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have h2_le_exp : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
    have hlog_ge2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by
      have : (2 : ℝ) ≤ 4 * ((bpS_K0 : ℝ) + 15) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
          one_le_pow₀ (by linarith [Real.log_nonneg h2N1])
        have hK0_nn : (0 : ℝ) ≤ bpS_K0 := Nat.cast_nonneg _
        have h2le : (2 : ℝ) ≤ 4 * ((bpS_K0 : ℝ) + 15) * 1 := by linarith
        exact h2le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      linarith
    calc (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := hlog_ge2
      _ ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  calc ‖realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖
      ≤ ‖realFourier (hiI N) (A1_only N c) θ‖ + ‖realFourier (hiI N) (Surr_A1_lam N c) θ‖ := hcomb
    _ ≤ (2 * (N : ℝ)) ^ (1 - 517 / 10000000 : ℝ) + (2 * (N : ℝ)) ^ (1 - 517 / 10000000 : ℝ) := by
        linarith [hA1_norm, hSurr_norm, htermA, htermB]
    _ = 2 * (2 * (N : ℝ)) ^ (1 - 517 / 10000000 : ℝ) := by ring
    _ ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 517 / 10000000 : ℝ) :=
        mul_le_mul_of_nonneg_right h2_le_exp (by positivity)
    _ = (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; norm_num

lemma Ex_phase_modEq (a : ℤ) (q₀ p r : ℕ) (hq0 : 0 < q₀) (hpr : p ≡ r [MOD q₀]) :
    Ex (((a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) = Ex (((a : ℝ) * (r : ℝ)) / (q₀ : ℝ)) := by
  have hdvd : (q₀ : ℤ) ∣ ((p : ℤ) - (r : ℤ)) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hpr).symm
  rcases hdvd with ⟨k, hk⟩
  have hpr_eq : (p : ℝ) = (r : ℝ) + (q₀ : ℝ) * (k : ℝ) := by
    have hk' : (p : ℤ) = (r : ℤ) + (q₀ : ℤ) * k := by linarith
    exact_mod_cast hk'
  have hq0r : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have heq : ((a : ℝ) / (q₀ : ℝ)) * (p : ℝ) = ((a : ℝ) * (r : ℝ)) / (q₀ : ℝ) + ((a * k : ℤ) : ℝ) := by
    rw [hpr_eq]
    push_cast
    field_simp [hq0r]
  rw [heq, Ex_add, Ex_int, mul_one]

lemma card_Ioc_dvd_add_two (M d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc 0 M).filter (fun p => d ∣ p + 2)).card ≤ (M + 2) / d := by
  let f : ℕ → ℕ := fun p => (p + 2) / d
  have hinj : Set.InjOn f ((Finset.Ioc 0 M).filter (fun p => d ∣ p + 2) : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hd₁ : d ∣ p₁ + 2 := (Finset.mem_filter.mp hp₁).2
    have hd₂ : d ∣ p₂ + 2 := (Finset.mem_filter.mp hp₂).2
    have h1 := Nat.mul_div_cancel' hd₁
    have h2 := Nat.mul_div_cancel' hd₂
    have heq' : (p₁ + 2) / d = (p₂ + 2) / d := heq
    rw [heq'] at h1
    omega
  have himg : ((Finset.Ioc 0 M).filter (fun p => d ∣ p + 2)).image f ⊆ Finset.Icc 1 ((M + 2) / d) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨_, hpM⟩
    have hd_dvd := (Finset.mem_filter.mp hp).2
    refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd
  calc _ = (((Finset.Ioc 0 M).filter (fun p => d ∣ p + 2)).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 ((M + 2) / d)).card := Finset.card_le_card himg
    _ = (M + 2) / d := by simp [Nat.card_Icc]

lemma abs_Bfn_step_le (mn bu bl rl Db Dros C_L_val : ℝ)
    (hmn : 0 ≤ mn) (hbu : |bu| ≤ Db) (hbl : |bl| ≤ C_L_val * Db) (hrl : |rl| ≤ Dros) :
    |-(mn * (bu * rl + bl - bu))| ≤ mn * (Db * Dros + (C_L_val + 1) * Db) := by
  have h1 : |bu * rl| ≤ Db * Dros := by
    rw [abs_mul]; exact mul_le_mul hbu hrl (abs_nonneg _) (le_trans (abs_nonneg _) hbu)
  have hsub_tri : |bu * rl + bl - bu| ≤ |bu * rl + bl| + |bu| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (bu * rl + bl) 0 bu
  have h2 : |bu * rl + bl - bu| ≤ Db * Dros + (C_L_val + 1) * Db := by
    linarith [hsub_tri, abs_add_le (bu * rl) bl, h1, hbl, hbu]
  rw [abs_neg, abs_mul, abs_of_nonneg hmn]
  exact mul_le_mul_of_nonneg_left h2 hmn

lemma modEq_coprime {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) : a.Coprime m := by
  refine Nat.coprime_of_dvd fun q hq hqa hqm => ?_
  have hq1 : q ∣ a % m :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left hqm (a / m))).mp (by simpa only [Nat.div_add_mod] using hqa)
  rw [h] at hq1
  have hqb : q ∣ b := by
    rw [← Nat.div_add_mod b m]; exact dvd_add (dvd_mul_of_dvd_left hqm _) hq1
  exact hq.not_dvd_one (Nat.dvd_trans (Nat.dvd_gcd hqb hqm) (by rw [hb]))

lemma coprime_lcm_right {a b c : ℕ} (hab : a.Coprime b) (hac : a.Coprime c) :
    a.Coprime (b.lcm c) :=
  (hab.mul_right hac).coprime_dvd_right (Nat.lcm_dvd_mul b c)

lemma hdrM0_bound_real (N : ℕ) (hN1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (dr M0 Db q0 : ℝ) (hdr_nn : 0 ≤ dr) (hM0_nn : 0 ≤ M0) (hq0_nn : 0 ≤ q0)
    (hdr : dr ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ))
    (hDb : Db ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ))
    (hQ : q0 ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))
    (hM0 : M0 ≤ 18 * Db * q0)
    (hpow16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) :
    dr * M0 ≤ (2 * (N : ℝ)) ^ 2 := by
  have h36 : (36 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
    have hsq : (16 : ℝ) ^ 2 ≤ ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hpow16 2
    have hr2 : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ 2 ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    linarith
  have hM0_r : M0 ≤ 36 * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) := by
    have h1 := mul_le_mul hDb hQ hq0_nn (Real.rpow_nonneg (by positivity) _)
    have h2 : 18 * (Db * q0) ≤ 18 * (2 * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))) := by
      linarith [h1]
    have h3 : 18 * (2 * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))) =
        36 * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) := by ring
    linarith [hM0, h2, h3]
  have hp1 : dr * M0 ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) *
      (36 * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))) :=
    mul_le_mul hdr hM0_r hM0_nn (Real.rpow_nonneg (by positivity) _)
  have hp2 : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) *
      (36 * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))) ≤
      (2 * (N : ℝ)) ^ (1 / 2 : ℝ) *
      ((2 * (N : ℝ)) ^ (1 / 100 : ℝ) * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h36 (by positivity)) (by positivity)
  have hexp_eq : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) *
      ((2 * (N : ℝ)) ^ (1 / 100 : ℝ) * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))) =
      (2 * (N : ℝ)) ^ (1 / 2 + 1 / 100 + 19 / 10000 + 17 / 10000 : ℝ) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; ring
  have hexp_le : (2 * (N : ℝ)) ^ (1 / 2 + 1 / 100 + 19 / 10000 + 17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  rw [Real.rpow_two] at hexp_le
  exact (hp1.trans hp2).trans (hexp_eq ▸ hexp_le)

lemma grh_bound_mono (M k N : ℕ) (C sum_val : ℝ)
    (hM : 1 ≤ M) (hk : 1 ≤ k) (hk2N : k ≤ 2 * N)
    (hC : 0 ≤ C) (hlogM : Real.log (2 * (M : ℝ) * (2 * (N : ℝ))) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1))
    (hN1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (herr : |sum_val| ≤ C * Real.sqrt (k : ℝ) * Real.log (2 * (M : ℝ) * (k : ℝ)) ^ 2) :
    |sum_val| ≤ 9 * C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 2 * (M : ℝ) * (k : ℝ) := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have h2Nk : 2 * (M : ℝ) * (k : ℝ) ≤ 2 * (M : ℝ) * (2 * (N : ℝ)) := by
    have hkr : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N
    exact mul_le_mul_of_nonneg_left hkr (by positivity)
  have hsk : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hk2N)
  have hlk : Real.log (2 * (M : ℝ) * (k : ℝ)) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) :=
    (Real.log_le_log (by linarith) h2Nk).trans hlogM
  have hlk0 : 0 ≤ Real.log (2 * (M : ℝ) * (k : ℝ)) := Real.log_nonneg h1
  have hsq : Real.log (2 * (M : ℝ) * (k : ℝ)) ^ 2 ≤ 9 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    calc Real.log (2 * (M : ℝ) * (k : ℝ)) ^ 2 ≤ (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 := pow_le_pow_left₀ hlk0 hlk 2
      _ = 9 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
  have hmul := mul_le_mul hsk hsq (sq_nonneg _) (Real.sqrt_nonneg _)
  have hmulC := mul_le_mul_of_nonneg_left hmul hC
  rw [← mul_assoc] at hmulC
  exact herr.trans (hmulC.trans_eq (by ring))

lemma grh_prefix_combine (a1 a0 b1 b0 phi B : ℝ)
    (hphi : 1 ≤ phi) (hB : 0 ≤ B)
    (ha1 : |a1| ≤ B) (ha0 : |a0| ≤ B) (hb1 : |b1| ≤ B) (hb0 : |b0| ≤ B) :
    |(a1 - a0) - (1 / phi) * (b1 - b0)| ≤ 4 * B := by
  have htri1 : |a1 - a0| ≤ 2 * B := (abs_sub a1 a0).trans (by linarith)
  have htri0 : |b1 - b0| ≤ 2 * B := (abs_sub b1 b0).trans (by linarith)
  have hphi_pos : 0 < phi := by linarith
  have hinv : |1 / phi| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.mpr hphi_pos)]
    exact div_le_one_of_le₀ hphi hphi_pos.le
  have hmul : |(1 / phi) * (b1 - b0)| ≤ 2 * B := by
    rw [abs_mul]
    exact (mul_le_mul hinv htri0 (abs_nonneg _) zero_le_one).trans (by linarith)
  exact (abs_sub (a1 - a0) ((1 / phi) * (b1 - b0))).trans (by linarith)

lemma prime_dvd_18_le_three {q : ℕ} (hq : Nat.Prime q) (hd : q ∣ 18) : q ≤ 3 := by
  have h : q ∣ 2 * (3 * 3) := hd
  rcases hq.dvd_mul.mp h with h2 | h9
  · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2; omega
  · rcases hq.dvd_mul.mp h9 with h3 | h3
    · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3; omega
    · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3; omega

set_option maxHeartbeats 1600000 in
lemma stage1_major_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ChenBridge.IsMajorArc N θ →
        ‖realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖ ≤
          (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  have hlog_ev := log_le_rpow_ev (4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15)) 5 (1 / 1000000 : ℝ) (by norm_num)
  have hpow_2 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 16
  have hpow_4 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  filter_upwards [B_U_eq_Bset exps, B_L_eq_Bset exps, Y_mid_ge_five_and_le_z, hiI_bounds_ev,
      hiI_subset_winI, D_ros_bounds_ev, Db_bounds_ev, card_bpS_ι_le, R_main_abs_le,
      rosser_div_totient_ge, modelNorm5_tight_eventually, hlog_ev, hpow_2, hpow_4,
      eventually_ge_atTop 100] with
      N hBU_N hBL_N ⟨hY5, hYz, hz16⟩ ⟨hLcut, hNcut2N, hNcut10⟩ hhiI ⟨hDpos, _, hD_ub, hD_sqrt⟩
      ⟨hDb_pos, hDb_ub⟩ hcard_ι hRm_le htot_ev hnorm5 hlog5 hpow16 hpow4 hN100
  intro c hcR18 θ hmaj
  rcases hmaj with ⟨q₀, a, hq0_pos, hq0_le, ha_cop, hθ_dist⟩
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hmn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  have hmn_ub : modelNorm5 (z_chen N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := hnorm5.2.2.2
  have hQ_ub : (q₀ : ℝ) ≤ 2 * (N : ℝ) ^ (17 / 10000 : ℝ) := by
    have hq0r : (q₀ : ℝ) ≤ (ChenBridge.Q_arc N : ℝ) := by exact_mod_cast hq0_le
    rw [ChenBridge.Q_arc] at hq0r
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) (17 / 10000 : ℝ))
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (17 / 10000 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    linarith
  have hQ_ub2N : (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
    hQ_ub.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num)) (by norm_num))
  have hQw_ub2N : (ChenBridge.Q_width N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
    rw [ChenBridge.Q_width]
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) (17 / 10000 : ℝ))
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (17 / 10000 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hleN := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by norm_num : (0 : ℝ) ≤ 17 / 10000)
    linarith
  have hY_ge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := by rw [Y_mid]; exact Nat.le_ceil _
  let C_L : ℝ := 2 * (Fintype.card (bpS N).ι : ℝ) + 1
  have hCL_le : C_L ≤ 2 * ((bpS_K0 : ℝ) + 4 + 2 * Real.log (2 * (N : ℝ))) + 1 := by dsimp [C_L]; linarith
  have hw_U_bnd : ∀ d ∈ B_set N, |w_U N d| ≤ 1 := fun d _ => by
    rw [w_U]; exact abs_brunWeights_le_one _ (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj _ d
  let diff_lam : ℕ → ℝ := fun p =>
    if p ∈ hiI N ∧ p ≡ c [MOD 18] then
      modelNorm5 (z_chen N - 1) * ArithmeticFunction.vonMangoldt p * B_U N (p + 2) * (R_L_sum N (p + 2) - R_main N)
    else 0
  -- Split 1: A1_only - Surr_A1_lam - diff_lam only supported on non-primes
  have hsplit_pp : realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ =
      realFourier (hiI N) diff_lam θ +
      ∑ p ∈ Finset.Ioc 0 (2 * N),
        if ¬Nat.Prime p then
          ((ArithmeticFunction.vonMangoldt p *
            (if p ∈ hiI N ∧ p ≡ c [MOD 18] then
              -(modelNorm5 (z_chen N - 1) * (B_U N (p + 2) * R_L_sum N (p + 2) + B_L N (p + 2) - B_U N (p + 2)))
            else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
        else 0 := by
    rw [realFourier, realFourier]
    have hhiI_eq : hiI N = Finset.Ioc (N_cut N) (2 * N) := rfl
    have hsub : hiI N ⊆ Finset.Ioc 0 (2 * N) := by rw [hhiI_eq]; exact Finset.Ioc_subset_Ioc_left (Nat.zero_le _)
    have hpp_eq : (∑ p ∈ Finset.Ioc 0 (2 * N),
        if ¬Nat.Prime p then
          ((ArithmeticFunction.vonMangoldt p *
            (if p ∈ hiI N ∧ p ≡ c [MOD 18] then
              -(modelNorm5 (z_chen N - 1) * (B_U N (p + 2) * R_L_sum N (p + 2) + B_L N (p + 2) - B_U N (p + 2)))
            else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
        else 0) =
        ∑ p ∈ hiI N,
          if ¬Nat.Prime p then
            ((-(Surr_A1_lam N c p + diff_lam p) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0 := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun p hp => ?_
        by_cases hnp : ¬Nat.Prime p <;> by_cases h18 : p ≡ c [MOD 18]
        · rw [if_pos hnp, if_pos ⟨hp, h18⟩, if_pos hnp]
          dsimp [Surr_A1_lam, diff_lam]; rw [if_pos ⟨hp, h18⟩, if_pos ⟨hp, h18⟩]; push_cast; ring
        · rw [if_pos hnp, if_neg (fun h => h18 h.2), if_pos hnp]
          dsimp [Surr_A1_lam, diff_lam]; rw [if_neg (fun h => h18 h.2), if_neg (fun h => h18 h.2)]; simp
        · rw [if_neg hnp, if_neg hnp]
        · rw [if_neg hnp, if_neg hnp]
      · intro p _ hpni
        have hpni' : ¬(p ∈ hiI N ∧ p ≡ c [MOD 18]) := fun h => hpni h.1
        by_cases hnp : ¬Nat.Prime p
        · rw [if_pos hnp, if_neg hpni', mul_zero, Complex.ofReal_zero, zero_mul]
        · rw [if_neg hnp]
    rw [hpp_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hpr : Nat.Prime p
    · rw [if_neg (not_not.mpr hpr), add_zero]
      dsimp [A1_only, Surr_A1_lam, diff_lam]
      by_cases h18 : p ≡ c [MOD 18]
      · rw [if_pos ⟨hp, h18, hpr⟩, if_pos ⟨hp, h18⟩, if_pos ⟨hp, h18⟩,
          ArithmeticFunction.vonMangoldt_apply_prime hpr]
        push_cast; ring
      · rw [if_neg (fun h => h18 h.2.1), if_neg (fun h => h18 h.2), if_neg (fun h => h18 h.2)]; simp
    · rw [if_pos hpr]
      dsimp [A1_only, Surr_A1_lam, diff_lam]
      rw [if_neg (fun h => hpr h.2.2)]
      push_cast; ring
  -- Helper bound on |R_L_sum N q| ≤ D_ros N
  have hRL_ub : ∀ q : ℕ, |R_L_sum N q| ≤ (D_ros N : ℝ) := by
    intro q
    rw [R_L_rosser_eq N q hY5 (by omega)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let S_act := (((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime).powerset).filter
      (fun s => s.prod id < D_ros N)
    have hpt : ∀ s ∈ ((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime).powerset,
        |(let ps := s.sort (fun x1 x2 => x1 ≥ x2)
          if s.prod id < D_ros N ∧ ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N then
            (if Even s.card then (1 : ℝ) else -1) * (if s.prod id ∣ q then 1 else 0)
          else 0)| ≤ if s ∈ S_act then 1 else 0 := by
      intro s hs
      dsimp
      by_cases hc : s.prod id < D_ros N ∧ ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length,
          i.bodd = true → ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod * (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < D_ros N
      · rw [if_pos hc, if_pos (Finset.mem_filter.mpr ⟨hs, hc.1⟩), abs_mul]
        have h1 : |(if Even s.card then (1 : ℝ) else -1)| ≤ 1 := by by_cases h : Even s.card <;> simp [h]
        have h2 : |(if (∏ x ∈ s, x) ∣ q then (1 : ℝ) else 0)| ≤ 1 := by
          by_cases h : (∏ x ∈ s, x) ∣ q <;> simp [h]
        exact le_trans (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (by norm_num)
      · rw [if_neg hc, abs_zero]
        by_cases hS : s ∈ S_act
        · rw [if_pos hS]; norm_num
        · rw [if_neg hS]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfil_sub : (((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime).powerset).filter (fun s => s ∈ S_act) = S_act := by
      ext s
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfil_sub]
    have hinj := powerset_prod_injOn ((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have himg : S_act.image (fun s => s.prod id) ⊆ Finset.Icc 1 (D_ros N) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
      have hs1 := (Finset.mem_filter.mp hs).1
      have hs2 := (Finset.mem_filter.mp hs).2
      have hpos : 0 < s.prod id := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hs1 hp)).2.ne_zero)
      exact Finset.mem_Icc.mpr ⟨hpos, hs2.le⟩
    have hcard_S : S_act.card ≤ D_ros N := by
      rw [← Finset.card_image_of_injOn (hinj.mono (fun s hs => (Finset.mem_filter.mp hs).1))]
      exact (Finset.card_le_card himg).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast hcard_S
  -- Bound T_pp1 via prime_power_Bfn_norm_le
  let M_pp1 : ℝ := modelNorm5 (z_chen N - 1) * ((D_b N : ℝ) * (D_ros N : ℝ) + (C_L + 1) * (D_b N : ℝ))
  have hTpp1_norm :
      ‖∑ p ∈ Finset.Ioc 0 (2 * N),
          if ¬Nat.Prime p then
            ((ArithmeticFunction.vonMangoldt p *
              (if p ∈ hiI N ∧ p ≡ c [MOD 18] then
                -(modelNorm5 (z_chen N - 1) * (B_U N (p + 2) * R_L_sum N (p + 2) + B_L N (p + 2) - B_U N (p + 2)))
              else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0‖ ≤
        M_pp1 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) := by
    let Bfn : ℕ → ℝ := fun p =>
      if p ∈ hiI N ∧ p ≡ c [MOD 18] then
        -(modelNorm5 (z_chen N - 1) * (B_U N (p + 2) * R_L_sum N (p + 2) + B_L N (p + 2) - B_U N (p + 2)))
      else 0
    have hMpp1_nn : 0 ≤ M_pp1 := by
      have hcL_nn : (0 : ℝ) ≤ C_L := by dsimp [C_L]; positivity
      exact mul_nonneg hmn (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (by linarith) (Nat.cast_nonneg _)))
    have hB_bnd : ∀ p ∈ Finset.Ioc 0 (2 * N), |Bfn p| ≤ M_pp1 := by
      intro p _
      dsimp [Bfn]
      by_cases hcond : p ∈ hiI N ∧ p ≡ c [MOD 18]
      · rw [if_pos hcond]
        have hppos : 0 < p + 2 := by omega
        exact abs_Bfn_step_le _ _ _ _ (D_b N : ℝ) (D_ros N : ℝ) C_L hmn
          (abs_B_U_le N (p + 2) (hBU_N hppos) hY5)
          (abs_B_L_le N (p + 2) (hBL_N hppos))
          (hRL_ub (p + 2))
      · rw [if_neg hcond, abs_zero]; exact hMpp1_nn
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      prime_power_Bfn_norm_le (2 * N) (by omega) θ Bfn M_pp1 hMpp1_nn hB_bnd
  -- Split diff_lam over gcd p q₀ > 1 vs gcd p q₀ = 1
  have hdiff_split : realFourier (hiI N) diff_lam θ =
      (∑ p ∈ (hiI N).filter (fun p => 1 < Nat.gcd p q₀), (diff_lam p : ℂ) * Ex (θ * (p : ℝ))) +
      (∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1), (diff_lam p : ℂ) * Ex (θ * (p : ℝ))) := by
    rw [realFourier, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : Nat.gcd p q₀ = 1
    · have hgt : ¬(1 < Nat.gcd p q₀) := by omega
      rw [if_neg hgt, if_pos h1, zero_add]
    · have h0 : Nat.gcd p q₀ ≠ 0 := (Nat.gcd_pos_of_pos_right p hq0_pos).ne'
      have hgt : 1 < Nat.gcd p q₀ := by omega
      rw [if_pos hgt, if_neg h1, add_zero]
  -- Bound gcd p q₀ > 1 part
  have hgcd_p_norm :
      ‖∑ p ∈ (hiI N).filter (fun p => 1 < Nat.gcd p q₀), (diff_lam p : ℂ) * Ex (θ * (p : ℝ))‖ ≤
        modelNorm5 (z_chen N - 1) * (D_b N : ℝ) * ((D_ros N : ℝ) + |R_main N|) *
          ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) := by
    let Pq_pp := (q₀.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 (2 * N))).image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)
    have hfilt : ((hiI N).filter (fun p => 1 < Nat.gcd p q₀ ∧ diff_lam p ≠ 0)) ⊆ Pq_pp := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hgt, hdnz⟩
      have hvnz : ArithmeticFunction.vonMangoldt p ≠ 0 := by
        intro hv0; apply hdnz; dsimp [diff_lam]; split_ifs <;> simp [hv0]
      have hpp : IsPrimePow p := by
        by_contra hnot; exact hvnz (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      rw [isPrimePow_def] at hpp
      rcases hpp with ⟨qp, k, hqp, hk, rfl⟩
      have hqp_pr : Nat.Prime qp := hqp.nat_prime
      have hp2N : qp ^ k ≤ 2 * N := (Finset.mem_Ioc.mp (hhiI hpI)).2
      have hqp_dvd_q0 : qp ∣ q₀ := by
        have hgdvd : Nat.gcd (qp ^ k) q₀ ∣ qp ^ k := Nat.gcd_dvd_left _ _
        obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (qp ^ k) q₀ ≠ 1)
        have hr_qp : r = qp := (Nat.prime_dvd_prime_iff_eq hr_pr hqp_pr).mp (hr_pr.dvd_of_dvd_pow (hr_dvd.trans hgdvd))
        subst hr_qp
        exact hr_dvd.trans (Nat.gcd_dvd_right _ _)
      have hk_log : k ≤ Nat.log 2 (2 * N) :=
        Nat.le_log_of_pow_le (by omega) (le_trans (Nat.pow_le_pow_left hqp_pr.two_le k) hp2N)
      exact Finset.mem_image.mpr ⟨(qp, k), Finset.mem_product.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hqp_pr, hqp_dvd_q0, (by omega : q₀ ≠ 0)⟩, Finset.mem_Icc.mpr ⟨hk, hk_log⟩⟩, rfl⟩
    have hq_pf_card : q₀.primeFactors.card ≤ Nat.log 2 (2 * N) + 1 := by
      have hpow2 : 2 ^ q₀.primeFactors.card ≤ q₀ := by
        calc 2 ^ q₀.primeFactors.card = ∏ _p ∈ q₀.primeFactors, 2 := by simp [Finset.prod_const]
          _ ≤ ∏ p ∈ q₀.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ q₀ := Nat.prod_primeFactors_dvd q₀ |> Nat.le_of_dvd hq0_pos
      have hle2N : q₀ ≤ 2 * N := by
        have h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) :=
          hpow16.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
        have h2le : (2 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) ≤ 2 * (N : ℝ) := by
          calc (2 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)
              ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (2 * (N : ℝ)) ^ (1 / 100000 + 17 / 10000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
            _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            _ = 2 * (N : ℝ) := Real.rpow_one _
        exact_mod_cast hQ_ub2N.trans h2le
      have : q₀.primeFactors.card ≤ Nat.log 2 (2 * N) :=
        Nat.le_log_of_pow_le (by omega) (hpow2.trans hle2N)
      omega
    have hcard : ((hiI N).filter (fun p => 1 < Nat.gcd p q₀ ∧ diff_lam p ≠ 0)).card ≤ (Nat.log 2 (2 * N) + 1) ^ 2 := by
      calc _ ≤ Pq_pp.card := Finset.card_le_card hfilt
        _ ≤ (q₀.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 (2 * N))).card := Finset.card_image_le
        _ = q₀.primeFactors.card * (Finset.Icc 1 (Nat.log 2 (2 * N))).card := Finset.card_product _ _
        _ ≤ (Nat.log 2 (2 * N) + 1) * (Nat.log 2 (2 * N) + 1) := by
            rw [Nat.card_Icc]; exact Nat.mul_le_mul hq_pf_card (by omega)
        _ = (Nat.log 2 (2 * N) + 1) ^ 2 := by ring
    have hsum_eq : (∑ p ∈ (hiI N).filter (fun p => 1 < Nat.gcd p q₀), (diff_lam p : ℂ) * Ex (θ * (p : ℝ))) =
        ∑ p ∈ (hiI N).filter (fun p => 1 < Nat.gcd p q₀ ∧ diff_lam p ≠ 0), (diff_lam p : ℂ) * Ex (θ * (p : ℝ)) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp_all
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ p ∈ (hiI N).filter (fun p => 1 < Nat.gcd p q₀ ∧ diff_lam p ≠ 0),
        ‖(diff_lam p : ℂ) * Ex (θ * (p : ℝ))‖ ≤
          modelNorm5 (z_chen N - 1) * (D_b N : ℝ) * ((D_ros N : ℝ) + |R_main N|) * Real.log (2 * (N : ℝ)) := by
      intro p hp
      have hpI := (Finset.mem_filter.mp hp).1
      have hp_ioc := Finset.mem_Ioc.mp (hhiI hpI)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]
      dsimp [diff_lam]
      split_ifs
      · have hppos : 0 < p + 2 := by omega
        have hbu := abs_B_U_le N (p + 2) (hBU_N hppos) hY5
        have hrl := hRL_ub (p + 2)
        have hvm : ArithmeticFunction.vonMangoldt p ≤ Real.log (2 * (N : ℝ)) :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp_ioc.2))
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hmn, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hdiff_tri := abs_sub_le (R_L_sum N (p + 2)) 0 (R_main N)
        simp only [sub_zero, zero_sub, abs_neg] at hdiff_tri
        have hdiff_r : |R_L_sum N (p + 2) - R_main N| ≤ (D_ros N : ℝ) + |R_main N| := by linarith
        have hm1 : modelNorm5 (z_chen N - 1) * ArithmeticFunction.vonMangoldt p ≤
            modelNorm5 (z_chen N - 1) * Real.log (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hvm hmn
        have hm2 : modelNorm5 (z_chen N - 1) * ArithmeticFunction.vonMangoldt p * |B_U N (p + 2)| ≤
            modelNorm5 (z_chen N - 1) * Real.log (2 * (N : ℝ)) * (D_b N : ℝ) :=
          mul_le_mul hm1 hbu (abs_nonneg _) (mul_nonneg hmn (Real.log_nonneg h2N1))
        have hm3 : modelNorm5 (z_chen N - 1) * ArithmeticFunction.vonMangoldt p * |B_U N (p + 2)| *
              |R_L_sum N (p + 2) - R_main N| ≤
            modelNorm5 (z_chen N - 1) * Real.log (2 * (N : ℝ)) * (D_b N : ℝ) * ((D_ros N : ℝ) + |R_main N|) :=
          mul_le_mul hm2 hdiff_r (abs_nonneg _) (mul_nonneg (mul_nonneg hmn (Real.log_nonneg h2N1)) (Nat.cast_nonneg _))
        exact hm3.trans_eq (by ring)
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hmn (Nat.cast_nonneg _)) (add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
          (Real.log_nonneg h2N1)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcr : (((hiI N).filter (fun p => 1 < Nat.gcd p q₀ ∧ diff_lam p ≠ 0)).card : ℝ) ≤
        ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcard
    have hnn : 0 ≤ modelNorm5 (z_chen N - 1) * (D_b N : ℝ) * ((D_ros N : ℝ) + |R_main N|) * Real.log (2 * (N : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hmn (Nat.cast_nonneg _)) (by positivity)) (Real.log_nonneg h2N1)
    calc _ ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_right hcr hnn
      _ = _ := by ring
  -- Expand B_U, R_L_sum, R_main on gcd p q₀ = 1 part
  let P_prime_set := (Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime
  let R_set := P_prime_set.powerset.filter (fun s =>
    s.prod id < D_ros N ∧
    let ps := s.sort (fun x1 x2 => x1 ≥ x2)
    ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N)
  let sign_s : Finset ℕ → ℝ := fun s => if Even s.card then 1 else -1
  have hR_main_eq : R_main N = ∑ s ∈ R_set, sign_s s / ((s.prod id).totient : ℝ) := by
    rw [R_main, BoundingSieve.mainSum]
    change ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)).divisors,
      MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight
        (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)) (D_ros N) d * ChenBridge.totientNu d = _
    rw [divisors_prodPrimesIco_eq_image, Finset.sum_image (powerset_prod_injOn _ (fun p hp => (Finset.mem_filter.mp hp).2))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_sub := Finset.mem_powerset.mp hs
    have hP : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2
    have hne : s.prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero
    have hpf : (s.prod id).primeFactors = s := by
      ext p; rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hd, _⟩; rcases hdvd_finset_prod_prime hp hd with ⟨r, hrs, hpr⟩
        rwa [(Nat.prime_dvd_prime_iff_eq hp (hP r hrs)).mp hpr]
      · intro hp; exact ⟨hP p hp, Finset.dvd_prod_of_mem id hp, hne⟩
    have hmem_div : s.prod id ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)).divisors := by
      rw [divisors_prodPrimesIco_eq_image, Finset.mem_image]; exact ⟨s, hs, rfl⟩
    have hnu : ChenBridge.totientNu (s.prod id) = 1 / ((s.prod id).totient : ℝ) := by
      change (if s.prod id = 0 then (0 : ℝ) else 1 / ((s.prod id).totient : ℝ)) = _
      rw [if_neg hne]
    rw [MathlibNt.SieveTheory.LinearSieve.lowerRosserWeight, hnu]
    have hcond_eq : (s.prod id ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)).divisors ∧
        s.prod id < D_ros N ∧ MathlibNt.SieveTheory.LinearSieve.LowerRosserAdmissible (D_ros N) (s.prod id)) ↔
        (s.prod id < D_ros N ∧ let ps := s.sort (fun x1 x2 => x1 ≥ x2)
          ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N) := by
      simp only [hmem_div, true_and, MathlibNt.SieveTheory.LinearSieve.LowerRosserAdmissible, hpf,
        MathlibNt.SieveTheory.LinearSieve.lowerRosserAdmissibleSet_iff_sorted_prefix_cube_lt]
      constructor
      · rintro ⟨hlt, hadm⟩; refine ⟨hlt, fun i hi hb => ?_⟩
        have hne_even : ¬Even i := (bodd_true_iff_not_even i).mp hb
        have hsub := hadm i hi hne_even
        have htake : (s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1) =
            (s.sort (fun x1 x2 => x1 ≥ x2)).take i ++ [(s.sort (fun x1 x2 => x1 ≥ x2))[i]] :=
          List.take_succ_eq_append_getElem hi
        rw [htake, List.prod_append, List.prod_singleton, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi]; dsimp only [Option.getD_some]
        simpa only [pow_succ', mul_assoc] using hsub
      · rintro ⟨hlt, hstep⟩; refine ⟨hlt, fun i hi hne_even => ?_⟩
        have hb : i.bodd = true := (bodd_true_iff_not_even i).mpr hne_even
        have hsub := hstep i hi hb
        have htake : (s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1) =
            (s.sort (fun x1 x2 => x1 ≥ x2)).take i ++ [(s.sort (fun x1 x2 => x1 ≥ x2))[i]] :=
          List.take_succ_eq_append_getElem hi
        rw [htake, List.prod_append, List.prod_singleton, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi] at hsub; dsimp only [Option.getD_some] at hsub
        simpa only [pow_succ', mul_assoc] using hsub
    by_cases h1 : (s.prod id ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)).divisors ∧
        s.prod id < D_ros N ∧ MathlibNt.SieveTheory.LinearSieve.LowerRosserAdmissible (D_ros N) (s.prod id))
    · have h2 := hcond_eq.mp h1
      rw [if_pos h1, if_pos h2, hpf]; dsimp [sign_s]; ring
    · have h2 : ¬(s.prod id < D_ros N ∧ let ps := s.sort (fun x1 x2 => x1 ≥ x2)
          ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N) :=
        fun hc => h1 (hcond_eq.mpr hc)
      rw [if_neg h1, if_neg h2]; simp
  have hgcd_one_eq :
      (∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1), (diff_lam p : ℂ) * Ex (θ * (p : ℝ))) =
      ((modelNorm5 (z_chen N - 1) : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ s ∈ R_set, ((sign_s s : ℝ) : ℂ) *
            ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
              if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                ((ArithmeticFunction.vonMangoldt p *
                  ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                  Ex (θ * (p : ℝ))
              else 0 := by
    have hswap1 :
        (∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1), (diff_lam p : ℂ) * Ex (θ * (p : ℝ))) =
        ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
          ((modelNorm5 (z_chen N - 1) : ℝ) : ℂ) *
            ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
              ∑ s ∈ R_set, ((sign_s s : ℝ) : ℂ) *
                if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                  ((ArithmeticFunction.vonMangoldt p *
                    ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                    Ex (θ * (p : ℝ))
                else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpI := (Finset.mem_filter.mp hp).1
      dsimp [diff_lam]
      by_cases h18 : p ≡ c [MOD 18]
      · rw [if_pos ⟨hpI, h18⟩, hBU_N (by omega : 0 < p + 2), R_L_rosser_eq N (p + 2) hY5 (by omega), hR_main_eq]
        rw [Finset.mul_sum]
        have hr_diff :
            (∑ s ∈ P_prime_set.powerset,
              let ps := s.sort fun x1 x2 => x1 ≥ x2
              if s.prod id < D_ros N ∧ ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N then
                (if Even s.card then (1 : ℝ) else -1) * (if s.prod id ∣ p + 2 then 1 else 0)
              else 0) -
            (∑ s ∈ R_set, sign_s s / ((s.prod id).totient : ℝ)) =
            ∑ s ∈ R_set, sign_s s * ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) := by
          have h1 : (∑ s ∈ P_prime_set.powerset,
              let ps := s.sort fun x1 x2 => x1 ≥ x2
              if s.prod id < D_ros N ∧ ∀ i < ps.length, i.bodd = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros N then
                (if Even s.card then (1 : ℝ) else -1) * (if s.prod id ∣ p + 2 then 1 else 0)
              else 0) =
              ∑ s ∈ R_set, sign_s s * (if s.prod id ∣ p + 2 then 1 else 0) := by
            rw [Finset.sum_filter]
          rw [h1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hr_diff]
        push_cast
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d_b _ => ?_
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hdb : d_b ∣ p + 2
        · simp only [hdb, h18, and_self, ↓reduceIte]; ring
        · simp only [hdb, and_false, ↓reduceIte, mul_zero, zero_mul, Complex.ofReal_zero]
      · rw [if_neg (fun h => h18 h.2)]
        simp only [if_neg (fun h : p ≡ c [MOD 18] ∧ _ => h18 h.1), mul_zero, Finset.sum_const_zero, zero_mul,
          Complex.ofReal_zero]
    rw [hswap1, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun d_b _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    rw [← Finset.mul_sum]
  -- Now bound `‖∑ d_b, w_U d_b * ∑ s, sign_s s * (...)‖` split into `1 < gcd (s.prod id) q₀` vs `gcd = 1`
  have hS_split :
      ‖∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ s ∈ R_set, ((sign_s s : ℝ) : ℂ) *
            ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
              if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                ((ArithmeticFunction.vonMangoldt p *
                  ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                  Ex (θ * (p : ℝ))
              else 0‖ ≤
        ‖∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
            ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀), ((sign_s s : ℝ) : ℂ) *
              ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
                if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                  ((ArithmeticFunction.vonMangoldt p *
                    ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                    Ex (θ * (p : ℝ))
                else 0‖ +
        ‖∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
            ∑ s ∈ R_set.filter (fun s => Nat.gcd (s.prod id) q₀ = 1), ((sign_s s : ℝ) : ℂ) *
              ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
                if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                  ((ArithmeticFunction.vonMangoldt p *
                    ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                    Ex (θ * (p : ℝ))
                else 0‖ := by
    have hS_eq :
        (∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
            ∑ s ∈ R_set, ((sign_s s : ℝ) : ℂ) *
              ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
                if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                  ((ArithmeticFunction.vonMangoldt p *
                    ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                    Ex (θ * (p : ℝ))
                else 0) =
          (∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
              ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀), ((sign_s s : ℝ) : ℂ) *
                ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
                  if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                    ((ArithmeticFunction.vonMangoldt p *
                      ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                      Ex (θ * (p : ℝ))
                  else 0) +
          (∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
              ∑ s ∈ R_set.filter (fun s => Nat.gcd (s.prod id) q₀ = 1), ((sign_s s : ℝ) : ℂ) *
                ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
                  if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                    ((ArithmeticFunction.vonMangoldt p *
                      ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                      Ex (θ * (p : ℝ))
                  else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d_b _ => ?_
      rw [← mul_add, Finset.sum_filter (s := R_set), Finset.sum_filter (s := R_set), ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun s hs => ?_)
      have hs_pos : 0 < s.prod id := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hp)).2.ne_zero)
      by_cases h1 : Nat.gcd (s.prod id) q₀ = 1
      · have hgt : ¬(1 < Nat.gcd (s.prod id) q₀) := by omega
        rw [if_neg hgt, if_pos h1, zero_add]
      · have h0 : Nat.gcd (s.prod id) q₀ ≠ 0 := (Nat.gcd_pos_of_pos_left q₀ hs_pos).ne'
        rw [if_pos (by omega : 1 < Nat.gcd (s.prod id) q₀), if_neg h1, add_zero]
    rw [hS_eq]
    exact norm_add_le _ _
  -- Helper: R_set elements property
  have hR_mem_props : ∀ s ∈ R_set,
      (∀ p ∈ s, Nat.Prime p ∧ Y_mid N ≤ p ∧ p < z_chen N) ∧
      0 < s.prod id ∧ s.prod id < D_ros N ∧
      s.prod id ∣ ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N) := by
    intro s hs
    have hs_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hlt := (Finset.mem_filter.mp hs).2.1
    have hP : ∀ p ∈ s, Nat.Prime p ∧ Y_mid N ≤ p ∧ p < z_chen N := fun p hp => by
      have hm := Finset.mem_filter.mp (hs_sub hp)
      have hi := Finset.mem_Ico.mp hm.1
      exact ⟨hm.2, (le_max_right 5 (Y_mid N)).trans hi.1, hi.2⟩
    have hpos : 0 < s.prod id := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero)
    have hdvd : s.prod id ∣ ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N) := by
      rw [ChenBridge.prodPrimesIco]; exact Finset.prod_dvd_prod_of_subset _ _ id hs_sub
    exact ⟨hP, hpos, hlt, hdvd⟩
  -- Bound 1 < gcd(s.prod id, q₀) term
  have hgcd_r_norm :
      ‖∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀), ((sign_s s : ℝ) : ℂ) *
            ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
              if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                ((ArithmeticFunction.vonMangoldt p *
                  ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                  Ex (θ * (p : ℝ))
              else 0‖ ≤
        9 * (3 : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 *
          ((N : ℝ) / (Y_mid N : ℝ)) := by
    have htri :
        ‖∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
            ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀), ((sign_s s : ℝ) : ℂ) *
              ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
                if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                  ((ArithmeticFunction.vonMangoldt p *
                    ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                    Ex (θ * (p : ℝ))
                else 0‖ ≤
          ∑ d_b ∈ B_set N, ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀),
            Real.log (2 * (N : ℝ)) *
              (((((Finset.Ioc 0 (2 * N)).filter (fun p => d_b * s.prod id ∣ p + 2)).card : ℝ)) +
                (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b ∣ p + 2)).card : ℝ) / ((s.prod id).totient : ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_b hdb => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |w_U N d_b| * ‖_‖ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right (hw_U_bnd d_b hdb) (norm_nonneg _)
        _ = ‖_‖ := one_mul _
        _ ≤ ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀), _ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show |sign_s s| = 1 by dsimp [sign_s]; split_ifs <;> norm_num, one_mul]
          refine (norm_sum_le _ _).trans ?_
          have hpt : ∀ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
              ‖if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                  ((ArithmeticFunction.vonMangoldt p *
                    ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                    Ex (θ * (p : ℝ))
                else 0‖ ≤
                Real.log (2 * (N : ℝ)) *
                  ((if d_b * s.prod id ∣ p + 2 then (1 : ℝ) else 0) +
                    (if d_b ∣ p + 2 then (1 : ℝ) / ((s.prod id).totient : ℝ) else 0)) := by
            intro p hp
            have hpI := (Finset.mem_filter.mp hp).1
            have hp_ioc := Finset.mem_Ioc.mp (hhiI hpI)
            have hvm : ArithmeticFunction.vonMangoldt p ≤ Real.log (2 * (N : ℝ)) :=
              ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp_ioc.2))
            by_cases hc1 : p ≡ c [MOD 18] ∧ d_b ∣ p + 2
            · rw [if_pos hc1, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one, abs_mul,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              by_cases hdb_r : s.prod id ∣ p + 2
              · have hdb_r' : d_b * s.prod id ∣ p + 2 :=
                  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by
                    refine Nat.coprime_of_dvd fun q hq hqd hqs => ?_
                    have hm := (Finset.mem_filter.mp hdb).2
                    have hdpos : 0 < d_b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdb).1).1
                    have hq1 := (mem_primeFactors_prodPrimesIco.mp
                      (Nat.primeFactors_mono hm (prodPrimesIco_ne_zero _ _)
                        (Nat.mem_primeFactors.mpr ⟨hq, hqd, hdpos.ne'⟩))).2.2
                    rcases hdvd_finset_prod_prime hq hqs with ⟨r, hrs, hqr⟩
                    have hq2 := ((hR_mem_props s (Finset.mem_filter.mp hs).1).1 r hrs).2.1
                    have hrp := ((hR_mem_props s (Finset.mem_filter.mp hs).1).1 r hrs).1
                    rw [(Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr] at hq1
                    have hmax : max 5 (Y_mid N) = Y_mid N := max_eq_right hY5
                    omega) hc1.2 hdb_r
                rw [if_pos hdb_r, if_pos hdb_r', if_pos hc1.2]
                have hdiff : |(1 : ℝ) - 1 / ((s.prod id).totient : ℝ)| ≤ 1 + 1 / ((s.prod id).totient : ℝ) := by
                  refine (abs_sub (1 : ℝ) (1 / ((s.prod id).totient : ℝ))).trans (by
                    rw [abs_one, abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))])
                exact mul_le_mul hvm hdiff (abs_nonneg _) (Real.log_nonneg h2N1)
              · have hn : ¬(d_b * s.prod id ∣ p + 2) := fun h => hdb_r (dvd_mul_left (s.prod id) d_b |>.trans h)
                rw [if_neg hdb_r, if_neg hn, if_pos hc1.2, zero_add, zero_sub, abs_neg,
                  abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))]
                exact mul_le_mul_of_nonneg_right hvm (div_nonneg zero_le_one (Nat.cast_nonneg _))
            · rw [if_neg hc1, norm_zero]
              refine mul_nonneg (Real.log_nonneg h2N1) (add_nonneg ?_ ?_)
              · by_cases h1 : (d_b * ∏ x ∈ s, x) ∣ p + 2 <;> simp [h1]
              · by_cases h2 : d_b ∣ p + 2
                · rw [if_pos h2]; exact div_nonneg zero_le_one (Nat.cast_nonneg _)
                · rw [if_neg h2]
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.log_nonneg h2N1)
          · have hsub : (hiI N).filter (fun p => Nat.gcd p q₀ = 1) ⊆ Finset.Ioc 0 (2 * N) :=
              fun p hp => Finset.Ioc_subset_Ioc_left (Nat.zero_le _) (hhiI (Finset.mem_filter.mp hp).1)
            calc ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1), (if d_b * s.prod id ∣ p + 2 then (1 : ℝ) else 0)
                ≤ ∑ p ∈ Finset.Ioc 0 (2 * N), (if d_b * s.prod id ∣ p + 2 then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
              _ = (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b * s.prod id ∣ p + 2)).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          · have hsub : (hiI N).filter (fun p => Nat.gcd p q₀ = 1) ⊆ Finset.Ioc 0 (2 * N) :=
              fun p hp => Finset.Ioc_subset_Ioc_left (Nat.zero_le _) (hhiI (Finset.mem_filter.mp hp).1)
            calc ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1), (if d_b ∣ p + 2 then (1 : ℝ) / ((s.prod id).totient : ℝ) else 0)
                ≤ ∑ p ∈ Finset.Ioc 0 (2 * N), (if d_b ∣ p + 2 then (1 : ℝ) / ((s.prod id).totient : ℝ) else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
                    by_cases hdb2 : d_b ∣ p + 2
                    · rw [if_pos hdb2]; exact div_nonneg zero_le_one (Nat.cast_nonneg (s.prod id).totient)
                    · rw [if_neg hdb2])
              _ = (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b ∣ p + 2)).card : ℝ) / ((s.prod id).totient : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    -- Now bound each (d_b, s) term using q_p ∈ q₀.primeFactors dividing s
    have hsplit_qp :
        (∑ d_b ∈ B_set N, ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀),
          Real.log (2 * (N : ℝ)) *
            (((((Finset.Ioc 0 (2 * N)).filter (fun p => d_b * s.prod id ∣ p + 2)).card : ℝ)) +
              (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b ∣ p + 2)).card : ℝ) / ((s.prod id).totient : ℝ))) ≤
          ∑ qp ∈ q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp),
            ∑ d_b ∈ B_set N,
              ∑ d' ∈ Finset.Icc 1 (D_ros N),
                Real.log (2 * (N : ℝ)) *
                  (((2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (d' : ℝ))) +
                    (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((d' : ℝ) / (3 : ℝ)))) := by
      have hterm_qp : ∀ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀),
          ∃ qp ∈ q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp), qp ∈ s := by
        intro s hs
        have hgt := (Finset.mem_filter.mp hs).2
        obtain ⟨qp, hqp_pr, hqp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (s.prod id) q₀ ≠ 1)
        have hqp_s : qp ∈ s := by
          have hd := hqp_dvd.trans (Nat.gcd_dvd_left _ _)
          rcases hdvd_finset_prod_prime hqp_pr hd with ⟨r, hrs, hqr⟩
          rwa [(Nat.prime_dvd_prime_iff_eq hqp_pr ((hR_mem_props s (Finset.mem_filter.mp hs).1).1 r hrs).1).mp hqr]
        have hqp_Y := ((hR_mem_props s (Finset.mem_filter.mp hs).1).1 qp hqp_s).2.1
        exact ⟨qp, Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hqp_pr, hqp_dvd.trans (Nat.gcd_dvd_right _ _), (by omega : q₀ ≠ 0)⟩, hqp_Y⟩, hqp_s⟩
      -- Map each s ∈ R_set.filter to sum over qp ∈ q₀.primeFactors
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun d_b hdb => ?_
      have hdb_pos : 0 < d_b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdb).1).1
      calc ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀), _
          ≤ ∑ s ∈ R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀),
              ∑ qp ∈ q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp),
                if qp ∈ s then
                  Real.log (2 * (N : ℝ)) *
                    (((2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (((s.erase qp).prod id : ℕ) : ℝ))) +
                      (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((((s.erase qp).prod id : ℕ) : ℝ) / (3 : ℝ))))
                else 0 := by
            refine Finset.sum_le_sum fun s hs => ?_
            obtain ⟨qp₀, hqp₀_mem, hqp₀_s⟩ := hterm_qp s hs
            have hs_props := hR_mem_props s (Finset.mem_filter.mp hs).1
            have hs_prod_eq : s.prod id = qp₀ * (s.erase qp₀).prod id :=
              (Finset.mul_prod_erase s id hqp₀_s).symm
            have hcop_qp : Nat.Coprime qp₀ ((s.erase qp₀).prod id) := by
              have hqp₀_pr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqp₀_mem).1).1
              refine hqp₀_pr.coprime_iff_not_dvd.mpr ?_
              intro hdvd
              rcases hdvd_finset_prod_prime hqp₀_pr hdvd with ⟨r, hr_er, hqr⟩
              have hr_s := Finset.mem_of_mem_erase hr_er
              have hne : r = qp₀ := ((Nat.prime_dvd_prime_iff_eq hqp₀_pr (hs_props.1 r hr_s).1).mp hqr).symm
              exact (Finset.mem_erase.mp hr_er).1 hne
            have hdp_pos : 0 < (s.erase qp₀).prod id := by
              have := hs_props.2.1; rw [hs_prod_eq] at this; exact Nat.pos_of_mul_pos_left this
            have hdp_dvd : (s.erase qp₀).prod id ∣ ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N) :=
              (hs_prod_eq ▸ dvd_mul_left ((s.erase qp₀).prod id) qp₀).trans hs_props.2.2.2
            have hdp_lt : (s.erase qp₀).prod id < D_ros N := by
              have hq1 : 1 ≤ qp₀ := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqp₀_mem).1).1.one_lt.le
              calc (s.erase qp₀).prod id ≤ qp₀ * (s.erase qp₀).prod id := Nat.le_mul_of_pos_left _ hq1
                _ = s.prod id := hs_prod_eq.symm
                _ < D_ros N := hs_props.2.2.1
            have hdp_tot := htot_ev ((s.erase qp₀).prod id) hdp_dvd hdp_lt
            have htot_split : (s.prod id).totient = (qp₀ - 1) * ((s.erase qp₀).prod id).totient := by
              rw [hs_prod_eq, Nat.totient_mul hcop_qp,
                Nat.totient_prime (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqp₀_mem).1).1]
            have hqp_geY : (Y_mid N : ℝ) ≤ (qp₀ : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp hqp₀_mem).2
            have hqp1_ge : (Y_mid N : ℝ) / 2 ≤ (qp₀ - 1 : ℕ) := by
              have h5 : (5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY5
              have hq5 : (5 : ℝ) ≤ (qp₀ : ℝ) := h5.trans hqp_geY
              have : ((qp₀ - 1 : ℕ) : ℝ) = (qp₀ : ℝ) - 1 := by
                have hqp_pos : 0 < qp₀ := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqp₀_mem).1).1.pos
                rw [Nat.cast_sub (Nat.one_le_of_lt hqp_pos)]; simp
              rw [this]; linarith
            have hc1 : (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b * s.prod id ∣ p + 2)).card : ℝ) ≤
                (2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (((s.erase qp₀).prod id : ℕ) : ℝ)) := by
              have hmul : (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b * s.prod id ∣ p + 2)).card : ℕ) * (d_b * s.prod id) ≤ 2 * N + 2 :=
                (Nat.mul_le_mul_right _ (card_Ioc_dvd_add_two (2 * N) (d_b * s.prod id) (mul_pos hdb_pos hs_props.2.1))).trans (Nat.div_mul_le_self _ _)
              have hdiv_r : (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b * s.prod id ∣ p + 2)).card : ℝ) ≤
                  (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ)) :=
                (le_div_iff₀ (mul_pos (by exact_mod_cast hdb_pos) (by exact_mod_cast hs_props.2.1))).mpr (by exact_mod_cast hmul)
              have hden : (d_b : ℝ) * (Y_mid N : ℝ) * (((s.erase qp₀).prod id : ℕ) : ℝ) ≤ (d_b : ℝ) * ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) := by
                rw [hs_prod_eq, Nat.cast_mul, mul_assoc]; gcongr
              exact hdiv_r.trans (div_le_div_of_nonneg_left (by positivity)
                (mul_pos (mul_pos (by exact_mod_cast hdb_pos) (by exact_mod_cast (by omega : 0 < Y_mid N))) (by exact_mod_cast hdp_pos)) hden)
            have hc2 : (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b ∣ p + 2)).card : ℝ) / ((s.prod id).totient : ℝ) ≤
                (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((((s.erase qp₀).prod id : ℕ) : ℝ) / (3 : ℝ))) := by
              have hmul : (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b ∣ p + 2)).card : ℕ) * d_b ≤ 2 * N + 2 :=
                (Nat.mul_le_mul_right d_b (card_Ioc_dvd_add_two (2 * N) d_b hdb_pos)).trans (Nat.div_mul_le_self _ _)
              have hdiv_r : (((Finset.Ioc 0 (2 * N)).filter (fun p => d_b ∣ p + 2)).card : ℝ) ≤ (2 * (N : ℝ) + 2) / (d_b : ℝ) :=
                (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hmul)
              have hden_le : ((Y_mid N : ℝ) / 2) * ((((s.erase qp₀).prod id : ℕ) : ℝ) / (3 : ℝ)) ≤ ((s.prod id).totient : ℝ) := by
                rw [htot_split, Nat.cast_mul]
                have h2 : (((s.erase qp₀).prod id : ℕ) : ℝ) / (3 : ℝ) ≤ (((s.erase qp₀).prod id).totient : ℝ) := by
                  rw [div_le_iff₀ (by positivity)]; linarith
                gcongr
              refine ((div_le_div_of_nonneg_right hdiv_r (by positivity)).trans_eq (div_div _ _ _)).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
              rw [mul_assoc]; gcongr
            refine (mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) (Real.log_nonneg h2N1)).trans ?_
            have hnn_qp : ∀ qp ∈ q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp),
                (0 : ℝ) ≤ if qp ∈ s then
                  Real.log (2 * (N : ℝ)) *
                    (((2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (((s.erase qp).prod id : ℕ) : ℝ))) +
                      (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((((s.erase qp).prod id : ℕ) : ℝ) / (3 : ℝ))))
                else 0 := fun qp _ => by
                  by_cases hq : qp ∈ s
                  · rw [if_pos hq]; have := Real.log_nonneg h2N1; positivity
                  · rw [if_neg hq]
            simpa only [if_pos hqp₀_s] using Finset.single_le_sum hnn_qp hqp₀_mem
        _ = ∑ qp ∈ q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp),
              ∑ s ∈ (R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀)).filter (fun s => qp ∈ s),
                Real.log (2 * (N : ℝ)) *
                  (((2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (((s.erase qp).prod id : ℕ) : ℝ))) +
                    (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((((s.erase qp).prod id : ℕ) : ℝ) / (3 : ℝ)))) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun qp _ => by rw [← Finset.sum_filter (p := fun s => qp ∈ s)]
        _ ≤ ∑ qp ∈ q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp),
              ∑ d' ∈ Finset.Icc 1 (D_ros N), _ := by
            refine Finset.sum_le_sum fun qp hqp => ?_
            let f_er : Finset ℕ → ℕ := fun s => (s.erase qp).prod id
            have hinj_er : Set.InjOn f_er (((R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀)).filter (fun s => qp ∈ s)) : Set (Finset ℕ)) := by
              intro s₁ hs₁ s₂ hs₂ heq
              have h1 := Finset.mem_filter.mp hs₁; have h2 := Finset.mem_filter.mp hs₂
              have hinj := powerset_prod_injOn ((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime) (fun p hp => (Finset.mem_filter.mp hp).2)
              have hes : ∀ {s}, s ∈ R_set → s.erase qp ∈ ((Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime).powerset := fun hR =>
                Finset.mem_powerset.mpr ((Finset.erase_subset qp _).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1))
              rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hinj (hes (Finset.mem_filter.mp h1.1).1) (hes (Finset.mem_filter.mp h2.1).1) heq]
            have himg_er : ((R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀)).filter (fun s => qp ∈ s)).image f_er ⊆ Finset.Icc 1 (D_ros N) := by
              intro d' hd'; rcases Finset.mem_image.mp hd' with ⟨s, hs, rfl⟩
              have h1 := Finset.mem_filter.mp hs; have hR := hR_mem_props s (Finset.mem_filter.mp h1.1).1
              have hmul_s : s.prod id = qp * (s.erase qp).prod id := (Finset.mul_prod_erase s id h1.2).symm
              have hq1 : 1 ≤ qp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqp).1).1.one_lt.le
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (hmul_s ▸ hR.2.1),
                (by rw [hmul_s]; exact Nat.le_mul_of_pos_left _ hq1 : (s.erase qp).prod id ≤ s.prod id).trans hR.2.2.1.le⟩
            have hsi : (∑ s ∈ (R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀)).filter (fun s => qp ∈ s),
                Real.log (2 * (N : ℝ)) *
                  (((2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (((s.erase qp).prod id : ℕ) : ℝ))) +
                    (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((((s.erase qp).prod id : ℕ) : ℝ) / (3 : ℝ))))) =
              ∑ d' ∈ ((R_set.filter (fun s => 1 < Nat.gcd (s.prod id) q₀)).filter (fun s => qp ∈ s)).image f_er,
                Real.log (2 * (N : ℝ)) *
                  (((2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (d' : ℝ))) +
                    (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((d' : ℝ) / (3 : ℝ)))) :=
              (Finset.sum_image (f := fun d' : ℕ =>
                Real.log (2 * (N : ℝ)) *
                  (((2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (d' : ℝ))) +
                    (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((d' : ℝ) / (3 : ℝ)))))
                (fun x hx y hy hxy => hinj_er hx hy hxy)).symm
            rw [hsi]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg_er fun _ _ _ => by have := Real.log_nonneg h2N1; positivity
    refine htri.trans (hsplit_qp.trans ?_)
    -- Evaluate outer sums over qp, d_b, d'
    have hq_pf_card : (q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp)).card ≤ Nat.log 2 (2 * N) + 1 := by
      have hpow2 : 2 ^ q₀.primeFactors.card ≤ q₀ := by
        calc 2 ^ q₀.primeFactors.card = ∏ _p ∈ q₀.primeFactors, 2 := by simp [Finset.prod_const]
          _ ≤ ∏ p ∈ q₀.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ q₀ := Nat.le_of_dvd hq0_pos (Nat.prod_primeFactors_dvd q₀)
      have hle2N : q₀ ≤ 2 * N := by
        have h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) :=
          hpow16.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
        have h2le : (2 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) ≤ 2 * (N : ℝ) :=
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
            ((Real.rpow_add (by positivity) _ _).symm.trans_le
              ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)))
        exact_mod_cast hQ_ub2N.trans h2le
      exact (Finset.card_filter_le _ _).trans ((Nat.le_log_of_pow_le (by omega) (hpow2.trans hle2N)).trans (Nat.le_succ _))
    have hterm_eq : ∀ qp d_b d' : ℕ, 0 < d_b → 0 < d' →
        Real.log (2 * (N : ℝ)) *
          (((2 * (N : ℝ) + 2) / ((d_b : ℝ) * (Y_mid N : ℝ) * (d' : ℝ))) +
            (2 * (N : ℝ) + 2) / ((d_b : ℝ) * ((Y_mid N : ℝ) / 2) * ((d' : ℝ) / (3 : ℝ)))) ≤
          9 * (3 : ℝ) * Real.log (2 * (N : ℝ)) * ((N : ℝ) / (Y_mid N : ℝ)) *
            (((1 : ℝ) / d_b) * ((1 : ℝ) / d')) := by
      intro qp d_b d' _ _
      have h2N2 : 2 * (N : ℝ) + 2 ≤ 3 * (N : ℝ) := by exact_mod_cast (by omega : 2 * N + 2 ≤ 3 * N)
      have hl0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
      calc _ = Real.log (2 * (N : ℝ)) * (2 * (N : ℝ) + 2) / (Y_mid N : ℝ) *
              (1 + 2 * (3 : ℝ)) * (((1 : ℝ) / d_b) * ((1 : ℝ) / d')) := by field_simp
        _ ≤ Real.log (2 * (N : ℝ)) * (3 * (N : ℝ)) / (Y_mid N : ℝ) *
              (3 * (3 : ℝ)) * (((1 : ℝ) / d_b) * ((1 : ℝ) / d')) := by gcongr; norm_num
        _ = _ := by ring
    have hinv_le : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * N) → ∑ d ∈ S, ((1 : ℝ) / d) ≤ Real.log (2 * (N : ℝ)) + 1 := fun S hS =>
      (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
        (by simpa only [max_eq_right h2N1, Nat.cast_mul, Nat.cast_ofNat] using sum_inv_Icc_le (2 * N))
    have hsum_db : ∑ d_b ∈ B_set N, ((1 : ℝ) / d_b) ≤ Real.log (2 * (N : ℝ)) + 1 := hinv_le _ fun d hd => by
      have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hDb2N : D_b N ≤ 2 * N := by
        exact_mod_cast hDb_ub.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (19 / 10000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
      exact Finset.mem_Icc.mpr ⟨hm.1, hm.2.trans hDb2N⟩
    have hsum_d' : ∑ d' ∈ Finset.Icc 1 (D_ros N), ((1 : ℝ) / d') ≤ Real.log (2 * (N : ℝ)) + 1 := hinv_le _ (Finset.Icc_subset_Icc_right (by
      exact_mod_cast hD_sqrt.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))))
    have hcard_r : ((q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp)).card : ℝ) ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by exact_mod_cast hq_pf_card
    have hl0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have hl1 : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith only []
    refine (Finset.sum_le_sum fun qp _ => Finset.sum_le_sum fun d_b hdb => Finset.sum_le_sum fun d' hd' =>
      hterm_eq qp d_b d' (Finset.mem_Icc.mp (Finset.mem_filter.mp hdb).1).1 (Finset.mem_Icc.mp hd').1).trans ?_
    calc _ = ((q₀.primeFactors.filter (fun qp => Y_mid N ≤ qp)).card : ℝ) *
            (9 * (3 : ℝ) * Real.log (2 * (N : ℝ)) * ((N : ℝ) / (Y_mid N : ℝ))) *
            (∑ d_b ∈ B_set N, ((1 : ℝ) / d_b)) * (∑ d' ∈ Finset.Icc 1 (D_ros N), ((1 : ℝ) / d')) := by
          simp only [← mul_assoc]; simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, B_set]; ring
      _ ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (9 * (3 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) * ((N : ℝ) / (Y_mid N : ℝ))) *
            (Real.log (2 * (N : ℝ)) + 1) * (Real.log (2 * (N : ℝ)) + 1) := by gcongr
      _ = _ := by ring
  -- Bound gcd(s.prod id, q₀) = 1 term via CRT + GRH + Abel
  have hgcd_r1_norm :
      ‖∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ s ∈ R_set.filter (fun s => Nat.gcd (s.prod id) q₀ = 1), ((sign_s s : ℝ) : ℂ) *
            ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
              if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                ((ArithmeticFunction.vonMangoldt p *
                  ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                  Ex (θ * (p : ℝ))
              else 0‖ ≤
        (1 + 4 * Real.pi) * (2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) * (D_b N : ℝ) * (D_ros N : ℝ) *
          (36 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by
    let β : ℝ := θ - (a : ℝ) / (q₀ : ℝ)
    have hβ_le : |β| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ)) := hθ_dist
    have hβ_2N : 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ) ≤
        4 * Real.pi * (ChenBridge.Q_width N : ℝ) / (q₀ : ℝ) := by
      have hlen : ((2 * N - N_cut N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sub_le (2 * N) (N_cut N)
      have hq0r : (0 : ℝ) < q₀ := by exact_mod_cast hq0_pos
      have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      calc 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)
          ≤ 2 * Real.pi * ((ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ))) * (2 * (N : ℝ)) := by
            gcongr
        _ = 4 * Real.pi * (ChenBridge.Q_width N : ℝ) / (q₀ : ℝ) := by field_simp [hq0r.ne', hNr.ne']; ring
    have hR_card : (R_set.filter (fun s => Nat.gcd (s.prod id) q₀ = 1)).card ≤ D_ros N := by
      have hinj := powerset_prod_injOn P_prime_set (fun p hp => (Finset.mem_filter.mp hp).2)
      have himg : (R_set.filter (fun s => Nat.gcd (s.prod id) q₀ = 1)).image (fun s => s.prod id) ⊆
          Finset.Icc 1 (D_ros N) := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩
        have hs' := hR_mem_props s (Finset.mem_filter.mp hs).1
        exact Finset.mem_Icc.mpr ⟨hs'.2.1, hs'.2.2.1.le⟩
      rw [← Finset.card_image_of_injOn (hinj.mono (fun s hs =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1))]
      exact (Finset.card_le_card himg).trans (by rw [Nat.card_Icc]; omega)
    have hB_card : (B_set N).card ≤ D_b N :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
    refine (norm_sum_le _ _).trans ?_
    have hpt_db : ∀ d_b ∈ B_set N,
        ‖((w_U N d_b : ℝ) : ℂ) *
          ∑ s ∈ R_set.filter (fun s => Nat.gcd (s.prod id) q₀ = 1), ((sign_s s : ℝ) : ℂ) *
            ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
              if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                ((ArithmeticFunction.vonMangoldt p *
                  ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                  Ex (θ * (p : ℝ))
              else 0‖ ≤
        (D_ros N : ℝ) *
          ((1 + 4 * Real.pi) * (2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) *
            (36 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2)) := by
      intro d_b hdb
      have hdb_pos : 0 < d_b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdb).1).1
      have hdb_le : d_b ≤ D_b N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdb).1).2
      have hdb_p5 : ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N) := fun p hpd hp =>
        (mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono (Finset.mem_filter.mp hdb).2
          (prodPrimesIco_ne_zero _ _) (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdb_pos.ne'⟩))).2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans (mul_le_mul_of_nonneg_right (hw_U_bnd d_b hdb) (norm_nonneg _)) ?_
      rw [one_mul]
      refine (norm_sum_le _ _).trans ?_
      have hpt_s : ∀ s ∈ R_set.filter (fun s => Nat.gcd (s.prod id) q₀ = 1),
          ‖((sign_s s : ℝ) : ℂ) *
            ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
              if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                ((ArithmeticFunction.vonMangoldt p *
                  ((if s.prod id ∣ p + 2 then (1 : ℝ) else 0) - 1 / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) *
                  Ex (θ * (p : ℝ))
              else 0‖ ≤
          (1 + 4 * Real.pi) * (2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) *
            (36 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by
        intro s hs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show |sign_s s| = 1 by dsimp [sign_s]; split_ifs <;> norm_num, one_mul]
        have hsr_props := hR_mem_props s (Finset.mem_filter.mp hs).1
        have hs_gcd : Nat.gcd (s.prod id) q₀ = 1 := (Finset.mem_filter.mp hs).2
        let d_r := s.prod id
        -- Split p over r ∈ range q₀ with gcd r q₀ = 1
        have hr_split :
            (∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
              if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                ((ArithmeticFunction.vonMangoldt p *
                  ((if d_r ∣ p + 2 then (1 : ℝ) else 0) - 1 / (d_r.totient : ℝ)) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
              else 0) =
            ∑ r ∈ (Finset.range q₀).filter (fun r => Nat.gcd r q₀ = 1),
              Ex (((a : ℝ) * (r : ℝ)) / (q₀ : ℝ)) *
                ∑ p ∈ hiI N,
                  if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r [MOD q₀] then
                    ((ArithmeticFunction.vonMangoldt p *
                      ((if d_r ∣ p + 2 then (1 : ℝ) else 0) - 1 / (d_r.totient : ℝ)) : ℝ) : ℂ) * Ex (β * (p : ℝ))
                  else 0 := by
          have hfiber :
              (∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1),
                if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                  ((ArithmeticFunction.vonMangoldt p *
                    ((if d_r ∣ p + 2 then (1 : ℝ) else 0) - 1 / (d_r.totient : ℝ)) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
                else 0) =
              ∑ r ∈ (Finset.range q₀).filter (fun r => Nat.gcd r q₀ = 1),
                ∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1 ∧ p % q₀ = r),
                  if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then
                    ((ArithmeticFunction.vonMangoldt p *
                      ((if d_r ∣ p + 2 then (1 : ℝ) else 0) - 1 / (d_r.totient : ℝ)) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
                  else 0 := by
            have hgcd_mod : ∀ x : ℕ, Nat.gcd (x % q₀) q₀ = Nat.gcd x q₀ := fun x =>
              (Nat.gcd_rec q₀ x).symm.trans (Nat.gcd_comm q₀ x)
            rw [← Finset.sum_biUnion]
            · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
              constructor
              · rintro ⟨hp, hgp⟩
                refine ⟨p % q₀, ⟨Nat.mod_lt p hq0_pos, ?_⟩, hp, hgp, rfl⟩
                rwa [hgcd_mod]
              · rintro ⟨r, _, hp, hgp, _⟩; exact ⟨hp, hgp⟩
            · intro r₁ _ r₂ _ hne
              refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
              have h1 := (Finset.mem_filter.mp hx₁).2.2
              have h2 := (Finset.mem_filter.mp hx₂).2.2
              exact absurd (h1.symm.trans h2) hne
          rw [hfiber]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hmod_r : (p ≡ r [MOD q₀]) ↔ (p % q₀ = r) := by
            have hrlt := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
            rw [Nat.ModEq, Nat.mod_eq_of_lt hrlt]
          have hgcd_r : p % q₀ = r → Nat.gcd p q₀ = 1 := by
            intro hpr
            have hgcd_mod : Nat.gcd (p % q₀) q₀ = Nat.gcd p q₀ :=
              (Nat.gcd_rec q₀ p).symm.trans (Nat.gcd_comm q₀ p)
            rw [← hgcd_mod, hpr]; exact (Finset.mem_filter.mp hr).2
          by_cases hpr : p % q₀ = r
          · have hpr_mod : p ≡ r [MOD q₀] := hmod_r.mpr hpr
            have hEx : Ex (θ * (p : ℝ)) = Ex (((a : ℝ) * (r : ℝ)) / (q₀ : ℝ)) * Ex (β * (p : ℝ)) := by
              have hθ : θ * (p : ℝ) = ((a : ℝ) / (q₀ : ℝ)) * (p : ℝ) + β * (p : ℝ) := by dsimp [β]; ring
              rw [hθ, Ex_add, Ex_phase_modEq a q₀ p r hq0_pos hpr_mod]
            rw [if_pos ⟨hgcd_r hpr, hpr⟩]
            by_cases h18 : p ≡ c [MOD 18] ∧ d_b ∣ p + 2
            · simp only [h18.1, h18.2, hpr_mod, and_self, ↓reduceIte, hEx]; ring
            · rw [if_neg h18, if_neg (fun h => h18 ⟨h.1, h.2.1⟩), mul_zero]
          · rw [if_neg (fun h => hpr h.2), if_neg (fun h => hpr (hmod_r.mp h.2.2)), mul_zero]
        rw [hr_split]
        refine (norm_sum_le _ _).trans ?_
        have hpt_r : ∀ r ∈ (Finset.range q₀).filter (fun r => Nat.gcd r q₀ = 1),
            ‖Ex (((a : ℝ) * (r : ℝ)) / (q₀ : ℝ)) *
              ∑ p ∈ hiI N,
                if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r [MOD q₀] then
                  ((ArithmeticFunction.vonMangoldt p *
                    ((if d_r ∣ p + 2 then (1 : ℝ) else 0) - 1 / (d_r.totient : ℝ)) : ℝ) : ℂ) * Ex (β * (p : ℝ))
                else 0‖ ≤
              (1 + 4 * Real.pi * (ChenBridge.Q_width N : ℝ) / (q₀ : ℝ)) *
                (36 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by
          intro r hr
          rw [norm_mul, norm_Ex, one_mul]
          let M₀ := Nat.lcm (Nat.lcm 18 d_b) q₀
          have hM0_pos : 0 < M₀ := Nat.lcm_pos (Nat.lcm_pos (by norm_num) hdb_pos) hq0_pos
          let P_cong : ℕ → Prop := fun u => u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r [MOD q₀]
          let S_cong := (Finset.range M₀).filter P_cong
          by_cases hSne : S_cong.Nonempty
          · obtain ⟨u₀, hu0⟩ := hSne
            have hu0_lt : u₀ < M₀ := Finset.mem_range.mp (Finset.mem_filter.mp hu0).1
            have hu0_P : P_cong u₀ := (Finset.mem_filter.mp hu0).2
            have hP_iff : ∀ p : ℕ, P_cong p ↔ p ≡ u₀ [MOD M₀] := by
              intro p
              have h18_dvd : 18 ∣ M₀ := (Nat.dvd_lcm_left 18 d_b).trans (Nat.dvd_lcm_left _ q₀)
              have hdb_dvd : d_b ∣ M₀ := (Nat.dvd_lcm_right 18 d_b).trans (Nat.dvd_lcm_left _ q₀)
              have hq0_dvd : q₀ ∣ M₀ := Nat.dvd_lcm_right _ q₀
              constructor
              · intro hpP
                have hd18 : 18 ∣ Int.natAbs ((p : ℤ) - u₀) := by
                  rw [← Int.natCast_dvd]
                  exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hpP.1.trans hu0_P.1.symm)).symm
                have hddb : d_b ∣ Int.natAbs ((p : ℤ) - u₀) := by
                  rw [← Int.natCast_dvd]
                  obtain ⟨k1, hk1⟩ := hpP.2.1; obtain ⟨k2, hk2⟩ := hu0_P.2.1
                  refine ⟨(k1 : ℤ) - k2, ?_⟩
                  have h1 : (p : ℤ) + 2 = d_b * k1 := by exact_mod_cast hk1
                  have h2 : (u₀ : ℤ) + 2 = d_b * k2 := by exact_mod_cast hk2
                  linarith
                have hdq0 : q₀ ∣ Int.natAbs ((p : ℤ) - u₀) := by
                  rw [← Int.natCast_dvd]
                  exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hpP.2.2.trans hu0_P.2.2.symm)).symm
                have hM_dvd : M₀ ∣ Int.natAbs ((p : ℤ) - u₀) := Nat.lcm_dvd (Nat.lcm_dvd hd18 hddb) hdq0
                rw [← Int.natCast_dvd] at hM_dvd
                exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hM_dvd).symm
              · intro hpu0
                refine ⟨(hpu0.of_dvd h18_dvd).trans hu0_P.1, ?_, (hpu0.of_dvd hq0_dvd).trans hu0_P.2.2⟩
                have hmod_db := hpu0.of_dvd hdb_dvd
                exact (Nat.ModEq.dvd_iff (hmod_db.add_right 2) (dvd_refl d_b)).mpr hu0_P.2.1
            have hu0_cop : u₀.Coprime M₀ := by
              have hc18 : c.Coprime 18 := by
                have hc' : c ∈ ({1, 5, 11, 13, 17} : Finset ℕ) := hcR18
                rcases Finset.mem_insert.mp hc' with rfl | hc'
                · decide
                rcases Finset.mem_insert.mp hc' with rfl | hc'
                · decide
                rcases Finset.mem_insert.mp hc' with rfl | hc'
                · decide
                rcases Finset.mem_insert.mp hc' with rfl | hc'
                · decide
                · rw [Finset.mem_singleton.mp hc']; decide
              have hc_18 : u₀.Coprime 18 := modEq_coprime hu0_P.1 hc18
              have hc_db : u₀.Coprime d_b := by
                refine Nat.coprime_of_dvd fun q hq hqu hqd => ?_
                have hq2 : q ∣ 2 := (Nat.dvd_add_right hqu).mp (hqd.trans hu0_P.2.1)
                have h5 := (hdb_p5 q hqd hq).1
                have := Nat.le_of_dvd (by decide) hq2
                omega
              have hc_q0 : u₀.Coprime q₀ := modEq_coprime hu0_P.2.2 (Finset.mem_filter.mp hr).2
              exact coprime_lcm_right (coprime_lcm_right hc_18 hc_db) hc_q0
            have hdr_cop_M0 : d_r.Coprime M₀ := by
              have hc18 : d_r.Coprime 18 := by
                refine Nat.coprime_of_dvd fun q hq hqr hq18 => ?_
                rcases hdvd_finset_prod_prime hq hqr with ⟨p, hps, hqp⟩
                have hp_pr := (hsr_props.1 p hps).1
                have hp_Y := hY5.trans (hsr_props.1 p hps).2.1
                rw [(Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp] at hq18
                have := prime_dvd_18_le_three hp_pr hq18
                omega
              have hcdb : d_r.Coprime d_b := by
                refine Nat.coprime_of_dvd fun q hq hqr hqd => ?_
                rcases hdvd_finset_prod_prime hq hqr with ⟨p, hps, hqp⟩
                have hp_pr := (hsr_props.1 p hps).1
                have hp_Y := (hsr_props.1 p hps).2.1
                rw [(Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp] at hqd
                have hlt : p < max 5 (Y_mid N) := (hdb_p5 p hqd hp_pr).2
                rw [max_eq_right hY5] at hlt
                omega
              exact coprime_lcm_right (coprime_lcm_right hc18 hcdb) hs_gcd
            let a_r := if d_r = 1 then 0 else d_r - 2
            have ha_r_cop : a_r.Coprime d_r := by
              by_cases hdr1 : d_r = 1
              · simp [a_r, hdr1]
              · have hdr5 : 5 ≤ d_r := by
                  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hdr1
                  rcases hdvd_finset_prod_prime hq_pr hq_dvd with ⟨p, hps, hqp⟩
                  have hp_pr := (hsr_props.1 p hps).1
                  have hp_Y := (hsr_props.1 p hps).2.1
                  have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hqp
                  have hp_dvd : p ∣ d_r := Finset.dvd_prod_of_mem id hps
                  exact (hY5.trans hp_Y).trans (Nat.le_of_dvd hsr_props.2.1 hp_dvd)
                dsimp [a_r]; rw [if_neg hdr1]
                refine Nat.coprime_of_dvd fun q hq hqa hqd => ?_
                have hq2 : q ∣ 2 := by
                  have := Nat.dvd_sub hqd hqa
                  rwa [show d_r - (d_r - 2) = 2 by omega] at this
                rcases hdvd_finset_prod_prime hq hqd with ⟨p, hps, hqp⟩
                have hp_pr := (hsr_props.1 p hps).1
                have hp_Y := (hsr_props.1 p hps).2.1
                rw [(Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp] at hq2
                have := Nat.le_of_dvd (by decide) hq2
                omega
            have ha_r_iff : ∀ p : ℕ, d_r ∣ p + 2 ↔ p ≡ a_r [MOD d_r] := by
              intro p
              by_cases hdr1 : d_r = 1
              · simp [a_r, hdr1, Nat.modEq_one]
              · have hdr5 : 5 ≤ d_r := by
                  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hdr1
                  rcases hdvd_finset_prod_prime hq_pr hq_dvd with ⟨p', hps, hqp⟩
                  have hp_pr := (hsr_props.1 p' hps).1
                  have hp_Y := (hsr_props.1 p' hps).2.1
                  have hp_dvd : p' ∣ d_r := Finset.dvd_prod_of_mem id hps
                  exact (hY5.trans hp_Y).trans (Nat.le_of_dvd hsr_props.2.1 hp_dvd)
                dsimp [a_r]; rw [if_neg hdr1]
                have hadd : p ≡ d_r - 2 [MOD d_r] ↔ p + 2 ≡ 0 [MOD d_r] := by
                  constructor
                  · intro h; exact (h.add_right 2).trans (by rw [show d_r - 2 + 2 = d_r by omega, Nat.ModEq, Nat.mod_self, Nat.zero_mod])
                  · intro h
                    have h2 : p ≡ p + d_r [MOD d_r] := by rw [Nat.ModEq, Nat.add_mod_right]
                    have h3 : p + d_r ≡ d_r - 2 [MOD d_r] := by
                      rw [show p + d_r = (p + 2) + (d_r - 2) by omega]
                      simpa only [zero_add] using h.add_right (d_r - 2)
                    exact h2.trans h3
                rw [hadd, Nat.modEq_zero_iff_dvd]
            let crt := Nat.chineseRemainder hdr_cop_M0 a_r u₀
            let u₁ := crt.1
            have hu1_ar : u₁ ≡ a_r [MOD d_r] := crt.2.1
            have hu1_u0 : u₁ ≡ u₀ [MOD M₀] := crt.2.2
            have hu1_cop : u₁.Coprime (d_r * M₀) :=
              (modEq_coprime hu1_ar ha_r_cop).mul_right (modEq_coprime hu1_u0 hu0_cop)
            have htot_mul : (d_r * M₀).totient = d_r.totient * M₀.totient := Nat.totient_mul hdr_cop_M0
            have hM0_le : M₀ ≤ 18 * D_b N * q₀ := by
              have h1 : Nat.lcm 18 d_b ≤ 18 * d_b :=
                Nat.le_of_dvd (Nat.mul_pos (by decide) hdb_pos) (Nat.lcm_dvd_mul 18 d_b)
              have h2 : Nat.lcm (Nat.lcm 18 d_b) q₀ ≤ Nat.lcm 18 d_b * q₀ :=
                Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos (by decide) hdb_pos) hq0_pos) (Nat.lcm_dvd_mul _ _)
              exact h2.trans (Nat.mul_le_mul_right q₀ (h1.trans (Nat.mul_le_mul_left 18 hdb_le)))
            have hdrM0_le : d_r * M₀ ≤ (2 * N) ^ 2 := by
              have hdr_le2N : (d_r : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
                (by exact_mod_cast hsr_props.2.2.1.le : (d_r : ℝ) ≤ D_ros N).trans hD_sqrt
              have h16_2N : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) :=
                hpow16.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
              have hmul_r := hdrM0_bound_real N h2N1 (d_r : ℝ) (M₀ : ℝ) (D_b N : ℝ) (q₀ : ℝ)
                (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hdr_le2N hDb_ub hQ_ub2N
                (by exact_mod_cast hM0_le) h16_2N
              exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hmul_r :
                ((d_r * M₀ : ℕ) : ℝ) ≤ (((2 * N) ^ 2 : ℕ) : ℝ))
            have hdrM0_pos : (0 : ℝ) < ((d_r * M₀ : ℕ) : ℝ) := by
              exact_mod_cast mul_pos hsr_props.2.1 hM0_pos
            have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N)
            have hlog_grh : Real.log (2 * ((d_r * M₀ : ℕ) : ℝ) * (2 * (N : ℝ))) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by
              have hcast : ((d_r * M₀ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
                have hnat : ((d_r * M₀ : ℕ) : ℝ) ≤ (((2 * N) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdrM0_le
                exact hnat.trans_eq (by push_cast; rfl)
              have hle : 2 * ((d_r * M₀ : ℕ) : ℝ) * (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ 3 * 2 := by
                have hm1 := mul_le_mul_of_nonneg_left hcast (zero_le_two : (0 : ℝ) ≤ 2)
                have hm2 := mul_le_mul_of_nonneg_right hm1 h2N_pos.le
                calc 2 * ((d_r * M₀ : ℕ) : ℝ) * (2 * (N : ℝ))
                    ≤ 2 * (2 * (N : ℝ)) ^ 2 * (2 * (N : ℝ)) := hm2
                  _ = (2 * (N : ℝ)) ^ 3 * 2 := by ring
              have hpos_lhs : (0 : ℝ) < 2 * ((d_r * M₀ : ℕ) : ℝ) * (2 * (N : ℝ)) :=
                mul_pos (mul_pos zero_lt_two hdrM0_pos) h2N_pos
              have hl := Real.log_le_log hpos_lhs hle
              rw [Real.log_mul (pow_pos h2N_pos 3).ne' (by norm_num), Real.log_pow, Nat.cast_ofNat] at hl
              have hlog2_1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
              linarith
            have hlog_M0 : Real.log (2 * (M₀ : ℝ) * (2 * (N : ℝ))) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by
              have hM0_pos_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0_pos
              have hM0_le2 : (M₀ : ℝ) ≤ ((d_r * M₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left M₀ hsr_props.2.1
              have harg_le : 2 * (M₀ : ℝ) * (2 * (N : ℝ)) ≤ 2 * ((d_r * M₀ : ℕ) : ℝ) * (2 * (N : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM0_le2 zero_le_two) h2N_pos.le
              exact (Real.log_le_log (mul_pos (mul_pos zero_lt_two hM0_pos_r) h2N_pos) harg_le).trans hlog_grh
            let a_fn : ℕ → ℂ := fun p => if p ≡ u₁ [MOD d_r * M₀] then (ArithmeticFunction.vonMangoldt p : ℂ) else 0
            let b_fn : ℕ → ℂ := fun p => if p ≡ u₀ [MOD M₀] then ((ArithmeticFunction.vonMangoldt p / (d_r.totient : ℝ) : ℝ) : ℂ) else 0
            have hsum_ab :
                (∑ p ∈ hiI N,
                  if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r [MOD q₀] then
                    ((ArithmeticFunction.vonMangoldt p *
                      ((if d_r ∣ p + 2 then (1 : ℝ) else 0) - 1 / (d_r.totient : ℝ)) : ℝ) : ℂ) * Ex (β * (p : ℝ))
                  else 0) =
                ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (a_fn p - b_fn p) * Ex (β * (p : ℝ)) := by
              rw [hiI]
              refine Finset.sum_congr rfl fun p _ => ?_
              have hpP : (p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r [MOD q₀]) ↔ p ≡ u₀ [MOD M₀] := hP_iff p
              have hcrt_iff : p ≡ u₁ [MOD d_r * M₀] ↔ d_r ∣ p + 2 ∧ p ≡ u₀ [MOD M₀] := by
                rw [ha_r_iff p]
                constructor
                · intro h; exact ⟨(h.of_dvd (dvd_mul_right d_r M₀)).trans hu1_ar, (h.of_dvd (dvd_mul_left M₀ d_r)).trans hu1_u0⟩
                · rintro ⟨h1, h2⟩
                  exact (Nat.modEq_and_modEq_iff_modEq_mul hdr_cop_M0).mp ⟨h1.trans hu1_ar.symm, h2.trans hu1_u0.symm⟩
              dsimp [a_fn, b_fn]
              by_cases hu0p : p ≡ u₀ [MOD M₀]
              · have hpP' := hpP.mpr hu0p
                rw [if_pos hpP', if_pos hu0p]
                by_cases hdrp : d_r ∣ p + 2
                · rw [if_pos hdrp, if_pos (hcrt_iff.mpr ⟨hdrp, hu0p⟩)]; push_cast; ring
                · rw [if_neg hdrp, if_neg (fun h => hdrp (hcrt_iff.mp h).1)]; push_cast; ring
              · rw [if_neg (fun h => hu0p (hpP.mp h)), if_neg hu0p, if_neg (fun h => hu0p (hcrt_iff.mp h).2)]; simp
            have hprefix : ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
                ‖∑ p ∈ Finset.Ioc (N_cut N) k, (a_fn p - b_fn p)‖ ≤
                  36 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
              intro k hk
              have hk_le : k ≤ 2 * N := (Finset.mem_Ioc.mp hk).2
              have hk_ge : N_cut N ≤ k := (Finset.mem_Ioc.mp hk).1.le
              have hk1 : 1 ≤ k := by omega
              have hgrh_k1 := inps.grh_prog (d_r * M₀) u₁ k (mul_pos hsr_props.2.1 hM0_pos) hu1_cop (by omega)
              have hgrh_L1 := inps.grh_prog (d_r * M₀) u₁ (N_cut N) (mul_pos hsr_props.2.1 hM0_pos) hu1_cop (by omega)
              have hgrh_k0 := inps.grh_prog M₀ u₀ k hM0_pos hu0_cop (by omega)
              have hgrh_L0 := inps.grh_prog M₀ u₀ (N_cut N) hM0_pos hu0_cop (by omega)
              have hsplit_k : (∑ p ∈ Finset.Ioc (N_cut N) k, (a_fn p - b_fn p)) =
                  (((((∑ p ∈ Finset.range (k + 1) with p.mod (d_r * M₀) = u₁.mod (d_r * M₀), ArithmeticFunction.vonMangoldt p -
                        (k : ℝ) / ((d_r * M₀).totient : ℝ)) -
                      (∑ p ∈ Finset.range (N_cut N + 1) with p.mod (d_r * M₀) = u₁.mod (d_r * M₀), ArithmeticFunction.vonMangoldt p -
                        (N_cut N : ℝ) / ((d_r * M₀).totient : ℝ))) -
                      (1 / (d_r.totient : ℝ)) *
                        ((∑ p ∈ Finset.range (k + 1) with p.mod M₀ = u₀.mod M₀, ArithmeticFunction.vonMangoldt p -
                            (k : ℝ) / (M₀.totient : ℝ)) -
                          (∑ p ∈ Finset.range (N_cut N + 1) with p.mod M₀ = u₀.mod M₀, ArithmeticFunction.vonMangoldt p -
                            (N_cut N : ℝ) / (M₀.totient : ℝ)))) : ℝ) : ℂ) := by
                have hIoc_eq : ∀ (m : ℕ) (f : ℕ → ℝ), N_cut N ≤ m →
                    (∑ p ∈ Finset.Ioc (N_cut N) m, f p) = ∑ p ∈ Finset.range (m + 1), f p - ∑ p ∈ Finset.range (N_cut N + 1), f p := by
                  intro m f hm
                  have hsub : Finset.range (N_cut N + 1) ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
                  have hsdiff : Finset.Ioc (N_cut N) m = Finset.range (m + 1) \ Finset.range (N_cut N + 1) := by
                    ext p; simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]; omega
                  rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]
                have ha_eq : (∑ p ∈ Finset.Ioc (N_cut N) k, a_fn p) =
                    ((∑ p ∈ Finset.range (k + 1) with p.mod (d_r * M₀) = u₁.mod (d_r * M₀), ArithmeticFunction.vonMangoldt p -
                      ∑ p ∈ Finset.range (N_cut N + 1) with p.mod (d_r * M₀) = u₁.mod (d_r * M₀), ArithmeticFunction.vonMangoldt p : ℝ) : ℂ) := by
                  have h1 : ∀ m, (∑ p ∈ Finset.range (m + 1) with p.mod (d_r * M₀) = u₁.mod (d_r * M₀), ArithmeticFunction.vonMangoldt p) =
                      ∑ p ∈ Finset.range (m + 1), if p ≡ u₁ [MOD d_r * M₀] then ArithmeticFunction.vonMangoldt p else 0 := by
                    intro m; rw [Finset.sum_filter]; rfl
                  have this := hIoc_eq k (fun p => if p ≡ u₁ [MOD d_r * M₀] then ArithmeticFunction.vonMangoldt p else 0) hk_ge
                  rw [h1 k, h1 (N_cut N)]
                  have haf : (∑ p ∈ Finset.Ioc (N_cut N) k, a_fn p) =
                      ((∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u₁ [MOD d_r * M₀] then ArithmeticFunction.vonMangoldt p else 0 : ℝ) : ℂ) := by
                    push_cast; refine Finset.sum_congr rfl fun p _ => by dsimp [a_fn]; by_cases h : p ≡ u₁ [MOD d_r * M₀] <;> simp [h]
                  rw [haf, this]
                have hb_eq : (∑ p ∈ Finset.Ioc (N_cut N) k, b_fn p) =
                    (((1 / (d_r.totient : ℝ)) *
                      (∑ p ∈ Finset.range (k + 1) with p.mod M₀ = u₀.mod M₀, ArithmeticFunction.vonMangoldt p -
                        ∑ p ∈ Finset.range (N_cut N + 1) with p.mod M₀ = u₀.mod M₀, ArithmeticFunction.vonMangoldt p) : ℝ) : ℂ) := by
                  have h1 : ∀ m, (∑ p ∈ Finset.range (m + 1) with p.mod M₀ = u₀.mod M₀, ArithmeticFunction.vonMangoldt p) =
                      ∑ p ∈ Finset.range (m + 1), if p ≡ u₀ [MOD M₀] then ArithmeticFunction.vonMangoldt p else 0 := by
                    intro m; rw [Finset.sum_filter]; rfl
                  have this := hIoc_eq k (fun p => if p ≡ u₀ [MOD M₀] then ArithmeticFunction.vonMangoldt p / (d_r.totient : ℝ) else 0) hk_ge
                  rw [h1 k, h1 (N_cut N)]
                  have hpull : ∀ m, (∑ p ∈ Finset.range (m + 1), if p ≡ u₀ [MOD M₀] then ArithmeticFunction.vonMangoldt p / (d_r.totient : ℝ) else 0) =
                      (1 / (d_r.totient : ℝ)) * ∑ p ∈ Finset.range (m + 1), if p ≡ u₀ [MOD M₀] then ArithmeticFunction.vonMangoldt p else 0 := by
                    intro m; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
                  rw [hpull k, hpull (N_cut N)] at this
                  have hbf : (∑ p ∈ Finset.Ioc (N_cut N) k, b_fn p) =
                      ((∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u₀ [MOD M₀] then ArithmeticFunction.vonMangoldt p / (d_r.totient : ℝ) else 0 : ℝ) : ℂ) := by
                    push_cast; refine Finset.sum_congr rfl fun p _ => by dsimp [b_fn]; split_ifs <;> simp
                  rw [hbf, this]; push_cast; ring
                have hcancel : (k : ℝ) / ((d_r * M₀).totient : ℝ) - (N_cut N : ℝ) / ((d_r * M₀).totient : ℝ) =
                    (1 / (d_r.totient : ℝ)) * ((k : ℝ) / (M₀.totient : ℝ) - (N_cut N : ℝ) / (M₀.totient : ℝ)) := by
                  rw [htot_mul, Nat.cast_mul]; ring
                rw [Finset.sum_sub_distrib, ha_eq, hb_eq, ← Complex.ofReal_sub]
                congr 1
                linarith [hcancel]
              rw [hsplit_k, Complex.norm_real, Real.norm_eq_abs]
              have hdtot1 : (1 : ℝ) ≤ (d_r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hsr_props.2.1
              have hgrh_k1' := grh_bound_mono (d_r * M₀) k N inps.grh_C _
                (mul_pos hsr_props.2.1 hM0_pos) hk1 hk_le inps.grh_C_pos.le hlog_grh h2N1 hgrh_k1
              have hgrh_L1' := grh_bound_mono (d_r * M₀) (N_cut N) N inps.grh_C _
                (mul_pos hsr_props.2.1 hM0_pos) (by omega) hNcut2N inps.grh_C_pos.le hlog_grh h2N1 hgrh_L1
              have hgrh_k0' := grh_bound_mono M₀ k N inps.grh_C _
                hM0_pos hk1 hk_le inps.grh_C_pos.le hlog_M0 h2N1 hgrh_k0
              have hgrh_L0' := grh_bound_mono M₀ (N_cut N) N inps.grh_C _
                hM0_pos (by omega) hNcut2N inps.grh_C_pos.le hlog_M0 h2N1 hgrh_L0
              have hB_nn : 0 ≤ 9 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
                mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) inps.grh_C_pos.le) (Real.sqrt_nonneg _)) (sq_nonneg _)
              exact (grh_prefix_combine _ _ _ _ (d_r.totient : ℝ) _ hdtot1 hB_nn
                hgrh_k1' hgrh_L1' hgrh_k0' hgrh_L0').trans_eq (by ring)
            rw [hsum_ab]
            have hB_nn36 : 0 ≤ 36 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by have := inps.grh_C_pos.le; positivity
            exact (abel_Ioc_Ex_bound (N_cut N) (2 * N) hNcut2N β a_fn b_fn _ hB_nn36 hprefix).trans
              (mul_le_mul_of_nonneg_right (by linarith [hβ_2N]) hB_nn36)
          · have hnot : ∀ p : ℕ, ¬P_cong p := fun p hpP => hSne ⟨p % M₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hM0_pos), by
              have hm : ∀ d, d ∣ M₀ → p % M₀ ≡ p [MOD d] := fun d hd => by rw [Nat.ModEq, Nat.mod_mod_of_dvd p hd]
              exact ⟨(hm 18 ((Nat.dvd_lcm_left 18 d_b).trans (Nat.dvd_lcm_left _ q₀))).trans hpP.1,
                (Nat.ModEq.dvd_iff ((hm d_b ((Nat.dvd_lcm_right 18 d_b).trans (Nat.dvd_lcm_left _ q₀))).add_right 2) (dvd_refl d_b)).mpr hpP.2.1,
                (hm q₀ (Nat.dvd_lcm_right _ q₀)).trans hpP.2.2⟩⟩⟩
            rw [Finset.sum_eq_zero fun p _ => if_neg (hnot p), norm_zero]
            have := inps.grh_C_pos.le; positivity
        refine (Finset.sum_le_sum hpt_r).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hrc : (((Finset.range q₀).filter (fun r => Nat.gcd r q₀ = 1)).card : ℝ) ≤ (q₀ : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
        have hq0r : (0 : ℝ) < q₀ := by exact_mod_cast hq0_pos
        have hsum_q : (q₀ : ℝ) * (1 + 4 * Real.pi * (ChenBridge.Q_width N : ℝ) / (q₀ : ℝ)) ≤
            (1 + 4 * Real.pi) * (2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) := by
          have : (q₀ : ℝ) * (1 + 4 * Real.pi * (ChenBridge.Q_width N : ℝ) / (q₀ : ℝ)) = (q₀ : ℝ) + 4 * Real.pi * (ChenBridge.Q_width N : ℝ) := by field_simp [hq0r.ne']
          rw [this]; nlinarith only [hQ_ub2N, hQw_ub2N, Real.pi_pos]
        have := inps.grh_C_pos.le
        exact (mul_le_mul_of_nonneg_right hrc (by positivity)).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hsum_q (by positivity)))
      refine (Finset.sum_le_sum hpt_s).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have := inps.grh_C_pos.le; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hR_card) (by positivity)
    refine (Finset.sum_le_sum hpt_db).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have := inps.grh_C_pos.le
    exact (mul_le_mul_of_nonneg_right (show ((B_set N).card : ℝ) ≤ D_b N by exact_mod_cast hB_card) (by positivity)).trans_eq (by ring)
  -- Combine all 4 pieces!
  have hsqrt_le : (Nat.sqrt (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have : ((Nat.sqrt (2 * N) : ℝ) ^ 2) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sqrt_le' (2 * N)
    calc (Nat.sqrt (2 * N) : ℝ) = ((Nat.sqrt (2 * N) : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hsqrt2 : Real.sqrt (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hlog2_le : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) :=
    (nat_log2_le_real_log (2 * N) (by omega)).trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat]; ring)
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1_pos : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith only [hlog_nn]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [h2N1]
  have hpi_le : 1 + 4 * Real.pi ≤ 16 := by linarith only [Real.pi_lt_d4]
  have hK0_nn : (0 : ℝ) ≤ bpS_K0 := Nat.cast_nonneg _
  have hpow_ge16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) :=
    hpow16.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  have h4_le : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by linarith only [hpow_ge16]
  have htotal :
      ‖realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖ ≤
        4 * (2 * (N : ℝ)) ^ (1 - 516 / 10000000 : ℝ) := by
    let X : ℝ := 2 * (N : ℝ)
    let L : ℝ := Real.log X + 1
    have hL1 : 1 ≤ L := by linarith only [hlog_nn]
    have hr496 : (1 : ℝ) ≤ X ^ (496 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    have hpow_le : ∀ k ≤ 5, L ^ k ≤ L ^ 5 := fun k hk => pow_le_pow_right₀ hL1 hk
    have hK : 0 ≤ (bpS_K0 : ℝ) + inps.grh_C + 15 := by linarith only [hK0_nn, inps.grh_C_pos]
    have h1 : M_pp1 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log X ≤
        X ^ (1 - 516 / 10000000 : ℝ) := by
      have hDc : ((D_ros N : ℝ) + C_L + 1) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log X ≤
          X ^ (1 / 1000000 : ℝ) * X ^ (496 / 1000 : ℝ) := by
        have h1' : (D_ros N : ℝ) + C_L + 1 ≤ 4 * L * ((bpS_K0 : ℝ) + 12) * X ^ (496 / 1000 : ℝ) := by
          have : 2 * ((bpS_K0 : ℝ) + 4 + 2 * Real.log X) + 2 ≤ 2 * L * ((bpS_K0 : ℝ) + 12) := by
            nlinarith only [hlog_nn, hK0_nn]
          nlinarith only [hD_ub, hCL_le, this, hr496, hL1, hK0_nn]
        have h3 : ((D_ros N : ℝ) + C_L + 1) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log X ≤
            (4 * L * ((bpS_K0 : ℝ) + 12) * X ^ (496 / 1000 : ℝ)) * (2 * L) * L := by
          have : Real.log X ≤ L := by linarith only []
          gcongr
        have h4 : 8 * ((bpS_K0 : ℝ) + 12) * L ^ 3 ≤ 4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15) * L ^ 5 := by
          have := hpow_le 3 (by norm_num)
          have : 8 * ((bpS_K0 : ℝ) + 12) ≤ 4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15) := by linarith only [hK0_nn, inps.grh_C_pos]
          gcongr
        exact (h3.trans_eq (by ring : _ = 8 * ((bpS_K0 : ℝ) + 12) * L ^ 3 * X ^ (496 / 1000 : ℝ))).trans
          (mul_le_mul_of_nonneg_right (h4.trans hlog5) (by positivity))
      have hM : M_pp1 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log X =
          modelNorm5 (z_chen N - 1) * (D_b N : ℝ) * (((D_ros N : ℝ) + C_L + 1) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log X) * (Nat.sqrt (2 * N) : ℝ) := by
        dsimp [M_pp1]; ring
      rw [hM]
      have hCL0 : 0 ≤ C_L := by dsimp [C_L]; positivity
      refine (by gcongr : _ ≤ X ^ (2 / 10000000 : ℝ) * X ^ (19 / 10000 : ℝ) * (X ^ (1 / 1000000 : ℝ) * X ^ (496 / 1000 : ℝ)) * X ^ (1 / 2 : ℝ)).trans ?_
      rw [mul_assoc, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]
      exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h2 : modelNorm5 (z_chen N - 1) * (D_b N : ℝ) * ((D_ros N : ℝ) + |R_main N|) *
          ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * Real.log X ≤ X ^ (1 - 516 / 10000000 : ℝ) := by
      have hsub : ((D_ros N : ℝ) + |R_main N|) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * Real.log X ≤
          X ^ (1 / 1000000 : ℝ) * X ^ (496 / 1000 : ℝ) := by
        have hdr : (D_ros N : ℝ) + |R_main N| ≤ 5 * L * X ^ (496 / 1000 : ℝ) := by
          nlinarith only [hD_ub, hRm_le, hr496, hL1]
        have hs1 : ((D_ros N : ℝ) + |R_main N|) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * Real.log X ≤
            (5 * L * X ^ (496 / 1000 : ℝ)) * (2 * L) ^ 2 * L := by
          have : Real.log X ≤ L := by linarith only []
          gcongr
        have hs2 : 20 * L ^ 4 ≤ 4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15) * L ^ 5 := by
          have := hpow_le 4 (by norm_num)
          have : (20 : ℝ) ≤ 4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15) := by linarith only [hK0_nn, inps.grh_C_pos]
          gcongr
        exact (hs1.trans_eq (by ring : _ = 20 * L ^ 4 * X ^ (496 / 1000 : ℝ))).trans
          (mul_le_mul_of_nonneg_right (hs2.trans hlog5) (by positivity))
      have heq : modelNorm5 (z_chen N - 1) * (D_b N : ℝ) * ((D_ros N : ℝ) + |R_main N|) *
          ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * Real.log X =
          modelNorm5 (z_chen N - 1) * (D_b N : ℝ) * (((D_ros N : ℝ) + |R_main N|) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ^ 2 * Real.log X) := by ring
      rw [heq]
      refine (by gcongr : _ ≤ X ^ (2 / 10000000 : ℝ) * X ^ (19 / 10000 : ℝ) * (X ^ (1 / 1000000 : ℝ) * X ^ (496 / 1000 : ℝ))).trans ?_
      rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]
      exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h3 : modelNorm5 (z_chen N - 1) *
          (9 * (3 : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L ^ 3 * ((N : ℝ) / (Y_mid N : ℝ))) ≤
        X ^ (1 - 516 / 10000000 : ℝ) := by
      have hsub : 9 * (3 : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L ^ 3 ≤ X ^ (1 / 1000000 : ℝ) := by
        have hs1 : 9 * (3 : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L ^ 3 ≤ 9 * (3 : ℝ) * (2 * L) * L ^ 3 := by gcongr
        have hs2 : 54 * L ^ 4 ≤ 4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15) * L ^ 5 := by
          have := hpow_le 4 (by norm_num)
          have : (54 : ℝ) ≤ 4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15) := by linarith only [hK0_nn, inps.grh_C_pos]
          gcongr
        exact (hs1.trans_eq (by ring)).trans (hs2.trans hlog5)
      have hNY : (N : ℝ) / (Y_mid N : ℝ) ≤ X ^ (1 - 55 / 1000000 : ℝ) := by
        rw [Real.rpow_sub h2N_pos, Real.rpow_one]; gcongr
      have heq : modelNorm5 (z_chen N - 1) * (9 * (3 : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L ^ 3 * ((N : ℝ) / (Y_mid N : ℝ))) =
          modelNorm5 (z_chen N - 1) * (9 * (3 : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L ^ 3) * ((N : ℝ) / (Y_mid N : ℝ)) := by ring
      rw [heq]
      refine (by gcongr : _ ≤ X ^ (2 / 10000000 : ℝ) * X ^ (1 / 1000000 : ℝ) * X ^ (1 - 55 / 1000000 : ℝ)).trans ?_
      rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]
      exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h4 : modelNorm5 (z_chen N - 1) *
          ((1 + 4 * Real.pi) * (2 * X ^ (17 / 10000 : ℝ)) * (D_b N : ℝ) * (D_ros N : ℝ) *
            (36 * inps.grh_C * Real.sqrt X * L ^ 2)) ≤ X ^ (1 - 516 / 10000000 : ℝ) := by
      have hpi0 : 0 ≤ 1 + 4 * Real.pi := by linarith only [Real.pi_pos]
      have hc : (1 + 4 * Real.pi) * 2 * 2 * 36 * inps.grh_C * L ^ 2 ≤ X ^ (1 / 1000000 : ℝ) := by
        have := hpow_le 2 (by norm_num)
        have hcc : (1 + 4 * Real.pi) * 2 * 2 * 36 * inps.grh_C ≤ 4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15) := by
          nlinarith only [hpi_le, hK0_nn, inps.grh_C_pos]
        exact (by gcongr : _ ≤ 4096 * ((bpS_K0 : ℝ) + inps.grh_C + 15) * L ^ 5).trans hlog5
      have hrew : modelNorm5 (z_chen N - 1) * ((1 + 4 * Real.pi) * (2 * X ^ (17 / 10000 : ℝ)) * (D_b N : ℝ) * (D_ros N : ℝ) *
            (36 * inps.grh_C * Real.sqrt X * L ^ 2)) =
          modelNorm5 (z_chen N - 1) * ((1 + 4 * Real.pi) * 2 * 36 * inps.grh_C * L ^ 2) *
            X ^ (17 / 10000 : ℝ) * (D_b N : ℝ) * (D_ros N : ℝ) * X ^ (1 / 2 : ℝ) := by rw [hsqrt2]; ring
      rw [hrew]
      have := inps.grh_C_pos.le
      have hstep : modelNorm5 (z_chen N - 1) * ((1 + 4 * Real.pi) * 2 * 36 * inps.grh_C * L ^ 2) *
            X ^ (17 / 10000 : ℝ) * (D_b N : ℝ) * (D_ros N : ℝ) * X ^ (1 / 2 : ℝ) ≤
          X ^ (2 / 10000000 : ℝ) * ((1 + 4 * Real.pi) * 2 * 36 * inps.grh_C * L ^ 2) *
            X ^ (17 / 10000 : ℝ) * X ^ (19 / 10000 : ℝ) * (2 * X ^ (496 / 1000 : ℝ)) * X ^ (1 / 2 : ℝ) := by gcongr
      have hrew2 : X ^ (2 / 10000000 : ℝ) * ((1 + 4 * Real.pi) * 2 * 36 * inps.grh_C * L ^ 2) *
            X ^ (17 / 10000 : ℝ) * X ^ (19 / 10000 : ℝ) * (2 * X ^ (496 / 1000 : ℝ)) * X ^ (1 / 2 : ℝ) =
          X ^ (2 / 10000000 : ℝ) * ((1 + 4 * Real.pi) * 2 * 2 * 36 * inps.grh_C * L ^ 2) *
            X ^ (17 / 10000 : ℝ) * X ^ (19 / 10000 : ℝ) * X ^ (496 / 1000 : ℝ) * X ^ (1 / 2 : ℝ) := by ring
      refine (hstep.trans_eq hrew2).trans ((by gcongr : _ ≤ X ^ (2 / 10000000 : ℝ) * X ^ (1 / 1000000 : ℝ) *
        X ^ (17 / 10000 : ℝ) * X ^ (19 / 10000 : ℝ) * X ^ (496 / 1000 : ℝ) * X ^ (1 / 2 : ℝ)).trans ?_)
      rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]
      exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hdiff_norm : ‖realFourier (hiI N) diff_lam θ‖ ≤ 3 * X ^ (1 - 516 / 10000000 : ℝ) := by
      rw [hdiff_split]
      have hgcd_one_norm :
          ‖∑ p ∈ (hiI N).filter (fun p => Nat.gcd p q₀ = 1), (diff_lam p : ℂ) * Ex (θ * (p : ℝ))‖ ≤
            2 * X ^ (1 - 516 / 10000000 : ℝ) := by
        rw [hgcd_one_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmn]
        have hs' := mul_le_mul_of_nonneg_left (hS_split.trans (add_le_add hgcd_r_norm hgcd_r1_norm)) hmn
        rw [mul_add] at hs'
        linarith only [hs', h3, h4]
      exact (norm_add_le _ _).trans (by linarith only [hgcd_p_norm, h2, hgcd_one_norm])
    rw [hsplit_pp]
    exact (norm_add_le _ _).trans (by linarith only [hdiff_norm, hTpp1_norm, h1])
  have h4_le_sm : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) :=
    hpow4.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  calc ‖realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖
      ≤ 4 * (2 * (N : ℝ)) ^ (1 - 516 / 10000000 : ℝ) := htotal
    _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 516 / 10000000 : ℝ) :=
        mul_le_mul_of_nonneg_right h4_le_sm (Real.rpow_nonneg h2N_pos.le _)
    _ = (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
        rw [← Real.rpow_add h2N_pos]; congr 1; norm_num

lemma stage1_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  filter_upwards [stage1_minor_bound inps exps, stage1_major_bound inps exps, hiI_subset_winI] with N hmin hmaj hhiI c hc θ
  have hsub : realFourier (winI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ =
      realFourier (hiI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ := by
    rw [realFourier, realFourier]
    symm
    refine Finset.sum_subset hhiI fun p _ hp => ?_
    dsimp [A1_only, Surr_A1_lam]
    rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hp), ite_eq_right_iff.mpr (fun h => absurd h.1 hp),
      sub_self, Complex.ofReal_zero, zero_mul]
  rw [hsub]
  by_cases hM : ChenBridge.IsMajorArc N θ
  · exact hmaj c hc θ hM
  · exact hmin c hc θ hM

end Step4B


end CompactCramer
