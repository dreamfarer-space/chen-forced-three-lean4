import Mathlib
import Main
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Cuts.Taske501a766669a89fff4ee44e7
import Conjectures.Cuts.Task1a7e94ca94d6edbbbfe77fd8
import Conjectures.Cuts.DraftChen10Stage1

namespace CompactCramer

open scoped BigOperators Classical
open Filter Finset
open Conjectures.Goldbach AnalyticLargeSieve_aux

def chenStar (p : ℕ) : Prop :=
  3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p + 2 ∧
    ((p + 2) / if 3 ∣ p + 2 then 3 else 1).primeFactorsList.length ≤ 2

def R18 : Finset ℕ := {1, 5, 11, 13, 17}

def sOf (c : ℕ) : ℕ := if c % 3 = 1 then 3 else 1

/-! ## Part A: Window, Box Convolution, Cramér Model, and Band Sums -/

noncomputable def winLo (N : ℕ) : ℕ := Nat.floor ((2 * (N : ℝ)) ^ (99 / 100 : ℝ))

noncomputable def winI (N : ℕ) : Finset ℕ := Finset.Ioc (winLo N) (2 * N)

noncomputable def boxConvOn (I : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ I, if a < n ∧ n - a ∈ I then f a * g (n - a) else 0

noncomputable def boxConv (N : ℕ) (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  boxConvOn (winI N) f g n

noncomputable def realFourier (I : Finset ℕ) (f : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ a ∈ I, (f a : ℂ) * Ex (θ * (a : ℝ))

lemma realFourier_sub (I : Finset ℕ) (f g : ℕ → ℝ) (θ : ℝ) :
    realFourier I (fun n => f n - g n) θ = realFourier I f θ - realFourier I g θ := by
  simp only [realFourier, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]

lemma realFourier_add (I : Finset ℕ) (f g : ℕ → ℝ) (θ : ℝ) :
    realFourier I (fun n => f n + g n) θ = realFourier I f θ + realFourier I g θ := by
  simp only [realFourier, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

lemma realFourier_scale (I : Finset ℕ) (c : ℝ) (f : ℕ → ℝ) (θ : ℝ) :
    realFourier I (fun n => c * f n) θ = (c : ℂ) * realFourier I f θ := by
  simp only [realFourier, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

lemma boxConvOn_eq_filter (I : Finset ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    boxConvOn I f g n =
      ∑ a ∈ I.filter (fun a => a < n ∧ n - a ∈ I), f a * g (n - a) := by
  unfold boxConvOn
  rw [Finset.sum_filter]

lemma boxConv_comm (N : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    boxConv N f g n = boxConv N g f n := by
  unfold boxConv
  rw [boxConvOn_eq_filter, boxConvOn_eq_filter]
  refine Finset.sum_bij (fun a _ => n - a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    rcases ha with ⟨haI, han, hsub⟩
    have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp haI).1
    refine ⟨hsub, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) han) ha0, ?_⟩
    simpa [Nat.sub_sub_self han.le] using haI
  · intro a₁ ha₁ a₂ ha₂ heq
    have h₁ := (Finset.mem_filter.mp ha₁).2.1
    have h₂ := (Finset.mem_filter.mp ha₂).2.1
    omega
  · intro b hb
    rw [Finset.mem_filter] at hb
    rcases hb with ⟨hbI, hbn, hsub⟩
    have hb0 : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hbI).1
    refine ⟨n - b, Finset.mem_filter.mpr ⟨hsub, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hbn) hb0, ?_⟩, ?_⟩
    · simpa [Nat.sub_sub_self hbn.le] using hbI
    · exact Nat.sub_sub_self hbn.le
  · intro a ha
    have han := (Finset.mem_filter.mp ha).2.1
    rw [Nat.sub_sub_self han.le, mul_comm]

lemma boxConv_add_left (N : ℕ) (f₁ f₂ g : ℕ → ℝ) (n : ℕ) :
    boxConv N (fun a => f₁ a + f₂ a) g n = boxConv N f₁ g n + boxConv N f₂ g n := by
  unfold boxConv boxConvOn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma boxConv_sub_left (N : ℕ) (f₁ f₂ g : ℕ → ℝ) (n : ℕ) :
    boxConv N (fun a => f₁ a - f₂ a) g n = boxConv N f₁ g n - boxConv N f₂ g n := by
  unfold boxConv boxConvOn
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma boxConv_scale (N : ℕ) (c : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    boxConv N (fun a => c * f a) g n = c * boxConv N f g n := by
  unfold boxConv boxConvOn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> ring

lemma boxConv_mono_left {N : ℕ} {f₁ f₂ g : ℕ → ℝ} {n : ℕ}
    (hf : ∀ a ∈ winI N, f₁ a ≤ f₂ a) (hg : ∀ a ∈ winI N, 0 ≤ g a) :
    boxConv N f₁ g n ≤ boxConv N f₂ g n := by
  unfold boxConv boxConvOn
  refine Finset.sum_le_sum fun a ha => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (hf a ha) (hg (n - a) h.2)
  · exact le_rfl

lemma boxConv_abs_le (N : ℕ) (f₁ f₂ g : ℕ → ℝ) (n : ℕ) :
    |boxConv N f₁ g n - boxConv N f₂ g n| ≤
      boxConv N (fun a => |f₁ a - f₂ a|) (fun a => |g a|) n := by
  rw [← boxConv_sub_left]
  unfold boxConv boxConvOn
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split_ifs
  · rw [abs_mul]
  · simp

lemma realFourier_mul_eq_boxConvOn {I : Finset ℕ} {M : ℕ}
    (hI_pos : ∀ a ∈ I, 0 < a) (hI_le : ∀ a ∈ I, a ≤ M)
    (f g : ℕ → ℝ) (θ : ℝ) :
    realFourier I f θ * realFourier I g θ =
      ∑ n ∈ Finset.range (2 * M + 1), (boxConvOn I f g n : ℂ) * Ex ((n : ℝ) * θ) := by
  unfold realFourier
  rw [Finset.sum_mul]
  have h1 : ∀ a ∈ I, (f a : ℂ) * Ex (θ * (a : ℝ)) * (∑ b ∈ I, (g b : ℂ) * Ex (θ * (b : ℝ))) =
      ∑ n ∈ Finset.range (2 * M + 1),
        (if a < n ∧ n - a ∈ I then ((f a * g (n - a) : ℝ) : ℂ) else 0) * Ex ((n : ℝ) * θ) := by
    intro a ha
    rw [Finset.mul_sum]
    have hapos : 0 < a := hI_pos a ha
    have hale : a ≤ M := hI_le a ha
    have hinner : ∀ b ∈ I,
        (f a : ℂ) * Ex (θ * (a : ℝ)) * ((g b : ℂ) * Ex (θ * (b : ℝ))) =
          ∑ n ∈ Finset.range (2 * M + 1),
            (if a + b = n then ((f a * g b : ℝ) : ℂ) else 0) * Ex ((n : ℝ) * θ) := by
      intro b hb
      have hble : b ≤ M := hI_le b hb
      rw [Finset.sum_eq_single_of_mem (a + b) (Finset.mem_range.mpr (by omega))]
      · simp only [↓reduceIte, Complex.ofReal_mul]
        have hex : Ex (θ * (a : ℝ)) * Ex (θ * (b : ℝ)) = Ex (((a + b : ℕ) : ℝ) * θ) := by
          rw [← Ex_add]; congr 1; push_cast; ring
        calc ((f a : ℂ) * Ex (θ * (a : ℝ))) * ((g b : ℂ) * Ex (θ * (b : ℝ)))
            = ((f a : ℂ) * (g b : ℂ)) * (Ex (θ * (a : ℝ)) * Ex (θ * (b : ℝ))) := by ring
          _ = ((f a : ℂ) * (g b : ℂ)) * Ex (((a + b : ℕ) : ℝ) * θ) := by rw [hex]
      · intro n _ hne
        simp [hne.symm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcond : a < n ∧ n - a ∈ I
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn), Finset.sum_eq_single_of_mem (n - a) hcond.2]
      · have heq : a + (n - a) = n := by omega
        simp [heq]
      · intro b _ hne
        have : a + b ≠ n := by omega
        simp [this]
    · rw [ite_eq_right_iff.mpr (fun hy => absurd hy hcond), zero_mul]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : a + b ≠ n := by
        intro heq
        apply hcond
        have hbpos : 0 < b := hI_pos b hb
        refine ⟨by omega, ?_⟩
        simpa [show n - a = b by omega] using hb
      simp [hne]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold boxConvOn
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

lemma bessel_boxConvOn {I : Finset ℕ} {M : ℕ}
    (hI_pos : ∀ a ∈ I, 0 < a) (hI_le : ∀ a ∈ I, a ≤ M)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ≤ 2 * M)
    (f g : ℕ → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ θ : ℝ, ‖realFourier I f θ‖ ≤ B) :
    ∑ n ∈ S, (boxConvOn I f g n) ^ 2 ≤ B ^ 2 * ∑ b ∈ I, (g b) ^ 2 := by
  have hS_sub : S ⊆ Finset.range (2 * M + 1) := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hS n hn))
  have hsub_le : (∑ n ∈ S, (boxConvOn I f g n) ^ 2) ≤
      ∑ n ∈ Finset.range (2 * M + 1), ‖(boxConvOn I f g n : ℂ)‖ ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => sq_nonneg _)).trans' ?_
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hp1 := parseval (Finset.range (2 * M + 1)) (fun n => (boxConvOn I f g n : ℂ)) 0
  have hp2 := parseval I (fun b => (g b : ℂ)) 0
  have hpoint1 : ∀ t : ℝ,
      ‖∑ n ∈ Finset.range (2 * M + 1), (boxConvOn I f g n : ℂ) * Ex ((n : ℝ) * t)‖ ^ 2 =
        ‖realFourier I f t‖ ^ 2 * ‖realFourier I g t‖ ^ 2 := fun t => by
    have hmul := realFourier_mul_eq_boxConvOn hI_pos hI_le f g t
    have : (∑ n ∈ Finset.range (2 * M + 1), (boxConvOn I f g n : ℂ) * Ex ((n : ℝ) * t)) =
        realFourier I f t * realFourier I g t := hmul.symm
    rw [this, norm_mul, mul_pow]
  have hpoint2 : ∀ t : ℝ, ‖∑ b ∈ I, (g b : ℂ) * Ex ((b : ℝ) * t)‖ ^ 2 = ‖realFourier I g t‖ ^ 2 := fun t =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun b _ => by rw [mul_comm (b : ℝ) t])
  have heq1 : (fun t : ℝ =>
        ‖∑ n ∈ Finset.range (2 * M + 1), (boxConvOn I f g n : ℂ) * Ex ((n : ℝ) * t)‖ ^ 2) =
      (fun t : ℝ => ‖realFourier I f t‖ ^ 2 * ‖realFourier I g t‖ ^ 2) := funext hpoint1
  have heq2 : (fun t : ℝ => ‖∑ b ∈ I, (g b : ℂ) * Ex ((b : ℝ) * t)‖ ^ 2) =
      (fun t : ℝ => ‖realFourier I g t‖ ^ 2) := funext hpoint2
  rw [zero_add] at hp1 hp2
  rw [heq1] at hp1
  rw [heq2] at hp2
  have hnorm_g : (∑ b ∈ I, ‖(g b : ℂ)‖ ^ 2) = ∑ b ∈ I, (g b) ^ 2 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcont_f : Continuous (fun t : ℝ => ‖realFourier I f t‖ ^ 2) := by
    refine (Continuous.norm ?_).pow 2
    unfold realFourier
    exact continuous_finsetSum _ fun k _ =>
      Continuous.mul continuous_const (continuous_Ex.comp (continuous_id.mul continuous_const))
  have hcont_g : Continuous (fun t : ℝ => ‖realFourier I g t‖ ^ 2) := by
    refine (Continuous.norm ?_).pow 2
    unfold realFourier
    exact continuous_finsetSum _ fun k _ =>
      Continuous.mul continuous_const (continuous_Ex.comp (continuous_id.mul continuous_const))
  have hmono : ∫ t in (0 : ℝ)..1, ‖realFourier I f t‖ ^ 2 * ‖realFourier I g t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, B ^ 2 * ‖realFourier I g t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((hcont_f.mul hcont_g).intervalIntegrable 0 1)
      ((continuous_const.mul hcont_g).intervalIntegrable 0 1) fun t _ => ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf t) 2) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [← hnorm_g, ← hp2]
  exact hsub_le.trans (hp1 ▸ hmono)

theorem bessel_boxConv {N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Ioc N (2 * N))
    (f g : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ θ : ℝ, ‖realFourier (winI N) f θ‖ ≤ B) :
    ∑ n ∈ S, (boxConv N f g n) ^ 2 ≤ B ^ 2 * ∑ b ∈ winI N, (g b) ^ 2 := by
  exact bessel_boxConvOn
    (fun a ha => lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp ha).1)
    (fun a ha => (Finset.mem_Ioc.mp ha).2)
    S (fun n hn => by have := (Finset.mem_Ioc.mp (hS hn)).2; omega)
    f g hB hf

/-! ### Cramér Model on `R18` -/

def primes5 (Z : ℕ) : Finset ℕ := (Finset.Icc 5 Z).filter Nat.Prime

noncomputable def modelNorm5 (Z : ℕ) : ℝ :=
  (∏ p ∈ primes5 Z, (1 - (p : ℝ)⁻¹))⁻¹

noncomputable def cramer5 (Z n : ℕ) : ℝ :=
  if ∀ p ∈ primes5 Z, ¬ p ∣ n then modelNorm5 Z else 0

noncomputable def Y_cram (N : ℕ) : ℕ := Nat.ceil ((2 * (N : ℝ)) ^ (8 / 100000 : ℝ))
noncomputable def Z_cram (N : ℕ) : ℕ := Nat.ceil ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ))
noncomputable def z_chen (N : ℕ) : ℕ := Nat.ceil ((2 * (N : ℝ)) ^ (1 / 8 : ℝ))

noncomputable def pairModel (N c p : ℕ) : ℝ :=
  if p ∈ winI N ∧ Nat.ModEq 18 p c then
    3 * cramer5 (Z_cram N) p * cramer5 (Z_cram N) (p + 2)
  else 0

noncomputable def smallPairModel (N c p : ℕ) : ℝ :=
  if p ∈ winI N ∧ Nat.ModEq 18 p c then
    3 * cramer5 (Y_cram N) p * cramer5 (Y_cram N) (p + 2)
  else 0

noncomputable def F_chen (N c p : ℕ) : ℝ :=
  if p ∈ winI N ∧ Nat.ModEq 18 p c ∧ chenStar p ∧ ∀ q ∈ primes5 (Z_cram N), ¬ q ∣ p + 2 then
    Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
  else 0

lemma primes5_prime {Z p : ℕ} (hp : p ∈ primes5 Z) : Nat.Prime p ∧ 5 ≤ p ∧ p ≤ Z := by
  simp only [primes5, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨hp.2, hp.1.1, hp.1.2⟩

private lemma prod_ge_one_of_ge_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma prod_le_one_of_Icc {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod_nn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => (hs' x hx).1
    nlinarith [ha'.1, ha'.2, hprod_nn, ih hs']

private lemma prod_le_prod_of_subset_ge_one {α : Type*} (s t : Finset α) (hst : s ⊆ t) (f : α → ℝ)
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst, mul_comm]
  exact le_mul_of_one_le_right
    (Finset.prod_nonneg fun x hx => (zero_le_one.trans (hf x (hst hx))))
    (prod_ge_one_of_ge_one _ f fun x hx => hf x (Finset.mem_sdiff.mp hx).1)

private lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs0 : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
    have hsg : ∀ x ∈ s, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hs0 hsg)
      (Finset.prod_nonneg hs0) (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma modelNorm5_pos (Z : ℕ) : 0 < modelNorm5 Z := by
  unfold modelNorm5
  rw [inv_pos]
  refine Finset.prod_pos fun p hp => ?_
  have hp5 := (primes5_prime hp).2.1
  have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
  linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]

lemma modelNorm5_ge_one (Z : ℕ) : 1 ≤ modelNorm5 Z := by
  unfold modelNorm5
  rw [one_le_inv₀]
  · refine prod_le_one_of_Icc _ _ fun p hp => ?_
    have hp5 := (primes5_prime hp).2.1
    have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hpr), sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))⟩
  · refine Finset.prod_pos fun p hp => ?_
    have hp5 := (primes5_prime hp).2.1
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]

lemma modelNorm5_mono {Y Z : ℕ} (hYZ : Y ≤ Z) : modelNorm5 Y ≤ modelNorm5 Z := by
  unfold modelNorm5
  have hsub : primes5 Y ⊆ primes5 Z := fun p hp => by
    have h := primes5_prime hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.2.1, h.2.2.trans hYZ⟩, h.1⟩
  have hposY : 0 < ∏ p ∈ primes5 Y, (1 - (p : ℝ)⁻¹) := by
    simpa [modelNorm5] using modelNorm5_pos Y
  have hposZ : 0 < ∏ p ∈ primes5 Z, (1 - (p : ℝ)⁻¹) := by
    simpa [modelNorm5] using modelNorm5_pos Z
  have hmul : ∏ p ∈ primes5 Z, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ primes5 Y, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_sdiff hsub]
    refine mul_le_of_le_one_left hposY.le ?_
    refine prod_le_one_of_Icc _ _ fun p hp => ?_
    have hp5 := (primes5_prime (Finset.mem_sdiff.mp hp).1).2.1
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p))),
      sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))⟩
  exact inv_anti₀ hposZ hmul

lemma modelNorm5_le_prod_add_one (Z : ℕ) :
    modelNorm5 Z ≤ ∏ n ∈ Finset.Icc 1 Z, (1 + (n : ℝ)⁻¹) := by
  have heq : modelNorm5 Z = ∏ p ∈ primes5 Z, (1 + ((p : ℝ) - 1)⁻¹) := by
    unfold modelNorm5
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (primes5_prime hp).2.1
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [heq]
  have hsub : primes5 Z ⊆ Finset.Icc 2 Z := fun p hp => by
    have h := primes5_prime hp
    exact Finset.mem_Icc.mpr ⟨by omega, h.2.2⟩
  have hle1 : ∏ p ∈ primes5 Z, (1 + ((p : ℝ) - 1)⁻¹) ≤
      ∏ n ∈ Finset.Icc 2 Z, (1 + ((n : ℝ) - 1)⁻¹) := by
    refine prod_le_prod_of_subset_ge_one _ _ hsub _ fun n hn => ?_
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    linarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ n - 1)]
  refine hle1.trans ?_
  by_cases hZ2 : Z < 2
  · have he : Finset.Icc 2 Z = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he, Finset.prod_empty]
    exact prod_ge_one_of_ge_one _ _ fun n _ => le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _))
  · have hshift : (∏ n ∈ Finset.Icc 2 Z, (1 + ((n : ℝ) - 1)⁻¹)) =
        ∏ m ∈ Finset.Icc 1 (Z - 1), (1 + (m : ℝ)⁻¹) := by
      refine Finset.prod_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have hn2 := (Finset.mem_Icc.mp hn).1
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hshift]
    exact prod_le_prod_of_subset_ge_one _ _ (Finset.Icc_subset_Icc_right (Nat.sub_le Z 1)) _
      fun n _ => le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma prod_one_add_inv_Icc_eq (Z : ℕ) :
    (∏ n ∈ Finset.Icc 1 Z, (1 + (n : ℝ)⁻¹)) = (Z : ℝ) + 1 := by
  induction Z with
  | zero => simp
  | succ k ih =>
    have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.prod_insert (by simp), ih]
    push_cast
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]

lemma modelNorm5_le_add_one (Z : ℕ) : modelNorm5 Z ≤ (Z : ℝ) + 1 :=
  (modelNorm5_le_prod_add_one Z).trans_eq (prod_one_add_inv_Icc_eq Z)

lemma ev_const_mul_rpow_le (K : ℝ) {α β : ℝ} (hαβ : α < β) :
    ∀ᶠ N : ℕ in atTop, K * (N : ℝ) ^ α ≤ (N : ℝ) ^ β := by
  have hlim : Tendsto (fun x : ℝ => x ^ (β - α)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hαβ)
  filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (max K 1)),
    eventually_ge_atTop 1] with N hpow hN1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  calc K * (N : ℝ) ^ α ≤ (N : ℝ) ^ (β - α) * (N : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right ((le_max_left K 1).trans hpow) (Real.rpow_nonneg hNp.le _)
    _ = (N : ℝ) ^ β := by rw [← Real.rpow_add hNp, sub_add_cancel]

lemma modelNorm5_eventually_le_rpow {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (g : ℕ → ℕ)
    (hg : ∀ᶠ N : ℕ in atTop, (g N : ℝ) ≤ (N : ℝ) ^ α) :
    ∀ᶠ N : ℕ in atTop, modelNorm5 (g N) ≤ (N : ℝ) ^ β := by
  filter_upwards [hg, ev_const_mul_rpow_le 2 hαβ, eventually_ge_atTop 2] with N hgN hpow hN2
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have ha1 : (1 : ℝ) ≤ (N : ℝ) ^ α := Real.one_le_rpow h1 hα
  calc modelNorm5 (g N) ≤ (g N : ℝ) + 1 := modelNorm5_le_add_one (g N)
    _ ≤ (N : ℝ) ^ α + 1 := by linarith
    _ ≤ 2 * (N : ℝ) ^ α := by linarith [ha1]
    _ ≤ (N : ℝ) ^ β := hpow

lemma cramer5_bounds (Z n : ℕ) : 0 ≤ cramer5 Z n ∧ cramer5 Z n ≤ modelNorm5 Z := by
  unfold cramer5
  split_ifs
  · exact ⟨(modelNorm5_pos Z).le, le_rfl⟩
  · exact ⟨le_rfl, (modelNorm5_pos Z).le⟩

/-! ### Band Mask and Middle Sums -/

def midPrimes5 (Y Z : ℕ) : Finset ℕ := (Finset.Ioc Y Z).filter (fun p => 5 ≤ p ∧ Nat.Prime p)

noncomputable def midScale5 (S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (1 - (p : ℝ)⁻¹))⁻¹

noncomputable def bandMask5 (Y Z n : ℕ) : ℝ :=
  midScale5 (midPrimes5 Y Z) * (if ∀ p ∈ midPrimes5 Y Z, ¬ p ∣ n then 1 else 0)

def midSubsets (Y Z k : ℕ) : Finset (Finset ℕ) :=
  (midPrimes5 Y Z).powerset.filter (fun s => s.card ≤ k)

def midSupport5 (Y Z k : ℕ) : Finset ℕ :=
  (midSubsets Y Z k).image (fun s => ∏ p ∈ s, p)

noncomputable def midSign5 (d : ℕ) : ℝ :=
  if Even d.primeFactors.card then 1 else -1

noncomputable def middleSum5 (Y Z k shift n : ℕ) : ℝ :=
  ∑ d ∈ midSupport5 Y Z k, if d ∣ n + shift then midSign5 d else 0

noncomputable def middleMean5 (Y Z k : ℕ) : ℝ :=
  ∑ d ∈ midSupport5 Y Z k, midSign5 d / (d : ℝ)

lemma midPrimes5_prime {Y Z p : ℕ} (hp : p ∈ midPrimes5 Y Z) :
    Y < p ∧ p ≤ Z ∧ 5 ≤ p ∧ Nat.Prime p := by
  simp only [midPrimes5, Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

lemma midScale5_pos (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) : 0 < midScale5 S := by
  unfold midScale5
  rw [inv_pos]
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
  linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]

lemma cramer5_band_product {Y Z : ℕ} (hYZ : Y ≤ Z) (n : ℕ) :
    cramer5 Z n = cramer5 Y n * bandMask5 Y Z n := by
  have hsub : primes5 Y ⊆ primes5 Z := fun p hp => by
    have h := primes5_prime hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.2.1, h.2.2.trans hYZ⟩, h.1⟩
  have hsdiff : primes5 Z \ primes5 Y = midPrimes5 Y Z := by
    ext p
    simp only [Finset.mem_sdiff, primes5, midPrimes5, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h5, hpZ⟩, hpr⟩, hnot⟩
      have hpY : Y < p := by
        by_contra hle
        exact hnot ⟨⟨h5, Nat.le_of_not_lt hle⟩, hpr⟩
      exact ⟨⟨hpY, hpZ⟩, h5, hpr⟩
    · rintro ⟨⟨hpY, hpZ⟩, h5, hpr⟩
      exact ⟨⟨⟨h5, hpZ⟩, hpr⟩, fun h => absurd h.1.2 (not_le_of_gt hpY)⟩
  have hscale : modelNorm5 Z = modelNorm5 Y * midScale5 (midPrimes5 Y Z) := by
    unfold modelNorm5 midScale5
    rw [← hsdiff, ← mul_inv, mul_comm (∏ p ∈ primes5 Y, _), ← Finset.prod_sdiff hsub]
  have hiff : (∀ p ∈ primes5 Z, ¬ p ∣ n) ↔
      (∀ p ∈ primes5 Y, ¬ p ∣ n) ∧ (∀ p ∈ midPrimes5 Y Z, ¬ p ∣ n) := by
    rw [← hsdiff]
    constructor
    · intro h
      exact ⟨fun p hp => h p (hsub hp), fun p hp => h p (Finset.mem_sdiff.mp hp).1⟩
    · rintro ⟨h1, h2⟩ p hp
      by_cases hpY : p ∈ primes5 Y
      · exact h1 p hpY
      · exact h2 p (Finset.mem_sdiff.mpr ⟨hp, hpY⟩)
  unfold cramer5 bandMask5
  split_ifs <;> simp_all

lemma elementary_inv_sub_one_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) (k : ℕ) :
    (∑ s ∈ S.powersetCard k, ∏ p ∈ s, ((p : ℝ) - 1)⁻¹) ≤ (midScale5 S) ^ 2 / (2 : ℝ) ^ k := by
  have hpos : ∀ p ∈ S, 0 < ((p : ℝ) - 1)⁻¹ := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact inv_pos.mpr h1
  have hid : ∏ p ∈ S, (1 + 2 * ((p : ℝ) - 1)⁻¹) =
      ∑ s ∈ S.powerset, (2 : ℝ) ^ s.card * ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hterm : (2 : ℝ) ^ k * (∑ s ∈ S.powersetCard k, ∏ p ∈ s, ((p : ℝ) - 1)⁻¹) ≤
      ∏ p ∈ S, (1 + 2 * ((p : ℝ) - 1)⁻¹) := by
    rw [hid, Finset.mul_sum]
    have hsub : S.powersetCard k ⊆ S.powerset := fun s hs =>
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s hs _ => ?_)).trans' ?_
    · refine mul_nonneg (pow_nonneg (by norm_num) _) (Finset.prod_nonneg fun p hp => ?_)
      exact (hpos p ((Finset.mem_powerset.mp hs) hp)).le
    · refine Finset.sum_le_sum fun s hs => ?_
      rw [(Finset.mem_powersetCard.mp hs).2]
  have hprod : ∏ p ∈ S, (1 + 2 * ((p : ℝ) - 1)⁻¹) ≤ (midScale5 S) ^ 2 := by
    have heq : midScale5 S = ∏ p ∈ S, (1 + ((p : ℝ) - 1)⁻¹) := by
      unfold midScale5
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS p hp
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [heq, ← Finset.prod_pow]
    refine prod_le_prod_nonneg S _ _ (fun p hp => by have := (hpos p hp).le; linarith) fun p hp => ?_
    have := (hpos p hp).le
    nlinarith [sq_nonneg ((p : ℝ) - 1)⁻¹]
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hterm.trans hprod

private lemma prod_primes_dvd_of_forall_dvd {s : Finset ℕ} {m : ℕ}
    (hpr : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s)) (ih hs_pr fun p hp => hd p (Finset.mem_insert_of_mem hp))

private lemma bonferroni_choose_sum_succ (m k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose (m + 1) j : ℝ)) =
      (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ m k, Nat.cast_add, mul_add]
    rw [pow_succ (-1 : ℝ) k]
    ring

private lemma bonferroni_choose_sum_zero (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
  rw [Finset.sum_range_succ']
  simp

lemma middle_point_bounds (Y Z K shift n : ℕ) :
    midScale5 (midPrimes5 Y Z) * middleSum5 Y Z (2 * K + 1) shift n ≤ bandMask5 Y Z (n + shift) ∧
      bandMask5 Y Z (n + shift) ≤ midScale5 (midPrimes5 Y Z) * middleSum5 Y Z (2 * K) shift n := by
  let S := midPrimes5 Y Z
  let M := midScale5 S
  have hS_pos : ∀ p ∈ S, 2 ≤ p := fun p hp => by have := (midPrimes5_prime hp).2.2.1; omega
  have hM : 0 ≤ M := (midScale5_pos S hS_pos).le
  let P := S.filter (fun p => p ∣ n + shift)
  have h_bij : ∀ k : ℕ, middleSum5 Y Z k shift n =
      ∑ s ∈ P.powerset.filter (fun s => s.card ≤ k), (-1 : ℝ) ^ s.card := by
    intro k
    unfold middleSum5 midSupport5
    rw [Finset.sum_image]
    · have hid : ∀ s ∈ midSubsets Y Z k,
          (if (∏ p ∈ s, p) ∣ n + shift then midSign5 (∏ p ∈ s, p) else 0) =
            if s ∈ P.powerset.filter (fun s => s.card ≤ k) then (-1 : ℝ) ^ s.card else 0 := by
        intro s hs
        have hsS : s ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
        have hsk : s.card ≤ k := (Finset.mem_filter.mp hs).2
        have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (midPrimes5_prime (hsS hp)).2.2.2
        have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hpr
        have hdvd : ((∏ p ∈ s, p) ∣ n + shift) ↔ s ⊆ P := by
          constructor
          · intro h p hp
            exact Finset.mem_filter.mpr ⟨hsS hp, (Finset.dvd_prod_of_mem _ hp).trans h⟩
          · intro hsub
            exact prod_primes_dvd_of_forall_dvd hpr fun p hp => (Finset.mem_filter.mp (hsub hp)).2
        have hsign : midSign5 (∏ p ∈ s, p) = (-1 : ℝ) ^ s.card := by
          unfold midSign5
          rw [hpf]
          by_cases hev : Even s.card
          · simp [hev, hev.neg_one_pow]
          · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
        by_cases hsubP : s ⊆ P
        · have hmem : s ∈ P.powerset.filter (fun s => s.card ≤ k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubP, hsk⟩
          simp [hdvd.mpr hsubP, hmem, hsign]
        · have hnot : s ∉ P.powerset.filter (fun s => s.card ≤ k) := fun hm =>
            hsubP (Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1)
          simp [mt hdvd.mp hsubP, hnot]
      rw [Finset.sum_congr rfl hid, ← Finset.sum_filter]
      congr 1
      ext s
      simp only [Finset.mem_filter, midSubsets, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_, _⟩, hs⟩; exact hs
      · rintro ⟨hs1, hs2⟩
        exact ⟨⟨hs1.trans (Finset.filter_subset _ _), hs2⟩, hs1, hs2⟩
    · intro s hs t ht heq
      have hps := Nat.primeFactors_prod fun p hp =>
        (midPrimes5_prime (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hp)).2.2.2
      have hpt := Nat.primeFactors_prod fun p hp =>
        (midPrimes5_prime (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 hp)).2.2.2
      dsimp only at heq
      rw [← hps, ← hpt, heq]
  have h_sum_choose : ∀ k : ℕ,
      (∑ s ∈ P.powerset.filter (fun s => s.card ≤ k), (-1 : ℝ) ^ s.card) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose P.card j : ℝ) := by
    intro k
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfilt : (P.powerset.filter (fun s => s.card ≤ k)).filter (fun s => s.card = j) =
          P.powersetCard j := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hs, _⟩, rfl⟩; exact ⟨hs, rfl⟩
        · rintro ⟨hs, rfl⟩; exact ⟨⟨hs, hj_le⟩, rfl⟩
      rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]),
        Finset.sum_const, nsmul_eq_mul, hfilt, Finset.card_powersetCard, mul_comm]
    · intro s hs
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
  have hind : (if ∀ p ∈ S, ¬ p ∣ n + shift then (1 : ℝ) else 0) =
      if P.card = 0 then 1 else 0 := by
    have hiff_empty : (∀ p ∈ S, ¬ p ∣ n + shift) ↔ P.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      simp [P]
    simp only [hiff_empty]
  unfold bandMask5
  dsimp only [S] at M hM P hind ⊢
  rw [hind, h_bij (2 * K + 1), h_bij (2 * K), h_sum_choose (2 * K + 1), h_sum_choose (2 * K)]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hM, mul_le_mul_of_nonneg_left ?_ hM⟩
  · cases hPc : P.card with
    | zero => rw [bonferroni_choose_sum_zero]; simp
    | succ m =>
      rw [bonferroni_choose_sum_succ m (2 * K + 1),
        Odd.neg_one_pow (⟨K, rfl⟩ : Odd (2 * K + 1))]
      simp only [Nat.succ_ne_zero, ↓reduceIte, neg_one_mul]
      linarith [show (0 : ℝ) ≤ Nat.choose m (2 * K + 1) by positivity]
  · cases hPc : P.card with
    | zero => rw [bonferroni_choose_sum_zero]; simp
    | succ m =>
      rw [bonferroni_choose_sum_succ m (2 * K),
        Even.neg_one_pow (⟨K, by ring⟩ : Even (2 * K))]
      simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul]
      positivity

private lemma elemSym_insert {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) (w : ℕ → ℝ) (j : ℕ) :
    (∑ s ∈ (insert a S).powersetCard (j + 1), ∏ p ∈ s, w p) =
      (∑ s ∈ S.powersetCard (j + 1), ∏ p ∈ s, w p) +
        w a * (∑ s ∈ S.powersetCard j, ∏ p ∈ s, w p) := by
  have hpart : (insert a S).powersetCard (j + 1) =
      S.powersetCard (j + 1) ∪ (S.powersetCard j).image (insert a) := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hs_sub, hsc⟩
      by_cases has : a ∈ s
      · right
        refine ⟨s.erase a, ⟨fun x hx => ?_, ?_⟩, Finset.insert_erase has⟩
        · have hx' := Finset.mem_erase.mp hx
          exact (Finset.mem_insert.mp (hs_sub hx'.2)).resolve_left hx'.1
        · rw [Finset.card_erase_of_mem has, hsc]; simp
      · left
        exact ⟨fun x hx => (Finset.mem_insert.mp (hs_sub hx)).resolve_left (fun h => has (h ▸ hx)), hsc⟩
    · rintro (⟨hs, hsc⟩ | ⟨t, ⟨ht, htc⟩, rfl⟩)
      · exact ⟨hs.trans (Finset.subset_insert a S), hsc⟩
      · have hat : a ∉ t := fun h => ha (ht h)
        exact ⟨Finset.insert_subset_insert a ht, by rw [Finset.card_insert_of_notMem hat, htc]⟩
  have hdisj : Disjoint (S.powersetCard (j + 1)) ((S.powersetCard j).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
    exact ha ((Finset.mem_powersetCard.mp hs1).1 (Finset.mem_insert_self a t))
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
    rw [Finset.prod_insert hat]
  · intro t₁ ht₁ t₂ ht₂ heq
    have ha1 : a ∉ t₁ := fun h => ha ((Finset.mem_powersetCard.mp ht₁).1 h)
    have ha2 : a ∉ t₂ := fun h => ha ((Finset.mem_powersetCard.mp ht₂).1 h)
    have h1 := congrArg (fun s => Finset.erase s a) heq
    simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1

private lemma bonferroni_elem_tail (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1) :
    ∀ k : ℕ,
      let trunc := ∑ j ∈ Finset.range (min k S.card + 1), (-1 : ℝ) ^ j * ∑ s ∈ S.powersetCard j, ∏ p ∈ s, w p
      let prod := ∏ p ∈ S, (1 - w p)
      let tail := ∑ s ∈ S.powersetCard (k + 1), ∏ p ∈ s, w p
      0 ≤ (-1 : ℝ) ^ k * (trunc - prod) ∧ (-1 : ℝ) ^ k * (trunc - prod) ≤ tail := by
  induction S using Finset.induction with
  | empty =>
    intro k
    have hE : (∅ : Finset ℕ).powersetCard (k + 1) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    simp [hE]
  | @insert a S ha ih =>
    intro k
    have ha_w := hw a (Finset.mem_insert_self a S)
    have hS_w : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1 := fun p hp => hw p (Finset.mem_insert_of_mem hp)
    let E := fun (U : Finset ℕ) (j : ℕ) => ∑ s ∈ U.powersetCard j, ∏ p ∈ s, w p
    have hT_eq : ∀ (U : Finset ℕ) (m : ℕ),
        (∑ j ∈ Finset.range (min m U.card + 1), (-1 : ℝ) ^ j * E U j) =
          ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * E U j := by
      intro U m
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) fun j hj hnot => ?_
      rw [Finset.mem_range] at hj hnot
      have hj_gt : U.card < j := by omega
      simp [E, Finset.powersetCard_eq_empty.mpr hj_gt]
    dsimp only
    rw [hT_eq (insert a S) k]
    cases k with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, E]
      have hE0 : (∑ s ∈ (insert a S).powersetCard 0, ∏ p ∈ s, w p) = 1 := by simp
      rw [hE0, Finset.prod_insert ha]
      have hP0 : 0 ≤ ∏ p ∈ S, (1 - w p) := Finset.prod_nonneg fun p hp => by linarith [(hS_w p hp).2]
      have hP1 : ∏ p ∈ S, (1 - w p) ≤ 1 := prod_le_one_of_Icc _ _ fun p hp =>
        ⟨by linarith [(hS_w p hp).2], by linarith [(hS_w p hp).1]⟩
      have ih0 := ih hS_w 0
      dsimp only at ih0
      rw [hT_eq S 0] at ih0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at ih0
      have hES0 : E S 0 = 1 := by simp [E]
      rw [hES0] at ih0
      have hE1 : (∑ s ∈ (insert a S).powersetCard 1, ∏ p ∈ s, w p) =
          (∑ s ∈ S.powersetCard 1, ∏ p ∈ s, w p) + w a := by
        have := elemSym_insert ha w 0
        simpa using this
      rw [hE1]
      refine ⟨?_, ?_⟩
      · nlinarith [ha_w.1, ha_w.2]
      · nlinarith [ha_w.1, ha_w.2]
    | succ k =>
      have hsplit : (∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * E (insert a S) j) =
          (∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * E S j) -
            w a * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * E S j) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun j => (-1 : ℝ) ^ j * E S j)]
        have hE0_ins : (-1 : ℝ) ^ 0 * E (insert a S) 0 = 1 := by simp [E]
        have hE0_S : (-1 : ℝ) ^ 0 * E S 0 = 1 := by simp [E]
        rw [hE0_ins, hE0_S]
        have hrow : ∀ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ (j + 1) * E (insert a S) (j + 1) =
              (-1 : ℝ) ^ (j + 1) * E S (j + 1) - w a * ((-1 : ℝ) ^ j * E S j) := by
          intro j _
          have hi := elemSym_insert ha w j
          change E (insert a S) (j + 1) = E S (j + 1) + w a * E S j at hi
          rw [hi, pow_succ (-1 : ℝ) j]
          ring
        rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      change 0 ≤ (-1 : ℝ) ^ (k + 1) * ((∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * E (insert a S) j) -
          ∏ p ∈ insert a S, (1 - w p)) ∧
        (-1 : ℝ) ^ (k + 1) * ((∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * E (insert a S) j) -
          ∏ p ∈ insert a S, (1 - w p)) ≤ E (insert a S) (k + 1 + 1)
      rw [hsplit, Finset.prod_insert ha]
      have hdiff_id : (∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * E S j) -
            w a * (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * E S j) -
            (1 - w a) * ∏ p ∈ S, (1 - w p) =
          ((∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * E S j) - ∏ p ∈ S, (1 - w p)) -
            w a * ((∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * E S j) - ∏ p ∈ S, (1 - w p)) := by ring
      rw [hdiff_id, mul_sub]
      have ih_succ := ih hS_w (k + 1)
      have ih_k := ih hS_w k
      dsimp only at ih_succ ih_k
      rw [hT_eq S (k + 1)] at ih_succ
      rw [hT_eq S k] at ih_k
      have hstep : (-1 : ℝ) ^ (k + 1) *
            ((∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * E S j) - ∏ p ∈ S, (1 - w p)) -
            (-1 : ℝ) ^ (k + 1) *
              (w a * ((∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * E S j) - ∏ p ∈ S, (1 - w p))) =
          ((-1 : ℝ) ^ (k + 1) *
              ((∑ j ∈ Finset.range (k + 1 + 1), (-1 : ℝ) ^ j * E S j) - ∏ p ∈ S, (1 - w p))) +
            w a * ((-1 : ℝ) ^ k *
              ((∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * E S j) - ∏ p ∈ S, (1 - w p))) := by
        rw [pow_succ (-1 : ℝ) k]; ring
      rw [hstep]
      have hE_ins : E (insert a S) (k + 1 + 1) = E S (k + 1 + 1) + w a * E S (k + 1) :=
        elemSym_insert ha w (k + 1)
      rw [hE_ins]
      refine ⟨add_nonneg ih_succ.1 (mul_nonneg ha_w.1 ih_k.1), ?_⟩
      exact add_le_add ih_succ.2 (mul_le_mul_of_nonneg_left ih_k.2 ha_w.1)

lemma middle_unrestricted_mean (Y Z k : ℕ) :
    let S := midPrimes5 Y Z
    let M := midScale5 S
    |M * middleMean5 Y Z k - 1| ≤ M ^ 3 / (2 : ℝ) ^ (k + 1) := by
  classical
  let S := midPrimes5 Y Z
  let M := midScale5 S
  have hS_pos : ∀ p ∈ S, 2 ≤ p := fun p hp => by have := (midPrimes5_prime hp).2.2.1; omega
  have hM : 0 < M := midScale5_pos S hS_pos
  have hprod : M * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = 1 := by
    dsimp only [M, midScale5]
    rw [inv_mul_cancel₀]
    refine (Finset.prod_pos fun p hp => ?_).ne'
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS_pos p hp
    linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)]
  have hmean_eq : middleMean5 Y Z k =
      ∑ j ∈ Finset.range (min k S.card + 1), (-1 : ℝ) ^ j * ∑ s ∈ S.powersetCard j, ∏ p ∈ s, (p : ℝ)⁻¹ := by
    unfold middleMean5 midSupport5
    rw [Finset.sum_image]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (min k S.card + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj) |>.trans (min_le_left _ _)
        have hfilt : (midSubsets Y Z k).filter (fun s => s.card = j) = S.powersetCard j := by
          ext s; simp only [midSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hs, _⟩, rfl⟩; exact ⟨hs, rfl⟩
          · rintro ⟨hs, rfl⟩; exact ⟨⟨hs, hj_le⟩, rfl⟩
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp =>
          (midPrimes5_prime ((Finset.mem_powersetCard.mp hs).1 hp)).2.2.2
        have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hpr
        unfold midSign5
        rw [hpf, (Finset.mem_powersetCard.mp hs).2, Nat.cast_prod, div_eq_mul_inv, Finset.prod_inv_distrib]
        by_cases hev : Even j
        · simp [hev, hev.neg_one_pow]
        · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
      · intro s hs
        have hs1 := (Finset.mem_filter.mp hs).1
        have hsc := Finset.card_le_card (Finset.mem_powerset.mp hs1)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min (Finset.mem_filter.mp hs).2 hsc))
    · intro s hs t ht heq
      have hps := Nat.primeFactors_prod fun p hp =>
        (midPrimes5_prime (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hp)).2.2.2
      have hpt := Nat.primeFactors_prod fun p hp =>
        (midPrimes5_prime (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 hp)).2.2.2
      dsimp only at heq
      rw [← hps, ← hpt, heq]
  have hbonf := bonferroni_elem_tail S (fun p => (p : ℝ)⁻¹) (fun p hp =>
    ⟨inv_nonneg.mpr (Nat.cast_nonneg _), inv_le_one_of_one_le₀ (by exact_mod_cast (by have := hS_pos p hp; omega : 1 ≤ p))⟩) k
  dsimp only at hbonf
  rw [← hmean_eq] at hbonf
  have hdiff : |middleMean5 Y Z k - ∏ p ∈ S, (1 - (p : ℝ)⁻¹)| ≤
      ∑ s ∈ S.powersetCard (k + 1), ∏ p ∈ s, (p : ℝ)⁻¹ := by
    have habs : |(-1 : ℝ) ^ k * (middleMean5 Y Z k - ∏ p ∈ S, (1 - (p : ℝ)⁻¹))| =
        |middleMean5 Y Z k - ∏ p ∈ S, (1 - (p : ℝ)⁻¹)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs, abs_of_nonneg hbonf.1]
    exact hbonf.2
  have hle_elem : (∑ s ∈ S.powersetCard (k + 1), ∏ p ∈ s, (p : ℝ)⁻¹) ≤
      ∑ s ∈ S.powersetCard (k + 1), ∏ p ∈ s, ((p : ℝ) - 1)⁻¹ := by
    refine Finset.sum_le_sum fun s hs => ?_
    refine prod_le_prod_nonneg s _ _ (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hS_pos p ((Finset.mem_powersetCard.mp hs).1 hp)
    exact inv_anti₀ (by linarith) (by linarith)
  have htail := hle_elem.trans (elementary_inv_sub_one_le S hS_pos (k + 1))
  calc |M * middleMean5 Y Z k - 1|
      = |M * (middleMean5 Y Z k - ∏ p ∈ S, (1 - (p : ℝ)⁻¹))| := by
          rw [mul_sub, hprod]
    _ = M * |middleMean5 Y Z k - ∏ p ∈ S, (1 - (p : ℝ)⁻¹)| := by
          rw [abs_mul, abs_of_pos hM]
    _ ≤ M * (M ^ 2 / (2 : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left (hdiff.trans htail) hM.le
    _ = M ^ 3 / (2 : ℝ) ^ (k + 1) := by ring

/-! ## Part B1: Singular Series Upper Bound, Pre-Sieve Spec, and Middle Band Fourier Bound -/

def corrPrimes5 (n : ℕ) : Finset ℕ :=
  (n * (n + 2) * (n + 4)).primeFactors.filter (5 ≤ ·)

noncomputable def paperSeries5 (n : ℕ) : ℝ :=
  ∏ p ∈ corrPrimes5 n, (1 + 4 / ((p : ℝ) - 4))

lemma paperSeries5_ge_one (n : ℕ) : 1 ≤ paperSeries5 n := by
  unfold paperSeries5
  refine prod_ge_one_of_ge_one _ _ fun p hp => ?_
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  have hp4 : 0 < (p : ℝ) - 4 := by linarith
  linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp4.le]

lemma paperSeries5_le_divisors_cube {n : ℕ} (hn : 0 < n) :
    paperSeries5 n ≤ (((n * (n + 2) * (n + 4)).divisors.card : ℝ)) ^ 3 := by
  let M := n * (n + 2) * (n + 4)
  have hM0 : M ≠ 0 := by positivity
  have hterm : paperSeries5 n ≤ ∏ _p ∈ corrPrimes5 n, (8 : ℝ) := by
    unfold paperSeries5
    refine prod_le_prod_nonneg _ _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have : 0 < (p : ℝ) - 4 := by linarith
      positivity
    · have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      have hp4 : 1 ≤ (p : ℝ) - 4 := by linarith
      have : 4 / ((p : ℝ) - 4) ≤ 4 := div_le_self (by norm_num) hp4
      linarith
  have h8 : (∏ _p ∈ corrPrimes5 n, (8 : ℝ)) = (2 ^ (corrPrimes5 n).card : ℝ) ^ 3 := by
    rw [Finset.prod_const, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hsub : (corrPrimes5 n).powerset.image (fun s => ∏ p ∈ s, p) ⊆ M.divisors := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    have hs_sub := Finset.mem_powerset.mp hs
    refine Nat.mem_divisors.mpr ⟨?_, hM0⟩
    refine prod_primes_dvd_of_forall_dvd (fun p hp => ?_) (fun p hp => ?_)
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hs_sub hp)).1
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hs_sub hp)).1
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (corrPrimes5 n).powerset := by
    intro s hs t ht heq
    have hps := Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ((Finset.mem_powerset.mp hs) hp)).1
    have hpt := Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ((Finset.mem_powerset.mp ht) hp)).1
    dsimp only at heq
    rw [← hps, ← hpt, heq]
  have hcard : 2 ^ (corrPrimes5 n).card ≤ M.divisors.card := by
    calc 2 ^ (corrPrimes5 n).card = (corrPrimes5 n).powerset.card := (Finset.card_powerset _).symm
      _ = ((corrPrimes5 n).powerset.image (fun s => ∏ p ∈ s, p)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ M.divisors.card := Finset.card_le_card hsub
  have h2r : (2 ^ (corrPrimes5 n).card : ℝ) ≤ (M.divisors.card : ℝ) := by exact_mod_cast hcard
  refine hterm.trans (h8 ▸ ?_)
  exact pow_le_pow_left₀ (by positivity) h2r 3

structure PreSieveSpec (Y : ℕ) where
  D_lim : ℕ
  D_lim_pos : 0 < D_lim
  supp : Bool → Finset ℕ
  wt : Bool → ℕ → ℝ
  supp_props : ∀ t d, d ∈ supp t →
    1 ≤ d ∧ d ≤ D_lim ∧ Squarefree d ∧ (∀ p ∈ d.primeFactors, p ∈ primes5 Y)
  wt_abs_le : ∀ t d, d ∈ supp t → t = true → |wt t d| ≤ 1
  sandwich : ∀ n, 0 < n →
    (∑ d ∈ supp false, if d ∣ n then wt false d else 0) ≤
      (if ∀ p ∈ primes5 Y, ¬ p ∣ n then (1 : ℝ) else 0) ∧
    (if ∀ p ∈ primes5 Y, ¬ p ∣ n then (1 : ℝ) else 0) ≤
      (∑ d ∈ supp true, if d ∣ n then wt true d else 0)
  main_upper : ∑ d ∈ supp true, wt true d / (d : ℝ) ≤ (1 + 1 / (10 : ℝ) ^ 13) * (modelNorm5 Y)⁻¹

noncomputable def preSieve5 {Y : ℕ} (ps : PreSieveSpec Y) (t : Bool) (n : ℕ) : ℝ :=
  modelNorm5 Y * ∑ d ∈ ps.supp t, if d ∣ n then ps.wt t d else 0

lemma preSieve5_sandwich {Y : ℕ} (ps : PreSieveSpec Y) {n : ℕ} (hn : 0 < n) :
    preSieve5 ps false n ≤ cramer5 Y n ∧ cramer5 Y n ≤ preSieve5 ps true n := by
  have hs := ps.sandwich n hn
  have hM := (modelNorm5_pos Y).le
  unfold preSieve5 cramer5
  split_ifs at hs ⊢ with h
  · constructor
    · exact (mul_le_mul_of_nonneg_left hs.1 hM).trans (by rw [mul_one])
    · calc modelNorm5 Y = modelNorm5 Y * 1 := (mul_one _).symm
        _ ≤ modelNorm5 Y * ∑ d ∈ ps.supp true, if d ∣ n then ps.wt true d else 0 :=
            mul_le_mul_of_nonneg_left hs.2 hM
  · exact ⟨mul_nonpos_of_nonneg_of_nonpos hM hs.1, mul_nonneg hM hs.2⟩

lemma preSieve5_abs_le {Y : ℕ} (ps : PreSieveSpec Y) {t : Bool} (ht : t = true) (n : ℕ) :
    |preSieve5 ps t n| ≤ modelNorm5 Y * (ps.supp t).card := by
  unfold preSieve5
  rw [abs_mul, abs_of_pos (modelNorm5_pos Y)]
  refine mul_le_mul_of_nonneg_left ?_ (modelNorm5_pos Y).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ ps.supp t, |if d ∣ n then ps.wt t d else 0|
      ≤ ∑ _d ∈ ps.supp t, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        split_ifs
        · exact ps.wt_abs_le t d hd ht
        · norm_num
    _ = ((ps.supp t).card : ℝ) := by simp

/-! ### Middle Band Fourier Removal (Uniform over `θ : ℝ`) -/

noncomputable def middleProgression (q d z n : ℕ) : ℂ :=
  (if n ≡ z [MOD q * d] then 1 else 0) - (if n ≡ z [MOD q] then 1 else 0) / (d : ℂ)

private lemma mod_indicator_fourier {K : ℕ} (hK : 0 < K) (z n : ℕ) :
    (if n ≡ z [MOD K] then (1 : ℂ) else 0) =
      (∑ j ∈ Finset.range K, Ex ((z : ℝ) * ((j : ℝ) / K)) * Ex (-((n : ℝ) * ((j : ℝ) / K)))) / (K : ℂ) := by
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have heq : (∑ j ∈ Finset.range K, Ex ((z : ℝ) * ((j : ℝ) / K)) * Ex (-((n : ℝ) * ((j : ℝ) / K)))) =
      ∑ j ∈ Finset.range K, (Ex (((z : ℝ) - n) / K)) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Ex_add]
    unfold Ex
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [heq]
  by_cases hmod : n ≡ z [MOD K]
  · simp only [hmod, ↓reduceIte]
    have h1 : Ex (((z : ℝ) - n) / K) = 1 := by
      have hzm : (z : ℤ) ≡ (n : ℤ) [ZMOD (K : ℤ)] := Int.natCast_modEq_iff.mpr hmod.symm
      have hdvd : (K : ℤ) ∣ (n : ℤ) - z := Int.modEq_iff_dvd.mp hzm
      rcases hdvd with ⟨m, hm⟩
      have hreal : ((z : ℝ) - n) / K = (-m : ℤ) := by
        have hm' : (z : ℝ) - n = (K : ℝ) * ((-m : ℤ) : ℝ) := by
          push_cast; linarith [show (n : ℝ) - z = K * m by exact_mod_cast hm]
        rw [hm', mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hK.ne')]
      rw [hreal]
      exact Ex_int (-m)
    rw [h1]
    simp [div_self hKc]
  · simp only [hmod, ↓reduceIte]
    have hne1 : Ex (((z : ℝ) - n) / K) ≠ 1 := by
      intro h1
      apply hmod
      unfold Ex at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have h2 : (((z : ℝ) - n) / K : ℂ) = (m : ℂ) := by
        have hm' : ((2 * Real.pi * (((z : ℝ) - n) / K) : ℝ) : ℂ) * Complex.I = (m : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
          simpa [mul_assoc] using hm
        have hm'' : (((z : ℝ) - n) / K : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) = (m : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by
          push_cast at hm' ⊢
          linear_combination hm'
        exact mul_right_cancel₀ hpi hm''
      have hreal : ((z : ℝ) - n) / K = (m : ℝ) := by
        exact_mod_cast h2
      have hdz : (z : ℤ) - n = (K : ℤ) * m := by
        have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
        have : (z : ℝ) - n = (K : ℝ) * (m : ℝ) := by
          rw [← hreal]; field_simp [hKr]
        exact_mod_cast this
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨m, hdz⟩)
    rw [geom_sum_eq hne1]
    have hpow : Ex (((z : ℝ) - n) / K) ^ K = 1 := by
      unfold Ex
      rw [← Complex.exp_nat_mul]
      have hmul : (K : ℂ) * ((((2 * Real.pi * (((z : ℝ) - n) / K) : ℝ) : ℂ) * Complex.I)) =
          ((2 * Real.pi * ((z : ℤ) - n : ℤ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        have hKc' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
        field_simp [hKc']
      rw [hmul]
      exact Ex_int ((z : ℤ) - n)
    rw [hpow, sub_self, zero_div, zero_div]

private lemma centered_residue_fourier {q d : ℕ} (hq : 0 < q) (hd : 0 < d) (z n : ℕ) :
    middleProgression q d z n =
      (∑ j ∈ (Finset.range (q * d)).filter (fun j => ¬ d ∣ j),
        Ex ((z : ℝ) * ((j : ℝ) / (q * d))) * Ex (-((n : ℝ) * ((j : ℝ) / (q * d))))) / ((q * d : ℕ) : ℂ) := by
  have hK : 0 < q * d := Nat.mul_pos hq hd
  let g := fun j : ℕ => Ex ((z : ℝ) * ((j : ℝ) / (q * d))) * Ex (-((n : ℝ) * ((j : ℝ) / (q * d))))
  have h1 := mod_indicator_fourier hK z n
  have h2 := mod_indicator_fourier hq z n
  have hsub_sum : (∑ j ∈ (Finset.range (q * d)).filter (fun j => d ∣ j), g j) =
      ∑ t ∈ Finset.range q, Ex ((z : ℝ) * ((t : ℝ) / q)) * Ex (-((n : ℝ) * ((t : ℝ) / q))) := by
    refine Finset.sum_bij (fun j _ => j / d) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hj' ⊢
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj'.1)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1d := (Finset.mem_filter.mp hj₁).2
      have h2d := (Finset.mem_filter.mp hj₂).2
      rw [← Nat.div_mul_cancel h1d, ← Nat.div_mul_cancel h2d, heq]
    · intro t ht
      refine ⟨d * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d t⟩, ?_⟩
      · rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp ht) hd
      · exact Nat.mul_div_right t hd
    · intro j hj
      have hjd := (Finset.mem_filter.mp hj).2
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hjr : (j : ℝ) = (d : ℝ) * ((j / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hjd).symm
      have hdiv : (j : ℝ) / ((q : ℝ) * (d : ℝ)) = ((j / d : ℕ) : ℝ) / (q : ℝ) := by
        rw [hjr]; field_simp [hd0, hq0]
      dsimp only [g]
      rw [hdiv]
  have hpart : (∑ j ∈ (Finset.range (q * d)).filter (fun j => ¬ d ∣ j), g j) +
      (∑ j ∈ (Finset.range (q * d)).filter (fun j => d ∣ j), g j) = ∑ j ∈ Finset.range (q * d), g j := by
    rw [add_comm]
    exact Finset.sum_filter_add_sum_filter_not (Finset.range (q * d)) (fun j => d ∣ j) g
  unfold middleProgression
  rw [h1, h2]
  have hsum1 : (∑ j ∈ Finset.range (q * d), g j) =
      (∑ j ∈ (Finset.range (q * d)).filter (fun j => ¬ d ∣ j), g j) +
        (∑ j ∈ (Finset.range (q * d)).filter (fun j => d ∣ j), g j) := hpart.symm
  have hsum1' : (∑ j ∈ Finset.range (q * d),
      Ex ((z : ℝ) * ((j : ℝ) / ↑(q * d))) * Ex (-((n : ℝ) * ((j : ℝ) / ↑(q * d))))) =
      ∑ j ∈ Finset.range (q * d), g j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]; push_cast; rfl
  rw [hsum1', hsum1, hsub_sum, add_div, div_div, show (q : ℂ) * (d : ℂ) = ((q * d : ℕ) : ℂ) by push_cast; ring]
  have heq_t : (∑ t ∈ Finset.range q, Ex ((z : ℝ) * ((t : ℝ) / q)) * Ex (-((n : ℝ) * ((t : ℝ) / q)))) =
      ∑ j ∈ Finset.range q, Ex ((z : ℝ) * ((j : ℝ) / ↑q)) * Ex (-((n : ℝ) * ((j : ℝ) / ↑q))) := rfl
  rw [heq_t, add_sub_cancel_right]

private lemma far_from_other_modes {H : ℕ} (hH : 0 < H) (θ : ℝ) :
    ∃ r : ℚ, ∀ k j : ℕ, 0 < k → k ≤ H → j < k → (j : ℚ) / k ≠ r →
      1 / (2 * (H : ℝ) ^ 2) ≤ |θ - (j : ℝ) / k - round (θ - (j : ℝ) / k)| := by
  let F : Finset ℚ := (Finset.Icc 1 H).biUnion fun k : ℕ =>
    ((Finset.range k).image fun j : ℕ => (j : ℚ) / (k : ℚ))
  by_cases hex : ∃ r ∈ F, |θ - (r : ℝ) - round (θ - (r : ℝ))| < 1 / (2 * (H : ℝ) ^ 2)
  · rcases hex with ⟨r, hrF, hr_lt⟩
    refine ⟨r, fun k j hk hkH hjk hne => ?_⟩
    obtain ⟨k₁, hk₁, hj₁⟩ := Finset.mem_biUnion.mp hrF
    obtain ⟨hk₁_1, hk₁_le⟩ := Finset.mem_Icc.mp hk₁
    have hk₁_pos : 0 < k₁ := hk₁_1
    obtain ⟨j₁, hj₁_lt, hj₁_eq⟩ := Finset.mem_image.mp hj₁
    have hj₁_lt' : j₁ < k₁ := Finset.mem_range.mp hj₁_lt
    have hr_val : r = (j₁ : ℚ) / (k₁ : ℚ) := hj₁_eq.symm
    have hne' : (j : ℚ) / k ≠ (j₁ : ℚ) / k₁ := hr_val ▸ hne
    have hdiff_ne : (j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ) ≠ 0 := by
      intro h0
      apply hne'
      have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hk1_q : (k₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁_pos.ne'
      rw [div_eq_div_iff hk_q hk1_q]
      exact_mod_cast sub_eq_zero.mp h0
    have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos_r : (0 : ℝ) < k₁ := by exact_mod_cast hk₁_pos
    have hq_sep : ∀ m : ℤ, 1 / ((H : ℝ) ^ 2) ≤ |(j₁ : ℝ) / k₁ - (j : ℝ) / k + (m : ℝ)| := by
      intro m
      have heq : (j₁ : ℝ) / k₁ - (j : ℝ) / k + (m : ℝ) =
          (((m : ℤ) * (k : ℤ) * (k₁ : ℤ) - ((j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ)) : ℤ) : ℝ) /
            ((k : ℝ) * (k₁ : ℝ)) := by
        push_cast
        field_simp [hk_pos_r.ne', hk1_pos_r.ne']
        ring
      have hnum_ne : (m : ℤ) * (k : ℤ) * (k₁ : ℤ) - ((j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ)) ≠ 0 := by
        intro h0
        have hdiv_lt : |(j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ)| < (k : ℤ) * (k₁ : ℤ) := by
          have hj_lt : (j : ℤ) < k := by exact_mod_cast hjk
          have hj1_lt : (j₁ : ℤ) < k₁ := by exact_mod_cast hj₁_lt'
          have hk0 : (0 : ℤ) ≤ k := by omega
          have hk10 : (0 : ℤ) ≤ k₁ := by omega
          have hj0 : (0 : ℤ) ≤ j := by omega
          have hj10 : (0 : ℤ) ≤ j₁ := by omega
          rw [abs_lt]
          constructor <;> nlinarith
        have hmultiple : (k : ℤ) * (k₁ : ℤ) ∣ (j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ) :=
          ⟨m, by linarith⟩
        have hmultiple_abs : (k : ℤ) * (k₁ : ℤ) ∣ |(j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ)| := by
          rcases abs_cases ((j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h]; exact hmultiple
          · rw [h]; exact hmultiple.neg_right
        have habs_le : (k : ℤ) * (k₁ : ℤ) ≤ |(j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ)| :=
          Int.le_of_dvd (abs_pos.mpr hdiff_ne) hmultiple_abs
        omega
      have hnum_ge : (1 : ℝ) ≤
          |(m : ℝ) * (k : ℝ) * (k₁ : ℝ) - ((j : ℝ) * (k₁ : ℝ) - (j₁ : ℝ) * (k : ℝ))| := by
        have hz : (1 : ℤ) ≤ |(m : ℤ) * (k : ℤ) * (k₁ : ℤ) - ((j : ℤ) * (k₁ : ℤ) - (j₁ : ℤ) * (k : ℤ))| :=
          Int.one_le_abs hnum_ne
        exact_mod_cast hz
      rw [heq, abs_div, abs_of_pos (mul_pos hk_pos_r hk1_pos_r)]
      calc 1 / ((H : ℝ) ^ 2) ≤ 1 / ((k : ℝ) * (k₁ : ℝ)) := by
            refine one_div_le_one_div_of_le (mul_pos hk_pos_r hk1_pos_r) ?_
            have hkH_r : (k : ℝ) ≤ H := by exact_mod_cast hkH
            have hk1H_r : (k₁ : ℝ) ≤ H := by exact_mod_cast hk₁_le
            nlinarith
        _ ≤ _ := by
            refine div_le_div_of_nonneg_right ?_ (mul_pos hk_pos_r hk1_pos_r).le
            exact_mod_cast hnum_ge
    let m : ℤ := round (θ - (r : ℝ)) - round (θ - (j : ℝ) / k)
    have hr_cast : (r : ℝ) = (j₁ : ℝ) / (k₁ : ℝ) := by rw [hr_val]; push_cast; rfl
    have hsplit : (j₁ : ℝ) / k₁ - (j : ℝ) / k + (m : ℝ) =
        (θ - (j : ℝ) / k - round (θ - (j : ℝ) / k)) -
          (θ - (r : ℝ) - round (θ - (r : ℝ))) := by
      dsimp only [m]
      push_cast [hr_cast]
      ring
    have h1 := hq_sep m
    have h2 : |(j₁ : ℝ) / k₁ - (j : ℝ) / k + (m : ℝ)| ≤
        |θ - (j : ℝ) / k - round (θ - (j : ℝ) / k)| +
          |θ - (r : ℝ) - round (θ - (r : ℝ))| := by
      rw [hsplit]
      exact abs_sub _ _
    have htwo : 1 / (2 * (H : ℝ) ^ 2) + 1 / (2 * (H : ℝ) ^ 2) = 1 / ((H : ℝ) ^ 2) := by
      have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
      field_simp [hH0]
      ring
    linarith [h1, h2, hr_lt, htwo]
  · push Not at hex
    refine ⟨-1, fun k j hk hkH hjk _ => ?_⟩
    have hmF : ((j : ℚ) / (k : ℚ)) ∈ F := Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk, hkH⟩, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjk, rfl⟩⟩
    simpa using hex ((j : ℚ) / k) hmF

private lemma abs_sub_round_le_abs_sub_int (x : ℝ) (k : ℤ) :
    |x - round x| ≤ |x - (k : ℝ)| := by
  have h1 := abs_sub_round x
  by_cases hk : k = round x
  · subst hk; exact le_rfl
  · have hsep : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
      exact_mod_cast this
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - round x| + |x - (k : ℝ)| := by
      rw [show (round x : ℝ) - k = (x - k) - (x - round x) by ring]
      linarith [abs_sub (x - (k : ℝ)) (x - round x)]
    linarith

private lemma geom_sum_Ex_Ioc_bound {L y : ℕ} (hLy : L ≤ y) {θ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hdist : ∀ k : ℤ, δ ≤ |θ - (k : ℝ)|) :
    ‖∑ k ∈ Finset.Ioc L y, Ex ((k : ℝ) * θ)‖ ≤ 1 / (2 * δ) := by
  let k0 : ℤ := ⌊θ⌋
  let t : ℝ := θ - (k0 : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le θ)
  have ht1 : t ≤ 1 := by have := Int.lt_floor_add_one θ; linarith
  have ht_lo : δ ≤ min t (1 - t) := by
    refine le_min ?_ ?_
    · have := hdist k0; rwa [abs_of_nonneg ht0] at this
    · have h1 := hdist (k0 + 1)
      have hsub : θ - ((k0 + 1 : ℤ) : ℝ) = -(1 - t) := by push_cast [t]; ring
      rw [hsub, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht1)] at h1
      exact h1
  have hsin_t : 2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
    have half (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) : 2 * s ≤ Real.sin (Real.pi * s) := by
      have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hs0)
        (show Real.pi * s ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
      convert h using 1; field_simp
    by_cases ht : t ≤ 1 / 2
    · rw [min_eq_left (by linarith)]; exact half t ht0 ht
    · rw [min_eq_right (by linarith)]
      simpa only [mul_sub, mul_one, Real.sin_pi_sub] using half (1 - t) (by linarith) (by linarith)
  have hnorm_sub : 4 * δ ≤ ‖Ex θ - 1‖ := by
    have hEx_per : Ex θ = Ex t := by
      have hsum : θ = t + (k0 : ℝ) := by dsimp [t]; ring
      rw [hsum, Ex_add, Ex_int, mul_one]
    have hEx_form : Ex t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
      unfold Ex; congr 1; push_cast; ring
    rw [hEx_per, hEx_form, Complex.norm_exp_I_mul_ofReal_sub_one]
    have hdiv2 : 2 * Real.pi * t / 2 = Real.pi * t := by ring
    have h0 : 0 ≤ 2 * min t (1 - t) := mul_nonneg (by norm_num) (le_min ht0 (sub_nonneg.mpr ht1))
    rw [hdiv2, Real.norm_eq_abs, abs_mul, abs_two, abs_of_nonneg (h0.trans hsin_t)]
    linarith
  have hsub_pos : 0 < ‖Ex θ - 1‖ := lt_of_lt_of_le (by positivity) hnorm_sub
  let M := y - L
  have hsum_eq : ∑ k ∈ Finset.Ioc L y, Ex ((k : ℝ) * θ) =
      Ex (((L + 1 : ℕ) : ℝ) * θ) * ∑ j ∈ Finset.range M, (Ex θ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - (L + 1)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ioc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨L + 1 + j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hpow : (Ex θ) ^ (k - (L + 1)) = Ex (((k - (L + 1) : ℕ) : ℝ) * θ) := by
        unfold Ex; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow, ← Ex_add]
      congr 1
      have hcast : ((k - (L + 1) : ℕ) : ℝ) = (k : ℝ) - ((L + 1 : ℕ) : ℝ) := Nat.cast_sub (by omega)
      rw [hcast]; ring
  have hne1 : Ex θ ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hsub_pos; exact lt_irrefl 0 hsub_pos
  rw [hsum_eq, norm_mul, norm_Ex, one_mul, geom_sum_eq hne1, norm_div]
  have hnum : ‖Ex θ ^ M - 1‖ ≤ 2 := by
    calc ‖Ex θ ^ M - 1‖ ≤ ‖Ex θ ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖Ex θ‖ ^ M + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_Ex, one_pow]; norm_num
  calc ‖Ex θ ^ M - 1‖ / ‖Ex θ - 1‖ ≤ 2 / (4 * δ) := div_le_div₀ (by positivity) hnum (by positivity) hnorm_sub
    _ = 1 / (2 * δ) := by ring

private lemma geom_interval_far (l u : ℕ) (x : ℝ) {B : ℝ} (hB : 0 < B)
    (hx : B ≤ |x - round x|) :
    ‖∑ n ∈ Finset.Ioc l u, Ex ((n : ℝ) * x)‖ ≤ 1 / (2 * B) := by
  by_cases hlu : l ≤ u
  · have hle : B ≤ 1 / 2 := hx.trans (abs_sub_round x)
    exact geom_sum_Ex_Ioc_bound hlu hB hle fun k => hx.trans (abs_sub_round_le_abs_sub_int x k)
  · simp only [Finset.Ioc_eq_empty (by omega : ¬ l < u), Finset.sum_empty, norm_zero]
    positivity

private lemma middle_progression_mode_bound {H q d : ℕ} (hq : 0 < q) (hd : 0 < d) (hK : q * d ≤ H)
    (z l u : ℕ) (θ : ℝ) (r : ℚ)
    (hfar : ∀ k j : ℕ, 0 < k → k ≤ H → j < k → (j : ℚ) / k ≠ r →
      1 / (2 * (H : ℝ) ^ 2) ≤ |θ - (j : ℝ) / k - round (θ - (j : ℝ) / k)|) :
    let K := q * d
    let modes := (Finset.range K).filter (fun j => ¬ d ∣ j)
    ‖∑ n ∈ Finset.Ioc l u, middleProgression q d z n * Ex (θ * (n : ℝ))‖ ≤
      2 * (H : ℝ) ^ 2 + (if ∃ j ∈ modes, (j : ℚ) / K = r then ((u - l : ℕ) : ℝ) / K else 0) := by
  dsimp only
  let K := q * d
  let T := (Finset.range K).filter (fun j => ¬ d ∣ j)
  let I := Finset.Ioc l u
  let c := fun j : ℕ => (j : ℝ) / K
  let W := fun j : ℕ => Ex ((z : ℝ) * c j) * (∑ n ∈ I, Ex ((n : ℝ) * (θ - c j)))
  let B := 2 * (H : ℝ) ^ 2
  have hl : 0 < K := Nat.mul_pos hq hd
  have hH0 : (0 : ℝ) < H := by exact_mod_cast lt_of_lt_of_le hl hK
  have hkr : (0 : ℝ) < K := by exact_mod_cast hl
  have hB : 0 < B := by dsimp only [B]; positivity
  have he : (∑ n ∈ I, middleProgression q d z n * Ex (θ * (n : ℝ))) = (∑ j ∈ T, W j) / (K : ℂ) := by
    have hrow (n : ℕ) : middleProgression q d z n * Ex (θ * (n : ℝ)) =
        (∑ j ∈ T, Ex ((z : ℝ) * c j) * Ex ((n : ℝ) * (θ - c j))) / (K : ℂ) := by
      rw [centered_residue_fourier hq hd z n, div_mul_eq_mul_div, Finset.sum_mul]
      refine congrArg (fun a : ℂ => a / (K : ℂ)) (Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_assoc, ← Ex_add]
      have hcj : (j : ℝ) / ((q : ℝ) * (d : ℝ)) = c j := by
        dsimp only [c, K]
        push_cast
        rfl
      rw [hcj]
      congr 2
      ring
    rw [Finset.sum_congr rfl (fun n (_ : n ∈ I) => hrow n), ← Finset.sum_div, Finset.sum_comm (s := I) (t := T)]
    refine congrArg (fun a : ℂ => a / (K : ℂ)) (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only [W]; rw [Finset.mul_sum]
  let A := T.filter (fun j : ℕ => (j : ℚ) / K = r)
  have hcard : A.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have h := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    exact_mod_cast (div_left_inj₀ (by exact_mod_cast hl.ne' : (K : ℚ) ≠ 0)).mp h
  have hT : T.card ≤ K := by
    simpa only [Finset.card_range] using Finset.card_le_card (Finset.filter_subset _ (Finset.range K))
  have hw (j : ℕ) (hj : j ∈ T) : ‖W j‖ ≤ B + (if (j : ℚ) / K = r then ((u - l : ℕ) : ℝ) else 0) := by
    dsimp only [W]; rw [norm_mul, norm_Ex, one_mul]
    by_cases h : (j : ℚ) / K = r
    · simp only [h, ↓reduceIte]
      have hh : ‖∑ n ∈ I, Ex ((n : ℝ) * (θ - c j))‖ ≤ ((u - l : ℕ) : ℝ) := by
        calc ‖∑ n ∈ I, Ex ((n : ℝ) * (θ - c j))‖
            ≤ ∑ _n ∈ I, ‖Ex ((_n : ℝ) * (θ - c j))‖ := norm_sum_le I _
          _ = (I.card : ℝ) := by simp [norm_Ex]
          _ = ((u - l : ℕ) : ℝ) := by simp [I, Nat.card_Ioc]
      linarith [hh, hB]
    · simp only [h, ↓reduceIte, add_zero]
      have hh := hfar K j hl hK (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) h
      have hb := geom_interval_far l u (θ - c j) (one_div_pos.mpr hB) hh
      calc ‖∑ n ∈ I, Ex ((n : ℝ) * (θ - c j))‖ ≤ 1 / (2 * (1 / B)) := hb
        _ = B / 2 := by field_simp [hB.ne']
        _ ≤ B := by linarith
  have hsum := (norm_sum_le T W).trans (Finset.sum_le_sum hw)
  have hcount : (∑ j ∈ T, if (j : ℚ) / K = r then ((u - l : ℕ) : ℝ) else 0) =
      (A.card : ℝ) * ((u - l : ℕ) : ℝ) := by
    calc (∑ j ∈ T, if (j : ℚ) / K = r then ((u - l : ℕ) : ℝ) else 0)
        = ∑ _j ∈ A, ((u - l : ℕ) : ℝ) := (Finset.sum_filter _ _).symm
      _ = (A.card : ℝ) * ((u - l : ℕ) : ℝ) := by simp
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcount] at hsum
  rw [he, norm_div, Complex.norm_natCast]
  have hb : (T.card : ℝ) * B ≤ (K : ℝ) * B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hB.le
  by_cases h : ∃ j ∈ T, (j : ℚ) / K = r
  · have hif : (if ∃ j ∈ T, (j : ℚ) / (K : ℚ) = r then ((u - l : ℕ) : ℝ) / (K : ℝ) else 0) =
        ((u - l : ℕ) : ℝ) / (K : ℝ) := by
      split_ifs
      rfl
    have ha : (A.card : ℝ) * ((u - l : ℕ) : ℝ) ≤ ((u - l : ℕ) : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast hcard)
    change ‖∑ j ∈ T, W j‖ / (K : ℝ) ≤ B + if ∃ j ∈ T, (j : ℚ) / (K : ℚ) = r then ((u - l : ℕ) : ℝ) / (K : ℝ) else 0
    rw [hif, div_le_iff₀ hkr]
    calc ‖∑ j ∈ T, W j‖ ≤ (T.card : ℝ) * B + (A.card : ℝ) * ((u - l : ℕ) : ℝ) := hsum
      _ ≤ (K : ℝ) * B + ((u - l : ℕ) : ℝ) := add_le_add hb ha
      _ = (B + ((u - l : ℕ) : ℝ) / (K : ℝ)) * (K : ℝ) := by
          rw [add_mul, div_mul_cancel₀ _ hkr.ne', mul_comm B (K : ℝ)]
  · have ha : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      h ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
    rw [ha, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero] at hsum
    have hif0 : (if ∃ j ∈ T, (j : ℚ) / (K : ℚ) = r then ((u - l : ℕ) : ℝ) / (K : ℝ) else 0) = 0 := by
      split_ifs
      rfl
    change ‖∑ j ∈ T, W j‖ / (K : ℝ) ≤ B + if ∃ j ∈ T, (j : ℚ) / (K : ℚ) = r then ((u - l : ℕ) : ℝ) / (K : ℝ) else 0
    rw [hif0, add_zero, div_le_iff₀ hkr]
    calc ‖∑ j ∈ T, W j‖ ≤ (T.card : ℝ) * B := hsum
      _ ≤ (K : ℝ) * B := hb
      _ = B * (K : ℝ) := mul_comm _ _

private lemma centered_mode_large_prime {q d j P : ℕ} (hq : 0 < q) (hd : 0 < d) (hnd : ¬ d ∣ j)
    (hlarge : ∀ p ∈ d.primeFactors, P ≤ p) :
    ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ p ∣ ((j : ℚ) / (q * d)).den := by
  let r : ℚ := (j : ℚ) / (q * d)
  have hden_pos : 0 < r.den := r.pos
  have hqd_pos : 0 < q * d := Nat.mul_pos hq hd
  have hmul : r.num * ((q * d : ℕ) : ℤ) = (j : ℤ) * (r.den : ℤ) := by
    have h1 : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have hqd_q : ((q * d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqd_pos.ne'
    have hden_q : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hqeq : (r.num : ℚ) / (r.den : ℚ) = (j : ℚ) / ((q * d : ℕ) : ℚ) := by
      dsimp only [r] at h1 ⊢
      push_cast at h1 ⊢
      exact h1.symm
    rw [div_eq_div_iff hden_q hqd_q] at hqeq
    exact_mod_cast hqeq
  have hden_dvd : r.den ∣ q * d := by
    have hcop : IsCoprime (r.den : ℤ) r.num := (Int.isCoprime_iff_gcd_eq_one.mpr r.reduced.symm)
    have hdvd_z : (r.den : ℤ) ∣ r.num * ((q * d : ℕ) : ℤ) := ⟨(j : ℤ), by linarith⟩
    exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left hdvd_z)
  by_contra hnone
  push Not at hnone
  have hcop_d : r.den.Coprime d := by
    refine Nat.coprime_of_dvd fun p hp hpr hpd => ?_
    have hpP : P ≤ p := hlarge p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd.ne'⟩)
    exact (hnone p hp hpP) hpr
  have hden_q : r.den ∣ q := hcop_d.dvd_of_dvd_mul_right hden_dvd
  rcases hden_q with ⟨t, ht⟩
  have hjd : (j : ℤ) * (r.den : ℤ) = (r.num * (t : ℤ)) * ((r.den : ℤ) * (d : ℤ)) := by
    have hq_z : (q : ℤ) = (r.den : ℤ) * (t : ℤ) := by exact_mod_cast ht
    calc (j : ℤ) * (r.den : ℤ) = r.num * ((q * d : ℕ) : ℤ) := hmul.symm
      _ = r.num * ((r.den : ℤ) * (t : ℤ) * (d : ℤ)) := by push_cast; rw [hq_z]
      _ = (r.num * (t : ℤ)) * ((r.den : ℤ) * (d : ℤ)) := by ring
  have hden_nz : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hden_pos.ne'
  have hj_eq : (j : ℤ) = (r.num * (t : ℤ)) * (d : ℤ) := mul_right_cancel₀ hden_nz (by linear_combination hjd)
  exact hnd (Int.natCast_dvd_natCast.mp ⟨r.num * (t : ℤ), by linarith⟩)

lemma centered_middle_main {ι : Type*} (S : Finset ι) (q d z : ι → ℕ) (w : ι → ℂ)
    {P H : ℕ} (hH : 0 < H) (hq : ∀ i ∈ S, 0 < q i) (hd : ∀ i ∈ S, 0 < d i)
    (hsize : ∀ i ∈ S, q i * d i ≤ H)
    (hsmall : ∀ i ∈ S, ∀ p ∈ (q i).primeFactors, p < P)
    (hlarge : ∀ i ∈ S, ∀ p ∈ (d i).primeFactors, P ≤ p)
    {V : ℝ} (hV : ∀ p : ℕ, p.Prime → P ≤ p →
      (∑ i ∈ S, if p ∣ d i then ‖w i‖ / ((q i * d i : ℕ) : ℝ) else 0) ≤ V)
    (l u : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Finset.Ioc l u, (∑ i ∈ S, w i * middleProgression (q i) (d i) (z i) n) * Ex (θ * (n : ℝ))‖ ≤
      2 * (H : ℝ) ^ 2 * (∑ i ∈ S, ‖w i‖) + ((u - l : ℕ) : ℝ) * V := by
  let I := Finset.Ioc l u
  let K := fun i => q i * d i
  obtain ⟨r, hfar⟩ := far_from_other_modes hH θ
  let E := fun i => ∃ j ∈ (Finset.range (K i)).filter (fun j => ¬ d i ∣ j), (j : ℚ) / (K i) = r
  have hprime : ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ ∀ i ∈ S, E i → p ∣ d i := by
    by_cases h : ∃ i ∈ S, E i
    · obtain ⟨i, hi, j, hj, hr⟩ := h
      obtain ⟨p, hp, hP, hden⟩ := centered_mode_large_prime (hq i hi) (hd i hi)
        (Finset.mem_filter.mp hj).2 (hlarge i hi)
      have hden' : p ∣ ((j : ℚ) / (K i)).den := by simpa only [K, Nat.cast_mul] using hden
      rw [hr] at hden'
      refine ⟨p, hp, hP, fun k hk he => ?_⟩
      obtain ⟨v, _, hv⟩ := he
      have hv_mul : (v : ℚ) / (K k) = (r.num : ℚ) / (r.den : ℚ) := hv.trans (Rat.num_div_den r).symm
      have hK_pos : 0 < K k := Nat.mul_pos (hq k hk) (hd k hk)
      have hden_dvd_K : r.den ∣ K k := by
        have hK_q : ((K k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
        have hden_q : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
        rw [div_eq_div_iff hK_q hden_q] at hv_mul
        have hz : (v : ℤ) * (r.den : ℤ) = (r.num : ℤ) * ((K k : ℕ) : ℤ) := by exact_mod_cast hv_mul
        have hcop : IsCoprime (r.den : ℤ) r.num := Int.isCoprime_iff_gcd_eq_one.mpr r.reduced.symm
        exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_left ⟨(v : ℤ), by linarith⟩)
      have hmul := hp.dvd_mul.mp (hden'.trans hden_dvd_K)
      exact hmul.resolve_left fun hq' => (not_lt.mpr hP)
        (hsmall k hk p (Nat.mem_primeFactors.mpr ⟨hp, hq', (hq k hk).ne'⟩))
    · obtain ⟨p, hP, hp⟩ := Nat.exists_infinite_primes P
      exact ⟨p, hp, hP, fun i hi he => (h ⟨i, hi, he⟩).elim⟩
  rcases hprime with ⟨p, hp, hP, hdiv⟩
  have hswap : (∑ n ∈ I, (∑ i ∈ S, w i * middleProgression (q i) (d i) (z i) n) * Ex (θ * (n : ℝ))) =
      ∑ i ∈ S, w i * (∑ n ∈ I, middleProgression (q i) (d i) (z i) n * Ex (θ * (n : ℝ))) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ i ∈ S, ‖w i * (∑ n ∈ I, middleProgression (q i) (d i) (z i) n * Ex (θ * (n : ℝ)))‖ ≤
      2 * (H : ℝ) ^ 2 * ‖w i‖ + ((u - l : ℕ) : ℝ) * (if p ∣ d i then ‖w i‖ / ((K i : ℕ) : ℝ) else 0) := by
    intro i hi
    rw [norm_mul]
    have hmode := middle_progression_mode_bound (hq i hi) (hd i hi) (hsize i hi) (z i) l u θ r hfar
    have hif : (if E i then ((u - l : ℕ) : ℝ) / (K i : ℝ) else 0) ≤
        if p ∣ d i then ((u - l : ℕ) : ℝ) / (K i : ℝ) else 0 := by
      split_ifs with he hpd
      · exact le_rfl
      · exfalso; exact hpd (hdiv i hi he)
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl
    have hmode' : ‖∑ n ∈ I, middleProgression (q i) (d i) (z i) n * Ex (θ * (n : ℝ))‖ ≤
        2 * (H : ℝ) ^ 2 + if p ∣ d i then ((u - l : ℕ) : ℝ) / (K i : ℝ) else 0 := hmode.trans (by linarith)
    calc ‖w i‖ * ‖∑ n ∈ I, middleProgression (q i) (d i) (z i) n * Ex (θ * (n : ℝ))‖
        ≤ ‖w i‖ * (2 * (H : ℝ) ^ 2 + if p ∣ d i then ((u - l : ℕ) : ℝ) / (K i : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hmode' (norm_nonneg _)
      _ = 2 * (H : ℝ) ^ 2 * ‖w i‖ + ((u - l : ℕ) : ℝ) * (if p ∣ d i then ‖w i‖ / ((K i : ℕ) : ℝ) else 0) := by
          split_ifs <;> ring
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV p hp hP) (Nat.cast_nonneg _))

private lemma inv_sum_Icc_le_one_add_log (B : ℕ) :
    (∑ d ∈ Finset.Icc 1 B, (d : ℝ)⁻¹) ≤ 1 + Real.log (max 1 B : ℝ) := by
  have hh := harmonic_le_one_add_log B
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  by_cases hB : B = 0
  · subst hB; simp
  · have h1 : (1 : ℕ) ≤ B := Nat.pos_of_ne_zero hB
    simpa [max_eq_right (by exact_mod_cast h1 : (1 : ℝ) ≤ B)] using hh

private lemma band_multiple_mass {B p : ℕ} (hp : 0 < p) (D : Finset ℕ) (hD : D ⊆ Finset.Icc 1 B) :
    (∑ d ∈ D, if p ∣ d then (d : ℝ)⁻¹ else 0) ≤ (1 + Real.log (max 1 B : ℝ)) / (p : ℝ) := by
  let S := D.filter (p ∣ ·)
  let k := fun d : ℕ => d / p
  have hi : Set.InjOn k S := by
    intro a ha b hb h
    have hh := congrArg (fun x : ℕ => x * p) h
    simpa only [k, Nat.div_mul_cancel (Finset.mem_filter.mp ha).2,
      Nat.div_mul_cancel (Finset.mem_filter.mp hb).2] using hh
  have hmap : S.image k ⊆ Finset.Icc 1 B := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdD, hpd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hD hdD)
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hpd) hp, (Nat.div_le_self _ _).trans hu⟩
  have he (d : ℕ) (hd : d ∈ S) : (d : ℝ)⁻¹ = (p : ℝ)⁻¹ * ((k d : ℕ) : ℝ)⁻¹ := by
    have h : (p : ℝ) * (k d : ℝ) = (d : ℝ) := by exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
    rw [← h, mul_inv, mul_comm]
  rw [← Finset.sum_filter]
  change (∑ d ∈ S, (d : ℝ)⁻¹) ≤ _
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum, ← Finset.sum_image (f := fun d : ℕ => (d : ℝ)⁻¹) hi, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hmap fun d _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)).trans
    (inv_sum_Icc_le_one_add_log B)

private lemma coprime18_of_ge5 {u : ℕ} (hu_pos : 0 < u) (hu5 : ∀ p ∈ u.primeFactors, 5 ≤ p) :
    (18 : ℕ).Coprime u := by
  refine Nat.coprime_of_dvd fun p hp hp18 hpu => ?_
  have hp5 := hu5 p (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu_pos.ne'⟩)
  have h18 : p ∣ 2 * 3 * 3 := by simpa using hp18
  have hp23 : p = 2 ∨ p = 3 := by
    rcases hp.dvd_mul.mp h18 with h23 | h3
    · rcases hp.dvd_mul.mp h23 with h2 | h3'
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3')
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3)
  omega

private lemma dvd_sub_mod_add {d shift : ℕ} (hd : 0 < d) : d ∣ (d - shift % d) + shift := by
  refine ⟨1 + shift / d, ?_⟩
  have hdiv := Nat.div_add_mod shift d
  have hmod := Nat.mod_lt shift hd
  calc (d - shift % d) + shift = (d - shift % d) + (d * (shift / d) + shift % d) := by
        nth_rw 2 [← hdiv]
    _ = d + d * (shift / d) := by omega
    _ = d * (1 + shift / d) := by ring

private lemma mod18_coprime_crt {c s t d shift : ℕ} (hs_pos : 0 < s) (ht_pos : 0 < t)
    (hd_pos : 0 < d) (hs_5 : ∀ p ∈ s.primeFactors, 5 ≤ p) (ht_5 : ∀ p ∈ t.primeFactors, 5 ≤ p)
    (hcop_st : s.Coprime t) (hcop_qd : (18 * s * t).Coprime d) :
    ∃ z : ℕ, ∀ n : ℕ, (Nat.ModEq 18 n c ∧ s ∣ n ∧ t ∣ n + 2) ↔ Nat.ModEq (18 * s * t) n z ∧
      ((Nat.ModEq (18 * s * t) n z ∧ d ∣ n + shift) ↔ Nat.ModEq (18 * s * t * d) n z) := by
  have h18_st : (18 : ℕ).Coprime (s * t) :=
    (coprime18_of_ge5 hs_pos hs_5).mul_right (coprime18_of_ge5 ht_pos ht_5)
  let yt := t - 2 % t
  have hyt_dvd : t ∣ yt + 2 := dvd_sub_mod_add ht_pos
  let yd := d - shift % d
  have hyd_dvd : d ∣ yd + shift := dvd_sub_mod_add hd_pos
  let z0 := Nat.chineseRemainder hcop_st 0 yt
  let z1 := Nat.chineseRemainder h18_st c z0.1
  let z2 := Nat.chineseRemainder hcop_qd z1.1 yd
  have hz12 : Nat.ModEq (18 * s * t) z2.1 z1.1 := z2.2.1
  have hz_d : Nat.ModEq d z2.1 yd := z2.2.2
  have hz_18 : Nat.ModEq 18 z2.1 c :=
    (Nat.ModEq.of_mul_right s (Nat.ModEq.of_mul_right t hz12)).trans z1.2.1
  have hz_st : Nat.ModEq (s * t) z2.1 z0.1 :=
    (Nat.ModEq.of_mul_left 18 (by simpa only [Nat.mul_assoc] using hz12)).trans z1.2.2
  have hz_s : Nat.ModEq s z2.1 0 := (Nat.ModEq.of_mul_right t hz_st).trans z0.2.1
  have hz_t : Nat.ModEq t z2.1 yt := (Nat.ModEq.of_mul_left s hz_st).trans z0.2.2
  have hfirst (n : ℕ) :
      (Nat.ModEq 18 n c ∧ s ∣ n ∧ t ∣ n + 2) ↔ Nat.ModEq (18 * s * t) n z2.1 := by
    have hmul0 : (Nat.ModEq 18 n z2.1 ∧ Nat.ModEq s n z2.1 ∧ Nat.ModEq t n z2.1) ↔
        Nat.ModEq (18 * (s * t)) n z2.1 :=
      (and_congr_right fun _ => Nat.modEq_and_modEq_iff_modEq_mul hcop_st).trans
        (Nat.modEq_and_modEq_iff_modEq_mul h18_st)
    have hmul : Nat.ModEq (18 * s * t) n z2.1 ↔
        (Nat.ModEq 18 n z2.1 ∧ Nat.ModEq s n z2.1 ∧ Nat.ModEq t n z2.1) := by
      simpa only [Nat.mul_assoc] using hmul0.symm
    rw [hmul]
    constructor
    · rintro ⟨hc, hs, ht⟩
      refine ⟨hc.trans hz_18.symm, (Nat.modEq_zero_iff_dvd.mpr hs).trans hz_s.symm, ?_⟩
      have htn : Nat.ModEq t (n + 2) (yt + 2) :=
        (Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hyt_dvd).symm
      exact (Nat.ModEq.add_right_cancel' 2 htn).trans hz_t.symm
    · rintro ⟨h18, hs, ht⟩
      refine ⟨h18.trans hz_18, Nat.modEq_zero_iff_dvd.mp (hs.trans hz_s), ?_⟩
      exact Nat.modEq_zero_iff_dvd.mp ((ht.trans hz_t).add_right 2 |>.trans
        (Nat.modEq_zero_iff_dvd.mpr hyt_dvd))
  refine ⟨z2.1, fun n => ⟨fun h => ⟨(hfirst n).mp h, ?_⟩, fun ⟨hmod, _⟩ => (hfirst n).mpr hmod⟩⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop_qd]
  constructor
  · rintro ⟨hmod, hd_dvd⟩
    refine ⟨hmod, ?_⟩
    have hdn : Nat.ModEq d (n + shift) (yd + shift) :=
      (Nat.modEq_zero_iff_dvd.mpr hd_dvd).trans (Nat.modEq_zero_iff_dvd.mpr hyd_dvd).symm
    exact (Nat.ModEq.add_right_cancel' shift hdn).trans hz_d.symm
  · rintro ⟨hmod, hnd⟩
    exact ⟨hmod, Nat.modEq_zero_iff_dvd.mp ((hnd.trans hz_d).add_right shift |>.trans
      (Nat.modEq_zero_iff_dvd.mpr hyd_dvd))⟩

private lemma mod18_two_coprime_crt {c s t d₁ d₂ : ℕ}
    (hs_pos : 0 < s) (ht_pos : 0 < t) (_hd1_pos : 0 < d₁) (hd2_pos : 0 < d₂)
    (hs_5 : ∀ p ∈ s.primeFactors, 5 ≤ p) (ht_5 : ∀ p ∈ t.primeFactors, 5 ≤ p)
    (hcop_st : s.Coprime t) (hcop_d : d₁.Coprime d₂) (hcop_qd : (18 * s * t).Coprime (d₁ * d₂)) :
    ∃ z : ℕ, ∀ n : ℕ,
      ((Nat.ModEq 18 n c ∧ s ∣ n ∧ t ∣ n + 2) ↔ Nat.ModEq (18 * s * t) n z) ∧
      ((Nat.ModEq (18 * s * t) n z ∧ d₁ ∣ n ∧ d₂ ∣ n + 2) ↔ Nat.ModEq (18 * s * t * (d₁ * d₂)) n z) := by
  have h18_st : (18 : ℕ).Coprime (s * t) :=
    (coprime18_of_ge5 hs_pos hs_5).mul_right (coprime18_of_ge5 ht_pos ht_5)
  let yt := t - 2 % t
  have hyt_dvd : t ∣ yt + 2 := dvd_sub_mod_add ht_pos
  let yd₂ := d₂ - 2 % d₂
  have hyd2_dvd : d₂ ∣ yd₂ + 2 := dvd_sub_mod_add hd2_pos
  let z0 := Nat.chineseRemainder hcop_st 0 yt
  let z1 := Nat.chineseRemainder h18_st c z0.1
  let zd := Nat.chineseRemainder hcop_d 0 yd₂
  let z2 := Nat.chineseRemainder hcop_qd z1.1 zd.1
  have hz12 : Nat.ModEq (18 * s * t) z2.1 z1.1 := z2.2.1
  have hz_d : Nat.ModEq (d₁ * d₂) z2.1 zd.1 := z2.2.2
  have hz_18 : Nat.ModEq 18 z2.1 c :=
    (Nat.ModEq.of_mul_right s (Nat.ModEq.of_mul_right t hz12)).trans z1.2.1
  have hz_st : Nat.ModEq (s * t) z2.1 z0.1 :=
    (Nat.ModEq.of_mul_left 18 (by simpa only [Nat.mul_assoc] using hz12)).trans z1.2.2
  have hz_s : Nat.ModEq s z2.1 0 := (Nat.ModEq.of_mul_right t hz_st).trans z0.2.1
  have hz_t : Nat.ModEq t z2.1 yt := (Nat.ModEq.of_mul_left s hz_st).trans z0.2.2
  have hz_d1 : Nat.ModEq d₁ z2.1 0 := (Nat.ModEq.of_mul_right d₂ hz_d).trans zd.2.1
  have hz_d2 : Nat.ModEq d₂ z2.1 yd₂ := (Nat.ModEq.of_mul_left d₁ hz_d).trans zd.2.2
  have hfirst (n : ℕ) :
      (Nat.ModEq 18 n c ∧ s ∣ n ∧ t ∣ n + 2) ↔ Nat.ModEq (18 * s * t) n z2.1 := by
    have hmul0 : (Nat.ModEq 18 n z2.1 ∧ Nat.ModEq s n z2.1 ∧ Nat.ModEq t n z2.1) ↔
        Nat.ModEq (18 * (s * t)) n z2.1 :=
      (and_congr_right fun _ => Nat.modEq_and_modEq_iff_modEq_mul hcop_st).trans
        (Nat.modEq_and_modEq_iff_modEq_mul h18_st)
    have hmul : Nat.ModEq (18 * s * t) n z2.1 ↔
        (Nat.ModEq 18 n z2.1 ∧ Nat.ModEq s n z2.1 ∧ Nat.ModEq t n z2.1) := by
      simpa only [Nat.mul_assoc] using hmul0.symm
    rw [hmul]
    constructor
    · rintro ⟨hc, hs, ht⟩
      refine ⟨hc.trans hz_18.symm, (Nat.modEq_zero_iff_dvd.mpr hs).trans hz_s.symm, ?_⟩
      have htn : Nat.ModEq t (n + 2) (yt + 2) :=
        (Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hyt_dvd).symm
      exact (Nat.ModEq.add_right_cancel' 2 htn).trans hz_t.symm
    · rintro ⟨h18, hs, ht⟩
      refine ⟨h18.trans hz_18, Nat.modEq_zero_iff_dvd.mp (hs.trans hz_s), ?_⟩
      exact Nat.modEq_zero_iff_dvd.mp ((ht.trans hz_t).add_right 2 |>.trans
        (Nat.modEq_zero_iff_dvd.mpr hyt_dvd))
  refine ⟨z2.1, fun n => ⟨hfirst n, ?_⟩⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop_qd,
    ← Nat.modEq_and_modEq_iff_modEq_mul hcop_d]
  constructor
  · rintro ⟨hmod, hd1, hd2⟩
    refine ⟨hmod, (Nat.modEq_zero_iff_dvd.mpr hd1).trans hz_d1.symm, ?_⟩
    have hdn : Nat.ModEq d₂ (n + 2) (yd₂ + 2) :=
      (Nat.modEq_zero_iff_dvd.mpr hd2).trans (Nat.modEq_zero_iff_dvd.mpr hyd2_dvd).symm
    exact (Nat.ModEq.add_right_cancel' 2 hdn).trans hz_d2.symm
  · rintro ⟨hmod, hd1, hd2⟩
    refine ⟨hmod, Nat.modEq_zero_iff_dvd.mp (hd1.trans hz_d1), ?_⟩
    exact Nat.modEq_zero_iff_dvd.mp ((hd2.trans hz_d2).add_right 2 |>.trans
      (Nat.modEq_zero_iff_dvd.mpr hyd2_dvd))

private lemma coprime_of_dvd_and_dvd_add_two {a b n : ℕ} (ha0 : a ≠ 0)
    (ha5 : ∀ p ∈ a.primeFactors, 5 ≤ p) (ha : a ∣ n) (hb : b ∣ n + 2) : a.Coprime b := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
  have hp5 := ha5 p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩)
  have hp2 : p ∣ 2 := (Nat.dvd_add_right (hpa.trans ha)).mp (hpb.trans hb)
  have hple2 := Nat.le_of_dvd (by decide) hp2
  omega

noncomputable def coprimeMiddleMean (Y Z k₁ k₂ : ℕ) : ℝ :=
  ∑ d₁ ∈ midSupport5 Y Z k₁, ∑ d₂ ∈ midSupport5 Y Z k₂,
    if d₁.Coprime d₂ then midSign5 d₁ * midSign5 d₂ / ((d₁ * d₂ : ℕ) : ℝ) else 0

noncomputable def centeredMiddleProd {Y : ℕ} (ps : PreSieveSpec Y) (t₁ t₂ : Bool)
    (Y' Z k₁ k₂ c n : ℕ) : ℝ :=
  (if Nat.ModEq 18 n c then 1 else 0) *
    preSieve5 ps t₁ n * preSieve5 ps t₂ (n + 2) *
    (middleSum5 Y' Z k₁ 0 n * middleSum5 Y' Z k₂ 2 n - coprimeMiddleMean Y' Z k₁ k₂)

private lemma midSupport5_props {Y Z k d : ℕ} (hd : d ∈ midSupport5 Y Z k) :
    1 ≤ d ∧ d ≤ (max 1 Z) ^ k ∧ (∀ p ∈ d.primeFactors, Y < p ∧ p ≤ Z ∧ 5 ≤ p ∧ Nat.Prime p) := by
  simp only [midSupport5, Finset.mem_image, midSubsets, Finset.mem_filter, Finset.mem_powerset] at hd
  rcases hd with ⟨s, ⟨hs, hsk⟩, rfl⟩
  have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (midPrimes5_prime (hs hp)).2.2.2
  have h1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hpr p hp).one_lt.le
  have hle : ∏ p ∈ s, p ≤ (max 1 Z) ^ k := by
    have hcard_le : ∏ p ∈ s, p ≤ (max 1 Z) ^ s.card := by
      clear hpr h1 hsk
      induction s using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Nat.mul_le_mul ((midPrimes5_prime (hs (Finset.mem_insert_self a t))).2.1.trans (le_max_right 1 Z))
          (ih (fun p hp => hs (Finset.mem_insert_of_mem hp)))
    exact hcard_le.trans (Nat.pow_le_pow_right (le_max_left 1 Z) hsk)
  refine ⟨h1, hle, fun p hp => ?_⟩
  rw [Nat.primeFactors_prod hpr] at hp
  exact midPrimes5_prime (hs hp)

private lemma presieved_middle_expand {Y : ℕ} (ps : PreSieveSpec Y) (t₁ t₂ : Bool)
    (Z k₁ k₂ c : ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ))
    (hS : S = (ps.supp t₁ ×ˢ (ps.supp t₂ ×ˢ (midSupport5 Y Z k₁ ×ˢ midSupport5 Y Z k₂))).filter
      fun x => x.1.Coprime x.2.1 ∧ x.2.2.1.Coprime x.2.2.2)
    (zFn : ℕ × ℕ × ℕ × ℕ → ℕ)
    (hzFn : ∀ x ∈ S, ∀ n : ℕ,
      ((Nat.ModEq 18 n c ∧ x.1 ∣ n ∧ x.2.1 ∣ n + 2) ↔ Nat.ModEq (18 * x.1 * x.2.1) n (zFn x)) ∧
      ((Nat.ModEq (18 * x.1 * x.2.1) n (zFn x) ∧ x.2.2.1 ∣ n ∧ x.2.2.2 ∣ n + 2) ↔
        Nat.ModEq (18 * x.1 * x.2.1 * (x.2.2.1 * x.2.2.2)) n (zFn x))) :
    ∀ n : ℕ,
      ((centeredMiddleProd ps t₁ t₂ Y Z k₁ k₂ c n : ℝ) : ℂ) =
        (((modelNorm5 Y) ^ 2 : ℝ) : ℂ) *
          ∑ x ∈ S,
            ((ps.wt t₁ x.1 * ps.wt t₂ x.2.1 * midSign5 x.2.2.1 * midSign5 x.2.2.2 : ℝ) : ℂ) *
              middleProgression (18 * x.1 * x.2.1) (x.2.2.1 * x.2.2.2) (zFn x) n := by
  intro n
  have hcop_a_prod :
      (if Nat.ModEq 18 n c then (1 : ℝ) else 0) * preSieve5 ps t₁ n * preSieve5 ps t₂ (n + 2) =
        (modelNorm5 Y) ^ 2 *
          ∑ a₁ ∈ ps.supp t₁, ∑ a₂ ∈ ps.supp t₂,
            if Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2 then ps.wt t₁ a₁ * ps.wt t₂ a₂ else 0 := by
    unfold preSieve5
    have heq1 : (∑ a₁ ∈ ps.supp t₁, if a₁ ∣ n then ps.wt t₁ a₁ else 0) *
        (∑ a₂ ∈ ps.supp t₂, if a₂ ∣ n + 2 then ps.wt t₂ a₂ else 0) =
        ∑ a₁ ∈ ps.supp t₁, ∑ a₂ ∈ ps.supp t₂,
          if a₁ ∣ n ∧ a₂ ∣ n + 2 then ps.wt t₁ a₁ * ps.wt t₂ a₂ else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      by_cases h1 : a₁ ∣ n <;> by_cases h2 : a₂ ∣ n + 2 <;> simp [h1, h2]
    have hstep : (if Nat.ModEq 18 n c then (1 : ℝ) else 0) *
          (modelNorm5 Y * (∑ a₁ ∈ ps.supp t₁, if a₁ ∣ n then ps.wt t₁ a₁ else 0)) *
          (modelNorm5 Y * (∑ a₂ ∈ ps.supp t₂, if a₂ ∣ n + 2 then ps.wt t₂ a₂ else 0)) =
        (modelNorm5 Y) ^ 2 *
          ((if Nat.ModEq 18 n c then (1 : ℝ) else 0) *
            ((∑ a₁ ∈ ps.supp t₁, if a₁ ∣ n then ps.wt t₁ a₁ else 0) *
              (∑ a₂ ∈ ps.supp t₂, if a₂ ∣ n + 2 then ps.wt t₂ a₂ else 0))) := by ring
    rw [hstep, heq1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    by_cases hM : Nat.ModEq 18 n c <;> by_cases h1 : a₁ ∣ n <;> by_cases h2 : a₂ ∣ n + 2 <;> simp [hM, h1, h2]
  have hmid_diff :
      middleSum5 Y Z k₁ 0 n * middleSum5 Y Z k₂ 2 n - coprimeMiddleMean Y Z k₁ k₂ =
        ∑ d₁ ∈ midSupport5 Y Z k₁, ∑ d₂ ∈ midSupport5 Y Z k₂,
          if d₁.Coprime d₂ then
            midSign5 d₁ * midSign5 d₂ * ((if d₁ ∣ n ∧ d₂ ∣ n + 2 then (1 : ℝ) else 0) - 1 / ((d₁ * d₂ : ℕ) : ℝ))
          else 0 := by
    unfold middleSum5 coprimeMiddleMean
    simp only [add_zero]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd1_0 : d₁ ≠ 0 := by have := (midSupport5_props hd₁).1; omega
    have hd1_5 : ∀ p ∈ d₁.primeFactors, 5 ≤ p := fun p hp => (midSupport5_props hd₁).2.2 p hp |>.2.2.1
    by_cases h1 : d₁ ∣ n <;> by_cases h2 : d₂ ∣ n + 2
    · have hcd : d₁.Coprime d₂ := coprime_of_dvd_and_dvd_add_two hd1_0 hd1_5 h1 h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_left_of_eq_true _ _ (eq_true (⟨h1, h2⟩ : d₁ ∣ n ∧ d₂ ∣ n + 2)),
          ite_eq_left_of_eq_true _ _ (eq_true hcd), ite_eq_left_of_eq_true _ _ (eq_true hcd)]
      push_cast; ring
    · have hnot : ¬ (d₁ ∣ n ∧ d₂ ∣ n + 2) := fun h => h2 h.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      by_cases hcd : d₁.Coprime d₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcd), ite_eq_left_of_eq_true _ _ (eq_true hcd)]
        push_cast; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcd), ite_eq_right_of_eq_false _ _ (eq_false hcd)]
        ring
    · have hnot : ¬ (d₁ ∣ n ∧ d₂ ∣ n + 2) := fun h => h1 h.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      by_cases hcd : d₁.Coprime d₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcd), ite_eq_left_of_eq_true _ _ (eq_true hcd)]
        push_cast; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcd), ite_eq_right_of_eq_false _ _ (eq_false hcd)]
        ring
    · have hnot : ¬ (d₁ ∣ n ∧ d₂ ∣ n + 2) := fun h => h1 h.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      by_cases hcd : d₁.Coprime d₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcd), ite_eq_left_of_eq_true _ _ (eq_true hcd)]
        push_cast; ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcd), ite_eq_right_of_eq_false _ _ (eq_false hcd)]
        ring
  have hprod_expand :
      (centeredMiddleProd ps t₁ t₂ Y Z k₁ k₂ c n : ℝ) =
        (modelNorm5 Y) ^ 2 *
          ∑ a₁ ∈ ps.supp t₁, ∑ a₂ ∈ ps.supp t₂, ∑ d₁ ∈ midSupport5 Y Z k₁, ∑ d₂ ∈ midSupport5 Y Z k₂,
            if a₁.Coprime a₂ ∧ d₁.Coprime d₂ then
              ps.wt t₁ a₁ * ps.wt t₂ a₂ * midSign5 d₁ * midSign5 d₂ *
                ((if Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2 ∧ d₁ ∣ n ∧ d₂ ∣ n + 2 then (1 : ℝ) else 0) -
                 (if Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2 then (1 : ℝ) else 0) / ((d₁ * d₂ : ℕ) : ℝ))
            else 0 := by
    unfold centeredMiddleProd
    rw [hcop_a_prod, hmid_diff, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    have ha1_0 : a₁ ≠ 0 := by have := (ps.supp_props t₁ a₁ ha₁).1; omega
    have ha1_5 : ∀ p ∈ a₁.primeFactors, 5 ≤ p := fun p hp =>
      (primes5_prime ((ps.supp_props t₁ a₁ ha₁).2.2.2 p hp)).2.1
    have hd1_0 : d₁ ≠ 0 := by have := (midSupport5_props hd₁).1; omega
    have hd1_5 : ∀ p ∈ d₁.primeFactors, 5 ≤ p := fun p hp => (midSupport5_props hd₁).2.2 p hp |>.2.2.1
    by_cases hA : Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2
    · have hca : a₁.Coprime a₂ := coprime_of_dvd_and_dvd_add_two ha1_0 ha1_5 hA.2.1 hA.2.2
      by_cases hD : d₁ ∣ n ∧ d₂ ∣ n + 2
      · have hcd : d₁.Coprime d₂ := coprime_of_dvd_and_dvd_add_two hd1_0 hd1_5 hD.1 hD.2
        have hcop : a₁.Coprime a₂ ∧ d₁.Coprime d₂ := ⟨hca, hcd⟩
        have hAD : Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2 ∧ d₁ ∣ n ∧ d₂ ∣ n + 2 :=
          ⟨hA.1, hA.2.1, hA.2.2, hD.1, hD.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hD),
            ite_eq_left_of_eq_true _ _ (eq_true hAD), ite_eq_left_of_eq_true _ _ (eq_true hA),
            ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcd)]
        ring
      · have hnotAD : ¬ (Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2 ∧ d₁ ∣ n ∧ d₂ ∣ n + 2) :=
          fun h => hD ⟨h.2.2.2.1, h.2.2.2.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_right_of_eq_false _ _ (eq_false hD),
            ite_eq_right_of_eq_false _ _ (eq_false hnotAD), ite_eq_left_of_eq_true _ _ (eq_true hA)]
        by_cases hcd : d₁.Coprime d₂
        · have hcop : a₁.Coprime a₂ ∧ d₁.Coprime d₂ := ⟨hca, hcd⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcd)]
          ring
        · have hncop : ¬ (a₁.Coprime a₂ ∧ d₁.Coprime d₂) := fun h => hcd h.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hncop), ite_eq_right_of_eq_false _ _ (eq_false hcd)]
          ring
    · have hnotAD : ¬ (Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2 ∧ d₁ ∣ n ∧ d₂ ∣ n + 2) :=
        fun h => hA ⟨h.1, h.2.1, h.2.2.1⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_right_of_eq_false _ _ (eq_false hnotAD),
          ite_eq_right_of_eq_false _ _ (eq_false hA)]
      by_cases hcop : a₁.Coprime a₂ ∧ d₁.Coprime d₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcop)]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcop)]
        ring
  rw [hprod_expand]
  push_cast
  congr 1
  rw [hS, Finset.sum_filter]
  simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun a₂ ha₂ =>
    Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
  by_cases hcop : a₁.Coprime a₂ ∧ d₁.Coprime d₂
  · have hxS : (a₁, a₂, d₁, d₂) ∈ S := by
      rw [hS]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha₁, Finset.mem_product.mpr ⟨ha₂, Finset.mem_product.mpr ⟨hd₁, hd₂⟩⟩⟩, hcop⟩
    have hfn := hzFn (a₁, a₂, d₁, d₂) hxS n
    dsimp only at hfn
    have hq1 : (Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2) ↔
        Nat.ModEq (18 * a₁ * a₂) n (zFn (a₁, a₂, d₁, d₂)) := hfn.1
    have hq2 : (Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2 ∧ d₁ ∣ n ∧ d₂ ∣ n + 2) ↔
        Nat.ModEq (18 * a₁ * a₂ * (d₁ * d₂)) n (zFn (a₁, a₂, d₁, d₂)) := by
      have hmid : (Nat.ModEq (18 * a₁ * a₂) n (zFn (a₁, a₂, d₁, d₂)) ∧ d₁ ∣ n ∧ d₂ ∣ n + 2) ↔
          Nat.ModEq (18 * a₁ * a₂ * (d₁ * d₂)) n (zFn (a₁, a₂, d₁, d₂)) := hfn.2
      have hand : (Nat.ModEq 18 n c ∧ a₁ ∣ n ∧ a₂ ∣ n + 2 ∧ d₁ ∣ n ∧ d₂ ∣ n + 2) ↔
          (Nat.ModEq (18 * a₁ * a₂) n (zFn (a₁, a₂, d₁, d₂)) ∧ d₁ ∣ n ∧ d₂ ∣ n + 2) := by
        simpa only [and_assoc] using (and_congr_left (fun _ => hq1))
      exact hand.trans hmid
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcop), ite_eq_left_of_eq_true _ _ (eq_true hcop)]
    simp only [hq1, hq2, middleProgression]
    by_cases hm1 : Nat.ModEq (18 * a₁ * a₂) n (zFn (a₁, a₂, d₁, d₂)) <;>
      by_cases hm2 : Nat.ModEq (18 * a₁ * a₂ * (d₁ * d₂)) n (zFn (a₁, a₂, d₁, d₂))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm1), ite_eq_left_of_eq_true _ _ (eq_true hm2),
          ite_eq_left_of_eq_true _ _ (eq_true hm1), ite_eq_left_of_eq_true _ _ (eq_true hm2)]
      push_cast; ring
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm1), ite_eq_right_of_eq_false _ _ (eq_false hm2),
          ite_eq_left_of_eq_true _ _ (eq_true hm1), ite_eq_right_of_eq_false _ _ (eq_false hm2)]
      push_cast; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm1), ite_eq_left_of_eq_true _ _ (eq_true hm2),
          ite_eq_right_of_eq_false _ _ (eq_false hm1), ite_eq_left_of_eq_true _ _ (eq_true hm2)]
      push_cast; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm1), ite_eq_right_of_eq_false _ _ (eq_false hm2),
          ite_eq_right_of_eq_false _ _ (eq_false hm1), ite_eq_right_of_eq_false _ _ (eq_false hm2)]
      push_cast; ring
  · simp only [hcop, ↓reduceIte, Complex.ofReal_zero]

lemma presieved_middle_finite {Y : ℕ} (hY3 : 3 ≤ Y) (ps : PreSieveSpec Y) {t₁ t₂ : Bool}
    (ht₁ : t₁ = true) (ht₂ : t₂ = true) {Z k₁ k₂ c l u : ℕ} (θ : ℝ) :
    let B₁ := (max 1 Z) ^ k₁
    let B₂ := (max 1 Z) ^ k₂
    let H := 18 * ps.D_lim * ps.D_lim * B₁ * B₂
    ‖realFourier (Finset.Ioc l u) (centeredMiddleProd ps t₁ t₂ Y Z k₁ k₂ c) θ‖ ≤
      (modelNorm5 Y) ^ 2 *
        (2 * (H : ℝ) ^ 2 * ((ps.supp t₁).card * (ps.supp t₂).card *
            (midSupport5 Y Z k₁).card * (midSupport5 Y Z k₂).card : ℝ) +
          ((u - l : ℕ) : ℝ) *
            ((1 + Real.log (ps.D_lim : ℝ)) ^ 2 *
              (1 + Real.log (B₁ : ℝ)) * (1 + Real.log (B₂ : ℝ)) * 2 / (Y + 1 : ℝ))) := by
  classical
  let B₁ := (max 1 Z) ^ k₁
  let B₂ := (max 1 Z) ^ k₂
  let H := 18 * ps.D_lim * ps.D_lim * B₁ * B₂
  have hB1_pos : 0 < B₁ := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 Z)) k₁
  have hB2_pos : 0 < B₂ := pow_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 Z)) k₂
  have hH_pos : 0 < H := by
    have := ps.D_lim_pos
    positivity
  let T := ps.supp t₁ ×ˢ (ps.supp t₂ ×ˢ (midSupport5 Y Z k₁ ×ˢ midSupport5 Y Z k₂))
  let S := T.filter fun x => x.1.Coprime x.2.1 ∧ x.2.2.1.Coprime x.2.2.2
  have hmem_props : ∀ x ∈ S,
      (0 < x.1 ∧ x.1 ≤ ps.D_lim ∧ ∀ p ∈ x.1.primeFactors, 5 ≤ p ∧ p ≤ Y) ∧
      (0 < x.2.1 ∧ x.2.1 ≤ ps.D_lim ∧ ∀ p ∈ x.2.1.primeFactors, 5 ≤ p ∧ p ≤ Y) ∧
      (0 < x.2.2.1 ∧ x.2.2.1 ≤ B₁ ∧ ∀ p ∈ x.2.2.1.primeFactors, Y < p ∧ p ≤ Z ∧ 5 ≤ p) ∧
      (0 < x.2.2.2 ∧ x.2.2.2 ≤ B₂ ∧ ∀ p ∈ x.2.2.2.primeFactors, Y < p ∧ p ≤ Z ∧ 5 ≤ p) ∧
      x.1.Coprime x.2.1 ∧ x.2.2.1.Coprime x.2.2.2 := by
    rintro ⟨a₁, a₂, d₁, d₂⟩ hx
    obtain ⟨hxT, hcop_a, hcop_d⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha1, hx2⟩ := Finset.mem_product.mp hxT
    obtain ⟨ha2, hx3⟩ := Finset.mem_product.mp hx2
    obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp hx3
    have pa1 := ps.supp_props t₁ a₁ ha1
    have pa2 := ps.supp_props t₂ a₂ ha2
    have pd1 := midSupport5_props hd1
    have pd2 := midSupport5_props hd2
    refine ⟨⟨pa1.1, pa1.2.1, fun p hp => ⟨(primes5_prime (pa1.2.2.2 p hp)).2.1, (primes5_prime (pa1.2.2.2 p hp)).2.2⟩⟩,
      ⟨pa2.1, pa2.2.1, fun p hp => ⟨(primes5_prime (pa2.2.2.2 p hp)).2.1, (primes5_prime (pa2.2.2.2 p hp)).2.2⟩⟩,
      ⟨pd1.1, pd1.2.1, fun p hp => ⟨(pd1.2.2 p hp).1, (pd1.2.2 p hp).2.1, (pd1.2.2 p hp).2.2.1⟩⟩,
      ⟨pd2.1, pd2.2.1, fun p hp => ⟨(pd2.2.2 p hp).1, (pd2.2.2 p hp).2.1, (pd2.2.2 p hp).2.2.1⟩⟩,
      hcop_a, hcop_d⟩
  have hcrt : ∀ x ∈ S, ∃ z : ℕ, ∀ n : ℕ,
      ((Nat.ModEq 18 n c ∧ x.1 ∣ n ∧ x.2.1 ∣ n + 2) ↔ Nat.ModEq (18 * x.1 * x.2.1) n z) ∧
      ((Nat.ModEq (18 * x.1 * x.2.1) n z ∧ x.2.2.1 ∣ n ∧ x.2.2.2 ∣ n + 2) ↔
        Nat.ModEq (18 * x.1 * x.2.1 * (x.2.2.1 * x.2.2.2)) n z) := by
    intro x hx
    obtain ⟨ha1, ha2, hd1, hd2, hca, hcd⟩ := hmem_props x hx
    have hcop_qd : (18 * x.1 * x.2.1).Coprime (x.2.2.1 * x.2.2.2) := by
      have h18_d := (coprime18_of_ge5 hd1.1 fun p hp => (hd1.2.2 p hp).2.2).mul_right
        (coprime18_of_ge5 hd2.1 fun p hp => (hd2.2.2 p hp).2.2)
      have cop_ad (a d : ℕ) (ha0 : 0 < a) (hd0 : 0 < d)
          (haY : ∀ p ∈ a.primeFactors, p ≤ Y) (hdY : ∀ p ∈ d.primeFactors, Y < p) : a.Coprime d := by
        refine Nat.coprime_of_dvd fun p hp hpa hpd => ?_
        have h1 := haY p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0.ne'⟩)
        have h2 := hdY p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0.ne'⟩)
        omega
      have ha1_d := (cop_ad x.1 x.2.2.1 ha1.1 hd1.1 (fun p hp => (ha1.2.2 p hp).2) (fun p hp => (hd1.2.2 p hp).1)).mul_right
        (cop_ad x.1 x.2.2.2 ha1.1 hd2.1 (fun p hp => (ha1.2.2 p hp).2) (fun p hp => (hd2.2.2 p hp).1))
      have ha2_d := (cop_ad x.2.1 x.2.2.1 ha2.1 hd1.1 (fun p hp => (ha2.2.2 p hp).2) (fun p hp => (hd1.2.2 p hp).1)).mul_right
        (cop_ad x.2.1 x.2.2.2 ha2.1 hd2.1 (fun p hp => (ha2.2.2 p hp).2) (fun p hp => (hd2.2.2 p hp).1))
      exact (h18_d.mul_left ha1_d).mul_left ha2_d
    exact mod18_two_coprime_crt ha1.1 ha2.1 hd1.1 hd2.1
      (fun p hp => (ha1.2.2 p hp).1) (fun p hp => (ha2.2.2 p hp).1)
      hca hcd hcop_qd
  let zFn : ℕ × ℕ × ℕ × ℕ → ℕ := fun x => if hx : x ∈ S then Classical.choose (hcrt x hx) else 0
  have hzFn : ∀ x ∈ S, ∀ n : ℕ,
      ((Nat.ModEq 18 n c ∧ x.1 ∣ n ∧ x.2.1 ∣ n + 2) ↔ Nat.ModEq (18 * x.1 * x.2.1) n (zFn x)) ∧
      ((Nat.ModEq (18 * x.1 * x.2.1) n (zFn x) ∧ x.2.2.1 ∣ n ∧ x.2.2.2 ∣ n + 2) ↔
        Nat.ModEq (18 * x.1 * x.2.1 * (x.2.2.1 * x.2.2.2)) n (zFn x)) := by
    intro x hx n
    dsimp only [zFn]
    simp only [hx, ↓reduceDIte]
    exact Classical.choose_spec (hcrt x hx) n
  let qFn := fun x : ℕ × ℕ × ℕ × ℕ => 18 * x.1 * x.2.1
  let dFn := fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 * x.2.2.2
  let wFn := fun x : ℕ × ℕ × ℕ × ℕ =>
    ((ps.wt t₁ x.1 * ps.wt t₂ x.2.1 * midSign5 x.2.2.1 * midSign5 x.2.2.2 : ℝ) : ℂ)
  have hexpand := presieved_middle_expand ps t₁ t₂ Z k₁ k₂ c S rfl zFn hzFn
  have hw_le : ∀ x ∈ S, ‖wFn x‖ ≤ 1 := by
    rintro ⟨a₁, a₂, d₁, d₂⟩ hx
    obtain ⟨hxT, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨ha1, hx2⟩ := Finset.mem_product.mp hxT
    obtain ⟨ha2, _⟩ := Finset.mem_product.mp hx2
    dsimp only [wFn]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h1 := ps.wt_abs_le t₁ a₁ ha1 ht₁
    have h2 := ps.wt_abs_le t₂ a₂ ha2 ht₂
    have h3 : |midSign5 d₁| = 1 := by unfold midSign5; split_ifs <;> norm_num
    have h4 : |midSign5 d₂| = 1 := by unfold midSign5; split_ifs <;> norm_num
    rw [h3, h4, mul_one, mul_one]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let V : ℝ := (1 + Real.log (ps.D_lim : ℝ)) ^ 2 *
    (1 + Real.log (B₁ : ℝ)) * (1 + Real.log (B₂ : ℝ)) * 2 / (Y + 1 : ℝ)
  have hV : ∀ p : ℕ, p.Prime → Y + 1 ≤ p →
      (∑ x ∈ S, if p ∣ dFn x then ‖wFn x‖ / ((qFn x * dFn x : ℕ) : ℝ) else 0) ≤ V := by
    intro p hp hpY
    have hp_pos : 0 < p := hp.pos
    have hp_r : (Y + 1 : ℝ) ≤ p := by exact_mod_cast hpY
    have hstep1 : (∑ x ∈ S, if p ∣ dFn x then ‖wFn x‖ / ((qFn x * dFn x : ℕ) : ℝ) else 0) ≤
        ∑ x ∈ T, if p ∣ x.2.2.1 * x.2.2.2 then
          ((x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ * ((x.2.2.1 : ℝ)⁻¹ * (x.2.2.2 : ℝ)⁻¹)) else 0 := by
      have hsub_sum : (∑ x ∈ S, if p ∣ dFn x then ‖wFn x‖ / ((qFn x * dFn x : ℕ) : ℝ) else 0) ≤
          ∑ x ∈ S, if p ∣ x.2.2.1 * x.2.2.2 then
            ((x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ * ((x.2.2.1 : ℝ)⁻¹ * (x.2.2.2 : ℝ)⁻¹)) else 0 := by
        refine Finset.sum_le_sum fun x hxS => ?_
        by_cases hpd : p ∣ x.2.2.1 * x.2.2.2
        · simp only [dFn, hpd, ↓reduceIte]
          have hinv : ((qFn x * (x.2.2.1 * x.2.2.2) : ℕ) : ℝ)⁻¹ ≤
              (x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ * ((x.2.2.1 : ℝ)⁻¹ * (x.2.2.2 : ℝ)⁻¹) := by
            dsimp only [qFn]
            push_cast
            have hprod_pos : 0 < (x.1 : ℝ) * (x.2.1 : ℝ) * ((x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) := by
              obtain ⟨ha1, ha2, hd1, hd2, _⟩ := hmem_props x hxS
              have h1 : (0 : ℝ) < x.1 := by exact_mod_cast ha1.1
              have h2 : (0 : ℝ) < x.2.1 := by exact_mod_cast ha2.1
              have h3 : (0 : ℝ) < x.2.2.1 := by exact_mod_cast hd1.1
              have h4 : (0 : ℝ) < x.2.2.2 := by exact_mod_cast hd2.1
              positivity
            have h18 : (x.1 : ℝ) * (x.2.1 : ℝ) * ((x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) ≤
                18 * (x.1 : ℝ) * (x.2.1 : ℝ) * ((x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) := by
              linarith [hprod_pos]
            calc (18 * (x.1 : ℝ) * (x.2.1 : ℝ) * ((x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)))⁻¹
                ≤ ((x.1 : ℝ) * (x.2.1 : ℝ) * ((x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)))⁻¹ :=
                  inv_anti₀ hprod_pos h18
              _ = (x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ * ((x.2.2.1 : ℝ)⁻¹ * (x.2.2.2 : ℝ)⁻¹) := by
                  simp only [mul_inv]
          calc ‖wFn x‖ / ((qFn x * (x.2.2.1 * x.2.2.2) : ℕ) : ℝ)
              ≤ 1 / ((qFn x * (x.2.2.1 * x.2.2.2) : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (hw_le x hxS) (Nat.cast_nonneg _)
            _ = ((qFn x * (x.2.2.1 * x.2.2.2) : ℕ) : ℝ)⁻¹ := one_div _
            _ ≤ _ := hinv
        · simp only [dFn, hpd, ↓reduceIte, le_rfl]
      exact hsub_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => by split_ifs <;> positivity)
    have hsplit_dvd : (∑ x ∈ T, if p ∣ x.2.2.1 * x.2.2.2 then
          ((x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ * ((x.2.2.1 : ℝ)⁻¹ * (x.2.2.2 : ℝ)⁻¹)) else 0) ≤
        (∑ a₁ ∈ ps.supp t₁, (a₁ : ℝ)⁻¹) * (∑ a₂ ∈ ps.supp t₂, (a₂ : ℝ)⁻¹) *
          ((∑ d₁ ∈ midSupport5 Y Z k₁, if p ∣ d₁ then (d₁ : ℝ)⁻¹ else 0) *
              (∑ d₂ ∈ midSupport5 Y Z k₂, (d₂ : ℝ)⁻¹) +
            (∑ d₁ ∈ midSupport5 Y Z k₁, (d₁ : ℝ)⁻¹) *
              (∑ d₂ ∈ midSupport5 Y Z k₂, if p ∣ d₂ then (d₂ : ℝ)⁻¹ else 0)) := by
      have hterm : (∑ x ∈ T, if p ∣ x.2.2.1 * x.2.2.2 then
            ((x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ * ((x.2.2.1 : ℝ)⁻¹ * (x.2.2.2 : ℝ)⁻¹)) else 0) ≤
          ∑ x ∈ T, (x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ *
            ((if p ∣ x.2.2.1 then (x.2.2.1 : ℝ)⁻¹ else 0) * (x.2.2.2 : ℝ)⁻¹ +
              (x.2.2.1 : ℝ)⁻¹ * (if p ∣ x.2.2.2 then (x.2.2.2 : ℝ)⁻¹ else 0)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hpd : p ∣ x.2.2.1 * x.2.2.2
        · rcases hp.dvd_mul.mp hpd with h1 | h2
          · simp only [hpd, h1, ↓reduceIte]
            have hnn : 0 ≤ (x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ * ((x.2.2.1 : ℝ)⁻¹ * (if p ∣ x.2.2.2 then (x.2.2.2 : ℝ)⁻¹ else 0)) := by
              split_ifs <;> positivity
            linarith
          · simp only [hpd, h2, ↓reduceIte]
            have hnn : 0 ≤ (x.1 : ℝ)⁻¹ * (x.2.1 : ℝ)⁻¹ * ((if p ∣ x.2.2.1 then (x.2.2.1 : ℝ)⁻¹ else 0) * (x.2.2.2 : ℝ)⁻¹) := by
              split_ifs <;> positivity
            linarith
        · simp only [hpd, ↓reduceIte]
          split_ifs <;> positivity
      refine hterm.trans_eq ?_
      dsimp only [T]
      simp_rw [Finset.sum_product]
      symm
      have hmid_eq :
          ((∑ d₁ ∈ midSupport5 Y Z k₁, if p ∣ d₁ then (d₁ : ℝ)⁻¹ else 0) *
              (∑ d₂ ∈ midSupport5 Y Z k₂, (d₂ : ℝ)⁻¹) +
            (∑ d₁ ∈ midSupport5 Y Z k₁, (d₁ : ℝ)⁻¹) *
              (∑ d₂ ∈ midSupport5 Y Z k₂, if p ∣ d₂ then (d₂ : ℝ)⁻¹ else 0)) =
          ∑ d₁ ∈ midSupport5 Y Z k₁, ∑ d₂ ∈ midSupport5 Y Z k₂,
            ((if p ∣ d₁ then (d₁ : ℝ)⁻¹ else 0) * (d₂ : ℝ)⁻¹ +
              (d₁ : ℝ)⁻¹ * (if p ∣ d₂ then (d₂ : ℝ)⁻¹ else 0)) := by
        have hA : (∑ d₁ ∈ midSupport5 Y Z k₁, if p ∣ d₁ then (d₁ : ℝ)⁻¹ else 0) *
            (∑ d₂ ∈ midSupport5 Y Z k₂, (d₂ : ℝ)⁻¹) =
            ∑ d₁ ∈ midSupport5 Y Z k₁, ∑ d₂ ∈ midSupport5 Y Z k₂,
              (if p ∣ d₁ then (d₁ : ℝ)⁻¹ else 0) * (d₂ : ℝ)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
        have hB : (∑ d₁ ∈ midSupport5 Y Z k₁, (d₁ : ℝ)⁻¹) *
            (∑ d₂ ∈ midSupport5 Y Z k₂, if p ∣ d₂ then (d₂ : ℝ)⁻¹ else 0) =
            ∑ d₁ ∈ midSupport5 Y Z k₁, ∑ d₂ ∈ midSupport5 Y Z k₂,
              (d₁ : ℝ)⁻¹ * (if p ∣ d₂ then (d₂ : ℝ)⁻¹ else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
        rw [hA, hB, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d₁ _ => (Finset.sum_add_distrib).symm
      rw [hmid_eq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      have ha12 : (a₁ : ℝ)⁻¹ * (∑ a₂ ∈ ps.supp t₂, (a₂ : ℝ)⁻¹) =
          ∑ a₂ ∈ ps.supp t₂, (a₁ : ℝ)⁻¹ * (a₂ : ℝ)⁻¹ := Finset.mul_sum _ _ _
      rw [ha12, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
    have ha1_sum : (∑ a₁ ∈ ps.supp t₁, (a₁ : ℝ)⁻¹) ≤ 1 + Real.log (ps.D_lim : ℝ) := by
      have hsub : ps.supp t₁ ⊆ Finset.Icc 1 ps.D_lim := fun a ha =>
        Finset.mem_Icc.mpr ⟨(ps.supp_props t₁ a ha).1, (ps.supp_props t₁ a ha).2.1⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)).trans
        (inv_sum_Icc_le_one_add_log ps.D_lim)
      rwa [max_eq_right (by exact_mod_cast ps.D_lim_pos : (1 : ℝ) ≤ ps.D_lim)] at h1
    have ha2_sum : (∑ a₂ ∈ ps.supp t₂, (a₂ : ℝ)⁻¹) ≤ 1 + Real.log (ps.D_lim : ℝ) := by
      have hsub : ps.supp t₂ ⊆ Finset.Icc 1 ps.D_lim := fun a ha =>
        Finset.mem_Icc.mpr ⟨(ps.supp_props t₂ a ha).1, (ps.supp_props t₂ a ha).2.1⟩
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)).trans
        (inv_sum_Icc_le_one_add_log ps.D_lim)
      rwa [max_eq_right (by exact_mod_cast ps.D_lim_pos : (1 : ℝ) ≤ ps.D_lim)] at h1
    have hd1_sub : midSupport5 Y Z k₁ ⊆ Finset.Icc 1 B₁ := fun d hd =>
      Finset.mem_Icc.mpr ⟨(midSupport5_props hd).1, (midSupport5_props hd).2.1⟩
    have hd2_sub : midSupport5 Y Z k₂ ⊆ Finset.Icc 1 B₂ := fun d hd =>
      Finset.mem_Icc.mpr ⟨(midSupport5_props hd).1, (midSupport5_props hd).2.1⟩
    have hd1_sum : (∑ d₁ ∈ midSupport5 Y Z k₁, (d₁ : ℝ)⁻¹) ≤ 1 + Real.log (B₁ : ℝ) := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hd1_sub fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)).trans
        (inv_sum_Icc_le_one_add_log B₁)
      rwa [max_eq_right (by exact_mod_cast hB1_pos : (1 : ℝ) ≤ B₁)] at h1
    have hd2_sum : (∑ d₂ ∈ midSupport5 Y Z k₂, (d₂ : ℝ)⁻¹) ≤ 1 + Real.log (B₂ : ℝ) := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hd2_sub fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)).trans
        (inv_sum_Icc_le_one_add_log B₂)
      rwa [max_eq_right (by exact_mod_cast hB2_pos : (1 : ℝ) ≤ B₂)] at h1
    have hlogB1 : 0 ≤ 1 + Real.log (B₁ : ℝ) := by linarith [Real.log_natCast_nonneg B₁]
    have hlogB2 : 0 ≤ 1 + Real.log (B₂ : ℝ) := by linarith [Real.log_natCast_nonneg B₂]
    have hbm1 := band_multiple_mass hp_pos _ hd1_sub
    have hbm2 := band_multiple_mass hp_pos _ hd2_sub
    rw [max_eq_right (by exact_mod_cast hB1_pos : (1 : ℝ) ≤ B₁)] at hbm1
    rw [max_eq_right (by exact_mod_cast hB2_pos : (1 : ℝ) ≤ B₂)] at hbm2
    have hd1_mul := hbm1.trans (div_le_div_of_nonneg_left hlogB1 (by positivity : (0 : ℝ) < Y + 1) hp_r)
    have hd2_mul := hbm2.trans (div_le_div_of_nonneg_left hlogB2 (by positivity : (0 : ℝ) < Y + 1) hp_r)
    have hsum_nn : ∀ {s : Finset ℕ} {f : ℕ → ℝ}, (∀ x ∈ s, 0 ≤ f x) → 0 ≤ ∑ x ∈ s, f x :=
      fun h => Finset.sum_nonneg h
    have ha_prod : (∑ a₁ ∈ ps.supp t₁, (a₁ : ℝ)⁻¹) * (∑ a₂ ∈ ps.supp t₂, (a₂ : ℝ)⁻¹) ≤
        (1 + Real.log (ps.D_lim : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul ha1_sum ha2_sum (hsum_nn fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        (by linarith [Real.log_natCast_nonneg ps.D_lim])
    have hd_prod :
        (∑ d₁ ∈ midSupport5 Y Z k₁, if p ∣ d₁ then (d₁ : ℝ)⁻¹ else 0) * (∑ d₂ ∈ midSupport5 Y Z k₂, (d₂ : ℝ)⁻¹) +
          (∑ d₁ ∈ midSupport5 Y Z k₁, (d₁ : ℝ)⁻¹) * (∑ d₂ ∈ midSupport5 Y Z k₂, if p ∣ d₂ then (d₂ : ℝ)⁻¹ else 0) ≤
        (1 + Real.log (B₁ : ℝ)) * (1 + Real.log (B₂ : ℝ)) * 2 / (Y + 1 : ℝ) := by
      have ht1 := mul_le_mul hd1_mul hd2_sum (hsum_nn fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        (div_nonneg hlogB1 (by positivity))
      have ht2 := mul_le_mul hd1_sum hd2_mul
        (hsum_nn fun _ _ => by split_ifs <;> positivity)
        hlogB1
      have hrw : (1 + Real.log (B₁ : ℝ)) / ((Y : ℝ) + 1) * (1 + Real.log (B₂ : ℝ)) +
          (1 + Real.log (B₁ : ℝ)) * ((1 + Real.log (B₂ : ℝ)) / ((Y : ℝ) + 1)) =
          (1 + Real.log (B₁ : ℝ)) * (1 + Real.log (B₂ : ℝ)) * 2 / (Y + 1 : ℝ) := by ring
      linarith [ht1, ht2, hrw]
    have hV_eq : V = (1 + Real.log (ps.D_lim : ℝ)) ^ 2 *
        ((1 + Real.log (B₁ : ℝ)) * (1 + Real.log (B₂ : ℝ)) * 2 / (Y + 1 : ℝ)) := by
      dsimp only [V]; ring
    rw [hV_eq]
    exact hstep1.trans (hsplit_dvd.trans (mul_le_mul ha_prod hd_prod
      (add_nonneg (mul_nonneg (hsum_nn fun _ _ => by split_ifs <;> positivity)
          (hsum_nn fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)))
        (mul_nonneg (hsum_nn fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
          (hsum_nn fun _ _ => by split_ifs <;> positivity)))
      (sq_nonneg _)))
  have hmain := centered_middle_main S qFn dFn zFn wFn hH_pos
    (fun x hx => by obtain ⟨ha1, ha2, _⟩ := hmem_props x hx; exact Nat.mul_pos (Nat.mul_pos (by decide) ha1.1) ha2.1)
    (fun x hx => by obtain ⟨_, _, hd1, hd2, _⟩ := hmem_props x hx; exact Nat.mul_pos hd1.1 hd2.1)
    (fun x hx => by
      obtain ⟨ha1, ha2, hd1, hd2, _⟩ := hmem_props x hx
      dsimp only [qFn, dFn, H]
      calc 18 * x.1 * x.2.1 * (x.2.2.1 * x.2.2.2)
          = 18 * x.1 * x.2.1 * x.2.2.1 * x.2.2.2 := by ring
        _ ≤ 18 * ps.D_lim * ps.D_lim * B₁ * B₂ :=
            Nat.mul_le_mul
              (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul le_rfl ha1.2.1) ha2.2.1)
                hd1.2.1)
              hd2.2.1)
    (fun x hx p hp => by
      obtain ⟨ha1, ha2, _⟩ := hmem_props x hx
      dsimp only [qFn] at hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with h18a1 | ha2'
      · rcases hpr.dvd_mul.mp h18a1 with h18 | ha1'
        · have h18' : p ∣ 2 * 3 * 3 := by simpa using h18
          have hp23 : p = 2 ∨ p = 3 := by
            rcases hpr.dvd_mul.mp h18' with h23 | h3
            · rcases hpr.dvd_mul.mp h23 with h2 | h3'
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2)
              · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hpr (by decide)).mp h3')
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hpr (by decide)).mp h3)
          omega
        · exact Nat.lt_succ_of_le ((ha1.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, ha1', ha1.1.ne'⟩)).2)
      · exact Nat.lt_succ_of_le ((ha2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, ha2', ha2.1.ne'⟩)).2))
    (fun x hx p hp => by
      obtain ⟨_, _, hd1, hd2, _⟩ := hmem_props x hx
      dsimp only [dFn] at hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      rcases hpr.dvd_mul.mp hdvd with hd1' | hd2'
      · exact (hd1.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hd1', hd1.1.ne'⟩)).1
      · exact (hd2.2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hd2', hd2.1.ne'⟩)).1)
    hV l u θ
  unfold realFourier
  have hsum_rew : (∑ n ∈ Finset.Ioc l u,
      ((centeredMiddleProd ps t₁ t₂ Y Z k₁ k₂ c n : ℝ) : ℂ) * Ex (θ * (n : ℝ))) =
      (((modelNorm5 Y) ^ 2 : ℝ) : ℂ) *
        ∑ n ∈ Finset.Ioc l u, (∑ x ∈ S, wFn x * middleProgression (qFn x) (dFn x) (zFn x) n) * Ex (θ * (n : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hexpand n, mul_assoc]
  rw [hsum_rew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left (hmain.trans ?_) (sq_nonneg _)
  have hw_sum : (∑ x ∈ S, ‖wFn x‖) ≤
      ((ps.supp t₁).card * (ps.supp t₂).card * (midSupport5 Y Z k₁).card * (midSupport5 Y Z k₂).card : ℝ) := by
    calc (∑ x ∈ S, ‖wFn x‖) ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum hw_le
      _ = (S.card : ℝ) := by simp
      _ ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = _ := by
          dsimp only [T]
          simp_rw [Finset.card_product]
          push_cast; ring
  have h2H2 : 0 ≤ 2 * (H : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left hw_sum h2H2) le_rfl

/-! ## Part B2: Cramér Model Ratios, Density Lower Bounds, and 4-Shift Block-Brun Transference -/

lemma log_le_sum_inv_Icc (X : ℕ) :
    Real.log ((X : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / n := by
  induction X with
  | zero => simp
  | @succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        (1 : ℝ) / (k + 1 : ℕ) := by
      rw [← Real.log_div hk2.ne' hk1.ne']
      have hdiv : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = 1 + 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [hdiv]
      have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((k + 1 : ℕ) : ℝ) by positivity)
      linarith
    push_cast at hstep ⊢
    linarith

lemma sum_inv_primeFactors_subset_le (X : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S), (1 : ℝ) / n ≤
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hsub : (Finset.Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_singleton]
      by_contra hne1
      have hge2 : 2 ≤ n := by omega
      have hm := Nat.minFac_prime (by omega : n ≠ 1)
      have hd := Nat.minFac_dvd n
      have hpf : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hm, hd, by omega⟩
      exact absurd (hn.2 n.minFac hpf) (by simp)
    calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)), (1 : ℝ) / n
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - 1 / (p : ℝ))⁻¹ := by simp
  | @insert a S ha ih =>
    have ha_pr : Nat.Prime a := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    let A := (Finset.Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ insert a S)
    let B := (Finset.Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S)
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization a, n / a ^ (n.factorization a))
    have hfinj : Set.InjOn f (A : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      have hxp := Nat.ordProj_dvd x a
      have hyp := Nat.ordProj_dvd y a
      have h1 : (f x).1 = (f y).1 := congrArg Prod.fst hxy
      have h2 : (f x).2 = (f y).2 := congrArg Prod.snd hxy
      have hx_eq : x = a ^ (f x).1 * (f x).2 := (Nat.mul_div_cancel' hxp).symm
      have hy_eq : y = a ^ (f y).1 * (f y).2 := (Nat.mul_div_cancel' hyp).symm
      rw [hx_eq, hy_eq, h1, h2]
    have hmap : A.image f ⊆ Finset.range (X + 1) ×ˢ B := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hdvd : a ^ (n.factorization a) ∣ n := Nat.ordProj_dvd n a
      have hpos : 0 < a ^ (n.factorization a) := pow_pos ha_pr.pos _
      have hm_pos : 0 < n / a ^ (n.factorization a) := Nat.div_pos (Nat.le_of_dvd hn.1.1 hdvd) hpos
      have hm_le : n / a ^ (n.factorization a) ≤ X := (Nat.div_le_self n _).trans hn.1.2
      have hk_le : n.factorization a < X + 1 := by
        have h2k : n.factorization a < 2 ^ (n.factorization a) := Nat.lt_two_pow_self
        have hak : 2 ^ (n.factorization a) ≤ a ^ (n.factorization a) :=
          Nat.pow_le_pow_left ha_pr.two_le _
        have hle : a ^ (n.factorization a) ≤ n := Nat.le_of_dvd hn.1.1 hdvd
        omega
      have hm_pf : ∀ p ∈ (n / a ^ (n.factorization a)).primeFactors, p ∈ S := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∣ n := hpd.trans (Nat.div_dvd_of_dvd hdvd)
        have hmem := hn.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpn, by omega⟩)
        rcases Finset.mem_insert.mp hmem with rfl | hpS
        · exact absurd hpd (Nat.not_dvd_ordCompl ha_pr (by omega))
        · exact hpS
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_le,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    have hval : ∀ n ∈ A, (1 : ℝ) / n = (1 / (a : ℝ)) ^ (f n).1 * ((1 : ℝ) / (f n).2) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hdvd : a ^ (n.factorization a) ∣ n := Nat.ordProj_dvd n a
      have hneq : (n : ℝ) = (a : ℝ) ^ (n.factorization a) * ((n / a ^ (n.factorization a) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      dsimp only [f]
      rw [hneq, one_div_pow]
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pr.ne_zero
      have hm0 : ((n / a ^ (n.factorization a) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hn.1.1 hdvd) (pow_pos ha_pr.pos _)).ne'
      field_simp [ha0, hm0]
    have hsum_le : ∑ n ∈ A, (1 : ℝ) / n ≤
        (∑ k ∈ Finset.range (X + 1), (1 / (a : ℝ)) ^ k) * (∑ m ∈ B, (1 : ℝ) / m) := by
      have h1 : ∑ n ∈ A, (1 : ℝ) / n = ∑ z ∈ A.image f, (1 / (a : ℝ)) ^ z.1 * ((1 : ℝ) / z.2) := by
        rw [Finset.sum_image hfinj]
        exact Finset.sum_congr rfl fun n hn => hval n hn
      rw [h1]
      calc ∑ z ∈ A.image f, (1 / (a : ℝ)) ^ z.1 * ((1 : ℝ) / z.2)
          ≤ ∑ z ∈ Finset.range (X + 1) ×ˢ B, (1 / (a : ℝ)) ^ z.1 * ((1 : ℝ) / z.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
        _ = (∑ k ∈ Finset.range (X + 1), (1 / (a : ℝ)) ^ k) * (∑ m ∈ B, (1 : ℝ) / m) := by
            rw [Finset.sum_product]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have ha_gt1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pr.one_lt
    have hr0 : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
    have hr1 : (1 : ℝ) / (a : ℝ) < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ ha_gt1
    have hgeom : ∑ k ∈ Finset.range (X + 1), (1 / (a : ℝ)) ^ k ≤ (1 - 1 / (a : ℝ))⁻¹ := by
      rw [geom_sum_eq (ne_of_lt hr1) (X + 1), ← neg_div_neg_eq, neg_sub, neg_sub]
      have hden : 0 < 1 - 1 / (a : ℝ) := sub_pos.mpr hr1
      rw [← one_div, div_le_div_iff_of_pos_right hden]
      have : 0 ≤ (1 / (a : ℝ)) ^ (X + 1) := pow_nonneg hr0 _
      linarith
    have hih := ih hS'
    have hprod_nonneg : 0 ≤ ∑ m ∈ B, (1 : ℝ) / m := Finset.sum_nonneg (fun _ _ => by positivity)
    rw [Finset.prod_insert ha]
    exact hsum_le.trans (mul_le_mul hgeom hih hprod_nonneg (sub_pos.mpr hr1 |>.le |> fun _ => by positivity))

lemma real_log_div_three_le_modelNorm5 (X : ℕ) :
    Real.log ((X : ℝ) + 1) / 3 ≤ modelNorm5 X := by
  let S := (Finset.Icc 2 X).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  have hlog : Real.log ((X : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 X, (1 : ℝ) / n := log_le_sum_inv_Icc X
  have heq : (Finset.Icc 1 X).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ S) = Finset.Icc 1 X := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, S, and_iff_left_iff_imp]
    intro hn p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    exact ⟨⟨hpr.two_le, (Nat.le_of_dvd hn.1 hpd).trans hn.2⟩, hpr⟩
  have hsum := sum_inv_primeFactors_subset_le X S hS
  rw [heq] at hsum
  have hsub : S ⊆ insert 2 (insert 3 (primes5 X)) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_insert, primes5, Finset.mem_filter, Finset.mem_Icc]
    by_cases h5 : 5 ≤ p
    · exact Or.inr (Or.inr ⟨⟨h5, hp.1.2⟩, hp.2⟩)
    · have := hp.2.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp.2 (by decide)
  have hge1 : ∀ p ∈ insert 2 (insert 3 (primes5 X)), (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : 2 ≤ p := by
      simp only [Finset.mem_insert, primes5, Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with rfl | rfl | ⟨⟨h5, _⟩, _⟩ <;> omega
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hpos : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ h1)
    rw [one_le_inv₀ hpos]
    linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  have hprod : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤
      ∏ p ∈ insert 2 (insert 3 (primes5 X)), (1 - 1 / (p : ℝ))⁻¹ :=
    prod_le_prod_of_subset_ge_one S (insert 2 (insert 3 (primes5 X))) hsub _ hge1
  have h2_notin : 2 ∉ insert 3 (primes5 X) := by
    simp only [Finset.mem_insert, primes5, Finset.mem_filter, Finset.mem_Icc]
    omega
  have h3_notin : 3 ∉ primes5 X := by
    simp only [primes5, Finset.mem_filter, Finset.mem_Icc]
    omega
  have h3eq : ∏ p ∈ insert 2 (insert 3 (primes5 X)), (1 - 1 / (p : ℝ))⁻¹ = 3 * modelNorm5 X := by
    rw [Finset.prod_insert h2_notin, Finset.prod_insert h3_notin]
    have h23 : (1 - 1 / ((2 : ℕ) : ℝ))⁻¹ * (1 - 1 / ((3 : ℕ) : ℝ))⁻¹ = 3 := by norm_num
    unfold modelNorm5
    simp only [one_div] at h23 ⊢
    rw [← mul_assoc, h23, Finset.prod_inv_distrib]
  have hle : Real.log ((X : ℝ) + 1) ≤ 3 * modelNorm5 X :=
    (hlog.trans hsum).trans (hprod.trans_eq h3eq)
  linarith

private noncomputable def iterFiveFourthStep (Y Z : ℕ) : ℕ → ℕ
  | 0 => Y
  | k + 1 => min Z (Nat.floor (((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)))

private lemma iterFiveFourthStep_le_Z (Y Z : ℕ) (hYZ : Y ≤ Z) : ∀ k, iterFiveFourthStep Y Z k ≤ Z
  | 0 => hYZ
  | _ + 1 => min_le_left _ _

private lemma iterFiveFourthStep_mono (Y Z : ℕ) (hYZ : Y ≤ Z) (k : ℕ) :
    iterFiveFourthStep Y Z k ≤ iterFiveFourthStep Y Z (k + 1) := by
  dsimp only [iterFiveFourthStep]
  refine le_min (iterFiveFourthStep_le_Z Y Z hYZ k) (Nat.le_floor ?_)
  have h1 : (1 : ℝ) ≤ ((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  have hpow : ((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) ≤
      ((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hle_cast : ((iterFiveFourthStep Y Z k : ℕ) : ℝ) ≤ ((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ (iterFiveFourthStep Y Z k)
  exact hle_cast.trans hpow

private lemma iterFiveFourthStep_lower (Y Z : ℕ) (hYZ : Y ≤ Z) :
    ∀ k : ℕ, iterFiveFourthStep Y Z k = Z ∨
      ((Y + 1 : ℕ) : ℝ) ^ ((5 / 4 : ℝ) ^ k) ≤ ((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    right
    simp [iterFiveFourthStep]
  | @succ k ih =>
    rcases ih with hZ | hpow
    · left
      have h1 := iterFiveFourthStep_mono Y Z hYZ k
      have h2 := iterFiveFourthStep_le_Z Y Z hYZ (k + 1)
      omega
    · dsimp only [iterFiveFourthStep]
      set b := Nat.floor (((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ))
      by_cases hZb : Z ≤ b
      · left; exact min_eq_left hZb
      · right
        rw [min_eq_right (le_of_not_ge hZb)]
        have hlt : ((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) < (b + 1 : ℝ) :=
          Nat.lt_floor_add_one _
        have hbase : (0 : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) := by positivity
        have hstep := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 5 / 4)
        rw [← Real.rpow_mul hbase, ← pow_succ] at hstep
        exact hstep.trans (by exact_mod_cast hlt.le)

lemma midScale5_ratio_le_of_rpow (K₀ m : ℕ) (hK₀100 : 100 ≤ K₀) {Y Z : ℕ}
    (hKY : K₀ ≤ Y) (hYZ : Y ≤ Z)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4)
    (hpow : (Z : ℝ) ≤ (Y : ℝ) ^ ((5 / 4 : ℝ) ^ m)) :
    modelNorm5 Z / modelNorm5 Y ≤ Real.exp ((102 / 100 : ℝ) * ((m : ℝ) / 4)) := by
  have hmZ : iterFiveFourthStep Y Z m = Z := by
    rcases iterFiveFourthStep_lower Y Z hYZ m with h | h
    · exact h
    · have hlt : (Z : ℝ) < ((Y + 1 : ℕ) : ℝ) ^ ((5 / 4 : ℝ) ^ m) := by
        refine hpow.trans_lt (Real.rpow_lt_rpow (by positivity) ?_ (by positivity))
        exact_mod_cast Nat.lt_succ_self Y
      have hlt2 := hlt.trans_le h
      have hnat : Z < iterFiveFourthStep Y Z m + 1 := by exact_mod_cast hlt2
      have hle := iterFiveFourthStep_le_Z Y Z hYZ m
      omega
  have hcov : midPrimes5 Y Z ⊆
      (Finset.range m).biUnion (fun k =>
        (Finset.Ico (iterFiveFourthStep Y Z k + 1) (iterFiveFourthStep Y Z (k + 1) + 1)).filter Nat.Prime) := by
    intro p hp
    have hpr := midPrimes5_prime hp
    have hpm : p ≤ iterFiveFourthStep Y Z m := by rw [hmZ]; exact hpr.2.1
    have hex : ∃ k ≤ m, p ≤ iterFiveFourthStep Y Z k := ⟨m, le_rfl, hpm⟩
    set k0 := Nat.find hex
    have hk0_spec : k0 ≤ m ∧ p ≤ iterFiveFourthStep Y Z k0 := Nat.find_spec hex
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hk00 : k0 = 0 := by omega
      have hk0_le : p ≤ Y := by simpa [hk00, iterFiveFourthStep] using hk0_spec.2
      omega
    refine Finset.mem_biUnion.mpr ⟨k0 - 1, Finset.mem_range.mpr (by omega), ?_⟩
    have hprev : ¬ p ≤ iterFiveFourthStep Y Z (k0 - 1) := by
      intro hle
      exact Nat.find_min hex (Nat.sub_lt hk0_pos Nat.zero_lt_one) ⟨by omega, hle⟩
    rw [Finset.mem_filter, Finset.mem_Ico]
    have hk0_eq : k0 - 1 + 1 = k0 := by omega
    rw [hk0_eq]
    exact ⟨⟨by omega, Nat.lt_succ_of_le hk0_spec.2⟩, hpr.2.2.2⟩
  have hsum_inv : ∑ p ∈ midPrimes5 Y Z, (1 : ℝ) / p ≤ (m : ℝ) / 4 := by
    have h1 : ∑ p ∈ midPrimes5 Y Z, (1 : ℝ) / p ≤
        ∑ p ∈ (Finset.range m).biUnion (fun k =>
          (Finset.Ico (iterFiveFourthStep Y Z k + 1) (iterFiveFourthStep Y Z (k + 1) + 1)).filter Nat.Prime),
          (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    have h2 : ∑ p ∈ (Finset.range m).biUnion (fun k =>
        (Finset.Ico (iterFiveFourthStep Y Z k + 1) (iterFiveFourthStep Y Z (k + 1) + 1)).filter Nat.Prime),
        (1 : ℝ) / p ≤
      ∑ k ∈ Finset.range m,
        ∑ p ∈ (Finset.Ico (iterFiveFourthStep Y Z k + 1) (iterFiveFourthStep Y Z (k + 1) + 1)).filter Nat.Prime,
          (1 : ℝ) / p := by
      have hsub_gen : ∀ s : Finset ℕ, ∀ f : ℕ → Finset ℕ,
          ∑ p ∈ s.biUnion f, (1 : ℝ) / p ≤ ∑ k ∈ s, ∑ p ∈ f k, (1 : ℝ) / p := by
        intro s f
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hui := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := fun p => (1 : ℝ) / p)
          have hnn : 0 ≤ ∑ p ∈ f a ∩ s.biUnion f, (1 : ℝ) / p :=
            Finset.sum_nonneg fun p _ => by positivity
          linarith
      exact hsub_gen _ _
    have h3 : ∑ k ∈ Finset.range m,
        ∑ p ∈ (Finset.Ico (iterFiveFourthStep Y Z k + 1) (iterFiveFourthStep Y Z (k + 1) + 1)).filter Nat.Prime,
          (1 : ℝ) / p ≤ ∑ _k ∈ Finset.range m, (1 / 4 : ℝ) := by
      have hstep_ge : ∀ k, Y ≤ iterFiveFourthStep Y Z k := by
        intro k
        induction k with
        | zero => rfl
        | @succ j ih => exact ih.trans (iterFiveFourthStep_mono Y Z hYZ j)
      refine Finset.sum_le_sum fun k _ => ?_
      have hKa : K₀ ≤ iterFiveFourthStep Y Z k := hKY.trans (hstep_ge k)
      have hab : iterFiveFourthStep Y Z k ≤ iterFiveFourthStep Y Z (k + 1) :=
        iterFiveFourthStep_mono Y Z hYZ k
      have hbd : (iterFiveFourthStep Y Z (k + 1) : ℝ) ≤
          ((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
        dsimp only [iterFiveFourthStep]
        exact (by exact_mod_cast min_le_right Z _ : (iterFiveFourthStep Y Z (k + 1) : ℝ) ≤
          (Nat.floor (((iterFiveFourthStep Y Z k + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) : ℝ)).trans
          (Nat.floor_le (by positivity))
      exact hMK _ _ hKa hab hbd
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    linarith
  have hscale : modelNorm5 Z / modelNorm5 Y = midScale5 (midPrimes5 Y Z) := by
    have hsdiff : primes5 Z \ primes5 Y = midPrimes5 Y Z := by
      ext p
      simp only [Finset.mem_sdiff, primes5, midPrimes5, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h5, hpZ⟩, hpr⟩, hnot⟩
        exact ⟨⟨by by_contra hle; exact hnot ⟨⟨h5, by omega⟩, hpr⟩, hpZ⟩, h5, hpr⟩
      · rintro ⟨⟨hpY, hpZ⟩, h5, hpr⟩
        exact ⟨⟨⟨h5, hpZ⟩, hpr⟩, fun h => by omega⟩
    have hsub : primes5 Y ⊆ primes5 Z := fun p hp => by
      have h := primes5_prime hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.2.1, h.2.2.trans hYZ⟩, h.1⟩
    have hmn : modelNorm5 Z = modelNorm5 Y * midScale5 (midPrimes5 Y Z) := by
      unfold modelNorm5 midScale5
      rw [← hsdiff, ← mul_inv, mul_comm (∏ p ∈ primes5 Y, _), ← Finset.prod_sdiff hsub]
    rw [hmn, mul_div_cancel_left₀ _ (modelNorm5_pos Y).ne']
  rw [hscale]
  unfold midScale5
  have hterm : ∀ p ∈ midPrimes5 Y Z, (1 - (p : ℝ)⁻¹)⁻¹ ≤ Real.exp ((102 / 100 : ℝ) * ((1 : ℝ) / p)) := by
    intro p hp
    have hpY : Y < p := (midPrimes5_prime hp).1
    have hp100 : (100 : ℝ) ≤ p := by exact_mod_cast (hK₀100.trans (hKY.trans hpY.le))
    have hx0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    have hx1 : (p : ℝ)⁻¹ ≤ 1 / 100 := inv_le_of_inv_le₀ (by positivity) (by linarith)
    have hmul : (1 : ℝ) ≤ (1 - (p : ℝ)⁻¹) * (1 + (102 / 100 : ℝ) * (1 / p)) := by
      rw [one_div]
      nlinarith
    have h1x_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have hle1 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + (102 / 100 : ℝ) * (1 / p) := by
      rw [inv_le_iff_one_le_mul₀ h1x_pos, mul_comm]
      exact hmul
    exact hle1.trans (by simpa [add_comm] using Real.add_one_le_exp ((102 / 100 : ℝ) * (1 / p)))
  rw [← Finset.prod_inv_distrib]
  calc ∏ p ∈ midPrimes5 Y Z, (1 - (p : ℝ)⁻¹)⁻¹
      ≤ ∏ p ∈ midPrimes5 Y Z, Real.exp ((102 / 100 : ℝ) * ((1 : ℝ) / p)) :=
        prod_le_prod_nonneg (midPrimes5 Y Z) _ _ (fun p hp => by
          have hpr := midPrimes5_prime hp
          have h1 : (1 : ℝ) < p := by exact_mod_cast hpr.2.2.2.one_lt
          positivity [sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)]) hterm
    _ = Real.exp (∑ p ∈ midPrimes5 Y Z, (102 / 100 : ℝ) * ((1 : ℝ) / p)) := by
        rw [Real.exp_sum]
    _ = Real.exp ((102 / 100 : ℝ) * ∑ p ∈ midPrimes5 Y Z, (1 : ℝ) / p) := by
        rw [← Finset.mul_sum]
    _ ≤ Real.exp ((102 / 100 : ℝ) * ((m : ℝ) / 4)) := by
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_inv (by norm_num))

private lemma rpow_8_eventually_ge (C : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, C ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := by
  let M : ℕ := Nat.ceil (max C 1)
  filter_upwards [Filter.eventually_ge_atTop (M ^ 12500 : ℕ)] with N hN
  have hM_le : max C 1 ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith [le_max_right C 1]
  have hMN : ((M : ℝ) ^ (12500 : ℕ)) ≤ 2 * (N : ℝ) := by
    have h1 : (M ^ 12500 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [show (0 : ℝ) ≤ N by positivity]
  have hrpow := Real.rpow_le_rpow (by positivity) hMN (by norm_num : (0 : ℝ) ≤ 8 / 100000)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le] at hrpow
  push_cast at hrpow
  rw [show (12500 : ℝ) * (8 / 100000 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow
  exact (le_max_left C 1).trans (hM_le.trans hrpow)

lemma midScale5_Z_Y_eventually :
    ∀ᶠ N : ℕ in Filter.atTop,
      modelNorm5 (Z_cram N) / modelNorm5 (Y_cram N) ≤ 60 ∧
      modelNorm5 (z_chen N - 1) / modelNorm5 (Z_cram N) ≤ 150 := by
  obtain ⟨K₀, hK₀100, hMK⟩ := DraftStage1.mertensSecond_K0_quarter
  filter_upwards [rpow_8_eventually_ge (max (K₀ : ℝ) 100), Filter.eventually_ge_atTop (2 : ℕ)]
    with N hx_ge hN2
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hxK : (K₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := (le_max_left _ _).trans hx_ge
  have hx100 : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := (le_max_right _ _).trans hx_ge
  have hKY : K₀ ≤ Y_cram N := by
    have : (K₀ : ℝ) ≤ (Y_cram N : ℝ) := hxK.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hYZ : Y_cram N ≤ Z_cram N := Nat.ceil_mono
    (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  have hKZ : K₀ ≤ Z_cram N := hKY.trans hYZ
  have hZz : Z_cram N ≤ z_chen N - 1 := by
    have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
    have hx_le_Z : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hZ_lt : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 2 ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
      have hy : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) :=
        hx100.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      have hp : ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ (50 : ℕ) = (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; norm_num
      rw [← hp]
      have hy2 : ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ (2 : ℕ) ≤
          ((2 * (N : ℝ)) ^ (20 / 10000 : ℝ)) ^ (50 : ℕ) :=
        pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith
    have h10_8 : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have : (Z_cram N : ℝ) + 1 ≤ (z_chen N : ℝ) := by linarith
    have hnat : Z_cram N + 1 ≤ z_chen N := by exact_mod_cast this
    omega
  have hpow1 : (Z_cram N : ℝ) ≤ (Y_cram N : ℝ) ^ ((5 / 4 : ℝ) ^ 15) := by
    set x := (2 * (N : ℝ)) ^ (8 / 100000 : ℝ)
    have hZ_le : (Z_cram N : ℝ) ≤ x ^ (25 : ℕ) + 1 := by
      have hxp : x ^ (25 : ℕ) = (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) := by
        dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; norm_num
      rw [hxp]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have h26 : x ^ (25 : ℕ) + 1 ≤ x ^ (26 : ℕ) := by
      have hx25 : 1 ≤ x ^ (25 : ℕ) := one_le_pow₀ (by linarith)
      rw [pow_succ]
      nlinarith
    have hexp26 : (26 : ℝ) ≤ (5 / 4 : ℝ) ^ 15 := by norm_num
    have h26_r : x ^ (26 : ℕ) ≤ x ^ ((5 / 4 : ℝ) ^ 15) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp26
    exact (hZ_le.trans h26).trans (h26_r.trans (Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)))
  have hpow2 : ((z_chen N - 1 : ℕ) : ℝ) ≤ (Z_cram N : ℝ) ^ ((5 / 4 : ℝ) ^ 19) := by
    set y := (2 * (N : ℝ)) ^ (20 / 10000 : ℝ)
    have hy100 : (100 : ℝ) ≤ y := hx100.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    have hz_le : ((z_chen N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hpos : 0 < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by positivity
      have hsub : (⌈(2 * (N : ℝ)) ^ (1 / 8 : ℝ)⌉₊ : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 :=
        Nat.ceil_lt_add_one hpos.le
      have h1 : 1 ≤ z_chen N := Nat.ceil_pos.mpr hpos
      have hcast : ((z_chen N - 1 : ℕ) : ℝ) + 1 = (z_chen N : ℝ) := by exact_mod_cast Nat.sub_add_cancel h1
      change ((z_chen N - 1 : ℕ) : ℝ) ≤ _
      have hzeq : (z_chen N : ℝ) = (⌈(2 * (N : ℝ)) ^ (1 / 8 : ℝ)⌉₊ : ℝ) := rfl
      linarith
    have hyp : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ y ^ (63 : ℕ) := by
      dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hexp63 : (63 : ℝ) ≤ (5 / 4 : ℝ) ^ 19 := by norm_num
    have h63_r : y ^ (63 : ℕ) ≤ y ^ ((5 / 4 : ℝ) ^ 19) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp63
    exact (hz_le.trans hyp).trans (h63_r.trans (Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) (by positivity)))
  have hr1 := midScale5_ratio_le_of_rpow K₀ 15 hK₀100 hKY hYZ hMK hpow1
  have hr2 := midScale5_ratio_le_of_rpow K₀ 19 hK₀100 hKZ hZz hMK hpow2
  have he1 : Real.exp 1 < (272 / 100 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp4 : Real.exp ((102 / 100 : ℝ) * ((15 : ℝ) / 4)) ≤ 60 := by
    have hle4 : (102 / 100 : ℝ) * ((15 : ℝ) / 4) ≤ 4 := by norm_num
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hp4 : (Real.exp 1) ^ 4 ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 4
    exact (Real.exp_le_exp.mpr hle4).trans (h4 ▸ hp4.trans (by norm_num))
  have hexp5 : Real.exp ((102 / 100 : ℝ) * ((19 : ℝ) / 4)) ≤ 150 := by
    have hle5 : (102 / 100 : ℝ) * ((19 : ℝ) / 4) ≤ 5 := by norm_num
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hp5 : (Real.exp 1) ^ 5 ≤ (272 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 5
    exact (Real.exp_le_exp.mpr hle5).trans (h5 ▸ hp5.trans (by norm_num))
  exact ⟨hr1.trans hexp4, hr2.trans hexp5⟩

lemma F_chen_le_C0_pairModel :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ c p : ℕ,
      0 ≤ F_chen N c p ∧ F_chen N c p ≤ 80000 * pairModel N c p := by
  filter_upwards [midScale5_Z_Y_eventually, rpow_8_eventually_ge (100 : ℝ),
      Filter.eventually_ge_atTop (10 ^ 8 : ℕ)]
    with N ⟨_, hZz_ratio⟩ hx100 hN8 c p
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog2N : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hmZ_pos : 0 < modelNorm5 (Z_cram N) := modelNorm5_pos _
  have hmz_pos : 0 < modelNorm5 (z_chen N - 1) := modelNorm5_pos _
  refine ⟨?_, ?_⟩
  · unfold F_chen
    split_ifs
    · exact mul_nonneg hlog2N hmz_pos.le
    · exact le_rfl
  · unfold F_chen pairModel
    split_ifs with hF hP
    · obtain ⟨hpI, _, hchen, hp2_rough⟩ := hF
      have hp_lo : winLo N < p := (Finset.mem_Ioc.mp hpI).1
      have hp_pr : Nat.Prime p := hchen.2.1
      have hZ_lt_winLo : Z_cram N < winLo N := by
        have hx : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 2 < (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by
          have hN_real : (200000000 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 200000000 ≤ 2 * N)
          have hy1 : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) :=
            hx100.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
          have h10 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 - 20 / 10000 : ℝ) := by
            have : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 - 20 / 10000 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            have hsq : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow]
              exact Real.le_sqrt_of_sq_le (by linarith)
            exact hsq.trans this
          have hmul : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) =
              (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (99 / 100 - 20 / 10000 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; ring_nf
          nlinarith
        have hZ_le : (Z_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hwin_ge : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) < (winLo N : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have : (Z_cram N : ℝ) < (winLo N : ℝ) := by linarith
        exact_mod_cast this
      have hp_rough : ∀ q ∈ primes5 (Z_cram N), ¬ q ∣ p := by
        intro q hq hd
        have hqp := primes5_prime hq
        rcases (Nat.dvd_prime hp_pr).mp hd with rfl | rfl
        · omega
        · omega
      have hc1 : cramer5 (Z_cram N) p = modelNorm5 (Z_cram N) := by
        unfold cramer5; rw [ite_eq_left_of_eq_true _ _ (eq_true hp_rough)]
      have hc2 : cramer5 (Z_cram N) (p + 2) = modelNorm5 (Z_cram N) := by
        unfold cramer5; rw [ite_eq_left_of_eq_true _ _ (eq_true hp2_rough)]
      rw [hc1, hc2]
      have hmZ_lower : Real.log (2 * (N : ℝ)) / 1500 ≤ modelNorm5 (Z_cram N) := by
        have h3 := real_log_div_three_le_modelNorm5 (Z_cram N)
        have hlogZ : (20 / 10000 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log ((Z_cram N : ℝ) + 1) := by
          have h1 : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) ≤ (Z_cram N : ℝ) + 1 := by
            unfold Z_cram
            exact (Nat.le_ceil _).trans (by linarith)
          have h2 := Real.log_le_log (by positivity) h1
          rwa [Real.log_rpow (by positivity)] at h2
        linarith
      have hmz_upper : modelNorm5 (z_chen N - 1) ≤ 150 * modelNorm5 (Z_cram N) := by
        rwa [div_le_iff₀ hmZ_pos] at hZz_ratio
      have hlog_upper : Real.log (2 * (N : ℝ)) ≤ 1500 * modelNorm5 (Z_cram N) := by linarith
      calc Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
          ≤ (1500 * modelNorm5 (Z_cram N)) * (150 * modelNorm5 (Z_cram N)) :=
            mul_le_mul hlog_upper hmz_upper hmz_pos.le (by positivity)
        _ = 75000 * (3 * modelNorm5 (Z_cram N) * modelNorm5 (Z_cram N)) := by ring
        _ ≤ 80000 * (3 * modelNorm5 (Z_cram N) * modelNorm5 (Z_cram N)) := by
            nlinarith [sq_nonneg (modelNorm5 (Z_cram N))]
    · exact absurd ⟨hF.1, hF.2.1⟩ hP
    · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds _ _).1) (cramer5_bounds _ _).1)
    · norm_num

lemma prod_primes_mod_avg (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (g : ℕ → ℕ → ℝ) :
    ∑ x ∈ Finset.range (∏ p ∈ S, p), ∏ p ∈ S, g p (x % p) =
      ∏ p ∈ S, ∑ r ∈ Finset.range p, g p r := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp ih =>
    have hp_pr : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let Q := ∏ q ∈ S, q
    have hcop : p.Coprime Q := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_pr (hS_pr q hq)).mpr hne
    let φ : ℕ → ℕ × ℕ := fun x => (x % p, x % Q)
    have hφ_inj : Set.InjOn φ (Finset.range (p * Q) : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_range] at hx hy
      have h1 : Nat.ModEq p x y := congrArg Prod.fst hxy
      have h2 : Nat.ModEq Q x y := congrArg Prod.snd hxy
      have hm : Nat.ModEq (p * Q) x y := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      change x % (p * Q) = y % (p * Q) at hm
      exact Nat.mod_eq_of_lt hx |>.symm.trans (hm.trans (Nat.mod_eq_of_lt hy))
    have hQ_pos : 0 < Q := Finset.prod_pos fun q hq => (hS_pr q hq).pos
    have hφ_map : (Finset.range (p * Q)).image φ = Finset.range p ×ˢ Finset.range Q := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp_pr.pos),
          Finset.mem_range.mpr (Nat.mod_lt _ hQ_pos)⟩
      · rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product, Finset.card_range,
          Finset.card_range, Finset.card_range]
    rw [Finset.prod_insert hp]
    change ∑ x ∈ Finset.range (p * Q), ∏ q ∈ insert p S, g q (x % q) = _
    have heq : ∑ x ∈ Finset.range (p * Q), ∏ q ∈ insert p S, g q (x % q) =
        ∑ z ∈ (Finset.range (p * Q)).image φ, g p z.1 * ∏ q ∈ S, g q (z.2 % q) := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_insert hp]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hd : q ∣ Q := Finset.dvd_prod_of_mem _ hq
      rw [Nat.mod_mod_of_dvd x hd]
    rw [heq, hφ_map, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [ih hS_pr, Finset.prod_insert hp]

/-! ### Block-Brun Upper Sieve and 4-Shift Correlation -/

noncomputable def upperBlock (S : Finset ℕ) (k n : ℕ) : ℝ :=
  ∑ s ∈ S.powerset.filter (fun s => s.card ≤ k),
    if (∏ p ∈ s, p) ∣ n then (-1 : ℝ) ^ s.card else 0

noncomputable def tailBlock (S : Finset ℕ) (k n : ℕ) : ℝ :=
  ∑ s ∈ S.powersetCard (k + 1), if (∏ p ∈ s, p) ∣ n then (1 : ℝ) else 0

lemma upperBlock_props (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (r n : ℕ) :
    0 ≤ upperBlock S (2 * r) n - (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) ∧
    upperBlock S (2 * r) n - (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) ≤ tailBlock S (2 * r) n ∧
    0 ≤ upperBlock S (2 * r) n ∧
    upperBlock S (2 * r) n ≤ ∏ p ∈ S, (1 + if p ∣ n then (1 : ℝ) else 0) := by
  classical
  let w : ℕ → ℝ := fun p => if p ∣ n then (1 : ℝ) else 0
  have hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1 := fun p _ => by dsimp [w]; split_ifs <;> norm_num
  have hbt := bonferroni_elem_tail S w hw (2 * r)
  dsimp only at hbt
  have heven : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
  rw [heven, one_mul] at hbt
  have hprod_eq : (∏ p ∈ S, (1 - w p)) = if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0 := by
    by_cases hall : ∀ p ∈ S, ¬ p ∣ n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      exact Finset.prod_eq_one fun p hp => by dsimp [w]; rw [ite_eq_right_of_eq_false _ _ (eq_false (hall p hp))]; norm_num
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
      push Not at hall
      rcases hall with ⟨p, hpS, hpn⟩
      refine Finset.prod_eq_zero hpS ?_
      dsimp [w]; rw [ite_eq_left_of_eq_true _ _ (eq_true hpn)]; norm_num
  have hterm_eq : ∀ s : Finset ℕ, s ⊆ S →
      (∏ p ∈ s, w p) = if (∏ p ∈ s, p) ∣ n then (1 : ℝ) else 0 := by
    intro s hs
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => hS p (hs hp)
    by_cases hdvd : ∀ p ∈ s, p ∣ n
    · have hprod_dvd : (∏ p ∈ s, p) ∣ n := prod_primes_dvd_of_forall_dvd hpr hdvd
      rw [ite_eq_left_of_eq_true _ _ (eq_true hprod_dvd)]
      exact Finset.prod_eq_one fun p hp => by dsimp [w]; rw [ite_eq_left_of_eq_true _ _ (eq_true (hdvd p hp))]
    · have hnot : ¬ (∏ p ∈ s, p) ∣ n := by
        intro h
        apply hdvd
        intro p hp
        exact (Finset.dvd_prod_of_mem _ hp).trans h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      push Not at hdvd
      rcases hdvd with ⟨p, hps, hpnd⟩
      exact Finset.prod_eq_zero hps (by dsimp [w]; rw [ite_eq_right_of_eq_false _ _ (eq_false hpnd)])
  have htrunc_eq :
      (∑ j ∈ Finset.range (min (2 * r) S.card + 1), (-1 : ℝ) ^ j * ∑ s ∈ S.powersetCard j, ∏ p ∈ s, w p) =
      upperBlock S (2 * r) n := by
    have hpart : S.powerset.filter (fun s => s.card ≤ 2 * r) =
        (Finset.range (min (2 * r) S.card + 1)).biUnion S.powersetCard := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsS, hcard⟩
        exact ⟨s.card, Nat.lt_succ_of_le (le_min hcard (Finset.card_le_card hsS)), hsS, rfl⟩
      · rintro ⟨j, hj, hsS, rfl⟩
        exact ⟨hsS, by omega⟩
    unfold upperBlock
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hss := (Finset.mem_powersetCard.mp hs).1
      have hcard := (Finset.mem_powersetCard.mp hs).2
      rw [hcard, hterm_eq s hss]
      split_ifs <;> ring
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hsi hsj
      exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)
  have htail_eq : (∑ s ∈ S.powersetCard (2 * r + 1), ∏ p ∈ s, w p) = tailBlock S (2 * r) n := by
    unfold tailBlock
    refine Finset.sum_congr rfl fun s hs => hterm_eq s (Finset.mem_powersetCard.mp hs).1
  rw [hprod_eq, htrunc_eq, htail_eq] at hbt
  have hind_nn : (0 : ℝ) ≤ if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0 := by split_ifs <;> norm_num
  have hnn : 0 ≤ upperBlock S (2 * r) n := by linarith [hbt.1, hind_nn]
  have hle_prod : upperBlock S (2 * r) n ≤ ∏ p ∈ S, (1 + w p) := by
    rw [Finset.prod_one_add]
    calc upperBlock S (2 * r) n
        ≤ ∑ s ∈ S.powerset.filter (fun s => s.card ≤ 2 * r), ∏ p ∈ s, w p := by
          unfold upperBlock
          refine Finset.sum_le_sum fun s hs => ?_
          rw [hterm_eq s (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)]
          split_ifs
          · exact (abs_le.mp (by simp : |(-1 : ℝ) ^ s.card| ≤ 1)).2
          · norm_num
      _ ≤ ∑ s ∈ S.powerset, ∏ p ∈ s, w p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun s _ _ => Finset.prod_nonneg fun p hp => (hw p (Finset.mem_powerset.mp ‹_› hp)).1)
  exact ⟨hbt.1, hbt.2, hnn, hle_prod⟩

lemma upperBlock_card_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {r n : ℕ}
    (hcard : S.card ≤ 2 * r) :
    upperBlock S (2 * r) n = (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) ∧
    tailBlock S (2 * r) n = 0 := by
  have htail0 : tailBlock S (2 * r) n = 0 := by
    unfold tailBlock
    have he : S.powersetCard (2 * r + 1) = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    rw [he, Finset.sum_empty]
  have hp := upperBlock_props S hS r n
  rw [htail0] at hp
  exact ⟨by linarith [hp.1, hp.2.1], htail0⟩

lemma upperBlock_mean_upper (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (r : ℕ)
    (hsum1 : ∑ p ∈ S, (1 : ℝ) / p ≤ 1) :
    0 ≤ ∑ s ∈ S.powerset.filter (fun s => s.card ≤ 2 * r),
        (-1 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) ∧
    ∑ s ∈ S.powerset.filter (fun s => s.card ≤ 2 * r),
        (-1 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
      (∏ p ∈ S, (1 - 1 / (p : ℝ))) +
        if S.card ≤ 2 * r then 0 else (∑ p ∈ S, (1 : ℝ) / p) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) := by
  classical
  let w : ℕ → ℝ := fun p => (1 : ℝ) / p
  have hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1 := fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hterm : ∀ s ∈ S.powerset, (-1 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) =
      (-1 : ℝ) ^ s.card * ∏ p ∈ s, w p := by
    intro s _
    dsimp only [w]
    simp only [one_div]
    push_cast
    rw [Finset.prod_inv_distrib, div_eq_mul_inv]
  have hpart : S.powerset.filter (fun s => s.card ≤ 2 * r) =
      (Finset.range (min (2 * r) S.card + 1)).biUnion S.powersetCard := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsS, hcard⟩
      exact ⟨s.card, Nat.lt_succ_of_le (le_min hcard (Finset.card_le_card hsS)), hsS, rfl⟩
    · rintro ⟨j, hj, hsS, rfl⟩
      exact ⟨hsS, by omega⟩
  by_cases hc : S.card ≤ 2 * r
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), add_zero]
    have hfilt : S.powerset.filter (fun s => s.card ≤ 2 * r) = S.powerset := by
      ext s; simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_left_iff_imp]
      intro hs; exact (Finset.card_le_card hs).trans hc
    rw [hfilt, Finset.sum_congr rfl hterm]
    rw [DraftStage1.prod_one_sub_eq_alt_elemSym]
    have hpow_eq : ∑ s ∈ S.powerset, (-1 : ℝ) ^ s.card * ∏ p ∈ s, w p =
        ∑ k ∈ Finset.Ico 0 (S.card + 1), (-1 : ℝ) ^ k * DraftStage1.elemSym S w k := by
      have hp2 : S.powerset = (Finset.range (S.card + 1)).biUnion S.powersetCard := by
        ext s
        simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · intro hs; exact ⟨s.card, Nat.lt_succ_of_le (Finset.card_le_card hs), hs, rfl⟩
        · rintro ⟨j, _, hs, rfl⟩; exact hs
      rw [hp2, Finset.sum_biUnion, Finset.range_eq_Ico]
      · refine Finset.sum_congr rfl fun k _ => ?_
        unfold DraftStage1.elemSym; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro s hsi hsj
        exact hij ((Finset.mem_powersetCard.mp hsi).2.symm.trans (Finset.mem_powersetCard.mp hsj).2)
    rw [hpow_eq, ← Finset.range_eq_Ico, ← DraftStage1.prod_one_sub_eq_alt_elemSym]
    exact ⟨Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hw p hp).2, le_rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have hb := DraftStage1.bonferroni_trunc_bounds S w (fun p hp => (hw p hp).1) hsum1 (2 * r)
    have hsum_eq : ∑ s ∈ S.powerset.filter (fun s => s.card ≤ 2 * r),
        (-1 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) =
        ∑ s ∈ S.powerset.filter (fun s => s.card ≤ 2 * r),
          (-1 : ℝ) ^ s.card * ∏ p ∈ s, w p :=
      Finset.sum_congr rfl fun s hs => hterm s (Finset.mem_filter.mp hs).1
    rw [hsum_eq]
    have hdiff := hb.2.2
    rw [abs_le] at hdiff
    exact ⟨hb.1, by linarith [hdiff.2]⟩

structure BlockBrun5 (Y : ℕ) where
  ι : Type
  fintype_ι : Fintype ι
  decEq_ι : DecidableEq ι
  P : ι → Finset ℕ
  r : ι → ℕ
  D_lim : ℕ
  D_lim_pos : 0 < D_lim
  block_primes : ∀ i p, p ∈ P i → p ∈ primes5 Y
  pairwise_disjoint : Pairwise (fun i j => Disjoint (P i) (P j))
  cover : ∀ p ∈ primes5 Y, ∃ i, p ∈ P i
  block_sum_le : ∀ i, ∑ p ∈ P i, (1 : ℝ) / p ≤ 1 / 4
  block_r_pos : ∀ i, 1 ≤ r i
  tail_err_le :
    (∑ i : ι, if (P i).card ≤ 2 * r i then (0 : ℝ) else
      (1 / 2 : ℝ) ^ (2 * r i + 1) / ((2 * r i + 1).factorial : ℝ)) ≤ 1 / (10 : ℝ) ^ 22
  prod_le_D_lim : ∀ f : ι → Finset ℕ, (∀ i, f i ⊆ P i ∧ (f i).card ≤ 2 * r i) →
    ∏ i : ι, ∏ p ∈ f i, p ≤ D_lim

instance {Y : ℕ} (bb : BlockBrun5 Y) : Fintype bb.ι := bb.fintype_ι
instance {Y : ℕ} (bb : BlockBrun5 Y) : DecidableEq bb.ι := bb.decEq_ι

noncomputable def BlockBrun5.suppHi {Y : ℕ} (bb : BlockBrun5 Y) : Finset ℕ :=
  (Fintype.piFinset (fun i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i))).image
    (fun f => ∏ i : bb.ι, ∏ p ∈ f i, p)

noncomputable def BlockBrun5.wtHi (d : ℕ) : ℝ :=
  if Even d.primeFactors.card then 1 else -1

private lemma prime_dvd_finset_prod_nat {α : Type*} {p : ℕ} (hp : Nat.Prime p)
    (s : Finset α) (f : α → ℕ) (h : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd Nat.zero_lt_one h) (by have := hp.two_le; omega)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with ha' | hs'
    · exact ⟨a, Finset.mem_insert_self a s, ha'⟩
    · rcases ih hs' with ⟨b, hb, hbp⟩
      exact ⟨b, Finset.mem_insert_of_mem hb, hbp⟩

lemma BlockBrun5.primeFactors_prod_eq {Y : ℕ} (bb : BlockBrun5 Y)
    (h : bb.ι → Finset ℕ) (hh : ∀ i, h i ⊆ bb.P i) :
    (∏ i : bb.ι, ∏ p ∈ h i, p).primeFactors = Finset.univ.biUnion h := by
  have hprime_i : ∀ i : bb.ι, ∀ p ∈ h i, Nat.Prime p := fun i p hp =>
    (primes5_prime (bb.block_primes i p (hh i hp))).1
  have hpos : (∏ i : bb.ι, ∏ p ∈ h i, p) ≠ 0 := by
    refine (Finset.prod_pos fun i _ => Finset.prod_pos fun p hp => (hprime_i i p hp).pos).ne'
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_biUnion]
  constructor
  · rintro ⟨hpr, hdvd, _⟩
    obtain ⟨i, _, hi⟩ := prime_dvd_finset_prod_nat hpr Finset.univ _ hdvd
    obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_nat hpr (h i) _ hi
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpr (hprime_i i q hq)).mp hqp
    exact ⟨i, Finset.mem_univ i, hpeq ▸ hq⟩
  · rintro ⟨i, _, hpi⟩
    refine ⟨hprime_i i p hpi, ?_, hpos⟩
    exact (Finset.dvd_prod_of_mem _ hpi).trans
      (Finset.dvd_prod_of_mem (fun j => ∏ r ∈ h j, r) (Finset.mem_univ i))

lemma BlockBrun5.pi_inj {Y : ℕ} (bb : BlockBrun5 Y) :
    Set.InjOn (fun f : bb.ι → Finset ℕ => ∏ i : bb.ι, ∏ p ∈ f i, p)
      (Fintype.piFinset (fun i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)) :
        Set (bb.ι → Finset ℕ)) := by
  intro f hf g hg heq
  rw [Finset.mem_coe, Fintype.mem_piFinset] at hf hg
  have hfP : ∀ i, f i ⊆ bb.P i := fun i => Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1
  have hgP : ∀ i, g i ⊆ bb.P i := fun i => Finset.mem_powerset.mp (Finset.mem_filter.mp (hg i)).1
  have hpf := congrArg Nat.primeFactors heq
  rw [bb.primeFactors_prod_eq f hfP, bb.primeFactors_prod_eq g hgP] at hpf
  ext i p
  constructor
  · intro hp
    have hmem : p ∈ Finset.univ.biUnion g := hpf ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hpj⟩
    by_cases hij : i = j
    · rwa [hij]
    · exact absurd (hgP j hpj) (Finset.disjoint_left.mp (bb.pairwise_disjoint hij) (hfP i hp))
  · intro hp
    have hmem : p ∈ Finset.univ.biUnion f := hpf.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hpj⟩
    by_cases hij : i = j
    · rwa [hij]
    · exact absurd (hfP j hpj) (Finset.disjoint_left.mp (bb.pairwise_disjoint hij) (hgP i hp))

private lemma prod_univ_sum_piFinset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset α) (f : ι → α → ℝ) :
    (∏ i : ι, ∑ x ∈ t i, f i x) = ∑ g ∈ Fintype.piFinset t, ∏ i : ι, f i (g i) := by
  classical
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun g _ i => g i (Finset.mem_univ i))
    (fun g hg => Fintype.mem_piFinset.mpr fun i => (Finset.mem_pi.mp hg) i (Finset.mem_univ i))
    (fun g₁ _ g₂ _ h => by funext i hi; exact congrFun h i)
    (fun g hg => ⟨fun i _ => g i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hg i, rfl⟩)
    (fun g _ => by rw [← Finset.prod_attach (Finset.univ : Finset ι) (fun i => _)])

noncomputable def BlockBrun5.toPreSieveSpec {Y : ℕ} (bb : BlockBrun5 Y) : PreSieveSpec Y where
  D_lim := bb.D_lim
  D_lim_pos := bb.D_lim_pos
  supp := fun t => if t then bb.suppHi else ∅
  wt := fun t d => if t then BlockBrun5.wtHi d else 0
  supp_props := by
    intro t d hd
    cases t
    · simp at hd
    · simp only [↓reduceIte, BlockBrun5.suppHi, Finset.mem_image, Fintype.mem_piFinset,
        Finset.mem_filter, Finset.mem_powerset] at hd
      rcases hd with ⟨f, hf, rfl⟩
      have hpr : ∀ i p, p ∈ f i → Nat.Prime p ∧ p ∈ primes5 Y := fun i p hp =>
        ⟨(primes5_prime (bb.block_primes i p ((hf i).1 hp))).1, bb.block_primes i p ((hf i).1 hp)⟩
      have h1 : 1 ≤ ∏ i : bb.ι, ∏ p ∈ f i, p :=
        Finset.one_le_prod fun i _ => Finset.one_le_prod fun p hp => (hpr i p hp).1.one_lt.le
      have hle : ∏ i : bb.ι, ∏ p ∈ f i, p ≤ bb.D_lim := bb.prod_le_D_lim f hf
      have hsqf : Squarefree (∏ i : bb.ι, ∏ p ∈ f i, p) := by
        let U := Finset.univ.biUnion f
        have hU_eq : ∏ i : bb.ι, ∏ p ∈ f i, p = ∏ q ∈ U, q := by
          refine (Finset.prod_biUnion ?_).symm
          intro i _ j _ hij
          exact Disjoint.mono (hf i).1 (hf j).1 (bb.pairwise_disjoint hij)
        have hU_pr : ∀ q ∈ U, Nat.Prime q := by
          intro q hq
          rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
          exact (hpr i q hqi).1
        rw [hU_eq]
        refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_
        have hdvd : p ∣ ∏ q ∈ U, q := (dvd_mul_right p p).trans hpp
        obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_nat hp U _ hdvd
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hU_pr q hq)).mp hqp
        subst hpeq
        have heq_U : p * ∏ q ∈ U.erase p, q = ∏ q ∈ U, q :=
          Finset.mul_prod_erase U (fun q => q) hq
        have hmul : p * p ∣ p * ∏ q ∈ U.erase p, q := by
          rw [heq_U]
          exact hpp
        have hdiv_erase : p ∣ ∏ q ∈ U.erase p, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
        obtain ⟨q', hq', hqq'⟩ := prime_dvd_finset_prod_nat hp (U.erase p) _ hdiv_erase
        have hq'_pr := hU_pr q' (Finset.mem_of_mem_erase hq')
        exact (Finset.mem_erase.mp hq').1 ((Nat.prime_dvd_prime_iff_eq hp hq'_pr).mp hqq').symm
      have hpf : ∀ p ∈ (∏ i : bb.ι, ∏ p ∈ f i, p).primeFactors, p ∈ primes5 Y := by
        intro p hp
        have hpr_p := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨i, _, hi⟩ := prime_dvd_finset_prod_nat hpr_p Finset.univ _ hdvd
        obtain ⟨q, hq, hqp⟩ := prime_dvd_finset_prod_nat hpr_p (f i) _ hi
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpr_p (hpr i q hq).1).mp hqp
        exact hpeq ▸ (hpr i q hq).2
      exact ⟨h1, hle, hsqf, hpf⟩
  wt_abs_le := by
    intro t d _ ht
    subst ht
    dsimp only [↓reduceIte, BlockBrun5.wtHi]
    split_ifs <;> norm_num
  sandwich := by
    intro n _
    refine ⟨by simp; split_ifs <;> norm_num, ?_⟩
    have hprod_ind : (if ∀ p ∈ primes5 Y, ¬ p ∣ n then (1 : ℝ) else 0) =
        ∏ i : bb.ι, if ∀ p ∈ bb.P i, ¬ p ∣ n then (1 : ℝ) else 0 := by
      by_cases hall : ∀ p ∈ primes5 Y, ¬ p ∣ n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        exact (Finset.prod_eq_one fun i _ =>
          ite_eq_left_of_eq_true _ _ (eq_true fun p hp => hall p (bb.block_primes i p hp))).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
        push Not at hall
        rcases hall with ⟨p, hpY, hpn⟩
        obtain ⟨i, hpi⟩ := bb.cover p hpY
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h => h p hpi hpn)
    have hprod_up :
        (∑ d ∈ bb.suppHi, if d ∣ n then BlockBrun5.wtHi d else 0) =
          ∏ i : bb.ι, upperBlock (bb.P i) (2 * bb.r i) n := by
      unfold BlockBrun5.suppHi
      rw [Finset.sum_image bb.pi_inj]
      unfold upperBlock
      conv_rhs => rw [prod_univ_sum_piFinset]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Fintype.mem_piFinset] at hf
      have hpr_f : ∀ i, ∀ p ∈ f i, Nat.Prime p := fun i p hp =>
        (primes5_prime (bb.block_primes i p ((Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1) hp))).1
      have hdvd_iff : (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n ↔ ∀ i : bb.ι, (∏ p ∈ f i, p) ∣ n := by
        constructor
        · intro h i; exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans h
        · intro h
          have hcop : Pairwise (fun i j => Nat.Coprime (∏ p ∈ f i, p) (∏ p ∈ f j, p)) := by
            intro i j hij
            refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
            have hpP := (Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1) hp
            have hqP := (Finset.mem_powerset.mp (Finset.mem_filter.mp (hf j)).1) hq
            have hne : p ≠ q := fun he => Finset.disjoint_left.mp (bb.pairwise_disjoint hij) hpP (he ▸ hqP)
            exact (Nat.coprime_primes (hpr_f i p hp) (hpr_f j q hq)).mpr hne
          have hprod_dvd : ∀ s : Finset bb.ι, (∀ i ∈ s, (∏ p ∈ f i, p) ∣ n) →
              (∏ i ∈ s, ∏ p ∈ f i, p) ∣ n := by
            intro s hs
            induction s using Finset.induction with
            | empty => simp
            | @insert i s hi ih =>
              rw [Finset.prod_insert hi]
              have hcop_s : Nat.Coprime (∏ p ∈ f i, p) (∏ j ∈ s, ∏ p ∈ f j, p) :=
                Nat.Coprime.prod_right fun j hj => hcop (fun heq => hi (heq ▸ hj))
              exact hcop_s.mul_dvd_of_dvd_of_dvd (hs i (Finset.mem_insert_self i s))
                (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
          exact hprod_dvd Finset.univ (fun i _ => h i)
      have hpf_card : (∏ i : bb.ι, ∏ p ∈ f i, p).primeFactors.card = ∑ i : bb.ι, (f i).card := by
        have hfP : ∀ i, f i ⊆ bb.P i := fun i => Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1
        rw [bb.primeFactors_prod_eq f hfP, Finset.card_biUnion]
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpi hpj
        exact Finset.disjoint_left.mp (bb.pairwise_disjoint hij) (hfP i hpi) (hfP j hpj)
      by_cases hdn : ∀ i : bb.ι, (∏ p ∈ f i, p) ∣ n
      · have h1 : (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n := hdvd_iff.mpr hdn
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        have h2 : ∏ i : bb.ι, (if (∏ p ∈ f i, p) ∣ n then (-1 : ℝ) ^ (f i).card else 0) =
            ∏ i : bb.ι, (-1 : ℝ) ^ (f i).card :=
          Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true (hdn i))
        rw [h2, Finset.prod_pow_eq_pow_sum, ← hpf_card]
        unfold BlockBrun5.wtHi
        rw [neg_one_pow_eq_ite]
      · have h1 : ¬ (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n := mt hdvd_iff.mp hdn
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        push Not at hdn
        rcases hdn with ⟨i, hi⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (ite_eq_right_of_eq_false _ _ (eq_false hi))).symm
    simp only [↓reduceIte, hprod_ind, hprod_up]
    refine prod_le_prod_nonneg Finset.univ _ _ (fun i _ => by split_ifs <;> norm_num) fun i _ => ?_
    have hpr_i : ∀ p ∈ bb.P i, Nat.Prime p := fun p hp => (primes5_prime (bb.block_primes i p hp)).1
    linarith [(upperBlock_props (bb.P i) hpr_i (bb.r i) n).1]
  main_upper := by
    simp only [↓reduceIte]
    unfold BlockBrun5.suppHi
    rw [Finset.sum_image bb.pi_inj]
    have heq_prod :
        ∑ f ∈ Fintype.piFinset (fun i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)),
            BlockBrun5.wtHi (∏ i : bb.ι, ∏ p ∈ f i, p) / ((∏ i : bb.ι, ∏ p ∈ f i, p : ℕ) : ℝ) =
          ∏ i : bb.ι, ∑ s ∈ (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i),
            (-1 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) := by
      conv_rhs => rw [prod_univ_sum_piFinset]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Fintype.mem_piFinset] at hf
      have hfP : ∀ i, f i ⊆ bb.P i := fun i => Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1
      have hpf_card : (∏ i : bb.ι, ∏ p ∈ f i, p).primeFactors.card = ∑ i : bb.ι, (f i).card := by
        rw [bb.primeFactors_prod_eq f hfP, Finset.card_biUnion]
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpi hpj
        exact Finset.disjoint_left.mp (bb.pairwise_disjoint hij) (hfP i hpi) (hfP j hpj)
      unfold BlockBrun5.wtHi
      rw [← neg_one_pow_eq_ite, hpf_card, ← Finset.prod_pow_eq_pow_sum]
      push_cast
      rw [Finset.prod_div_distrib]
    rw [heq_prod]
    let e := fun i : bb.ι =>
      if (bb.P i).card ≤ 2 * bb.r i then (0 : ℝ) else
        (1 / 2 : ℝ) ^ (2 * bb.r i + 1) / ((2 * bb.r i + 1).factorial : ℝ)
    let P_prod := fun i : bb.ι => ∏ p ∈ bb.P i, (1 - 1 / (p : ℝ))
    have hP_ge : ∀ i : bb.ι, (3 / 4 : ℝ) ≤ P_prod i := by
      intro i
      have hsum := bb.block_sum_le i
      have hone_sub : ∀ s : Finset ℕ, (∀ p ∈ s, (0 : ℝ) ≤ 1 / p ∧ (1 : ℝ) / p ≤ 1) →
          1 - ∑ p ∈ s, (1 : ℝ) / p ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
        intro s hs
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha]
          have ha_bd := hs a (Finset.mem_insert_self a s)
          have hih := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
          have hprod_nn : 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) :=
            Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hs p (Finset.mem_insert_of_mem hp)).2
          nlinarith [mul_nonneg (sub_nonneg.mpr ha_bd.2) hprod_nn,
            mul_nonneg ha_bd.1 (Finset.sum_nonneg fun p hp => (hs p (Finset.mem_insert_of_mem hp)).1)]
      have h1 := hone_sub (bb.P i) (fun p hp => by
        have hp5 := (primes5_prime (bb.block_primes i p hp)).2.1
        exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by positivity)⟩)
      linarith
    have hblock_le : ∀ i : bb.ι,
        ∑ s ∈ (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i),
            (-1 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
          P_prod i * Real.exp ((4 / 3 : ℝ) * e i) := by
      intro i
      have hpr_i : ∀ p ∈ bb.P i, Nat.Prime p := fun p hp => (primes5_prime (bb.block_primes i p hp)).1
      have hsum1 : ∑ p ∈ bb.P i, (1 : ℝ) / p ≤ 1 := (bb.block_sum_le i).trans (by norm_num)
      have hup := (upperBlock_mean_upper (bb.P i) hpr_i (bb.r i) hsum1).2
      have herr_le : (if (bb.P i).card ≤ 2 * bb.r i then 0 else
          (∑ p ∈ bb.P i, (1 : ℝ) / p) ^ (2 * bb.r i + 1) / ((2 * bb.r i + 1).factorial : ℝ)) ≤ e i := by
        dsimp only [e]
        split_ifs with hc
        · exact le_rfl
        · refine div_le_div_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun p _ => by positivity) ((bb.block_sum_le i).trans (by norm_num)) _)
            (Nat.cast_nonneg _)
      have hP_pos : 0 < P_prod i := by linarith [hP_ge i]
      have hexp : P_prod i + e i ≤ P_prod i * Real.exp ((4 / 3 : ℝ) * e i) := by
        have h1 : 1 + (4 / 3 : ℝ) * e i ≤ Real.exp ((4 / 3 : ℝ) * e i) := by
          simpa [add_comm] using Real.add_one_le_exp ((4 / 3 : ℝ) * e i)
        have h2 : P_prod i + (4 / 3 : ℝ) * P_prod i * e i ≤ P_prod i * Real.exp ((4 / 3 : ℝ) * e i) := by
          nlinarith [mul_le_mul_of_nonneg_left h1 hP_pos.le]
        have he0 : 0 ≤ e i := by dsimp only [e]; split_ifs <;> positivity
        nlinarith [hP_ge i]
      exact hup.trans ((add_le_add_right herr_le _).trans hexp)
    have hnn_sum : ∀ i : bb.ι, 0 ≤
        ∑ s ∈ (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i),
          (-1 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ) := by
      intro i
      have hpr_i : ∀ p ∈ bb.P i, Nat.Prime p := fun p hp => (primes5_prime (bb.block_primes i p hp)).1
      exact (upperBlock_mean_upper (bb.P i) hpr_i (bb.r i) ((bb.block_sum_le i).trans (by norm_num))).1
    calc ∏ i : bb.ι, ∑ s ∈ (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i),
            (-1 : ℝ) ^ s.card / ((∏ p ∈ s, p : ℕ) : ℝ)
        ≤ ∏ i : bb.ι, (P_prod i * Real.exp ((4 / 3 : ℝ) * e i)) :=
          prod_le_prod_nonneg Finset.univ _ _ (fun i _ => hnn_sum i) (fun i _ => hblock_le i)
      _ = (∏ i : bb.ι, P_prod i) * Real.exp ((4 / 3 : ℝ) * ∑ i : bb.ι, e i) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ (1 + 1 / (10 : ℝ) ^ 13) * (modelNorm5 Y)⁻¹ := by
          have hP_mn : (∏ i : bb.ι, P_prod i) = (modelNorm5 Y)⁻¹ := by
            have hbi : primes5 Y = Finset.univ.biUnion bb.P := by
              ext p
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨fun hp => bb.cover p hp, fun ⟨i, hpi⟩ => bb.block_primes i p hpi⟩
            unfold modelNorm5
            rw [inv_inv, hbi, Finset.prod_biUnion]
            · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun p _ => by simp [one_div]
            · intro i _ j _ hij; exact bb.pairwise_disjoint hij
          rw [hP_mn, mul_comm ((modelNorm5 Y)⁻¹)]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (modelNorm5_pos Y).le)
          have hsum_e : (4 / 3 : ℝ) * ∑ i : bb.ι, e i ≤ 1 / (10 : ℝ) ^ 14 := by
            have := bb.tail_err_le
            linarith
          have hx0 : 0 ≤ (4 / 3 : ℝ) * ∑ i : bb.ι, e i := by
            refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
            dsimp only [e]; split_ifs <;> positivity
          have hexp_le : Real.exp ((4 / 3 : ℝ) * ∑ i : bb.ι, e i) ≤ 1 + 1 / (10 : ℝ) ^ 13 := by
            set x := (4 / 3 : ℝ) * ∑ i : bb.ι, e i
            have h1mx : 0 < 1 - x := by linarith
            have hinv : Real.exp (-x) ≥ 1 - x := by linarith [Real.add_one_le_exp (-x)]
            have hexpx : Real.exp x ≤ (1 - x)⁻¹ := by
              rw [← inv_inv (Real.exp x), ← Real.exp_neg]
              exact inv_anti₀ h1mx hinv
            have hx2 : (1 - x)⁻¹ ≤ 1 + 1 / (10 : ℝ) ^ 13 := by
              rw [inv_le_iff_one_le_mul₀ h1mx]
              nlinarith
            exact hexpx.trans hx2
          exact hexp_le

private lemma sum_fourfifth_pow_le_five (J : ℕ) :
    ∑ j ∈ Finset.range J, (4 / 5 : ℝ) ^ j ≤ 5 := by
  rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
  have h1 : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ J := by positivity
  rw [show ((4 / 5 : ℝ) ^ J - 1) / (4 / 5 - 1) = 5 * (1 - (4 / 5 : ℝ) ^ J) by ring]
  linarith

private lemma sum_quarter_pow_le_four_thirds (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
  have h1 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ J := by positivity
  rw [show ((1 / 4 : ℝ) ^ J - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ J) by ring]
  linarith

private lemma sum_quarter_shift_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ (j - 1) ≤ 7 / 3 := by
  cases J with
  | zero => simp; norm_num
  | succ K =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ (k + 1 - 1) =
        ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k :=
      Finset.sum_congr rfl fun k _ => by simp
    rw [hshift]
    have hle := sum_quarter_pow_le_four_thirds K
    norm_num
    linarith

private lemma inv_factorial_19_le :
    ((Nat.factorial 19 : ℝ))⁻¹ ≤ ((10 ^ 17 : ℕ) : ℝ)⁻¹ := by
  have h6 : Nat.factorial 6 = 720 := by simp [Nat.factorial_succ]
  have h19 : Nat.factorial 19 =
      19 * 18 * 17 * 16 * 15 * 14 * 13 * 12 * 11 * 10 * 9 * 8 * 7 * Nat.factorial 6 := by
    simp only [Nat.factorial_succ]; ring
  have hnat : 10 ^ 17 ≤ Nat.factorial 19 := by rw [h19, h6]; norm_num
  exact inv_anti₀ (by norm_num) (by exact_mod_cast hnat)

lemma exists_blockBrun5_eventually :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ bb : BlockBrun5 (Y_cram N),
        (bb.D_lim : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) ∧
        (Fintype.card bb.ι : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
  obtain ⟨K₀, hK₀100, hMK⟩ := DraftStage1.mertensSecond_K0_quarter
  let smallPrimes := (Finset.Icc 5 K₀).filter Nat.Prime
  let C_small : ℕ := ∏ q ∈ smallPrimes, q
  have hC_pos : 0 < C_small :=
    Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  let C_bound : ℝ := (C_small : ℝ) * (2 : ℝ) ^ (124 : ℕ) + 1
  have hN_pow : ∀ᶠ N : ℕ in Filter.atTop,
      C_bound ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := by
    let M : ℕ := Nat.ceil (max C_bound 1)
    filter_upwards [Filter.eventually_ge_atTop (M ^ 125000 : ℕ)] with N hN
    have hM_le : max C_bound 1 ≤ (M : ℝ) := Nat.le_ceil _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith [le_max_right C_bound 1]
    have hMN : (M : ℝ) ^ (125000 : ℕ) ≤ 2 * (N : ℝ) := by
      have h1 : ((M ^ 125000 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast at h1
      linarith [show (0 : ℝ) ≤ N by positivity]
    have hrpow := Real.rpow_le_rpow (by positivity) hMN (by norm_num : (0 : ℝ) ≤ 8 / 100000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le] at hrpow
    push_cast at hrpow
    rw [show (125000 : ℝ) * (8 / 100000 : ℝ) = 10 by norm_num] at hrpow
    have h16 : (M : ℝ) ≤ (M : ℝ) ^ (10 : ℝ) := by
      have hM1 : (1 : ℝ) ≤ M := by linarith [le_max_right C_bound 1]
      simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 : ℝ) ≤ 10)
    exact (le_max_left C_bound 1).trans (hM_le.trans (h16.trans hrpow))
  have hlog_lim : ∀ᶠ N : ℕ in Filter.atTop,
      ((K₀ + 4 * Nat.log 2 (max 1 (Y_cram N)) + 10 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
    filter_upwards [rpow_8_eventually_ge (Real.exp ((K₀ : ℝ) + 100)),
        Filter.eventually_ge_atTop (10 ^ 10 : ℕ)] with N hN hN10
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hY_pos : 0 < Y_cram N := Nat.ceil_pos.mpr (by positivity)
    have hY_le : (Y_cram N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := by
      have h1 : (Y_cram N : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) :=
        Real.one_le_rpow h2N1 (by norm_num)
      linarith
    have hlog2 : (Nat.log 2 (max 1 (Y_cram N)) : ℝ) ≤ Real.log (Y_cram N : ℝ) / Real.log 2 := by
      rw [max_eq_right hY_pos]
      have hpow2 : (2 : ℝ) ^ (Nat.log 2 (Y_cram N) : ℝ) ≤ (Y_cram N : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast Nat.pow_log_le_self 2 hY_pos.ne'
      have hlog := Real.log_le_log (by positivity) hpow2
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
      exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
    have hlogY_le : Real.log (Y_cram N : ℝ) ≤ Real.log 2 + (8 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have h1 := Real.log_le_log (by exact_mod_cast hY_pos) hY_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity)] at h1
      exact h1
    have hlog2N_ge : (K₀ : ℝ) + 100 ≤ (8 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hN
      rw [Real.log_exp, Real.log_rpow (by positivity)] at h1
      exact h1
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have : Real.exp 1 < 4 := (Real.exp_one_lt_d9.trans (by norm_num))
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; push_cast; norm_num; exact this
      have hlt : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h2 := Real.log_lt_log (Real.exp_pos _) hlt
      simpa [Real.log_exp] using h2.le
    push_cast
    have h4log2 : 4 * (Real.log (Y_cram N : ℝ) / Real.log 2) ≤
        8 * (Real.log 2 + (8 / 100000 : ℝ) * Real.log (2 * (N : ℝ))) := by
      have hdiv : Real.log (Y_cram N : ℝ) / Real.log 2 ≤ 2 * Real.log (Y_cram N : ℝ) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        have hnn : 0 ≤ Real.log (Y_cram N : ℝ) := Real.log_nonneg (by exact_mod_cast hY_pos)
        nlinarith
      linarith
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h := Real.log_le_log (by norm_num) this
      simpa [Real.log_exp] using h
    have hlog_ge_10 : (1000 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by linarith
    linarith
  filter_upwards [rpow_8_eventually_ge (max (K₀ : ℝ) 100), hN_pow, hlog_lim,
      Filter.eventually_ge_atTop (10 : ℕ)] with N hxK0 hNpow hlog_le hN10
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hKY : K₀ ≤ Y_cram N := by
    have h1 : (K₀ : ℝ) ≤ (Y_cram N : ℝ) := ((le_max_left _ _).trans hxK0).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hY100 : 100 ≤ Y_cram N := hK₀100.trans hKY
  let Y := Y_cram N
  let hi1 := max 1 Y
  have hhi1_eq : hi1 = Y := max_eq_right (by omega)
  let J := 4 * Nat.log 2 hi1 + 10
  let cut : ℕ → ℕ := fun j => max K₀ (DraftStage1.iterFourFifth j Y)
  let ι := {p : ℕ // p ∈ smallPrimes} ⊕ Fin J
  let P : ι → Finset ℕ := Sum.elim (fun q => ({q.1} : Finset ℕ))
    (fun j => (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime)
  let r : ι → ℕ := Sum.elim (fun _ => 1) (fun j => 8 + j.1 + (if j.1 = 0 then 2 else 0))
  let D_lim : ℕ := C_small * Y ^ 124
  have hD_pos : 0 < D_lim := mul_pos hC_pos (pow_pos (by omega) 124)
  have hcut_le_Y : ∀ j, cut j ≤ Y := fun j => max_le hKY (DraftStage1.iterFourFifth_le_self Y j)
  have hcut_anti : ∀ j, cut (j + 1) ≤ cut j := fun j =>
    max_le_max_left K₀ (DraftStage1.iterFourFifth_antitone Y j)
  have hcut_J : cut J = K₀ := by
    have hterm := DraftStage1.iterFourFifth_terminates hi1
    have hterm' : DraftStage1.iterFourFifth J Y ≤ 1 := by simpa [J, hhi1_eq] using hterm
    change max K₀ (DraftStage1.iterFourFifth J Y) = K₀
    exact max_eq_left (hterm'.trans (by omega))
  refine ⟨⟨ι, inferInstance, inferInstance, P, r, D_lim, hD_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- block_primes
    intro i p hp
    rcases i with q | j
    · simp only [P, Sum.elim_inl, Finset.mem_singleton] at hp
      subst hp
      have hq := Finset.mem_filter.mp q.2
      have hqI := Finset.mem_Icc.mp hq.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqI.1, hqI.2.trans hKY⟩, hq.2⟩
    · simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp
      have hK_le : K₀ ≤ cut (j.1 + 1) := le_max_left _ _
      have hY_le := hcut_le_Y j.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp.2⟩
  · -- pairwise_disjoint
    intro i₁ i₂ hne
    rcases i₁ with q₁ | j₁ <;> rcases i₂ with q₂ | j₂
    · have hne' : q₁.1 ≠ q₂.1 := fun heq => hne (congrArg Sum.inl (Subtype.ext heq))
      simp only [P, Sum.elim_inl, Finset.disjoint_singleton_left, Finset.mem_singleton]
      exact hne'
    · simp only [P, Sum.elim_inl, Sum.elim_inr, Finset.disjoint_singleton_left,
        Finset.mem_filter, Finset.mem_Ico]
      have hq := (Finset.mem_Icc.mp (Finset.mem_filter.mp q₁.2).1).2
      have hK_le : K₀ ≤ cut (j₂.1 + 1) := le_max_left _ _
      omega
    · simp only [P, Sum.elim_inr, Sum.elim_inl, Finset.disjoint_singleton_right,
        Finset.mem_filter, Finset.mem_Ico]
      have hq := (Finset.mem_Icc.mp (Finset.mem_filter.mp q₂.2).1).2
      have hK_le : K₀ ≤ cut (j₁.1 + 1) := le_max_left _ _
      omega
    · have hne' : j₁.1 ≠ j₂.1 := fun heq => hne (congrArg Sum.inr (Fin.ext heq))
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hmono : cut j₂.1 ≤ cut (j₁.1 + 1) :=
          max_le_max_left K₀ (DraftStage1.iterFourFifth_le_of_le hlt)
        omega
      · have hmono : cut j₁.1 ≤ cut (j₂.1 + 1) :=
          max_le_max_left K₀ (DraftStage1.iterFourFifth_le_of_le hlt)
        omega
  · -- cover
    intro p hp
    have hpr := primes5_prime hp
    by_cases hpK : p ≤ K₀
    · exact ⟨Sum.inl ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.2.1, hpK⟩, hpr.1⟩⟩,
        by simp [P]⟩
    · have hex : ∃ j ≤ J, cut j < p := ⟨J, le_rfl, by rw [hcut_J]; omega⟩
      let j0 := Nat.find hex
      have hj0_spec : j0 ≤ J ∧ cut j0 < p := Nat.find_spec hex
      have hj0_pos : 0 < j0 := by
        by_contra h0
        have hj00 : j0 = 0 := by omega
        have hcut0 : cut 0 = Y := max_eq_right hKY
        have : cut j0 = Y := by simpa [hj00] using hcut0
        omega
      have hprev : ¬ cut (j0 - 1) < p := by
        intro hlt
        exact Nat.find_min hex (Nat.sub_lt hj0_pos Nat.zero_lt_one) ⟨by omega, hlt⟩
      refine ⟨Sum.inr ⟨j0 - 1, by omega⟩, ?_⟩
      simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico]
      have hj0_eq : j0 - 1 + 1 = j0 := by omega
      rw [hj0_eq]
      exact ⟨⟨by omega, by omega⟩, hpr.1⟩
  · -- block_sum_le
    intro i
    rcases i with q | j
    · simp only [P, Sum.elim_inl, Finset.sum_singleton]
      have hq5 : (5 : ℝ) ≤ q.1 := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp q.2).1).1
      rw [one_div_le (by positivity) (by norm_num)]
      linarith
    · simp only [P, Sum.elim_inr]
      have hKa : K₀ ≤ cut (j.1 + 1) := le_max_left _ _
      have hab : cut (j.1 + 1) ≤ cut j.1 := hcut_anti j.1
      have hbd : (cut j.1 : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
        by_cases hc : cut j.1 = K₀
        · rw [hc]
          have h1 : (K₀ : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ ≤ cut (j.1 + 1) + 1)
          have h2 : (1 : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
          exact h1.trans (by simpa using Real.rpow_le_rpow_of_exponent_le h2 (by norm_num : (1 : ℝ) ≤ 5 / 4))
        · have heq : cut j.1 = DraftStage1.iterFourFifth j.1 Y := by
            dsimp only [cut] at hc ⊢
            rcases max_choice K₀ (DraftStage1.iterFourFifth j.1 Y) with h | h
            · exact absurd h hc
            · exact h
          rw [heq]
          have hlt := DraftStage1.iterFourFifth_lt_succ_rpow Y j.1
          have hle2 : ((DraftStage1.iterFourFifth (j.1 + 1) Y + 1 : ℕ) : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (le_max_right K₀ _)
          exact hlt.le.trans (Real.rpow_le_rpow (by positivity) hle2 (by norm_num : (0 : ℝ) ≤ 5 / 4))
      exact hMK (cut (j.1 + 1)) (cut j.1) hKa hab hbd
  · -- block_r_pos
    intro i; rcases i with _ | _ <;> dsimp [r] <;> omega
  · -- tail_err_le
    rw [Fintype.sum_sum_type]
    have h1_0 : ∑ q : {p : ℕ // p ∈ smallPrimes},
        (if (P (Sum.inl q)).card ≤ 2 * r (Sum.inl q) then (0 : ℝ) else
          (1 / 2 : ℝ) ^ (2 * r (Sum.inl q) + 1) / ((2 * r (Sum.inl q) + 1).factorial : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hc : (P (Sum.inl q)).card ≤ 2 * r (Sum.inl q) := by simp [P, r]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    rw [h1_0, zero_add]
    calc ∑ j : Fin J,
          (if (P (Sum.inr j)).card ≤ 2 * r (Sum.inr j) then (0 : ℝ) else
            (1 / 2 : ℝ) ^ (2 * r (Sum.inr j) + 1) / ((2 * r (Sum.inr j) + 1).factorial : ℝ))
        ≤ ∑ j : Fin J, (1 / 2 : ℝ) ^ (2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1) /
            ((2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1).factorial : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [show r (Sum.inr j) = 8 + j.1 + (if j.1 = 0 then 2 else 0) from rfl]
          split_ifs <;> first | positivity | exact le_rfl
      _ ≤ ∑ j : Fin J, ((1 / 2 : ℝ) ^ 19 * ((10 ^ 17 : ℕ) : ℝ)⁻¹) * (1 / 4 : ℝ) ^ (j.1 - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hfac : Nat.factorial 19 ≤ (2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1).factorial :=
            Nat.factorial_le (by split_ifs <;> omega)
          have hpow_le : (1 / 2 : ℝ) ^ (2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1) ≤
              (1 / 2 : ℝ) ^ 19 * (1 / 4 : ℝ) ^ (j.1 - 1) := by
            have hexp : 19 + 2 * (j.1 - 1) ≤ 2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1 := by
              split_ifs <;> omega
            calc (1 / 2 : ℝ) ^ (2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1)
                = ((2 : ℝ) ^ (2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1))⁻¹ := by
                    rw [one_div, inv_pow]
              _ ≤ ((2 : ℝ) ^ (19 + 2 * (j.1 - 1)))⁻¹ :=
                    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hexp)
              _ = (1 / 2 : ℝ) ^ 19 * (1 / 4 : ℝ) ^ (j.1 - 1) := by
                    rw [pow_add, pow_mul, mul_inv, ← inv_pow, ← inv_pow]; norm_num
          rw [div_eq_mul_inv]
          have hfac_r : ((Nat.factorial 19 : ℕ) : ℝ) ≤
              ((2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1).factorial : ℝ) := by
            exact_mod_cast hfac
          have hinv : (((2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1).factorial : ℝ))⁻¹ ≤
              ((Nat.factorial 19 : ℝ))⁻¹ :=
            inv_anti₀ (by exact_mod_cast Nat.factorial_pos 19) hfac_r
          calc (1 / 2 : ℝ) ^ (2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1) *
                  ((2 * (8 + j.1 + (if j.1 = 0 then 2 else 0)) + 1).factorial : ℝ)⁻¹
              ≤ ((1 / 2 : ℝ) ^ 19 * (1 / 4 : ℝ) ^ (j.1 - 1)) * ((Nat.factorial 19 : ℝ))⁻¹ :=
                mul_le_mul hpow_le hinv (by positivity) (by positivity)
            _ ≤ ((1 / 2 : ℝ) ^ 19 * (1 / 4 : ℝ) ^ (j.1 - 1)) * ((10 ^ 17 : ℕ) : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_left inv_factorial_19_le (by positivity)
            _ = ((1 / 2 : ℝ) ^ 19 * ((10 ^ 17 : ℕ) : ℝ)⁻¹) * (1 / 4 : ℝ) ^ (j.1 - 1) := by ring
      _ = ((1 / 2 : ℝ) ^ 19 * ((10 ^ 17 : ℕ) : ℝ)⁻¹) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ (j - 1) := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 / 4 : ℝ) ^ (k - 1))]
      _ ≤ ((1 / 2 : ℝ) ^ 19 * ((10 ^ 17 : ℕ) : ℝ)⁻¹) * (7 / 3) := by
          exact mul_le_mul_of_nonneg_left (sum_quarter_shift_le J) (by positivity)
      _ ≤ 1 / (10 : ℝ) ^ 22 := by norm_num
  · -- prod_le_D_lim
    intro f hf
    rw [Fintype.prod_sum_type]
    have hsm_le : (∏ q : {p : ℕ // p ∈ smallPrimes}, ∏ p ∈ f (Sum.inl q), p) ≤ C_small := by
      have h1 : ∀ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), p) ≤ q.1 := by
        intro q
        have hsub : f (Sum.inl q) ⊆ {q.1} := (hf (Sum.inl q)).1
        by_cases hmem : q.1 ∈ f (Sum.inl q)
        · have heq : f (Sum.inl q) = {q.1} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hmem, fun p hp => Finset.mem_singleton.mp (hsub hp)⟩
          rw [heq, Finset.prod_singleton]
        · have heq : f (Sum.inl q) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
            fun p hp => hmem ((Finset.mem_singleton.mp (hsub hp)) ▸ hp)
          rw [heq, Finset.prod_empty]
          exact (Finset.mem_filter.mp q.2).2.pos
      calc ∏ q : {p : ℕ // p ∈ smallPrimes}, ∏ p ∈ f (Sum.inl q), p
          ≤ ∏ q : {p : ℕ // p ∈ smallPrimes}, q.1 :=
            Finset.prod_le_prod (fun q _ => h1 q)
        _ = C_small := by
            dsimp only [C_small]
            exact Finset.prod_coe_sort smallPrimes (fun q => q)
    have hbig_le : (∏ j : Fin J, ∏ p ∈ f (Sum.inr j), p) ≤ Y ^ 124 := by
      have hreal : ((∏ j : Fin J, ∏ p ∈ f (Sum.inr j), p : ℕ) : ℝ) ≤ (Y : ℝ) ^ (124 : ℕ) := by
        have hterm : ∀ j : Fin J,
            ((∏ p ∈ f (Sum.inr j), p : ℕ) : ℝ) ≤
              (Y : ℝ) ^ ((16 + 2 * (j.1 : ℝ) + (if j.1 = 0 then (4 : ℝ) else 0)) * (4 / 5 : ℝ) ^ j.1) := by
          intro j
          by_cases hcutK : cut j.1 = K₀
          · have hprev_K : cut (j.1 + 1) = K₀ := by
              have h1 := hcut_anti j.1
              have h2 : K₀ ≤ cut (j.1 + 1) := le_max_left _ _
              omega
            have hP_empty : P (Sum.inr j) = ∅ := by
              simp [P, hcutK, hprev_K]
            have hf_empty : f (Sum.inr j) = ∅ :=
              Finset.subset_empty.mp (hP_empty ▸ (hf (Sum.inr j)).1)
            rw [hf_empty, Finset.prod_empty, Nat.cast_one]
            exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Y)) (by positivity)
          · have heq : cut j.1 = DraftStage1.iterFourFifth j.1 Y := by
              dsimp only [cut] at hcutK ⊢
              rcases max_choice K₀ (DraftStage1.iterFourFifth j.1 Y) with h | h
              · exact absurd h hcutK
              · exact h
            let r_j := 8 + j.1 + (if j.1 = 0 then 2 else 0)
            have hprod_nat : (∏ p ∈ f (Sum.inr j), p) ≤ (cut j.1) ^ (2 * r_j) := by
              have hle_cut : ∀ p ∈ f (Sum.inr j), p ≤ cut j.1 := fun p hp => by
                have hpP := (hf (Sum.inr j)).1 hp
                simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hpP
                omega
              have hcard_le : (f (Sum.inr j)).card ≤ 2 * r_j := (hf (Sum.inr j)).2
              have h1 : (∏ p ∈ f (Sum.inr j), p) ≤ (cut j.1) ^ (f (Sum.inr j)).card := by
                calc ∏ p ∈ f (Sum.inr j), p ≤ ∏ _p ∈ f (Sum.inr j), cut j.1 :=
                      Finset.prod_le_prod (fun p hp => hle_cut p hp)
                  _ = (cut j.1) ^ (f (Sum.inr j)).card := by simp
              have hcut_pos : 0 < cut j.1 := lt_of_lt_of_le (by omega) (le_max_left K₀ _)
              exact h1.trans (Nat.pow_le_pow_right hcut_pos hcard_le)
            have hcut_r : (cut j.1 : ℝ) ≤ (Y : ℝ) ^ ((4 / 5 : ℝ) ^ j.1) := by
              rw [heq]
              exact DraftStage1.iterFourFifth_real_le Y j.1
            have hY_pos : (0 : ℝ) ≤ Y := by positivity
            calc ((∏ p ∈ f (Sum.inr j), p : ℕ) : ℝ)
                ≤ (cut j.1 : ℝ) ^ (2 * r_j) := by exact_mod_cast hprod_nat
              _ ≤ ((Y : ℝ) ^ ((4 / 5 : ℝ) ^ j.1)) ^ (2 * r_j) :=
                  pow_le_pow_left₀ (by positivity) hcut_r _
              _ = (Y : ℝ) ^ ((16 + 2 * (j.1 : ℝ) + (if j.1 = 0 then (4 : ℝ) else 0)) * (4 / 5 : ℝ) ^ j.1) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos]
                  congr 1; dsimp only [r_j]; split_ifs <;> push_cast <;> ring
        have hY_pos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
        calc ((∏ j : Fin J, ∏ p ∈ f (Sum.inr j), p : ℕ) : ℝ)
            = ∏ j : Fin J, ((∏ p ∈ f (Sum.inr j), p : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ∏ j : Fin J, (Y : ℝ) ^ ((16 + 2 * (j.1 : ℝ) + (if j.1 = 0 then (4 : ℝ) else 0)) * (4 / 5 : ℝ) ^ j.1) :=
              prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => by positivity) (fun j _ => hterm j)
          _ = (Y : ℝ) ^ (∑ j : Fin J, (16 + 2 * (j.1 : ℝ) + (if j.1 = 0 then (4 : ℝ) else 0)) * (4 / 5 : ℝ) ^ j.1) := by
              rw [Real.rpow_sum_of_pos hY_pos]
          _ ≤ (Y : ℝ) ^ (124 : ℕ) := by
              rw [← Real.rpow_natCast]
              refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Y)) ?_
              rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
                (16 + 2 * (k : ℝ) + (if k = 0 then (4 : ℝ) else 0)) * (4 / 5 : ℝ) ^ k)]
              have h85 := DraftStage1.sum_linear_fourfifth_pow_le_85 J
              have h25 := sum_fourfifth_pow_le_five J
              have h4_le : ∑ j ∈ Finset.range J, (if j = 0 then (4 : ℝ) else 0) * (4 / 5 : ℝ) ^ j ≤ 4 := by
                by_cases hJ : J = 0
                · simp [hJ]
                · have h0 : 0 ∈ Finset.range J := Finset.mem_range.mpr (by omega)
                  rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => absurd h0 h)]
                  norm_num
              have hsplit : ∑ j ∈ Finset.range J,
                    (16 + 2 * (j : ℝ) + (if j = 0 then (4 : ℝ) else 0)) * (4 / 5 : ℝ) ^ j =
                  (∑ j ∈ Finset.range J, (9 + 2 * (j : ℝ)) * (4 / 5 : ℝ) ^ j) +
                    7 * (∑ j ∈ Finset.range J, (4 / 5 : ℝ) ^ j) +
                    ∑ j ∈ Finset.range J, (if j = 0 then (4 : ℝ) else 0) * (4 / 5 : ℝ) ^ j := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [hsplit]
              push_cast
              linarith
      exact_mod_cast hreal
    exact Nat.mul_le_mul hsm_le hbig_le
  · -- (D_lim : ℝ) ≤ (2 * N) ^ (1 / 100)
    have hY_le : (Y : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := by
      have h1 : (Y : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    have hY124 : (Y : ℝ) ^ (124 : ℕ) ≤
        (2 : ℝ) ^ (124 : ℕ) * (2 * (N : ℝ)) ^ (992 / 100000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hY_le 124
      rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (8 / 100000 : ℝ)) 124,
          ← Real.rpow_mul (by positivity)] at h1
      push_cast at h1
      rw [show (8 / 100000 : ℝ) * 124 = 992 / 100000 by norm_num] at h1
      exact h1
    calc (D_lim : ℝ) = (C_small : ℝ) * (Y : ℝ) ^ (124 : ℕ) := by dsimp only [D_lim]; push_cast; rfl
      _ ≤ (C_small : ℝ) * ((2 : ℝ) ^ (124 : ℕ) * (2 * (N : ℝ)) ^ (992 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hY124 (by positivity)
      _ ≤ C_bound * (2 * (N : ℝ)) ^ (992 / 100000 : ℝ) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [C_bound]; linarith
      _ ≤ (2 * (N : ℝ)) ^ (8 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (992 / 100000 : ℝ) :=
          mul_le_mul_of_nonneg_right hNpow (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1; norm_num
  · -- card ι ≤ log (2 * N)
    dsimp only [ι]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    have hsm_card : smallPrimes.card ≤ K₀ := by
      have hsub : smallPrimes ⊆ Finset.Icc 1 K₀ := fun q hq => by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    have hcard_le : smallPrimes.card + J ≤ K₀ + 4 * Nat.log 2 (max 1 Y) + 10 := by
      dsimp only [J]
      rw [hhi1_eq, max_eq_right (by omega : 1 ≤ Y)]
      omega
    exact (by exact_mod_cast hcard_le : ((smallPrimes.card + J : ℕ) : ℝ) ≤ _).trans hlog_le

/-! ### Singular Series and 4-Shift Local Block Factors -/

noncomputable def singSeries5 (m : ℕ) : ℝ :=
  ∏ p ∈ corrPrimes5 m,
    if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)

lemma singSeries5_ge_one (m : ℕ) : 1 ≤ singSeries5 m := by
  unfold singSeries5
  refine prod_ge_one_of_ge_one (corrPrimes5 m) _ fun p hp => ?_
  have hp5 : (5 : ℝ) ≤ p := by
    exact_mod_cast (Finset.mem_filter.mp hp).2
  have hden : (0 : ℝ) < (p : ℝ) - 4 := by linarith
  split_ifs
  · exact (one_le_div hden).mpr (by linarith)
  · exact (one_le_div hden).mpr (by linarith)

lemma singSeries5_le_paperSeries5 (m : ℕ) : singSeries5 m ≤ paperSeries5 m := by
  unfold singSeries5 paperSeries5
  refine prod_le_prod_nonneg (corrPrimes5 m) _ _ (fun p hp => by
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hden : (0 : ℝ) < (p : ℝ) - 4 := by linarith
    have h2 : (0 : ℝ) ≤ (p : ℝ) - 2 := by linarith
    have h3 : (0 : ℝ) ≤ (p : ℝ) - 3 := by linarith
    split_ifs <;> positivity) (fun p hp => ?_)
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  have hden : (0 : ℝ) < (p : ℝ) - 4 := by linarith
  have heq : 1 + 4 / ((p : ℝ) - 4) = (p : ℝ) / ((p : ℝ) - 4) := by
    field_simp [hden.ne']; ring
  rw [heq]
  split_ifs
  · exact div_le_div_of_nonneg_right (by linarith) hden.le
  · exact div_le_div_of_nonneg_right (by linarith) hden.le

noncomputable def blockLocal4 (S : Finset ℕ) (m : ℕ) (w₀ w₁ w₂ w₃ : ℕ → ℝ) : ℝ :=
  let Q := ∏ p ∈ S, p
  ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q,
    w₀ x * w₁ (x + 2) * w₂ (Q - x + m) * w₃ (Q - x + m + 2)

noncomputable def blockStarFactor (m p : ℕ) : ℝ :=
  (1 - 4 / (p : ℝ)) *
    if p ∈ corrPrimes5 m then
      if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)
    else 1

lemma blockStarFactor_pos {m p : ℕ} (hp : 5 ≤ p) : 0 < blockStarFactor m p := by
  unfold blockStarFactor
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < 1 - 4 / (p : ℝ) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hden : (0 : ℝ) < (p : ℝ) - 4 := by linarith
  have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < (p : ℝ) - 3 := by linarith
  refine mul_pos h1 ?_
  split_ifs <;> positivity

lemma blockStarFactor_ge_lower {m p : ℕ} (hp : 5 ≤ p) :
    1 - 4 / (p : ℝ) ≤ blockStarFactor m p := by
  unfold blockStarFactor
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 ≤ 1 - 4 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hden : (0 : ℝ) < (p : ℝ) - 4 := by linarith
  refine le_mul_of_one_le_right h1 ?_
  split_ifs
  · exact (one_le_div hden).mpr (by linarith)
  · exact (one_le_div hden).mpr (by linarith)
  · exact le_rfl

lemma blockLocal4_ind_eq (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p)
    {m : ℕ} (hm_pos : 0 < m) :
    let indS := fun n : ℕ => if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0
    blockLocal4 S m indS indS indS indS = ∏ p ∈ S, blockStarFactor m p := by
  classical
  intro indS
  unfold blockLocal4
  let Q := ∏ p ∈ S, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hprod_sum : ∑ x ∈ Finset.range Q,
      indS x * indS (x + 2) * indS (Q - x + m) * indS (Q - x + m + 2) =
      ∑ x ∈ Finset.range Q, ∏ p ∈ S,
        if x % p ≠ 0 ∧ x % p ≠ p - 2 ∧ x % p ≠ m % p ∧ x % p ≠ (m + 2) % p then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxQ : x < Q := Finset.mem_range.mp hx
    have hind_prod : ∀ n, indS n = ∏ p ∈ S, if p ∣ n then (0 : ℝ) else 1 := fun n => by
      dsimp only [indS]
      by_cases h : ∀ p ∈ S, ¬ p ∣ n
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        exact (Finset.prod_eq_one fun p hp => ite_eq_right_of_eq_false _ _ (eq_false (h p hp))).symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        push Not at h
        rcases h with ⟨p, hp, hpd⟩
        exact (Finset.prod_eq_zero hp (ite_eq_left_of_eq_true (0 : ℝ) 1 (eq_true hpd))).symm
    rw [hind_prod x, hind_prod (x + 2), hind_prod (Q - x + m), hind_prod (Q - x + m + 2)]
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr := (hS p hp).1
    have hp5 := (hS p hp).2
    have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _ hp
    have h0 : p ∣ x ↔ x % p = 0 := Nat.dvd_iff_mod_eq_zero
    have h2 : p ∣ x + 2 ↔ x % p = p - 2 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      have hxp : x % p < p := Nat.mod_lt x hp_pr.pos
      have h2m : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
      rw [h2m]
      constructor
      · intro h
        by_cases hc : x % p + 2 < p
        · rw [Nat.mod_eq_of_lt hc] at h; omega
        · have hsub : x % p + 2 - p < p := by omega
          have hmod : (x % p + 2) % p = x % p + 2 - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
          rw [hmod] at h; omega
      · intro h; rw [h, show p - 2 + 2 = p by omega, Nat.mod_self]
    have hm1 : p ∣ Q - x + m ↔ x % p = m % p := by
      have hsum : Q - x + m + x = Q + m := by omega
      have hmod_sum : (Q - x + m + x) % p = (Q + m) % p := by rw [hsum]
      rw [Nat.add_mod, Nat.add_mod Q m p, Nat.dvd_iff_mod_eq_zero.mp hpQ, zero_add, Nat.mod_mod] at hmod_sum
      rw [Nat.dvd_iff_mod_eq_zero]
      constructor
      · intro h; rw [h, zero_add, Nat.mod_mod] at hmod_sum; exact hmod_sum
      · intro h
        have hlt : (Q - x + m) % p < p := Nat.mod_lt _ hp_pr.pos
        have hm_lt : m % p < p := Nat.mod_lt _ hp_pr.pos
        rw [h] at hmod_sum
        by_contra hnz
        have hsum2 : (Q - x + m) % p + m % p = p + m % p ∨ (Q - x + m) % p + m % p = m % p := by
          by_cases hc : (Q - x + m) % p + m % p < p
          · right; rw [← Nat.mod_eq_of_lt hc]; exact hmod_sum
          · left
            have hsub : (Q - x + m) % p + m % p - p < p := by omega
            have heq : ((Q - x + m) % p + m % p) % p = (Q - x + m) % p + m % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
            rw [heq] at hmod_sum; omega
        omega
    have hm2 : p ∣ Q - x + m + 2 ↔ x % p = (m + 2) % p := by
      have hsum : Q - x + m + 2 + x = Q + (m + 2) := by omega
      have hmod_sum : (Q - x + m + 2 + x) % p = (Q + (m + 2)) % p := by rw [hsum]
      rw [Nat.add_mod, Nat.add_mod Q (m + 2) p, Nat.dvd_iff_mod_eq_zero.mp hpQ, zero_add, Nat.mod_mod] at hmod_sum
      rw [Nat.dvd_iff_mod_eq_zero]
      constructor
      · intro h; rw [h, zero_add, Nat.mod_mod] at hmod_sum; exact hmod_sum
      · intro h
        have hlt : (Q - x + m + 2) % p < p := Nat.mod_lt _ hp_pr.pos
        have hm_lt : (m + 2) % p < p := Nat.mod_lt _ hp_pr.pos
        rw [h] at hmod_sum
        by_contra hnz
        have hsum2 : (Q - x + m + 2) % p + (m + 2) % p = p + (m + 2) % p ∨
            (Q - x + m + 2) % p + (m + 2) % p = (m + 2) % p := by
          by_cases hc : (Q - x + m + 2) % p + (m + 2) % p < p
          · right; rw [← Nat.mod_eq_of_lt hc]; exact hmod_sum
          · left
            have hsub : (Q - x + m + 2) % p + (m + 2) % p - p < p := by omega
            have heq : ((Q - x + m + 2) % p + (m + 2) % p) % p = (Q - x + m + 2) % p + (m + 2) % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
            rw [heq] at hmod_sum; omega
        omega
    simp only [h0, h2, hm1, hm2]
    by_cases c0 : x % p = 0 <;> by_cases c2 : x % p = p - 2 <;>
      by_cases cm1 : x % p = m % p <;> by_cases cm2 : x % p = (m + 2) % p <;>
      simp [c0, c2, cm1, cm2]
  dsimp only
  dsimp only [Q] at hprod_sum ⊢
  let g_mod : ℕ → ℕ → ℝ := fun p r =>
    if r ≠ 0 ∧ r ≠ p - 2 ∧ r ≠ m % p ∧ r ≠ (m + 2) % p then (1 : ℝ) else 0
  have hprod_sum' : ∑ x ∈ Finset.range (∏ p ∈ S, p),
      indS x * indS (x + 2) * indS (∏ p ∈ S, p - x + m) * indS (∏ p ∈ S, p - x + m + 2) =
      ∑ x ∈ Finset.range (∏ p ∈ S, p), ∏ p ∈ S, g_mod p (x % p) := hprod_sum
  rw [hprod_sum', prod_primes_mod_avg S (fun p hp => (hS p hp).1) g_mod]
  push_cast
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr := (hS p hp).1
  have hp5 := (hS p hp).2
  let bad : Finset ℕ := {0, p - 2, m % p, (m + 2) % p}
  have hbad_sub : bad ⊆ Finset.range p := by
    intro a ha
    rw [Finset.mem_range]
    simp only [bad, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hp_pr.pos
    · omega
    · exact Nat.mod_lt m hp_pr.pos
    · exact Nat.mod_lt (m + 2) hp_pr.pos
  have hsum_card : ∑ r ∈ Finset.range p,
      (if r ≠ 0 ∧ r ≠ p - 2 ∧ r ≠ m % p ∧ r ≠ (m + 2) % p then (1 : ℝ) else 0) =
      ((p - bad.card : ℕ) : ℝ) := by
    have hfilt : (Finset.range p).filter (fun r => r ≠ 0 ∧ r ≠ p - 2 ∧ r ≠ m % p ∧ r ≠ (m + 2) % p) =
        Finset.range p \ bad := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, bad,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset hbad_sub, Finset.card_range]
  rw [mul_comm, hsum_card]
  have hne02 : (0 : ℕ) ≠ p - 2 := by omega
  have hnem : m % p ≠ (m + 2) % p := by
    intro h
    have hmeq : Nat.ModEq p m (m + 2) := h
    have h2 : p ∣ 2 := by simpa using (Nat.modEq_iff_dvd' (by omega : m ≤ m + 2)).mp hmeq
    have := Nat.le_of_dvd (by decide) h2
    omega
  have hcorr_iff : p ∈ corrPrimes5 m ↔ (p ∣ m ∨ p ∣ m + 2 ∨ p ∣ m + 4) := by
    simp only [corrPrimes5, Finset.mem_filter, Nat.mem_primeFactors]
    have h0 : m * (m + 2) * (m + 4) ≠ 0 := by positivity
    constructor
    · rintro ⟨⟨_, hdvd, _⟩, _⟩
      rcases hp_pr.dvd_mul.mp hdvd with h1 | h4
      · rcases hp_pr.dvd_mul.mp h1 with hm | h2
        · exact Or.inl hm
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h4)
    · rintro (hm | h2 | h4)
      · exact ⟨⟨hp_pr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _, h0⟩, hp5⟩
      · exact ⟨⟨hp_pr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _, h0⟩, hp5⟩
      · exact ⟨⟨hp_pr, dvd_mul_of_dvd_right h4 _, h0⟩, hp5⟩
  have hmod_p2 : (m + 2) % p = (m % p + 2) % p := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < p)]
  have hmod_p4 : (m + 4) % p = ((m + 2) % p + 2) % p := by
    rw [show m + 4 = (m + 2) + 2 by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < p)]
  have hm2_iff : p ∣ m + 2 ↔ m % p = p - 2 := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod_p2]
    have hmp : m % p < p := Nat.mod_lt m hp_pr.pos
    constructor
    · intro h
      by_cases hc : m % p + 2 < p
      · rw [Nat.mod_eq_of_lt hc] at h; omega
      · have hsub : m % p + 2 - p < p := by omega
        have hmod : (m % p + 2) % p = m % p + 2 - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
        rw [hmod] at h; omega
    · intro h; rw [h, show p - 2 + 2 = p by omega, Nat.mod_self]
  have hm4_iff : p ∣ m + 4 ↔ (m + 2) % p = p - 2 := by
    rw [Nat.dvd_iff_mod_eq_zero, hmod_p4]
    have hm2p : (m + 2) % p < p := Nat.mod_lt _ hp_pr.pos
    constructor
    · intro h
      by_cases hc : (m + 2) % p + 2 < p
      · rw [Nat.mod_eq_of_lt hc] at h; omega
      · have hsub : (m + 2) % p + 2 - p < p := by omega
        have hmod : ((m + 2) % p + 2) % p = (m + 2) % p + 2 - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
        rw [hmod] at h; omega
    · intro h; rw [h, show p - 2 + 2 = p by omega, Nat.mod_self]
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hp4_pos : (0 : ℝ) < (p : ℝ) - 4 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  unfold blockStarFactor
  by_cases hcp : p ∈ corrPrimes5 m
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcp)]
    by_cases hm2 : p ∣ m + 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm2)]
      have hbad_eq : bad = {0, p - 2} := by
        have hm0 : m % p = p - 2 := hm2_iff.mp hm2
        have hm20 : (m + 2) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hm2
        dsimp only [bad]; rw [hm0, hm20]
        ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hcard2 : bad.card = 2 := by rw [hbad_eq, Finset.card_pair hne02]
      rw [hcard2]
      have hcast : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by omega)
      rw [hcast]; field_simp [hp_pos_r.ne', hp4_pos.ne']
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm2)]
      have hm_or_m4 : p ∣ m ∨ p ∣ m + 4 := by
        rcases hcorr_iff.mp hcp with hm | h2 | h4
        · exact Or.inl hm
        · exact absurd h2 hm2
        · exact Or.inr h4
      have hcard3 : bad.card = 3 := by
        rcases hm_or_m4 with hm0 | hm4
        · have hm_eq : m % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hm0
          have hm2_eq : (m + 2) % p = 2 := by
            rw [hmod_p2, hm_eq, zero_add, Nat.mod_eq_of_lt (by omega)]
          have hbad_eq : bad = {0, p - 2, 2} := by
            dsimp only [bad]; rw [hm_eq, hm2_eq]
            ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [hbad_eq, Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · have hm2_eq : (m + 2) % p = p - 2 := hm4_iff.mp hm4
          have hm_ne0 : m % p ≠ 0 := by
            intro h
            have : (m + 2) % p = 2 := by rw [hmod_p2, h, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
          have hm_ne2 : m % p ≠ p - 2 := mt hm2_iff.mpr hm2
          have hbad_eq : bad = {m % p, 0, p - 2} := by
            dsimp only [bad]; rw [hm2_eq]
            ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          rw [hbad_eq, Finset.card_insert_of_notMem, Finset.card_pair hne02]
          simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hm_ne0, hm_ne2⟩
      rw [hcard3]
      have hcast : ((p - 3 : ℕ) : ℝ) = (p : ℝ) - 3 := Nat.cast_sub (by omega)
      rw [hcast]; field_simp [hp_pos_r.ne', hp4_pos.ne']
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcp), mul_one]
    have hnot : ¬ p ∣ m ∧ ¬ p ∣ m + 2 ∧ ¬ p ∣ m + 4 := by
      refine ⟨fun h => hcp (hcorr_iff.mpr (Or.inl h)),
        fun h => hcp (hcorr_iff.mpr (Or.inr (Or.inl h))),
        fun h => hcp (hcorr_iff.mpr (Or.inr (Or.inr h)))⟩
    have hm_ne0 : m % p ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hnot.1
    have hm2_ne0 : (m + 2) % p ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hnot.2.1
    have hm_ne2 : m % p ≠ p - 2 := mt hm2_iff.mpr hnot.2.1
    have hm2_ne2 : (m + 2) % p ≠ p - 2 := mt hm4_iff.mpr hnot.2.2
    have hcard4 : bad.card = 4 := by
      dsimp only [bad]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hnem]
      · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hm_ne2.symm, hm2_ne2.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨hne02, hm_ne0.symm, hm2_ne0.symm⟩
    rw [hcard4]
    have hcast : ((p - 4 : ℕ) : ℝ) = (p : ℝ) - 4 := Nat.cast_sub (by omega)
    rw [hcast]; field_simp [hp_pos_r.ne']

private lemma local4_tail_core (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p)
    (hsum : ∑ p ∈ S, (1 : ℝ) / p ≤ 1 / 4) (r : ℕ)
    (bad0 bad1 bad2 bad3 : ℕ → ℕ)
    (h0_lt : ∀ p ∈ S, bad0 p < p)
    (h01 : ∀ p ∈ S, bad0 p ≠ bad1 p)
    (h23 : ∀ p ∈ S, bad2 p ≠ bad3 p) :
    ((∏ p ∈ S, (p : ℝ))⁻¹) *
      ∑ s ∈ S.powersetCard (2 * r + 1),
        ∏ p ∈ S, ∑ a ∈ Finset.range p,
          (if p ∈ s then (if a = bad0 p then (1 : ℝ) else 0) else (1 + if a = bad0 p then 1 else 0)) *
          (1 + if a = bad1 p then 1 else 0) *
          (1 + if a = bad2 p then 1 else 0) *
          (1 + if a = bad3 p then 1 else 0) ≤
      5 * (if S.card ≤ 2 * r then 0 else (1 / 2 : ℝ) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) := by
  by_cases hcard : S.card ≤ 2 * r
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcard), mul_zero,
      Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty, mul_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcard)]
    have hterm_s : ∀ s ∈ S.powersetCard (2 * r + 1),
        ((∏ p ∈ S, (p : ℝ))⁻¹) *
          ∏ p ∈ S, ∑ a ∈ Finset.range p,
            (if p ∈ s then (if a = bad0 p then (1 : ℝ) else 0) else (1 + if a = bad0 p then 1 else 0)) *
            (1 + if a = bad1 p then 1 else 0) *
            (1 + if a = bad2 p then 1 else 0) *
            (1 + if a = bad3 p then 1 else 0) ≤
          5 * ∏ p ∈ s, (2 / (p : ℝ)) := by
      intro s hs
      have hsS : s ⊆ S := (Finset.mem_powersetCard.mp hs).1
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      have hfactor : ∀ p ∈ S,
          (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p,
            (if p ∈ s then (if a = bad0 p then (1 : ℝ) else 0) else (1 + if a = bad0 p then 1 else 0)) *
            (1 + if a = bad1 p then 1 else 0) *
            (1 + if a = bad2 p then 1 else 0) *
            (1 + if a = bad3 p then 1 else 0) ≤
          if p ∈ s then 2 / (p : ℝ) else Real.exp (6 / (p : ℝ)) := by
        intro p hp
        have hp_pr := (hS p hp).1
        have hp5 := (hS p hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        by_cases hps : p ∈ s
        · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true hps)]
          have hsum_s : ∑ a ∈ Finset.range p,
              (if a = bad0 p then (1 : ℝ) else 0) * (1 + if a = bad1 p then 1 else 0) *
                (1 + if a = bad2 p then 1 else 0) * (1 + if a = bad3 p then 1 else 0) ≤ 2 := by
            have heq : ∀ a ∈ Finset.range p,
                (if a = bad0 p then (1 : ℝ) else 0) * (1 + if a = bad1 p then 1 else 0) *
                  (1 + if a = bad2 p then 1 else 0) * (1 + if a = bad3 p then 1 else 0) =
                if a = bad0 p then (1 + if bad0 p = bad1 p then 1 else 0) *
                  (1 + if bad0 p = bad2 p then 1 else 0) * (1 + if bad0 p = bad3 p then 1 else 0) else 0 := by
              intro a _
              by_cases ha0 : a = bad0 p
              · subst ha0; simp
              · rw [ite_eq_right_of_eq_false _ _ (eq_false ha0),
                    ite_eq_right_of_eq_false _ _ (eq_false ha0)]
                ring
            rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq',
                ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.mpr (h0_lt p hp)))]
            rw [ite_eq_right_of_eq_false _ _ (eq_false (h01 p hp)), add_zero, one_mul]
            by_cases c2 : bad0 p = bad2 p <;> by_cases c3 : bad0 p = bad3 p
            · exact absurd (c2.symm.trans c3) (h23 p hp)
            · rw [ite_eq_left_of_eq_true _ _ (eq_true c2), ite_eq_right_of_eq_false _ _ (eq_false c3)]
              norm_num
            · rw [ite_eq_right_of_eq_false _ _ (eq_false c2), ite_eq_left_of_eq_true _ _ (eq_true c3)]
              norm_num
            · rw [ite_eq_right_of_eq_false _ _ (eq_false c2), ite_eq_right_of_eq_false _ _ (eq_false c3)]
              norm_num
          calc (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, _
              ≤ (p : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsum_s (by positivity)
            _ = 2 / (p : ℝ) := by ring
        · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false hps)]
          have hterm_ns : ∀ a ∈ Finset.range p,
              (1 + if a = bad0 p then (1 : ℝ) else 0) * (1 + if a = bad1 p then 1 else 0) *
                (1 + if a = bad2 p then 1 else 0) * (1 + if a = bad3 p then 1 else 0) ≤
              1 + 2 * ((if a = bad0 p then (1 : ℝ) else 0) + (if a = bad1 p then 1 else 0)) +
                ((if a = bad2 p then 1 else 0) + (if a = bad3 p then 1 else 0)) := by
            intro a _
            set u0 : ℝ := if a = bad0 p then 1 else 0
            set u1 : ℝ := if a = bad1 p then 1 else 0
            set u2 : ℝ := if a = bad2 p then 1 else 0
            set u3 : ℝ := if a = bad3 p then 1 else 0
            have hu01_mul : u0 * u1 = 0 := by
              by_cases c0 : a = bad0 p
              · have c1 : a ≠ bad1 p := fun h => h01 p hp (c0.symm.trans h)
                dsimp [u0, u1]
                rw [ite_eq_left_of_eq_true _ _ (eq_true c0), ite_eq_right_of_eq_false _ _ (eq_false c1)]
                ring
              · dsimp [u0]; rw [ite_eq_right_of_eq_false _ _ (eq_false c0)]; ring
            have hu23_mul : u2 * u3 = 0 := by
              by_cases c2 : a = bad2 p
              · have c3 : a ≠ bad3 p := fun h => h23 p hp (c2.symm.trans h)
                dsimp [u2, u3]
                rw [ite_eq_left_of_eq_true _ _ (eq_true c2), ite_eq_right_of_eq_false _ _ (eq_false c3)]
                ring
              · dsimp [u2]; rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]; ring
            have hu01_nn : 0 ≤ u0 + u1 := by dsimp [u0, u1]; positivity
            have hu23_le : u2 + u3 ≤ 1 := by
              by_cases c2 : a = bad2 p <;> by_cases c3 : a = bad3 p
              · exact absurd (c2.symm.trans c3) (h23 p hp)
              · dsimp [u2, u3]
                rw [ite_eq_left_of_eq_true _ _ (eq_true c2), ite_eq_right_of_eq_false _ _ (eq_false c3)]
                norm_num
              · dsimp [u2, u3]
                rw [ite_eq_right_of_eq_false _ _ (eq_false c2), ite_eq_left_of_eq_true _ _ (eq_true c3)]
                norm_num
              · dsimp [u2, u3]
                rw [ite_eq_right_of_eq_false _ _ (eq_false c2), ite_eq_right_of_eq_false _ _ (eq_false c3)]
                norm_num
            have hprod_eq : (1 + u0) * (1 + u1) * (1 + u2) * (1 + u3) =
                1 + (u0 + u1) + (u2 + u3) + (u0 + u1) * (u2 + u3) := by
              linear_combination (1 + u2) * (1 + u3) * hu01_mul + (1 + u0 + u1) * hu23_mul
            rw [hprod_eq]
            nlinarith [mul_le_mul_of_nonneg_left hu23_le hu01_nn]
          have hsum_ns : ∑ a ∈ Finset.range p,
              (1 + if a = bad0 p then (1 : ℝ) else 0) * (1 + if a = bad1 p then 1 else 0) *
                (1 + if a = bad2 p then 1 else 0) * (1 + if a = bad3 p then 1 else 0) ≤ (p : ℝ) + 6 := by
            calc ∑ a ∈ Finset.range p, _
                ≤ ∑ a ∈ Finset.range p, (1 + 2 * ((if a = bad0 p then (1 : ℝ) else 0) +
                    (if a = bad1 p then 1 else 0)) + ((if a = bad2 p then 1 else 0) +
                    (if a = bad3 p then 1 else 0))) := Finset.sum_le_sum hterm_ns
              _ = (p : ℝ) + 2 * ((∑ a ∈ Finset.range p, if a = bad0 p then (1 : ℝ) else 0) +
                    ∑ a ∈ Finset.range p, if a = bad1 p then (1 : ℝ) else 0) +
                    ((∑ a ∈ Finset.range p, if a = bad2 p then (1 : ℝ) else 0) +
                    ∑ a ∈ Finset.range p, if a = bad3 p then (1 : ℝ) else 0) := by
                  simp only [Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_range, nsmul_eq_mul, mul_one]
                  rw [← Finset.mul_sum, Finset.sum_add_distrib]
              _ ≤ (p : ℝ) + 2 * (1 + 1) + (1 + 1) := by
                  have hle1 : ∀ b : ℕ, ∑ a ∈ Finset.range p, (if a = b then (1 : ℝ) else 0) ≤ 1 := fun b => by
                    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
                  linarith [hle1 (bad0 p), hle1 (bad1 p), hle1 (bad2 p), hle1 (bad3 p)]
              _ = (p : ℝ) + 6 := by ring
          calc (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, _
              ≤ (p : ℝ)⁻¹ * ((p : ℝ) + 6) := mul_le_mul_of_nonneg_left hsum_ns (by positivity)
            _ = 1 + 6 / (p : ℝ) := by field_simp [hp_pos.ne']
            _ ≤ Real.exp (6 / (p : ℝ)) := by simpa [add_comm] using Real.add_one_le_exp (6 / (p : ℝ))
      have hprod_f : (∏ p ∈ S, (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, _) ≤
          ∏ p ∈ S, if p ∈ s then 2 / (p : ℝ) else Real.exp (6 / (p : ℝ)) :=
        prod_le_prod_nonneg S _ _ (fun p hp => by
          have : 0 < p := (hS p hp).1.pos
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => by positivity)) hfactor
      have hsplit_p : (∏ p ∈ S, if p ∈ s then 2 / (p : ℝ) else Real.exp (6 / (p : ℝ))) =
          (∏ p ∈ s, (2 / (p : ℝ))) * ∏ p ∈ S \ s, Real.exp (6 / (p : ℝ)) := by
        rw [← Finset.prod_sdiff hsS, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun p hp =>
            ite_eq_left_of_eq_true _ _ (eq_true hp)
        · refine Finset.prod_congr rfl fun p hp =>
            ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_sdiff.mp hp).2)
      have hexp_le : (∏ p ∈ S \ s, Real.exp (6 / (p : ℝ))) ≤ 5 := by
        rw [← Real.exp_sum]
        have hsum_le : ∑ p ∈ S \ s, 6 / (p : ℝ) ≤ 3 / 2 := by
          have h1 : ∑ p ∈ S \ s, 6 / (p : ℝ) ≤ ∑ p ∈ S, 6 / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun _ _ _ => by positivity)
          have h2 : ∑ p ∈ S, 6 / (p : ℝ) = 6 * ∑ p ∈ S, (1 : ℝ) / p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          linarith
        have h32 : Real.exp (3 / 2 : ℝ) ≤ 5 := by
          have he1 : Real.exp 1 < (272 / 100 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
          have h13 : (Real.exp 1) ^ 3 < 25 :=
            (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide : 3 ≠ 0)).trans (by norm_num)
          have h3 : Real.exp (3 / 2 : ℝ) ^ 2 = (Real.exp 1) ^ 3 := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; push_cast; norm_num
          nlinarith [Real.exp_pos (3 / 2 : ℝ), Real.exp_pos 1]
        exact (Real.exp_le_exp.mpr hsum_le).trans h32
      calc ∏ p ∈ S, (p : ℝ)⁻¹ * ∑ a ∈ Finset.range p, _
          ≤ (∏ p ∈ s, (2 / (p : ℝ))) * ∏ p ∈ S \ s, Real.exp (6 / (p : ℝ)) := hprod_f.trans_eq hsplit_p
        _ ≤ (∏ p ∈ s, (2 / (p : ℝ))) * 5 :=
            mul_le_mul_of_nonneg_left hexp_le (Finset.prod_nonneg fun _ _ => by positivity)
        _ = 5 * ∏ p ∈ s, (2 / (p : ℝ)) := by ring
    calc ((∏ p ∈ S, (p : ℝ))⁻¹) * ∑ s ∈ S.powersetCard (2 * r + 1), _
        = ∑ s ∈ S.powersetCard (2 * r + 1), ((∏ p ∈ S, (p : ℝ))⁻¹) * _ := Finset.mul_sum _ _ _
      _ ≤ ∑ s ∈ S.powersetCard (2 * r + 1), 5 * ∏ p ∈ s, (2 / (p : ℝ)) :=
          Finset.sum_le_sum hterm_s
      _ = 5 * DraftStage1.elemSym S (fun p => 2 / (p : ℝ)) (2 * r + 1) := by
          rw [← Finset.mul_sum]; rfl
      _ ≤ 5 * ((∑ p ∈ S, 2 / (p : ℝ)) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (DraftStage1.elemSym_le_pow_div_factorial S _ (fun _ _ => by positivity) _) (by norm_num)
      _ ≤ 5 * ((1 / 2 : ℝ) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => by positivity) ?_ _) (Nat.cast_nonneg _)) (by norm_num)
          have h2 : ∑ p ∈ S, 2 / (p : ℝ) = 2 * ∑ p ∈ S, (1 : ℝ) / p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          linarith

private lemma mod_range_congr_block (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p) (m : ℕ) :
    let Q := ∏ p ∈ S, p
    ∀ p ∈ S, ∀ x ∈ Finset.range Q,
      (p ∣ x ↔ x % p = 0) ∧
      (p ∣ x + 2 ↔ x % p = p - 2) ∧
      (p ∣ Q - x + m ↔ x % p = m % p) ∧
      (p ∣ Q - x + m + 2 ↔ x % p = (m + 2) % p) := by
  intro Q p hp x hx
  have hxQ : x < Q := Finset.mem_range.mp hx
  have hp_pr := (hS p hp).1
  have hp5 := (hS p hp).2
  have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _ hp
  refine ⟨Nat.dvd_iff_mod_eq_zero, ?_, ?_, ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    have hxp : x % p < p := Nat.mod_lt x hp_pr.pos
    rw [Nat.mod_eq_of_lt (by omega : 2 < p)]
    constructor
    · intro h
      by_cases hc : x % p + 2 < p
      · rw [Nat.mod_eq_of_lt hc] at h; omega
      · have hsub : x % p + 2 - p < p := by omega
        have hmod : (x % p + 2) % p = x % p + 2 - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
        rw [hmod] at h; omega
    · intro h; rw [h, show p - 2 + 2 = p by omega, Nat.mod_self]
  · have hsum : Q - x + m + x = Q + m := by omega
    have hmod_sum : (Q - x + m + x) % p = (Q + m) % p := by rw [hsum]
    rw [Nat.add_mod, Nat.add_mod Q m p, Nat.dvd_iff_mod_eq_zero.mp hpQ, zero_add, Nat.mod_mod] at hmod_sum
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h; rw [h, zero_add, Nat.mod_mod] at hmod_sum; exact hmod_sum
    · intro h
      have hlt : (Q - x + m) % p < p := Nat.mod_lt _ hp_pr.pos
      have hm_lt : m % p < p := Nat.mod_lt _ hp_pr.pos
      rw [h] at hmod_sum
      by_contra hnz
      have hsum2 : (Q - x + m) % p + m % p = p + m % p ∨ (Q - x + m) % p + m % p = m % p := by
        by_cases hc : (Q - x + m) % p + m % p < p
        · right; rw [← Nat.mod_eq_of_lt hc]; exact hmod_sum
        · left
          have hsub : (Q - x + m) % p + m % p - p < p := by omega
          have heq : ((Q - x + m) % p + m % p) % p = (Q - x + m) % p + m % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
          rw [heq] at hmod_sum; omega
      omega
  · have hsum : Q - x + m + 2 + x = Q + (m + 2) := by omega
    have hmod_sum : (Q - x + m + 2 + x) % p = (Q + (m + 2)) % p := by rw [hsum]
    rw [Nat.add_mod, Nat.add_mod Q (m + 2) p, Nat.dvd_iff_mod_eq_zero.mp hpQ, zero_add, Nat.mod_mod] at hmod_sum
    rw [Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h; rw [h, zero_add, Nat.mod_mod] at hmod_sum; exact hmod_sum
    · intro h
      have hlt : (Q - x + m + 2) % p < p := Nat.mod_lt _ hp_pr.pos
      have hm_lt : (m + 2) % p < p := Nat.mod_lt _ hp_pr.pos
      rw [h] at hmod_sum
      by_contra hnz
      have hsum2 : (Q - x + m + 2) % p + (m + 2) % p = p + (m + 2) % p ∨
          (Q - x + m + 2) % p + (m + 2) % p = (m + 2) % p := by
        by_cases hc : (Q - x + m + 2) % p + (m + 2) % p < p
        · right; rw [← Nat.mod_eq_of_lt hc]; exact hmod_sum
        · left
          have hsub : (Q - x + m + 2) % p + (m + 2) % p - p < p := by omega
          have heq : ((Q - x + m + 2) % p + (m + 2) % p) % p = (Q - x + m + 2) % p + (m + 2) % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
          rw [heq] at hmod_sum; omega
      omega

lemma blockLocal4_tail_bounds (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p)
    (hsum : ∑ p ∈ S, (1 : ℝ) / p ≤ 1 / 4) (r m : ℕ) :
    let u := upperBlock S (2 * r)
    let t := tailBlock S (2 * r)
    let indS := fun n : ℕ => if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0
    let eS := if S.card ≤ 2 * r then (0 : ℝ) else (1 / 2 : ℝ) ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)
    0 ≤ blockLocal4 S m t u u u ∧ blockLocal4 S m t u u u ≤ 5 * eS ∧
    0 ≤ blockLocal4 S m u t u u ∧ blockLocal4 S m u t u u ≤ 5 * eS ∧
    0 ≤ blockLocal4 S m u u u u - blockLocal4 S m indS indS indS indS ∧
    blockLocal4 S m u u u u - blockLocal4 S m indS indS indS indS ≤ 20 * eS := by
  classical
  intro u t indS eS
  let Q := ∏ p ∈ S, p
  let P : ℕ → ℝ := fun n => ∏ p ∈ S, (1 + if p ∣ n then (1 : ℝ) else 0)
  have hS_pr : ∀ p ∈ S, Nat.Prime p := fun p hp => (hS p hp).1
  have hu_nn : ∀ n, 0 ≤ u n := fun n => (upperBlock_props S hS_pr r n).2.2.1
  have hu_le_P : ∀ n, u n ≤ P n := fun n => (upperBlock_props S hS_pr r n).2.2.2
  have hP_nn : ∀ n, 0 ≤ P n := fun n => Finset.prod_nonneg fun _ _ => by positivity
  have ht_nn : ∀ n, 0 ≤ t n := fun n =>
    Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num
  have hind_nn : ∀ n, 0 ≤ indS n := fun n => by dsimp [indS]; split_ifs <;> norm_num
  have hdiff_lo : ∀ n, 0 ≤ u n - indS n := fun n => (upperBlock_props S hS_pr r n).1
  have hdiff_hi : ∀ n, u n - indS n ≤ t n := fun n => (upperBlock_props S hS_pr r n).2.1
  have hind_le_P : ∀ n, indS n ≤ P n := fun n =>
    ((show indS n ≤ u n by linarith [hdiff_lo n])).trans (hu_le_P n)
  have hne02 : ∀ p ∈ S, (0 : ℕ) ≠ p - 2 := fun p hp => by have := (hS p hp).2; omega
  have hnem : ∀ p ∈ S, m % p ≠ (m + 2) % p := by
    intro p hp h
    have hp_pr := (hS p hp).1
    have hp5 := (hS p hp).2
    have hmp : m % p < p := Nat.mod_lt m hp_pr.pos
    have hmod_p2 : (m + 2) % p = (m % p + 2) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < p)]
    by_cases hc : m % p + 2 < p
    · rw [hmod_p2, Nat.mod_eq_of_lt hc] at h; omega
    · have hsub : m % p + 2 - p < p := by omega
      have hmod : (m % p + 2) % p = m % p + 2 - p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      rw [hmod_p2, hmod] at h; omega
  have htail_eq_sum : ∀ (arg : ℕ → ℕ) (res : ℕ → ℕ),
      (∀ p ∈ S, ∀ x ∈ Finset.range Q, p ∣ arg x ↔ x % p = res p) →
      ∀ x ∈ Finset.range Q,
        t (arg x) = ∑ s ∈ S.powersetCard (2 * r + 1),
          ∏ p ∈ S, if p ∈ s then (if x % p = res p then (1 : ℝ) else 0) else 1 := by
    intro arg res hres x hx
    unfold t tailBlock
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsS : s ⊆ S := (Finset.mem_powersetCard.mp hs).1
    have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hS_pr p (hsS hp)
    by_cases hds : (∏ p ∈ s, p) ∣ arg x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hds)]
      refine (Finset.prod_eq_one fun p hp => ?_).symm
      by_cases hps : p ∈ s
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hps)]
        have hpd : p ∣ arg x := (Finset.dvd_prod_of_mem _ hps).trans hds
        exact ite_eq_left_of_eq_true _ _ (eq_true ((hres p hp x hx).mp hpd))
      · exact ite_eq_right_of_eq_false _ _ (eq_false hps)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hds)]
      have hex : ∃ p ∈ s, ¬ p ∣ arg x := by
        by_contra hall
        push Not at hall
        exact hds (prod_primes_dvd_of_forall_dvd hs_pr hall)
      rcases hex with ⟨p, hps, hpnd⟩
      have hpS : p ∈ S := hsS hps
      refine (Finset.prod_eq_zero hpS ?_).symm
      rw [ite_eq_left_of_eq_true _ _ (eq_true hps)]
      exact ite_eq_right_of_eq_false _ _ (eq_false (mt (hres p hpS x hx).mpr hpnd))
  have hP_prod_eq : ∀ (arg : ℕ → ℕ) (res : ℕ → ℕ),
      (∀ p ∈ S, ∀ x ∈ Finset.range Q, p ∣ arg x ↔ x % p = res p) →
      ∀ x ∈ Finset.range Q,
        P (arg x) = ∏ p ∈ S, (1 + if x % p = res p then (1 : ℝ) else 0) := by
    intro arg res hres x hx
    refine Finset.prod_congr rfl fun p hp => ?_
    by_cases hpd : p ∣ arg x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpd),
          ite_eq_left_of_eq_true _ _ (eq_true ((hres p hp x hx).mp hpd))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpd),
          ite_eq_right_of_eq_false _ _ (eq_false (mt (hres p hp x hx).mpr hpd))]
  have hcongr := mod_range_congr_block S hS m
  have hslot_le : ∀ (bad0 bad1 bad2 bad3 : ℕ → ℕ) (arg0 arg1 arg2 arg3 : ℕ → ℕ),
      (∀ p ∈ S, bad0 p < p) → (∀ p ∈ S, bad0 p ≠ bad1 p) → (∀ p ∈ S, bad2 p ≠ bad3 p) →
      (∀ p ∈ S, ∀ x ∈ Finset.range Q, p ∣ arg0 x ↔ x % p = bad0 p) →
      (∀ p ∈ S, ∀ x ∈ Finset.range Q, p ∣ arg1 x ↔ x % p = bad1 p) →
      (∀ p ∈ S, ∀ x ∈ Finset.range Q, p ∣ arg2 x ↔ x % p = bad2 p) →
      (∀ p ∈ S, ∀ x ∈ Finset.range Q, p ∣ arg3 x ↔ x % p = bad3 p) →
      ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t (arg0 x) * P (arg1 x) * P (arg2 x) * P (arg3 x) ≤
        5 * eS := by
    intro bad0 bad1 bad2 bad3 arg0 arg1 arg2 arg3 h0lt h01 h23 hr0 hr1 hr2 hr3
    have hsum_x : ∑ x ∈ Finset.range Q, t (arg0 x) * P (arg1 x) * P (arg2 x) * P (arg3 x) ≤
        ∑ s ∈ S.powersetCard (2 * r + 1),
          ∏ p ∈ S, ∑ a ∈ Finset.range p,
            (if p ∈ s then (if a = bad0 p then (1 : ℝ) else 0) else (1 + if a = bad0 p then 1 else 0)) *
            (1 + if a = bad1 p then 1 else 0) * (1 + if a = bad2 p then 1 else 0) *
            (1 + if a = bad3 p then 1 else 0) := by
      have hexpand_x : ∑ x ∈ Finset.range Q, t (arg0 x) * P (arg1 x) * P (arg2 x) * P (arg3 x) =
          ∑ s ∈ S.powersetCard (2 * r + 1), ∑ x ∈ Finset.range Q,
            ∏ p ∈ S,
              (if p ∈ s then (if x % p = bad0 p then (1 : ℝ) else 0) else 1) *
              (1 + if x % p = bad1 p then 1 else 0) *
              (1 + if x % p = bad2 p then 1 else 0) *
              (1 + if x % p = bad3 p then 1 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [htail_eq_sum arg0 bad0 hr0 x hx, hP_prod_eq arg1 bad1 hr1 x hx,
            hP_prod_eq arg2 bad2 hr2 x hx, hP_prod_eq arg3 bad3 hr3 x hx,
            Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp_rw [← Finset.prod_mul_distrib]
      rw [hexpand_x]
      refine Finset.sum_le_sum fun s _ => ?_
      let g : ℕ → ℕ → ℝ := fun p a =>
        (if p ∈ s then (if a = bad0 p then (1 : ℝ) else 0) else 1) *
        (1 + if a = bad1 p then 1 else 0) *
        (1 + if a = bad2 p then 1 else 0) *
        (1 + if a = bad3 p then 1 else 0)
      have havg : ∑ x ∈ Finset.range Q, ∏ p ∈ S, g p (x % p) =
          ∏ p ∈ S, ∑ a ∈ Finset.range p, g p a := by
        dsimp only [Q]
        exact prod_primes_mod_avg S hS_pr g
      change ∑ x ∈ Finset.range Q, ∏ p ∈ S, g p (x % p) ≤ _
      rw [havg]
      refine prod_le_prod_nonneg S _ _ (fun p _ => Finset.sum_nonneg fun a _ => by
        dsimp [g]; split_ifs <;> positivity) (fun p hp => ?_)
      refine Finset.sum_le_sum fun a _ => ?_
      dsimp only [g]
      by_cases hps : p ∈ s
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hps), ite_eq_left_of_eq_true _ _ (eq_true hps)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hps), ite_eq_right_of_eq_false _ _ (eq_false hps)]
        have h1 : (1 : ℝ) ≤ 1 + if a = bad0 p then 1 else 0 := by split_ifs <;> norm_num
        have hnn : 0 ≤ (1 + if a = bad1 p then (1 : ℝ) else 0) *
            (1 + if a = bad2 p then 1 else 0) * (1 + if a = bad3 p then 1 else 0) := by positivity
        nlinarith
    have hcore := local4_tail_core S hS hsum r bad0 bad1 bad2 bad3 h0lt h01 h23
    have hQ_pos : 0 < (∏ p ∈ S, (p : ℝ)) := Finset.prod_pos fun p hp => by exact_mod_cast (hS_pr p hp).pos
    have hQ_cast : ((Q : ℝ)⁻¹) = (∏ p ∈ S, (p : ℝ))⁻¹ := by dsimp only [Q]; push_cast; rfl
    rw [hQ_cast]
    exact (mul_le_mul_of_nonneg_left hsum_x (inv_nonneg.mpr hQ_pos.le)).trans hcore
  have hQ_nn : ∀ x, 0 ≤ t x := ht_nn
  have hb0 : 0 ≤ blockLocal4 S m t u u u := by
    unfold blockLocal4
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (ht_nn _) (hu_nn _)) (hu_nn _)) (hu_nn _)
  have hb0_hi : blockLocal4 S m t u u u ≤ 5 * eS := by
    have h1 : blockLocal4 S m t u u u ≤
        ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t x * P (x + 2) * P (Q - x + m) * P (Q - x + m + 2) := by
      unfold blockLocal4
      dsimp only [Q]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hu_le_P _) (ht_nn _))
        (hu_le_P _) (hu_nn _) (mul_nonneg (ht_nn _) (hP_nn _)))
        (hu_le_P _) (hu_nn _) (mul_nonneg (mul_nonneg (ht_nn _) (hP_nn _)) (hP_nn _))
    refine h1.trans (hslot_le (fun _ => 0) (fun p => p - 2) (fun p => m % p) (fun p => (m + 2) % p)
      (fun x => x) (fun x => x + 2) (fun x => Q - x + m) (fun x => Q - x + m + 2)
      (fun p hp => (hS_pr p hp).pos) hne02 hnem
      (fun p hp x hx => (hcongr p hp x hx).1) (fun p hp x hx => (hcongr p hp x hx).2.1)
      (fun p hp x hx => (hcongr p hp x hx).2.2.1) (fun p hp x hx => (hcongr p hp x hx).2.2.2))
  have hb1 : 0 ≤ blockLocal4 S m u t u u := by
    unfold blockLocal4
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (hu_nn _) (ht_nn _)) (hu_nn _)) (hu_nn _)
  have hb1_hi : blockLocal4 S m u t u u ≤ 5 * eS := by
    have h1 : blockLocal4 S m u t u u ≤
        ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t (x + 2) * P x * P (Q - x + m) * P (Q - x + m + 2) := by
      unfold blockLocal4
      dsimp only [Q]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      have hsub : u x * t (x + 2) * u (Q - x + m) * u (Q - x + m + 2) ≤
          t (x + 2) * P x * P (Q - x + m) * P (Q - x + m + 2) := by
        calc u x * t (x + 2) * u (Q - x + m) * u (Q - x + m + 2)
            = t (x + 2) * u x * u (Q - x + m) * u (Q - x + m + 2) := by ring
          _ ≤ t (x + 2) * P x * P (Q - x + m) * P (Q - x + m + 2) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hu_le_P _) (ht_nn _))
                (hu_le_P _) (hu_nn _) (mul_nonneg (ht_nn _) (hP_nn _)))
                (hu_le_P _) (hu_nn _) (mul_nonneg (mul_nonneg (ht_nn _) (hP_nn _)) (hP_nn _))
      exact hsub
    have h0lt1 : ∀ p ∈ S, p - 2 < p := fun p hp => by have := (hS p hp).2; omega
    have h10 : ∀ p ∈ S, p - 2 ≠ 0 := fun p hp => (hne02 p hp).symm
    refine h1.trans (hslot_le (fun p => p - 2) (fun _ => 0) (fun p => m % p) (fun p => (m + 2) % p)
      (fun x => x + 2) (fun x => x) (fun x => Q - x + m) (fun x => Q - x + m + 2)
      h0lt1 h10 hnem
      (fun p hp x hx => (hcongr p hp x hx).2.1) (fun p hp x hx => (hcongr p hp x hx).1)
      (fun p hp x hx => (hcongr p hp x hx).2.2.1) (fun p hp x hx => (hcongr p hp x hx).2.2.2))
  have hb2_hi : ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t (Q - x + m) * P (Q - x + m + 2) * P x * P (x + 2) ≤ 5 * eS := by
    refine hslot_le (fun p => m % p) (fun p => (m + 2) % p) (fun _ => 0) (fun p => p - 2)
      (fun x => Q - x + m) (fun x => Q - x + m + 2) (fun x => x) (fun x => x + 2)
      (fun p hp => Nat.mod_lt _ (hS_pr p hp).pos) hnem hne02
      (fun p hp x hx => (hcongr p hp x hx).2.2.1) (fun p hp x hx => (hcongr p hp x hx).2.2.2)
      (fun p hp x hx => (hcongr p hp x hx).1) (fun p hp x hx => (hcongr p hp x hx).2.1)
  have hb3_hi : ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t (Q - x + m + 2) * P (Q - x + m) * P x * P (x + 2) ≤ 5 * eS := by
    refine hslot_le (fun p => (m + 2) % p) (fun p => m % p) (fun _ => 0) (fun p => p - 2)
      (fun x => Q - x + m + 2) (fun x => Q - x + m) (fun x => x) (fun x => x + 2)
      (fun p hp => Nat.mod_lt _ (hS_pr p hp).pos) (fun p hp => (hnem p hp).symm) hne02
      (fun p hp x hx => (hcongr p hp x hx).2.2.2) (fun p hp x hx => (hcongr p hp x hx).2.2.1)
      (fun p hp x hx => (hcongr p hp x hx).1) (fun p hp x hx => (hcongr p hp x hx).2.1)
  have hdiff_nn : 0 ≤ blockLocal4 S m u u u u - blockLocal4 S m indS indS indS indS := by
    unfold blockLocal4
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
    have d0 : indS x ≤ u x := by linarith [hdiff_lo x]
    have d1 : indS (x + 2) ≤ u (x + 2) := by linarith [hdiff_lo (x + 2)]
    have d2 : indS (Q - x + m) ≤ u (Q - x + m) := by linarith [hdiff_lo (Q - x + m)]
    have d3 : indS (Q - x + m + 2) ≤ u (Q - x + m + 2) := by linarith [hdiff_lo (Q - x + m + 2)]
    have hprod : indS x * indS (x + 2) * indS (Q - x + m) * indS (Q - x + m + 2) ≤
        u x * u (x + 2) * u (Q - x + m) * u (Q - x + m + 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul d0 d1 (hind_nn _) (hu_nn _)) d2 (hind_nn _)
        (mul_nonneg (hu_nn _) (hu_nn _)))
        d3 (hind_nn _) (mul_nonneg (mul_nonneg (hu_nn _) (hu_nn _)) (hu_nn _))
    linarith
  have hdiff_upper : blockLocal4 S m u u u u - blockLocal4 S m indS indS indS indS ≤ 20 * eS := by
    have hpt : ∀ x,
        u x * u (x + 2) * u (Q - x + m) * u (Q - x + m + 2) -
          indS x * indS (x + 2) * indS (Q - x + m) * indS (Q - x + m + 2) ≤
        t x * P (x + 2) * P (Q - x + m) * P (Q - x + m + 2) +
        t (x + 2) * P x * P (Q - x + m) * P (Q - x + m + 2) +
        t (Q - x + m) * P (Q - x + m + 2) * P x * P (x + 2) +
        t (Q - x + m + 2) * P (Q - x + m) * P x * P (x + 2) := by
      intro x
      set a := u x; set b := u (x + 2); set c := u (Q - x + m); set d := u (Q - x + m + 2)
      set a' := indS x; set b' := indS (x + 2); set c' := indS (Q - x + m); set d' := indS (Q - x + m + 2)
      have htel : a * b * c * d - a' * b' * c' * d' =
          (a - a') * b * c * d + a' * (b - b') * c * d +
          a' * b' * (c - c') * d + a' * b' * c' * (d - d') := by ring
      rw [htel]
      have hP0 : 0 ≤ P x := Finset.prod_nonneg fun _ _ => by positivity
      have hP1 : 0 ≤ P (x + 2) := Finset.prod_nonneg fun _ _ => by positivity
      have hP2 : 0 ≤ P (Q - x + m) := Finset.prod_nonneg fun _ _ => by positivity
      have hP3 : 0 ≤ P (Q - x + m + 2) := Finset.prod_nonneg fun _ _ => by positivity
      have t0 : (a - a') * b * c * d ≤ t x * P (x + 2) * P (Q - x + m) * P (Q - x + m + 2) :=
        mul_le_mul (mul_le_mul (mul_le_mul (hdiff_hi x) (hu_le_P _) (hu_nn _) (ht_nn _))
          (hu_le_P _) (hu_nn _) (mul_nonneg (ht_nn _) hP1)) (hu_le_P _) (hu_nn _)
          (mul_nonneg (mul_nonneg (ht_nn _) hP1) hP2)
      have t1 : a' * (b - b') * c * d ≤ t (x + 2) * P x * P (Q - x + m) * P (Q - x + m + 2) := by
        rw [show a' * (b - b') * c * d = (b - b') * a' * c * d by ring]
        exact mul_le_mul (mul_le_mul (mul_le_mul (hdiff_hi (x + 2)) (hind_le_P _) (hind_nn _) (ht_nn _))
          (hu_le_P _) (hu_nn _) (mul_nonneg (ht_nn _) hP0)) (hu_le_P _) (hu_nn _)
          (mul_nonneg (mul_nonneg (ht_nn _) hP0) hP2)
      have t2 : a' * b' * (c - c') * d ≤ t (Q - x + m) * P (Q - x + m + 2) * P x * P (x + 2) := by
        rw [show a' * b' * (c - c') * d = (c - c') * d * a' * b' by ring]
        exact mul_le_mul (mul_le_mul (mul_le_mul (hdiff_hi (Q - x + m)) (hu_le_P _) (hu_nn _) (ht_nn _))
          (hind_le_P _) (hind_nn _) (mul_nonneg (ht_nn _) hP3)) (hind_le_P _) (hind_nn _)
          (mul_nonneg (mul_nonneg (ht_nn _) hP3) hP0)
      have t3 : a' * b' * c' * (d - d') ≤ t (Q - x + m + 2) * P (Q - x + m) * P x * P (x + 2) := by
        rw [show a' * b' * c' * (d - d') = (d - d') * c' * a' * b' by ring]
        exact mul_le_mul (mul_le_mul (mul_le_mul (hdiff_hi (Q - x + m + 2)) (hind_le_P _) (hind_nn _) (ht_nn _))
          (hind_le_P _) (hind_nn _) (mul_nonneg (ht_nn _) hP2)) (hind_le_P _) (hind_nn _)
          (mul_nonneg (mul_nonneg (ht_nn _) hP2) hP0)
      linarith
    unfold blockLocal4
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum_le : ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q,
          (u x * u (x + 2) * u (Q - x + m) * u (Q - x + m + 2) -
            indS x * indS (x + 2) * indS (Q - x + m) * indS (Q - x + m + 2)) ≤
        ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t x * P (x + 2) * P (Q - x + m) * P (Q - x + m + 2) +
        ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t (x + 2) * P x * P (Q - x + m) * P (Q - x + m + 2) +
        ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t (Q - x + m) * P (Q - x + m + 2) * P x * P (x + 2) +
        ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q, t (Q - x + m + 2) * P (Q - x + m) * P x * P (x + 2) := by
      have h1 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.range Q) fun x _ => hpt x)
        (by positivity : (0 : ℝ) ≤ (Q : ℝ)⁻¹)
      simp only [Finset.sum_add_distrib, mul_add] at h1
      exact h1
    have hb0_raw := hslot_le (fun _ => 0) (fun p => p - 2) (fun p => m % p) (fun p => (m + 2) % p)
      (fun x => x) (fun x => x + 2) (fun x => Q - x + m) (fun x => Q - x + m + 2)
      (fun p hp => (hS_pr p hp).pos) hne02 hnem
      (fun p hp x hx => (hcongr p hp x hx).1) (fun p hp x hx => (hcongr p hp x hx).2.1)
      (fun p hp x hx => (hcongr p hp x hx).2.2.1) (fun p hp x hx => (hcongr p hp x hx).2.2.2)
    have hb1_raw := hslot_le (fun p => p - 2) (fun _ => 0) (fun p => m % p) (fun p => (m + 2) % p)
      (fun x => x + 2) (fun x => x) (fun x => Q - x + m) (fun x => Q - x + m + 2)
      (fun p hp => by have := (hS p hp).2; omega) (fun p hp => (hne02 p hp).symm) hnem
      (fun p hp x hx => (hcongr p hp x hx).2.1) (fun p hp x hx => (hcongr p hp x hx).1)
      (fun p hp x hx => (hcongr p hp x hx).2.2.1) (fun p hp x hx => (hcongr p hp x hx).2.2.2)
    dsimp only [Q] at hsum_le ⊢
    linarith
  exact ⟨hb0, hb0_hi, hb1, hb1_hi, hdiff_nn, hdiff_upper⟩

lemma card_Ioc_filter_modEq_sub_le_one (L U M z : ℕ) (hLU : L ≤ U) (hM : 0 < M) :
    |(((Finset.Ioc L U).filter (fun n => Nat.ModEq M n z)).card : ℝ) - ((U - L : ℕ) : ℝ) / M| ≤ 1 := by
  classical
  have hinj_seg : ∀ a b : ℕ, b - a ≤ M → Set.InjOn (· % M) (Finset.Ioc a b : Set ℕ) := by
    have hstep : ∀ a b x y : ℕ, b - a ≤ M → a < x → x ≤ b → a < y → y ≤ b →
        x ≤ y → x % M = y % M → x = y := by
      intro a b x y hba hax hxb hay hyb hxy heq
      have hdvd : M ∣ y - x := (Nat.modEq_iff_dvd' hxy).mp heq
      have hlt : y - x < M := by omega
      rcases Nat.eq_zero_or_pos (y - x) with hz | hpos
      · omega
      · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    intro a b hba x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Ioc] at hx hy
    rcases le_total x y with hle | hle
    · exact hstep a b x y hba hx.1 hx.2 hy.1 hy.2 hle hxy
    · exact (hstep a b y x hba hy.1 hy.2 hx.1 hx.2 hle hxy.symm).symm
  have hblock_card : ∀ a : ℕ,
      ((Finset.Ioc a (a + M)).filter (fun n => Nat.ModEq M n z)).card = 1 := by
    intro a
    have hinj := hinj_seg a (a + M) (by omega)
    have himg : (Finset.Ioc a (a + M)).image (· % M) = Finset.range M := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt n hM)
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Ioc]
        omega
    have hz_mem : z % M ∈ (Finset.Ioc a (a + M)).image (· % M) :=
      himg ▸ Finset.mem_range.mpr (Nat.mod_lt z hM)
    rcases Finset.mem_image.mp hz_mem with ⟨n₀, hn₀, hn₀_mod⟩
    have hfilt : (Finset.Ioc a (a + M)).filter (fun n => Nat.ModEq M n z) = {n₀} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hn₀, hn₀_mod⟩, ?_⟩
      intro n hn
      have hnf := Finset.mem_filter.mp hn
      exact hinj hnf.1 hn₀ (hnf.2.trans hn₀_mod.symm)
    rw [hfilt, Finset.card_singleton]
  let q := (U - L) / M
  let rem := (U - L) % M
  have hdiv_eq : q * M + rem = U - L := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (U - L) M
  have hrem_lt : rem < M := Nat.mod_lt _ hM
  let full := (Finset.range q).biUnion (fun k => Finset.Ioc (L + k * M) (L + k * M + M))
  let tail := Finset.Ioc (L + q * M) U
  have hpart : Finset.Ioc L U = full ∪ tail := by
    ext n
    simp only [full, tail, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · intro ⟨hLn, hnU⟩
      by_cases hn_tail : L + q * M < n
      · exact Or.inr ⟨hn_tail, hnU⟩
      · left
        let k := (n - L - 1) / M
        have hk_lt : k < q := by
          have : n - L - 1 < q * M := by omega
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
        refine ⟨k, hk_lt, ?_⟩
        have hkm : k * M + (n - L - 1) % M = n - L - 1 := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod (n - L - 1) M
        have hmod := Nat.mod_lt (n - L - 1) hM
        have hsucc : (k + 1) * M = k * M + M := Nat.succ_mul k M
        omega
    · rintro (⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩)
      · have hle : (k + 1) * M ≤ q * M := Nat.mul_le_mul_right M hk
        rw [Nat.succ_mul] at hle
        omega
      · omega
  have hdisj : Disjoint full tail := by
    rw [Finset.disjoint_left]
    intro n hn_full hn_tail
    simp only [full, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc] at hn_full
    simp only [tail, Finset.mem_Ioc] at hn_tail
    rcases hn_full with ⟨k, hk, _, h2⟩
    have hle : (k + 1) * M ≤ q * M := Nat.mul_le_mul_right M hk
    rw [Nat.succ_mul] at hle
    omega
  have hfull_disj : Set.PairwiseDisjoint (Finset.range q : Set ℕ)
      (fun k => Finset.Ioc (L + k * M) (L + k * M + M)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hi hj
    simp only [Finset.mem_Ioc] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : (i + 1) * M ≤ j * M := Nat.mul_le_mul_right M hlt
      rw [Nat.succ_mul] at hle
      omega
    · have hle : (j + 1) * M ≤ i * M := Nat.mul_le_mul_right M hlt
      rw [Nat.succ_mul] at hle
      omega
  have hfilt_eq : ((Finset.Ioc L U).filter (fun n => Nat.ModEq M n z)).card =
      q + ((tail.filter (fun n => Nat.ModEq M n z)).card) := by
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    congr 1
    simp only [full, Finset.filter_biUnion, Finset.card_biUnion (fun i hi j hj hij =>
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hfull_disj hi hj hij))]
    calc ∑ k ∈ Finset.range q, ((Finset.Ioc (L + k * M) (L + k * M + M)).filter (fun n => Nat.ModEq M n z)).card
        = ∑ _k ∈ Finset.range q, 1 := Finset.sum_congr rfl fun k _ => hblock_card (L + k * M)
      _ = q := by simp
  have htail_le : (tail.filter (fun n => Nat.ModEq M n z)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hxf := Finset.mem_filter.mp hx
    have hyf := Finset.mem_filter.mp hy
    have hlen : U - (L + q * M) ≤ M := by omega
    exact hinj_seg (L + q * M) U hlen hxf.1 hyf.1 (hxf.2.trans hyf.2.symm)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_real : ((U - L : ℕ) : ℝ) / M = (q : ℝ) + (rem : ℝ) / M := by
    have hcast : ((U - L : ℕ) : ℝ) = (q : ℝ) * M + rem := by exact_mod_cast hdiv_eq.symm
    rw [hcast, add_div, mul_div_cancel_right₀ _ hM_pos.ne']
  have hr0 : (0 : ℝ) ≤ (rem : ℝ) / M := by positivity
  have hr1 : (rem : ℝ) / M < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast hrem_lt)
  rw [hfilt_eq, hdiv_real]
  push_cast
  have ht0 : (0 : ℝ) ≤ ((tail.filter (fun n => Nat.ModEq M n z)).card : ℝ) := by positivity
  have ht1 : ((tail.filter (fun n => Nat.ModEq M n z)).card : ℝ) ≤ 1 := by exact_mod_cast htail_le
  rw [abs_le]
  constructor <;> linarith

private lemma prod_coprime_mod_avg_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (Q : ι → ℕ) (hQ_pos : ∀ i ∈ s, 0 < Q i)
    (hcop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (Q i) (Q j)))
    (g : ι → ℕ → ℝ) :
    ∑ x ∈ Finset.range (∏ i ∈ s, Q i), ∏ i ∈ s, g i (x % Q i) =
      ∏ i ∈ s, ∑ r ∈ Finset.range (Q i), g i r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have ha_pos : 0 < Q a := hQ_pos a (Finset.mem_insert_self a s)
    have hs_pos : ∀ i ∈ s, 0 < Q i := fun i hi => hQ_pos i (Finset.mem_insert_of_mem hi)
    have hs_cop : Set.Pairwise (s : Set ι) (fun i j => Nat.Coprime (Q i) (Q j)) :=
      hcop.mono (by simp)
    let Qs := ∏ i ∈ s, Q i
    have hQs_pos : 0 < Qs := Finset.prod_pos hs_pos
    have ha_cop : Nat.Coprime (Q a) Qs :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    let φ : ℕ → ℕ × ℕ := fun x => (x % Q a, x % Qs)
    have hφ_inj : Set.InjOn φ (Finset.range (Q a * Qs) : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_range] at hx hy
      have h1 : Nat.ModEq (Q a) x y := congrArg Prod.fst hxy
      have h2 : Nat.ModEq Qs x y := congrArg Prod.snd hxy
      have hm : Nat.ModEq (Q a * Qs) x y := (Nat.modEq_and_modEq_iff_modEq_mul ha_cop).mp ⟨h1, h2⟩
      change x % (Q a * Qs) = y % (Q a * Qs) at hm
      exact (Nat.mod_eq_of_lt hx).symm.trans (hm.trans (Nat.mod_eq_of_lt hy))
    have hφ_map : (Finset.range (Q a * Qs)).image φ = Finset.range (Q a) ×ˢ Finset.range Qs := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ ha_pos),
          Finset.mem_range.mpr (Nat.mod_lt _ hQs_pos)⟩
      · rw [Finset.card_image_of_injOn hφ_inj, Finset.card_product, Finset.card_range,
          Finset.card_range, Finset.card_range]
    rw [Finset.prod_insert ha]
    change ∑ x ∈ Finset.range (Q a * Qs), ∏ i ∈ insert a s, g i (x % Q i) = _
    have heq : ∑ x ∈ Finset.range (Q a * Qs), ∏ i ∈ insert a s, g i (x % Q i) =
        ∑ z ∈ (Finset.range (Q a * Qs)).image φ, g a z.1 * ∏ i ∈ s, g i (z.2 % Q i) := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.prod_insert ha]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem _ hi)]
    rw [heq, hφ_map, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [ih hs_pos hs_cop, Finset.prod_insert ha]

private lemma prod_coprime_mod_avg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → ℕ) (hQ_pos : ∀ i, 0 < Q i)
    (hcop : Pairwise (fun i j => Nat.Coprime (Q i) (Q j))) (g : ι → ℕ → ℝ) :
    ∑ x ∈ Finset.range (∏ i : ι, Q i), ∏ i : ι, g i (x % Q i) =
      ∏ i : ι, ∑ r ∈ Finset.range (Q i), g i r :=
  prod_coprime_mod_avg_finset Finset.univ Q (fun i _ => hQ_pos i)
    (fun _ _ _ _ hij => hcop hij) g

private lemma dvd_sub_eq_dvd_mod {d D n m : ℕ} (hdD : d ∣ D) (hD_pos : 0 < D) (hnm : n ≤ m) :
    d ∣ (m - n) ↔ d ∣ (D - n % D + m) := by
  have hlt : n % D < D := Nat.mod_lt n hD_pos
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have hn_mod : ((n % D : ℕ) : ZMod d) = (n : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq n D).of_dvd hdD)
  have hD_zero : (D : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff D d).mpr hdD
  rw [Nat.cast_sub hnm, Nat.cast_add, Nat.cast_sub hlt.le, hn_mod, hD_zero]
  have heq : (m : ZMod d) - (n : ZMod d) = 0 - (n : ZMod d) + (m : ZMod d) := by ring
  rw [heq]

private lemma dvd_sub_add2_eq_dvd_mod {d D n m : ℕ} (hdD : d ∣ D) (hD_pos : 0 < D) (hnm : n ≤ m) :
    d ∣ (m - n + 2) ↔ d ∣ (D - n % D + m + 2) := by
  have hlt : n % D < D := Nat.mod_lt n hD_pos
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have hn_mod : ((n % D : ℕ) : ZMod d) = (n : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq n D).of_dvd hdD)
  have hD_zero : (D : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff D d).mpr hdD
  rw [Nat.cast_add, Nat.cast_sub hnm, Nat.cast_add, Nat.cast_add, Nat.cast_sub hlt.le, hn_mod, hD_zero]
  have heq : (m : ZMod d) - (n : ZMod d) + ((2 : ℕ) : ZMod d) =
      0 - (n : ZMod d) + (m : ZMod d) + ((2 : ℕ) : ZMod d) := by ring
  rw [heq]

private lemma dvd_sub_range_eq_dvd_mod {d D Q x m : ℕ} (hdD : d ∣ D) (hDQ : D ∣ Q)
    (hD_pos : 0 < D) (hxQ : x ≤ Q) :
    d ∣ (Q - x + m) ↔ d ∣ (D - x % D + m) := by
  have hlt : x % D < D := Nat.mod_lt x hD_pos
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have hx_mod : ((x % D : ℕ) : ZMod d) = (x : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq x D).of_dvd hdD)
  have hD_zero : (D : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff D d).mpr hdD
  have hQ_zero : (Q : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff Q d).mpr (hdD.trans hDQ)
  rw [Nat.cast_add, Nat.cast_sub hxQ, Nat.cast_add, Nat.cast_sub hlt.le, hx_mod, hD_zero, hQ_zero]

private lemma dvd_sub_range_add2_eq_dvd_mod {d D Q x m : ℕ} (hdD : d ∣ D) (hDQ : D ∣ Q)
    (hD_pos : 0 < D) (hxQ : x ≤ Q) :
    d ∣ (Q - x + m + 2) ↔ d ∣ (D - x % D + m + 2) := by
  have hlt : x % D < D := Nat.mod_lt x hD_pos
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have hx_mod : ((x % D : ℕ) : ZMod d) = (x : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq x D).of_dvd hdD)
  have hD_zero : (D : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff D d).mpr hdD
  have hQ_zero : (Q : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff Q d).mpr (hdD.trans hDQ)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hxQ, Nat.cast_add, Nat.cast_add, Nat.cast_sub hlt.le,
    hx_mod, hD_zero, hQ_zero]

private lemma prod4_ite_and_mul (a₀ a₁ a₂ a₃ : ℝ) (p₀ p₁ p₂ p₃ : Prop)
    [Decidable p₀] [Decidable p₁] [Decidable p₂] [Decidable p₃] :
    (a₀ * (if p₀ then (1 : ℝ) else 0)) * (a₁ * (if p₁ then (1 : ℝ) else 0)) *
      (a₂ * (if p₂ then (1 : ℝ) else 0)) * (a₃ * (if p₃ then (1 : ℝ) else 0)) =
    a₀ * a₁ * a₂ * a₃ * (if p₀ ∧ p₁ ∧ p₂ ∧ p₃ then (1 : ℝ) else 0) := by
  by_cases h0 : p₀ <;> by_cases h1 : p₁ <;> by_cases h2 : p₂ <;> by_cases h3 : p₃ <;>
    simp only [h0, h1, h2, h3, and_self, and_true, and_false,
      ite_true, ite_false, mul_one, mul_zero, zero_mul]

private lemma sum_prod4 {α₀ α₁ α₂ α₃ : Type*} (s₀ : Finset α₀) (s₁ : Finset α₁)
    (s₂ : Finset α₂) (s₃ : Finset α₃)
    (g₀ : α₀ → ℝ) (g₁ : α₁ → ℝ) (g₂ : α₂ → ℝ) (g₃ : α₃ → ℝ) :
    (∑ x₀ ∈ s₀, g₀ x₀) * (∑ x₁ ∈ s₁, g₁ x₁) * (∑ x₂ ∈ s₂, g₂ x₂) * (∑ x₃ ∈ s₃, g₃ x₃) =
    ∑ x₀ ∈ s₀, ∑ x₁ ∈ s₁, ∑ x₂ ∈ s₂, ∑ x₃ ∈ s₃, g₀ x₀ * g₁ x₁ * g₂ x₂ * g₃ x₃ := by
  rw [mul_assoc ((∑ x₀ ∈ s₀, g₀ x₀) * (∑ x₁ ∈ s₁, g₁ x₁)), mul_assoc (∑ x₀ ∈ s₀, g₀ x₀)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  rw [Finset.sum_mul (s := s₁), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_mul (s := s₂), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  ring

private lemma mul_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg b) zero_le_one).trans_eq (one_mul 1)

private lemma four_shift_crt_card_err {Y : ℕ} (U_p : Finset ℕ) (hUp_sub : U_p ⊆ primes5 Y)
    (m c₁ L U Q d₀ d₁ d₂ d₃ : ℕ) (hLU : L ≤ U) (hIoc_le_m : ∀ n ∈ Finset.Ioc L U, n ≤ m)
    (hQ_eq : Q = ∏ p ∈ primes5 Y, p)
    (hdD : d₀ ∣ ∏ p ∈ U_p, p ∧ d₁ ∣ ∏ p ∈ U_p, p ∧ d₂ ∣ ∏ p ∈ U_p, p ∧ d₃ ∣ ∏ p ∈ U_p, p)
    (hUp_dvd : ∀ p ∈ U_p, p ∣ d₀ ∨ p ∣ d₁ ∨ p ∣ d₂ ∨ p ∣ d₃) :
    |((((Finset.Ioc L U).filter (fun n => Nat.ModEq 18 n c₁ ∧
        d₀ ∣ n ∧ d₁ ∣ n + 2 ∧ d₂ ∣ m - n ∧ d₃ ∣ m - n + 2)).card : ℝ) -
      (((Finset.Ioc L U).card : ℝ) / 18) * ((Q : ℝ)⁻¹ * ∑ x ∈ Finset.range Q,
        if d₀ ∣ x ∧ d₁ ∣ x + 2 ∧ d₂ ∣ Q - x + m ∧ d₃ ∣ Q - x + m + 2
        then (1 : ℝ) else 0))| ≤ 1 := by
  classical
  have hQ_pr : ∀ p ∈ primes5 Y, Nat.Prime p := fun p hp => (primes5_prime hp).1
  have hUp_pr : ∀ p ∈ U_p, Nat.Prime p := fun p hp => hQ_pr p (hUp_sub hp)
  let D := ∏ p ∈ U_p, p
  have hD_pos : 0 < D := Finset.prod_pos fun p hp => (hUp_pr p hp).pos
  have hDQ : D ∣ Q := by rw [hQ_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id hUp_sub
  have hdD' : d₀ ∣ D ∧ d₁ ∣ D ∧ d₂ ∣ D ∧ d₃ ∣ D := hdD
  have hcop18D : Nat.Coprime 18 D := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp5 := (primes5_prime (hUp_sub hp)).2.1
    exact coprime18_of_ge5 (hUp_pr p hp).pos (fun q hq => by
      rw [Nat.Prime.primeFactors (hUp_pr p hp)] at hq
      rw [Finset.mem_singleton.mp hq]; exact hp5)
  let good := (Finset.range D).filter (fun x =>
    d₀ ∣ x ∧ d₁ ∣ x + 2 ∧ d₂ ∣ D - x + m ∧ d₃ ∣ D - x + m + 2)
  have hgood_le1 : good.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hx hy
    have hmod_p : ∀ p ∈ U_p, Nat.ModEq p x y := by
      intro p hp
      have hpD : p ∣ D := Finset.dvd_prod_of_mem _ hp
      rw [← ZMod.natCast_eq_natCast_iff]
      have hDx : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D p).mpr hpD
      rcases hUp_dvd p hp with h0 | h1 | h2 | h3
      · have hxZ := (ZMod.natCast_eq_zero_iff x p).mpr (h0.trans hx.2.1)
        have hyZ := (ZMod.natCast_eq_zero_iff y p).mpr (h0.trans hy.2.1)
        rw [hxZ, hyZ]
      · have hxZ := (ZMod.natCast_eq_zero_iff (x + 2) p).mpr (h1.trans hx.2.2.1)
        have hyZ := (ZMod.natCast_eq_zero_iff (y + 2) p).mpr (h1.trans hy.2.2.1)
        push_cast at hxZ hyZ
        linear_combination hxZ - hyZ
      · have hxZ := (ZMod.natCast_eq_zero_iff (D - x + m) p).mpr (h2.trans hx.2.2.2.1)
        have hyZ := (ZMod.natCast_eq_zero_iff (D - y + m) p).mpr (h2.trans hy.2.2.2.1)
        rw [Nat.cast_add, Nat.cast_sub hx.1.le, hDx] at hxZ
        rw [Nat.cast_add, Nat.cast_sub hy.1.le, hDx] at hyZ
        linear_combination -hxZ + hyZ
      · have hxZ := (ZMod.natCast_eq_zero_iff (D - x + m + 2) p).mpr (h3.trans hx.2.2.2.2)
        have hyZ := (ZMod.natCast_eq_zero_iff (D - y + m + 2) p).mpr (h3.trans hy.2.2.2.2)
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hx.1.le, hDx] at hxZ
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hy.1.le, hDx] at hyZ
        linear_combination -hxZ + hyZ
    have hdvd_mod : ∀ x' y' : ℕ, (∀ p ∈ U_p, Nat.ModEq p x' y') → x' ≤ y' → Nat.ModEq D x' y' := by
      intro x' y' hm hxy
      refine (Nat.modEq_iff_dvd' hxy).mpr ?_
      exact prod_primes_dvd_of_forall_dvd hUp_pr fun p hp => (Nat.modEq_iff_dvd' hxy).mp (hm p hp)
    rcases le_total x y with hxy | hyx
    · have hm := hdvd_mod x y hmod_p hxy
      change x % D = y % D at hm
      rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hm
    · have hm := hdvd_mod y x (fun p hp => (hmod_p p hp).symm) hyx
      change y % D = x % D at hm
      rw [Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt hx.1] at hm
      exact hm.symm
  have hQ_eq_good : ((Q : ℝ)⁻¹ * ∑ x ∈ Finset.range Q,
        if d₀ ∣ x ∧ d₁ ∣ x + 2 ∧ d₂ ∣ Q - x + m ∧ d₃ ∣ Q - x + m + 2
        then (1 : ℝ) else 0) = (good.card : ℝ) / D := by
    let R := ∏ p ∈ primes5 Y \ U_p, p
    have hQR : Q = D * R := by
      rw [hQ_eq]
      exact (Finset.prod_sdiff hUp_sub).symm.trans (mul_comm _ _)
    have hR_pos : 0 < R := Finset.prod_pos fun p hp => (hQ_pr p (Finset.mem_sdiff.mp hp).1).pos
    let ψ : ℕ → ℕ × ℕ := fun x => (x % D, x / D)
    have hψ_inj : Set.InjOn ψ (Finset.range Q : Set ℕ) := by
      intro x _ y _ hxy
      have h1 : x % D = y % D := congrArg Prod.fst hxy
      have h2 : x / D = y / D := congrArg Prod.snd hxy
      rw [← Nat.div_add_mod x D, ← Nat.div_add_mod y D, h1, h2]
    have hψ_map : (Finset.range Q).image ψ = Finset.range D ×ˢ Finset.range R := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        rw [Finset.mem_range, hQR] at hx
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hD_pos),
          Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [Nat.mul_comm]; exact hx))⟩
      · rw [Finset.card_image_of_injOn hψ_inj, Finset.card_product, Finset.card_range,
          Finset.card_range, Finset.card_range, hQR]
    have hpt_Q : ∀ x ∈ Finset.range Q,
        (if d₀ ∣ x ∧ d₁ ∣ x + 2 ∧ d₂ ∣ Q - x + m ∧ d₃ ∣ Q - x + m + 2
          then (1 : ℝ) else 0) =
        if x % D ∈ good then 1 else 0 := by
      intro x hx
      have hxQ := (Finset.mem_range.mp hx).le
      have hd0 : d₀ ∣ x ↔ d₀ ∣ x % D := (Nat.dvd_mod_iff hdD'.1).symm
      have hd1 : d₁ ∣ x + 2 ↔ d₁ ∣ x % D + 2 := by
        rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
            Nat.cast_add, Nat.cast_add,
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq x D).of_dvd hdD'.2.1)]
      have hd2 : d₂ ∣ Q - x + m ↔ d₂ ∣ D - x % D + m :=
        dvd_sub_range_eq_dvd_mod hdD'.2.2.1 hDQ hD_pos hxQ
      have hd3 : d₃ ∣ Q - x + m + 2 ↔ d₃ ∣ D - x % D + m + 2 :=
        dvd_sub_range_add2_eq_dvd_mod hdD'.2.2.2 hDQ hD_pos hxQ
      have hmem : x % D ∈ good ↔ (d₀ ∣ x % D ∧ d₁ ∣ x % D + 2 ∧
          d₂ ∣ D - x % D + m ∧ d₃ ∣ D - x % D + m + 2) := by
        simp only [good, Finset.mem_filter, Finset.mem_range, Nat.mod_lt x hD_pos, true_and]
      simp only [hd0, hd1, hd2, hd3, hmem]
    rw [Finset.sum_congr rfl hpt_Q]
    have hsum_img : ∑ x ∈ Finset.range Q, (if x % D ∈ good then (1 : ℝ) else 0) =
        ∑ z ∈ Finset.range D ×ˢ Finset.range R, if z.1 ∈ good then (1 : ℝ) else 0 := by
      rw [← hψ_map, Finset.sum_image hψ_inj]
    rw [hsum_img, Finset.sum_product]
    have hinner : ∀ x : ℕ, ∑ _y ∈ Finset.range R, (if x ∈ good then (1 : ℝ) else 0) =
        (if x ∈ good then (1 : ℝ) else 0) * (R : ℝ) := fun x => by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.sum_mul,
        ← Finset.sum_filter (s := Finset.range D)]
    have hgood_sub : (Finset.range D).filter (· ∈ good) = good := by
      ext x
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hx
      exact (Finset.filter_subset _ _) hx
    rw [hgood_sub, Finset.sum_const, nsmul_eq_mul, mul_one, hQR]
    have hR0 : (R : ℝ) ≠ 0 := by positivity
    push_cast
    calc ((D : ℝ) * (R : ℝ))⁻¹ * ((good.card : ℝ) * (R : ℝ))
        = (good.card : ℝ) / (D : ℝ) * ((R : ℝ) * (R : ℝ)⁻¹) := by ring
      _ = (good.card : ℝ) / (D : ℝ) := by rw [mul_inv_cancel₀ hR0, mul_one]
  rw [hQ_eq_good]
  have hfilt_good : ∀ n ∈ Finset.Ioc L U,
      (d₀ ∣ n ∧ d₁ ∣ n + 2 ∧ d₂ ∣ m - n ∧ d₃ ∣ m - n + 2) ↔ n % D ∈ good := by
    intro n hn
    have hnm := hIoc_le_m n hn
    have hd0 : d₀ ∣ n ↔ d₀ ∣ n % D := (Nat.dvd_mod_iff hdD'.1).symm
    have hd1 : d₁ ∣ n + 2 ↔ d₁ ∣ n % D + 2 := by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
          Nat.cast_add, Nat.cast_add,
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq n D).of_dvd hdD'.2.1)]
    have hd2 : d₂ ∣ m - n ↔ d₂ ∣ D - n % D + m :=
      dvd_sub_eq_dvd_mod hdD'.2.2.1 hD_pos hnm
    have hd3 : d₃ ∣ m - n + 2 ↔ d₃ ∣ D - n % D + m + 2 :=
      dvd_sub_add2_eq_dvd_mod hdD'.2.2.2 hD_pos hnm
    simp only [good, Finset.mem_filter, Finset.mem_range, Nat.mod_lt n hD_pos, true_and, hd0, hd1, hd2, hd3]
  by_cases hge : good.card = 0
  · have hgood_emp : good = ∅ := Finset.card_eq_zero.mp hge
    have hfilt_emp : (Finset.Ioc L U).filter (fun n => Nat.ModEq 18 n c₁ ∧
        d₀ ∣ n ∧ d₁ ∣ n + 2 ∧ d₂ ∣ m - n ∧ d₃ ∣ m - n + 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn ⟨_, h⟩
      have := (hfilt_good n hn).mp h
      rw [hgood_emp] at this
      simp at this
    rw [hfilt_emp, Finset.card_empty, hge]
    simp only [Nat.cast_zero, zero_div, mul_zero, sub_self, abs_zero, zero_le_one]
  · have hcard1 : good.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨x₀, hx₀⟩
    have hx₀_mem : x₀ ∈ good := hx₀ ▸ Finset.mem_singleton_self x₀
    have hx₀_lt : x₀ < D := Finset.mem_range.mp (Finset.mem_filter.mp hx₀_mem).1
    obtain ⟨z, hz18, hzD⟩ := Nat.chineseRemainder hcop18D c₁ x₀
    have hz_iff : ∀ n, (Nat.ModEq 18 n c₁ ∧ Nat.ModEq D n x₀) ↔ Nat.ModEq (18 * D) n z := by
      intro n
      constructor
      · rintro ⟨h1, h2⟩
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop18D).mp ⟨h1.trans hz18.symm, h2.trans hzD.symm⟩
      · intro h
        have hpair := (Nat.modEq_and_modEq_iff_modEq_mul hcop18D).mpr h
        exact ⟨hpair.1.trans hz18, hpair.2.trans hzD⟩
    have hfilt_eq : (Finset.Ioc L U).filter (fun n => Nat.ModEq 18 n c₁ ∧
          d₀ ∣ n ∧ d₁ ∣ n + 2 ∧ d₂ ∣ m - n ∧ d₃ ∣ m - n + 2) =
        (Finset.Ioc L U).filter (fun n => Nat.ModEq (18 * D) n z) := by
      ext n
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hnI, hc1, hrest⟩
        have hmem : n % D ∈ good := (hfilt_good n hnI).mp hrest
        rw [hx₀, Finset.mem_singleton] at hmem
        have hnD : Nat.ModEq D n x₀ := by change n % D = x₀ % D; rw [hmem, Nat.mod_eq_of_lt hx₀_lt]
        exact ⟨hnI, (hz_iff n).mp ⟨hc1, hnD⟩⟩
      · rintro ⟨hnI, hnz⟩
        obtain ⟨hc1, hnD⟩ := (hz_iff n).mpr hnz
        have hn_mod : n % D = x₀ := by change n % D = x₀ % D at hnD; rwa [Nat.mod_eq_of_lt hx₀_lt] at hnD
        have hmem : n % D ∈ good := by rw [hn_mod, hx₀]; exact Finset.mem_singleton_self _
        exact ⟨hnI, hc1, (hfilt_good n hnI).mpr hmem⟩
    rw [hfilt_eq, hcard1, Nat.cast_one, Nat.card_Ioc]
    have hsub := card_Ioc_filter_modEq_sub_le_one L U (18 * D) z hLU (Nat.mul_pos (by decide) hD_pos)
    push_cast at hsub
    rw [show ((U - L : ℕ) : ℝ) / 18 * (1 / (D : ℝ)) = ((U - L : ℕ) : ℝ) / (18 * (D : ℝ)) by ring]
    exact hsub

lemma four_shift_block_boxConv {Y : ℕ} (bb : BlockBrun5 Y)
    (N m c₁ c₂ : ℕ) (hm2N : m ≤ 2 * N) (hm_mod : Nat.ModEq 18 m (c₁ + c₂))
    (T : Fin 4 → bb.ι → Finset (Finset ℕ))
    (hT : ∀ a i s, s ∈ T a i → s ⊆ bb.P i)
    (w : Fin 4 → bb.ι → Finset ℕ → ℝ)
    (hw : ∀ a i s, s ∈ T a i → |w a i s| ≤ 1) :
    let F : Fin 4 → ℕ → ℝ := fun a n =>
      ∏ i : bb.ι, ∑ s ∈ T a i, if (∏ p ∈ s, p) ∣ n then w a i s else 0
    let I_m := (winI N).filter (fun n => m - n ∈ winI N)
    |boxConv N (fun n => if Nat.ModEq 18 n c₁ then F 0 n * F 1 (n + 2) else 0)
        (fun b => if Nat.ModEq 18 b c₂ then F 2 b * F 3 (b + 2) else 0) m -
      ((I_m.card : ℝ) / 18) *
        ∏ i : bb.ι, blockLocal4 (bb.P i) m
          (fun n => ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ n then w 0 i s else 0)
          (fun n => ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ n then w 1 i s else 0)
          (fun n => ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ n then w 2 i s else 0)
          (fun n => ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ n then w 3 i s else 0)| ≤
      ∏ a : Fin 4, ((Fintype.piFinset (T a)).card : ℝ) := by
  classical
  intro F I_m
  let L := winLo N
  let U := if 2 * winLo N + 1 < m then min (2 * N) (m - winLo N - 1) else winLo N
  have hLU : L ≤ U := by
    dsimp only [L, U]
    split_ifs with h
    · exact le_min (by omega) (by omega)
    · exact le_rfl
  have hIm_eq : I_m = Finset.Ioc L U := by
    ext n
    simp only [I_m, Finset.mem_filter, winI, Finset.mem_Ioc, L, U]
    by_cases hm_gt : 2 * winLo N + 1 < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm_gt)]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩
        exact ⟨h1, le_min h2 (by omega)⟩
      · rintro ⟨h1, h2⟩
        have hn2 : n ≤ 2 * N := h2.trans (min_le_left _ _)
        have hnm : n ≤ m - winLo N - 1 := h2.trans (min_le_right _ _)
        exact ⟨⟨h1, hn2⟩, ⟨by omega, by omega⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm_gt)]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨h3, _⟩⟩; omega
      · intro ⟨h1, h2⟩; omega
  have hIm_le_m : ∀ n ∈ I_m, n ≤ m := by
    intro n hn
    have h2 := (Finset.mem_filter.mp hn).2
    simp only [winI, Finset.mem_Ioc] at h2
    omega
  have hIm_mod : ∀ n ∈ I_m,
      (Nat.ModEq 18 n c₁ ∧ Nat.ModEq 18 (m - n) c₂) ↔ Nat.ModEq 18 n c₁ := by
    intro n hn
    have hnm := hIm_le_m n hn
    constructor
    · exact fun h => h.1
    · intro h1
      refine ⟨h1, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff] at h1 hm_mod ⊢
      rw [Nat.cast_add] at hm_mod
      rw [Nat.cast_sub hnm]
      linear_combination hm_mod - h1
  have hconv_eq :
      boxConv N (fun n => if Nat.ModEq 18 n c₁ then F 0 n * F 1 (n + 2) else 0)
        (fun b => if Nat.ModEq 18 b c₂ then F 2 b * F 3 (b + 2) else 0) m =
      ∑ n ∈ I_m, (if Nat.ModEq 18 n c₁ then F 0 n * F 1 (n + 2) * F 2 (m - n) * F 3 (m - n + 2) else 0) := by
    unfold boxConv boxConvOn
    have hfilt_eq : (winI N).filter (fun n => n < m ∧ m - n ∈ winI N) = I_m := by
      ext n
      simp only [I_m, Finset.mem_filter, winI, Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, h2⟩
    rw [← Finset.sum_filter (p := fun n => n < m ∧ m - n ∈ winI N), hfilt_eq]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hm_iff := hIm_mod n hn
    dsimp only
    by_cases hc1 : Nat.ModEq 18 n c₁
    · have hc2 : Nat.ModEq 18 (m - n) c₂ := (hm_iff.mpr hc1).2
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), ite_eq_left_of_eq_true _ _ (eq_true hc2),
          ite_eq_left_of_eq_true _ _ (eq_true hc1)]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), ite_eq_right_of_eq_false _ _ (eq_false hc1)]
      simp
  let PiSet := fun a : Fin 4 => Fintype.piFinset (T a)
  let dFn : Fin 4 → (bb.ι → Finset ℕ) → ℕ := fun a f => ∏ i : bb.ι, ∏ p ∈ f i, p
  let wFn : Fin 4 → (bb.ι → Finset ℕ) → ℝ := fun a f => ∏ i : bb.ι, w a i (f i)
  have hF_expand : ∀ (a : Fin 4) (n : ℕ),
      F a n = ∑ f ∈ PiSet a, wFn a f * if dFn a f ∣ n then (1 : ℝ) else 0 := by
    intro a n
    dsimp only [F, PiSet]
    rw [prod_univ_sum_piFinset]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Fintype.mem_piFinset] at hf
    have hfP : ∀ i, f i ⊆ bb.P i := fun i => hT a i (f i) (hf i)
    have hpr_f : ∀ i, ∀ p ∈ f i, Nat.Prime p := fun i p hp =>
      (primes5_prime (bb.block_primes i p (hfP i hp))).1
    have hcop : Pairwise (fun i j => Nat.Coprime (∏ p ∈ f i, p) (∏ p ∈ f j, p)) := by
      intro i j hij
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun he => Finset.disjoint_left.mp (bb.pairwise_disjoint hij) (hfP i hp) (he ▸ hfP j hq)
      exact (Nat.coprime_primes (hpr_f i p hp) (hpr_f j q hq)).mpr hne
    have hdvd_iff : dFn a f ∣ n ↔ ∀ i : bb.ι, (∏ p ∈ f i, p) ∣ n := by
      dsimp only [dFn]
      constructor
      · intro h i; exact (Finset.dvd_prod_of_mem (fun j => ∏ p ∈ f j, p) (Finset.mem_univ i)).trans h
      · intro h
        have hprod_dvd : ∀ s : Finset bb.ι, (∀ i ∈ s, (∏ p ∈ f i, p) ∣ n) →
            (∏ i ∈ s, ∏ p ∈ f i, p) ∣ n := by
          intro s hs
          induction s using Finset.induction with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi]
            have hcop_s : Nat.Coprime (∏ p ∈ f i, p) (∏ j ∈ s, ∏ p ∈ f j, p) :=
              Nat.Coprime.prod_right fun j hj => hcop (fun he => hi (he ▸ hj))
            exact hcop_s.mul_dvd_of_dvd_of_dvd (hs i (Finset.mem_insert_self i s))
              (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
        exact hprod_dvd Finset.univ (fun i _ => h i)
    by_cases hdn : ∀ i : bb.ι, (∏ p ∈ f i, p) ∣ n
    · have h1 : dFn a f ∣ n := hdvd_iff.mpr hdn
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), mul_one]
      refine Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true (hdn i))
    · have h1 : ¬ dFn a f ∣ n := mt hdvd_iff.mp hdn
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), mul_zero]
      push Not at hdn
      rcases hdn with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_of_eq_false _ _ (eq_false hi))
  let Q := ∏ p ∈ primes5 Y, p
  have hQ_pr : ∀ p ∈ primes5 Y, Nat.Prime p := fun p hp => (primes5_prime hp).1
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hQ_pr p hp).pos
  have hconv_sum :
      ∑ n ∈ I_m, (if Nat.ModEq 18 n c₁ then F 0 n * F 1 (n + 2) * F 2 (m - n) * F 3 (m - n + 2) else 0) =
      ∑ f₀ ∈ PiSet 0, ∑ f₁ ∈ PiSet 1, ∑ f₂ ∈ PiSet 2, ∑ f₃ ∈ PiSet 3,
        wFn 0 f₀ * wFn 1 f₁ * wFn 2 f₂ * wFn 3 f₃ *
          ((I_m.filter (fun n => Nat.ModEq 18 n c₁ ∧
            dFn 0 f₀ ∣ n ∧ dFn 1 f₁ ∣ n + 2 ∧ dFn 2 f₂ ∣ m - n ∧ dFn 3 f₃ ∣ m - n + 2)).card : ℝ) := by
    have hpt : ∀ n ∈ I_m,
        (if Nat.ModEq 18 n c₁ then F 0 n * F 1 (n + 2) * F 2 (m - n) * F 3 (m - n + 2) else 0) =
        ∑ f₀ ∈ PiSet 0, ∑ f₁ ∈ PiSet 1, ∑ f₂ ∈ PiSet 2, ∑ f₃ ∈ PiSet 3,
          wFn 0 f₀ * wFn 1 f₁ * wFn 2 f₂ * wFn 3 f₃ *
            (if Nat.ModEq 18 n c₁ ∧ dFn 0 f₀ ∣ n ∧ dFn 1 f₁ ∣ n + 2 ∧
              dFn 2 f₂ ∣ m - n ∧ dFn 3 f₃ ∣ m - n + 2 then (1 : ℝ) else 0) := by
      intro n _
      rw [hF_expand 0 n, hF_expand 1 (n + 2), hF_expand 2 (m - n), hF_expand 3 (m - n + 2)]
      rw [sum_prod4]
      by_cases hc : Nat.ModEq 18 n c₁
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ =>
          Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun f₃ _ => ?_
        have h_ite : (if Nat.ModEq 18 n c₁ ∧ dFn 0 f₀ ∣ n ∧ dFn 1 f₁ ∣ n + 2 ∧
              dFn 2 f₂ ∣ m - n ∧ dFn 3 f₃ ∣ m - n + 2 then (1 : ℝ) else 0) =
            if dFn 0 f₀ ∣ n ∧ dFn 1 f₁ ∣ n + 2 ∧ dFn 2 f₂ ∣ m - n ∧ dFn 3 f₃ ∣ m - n + 2
            then (1 : ℝ) else 0 := by simp only [hc, true_and]
        rw [h_ite]
        exact prod4_ite_and_mul _ _ _ _ _ _ _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        symm
        refine Finset.sum_eq_zero fun f₀ _ => Finset.sum_eq_zero fun f₁ _ =>
          Finset.sum_eq_zero fun f₂ _ => Finset.sum_eq_zero fun f₃ _ => ?_
        have hnot : ¬ (Nat.ModEq 18 n c₁ ∧ dFn 0 f₀ ∣ n ∧ dFn 1 f₁ ∣ n + 2 ∧
            dFn 2 f₂ ∣ m - n ∧ dFn 3 f₃ ∣ m - n + 2) := fun h => hc h.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
    rw [Finset.sum_congr rfl hpt]
    simp_rw [Finset.sum_comm (s := I_m)]
    refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ =>
      Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun f₃ _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter (s := I_m)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hQ_main :
      ((I_m.card : ℝ) / 18) *
        ∏ i : bb.ι, blockLocal4 (bb.P i) m
          (fun n => ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ n then w 0 i s else 0)
          (fun n => ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ n then w 1 i s else 0)
          (fun n => ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ n then w 2 i s else 0)
          (fun n => ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ n then w 3 i s else 0) =
      ∑ f₀ ∈ PiSet 0, ∑ f₁ ∈ PiSet 1, ∑ f₂ ∈ PiSet 2, ∑ f₃ ∈ PiSet 3,
        wFn 0 f₀ * wFn 1 f₁ * wFn 2 f₂ * wFn 3 f₃ *
          (((I_m.card : ℝ) / 18) * ((Q : ℝ)⁻¹ * ∑ x ∈ Finset.range Q,
            if dFn 0 f₀ ∣ x ∧ dFn 1 f₁ ∣ x + 2 ∧ dFn 2 f₂ ∣ Q - x + m ∧ dFn 3 f₃ ∣ Q - x + m + 2
            then (1 : ℝ) else 0)) := by
    let Q_i : bb.ι → ℕ := fun i => ∏ p ∈ bb.P i, p
    have hQi_pos : ∀ i : bb.ι, 0 < Q_i i := fun i =>
      Finset.prod_pos fun p hp => (primes5_prime (bb.block_primes i p hp)).1.pos
    have hQi_cop : Pairwise (fun i j => Nat.Coprime (Q_i i) (Q_i j)) := by
      intro i j hij
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp_pr := (primes5_prime (bb.block_primes i p hp)).1
      have hq_pr := (primes5_prime (bb.block_primes j q hq)).1
      have hne : p ≠ q := fun he => Finset.disjoint_left.mp (bb.pairwise_disjoint hij) hp (he ▸ hq)
      exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
    have hQ_prod : Q = ∏ i : bb.ι, Q_i i := by
      have hbi : primes5 Y = Finset.univ.biUnion bb.P := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun hp => bb.cover p hp, fun ⟨i, hpi⟩ => bb.block_primes i p hpi⟩
      dsimp only [Q, Q_i]
      rw [hbi, Finset.prod_biUnion (fun i _ j _ hij => bb.pairwise_disjoint hij)]
    have hprod_local :
        ∏ i : bb.ι, blockLocal4 (bb.P i) m
          (fun n => ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ n then w 0 i s else 0)
          (fun n => ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ n then w 1 i s else 0)
          (fun n => ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ n then w 2 i s else 0)
          (fun n => ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ n then w 3 i s else 0) =
        ((Q : ℝ)⁻¹) * ∑ x ∈ Finset.range Q,
          F 0 x * F 1 (x + 2) * F 2 (Q - x + m) * F 3 (Q - x + m + 2) := by
      unfold blockLocal4
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      have hQ_cast : (∏ i : bb.ι, (Q_i i : ℝ))⁻¹ = (Q : ℝ)⁻¹ := by
        rw [hQ_prod]; push_cast; rfl
      change (∏ i : bb.ι, (Q_i i : ℝ))⁻¹ * _ = _
      rw [hQ_cast]
      congr 1
      let g_blk : bb.ι → ℕ → ℝ := fun i r =>
        (∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ r then w 0 i s else 0) *
        (∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ r + 2 then w 1 i s else 0) *
        (∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ Q_i i - r + m then w 2 i s else 0) *
        (∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ Q_i i - r + m + 2 then w 3 i s else 0)
      have h1 : ∏ i : bb.ι, ∑ r ∈ Finset.range (Q_i i), g_blk i r =
          ∑ x ∈ Finset.range Q, ∏ i : bb.ι, g_blk i (x % Q_i i) := by
        rw [hQ_prod]
        exact (prod_coprime_mod_avg Q_i hQi_pos hQi_cop g_blk).symm
      rw [h1]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxQ : x ≤ Q := (Finset.mem_range.mp hx).le
      dsimp only [F, g_blk]
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hQiQ : Q_i i ∣ Q := by rw [hQ_prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hmod0 : ∀ s ∈ T 0 i, ((∏ p ∈ s, p) ∣ x % Q_i i ↔ (∏ p ∈ s, p) ∣ x) := fun s hs =>
        Nat.dvd_mod_iff (Finset.prod_dvd_prod_of_subset _ _ id (hT 0 i s hs))
      have hmod1 : ∀ s ∈ T 1 i, ((∏ p ∈ s, p) ∣ x % Q_i i + 2 ↔ (∏ p ∈ s, p) ∣ x + 2) := fun s hs => by
        have hd : (∏ p ∈ s, p) ∣ Q_i i := Finset.prod_dvd_prod_of_subset _ _ id (hT 1 i s hs)
        rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
            Nat.cast_add, Nat.cast_add,
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq x (Q_i i)).of_dvd hd)]
      have hmod2 : ∀ s ∈ T 2 i,
          ((∏ p ∈ s, p) ∣ Q_i i - x % Q_i i + m ↔ (∏ p ∈ s, p) ∣ Q - x + m) := fun s hs =>
        (dvd_sub_range_eq_dvd_mod (Finset.prod_dvd_prod_of_subset _ _ id (hT 2 i s hs))
          hQiQ (hQi_pos i) hxQ).symm
      have hmod3 : ∀ s ∈ T 3 i,
          ((∏ p ∈ s, p) ∣ Q_i i - x % Q_i i + m + 2 ↔ (∏ p ∈ s, p) ∣ Q - x + m + 2) := fun s hs =>
        (dvd_sub_range_add2_eq_dvd_mod (Finset.prod_dvd_prod_of_subset _ _ id (hT 3 i s hs))
          hQiQ (hQi_pos i) hxQ).symm
      have hs0 : ∑ s ∈ T 0 i, (if (∏ p ∈ s, p) ∣ x % Q_i i then w 0 i s else 0) =
          ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ x then w 0 i s else 0 :=
        Finset.sum_congr rfl fun s hs => by simp only [hmod0 s hs]
      have hs1 : ∑ s ∈ T 1 i, (if (∏ p ∈ s, p) ∣ x % Q_i i + 2 then w 1 i s else 0) =
          ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ x + 2 then w 1 i s else 0 :=
        Finset.sum_congr rfl fun s hs => by simp only [hmod1 s hs]
      have hs2 : ∑ s ∈ T 2 i, (if (∏ p ∈ s, p) ∣ Q_i i - x % Q_i i + m then w 2 i s else 0) =
          ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ Q - x + m then w 2 i s else 0 :=
        Finset.sum_congr rfl fun s hs => by simp only [hmod2 s hs]
      have hs3 : ∑ s ∈ T 3 i, (if (∏ p ∈ s, p) ∣ Q_i i - x % Q_i i + m + 2 then w 3 i s else 0) =
          ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ Q - x + m + 2 then w 3 i s else 0 :=
        Finset.sum_congr rfl fun s hs => by simp only [hmod3 s hs]
      rw [hs0, hs1, hs2, hs3]
    rw [hprod_local]
    have hsum_Q : ∑ x ∈ Finset.range Q, F 0 x * F 1 (x + 2) * F 2 (Q - x + m) * F 3 (Q - x + m + 2) =
        ∑ f₀ ∈ PiSet 0, ∑ f₁ ∈ PiSet 1, ∑ f₂ ∈ PiSet 2, ∑ f₃ ∈ PiSet 3,
          wFn 0 f₀ * wFn 1 f₁ * wFn 2 f₂ * wFn 3 f₃ *
            ∑ x ∈ Finset.range Q,
              if dFn 0 f₀ ∣ x ∧ dFn 1 f₁ ∣ x + 2 ∧ dFn 2 f₂ ∣ Q - x + m ∧ dFn 3 f₃ ∣ Q - x + m + 2
              then (1 : ℝ) else 0 := by
      have hpt : ∀ x ∈ Finset.range Q,
          F 0 x * F 1 (x + 2) * F 2 (Q - x + m) * F 3 (Q - x + m + 2) =
          ∑ f₀ ∈ PiSet 0, ∑ f₁ ∈ PiSet 1, ∑ f₂ ∈ PiSet 2, ∑ f₃ ∈ PiSet 3,
            wFn 0 f₀ * wFn 1 f₁ * wFn 2 f₂ * wFn 3 f₃ *
              (if dFn 0 f₀ ∣ x ∧ dFn 1 f₁ ∣ x + 2 ∧ dFn 2 f₂ ∣ Q - x + m ∧
                dFn 3 f₃ ∣ Q - x + m + 2 then (1 : ℝ) else 0) := by
        intro x _
        rw [hF_expand 0 x, hF_expand 1 (x + 2), hF_expand 2 (Q - x + m), hF_expand 3 (Q - x + m + 2)]
        rw [sum_prod4]
        refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ =>
          Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun f₃ _ => ?_
        exact prod4_ite_and_mul _ _ _ _ _ _ _ _
      rw [Finset.sum_congr rfl hpt]
      simp_rw [Finset.sum_comm (s := Finset.range Q)]
      refine Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ =>
        Finset.sum_congr rfl fun f₂ _ => Finset.sum_congr rfl fun f₃ _ => ?_
      rw [← Finset.mul_sum]
    rw [hsum_Q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₀ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₃ _ => ?_
    ring
  have herr_pt : ∀ f₀ ∈ PiSet 0, ∀ f₁ ∈ PiSet 1, ∀ f₂ ∈ PiSet 2, ∀ f₃ ∈ PiSet 3,
      |((I_m.filter (fun n => Nat.ModEq 18 n c₁ ∧
          dFn 0 f₀ ∣ n ∧ dFn 1 f₁ ∣ n + 2 ∧ dFn 2 f₂ ∣ m - n ∧ dFn 3 f₃ ∣ m - n + 2)).card : ℝ) -
        ((I_m.card : ℝ) / 18) * ((Q : ℝ)⁻¹ * ∑ x ∈ Finset.range Q,
          if dFn 0 f₀ ∣ x ∧ dFn 1 f₁ ∣ x + 2 ∧ dFn 2 f₂ ∣ Q - x + m ∧ dFn 3 f₃ ∣ Q - x + m + 2
          then (1 : ℝ) else 0)| ≤ 1 := by
    intro f₀ hf₀ f₁ hf₁ f₂ hf₂ f₃ hf₃
    rw [Fintype.mem_piFinset] at hf₀ hf₁ hf₂ hf₃
    let U_p : Finset ℕ := Finset.univ.biUnion (fun i => f₀ i ∪ f₁ i ∪ f₂ i ∪ f₃ i)
    have hUp_sub : U_p ⊆ primes5 Y := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
      simp only [Finset.mem_union] at hi
      rcases hi with ((h0 | h1) | h2) | h3
      · exact bb.block_primes i p (hT 0 i _ (hf₀ i) h0)
      · exact bb.block_primes i p (hT 1 i _ (hf₁ i) h1)
      · exact bb.block_primes i p (hT 2 i _ (hf₂ i) h2)
      · exact bb.block_primes i p (hT 3 i _ (hf₃ i) h3)
    have hdD : dFn 0 f₀ ∣ ∏ p ∈ U_p, p ∧ dFn 1 f₁ ∣ ∏ p ∈ U_p, p ∧
        dFn 2 f₂ ∣ ∏ p ∈ U_p, p ∧ dFn 3 f₃ ∣ ∏ p ∈ U_p, p := by
      have hsub_D : ∀ (a : Fin 4) (f : bb.ι → Finset ℕ), (∀ i, f i ⊆ bb.P i) →
          (∀ i, f i ⊆ U_p) → dFn a f ∣ ∏ p ∈ U_p, p := by
        intro a f hfP hfU
        have hcop : Pairwise (fun i j => Nat.Coprime (∏ p ∈ f i, p) (∏ p ∈ f j, p)) := by
          intro i j hij
          refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
          have hp_pr := (primes5_prime (bb.block_primes i p (hfP i hp))).1
          have hq_pr := (primes5_prime (bb.block_primes j q (hfP j hq))).1
          have hne : p ≠ q := fun he => Finset.disjoint_left.mp (bb.pairwise_disjoint hij) (hfP i hp) (he ▸ hfP j hq)
          exact (Nat.coprime_primes hp_pr hq_pr).mpr hne
        have hprod_dvd : ∀ s : Finset bb.ι, (∀ i ∈ s, (∏ p ∈ f i, p) ∣ ∏ p ∈ U_p, p) →
            (∏ i ∈ s, ∏ p ∈ f i, p) ∣ ∏ p ∈ U_p, p := by
          intro s hs
          induction s using Finset.induction with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi]
            have hcop_s : Nat.Coprime (∏ p ∈ f i, p) (∏ j ∈ s, ∏ p ∈ f j, p) :=
              Nat.Coprime.prod_right fun j hj => hcop (fun he => hi (he ▸ hj))
            exact hcop_s.mul_dvd_of_dvd_of_dvd (hs i (Finset.mem_insert_self i s))
              (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
        exact hprod_dvd Finset.univ fun i _ => Finset.prod_dvd_prod_of_subset _ _ id (hfU i)
      refine ⟨hsub_D 0 f₀ (fun i => hT 0 i _ (hf₀ i)) (fun i p hp =>
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))⟩),
        hsub_D 1 f₁ (fun i => hT 1 i _ (hf₁ i)) (fun i p hp =>
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))⟩),
        hsub_D 2 f₂ (fun i => hT 2 i _ (hf₂ i)) (fun i p hp =>
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ (Finset.mem_union_right _ hp)⟩),
        hsub_D 3 f₃ (fun i => hT 3 i _ (hf₃ i)) (fun i p hp =>
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hp⟩)⟩
    have hUp_dvd : ∀ p ∈ U_p, p ∣ dFn 0 f₀ ∨ p ∣ dFn 1 f₁ ∨ p ∣ dFn 2 f₂ ∨ p ∣ dFn 3 f₃ := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
      simp only [Finset.mem_union] at hi
      rcases hi with ((h0 | h1) | h2) | h3
      · exact Or.inl ((Finset.dvd_prod_of_mem _ h0).trans
          (Finset.dvd_prod_of_mem (fun j => ∏ q ∈ f₀ j, q) (Finset.mem_univ i)))
      · exact Or.inr (Or.inl ((Finset.dvd_prod_of_mem _ h1).trans
          (Finset.dvd_prod_of_mem (fun j => ∏ q ∈ f₁ j, q) (Finset.mem_univ i))))
      · exact Or.inr (Or.inr (Or.inl ((Finset.dvd_prod_of_mem _ h2).trans
          (Finset.dvd_prod_of_mem (fun j => ∏ q ∈ f₂ j, q) (Finset.mem_univ i)))))
      · exact Or.inr (Or.inr (Or.inr ((Finset.dvd_prod_of_mem _ h3).trans
          (Finset.dvd_prod_of_mem (fun j => ∏ q ∈ f₃ j, q) (Finset.mem_univ i)))))
    rw [hIm_eq]
    exact four_shift_crt_card_err U_p hUp_sub m c₁ L U Q (dFn 0 f₀) (dFn 1 f₁) (dFn 2 f₂) (dFn 3 f₃)
      hLU (fun n hn => hIm_le_m n (hIm_eq ▸ hn)) rfl hdD hUp_dvd
  rw [hconv_eq, hconv_sum, hQ_main, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ f₀ ∈ PiSet 0, |∑ f₁ ∈ PiSet 1, _ - ∑ f₁ ∈ PiSet 1, _|
      ≤ ∑ f₀ ∈ PiSet 0, ∑ f₁ ∈ PiSet 1, ∑ f₂ ∈ PiSet 2, ∑ f₃ ∈ PiSet 3, (1 : ℝ) := by
        refine Finset.sum_le_sum fun f₀ hf₀ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f₁ hf₁ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f₂ hf₂ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f₃ hf₃ => ?_)
        rw [← mul_sub, abs_mul]
        have hw_bd : ∀ a : Fin 4, ∀ f ∈ PiSet a, |wFn a f| ≤ 1 := fun a f hf => by
          rw [Fintype.mem_piFinset] at hf
          dsimp only [wFn]
          rw [Finset.abs_prod]
          calc ∏ i : bb.ι, |w a i (f i)| ≤ ∏ _i : bb.ι, (1 : ℝ) :=
                prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => abs_nonneg _)
                  (fun i _ => hw a i (f i) (hf i))
            _ = 1 := by simp
        have hwp : |wFn 0 f₀ * wFn 1 f₁ * wFn 2 f₂ * wFn 3 f₃| ≤ 1 :=
          mul_abs_le_one (mul_abs_le_one (mul_abs_le_one (hw_bd 0 f₀ hf₀) (hw_bd 1 f₁ hf₁))
            (hw_bd 2 f₂ hf₂)) (hw_bd 3 f₃ hf₃)
        exact (mul_le_mul hwp (herr_pt f₀ hf₀ f₁ hf₁ f₂ hf₂ f₃ hf₃) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = ∏ a : Fin 4, ((PiSet a).card : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Fin.prod_univ_four]
        ring

/-! ### Difference Between Pre-Sieve Upper Bound and Cramér Model -/

private lemma BlockBrun5.preSieve5_true_eq {Y : ℕ} (bb : BlockBrun5 Y) (n : ℕ) :
    preSieve5 bb.toPreSieveSpec true n =
      modelNorm5 Y * ∏ i : bb.ι, upperBlock (bb.P i) (2 * bb.r i) n := by
  unfold preSieve5
  congr 1
  simp only [BlockBrun5.toPreSieveSpec, ↓reduceIte, BlockBrun5.suppHi]
  rw [Finset.sum_image bb.pi_inj]
  have hprod_up :
      ∑ f ∈ Fintype.piFinset (fun i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)),
          (if (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n then
            BlockBrun5.wtHi (∏ i : bb.ι, ∏ p ∈ f i, p) else 0) =
        ∏ i : bb.ι, upperBlock (bb.P i) (2 * bb.r i) n := by
    unfold upperBlock
    rw [prod_univ_sum_piFinset]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Fintype.mem_piFinset] at hf
    have hfP : ∀ i, f i ⊆ bb.P i := fun i => Finset.mem_powerset.mp (Finset.mem_filter.mp (hf i)).1
    have hpr_f : ∀ i, ∀ p ∈ f i, Nat.Prime p := fun i p hp =>
      (primes5_prime (bb.block_primes i p (hfP i hp))).1
    have hcop : Pairwise (fun i j => Nat.Coprime (∏ p ∈ f i, p) (∏ p ∈ f j, p)) := by
      intro i j hij
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun he => Finset.disjoint_left.mp (bb.pairwise_disjoint hij) (hfP i hp) (he ▸ hfP j hq)
      exact (Nat.coprime_primes (hpr_f i p hp) (hpr_f j q hq)).mpr hne
    have hdvd_iff : (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n ↔ ∀ i : bb.ι, (∏ p ∈ f i, p) ∣ n := by
      constructor
      · intro h i; exact (Finset.dvd_prod_of_mem (fun j => ∏ r ∈ f j, r) (Finset.mem_univ i)).trans h
      · intro h
        have hprod_dvd : ∀ s : Finset bb.ι, (∀ i ∈ s, (∏ p ∈ f i, p) ∣ n) →
            (∏ i ∈ s, ∏ p ∈ f i, p) ∣ n := by
          intro s hs
          induction s using Finset.induction with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi]
            have hcop_s : Nat.Coprime (∏ p ∈ f i, p) (∏ j ∈ s, ∏ p ∈ f j, p) :=
              Nat.Coprime.prod_right fun j hj => hcop (fun heq => hi (heq ▸ hj))
            exact hcop_s.mul_dvd_of_dvd_of_dvd (hs i (Finset.mem_insert_self i s))
              (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
        exact hprod_dvd Finset.univ (fun i _ => h i)
    have hpf_card : (∏ i : bb.ι, ∏ p ∈ f i, p).primeFactors.card = ∑ i : bb.ι, (f i).card := by
      rw [bb.primeFactors_prod_eq f hfP, Finset.card_biUnion]
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpi hpj
      exact Finset.disjoint_left.mp (bb.pairwise_disjoint hij) (hfP i hpi) (hfP j hpj)
    by_cases hdn : ∀ i : bb.ι, (∏ p ∈ f i, p) ∣ n
    · have h1 : (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n := hdvd_iff.mpr hdn
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      have h2 : ∏ i : bb.ι, (if (∏ p ∈ f i, p) ∣ n then (-1 : ℝ) ^ (f i).card else 0) =
          ∏ i : bb.ι, (-1 : ℝ) ^ (f i).card :=
        Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true (hdn i))
      rw [h2, Finset.prod_pow_eq_pow_sum, ← hpf_card]
      unfold BlockBrun5.wtHi
      rw [neg_one_pow_eq_ite]
    · have h1 : ¬ (∏ i : bb.ι, ∏ p ∈ f i, p) ∣ n := mt hdvd_iff.mp hdn
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      push Not at hdn
      rcases hdn with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_of_eq_false _ _ (eq_false hi))).symm
  exact hprod_up

private lemma BlockBrun5.cramer5_eq {Y : ℕ} (bb : BlockBrun5 Y) (n : ℕ) :
    cramer5 Y n =
      modelNorm5 Y * ∏ i : bb.ι, (if ∀ p ∈ bb.P i, ¬ p ∣ n then (1 : ℝ) else 0) := by
  unfold cramer5
  have hall : (∀ p ∈ primes5 Y, ¬ p ∣ n) ↔ ∀ i : bb.ι, ∀ p ∈ bb.P i, ¬ p ∣ n := by
    constructor
    · intro h i p hp; exact h p (bb.block_primes i p hp)
    · intro h p hp; obtain ⟨i, hpi⟩ := bb.cover p hp; exact h i p hpi
  by_cases h : ∀ p ∈ primes5 Y, ¬ p ∣ n
  · have hi : ∀ i : bb.ι, ∀ p ∈ bb.P i, ¬ p ∣ n := hall.mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hp : ∏ i : bb.ι, (if ∀ p ∈ bb.P i, ¬ p ∣ n then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => ite_eq_left_of_eq_true _ _ (eq_true (hi i))
    rw [hp, mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hnot : ¬ ∀ i : bb.ι, ∀ p ∈ bb.P i, ¬ p ∣ n := mt hall.mpr h
    have hnot_i : ∃ i : bb.ι, ¬ ∀ p ∈ bb.P i, ¬ p ∣ n := by push Not at hnot ⊢; exact hnot
    rcases hnot_i with ⟨i, hi⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_of_eq_false _ _ (eq_false hi)), mul_zero]

private lemma BlockBrun5.piFinset_card_le_D_lim {Y : ℕ} (bb : BlockBrun5 Y) :
    (Fintype.piFinset (fun i : bb.ι => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i))).card ≤
      bb.D_lim := by
  have h1 : (Fintype.piFinset (fun i : bb.ι =>
      (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i))).card = bb.suppHi.card := by
    unfold BlockBrun5.suppHi
    exact (Finset.card_image_of_injOn bb.pi_inj).symm
  have hsub : bb.suppHi ⊆ Finset.Icc 1 bb.D_lim := by
    intro d hd
    have hp := bb.toPreSieveSpec.supp_props true d (by simpa [BlockBrun5.toPreSieveSpec] using hd)
    exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩
  rw [h1]
  exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])

private lemma card_powersetCard_succ_le (S : Finset ℕ) (k : ℕ) :
    (S.powersetCard (k + 1)).card ≤ S.card * (S.powersetCard k).card := by
  have hsub : S.powersetCard (k + 1) ⊆ (S ×ˢ S.powersetCard k).image (fun p => insert p.1 p.2) := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨a, ha⟩
    refine Finset.mem_image.mpr ⟨(a, s.erase a), Finset.mem_product.mpr ⟨hs.1 ha,
      Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset a s).trans hs.1, by
        rw [Finset.card_erase_of_mem ha, hs.2]; omega⟩⟩, Finset.insert_erase ha⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)

private lemma one_sub_four_div_ge_exp_neg {p : ℕ} (hp : 6 ≤ p) :
    Real.exp (-8 / (p : ℝ)) ≤ 1 - 4 / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast hp
  have hx : 0 ≤ (8 : ℝ) / p := by positivity
  have hexp := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hexp
  have hpoly : (1 - 4 / (p : ℝ)) * (1 + 8 / (p : ℝ) + (8 / (p : ℝ)) ^ 2 / 2) - 1 =
      4 * ((p : ℝ) ^ 2 - 32) / (p : ℝ) ^ 3 := by
    field_simp [hp0]; ring
  have hge1 : 1 ≤ (1 - 4 / (p : ℝ)) * (1 + 8 / (p : ℝ) + (8 / (p : ℝ)) ^ 2 / 2) := by
    have hnn : 0 ≤ 4 * ((p : ℝ) ^ 2 - 32) / (p : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (p : ℝ) ^ 2 - 32 := by nlinarith
      positivity
    linarith
  have h14 : 0 ≤ 1 - 4 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hmul : 1 ≤ (1 - 4 / (p : ℝ)) * Real.exp (8 / (p : ℝ)) :=
    hge1.trans (mul_le_mul_of_nonneg_left hexp h14)
  rw [neg_div, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

lemma blockStarFactor_block_ge_tenth (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p)
    (hsum : ∑ p ∈ S, (1 : ℝ) / p ≤ 1 / 4) (m : ℕ) :
    (1 / 10 : ℝ) ≤ ∏ p ∈ S, blockStarFactor m p := by
  have hge_lo : ∏ p ∈ S, (1 - 4 / (p : ℝ)) ≤ ∏ p ∈ S, blockStarFactor m p := by
    refine prod_le_prod_nonneg S _ _ (fun p hp => ?_) (fun p hp => blockStarFactor_ge_lower (hS p hp).2)
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  refine le_trans ?_ hge_lo
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  by_cases h5 : 5 ∈ S
  · rw [← Finset.mul_prod_erase S _ h5]
    have h5val : (1 - 4 / ((5 : ℕ) : ℝ)) = 1 / 5 := by norm_num
    rw [h5val]
    have hsum_er : ∑ q ∈ S.erase 5, (1 : ℝ) / q ≤ 1 / 20 := by
      have hadd := Finset.add_sum_erase S (fun p : ℕ => (1 : ℝ) / p) h5
      simp only [one_div] at hsum ⊢
      norm_num at hadd
      linarith
    have hprod_er : Real.exp (-2 / 5 : ℝ) ≤ ∏ q ∈ S.erase 5, (1 - 4 / (q : ℝ)) := by
      calc Real.exp (-2 / 5 : ℝ)
          ≤ Real.exp (∑ q ∈ S.erase 5, -8 / (q : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            linarith [show ∑ q ∈ S.erase 5, (-8 : ℝ) / q = (-8) * ∑ q ∈ S.erase 5, (1 : ℝ) / q by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring]
        _ = ∏ q ∈ S.erase 5, Real.exp (-8 / (q : ℝ)) := Real.exp_sum _ _
        _ ≤ ∏ q ∈ S.erase 5, (1 - 4 / (q : ℝ)) := by
            refine prod_le_prod_nonneg _ _ _ (fun _ _ => (Real.exp_pos _).le) fun q hq => ?_
            have hq_mem := Finset.mem_erase.mp hq
            have hq5 := (hS q hq_mem.2).2
            exact one_sub_four_div_ge_exp_neg (by omega)
    have hexp25 : Real.exp (2 / 5 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (2 / 5 : ℝ)) ^ 2 = Real.exp (4 / 5 : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hlt : Real.exp (4 / 5 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      nlinarith [Real.exp_pos (2 / 5 : ℝ)]
    have hinv25 : (1 / 2 : ℝ) ≤ Real.exp (-2 / 5 : ℝ) := by
      rw [show (-2 / 5 : ℝ) = -(2 / 5) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hexp25
    calc (1 / 10 : ℝ) = (1 / 5 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (1 / 5 : ℝ) * Real.exp (-2 / 5 : ℝ) := mul_le_mul_of_nonneg_left hinv25 (by norm_num)
      _ ≤ (1 / 5 : ℝ) * ∏ q ∈ S.erase 5, (1 - 4 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_er (by norm_num)
  · have hprod_all : Real.exp (-2 : ℝ) ≤ ∏ p ∈ S, (1 - 4 / (p : ℝ)) := by
      calc Real.exp (-2 : ℝ)
          ≤ Real.exp (∑ p ∈ S, -8 / (p : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            linarith [show ∑ p ∈ S, (-8 : ℝ) / p = (-8) * ∑ p ∈ S, (1 : ℝ) / p by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring]
        _ = ∏ p ∈ S, Real.exp (-8 / (p : ℝ)) := Real.exp_sum _ _
        _ ≤ ∏ p ∈ S, (1 - 4 / (p : ℝ)) := by
            refine prod_le_prod_nonneg _ _ _ (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
            have hp5 := (hS p hp).2
            have hpne : p ≠ 5 := fun he => h5 (he ▸ hp)
            exact one_sub_four_div_ge_exp_neg (by omega)
    have hexp2 : Real.exp (2 : ℝ) ≤ 10 := by
      have hsq : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hinv2 : (1 / 10 : ℝ) ≤ Real.exp (-2 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) hexp2
    exact hinv2.trans hprod_all

private lemma prod_sub_prod_le_sum_mul {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b t : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i ∧ b i - a i ≤ t i) :
    0 ≤ ∏ i ∈ s, b i - ∏ i ∈ s, a i ∧
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ j ∈ s, ∏ i ∈ s, if i = j then t i else b i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have h_s := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hx_b := h x (Finset.mem_insert_self x s)
    have hB_nn : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg fun i hi =>
      (h i (Finset.mem_insert_of_mem hi)).1.trans (h i (Finset.mem_insert_of_mem hi)).2.1
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hdiff_eq : b x * ∏ i ∈ s, b i - a x * ∏ i ∈ s, a i =
        (b x - a x) * ∏ i ∈ s, b i + a x * (∏ i ∈ s, b i - ∏ i ∈ s, a i) := by ring
    constructor
    · rw [hdiff_eq]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx_b.2.1) hB_nn) (mul_nonneg hx_b.1 h_s.1)
    · rw [Finset.sum_insert hx]
      have hterm_x : ∏ i ∈ insert x s, (if i = x then t i else b i) = t x * ∏ i ∈ s, b i := by
        rw [Finset.prod_insert hx]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ x := fun he => hx (he ▸ hi)
        simp [hne]
      have hterm_s : ∑ j ∈ s, ∏ i ∈ insert x s, (if i = j then t i else b i) =
          b x * ∑ j ∈ s, ∏ i ∈ s, (if i = j then t i else b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.prod_insert hx]
        have hne : x ≠ j := fun he => hx (he ▸ hj)
        simp [hne]
      rw [hterm_x, hterm_s, hdiff_eq]
      have h1 : (b x - a x) * ∏ i ∈ s, b i ≤ t x * ∏ i ∈ s, b i :=
        mul_le_mul_of_nonneg_right hx_b.2.2 hB_nn
      have h2 : a x * (∏ i ∈ s, b i - ∏ i ∈ s, a i) ≤
          b x * ∑ j ∈ s, ∏ i ∈ s, (if i = j then t i else b i) :=
        mul_le_mul hx_b.2.1 h_s.2 h_s.1 (hx_b.1.trans hx_b.2.1)
      linarith

private lemma piFinset_slot_card_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (T' T_u : ι → Finset α) (j : ι) (S_j : Finset α) (Y D : ℕ)
    (h_eq_j : T' j = S_j) (h_ne_j : ∀ i ≠ j, T' i = T_u i)
    (hjc : S_j.card ≤ Y * (T_u j).card)
    (hD : (Fintype.piFinset T_u).card ≤ D) :
    (Fintype.piFinset T').card ≤ Y * D := by
  rw [Fintype.card_piFinset,
      ← Finset.mul_prod_erase (Finset.univ : Finset ι) (fun i => (T' i).card) (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (T' i).card = ∏ i ∈ Finset.univ.erase j, (T_u i).card := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [h_ne_j i (Finset.mem_erase.mp hi).1]
  rw [h_eq_j, h1]
  calc S_j.card * ∏ i ∈ Finset.univ.erase j, (T_u i).card
      ≤ (Y * (T_u j).card) * ∏ i ∈ Finset.univ.erase j, (T_u i).card := Nat.mul_le_mul_right _ hjc
    _ = Y * ((T_u j).card * ∏ i ∈ Finset.univ.erase j, (T_u i).card) := by ring
    _ = Y * ∏ i : ι, (T_u i).card := by
        rw [Finset.mul_prod_erase (Finset.univ : Finset ι) (fun i => (T_u i).card) (Finset.mem_univ j)]
    _ = Y * (Fintype.piFinset T_u).card := by rw [Fintype.card_piFinset]
    _ ≤ Y * D := Nat.mul_le_mul_left Y hD

private lemma prod_fin4_bool_real_le (c₀ c₁ c₂ c₃ Y D : ℕ) (isSlot1 : Bool)
    (h0 : c₀ ≤ if isSlot1 then D else Y * D)
    (h1 : c₁ ≤ if isSlot1 then Y * D else D)
    (h2 : c₂ ≤ D) (h3 : c₃ ≤ D) :
    (c₀ : ℝ) * (c₁ : ℝ) * (c₂ : ℝ) * (c₃ : ℝ) ≤ (Y : ℝ) * (D : ℝ) ^ 4 := by
  have hnat : c₀ * c₁ * c₂ * c₃ ≤ Y * D ^ 4 := by
    cases isSlot1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
      have h0123 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
      exact h0123.trans_eq (by ring)
    · simp only [↓reduceIte] at h0 h1
      have h0123 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3
      exact h0123.trans_eq (by ring)
  exact_mod_cast hnat

private lemma block_tail_slot_boxConv_core {Y : ℕ} (bb : BlockBrun5 Y)
    (N m c₁ c₂ : ℕ) (hm2N : m ≤ 2 * N) (hm_mod : Nat.ModEq 18 m (c₁ + c₂))
    (isSlot1 : Bool) (j : bb.ι)
    (a_loc b_loc : bb.ι → ℝ)
    (U tail : bb.ι → ℕ → ℝ) (ej : ℝ) (hej_nn : 0 ≤ ej)
    (T_u : bb.ι → Finset (Finset ℕ))
    (T : Fin 4 → bb.ι → Finset (Finset ℕ))
    (w : Fin 4 → bb.ι → Finset ℕ → ℝ)
    (lhsFn rhsFn : ℕ → ℝ)
    (hT : ∀ a i s, s ∈ T a i → s ⊆ bb.P i)
    (hw : ∀ a i s, s ∈ T a i → |w a i s| ≤ 1)
    (hF0_fn : (fun n => if Nat.ModEq 18 n c₁ then
        (∏ i : bb.ι, ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ n then w 0 i s else 0) *
        (∏ i : bb.ι, ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ n + 2 then w 1 i s else 0) else 0) = lhsFn)
    (hF1_fn : (fun b => if Nat.ModEq 18 b c₂ then
        (∏ i : bb.ι, ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ b then w 2 i s else 0) *
        (∏ i : bb.ι, ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ b + 2 then w 3 i s else 0) else 0) = rhsFn)
    (hslot_j : ∀ n,
      (∑ s ∈ T 0 j, if (∏ p ∈ s, p) ∣ n then w 0 j s else 0) = (if isSlot1 then U j n else tail j n) ∧
      (∑ s ∈ T 1 j, if (∏ p ∈ s, p) ∣ n then w 1 j s else 0) = (if isSlot1 then tail j n else U j n) ∧
      (∑ s ∈ T 2 j, if (∏ p ∈ s, p) ∣ n then w 2 j s else 0) = U j n ∧
      (∑ s ∈ T 3 j, if (∏ p ∈ s, p) ∣ n then w 3 j s else 0) = U j n)
    (hslot_ne : ∀ (a : Fin 4) (i : bb.ι), i ≠ j → ∀ n,
      (∑ s ∈ T a i, if (∏ p ∈ s, p) ∣ n then w a i s else 0) = U i n)
    (hb_nn : ∀ i, 0 ≤ b_loc i)
    (h_prod_erase : ∏ i ∈ Finset.univ.erase j, b_loc i ≤ 20 * ∏ i : bb.ι, a_loc i)
    (hb_loc_eq : ∀ i : bb.ι, blockLocal4 (bb.P i) m (U i) (U i) (U i) (U i) = b_loc i)
    (htail_le : (if isSlot1 then blockLocal4 (bb.P j) m (U j) (tail j) (U j) (U j)
      else blockLocal4 (bb.P j) m (tail j) (U j) (U j) (U j)) ≤ 5 * ej)
    (hpi_u_le : (Fintype.piFinset T_u).card ≤ bb.D_lim)
    (S_j : Finset (Finset ℕ)) (hjc : S_j.card ≤ Y * (T_u j).card)
    (hT_slot : T (if isSlot1 then 1 else 0) j = S_j ∧
      (∀ i ≠ j, T (if isSlot1 then 1 else 0) i = T_u i) ∧
      (∀ a : Fin 4, a ≠ (if isSlot1 then 1 else 0) → T a = T_u)) :
    let I_m := (winI N).filter (fun n => m - n ∈ winI N)
    boxConv N lhsFn rhsFn m ≤
      ((I_m.card : ℝ) / 18) * (100 * ej * ∏ i : bb.ι, a_loc i) + (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
  classical
  intro I_m
  have h4 := four_shift_block_boxConv bb N m c₁ c₂ hm2N hm_mod T hT w hw
  dsimp only at h4
  rw [hF0_fn, hF1_fn] at h4
  have hloc_le : ∏ i : bb.ι, blockLocal4 (bb.P i) m
        (fun n => ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ n then w 0 i s else 0)
        (fun n => ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ n then w 1 i s else 0)
        (fun n => ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ n then w 2 i s else 0)
        (fun n => ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ n then w 3 i s else 0) ≤
      100 * ej * ∏ i : bb.ι, a_loc i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_hi : blockLocal4 (bb.P j) m
          (fun n => ∑ s ∈ T 0 j, if (∏ p ∈ s, p) ∣ n then w 0 j s else 0)
          (fun n => ∑ s ∈ T 1 j, if (∏ p ∈ s, p) ∣ n then w 1 j s else 0)
          (fun n => ∑ s ∈ T 2 j, if (∏ p ∈ s, p) ∣ n then w 2 j s else 0)
          (fun n => ∑ s ∈ T 3 j, if (∏ p ∈ s, p) ∣ n then w 3 j s else 0) ≤ 5 * ej := by
      have heq0 : (fun n => ∑ s ∈ T 0 j, if (∏ p ∈ s, p) ∣ n then w 0 j s else 0) =
          if isSlot1 then U j else tail j := funext fun n => by
        rw [(hslot_j n).1]; cases isSlot1 <;> rfl
      have heq1 : (fun n => ∑ s ∈ T 1 j, if (∏ p ∈ s, p) ∣ n then w 1 j s else 0) =
          if isSlot1 then tail j else U j := funext fun n => by
        rw [(hslot_j n).2.1]; cases isSlot1 <;> rfl
      have heq2 : (fun n => ∑ s ∈ T 2 j, if (∏ p ∈ s, p) ∣ n then w 2 j s else 0) = U j :=
        funext fun n => (hslot_j n).2.2.1
      have heq3 : (fun n => ∑ s ∈ T 3 j, if (∏ p ∈ s, p) ∣ n then w 3 j s else 0) = U j :=
        funext fun n => (hslot_j n).2.2.2
      rw [heq0, heq1, heq2, heq3]
      cases hs : isSlot1 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at htail_le ⊢ <;> exact htail_le
    have her_eq : ∏ i ∈ Finset.univ.erase j, blockLocal4 (bb.P i) m
          (fun n => ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ n then w 0 i s else 0)
          (fun n => ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ n then w 1 i s else 0)
          (fun n => ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ n then w 2 i s else 0)
          (fun n => ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ n then w 3 i s else 0) =
        ∏ i ∈ Finset.univ.erase j, b_loc i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      have heq_a : ∀ a : Fin 4,
          (fun n => ∑ s ∈ T a i, if (∏ p ∈ s, p) ∣ n then w a i s else 0) = U i :=
        fun a => funext fun n => hslot_ne a i hne n
      rw [heq_a 0, heq_a 1, heq_a 2, heq_a 3]
      exact hb_loc_eq i
    rw [her_eq]
    have hmul := mul_le_mul hj_hi h_prod_erase (Finset.prod_nonneg fun i _ => hb_nn i) (by linarith)
    linarith
  have herr_le : (∏ a : Fin 4, ((Fintype.piFinset (T a)).card : ℝ)) ≤ (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
    have hct : (Fintype.piFinset (T (if isSlot1 then 1 else 0))).card ≤ Y * bb.D_lim :=
      piFinset_slot_card_le _ T_u j S_j Y bb.D_lim hT_slot.1 hT_slot.2.1 hjc hpi_u_le
    have hT_ne : ∀ a : Fin 4, a ≠ (if isSlot1 then 1 else 0) → (Fintype.piFinset (T a)).card ≤ bb.D_lim :=
      fun a ha => by rw [hT_slot.2.2 a ha]; exact hpi_u_le
    rw [Fin.prod_univ_four]
    refine prod_fin4_bool_real_le
      (Fintype.piFinset (T 0)).card (Fintype.piFinset (T 1)).card
      (Fintype.piFinset (T 2)).card (Fintype.piFinset (T 3)).card Y bb.D_lim isSlot1 ?_ ?_
      (hT_ne 2 (by cases isSlot1 <;> decide))
      (hT_ne 3 (by cases isSlot1 <;> decide))
    · cases hs : isSlot1
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hs] at hct
        simp only [Bool.false_eq_true, ↓reduceIte] at hct; exact hct
      · simp only [↓reduceIte]; exact hT_ne 0 (by simp [hs])
    · cases hs : isSlot1
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hT_ne 1 (by simp [hs])
      · simp only [↓reduceIte]; rw [hs] at hct
        simp only [↓reduceIte] at hct; exact hct
  have h4_hi := (abs_le.mp h4).2
  have hIm_nn : (0 : ℝ) ≤ (I_m.card : ℝ) / 18 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hstep_loc : ((I_m.card : ℝ) / 18) * (∏ i : bb.ι, blockLocal4 (bb.P i) m
        (fun n => ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ n then w 0 i s else 0)
        (fun n => ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ n then w 1 i s else 0)
        (fun n => ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ n then w 2 i s else 0)
        (fun n => ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ n then w 3 i s else 0)) ≤
      ((I_m.card : ℝ) / 18) * (100 * ej * ∏ i : bb.ι, a_loc i) :=
    mul_le_mul_of_nonneg_left hloc_le hIm_nn
  exact (sub_le_iff_le_add'.mp h4_hi).trans ((add_le_add hstep_loc herr_le).trans_eq (by ring))

private lemma block_tail_slot_boxConv {Y : ℕ} (bb : BlockBrun5 Y)
    (N m c₁ c₂ : ℕ) (hm2N : m ≤ 2 * N) (hm_mod : Nat.ModEq 18 m (c₁ + c₂))
    (isSlot1 : Bool) (j : bb.ι)
    (a_loc b_loc : bb.ι → ℝ)
    (hb_nn : ∀ i, 0 ≤ b_loc i)
    (h_prod_erase : ∏ i ∈ Finset.univ.erase j, b_loc i ≤ 20 * ∏ i : bb.ι, a_loc i)
    (hb_loc_eq : ∀ i : bb.ι,
      blockLocal4 (bb.P i) m
        (upperBlock (bb.P i) (2 * bb.r i))
        (upperBlock (bb.P i) (2 * bb.r i))
        (upperBlock (bb.P i) (2 * bb.r i))
        (upperBlock (bb.P i) (2 * bb.r i)) = b_loc i)
    (htail_le :
      let Uj := upperBlock (bb.P j) (2 * bb.r j)
      let tj := tailBlock (bb.P j) (2 * bb.r j)
      let ej := if (bb.P j).card ≤ 2 * bb.r j then (0 : ℝ) else
        (1 / 2 : ℝ) ^ (2 * bb.r j + 1) / ((2 * bb.r j + 1).factorial : ℝ)
      (if isSlot1 then blockLocal4 (bb.P j) m Uj tj Uj Uj else blockLocal4 (bb.P j) m tj Uj Uj Uj) ≤ 5 * ej)
    (hpi_u_le : (Fintype.piFinset (fun i : bb.ι =>
      (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i))).card ≤ bb.D_lim)
    (hP_card_le : (bb.P j).card ≤ Y) :
    let U := fun i n => upperBlock (bb.P i) (2 * bb.r i) n
    let tail := fun i n => tailBlock (bb.P i) (2 * bb.r i) n
    let I_m := (winI N).filter (fun n => m - n ∈ winI N)
    let ej := if (bb.P j).card ≤ 2 * bb.r j then (0 : ℝ) else
      (1 / 2 : ℝ) ^ (2 * bb.r j + 1) / ((2 * bb.r j + 1).factorial : ℝ)
    let lhsFn : ℕ → ℝ := fun n =>
      if Nat.ModEq 18 n c₁ then
        (∏ i : bb.ι, if ¬isSlot1 ∧ i = j then tail i n else U i n) *
        (∏ i : bb.ι, if isSlot1 ∧ i = j then tail i (n + 2) else U i (n + 2))
      else 0
    let rhsFn : ℕ → ℝ := fun b =>
      if Nat.ModEq 18 b c₂ then (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2)) else 0
    boxConv N lhsFn rhsFn m ≤
      ((I_m.card : ℝ) / 18) * (100 * ej * ∏ i : bb.ι, a_loc i) + (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
  classical
  intro U tail I_m ej lhsFn rhsFn
  let T_u : bb.ι → Finset (Finset ℕ) := fun i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)
  let targetA : Fin 4 := if isSlot1 then 1 else 0
  let S_j : Finset (Finset ℕ) := (bb.P j).powersetCard (2 * bb.r j + 1)
  let T : Fin 4 → bb.ι → Finset (Finset ℕ) := fun a i =>
    if a = targetA ∧ i = j then (bb.P i).powersetCard (2 * bb.r i + 1) else T_u i
  let w : Fin 4 → bb.ι → Finset ℕ → ℝ := fun a i s =>
    if a = targetA ∧ i = j then (1 : ℝ) else (-1 : ℝ) ^ s.card
  have hT : ∀ a i s, s ∈ T a i → s ⊆ bb.P i := fun a i s hs => by
    dsimp only [T] at hs
    split_ifs at hs
    · exact (Finset.mem_powersetCard.mp hs).1
    · exact Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  have hw : ∀ a i s, s ∈ T a i → |w a i s| ≤ 1 := fun a i s _ => by
    dsimp only [w]; split_ifs <;> simp
  have hsum_slot : ∀ (a : Fin 4) (i : bb.ι) (n : ℕ),
      (∑ s ∈ T a i, if (∏ p ∈ s, p) ∣ n then w a i s else 0) =
      if a = targetA ∧ i = j then tail i n else U i n := fun a i n => by
    dsimp only [T, w, tail, U, tailBlock, upperBlock, T_u]
    split_ifs <;> rfl
  have hF0_fn : (fun n => if Nat.ModEq 18 n c₁ then
        (∏ i : bb.ι, ∑ s ∈ T 0 i, if (∏ p ∈ s, p) ∣ n then w 0 i s else 0) *
        (∏ i : bb.ι, ∑ s ∈ T 1 i, if (∏ p ∈ s, p) ∣ n + 2 then w 1 i s else 0) else 0) = lhsFn := by
    ext n; dsimp only [lhsFn]
    split_ifs
    · congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
      · rw [hsum_slot 0 i n]; cases isSlot1 <;> simp [targetA]
      · rw [hsum_slot 1 i (n + 2)]; cases isSlot1 <;> simp [targetA]
    · rfl
  have hF1_fn : (fun b => if Nat.ModEq 18 b c₂ then
        (∏ i : bb.ι, ∑ s ∈ T 2 i, if (∏ p ∈ s, p) ∣ b then w 2 i s else 0) *
        (∏ i : bb.ι, ∑ s ∈ T 3 i, if (∏ p ∈ s, p) ∣ b + 2 then w 3 i s else 0) else 0) = rhsFn := by
    ext b; dsimp only [rhsFn]
    split_ifs
    · congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
      · rw [hsum_slot 2 i b]; cases isSlot1 <;> simp [targetA]
      · rw [hsum_slot 3 i (b + 2)]; cases isSlot1 <;> simp [targetA]
    · rfl
  have hej_nn : 0 ≤ ej := by
    dsimp only [ej]; split_ifs
    · exact le_rfl
    · exact div_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
  have hjc : S_j.card ≤ Y * (T_u j).card := by
    have hc := card_powersetCard_succ_le (bb.P j) (2 * bb.r j)
    have hsub_u : (bb.P j).powersetCard (2 * bb.r j) ⊆ T_u j := fun s hs => by
      rw [Finset.mem_powersetCard] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1, hs.2.le⟩
    exact hc.trans (Nat.mul_le_mul hP_card_le (Finset.card_le_card hsub_u))
  refine block_tail_slot_boxConv_core bb N m c₁ c₂ hm2N hm_mod isSlot1 j a_loc b_loc U tail ej hej_nn
    T_u T w lhsFn rhsFn hT hw hF0_fn hF1_fn
    (fun n => ⟨by rw [hsum_slot 0 j n]; cases isSlot1 <;> simp [targetA],
               by rw [hsum_slot 1 j n]; cases isSlot1 <;> simp [targetA],
               by rw [hsum_slot 2 j n]; cases isSlot1 <;> simp [targetA],
               by rw [hsum_slot 3 j n]; cases isSlot1 <;> simp [targetA]⟩)
    (fun a i hne n => by rw [hsum_slot a i n]; simp [hne])
    hb_nn h_prod_erase hb_loc_eq htail_le hpi_u_le S_j hjc
    ⟨by dsimp only [T, targetA, S_j]; simp,
     fun i hi => by dsimp only [T, targetA]; simp [hi],
     fun a ha => funext fun i => by dsimp only [T, targetA]; simp [ha]⟩

lemma preSieve_cramer_diff_boxConv {N Y : ℕ} (bb : BlockBrun5 Y)
    {c₁ c₂ m : ℕ} (hm2N : m ≤ 2 * N) (hm_pos : 0 < m) (hm_mod : Nat.ModEq 18 m (c₁ + c₂))
    {K : ℝ} (hK : 0 ≤ K) {h : ℕ → ℝ}
    (hh : ∀ b ∈ winI N, 0 ≤ h b ∧
      h b ≤ K * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * cramer5 Y b * cramer5 Y (b + 2)) :
    let ps := bb.toPreSieveSpec
    let diffCram := fun n : ℕ =>
      (if Nat.ModEq 18 n c₁ then (1 : ℝ) else 0) *
        (preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2))
    0 ≤ boxConv N diffCram h m ∧
    boxConv N diffCram h m ≤ K * ((3 / (10 : ℝ) ^ 21) * (N : ℝ) * singSeries5 m +
      2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4) := by
  classical
  intro ps diffCram
  let U : bb.ι → ℕ → ℝ := fun i n => upperBlock (bb.P i) (2 * bb.r i) n
  let tail : bb.ι → ℕ → ℝ := fun i n => tailBlock (bb.P i) (2 * bb.r i) n
  let ind : bb.ι → ℕ → ℝ := fun i n => if ∀ p ∈ bb.P i, ¬ p ∣ n then (1 : ℝ) else 0
  have hpr : ∀ i : bb.ι, ∀ p ∈ bb.P i, Nat.Prime p := fun i p hp => (primes5_prime (bb.block_primes i p hp)).1
  have hU_props : ∀ i n, 0 ≤ U i n - ind i n ∧ U i n - ind i n ≤ tail i n ∧ 0 ≤ U i n := fun i n =>
    let hp := upperBlock_props (bb.P i) (hpr i) (bb.r i) n
    ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hind_nn : ∀ i n, 0 ≤ ind i n := fun i n => by dsimp [ind]; split_ifs <;> norm_num
  have hdiff_nn : ∀ n ∈ winI N, 0 ≤ diffCram n := fun n hn => by
    dsimp only [diffCram]
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
    have hs1 := (preSieve5_sandwich ps hn_pos).2
    have hs2 := (preSieve5_sandwich ps (by omega : 0 < n + 2)).2
    have hc1 := (cramer5_bounds Y n).1
    have hc2 := (cramer5_bounds Y (n + 2)).1
    have hm1 : 0 ≤ preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2) := by
      nlinarith
    split_ifs <;> [exact mul_nonneg (by norm_num) hm1; norm_num]
  constructor
  · unfold boxConv boxConvOn
    refine Finset.sum_nonneg fun n hn => ?_
    split_ifs with hcond
    · exact mul_nonneg (hdiff_nn n hn) (hh (m - n) hcond.2).1
    · norm_num
  have hpt_diff : ∀ n : ℕ,
      preSieve5 ps true n * preSieve5 ps true (n + 2) - cramer5 Y n * cramer5 Y (n + 2) ≤
      (modelNorm5 Y) ^ 2 *
        (∑ j : bb.ι, ((∏ i : bb.ι, if i = j then tail i n else U i n) * ∏ i : bb.ι, U i (n + 2)) +
          ∑ j : bb.ι, ((∏ i : bb.ι, U i n) * ∏ i : bb.ι, if i = j then tail i (n + 2) else U i (n + 2))) := by
    intro n
    rw [bb.preSieve5_true_eq n, bb.preSieve5_true_eq (n + 2), bb.cramer5_eq n, bb.cramer5_eq (n + 2)]
    dsimp only [U, tail, ind]
    set A0 := ∏ i : bb.ι, ind i n
    set B0 := ∏ i : bb.ι, U i n
    set A1 := ∏ i : bb.ι, ind i (n + 2)
    set B1 := ∏ i : bb.ι, U i (n + 2)
    have hA0_nn : 0 ≤ A0 := Finset.prod_nonneg fun i _ => hind_nn i n
    have hB1_nn : 0 ≤ B1 := Finset.prod_nonneg fun i _ => (hU_props i (n + 2)).2.2
    have h0 := prod_sub_prod_le_sum_mul Finset.univ (fun i => ind i n) (fun i => U i n) (fun i => tail i n)
      (fun i _ => ⟨hind_nn i n, by linarith [(hU_props i n).1], (hU_props i n).2.1⟩)
    have h1 := prod_sub_prod_le_sum_mul Finset.univ (fun i => ind i (n + 2)) (fun i => U i (n + 2))
      (fun i => tail i (n + 2))
      (fun i _ => ⟨hind_nn i (n + 2), by linarith [(hU_props i (n + 2)).1], (hU_props i (n + 2)).2.1⟩)
    have hprod_le : B0 * B1 - A0 * A1 ≤
        (∑ j : bb.ι, ((∏ i : bb.ι, if i = j then tail i n else U i n) * B1)) +
        ∑ j : bb.ι, (B0 * ∏ i : bb.ι, if i = j then tail i (n + 2) else U i (n + 2)) := by
      have hid : B0 * B1 - A0 * A1 = (B0 - A0) * B1 + A0 * (B1 - A1) := by ring
      have ha_le : A0 ≤ B0 := by linarith [h0.1]
      have ht1 : (B0 - A0) * B1 ≤ ∑ j : bb.ι, ((∏ i : bb.ι, if i = j then tail i n else U i n) * B1) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right h0.2 hB1_nn
      have ht2 : A0 * (B1 - A1) ≤ ∑ j : bb.ι, (B0 * ∏ i : bb.ι, if i = j then tail i (n + 2) else U i (n + 2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul ha_le h1.2 h1.1 (hA0_nn.trans ha_le)
      linarith
    have heq_m : (modelNorm5 Y * B0) * (modelNorm5 Y * B1) - (modelNorm5 Y * A0) * (modelNorm5 Y * A1) =
        (modelNorm5 Y) ^ 2 * (B0 * B1 - A0 * A1) := by ring
    rw [heq_m]
    exact mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
  have hh_upper : ∀ b : ℕ, b ∈ winI N →
      h b ≤ K * (modelNorm5 Y) ^ 2 *
        ((if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2))) := by
    intro b hb
    have hcr := (hh b hb).2
    rw [bb.cramer5_eq b, bb.cramer5_eq (b + 2)] at hcr
    have hle0 : (∏ i : bb.ι, ind i b) ≤ ∏ i : bb.ι, U i b :=
      prod_le_prod_nonneg Finset.univ _ _ (fun i _ => hind_nn i b) (fun i _ => by linarith [(hU_props i b).1])
    have hle1 : (∏ i : bb.ι, ind i (b + 2)) ≤ ∏ i : bb.ι, U i (b + 2) :=
      prod_le_prod_nonneg Finset.univ _ _ (fun i _ => hind_nn i (b + 2))
        (fun i _ => by linarith [(hU_props i (b + 2)).1])
    have hA0_nn : 0 ≤ ∏ i : bb.ι, ind i b := Finset.prod_nonneg fun i _ => hind_nn i b
    have hA1_nn : 0 ≤ ∏ i : bb.ι, ind i (b + 2) := Finset.prod_nonneg fun i _ => hind_nn i (b + 2)
    have hM : 0 ≤ K * (modelNorm5 Y) ^ 2 * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) := by
      have : 0 ≤ (modelNorm5 Y) ^ 2 := sq_nonneg _
      split_ifs <;> positivity
    calc h b ≤ K * (modelNorm5 Y) ^ 2 * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
            ((∏ i : bb.ι, ind i b) * (∏ i : bb.ι, ind i (b + 2))) := by linarith
      _ ≤ K * (modelNorm5 Y) ^ 2 * (if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) *
            ((∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hle0 hle1 hA1_nn (hA0_nn.trans hle0)) hM
      _ = K * (modelNorm5 Y) ^ 2 *
            ((if Nat.ModEq 18 b c₂ then (1 : ℝ) else 0) * (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2))) := by
          ring
  let g_u := fun b : ℕ => if Nat.ModEq 18 b c₂ then (∏ i : bb.ι, U i b) * (∏ i : bb.ι, U i (b + 2)) else 0
  let F_t0 : bb.ι → ℕ → ℝ := fun j n =>
    if Nat.ModEq 18 n c₁ then (∏ i : bb.ι, if i = j then tail i n else U i n) * (∏ i : bb.ι, U i (n + 2)) else 0
  let F_t1 : bb.ι → ℕ → ℝ := fun j n =>
    if Nat.ModEq 18 n c₁ then (∏ i : bb.ι, U i n) * (∏ i : bb.ι, if i = j then tail i (n + 2) else U i (n + 2)) else 0
  have hconv_le : boxConv N diffCram h m ≤
      K * (modelNorm5 Y) ^ 4 * (∑ j : bb.ι, boxConv N (F_t0 j) g_u m + ∑ j : bb.ι, boxConv N (F_t1 j) g_u m) := by
    have hg_nn : ∀ b, 0 ≤ g_u b := fun b => by
      dsimp only [g_u]
      split_ifs
      · exact mul_nonneg (Finset.prod_nonneg fun i _ => (hU_props i b).2.2)
          (Finset.prod_nonneg fun i _ => (hU_props i (b + 2)).2.2)
      · norm_num
    unfold boxConv boxConvOn
    have hsum_step : ∑ n ∈ winI N, (if n < m ∧ m - n ∈ winI N then diffCram n * h (m - n) else 0) ≤
        ∑ n ∈ winI N, (if n < m ∧ m - n ∈ winI N then
          (K * (modelNorm5 Y) ^ 4) *
            ((∑ j : bb.ι, F_t0 j n + ∑ j : bb.ι, F_t1 j n) * g_u (m - n)) else 0) := by
      refine Finset.sum_le_sum fun n hn => ?_
      split_ifs with hcond
      · have hdn := hdiff_nn n hn
        have hh2 := hh_upper (m - n) hcond.2
        have hg_eq : (if Nat.ModEq 18 (m - n) c₂ then (1 : ℝ) else 0) *
            (∏ i : bb.ι, U i (m - n)) * (∏ i : bb.ι, U i (m - n + 2)) = g_u (m - n) := by
          dsimp only [g_u]; split_ifs <;> ring
        rw [hg_eq] at hh2
        have hstep1 : diffCram n * h (m - n) ≤ diffCram n * (K * (modelNorm5 Y) ^ 2 * g_u (m - n)) :=
          mul_le_mul_of_nonneg_left hh2 hdn
        have hdiff_le : diffCram n ≤ (modelNorm5 Y) ^ 2 * (∑ j : bb.ι, F_t0 j n + ∑ j : bb.ι, F_t1 j n) := by
          dsimp only [diffCram, F_t0, F_t1]
          by_cases hc1 : Nat.ModEq 18 n c₁
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), one_mul]
            have hrw0 : ∑ j : bb.ι, (if Nat.ModEq 18 n c₁ then
                  (∏ i : bb.ι, if i = j then tail i n else U i n) * ∏ i : bb.ι, U i (n + 2) else 0) =
                ∑ j : bb.ι, (∏ i : bb.ι, if i = j then tail i n else U i n) * ∏ i : bb.ι, U i (n + 2) :=
              Finset.sum_congr rfl fun j _ => ite_eq_left_of_eq_true _ _ (eq_true hc1)
            have hrw1 : ∑ j : bb.ι, (if Nat.ModEq 18 n c₁ then
                  (∏ i : bb.ι, U i n) * ∏ i : bb.ι, if i = j then tail i (n + 2) else U i (n + 2) else 0) =
                ∑ j : bb.ι, (∏ i : bb.ι, U i n) * ∏ i : bb.ι, if i = j then tail i (n + 2) else U i (n + 2) :=
              Finset.sum_congr rfl fun j _ => ite_eq_left_of_eq_true _ _ (eq_true hc1)
            rw [hrw0, hrw1]
            exact hpt_diff n
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), zero_mul]
            simp [hc1]
        have hKM_nn : 0 ≤ K * (modelNorm5 Y) ^ 2 * g_u (m - n) :=
          mul_nonneg (mul_nonneg hK (sq_nonneg _)) (hg_nn _)
        calc diffCram n * h (m - n)
            ≤ diffCram n * (K * (modelNorm5 Y) ^ 2 * g_u (m - n)) := hstep1
          _ ≤ ((modelNorm5 Y) ^ 2 * (∑ j : bb.ι, F_t0 j n + ∑ j : bb.ι, F_t1 j n)) *
                (K * (modelNorm5 Y) ^ 2 * g_u (m - n)) :=
              mul_le_mul_of_nonneg_right hdiff_le hKM_nn
          _ = (K * (modelNorm5 Y) ^ 4) * ((∑ j : bb.ι, F_t0 j n + ∑ j : bb.ι, F_t1 j n) * g_u (m - n)) := by
              ring
      · exact le_rfl
    refine hsum_step.trans_eq ?_
    have hfact : ∀ n ∈ winI N,
        (if n < m ∧ m - n ∈ winI N then
          (K * (modelNorm5 Y) ^ 4) * ((∑ j : bb.ι, F_t0 j n + ∑ j : bb.ι, F_t1 j n) * g_u (m - n)) else 0) =
        (K * (modelNorm5 Y) ^ 4) *
          (∑ j : bb.ι, (if n < m ∧ m - n ∈ winI N then F_t0 j n * g_u (m - n) else 0) +
           ∑ j : bb.ι, (if n < m ∧ m - n ∈ winI N then F_t1 j n * g_u (m - n) else 0)) := by
      intro n _
      split_ifs with hc
      · rw [add_mul, Finset.sum_mul, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
      · simp
    rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm,
        Finset.sum_comm (s := winI N)]
  let I_m := (winI N).filter (fun n => m - n ∈ winI N)
  let T_u : bb.ι → Finset (Finset ℕ) := fun i => (bb.P i).powerset.filter (fun s => s.card ≤ 2 * bb.r i)
  let e : bb.ι → ℝ := fun i =>
    if (bb.P i).card ≤ 2 * bb.r i then (0 : ℝ) else
      (1 / 2 : ℝ) ^ (2 * bb.r i + 1) / ((2 * bb.r i + 1).factorial : ℝ)
  let a_loc : bb.ι → ℝ := fun i => blockLocal4 (bb.P i) m (ind i) (ind i) (ind i) (ind i)
  let b_loc : bb.ι → ℝ := fun i => blockLocal4 (bb.P i) m (U i) (U i) (U i) (U i)
  have he_nn : ∀ i : bb.ι, 0 ≤ e i := fun i => by dsimp only [e]; split_ifs <;> positivity
  have ha_ge : ∀ i : bb.ι, (1 / 10 : ℝ) ≤ a_loc i := fun i => by
    dsimp only [a_loc]
    rw [blockLocal4_ind_eq (bb.P i) (fun p hp => ⟨hpr i p hp, (primes5_prime (bb.block_primes i p hp)).2.1⟩) hm_pos]
    exact blockStarFactor_block_ge_tenth (bb.P i)
      (fun p hp => ⟨hpr i p hp, (primes5_prime (bb.block_primes i p hp)).2.1⟩) (bb.block_sum_le i) m
  have hb_exp : ∀ i : bb.ι, 0 ≤ b_loc i ∧ b_loc i ≤ a_loc i * Real.exp (200 * e i) := fun i => by
    have htb := blockLocal4_tail_bounds (bb.P i)
      (fun p hp => ⟨hpr i p hp, (primes5_prime (bb.block_primes i p hp)).2.1⟩) (bb.block_sum_le i) (bb.r i) m
    have hdiff : b_loc i - a_loc i ≤ 20 * e i := htb.2.2.2.2.2
    have hnn : 0 ≤ b_loc i := by linarith [htb.2.2.2.2.1, ha_ge i]
    have ha_i := ha_ge i
    have he_i := he_nn i
    have hb_le : b_loc i ≤ a_loc i * (1 + 200 * e i) := by nlinarith
    have h1px : 1 + 200 * e i ≤ Real.exp (200 * e i) := by simpa [add_comm] using Real.add_one_le_exp (200 * e i)
    exact ⟨hnn, hb_le.trans (mul_le_mul_of_nonneg_left h1px (by linarith))⟩
  have hexp_all : Real.exp (200 * ∑ i : bb.ι, e i) ≤ 2 := by
    have hsum_e : 200 * ∑ i : bb.ι, e i ≤ 1 / 10 := by
      have := bb.tail_err_le
      linarith
    have h1 : Real.exp (200 * ∑ i : bb.ι, e i) ≤ Real.exp (1 / 10 : ℝ) := Real.exp_le_exp.mpr hsum_e
    have h2 : Real.exp (1 / 10 : ℝ) ≤ (1 - (1 / 10 : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp (1 / 10 : ℝ)), ← Real.exp_neg]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))])
    norm_num at h2
    linarith
  have hprod_a_le : (modelNorm5 Y) ^ 4 * (∏ i : bb.ι, a_loc i) ≤ singSeries5 m := by
    have ha_eq : ∏ i : bb.ι, a_loc i = ∏ p ∈ primes5 Y, blockStarFactor m p := by
      have heq_i : ∀ i : bb.ι, a_loc i = ∏ p ∈ bb.P i, blockStarFactor m p := fun i =>
        blockLocal4_ind_eq (bb.P i) (fun p hp => ⟨hpr i p hp, (primes5_prime (bb.block_primes i p hp)).2.1⟩) hm_pos
      rw [Finset.prod_congr rfl fun i _ => heq_i i]
      have hbi : primes5 Y = Finset.univ.biUnion bb.P := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun hp => bb.cover p hp, fun ⟨i, hpi⟩ => bb.block_primes i p hpi⟩
      rw [hbi, Finset.prod_biUnion (fun i _ j _ hij => bb.pairwise_disjoint hij)]
    have hmn_eq : (modelNorm5 Y) ^ 4 = ∏ p ∈ primes5 Y, ((1 - 1 / (p : ℝ))⁻¹) ^ 4 := by
      unfold modelNorm5
      rw [inv_pow, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => by simp only [one_div, inv_pow]
    rw [ha_eq, hmn_eq, ← Finset.prod_mul_distrib]
    have hfac_le : ∀ p ∈ primes5 Y,
        ((1 - 1 / (p : ℝ))⁻¹) ^ 4 * blockStarFactor m p ≤
          if p ∈ corrPrimes5 m then
            if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4)
          else 1 := fun p hp => by
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (primes5_prime hp).2.1
      have h1mx_pos : 0 < 1 - (1 : ℝ) / p := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      have h4_le : 1 - 4 / (p : ℝ) ≤ (1 - (1 : ℝ) / p) ^ 4 := by
        have hid : (1 - (1 : ℝ) / p) ^ 4 - (1 - 4 / (p : ℝ)) =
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
    calc ∏ p ∈ primes5 Y, (((1 - 1 / (p : ℝ))⁻¹) ^ 4 * blockStarFactor m p)
        ≤ ∏ p ∈ primes5 Y, (if p ∈ corrPrimes5 m then
            if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4) else 1) :=
          prod_le_prod_nonneg (primes5 Y) _ _ (fun p hp => mul_nonneg (by
            have hsq : ((1 - 1 / (p : ℝ))⁻¹) ^ 4 = (((1 - 1 / (p : ℝ))⁻¹) ^ 2) ^ 2 := by ring
            rw [hsq]; exact sq_nonneg _)
            (blockStarFactor_pos (primes5_prime hp).2.1).le) hfac_le
      _ = ∏ p ∈ primes5 Y ∩ corrPrimes5 m,
            if p ∣ m + 2 then ((p : ℝ) - 2) / ((p : ℝ) - 4) else ((p : ℝ) - 3) / ((p : ℝ) - 4) := by
          rw [Finset.prod_ite_mem]
      _ ≤ singSeries5 m := by
          unfold singSeries5
          refine prod_le_prod_of_subset_ge_one _ _ Finset.inter_subset_right _ fun p hp => ?_
          have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
          have hden : (0 : ℝ) < (p : ℝ) - 4 := by linarith
          split_ifs
          · exact (one_le_div hden).mpr (by linarith)
          · exact (one_le_div hden).mpr (by linarith)
  have hpi_u_le : (Fintype.piFinset T_u).card ≤ bb.D_lim := bb.piFinset_card_le_D_lim
  have hP_card_le : ∀ j : bb.ι, (bb.P j).card ≤ Y := fun j => by
    have hsub : bb.P j ⊆ Finset.Icc 1 Y := fun p hp => by
      have hp5 := primes5_prime (bb.block_primes j p hp)
      exact Finset.mem_Icc.mpr ⟨by omega, hp5.2.2⟩
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
  have h_prod_erase : ∀ j : bb.ι, ∏ i ∈ Finset.univ.erase j, b_loc i ≤ 20 * ∏ i : bb.ι, a_loc i := fun j => by
    have hle1 : ∏ i ∈ Finset.univ.erase j, b_loc i ≤
        ∏ i ∈ Finset.univ.erase j, (a_loc i * Real.exp (200 * e i)) :=
      prod_le_prod_nonneg _ _ _ (fun i _ => (hb_exp i).1) (fun i _ => (hb_exp i).2)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at hle1
    have hsum_le : ∑ i ∈ Finset.univ.erase j, e i ≤ ∑ i : bb.ι, e i :=
      Finset.sum_le_univ_sum_of_nonneg he_nn
    have hexp_j : Real.exp (200 * ∑ i ∈ Finset.univ.erase j, e i) ≤ 2 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (by norm_num))).trans hexp_all
    have ha_er : ∏ i ∈ Finset.univ.erase j, a_loc i ≤ 10 * ∏ i : bb.ι, a_loc i := by
      have hprod_eq := Finset.mul_prod_erase (Finset.univ : Finset bb.ι) a_loc (Finset.mem_univ j)
      have ha_pos : (1 / 10 : ℝ) ≤ a_loc j := ha_ge j
      have hnn_er : 0 ≤ ∏ i ∈ Finset.univ.erase j, a_loc i :=
        Finset.prod_nonneg fun i _ => (by linarith [ha_ge i])
      nlinarith
    have h1 := hle1.trans (mul_le_mul ha_er hexp_j (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => by linarith [ha_ge i])))
    linarith
  have hterm_le : ∀ (isSlot1 : Bool) (j : bb.ι),
      boxConv N (if isSlot1 then F_t1 j else F_t0 j) g_u m ≤
        ((I_m.card : ℝ) / 18) * (100 * e j * ∏ i : bb.ι, a_loc i) + (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
    intro isSlot1 j
    have htb := blockLocal4_tail_bounds (bb.P j)
      (fun p hp => ⟨hpr j p hp, (primes5_prime (bb.block_primes j p hp)).2.1⟩) (bb.block_sum_le j) (bb.r j) m
    have hsub := block_tail_slot_boxConv bb N m c₁ c₂ hm2N hm_mod isSlot1 j a_loc b_loc
      (fun i => (hb_exp i).1) (h_prod_erase j) (fun _ => rfl)
      (by cases isSlot1 <;> [exact htb.2.1; exact htb.2.2.2.1])
      hpi_u_le (hP_card_le j)
    cases isSlot1
    · refine le_trans (le_of_eq (congrArg (fun f => boxConv N f g_u m) (funext fun n => ?_))) hsub
      dsimp only [F_t0]
      by_cases hc1 : Nat.ModEq 18 n c₁ <;> simp [hc1, U, tail]
    · refine le_trans (le_of_eq (congrArg (fun f => boxConv N f g_u m) (funext fun n => ?_))) hsub
      dsimp only [F_t1]
      by_cases hc1 : Nat.ModEq 18 n c₁ <;> simp [hc1, U, tail]
  have hIm_card : (I_m.card : ℝ) ≤ 2 * (N : ℝ) := by
    have hsub : I_m ⊆ Finset.Ioc 0 (2 * N) := fun n hn => by
      have hwin := (Finset.mem_filter.mp hn).1
      have hw := Finset.mem_Ioc.mp hwin
      exact Finset.mem_Ioc.mpr ⟨by omega, hw.2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])
  have hsum_01 : ∑ j : bb.ι, boxConv N (F_t0 j) g_u m + ∑ j : bb.ι, boxConv N (F_t1 j) g_u m ≤
      ((I_m.card : ℝ) / 18) * (200 / (10 : ℝ) ^ 22 * ∏ i : bb.ι, a_loc i) +
        2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (bb.D_lim : ℝ) ^ 4 := by
    have h0 := Finset.sum_le_sum (s := (Finset.univ : Finset bb.ι)) fun j _ => hterm_le false j
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset bb.ι)) fun j _ => hterm_le true j
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h0 h1
    have hsum_e : ∑ j : bb.ι, e j ≤ 1 / (10 : ℝ) ^ 22 := bb.tail_err_le
    have ha_prod_nn : 0 ≤ ∏ i : bb.ι, a_loc i := Finset.prod_nonneg fun i _ => (by linarith [ha_ge i])
    have hIm_nn : 0 ≤ (I_m.card : ℝ) / 18 := by positivity
    nlinarith [mul_nonneg hIm_nn ha_prod_nn]
  have hfinal_inner : (modelNorm5 Y) ^ 4 *
        (∑ j : bb.ι, boxConv N (F_t0 j) g_u m + ∑ j : bb.ι, boxConv N (F_t1 j) g_u m) ≤
      (3 / (10 : ℝ) ^ 21) * (N : ℝ) * singSeries5 m +
        2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_01 (by positivity : 0 ≤ (modelNorm5 Y) ^ 4)
    have hs_nn : 0 ≤ singSeries5 m := zero_le_one.trans (singSeries5_ge_one m)
    have hN_nn : 0 ≤ (N : ℝ) := by positivity
    have hmain_part : (modelNorm5 Y) ^ 4 * (((I_m.card : ℝ) / 18) * (200 / (10 : ℝ) ^ 22 * ∏ i : bb.ι, a_loc i)) ≤
        (3 / (10 : ℝ) ^ 21) * (N : ℝ) * singSeries5 m := by
      calc (modelNorm5 Y) ^ 4 * (((I_m.card : ℝ) / 18) * (200 / (10 : ℝ) ^ 22 * ∏ i : bb.ι, a_loc i))
          = ((I_m.card : ℝ) / 18) * (200 / (10 : ℝ) ^ 22) * ((modelNorm5 Y) ^ 4 * ∏ i : bb.ι, a_loc i) := by ring
        _ ≤ ((2 * (N : ℝ)) / 18) * (200 / (10 : ℝ) ^ 22) * singSeries5 m := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hIm_card (by norm_num))
              (by norm_num)) hprod_a_le (mul_nonneg (by positivity)
                (Finset.prod_nonneg fun i _ => by linarith [ha_ge i])) (by positivity)
        _ ≤ (3 / (10 : ℝ) ^ 21) * (N : ℝ) * singSeries5 m := by
            have hc : (2 : ℝ) / 18 * (200 / (10 : ℝ) ^ 22) ≤ 3 / (10 : ℝ) ^ 21 := by norm_num
            nlinarith [mul_nonneg hN_nn hs_nn]
    linarith [show (modelNorm5 Y) ^ 4 * (2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (bb.D_lim : ℝ) ^ 4) =
      2 * (Fintype.card bb.ι : ℝ) * (Y : ℝ) * (modelNorm5 Y) ^ 4 * (bb.D_lim : ℝ) ^ 4 by ring]
  exact hconv_le.trans (by
    calc K * (modelNorm5 Y) ^ 4 * _
        = K * ((modelNorm5 Y) ^ 4 * _) := by ring
      _ ≤ K * _ := mul_le_mul_of_nonneg_left hfinal_inner hK)

end CompactCramer
