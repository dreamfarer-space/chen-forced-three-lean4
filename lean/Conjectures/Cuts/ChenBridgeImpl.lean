import Conjectures.Cuts.Task73ba2e7b574_base
import Conjectures.Cuts.DraftChenStep4

noncomputable section

namespace ChenBridgeImpl

open scoped BigOperators Classical ArithmeticFunction
open Finset Filter
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open CompactCramer (R18 sOf Y_mid log_le_rpow_ev mem_primeFactors_prodPrimesIco)
open CompactCramer.ChenBridge (IsMajorArc L_cut prodPrimesIco prodPrimesIco_ne_zero
  brunUpper brunWeights brunLowerWeights chen10_P1 chen10_D chen10_Db chen10_wM3 chen10_z
  chen10_S2_tail_a chen10_S2_tail_b chen10_e3_K chen10_e3_a chen10_e3_b chen10_e3_V)
open Task73ba2e7b574_base_proof (ev_rpow_ge_const divisor_card_le_rpow brunWeights_abs_le_one)
open Task73ba2e7b574_base_proof.Section3MinorArcs (chen10_Kmax chen10_root P_minor P_cut_chen
  Q_width Q_arc rosserSieveVal minor_arc_dirichlet chen10_params_eventually rosser_bridge_field
  minor_arc_bilinear_mod18_caseA minor_arc_bilinear_mod18_caseA_minusTwo minor_arc_sieved_prime_sum
  brun_upper_Bset_gen_field brun_lower_Bset_gen_field brun_upper_Bset_field brun_lower_Bset_field
  grh_progression_bound)
open MathlibNt.SieveTheory.LinearSieve (upperRosserWeight UpperRosserAdmissible
  UpperRosserAdmissibleSet upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt)
open ErdosStraus.BrunHooley (choices selectedProduct)
open OAI.Problem337.RationalPhaseSpacing (truncatedInv intDistance truncatedInv_nonneg
  intDistance_nonneg truncatedInv_mono_cap)
open OAI.Problem337.Vaughan (weightedSum shortPart longPart typeICoefficient typeIICoefficient
  weighted_identity first_typeI_bound second_typeI_bound weightedSum_mul
  typeIICoefficient_eq_zero abs_typeIICoefficient_le_divisors_card)

private abbrev brunRosserWt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (P₁ wM3 D_ros p : ℕ) : ℝ :=
  brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
    ∑ d ∈ (prodPrimesIco P₁ wM3).divisors,
      if d ∣ p then upperRosserWeight (prodPrimesIco P₁ wM3) D_ros d else 0

private lemma capacity_iff {α : Type*} (w : α → ℕ) (D v : ℕ) (l : List α) :
    CompactCramer.ChenBridge.capacity w D v l ↔
      Task73ba2e7b574_base_proof.Section3MinorArcs.capacity w D v l := by
  induction l generalizing v with
  | nil => simp [CompactCramer.ChenBridge.capacity, Task73ba2e7b574_base_proof.Section3MinorArcs.capacity]
  | cons p ps ih =>
    simp only [CompactCramer.ChenBridge.capacity, Task73ba2e7b574_base_proof.Section3MinorArcs.capacity, ih]

private lemma totientSieve_sieveProduct_eq (lo hi : ℕ) (hlo : 5 ≤ lo) :
    AnalyticNumberTheory.Sieve.sieveProductPrimeFactors (CompactCramer.ChenBridge.totientSieve lo hi hlo) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors (Task73ba2e7b574_base_proof.totientSieve lo hi hlo) := by
  unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors; exact prod_congr rfl fun _ _ => rfl

private lemma totientSieve_mainSum_eq (lo hi : ℕ) (hlo : 5 ≤ lo) (w : ℕ → ℝ) :
    BoundingSieve.mainSum (s := CompactCramer.ChenBridge.totientSieve lo hi hlo) w =
      BoundingSieve.mainSum (s := Task73ba2e7b574_base_proof.totientSieve lo hi hlo) w := by
  unfold BoundingSieve.mainSum; exact sum_congr rfl fun _ _ => rfl

private lemma brun_upper_Bset_gen_impl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (P₁ D_b : ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p)
    (hDisj : Pairwise (fun j k => Disjoint (P j) (P k)))
    (hchoices : ∀ f ∈ choices P (fun j => 2 * r j + 1), selectedProduct f ≤ D_b)
    {q : ℕ} (hq : 0 < q) :
    brunUpper P (fun p => if p ∣ q then 1 else 0) r =
      ∑ d ∈ (Icc 1 D_b).filter (fun d => d ∣ prodPrimesIco 5 P₁),
        if d ∣ q then brunWeights P (fun j => 2 * r j) d else 0 := by
  by_cases hP1 : 5 ≤ P₁
  · exact brun_upper_Bset_gen_field P r P₁ D_b hP1 hprime hDisj hchoices hq
  · have hprod : prodPrimesIco 5 P₁ = prodPrimesIco 5 5 := by
      simp [prodPrimesIco, Ico_eq_empty (by omega : ¬ 5 < P₁)]
    rw [hprod]
    exact brun_upper_Bset_gen_field P r 5 D_b le_rfl (fun j p hp => by have := hprime j p hp; omega) hDisj hchoices hq

private lemma brun_lower_Bset_gen_impl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (r : ι → ℕ) (P₁ D_b : ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p)
    (hDisj : Pairwise (fun j k => Disjoint (P j) (P k)))
    (hchoices : ∀ f ∈ choices P (fun j => 2 * r j + 1), selectedProduct f ≤ D_b)
    {q : ℕ} (hq : 0 < q) :
    FareyBrun.lower P (fun p => if p ∣ q then 1 else 0) r =
      ∑ d ∈ (Icc 1 D_b).filter (fun d => d ∣ prodPrimesIco 5 P₁),
        if d ∣ q then brunLowerWeights P r d else 0 := by
  by_cases hP1 : 5 ≤ P₁
  · exact brun_lower_Bset_gen_field P r P₁ D_b hP1 hprime hDisj hchoices hq
  · have hprod : prodPrimesIco 5 P₁ = prodPrimesIco 5 5 := by
      simp [prodPrimesIco, Ico_eq_empty (by omega : ¬ 5 < P₁)]
    rw [hprod]
    exact brun_lower_Bset_gen_field P r 5 D_b le_rfl (fun j p hp => by have := hprime j p hp; omega) hDisj hchoices hq

private lemma card_sieve_bound_gen (P₁ D : ℕ) (s : Finset ℕ) (hP1 : 2 ≤ P₁)
    (hDP : D ≤ P₁ ^ chen10_Kmax) (hs : ∀ p ∈ s, P₁ ≤ p) (hprod : s.prod id < D) :
    s.card ≤ chen10_Kmax := by
  have h1 : P₁ ^ s.card ≤ s.prod id :=
    (by simp : P₁ ^ s.card = ∏ _p ∈ s, P₁).le.trans (prod_le_prod' hs)
  by_contra hgt; push Not at hgt
  have := Nat.pow_le_pow_right (by omega : 1 ≤ P₁) hgt.le
  omega

private lemma rpow_ev_ge_impl (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, C ≤ (2 * (X : ℝ)) ^ δ := by
  filter_upwards [ev_rpow_ge_const hδ C, eventually_ge_atTop 1] with X hX _
  exact hX.trans (Real.rpow_le_rpow (by positivity) (by linarith only [show (0 : ℝ) ≤ (X : ℝ) by positivity]) hδ.le)

private lemma log_pow_le_rpow_ev (C : ℝ) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, C * (Real.log (2 * (X : ℝ)) + 1) ^ k ≤ (2 * (X : ℝ)) ^ δ :=
  log_le_rpow_ev C k δ hδ

private lemma two_rpow_le_two {e : ℝ} (he : e ≤ 1) : (2 : ℝ) ^ e ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) he).trans_eq (Real.rpow_one 2)

private lemma two_X_rpow_le_X_rpow {X : ℕ} {a b : ℝ} (hX : 2 ≤ X) (ha : 0 ≤ a) (hab : 2 * a ≤ b) :
    (2 * (X : ℝ)) ^ a ≤ (X : ℝ) ^ b := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h2le : 2 * (X : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith only [this]
  calc (2 * (X : ℝ)) ^ a ≤ ((X : ℝ) ^ (2 : ℝ)) ^ a := Real.rpow_le_rpow (by positivity) h2le ha
    _ = (X : ℝ) ^ (2 * a) := by rw [← Real.rpow_mul (by positivity)]
    _ ≤ (X : ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hX1 hab

private lemma nat_log2_add_one_le {X : ℕ} (hX : 1 ≤ X) :
    (Nat.log 2 (2 * X) : ℝ) + 1 ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 (2 * X) ≤ 2 * (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * X ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  nlinarith only [hlog, hlog2, show (0 : ℝ) ≤ (Nat.log 2 (2 * X) : ℝ) by positivity]

private lemma P_minor_pow4_le {X : ℕ} (hX : 1 ≤ X) :
    P_minor X ^ 4 ≤ 2 * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ) := by
  have h2X : (0 : ℝ) ≤ 2 * (X : ℝ) := by positivity
  have h4X : ((4 * X : ℕ) : ℝ) = 2 * (2 * (X : ℝ)) := by push_cast; ring
  unfold P_minor
  rw [h4X, Real.mul_rpow (by norm_num) h2X, mul_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 * (X : ℝ)) ^ _), ← Real.rpow_mul h2X]
  norm_num
  have h2r : (2 : ℝ) ^ (7 / 12500 : ℝ) ≤ 2 := two_rpow_le_two (by norm_num)
  rw [show (7 / 12500 : ℝ) = 56 / 100000 by norm_num] at h2r ⊢
  exact mul_le_mul_of_nonneg_right h2r (by positivity)

private lemma primeFactors_prod_id {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q) :
    (s.prod id).primeFactors = s := by
  ext q; rw [Nat.mem_primeFactors]
  have hpos : 0 < s.prod id := prod_pos fun r hr => (hs r hr).pos
  refine ⟨fun ⟨hq, hqd, _⟩ => ?_, fun hq => ⟨hs q hq, dvd_prod_of_mem id hq, hpos.ne'⟩⟩
  obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hqd
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hs r hr)).mp hqr]

private lemma dyadic_Ioc_eq {A_lo A_hi : ℕ} (hA1 : 1 ≤ A_lo) :
    Ioc A_lo A_hi = (Icc (Nat.log 2 A_lo) (Nat.log 2 A_hi)).biUnion
      (fun j => Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j))) := by
  ext m; simp only [mem_Ioc, mem_biUnion, mem_Icc, max_lt_iff, le_min_iff]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨Nat.log 2 (m - 1), ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩,
      ⟨h1, ?_⟩, h2, ?_⟩
    · have := Nat.pow_log_le_self 2 (by omega : m - 1 ≠ 0); omega
    · have := Nat.lt_pow_succ_log_self Nat.one_lt_two (m - 1); rw [pow_succ'] at this; omega
  · rintro ⟨_, _, ⟨h1, _⟩, h2, _⟩; exact ⟨h1, h2⟩

private lemma dyadic_Ioc_disjoint (A_lo A_hi : ℕ) :
    ((Icc (Nat.log 2 A_lo) (Nat.log 2 A_hi) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j))) := by
  intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro m hm1 hm2
  rw [mem_Ioc, max_lt_iff, le_min_iff] at hm1 hm2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := (pow_succ' 2 j₁).symm.le.trans (Nat.pow_le_pow_right (by decide) hlt)
    omega
  · have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := (pow_succ' 2 j₂).symm.le.trans (Nat.pow_le_pow_right (by decide) hlt)
    omega

private lemma norm_sum_Ioc_dyadic_le {X A_lo A_hi B_lo B_hi : ℕ} (hX : 1 ≤ X)
    (hA1 : 1 ≤ A_lo) (hA2X : A_hi ≤ 2 * X) (hB1 : 1 ≤ B_lo) (hB2X : B_hi ≤ 2 * X)
    (F : ℕ → ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hzero : ∀ m n, 2 * X < m * n → F m n = 0)
    (hbox : ∀ j k, max A_lo (2 ^ j) < min A_hi (2 * 2 ^ j) →
      max B_lo (2 ^ k) < min B_hi (2 * 2 ^ k) → 2 ^ j * 2 ^ k ≤ 2 * X →
      ‖∑ m ∈ Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
        ∑ n ∈ Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)), F m n‖ ≤ M) :
    ‖∑ m ∈ Ioc A_lo A_hi, ∑ n ∈ Ioc B_lo B_hi, F m n‖ ≤
      4 * (Real.log (2 * (X : ℝ)) + 1) ^ 2 * M := by
  let JA := Icc (Nat.log 2 A_lo) (Nat.log 2 A_hi)
  let JB := Icc (Nat.log 2 B_lo) (Nat.log 2 B_hi)
  have hbox_eq : (∑ m ∈ Ioc A_lo A_hi, ∑ n ∈ Ioc B_lo B_hi, F m n) =
      ∑ j ∈ JA, ∑ k ∈ JB, ∑ m ∈ Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
        ∑ n ∈ Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)), F m n := by
    rw [dyadic_Ioc_eq hA1, sum_biUnion (dyadic_Ioc_disjoint A_lo A_hi)]
    refine sum_congr rfl fun j _ => ?_
    have hswap : ∀ m, (∑ n ∈ Ioc B_lo B_hi, F m n) =
        ∑ k ∈ JB, ∑ n ∈ Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)), F m n := fun m => by
      rw [dyadic_Ioc_eq hB1, sum_biUnion (dyadic_Ioc_disjoint B_lo B_hi)]
    rw [sum_congr rfl fun m _ => hswap m, sum_comm]
  rw [hbox_eq]
  have hjk : ∀ j ∈ JA, ∀ k ∈ JB,
      ‖∑ m ∈ Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
        ∑ n ∈ Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)), F m n‖ ≤ M := by
    intro j _ k _
    by_cases hne_m : max A_lo (2 ^ j) < min A_hi (2 * 2 ^ j)
    · by_cases hne_n : max B_lo (2 ^ k) < min B_hi (2 * 2 ^ k)
      · by_cases hp : 2 ^ j * 2 ^ k ≤ 2 * X
        · exact hbox j k hne_m hne_n hp
        · have hz : (∑ m ∈ Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
              ∑ n ∈ Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)), F m n) = 0 :=
            sum_eq_zero fun m hm => sum_eq_zero fun n hn => hzero m n <|
              lt_of_lt_of_le (Nat.not_le.mp hp) (Nat.mul_le_mul
                (lt_of_le_of_lt (le_max_right _ _) (mem_Ioc.mp hm).1).le
                (lt_of_le_of_lt (le_max_right _ _) (mem_Ioc.mp hn).1).le)
          rw [hz, norm_zero]; exact hM
      · rw [Ioc_eq_empty hne_n]; simp [hM]
    · rw [Ioc_eq_empty hne_m]; simp [hM]
  have hcard : ∀ lo hi, hi ≤ 2 * X →
      ((Icc (Nat.log 2 lo) (Nat.log 2 hi)).card : ℝ) ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
    intro lo hi hhi
    have h1 : (Icc (Nat.log 2 lo) (Nat.log 2 hi)).card ≤ Nat.log 2 (2 * X) + 1 := by
      rw [Nat.card_Icc]; have := Nat.log_mono_right (b := 2) hhi; omega
    exact (by exact_mod_cast h1 : _ ≤ (Nat.log 2 (2 * X) : ℝ) + 1).trans (nat_log2_add_one_le hX)
  have hJA := hcard A_lo A_hi hA2X
  have hJB := hcard B_lo B_hi hB2X
  have hlog_nn : 0 ≤ Real.log (2 * (X : ℝ)) + 1 := by
    linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * X))]
  calc _ ≤ ∑ j ∈ JA, ∑ k ∈ JB, ‖∑ m ∈ Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
            ∑ n ∈ Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)), F m n‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ _j ∈ JA, ∑ _k ∈ JB, M := sum_le_sum fun j hj => sum_le_sum fun k hk => hjk j hj k hk
    _ = (JA.card : ℝ) * (JB.card : ℝ) * M := by simp [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (2 * (Real.log (2 * (X : ℝ)) + 1)) * (2 * (Real.log (2 * (X : ℝ)) + 1)) * M := by gcongr
    _ = 4 * (Real.log (2 * (X : ℝ)) + 1) ^ 2 * M := by ring

private lemma min_dyadic_box_le_sqrt {X A_hi B_hi j k : ℕ} (hprod : 2 ^ j * 2 ^ k ≤ 2 * X) :
    min ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ) ≤
      2 * Real.sqrt (2 * (X : ℝ)) := by
  have hle_j : ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
  have hle_k : ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
  have hmin_jk : min ((2 ^ j : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
    have hp : ((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hprod
    rw [Real.le_sqrt (by positivity) (by positivity)]
    by_cases hjk : ((2 ^ j : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
    · rw [min_eq_left hjk]; nlinarith only [hp, hjk, show (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) by positivity]
    · rw [min_eq_right (le_of_not_ge hjk)]; nlinarith only [hp, hjk, show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) by positivity]
  calc _ ≤ min (2 * ((2 ^ j : ℕ) : ℝ)) (2 * ((2 ^ k : ℕ) : ℝ)) := min_le_min hle_j hle_k
    _ = 2 * min ((2 ^ j : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ) := (mul_min_of_nonneg _ _ (by norm_num)).symm
    _ ≤ 2 * Real.sqrt (2 * (X : ℝ)) := by gcongr

set_option maxHeartbeats 1600000 in
private lemma minor_arc_bilinear_primeShift_16 :
    ∀ᶠ X : ℕ in atTop,
      ∀ (P₁ D_ros D_b wM3 : ℕ)
        (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
        5 ≤ P₁ →
        (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (P₁ : ℝ) →
        P₁ ≤ wM3 →
        wM3 ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_wM3 (2 * X) →
        0 < D_ros →
        D_ros ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_D (2 * X) →
        D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) →
        (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
        Pairwise (fun j k => Disjoint (P j) (P k)) →
        (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
          ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
        ∀ (L_low U_hi A_lo A_hi B_lo B_hi c : ℕ) (α : ℝ) (a b : ℕ → ℝ),
          ¬ Task73ba2e7b574_base_proof.Section3MinorArcs.IsMajorArc X α →
          c ∈ CompactCramer.R18 →
          Task73ba2e7b574_base_proof.Section3MinorArcs.L_cut X ≤ L_low →
          L_low ≤ U_hi → U_hi ≤ 2 * X →
          1 ≤ A_lo → A_lo ≤ A_hi → A_hi ≤ 2 * X →
          1 ≤ B_lo → B_lo ≤ B_hi → B_hi ≤ 2 * X →
          32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤ (A_lo : ℝ) / 2 →
          32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤ (B_lo : ℝ) / 2 →
          (∀ m ∈ Finset.Ioc A_lo A_hi, |a m| ≤ 1) →
          (∀ n ∈ Finset.Ioc B_lo B_hi, |b n| ≤ 1) →
          ‖∑ p ∈ Finset.Ioc L_low U_hi,
              if Nat.ModEq 18 p c then
                (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
                  if m * n = p + 2 then
                    (a m : ℂ) * (b n : ℂ) *
                      ((CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                        ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
                          if d ∣ p then
                            MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                              (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
                          else 0 : ℝ) : ℂ)
                  else 0) * Ex (α * (p : ℝ))
              else 0‖ ≤
            (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
  have hmod18 := Task73ba2e7b574_base_proof.Section3MinorArcs.minor_arc_bilinear_mod18_caseA_minusTwo
    Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax
  obtain ⟨C_τ, hC_τ, hτ_all⟩ := Task73ba2e7b574_base_proof.divisor_card_le_rpow (1 / 1000000 : ℝ) (by norm_num)
  have hpoly := log_pow_le_rpow_ev (3000 : ℝ) 2 (1 / 1000000 : ℝ) (by norm_num)
  have hdim1_ev := rpow_ev_ge_impl (2048 : ℝ) (by norm_num : (0 : ℝ) < 3 / 1000)
  have hdim2_ev := rpow_ev_ge_impl (256 : ℝ) (by norm_num : (0 : ℝ) < 2 / 10000)
  have hDb_pos_ev := rpow_ev_ge_impl (2 : ℝ) (by norm_num : (0 : ℝ) < 16 / 10000)
  have hCτ_ev := rpow_ev_ge_impl (16 * C_τ + 16) (by norm_num : (0 : ℝ) < 1 / 1000000)
  have hLcut_ev := rpow_ev_ge_impl (20 : ℝ) (by norm_num : (0 : ℝ) < 99 / 100)
  filter_upwards [hmod18, hpoly, hdim1_ev, hdim2_ev, hDb_pos_ev, hCτ_ev, hLcut_ev,
      eventually_ge_atTop (1000 : ℕ)] with
      X hmod18_X hpolyX hdim1X hdim2X hDb_posX hCτX hLcutX hX1000
  intro P₁ D_ros D_b wM3 ι instF instD P r hP1_5 hP1_lb hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
    hP_elem hDisj hchoices L_low U_hi A_lo A_hi B_lo B_hi c α a b
    hmin hcR18 hLcut hLU hU2X hA1 hA_le hA2X hB1 hB_le hB2X hPmA hPmB ha hb
  have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
  have h2X1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have h2X_cast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; rfl
  have h4X_cast : ((4 * X : ℕ) : ℝ) = 2 * (2 * (X : ℝ)) := by push_cast; ring
  have hDb_le : (D_b : ℝ) ≤ (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by
    rw [hDb_eq]; exact Nat.floor_le (by positivity)
  have hDb_pos : 0 < D_b := by
    rw [hDb_eq]; exact Nat.floor_pos.mpr (by linarith)
  have hDros_le : (D_ros : ℝ) ≤ (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) := by
    have h1 : (D_ros : ℝ) ≤ (Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_D (2 * X) : ℝ) := by
      exact_mod_cast hDros_ub
    have h2 : (Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_D (2 * X) : ℝ) ≤
        ((2 * X : ℕ) : ℝ) ^ (496 / 1000 : ℝ) := Nat.floor_le (by positivity)
    rw [h2X_cast] at h2; exact h1.trans h2
  have hP_minor_le : Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ≤
      2 * (2 * (X : ℝ)) ^ (14 / 100000 : ℝ) := by
    unfold Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor
    rw [h4X_cast, Real.mul_rpow (by norm_num) (by positivity)]
    have h2r : (2 : ℝ) ^ (14 / 100000 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (14 / 100000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2r (by positivity)
  have hP_minor_nn : 0 ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X := by
    unfold Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor; positivity
  have hPm4_le : Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4 ≤
      2 * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ) := by
    unfold Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor
    rw [h4X_cast, Real.mul_rpow (by norm_num) (by positivity), mul_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 * (X : ℝ)) ^ _), ← Real.rpow_mul h2X_pos.le]
    norm_num
    have h2r : (2 : ℝ) ^ (7 / 12500 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (7 / 12500 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    have hrw : (7 / 12500 : ℝ) = 56 / 100000 := by norm_num
    rw [hrw] at h2r ⊢
    exact mul_le_mul_of_nonneg_right h2r (by positivity)
  have hdim1 : 512 * (D_ros : ℝ) ^ 2 * (D_b : ℝ) ^ 2 *
      (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 2 ≤ 2 * (X : ℝ) := by
    have hPm8 : (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 2 ≤
        4 * (2 * (X : ℝ)) ^ (112 / 100000 : ℝ) := by
      calc (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 2
          ≤ (2 * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) ^ 2 := by gcongr
        _ = 4 * ((2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) ^ 2 := by ring
        _ = 4 * (2 * (X : ℝ)) ^ (112 / 100000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h2X_pos.le]; congr 2; norm_num
    have hDr2 : (D_ros : ℝ) ^ 2 ≤ (2 * (X : ℝ)) ^ (992 / 1000 : ℝ) := by
      calc (D_ros : ℝ) ^ 2 ≤ ((2 * (X : ℝ)) ^ (496 / 1000 : ℝ)) ^ 2 := by gcongr
        _ = (2 * (X : ℝ)) ^ (992 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h2X_pos.le]; congr 1; norm_num
    have hDb2 : (D_b : ℝ) ^ 2 ≤ (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) := by
      calc (D_b : ℝ) ^ 2 ≤ ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) ^ 2 := by gcongr
        _ = (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h2X_pos.le]; congr 1; norm_num
    calc 512 * (D_ros : ℝ) ^ 2 * (D_b : ℝ) ^ 2 *
          (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 2
        ≤ 512 * (2 * (X : ℝ)) ^ (992 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) *
            (4 * (2 * (X : ℝ)) ^ (112 / 100000 : ℝ)) := by gcongr
      _ = 2048 * ((2 * (X : ℝ)) ^ (992 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) *
            (2 * (X : ℝ)) ^ (112 / 100000 : ℝ)) := by ring
      _ ≤ (2 * (X : ℝ)) ^ (3 / 1000 : ℝ) *
            ((2 * (X : ℝ)) ^ (992 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) *
              (2 * (X : ℝ)) ^ (112 / 100000 : ℝ)) := by gcongr
      _ = (2 * (X : ℝ)) ^ ((3 / 1000 : ℝ) + 992 / 1000 + 32 / 10000 + 112 / 100000) := by
            simp only [← Real.rpow_add h2X_pos]; ring_nf
      _ ≤ (2 * (X : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
      _ = 2 * (X : ℝ) := Real.rpow_one _
  have hdim2 : 64 * (D_ros : ℝ) * (D_b : ℝ) ^ 2 * (2 * Real.sqrt (2 * (X : ℝ))) *
      Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4 ≤ 2 * (X : ℝ) := by
    have hDb2 : (D_b : ℝ) ^ 2 ≤ (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) := by
      calc (D_b : ℝ) ^ 2 ≤ ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) ^ 2 := by gcongr
        _ = (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h2X_pos.le]; congr 1; norm_num
    have hsqrt : Real.sqrt (2 * (X : ℝ)) = (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    calc 64 * (D_ros : ℝ) * (D_b : ℝ) ^ 2 * (2 * Real.sqrt (2 * (X : ℝ))) *
          Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4
        ≤ 64 * (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) *
            (2 * (2 * (X : ℝ)) ^ (1 / 2 : ℝ)) * (2 * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) := by
            rw [hsqrt]; gcongr
      _ = 256 * ((2 * (X : ℝ)) ^ (496 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) *
            (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) := by ring
      _ ≤ (2 * (X : ℝ)) ^ (2 / 10000 : ℝ) *
            ((2 * (X : ℝ)) ^ (496 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) *
              (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) := by gcongr
      _ = (2 * (X : ℝ)) ^ ((2 / 10000 : ℝ) + 496 / 1000 + 32 / 10000 + 1 / 2 + 56 / 100000) := by
            simp only [← Real.rpow_add h2X_pos]; ring_nf
      _ ≤ (2 * (X : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
      _ = 2 * (X : ℝ) := Real.rpow_one _
  have hDP1 : D_ros ≤ P₁ ^ Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax := by
    have hK_eq : (Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax : ℝ) = 100000 := by
      unfold Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax; norm_num
    have hr : (D_ros : ℝ) ≤ (P₁ : ℝ) ^ Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax := by
      calc (D_ros : ℝ) ≤ (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) := hDros_le
        _ ≤ (2 * (X : ℝ)) ^ ((55 / 1000000 : ℝ) * (Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le h2X1; rw [hK_eq]; norm_num
        _ = ((2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)) ^ (Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax : ℕ) := by
            rw [Real.rpow_mul h2X_pos.le, Real.rpow_natCast]
        _ ≤ (P₁ : ℝ) ^ Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax := by gcongr
    exact_mod_cast hr
  let B_set := (Finset.Icc 1 D_b).filter (fun d => d ∣ Task73ba2e7b574_base_proof.prodPrimesIco 5 P₁)
  let P_prime_set := (Finset.Ico P₁ wM3).filter Nat.Prime
  let w_b : ℕ → ℝ := Task73ba2e7b574_base_proof.brunWeights P (fun j => 2 * r j)
  let cap : ℕ → ℕ := fun _ => D_ros
  let sign_ros : ℕ → ℝ := fun k => if Even k then 1 else -1
  have hB_cond : ∀ d_b ∈ B_set, 1 ≤ d_b ∧ d_b ≤ D_b ∧
      ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < P₁ := by
    intro d_b hd_b
    have hm := Finset.mem_filter.mp hd_b
    refine ⟨(Finset.mem_Icc.mp hm.1).1, (Finset.mem_Icc.mp hm.1).2, fun p hpd hp => ?_⟩
    have hdb_pos : 0 < d_b := (Finset.mem_Icc.mp hm.1).1
    have hne : Task73ba2e7b574_base_proof.prodPrimesIco 5 P₁ ≠ 0 :=
      CompactCramer.ChenBridge.prodPrimesIco_ne_zero 5 P₁
    have hpf : p ∈ (Task73ba2e7b574_base_proof.prodPrimesIco 5 P₁).primeFactors :=
      Nat.primeFactors_mono hm.2 hne (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdb_pos.ne'⟩)
    exact (CompactCramer.mem_primeFactors_prodPrimesIco.mp hpf).2
  have hw_b_bnd : ∀ d_b ∈ B_set, |w_b d_b| ≤ 1 := fun d_b _ =>
    Task73ba2e7b574_base_proof.brunWeights_abs_le_one P (fun j => 2 * r j)
      (fun j p hp => (hP_elem j p hp).1) hDisj d_b
  have hPprime_cond : ∀ p ∈ P_prime_set, Nat.Prime p ∧ P₁ ≤ p ∧ True := fun p hp => by
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    exact ⟨hp.2, hp.1.1, trivial⟩
  have hros_cap : ∀ s ∈ P_prime_set.powerset, ∀ p₁ ∈ ({1} : Finset ℕ), s.prod id < cap p₁ →
      (let ps := s.sort (fun x1 x2 => x1 ≥ x2)
       ∀ i < ps.length, (!i.bodd) = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁) →
      s.card ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_Kmax ∧
        Task73ba2e7b574_base_proof.Section3MinorArcs.capacity id (cap p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2)) := by
    intro s hs p₁ hp₁ hlt hstep
    rw [Finset.mem_singleton] at hp₁; subst hp₁
    have hs_sub := Finset.mem_powerset.mp hs
    have hP_sub : ∀ p ∈ s, P₁ ≤ p := fun p hp =>
      (Finset.mem_Ico.mp (Finset.mem_filter.mp (hs_sub hp)).1).1
    have hcard_s := card_sieve_bound_gen P₁ D_ros s (by omega) hDP1 hP_sub hlt
    have hcap_s : Task73ba2e7b574_base_proof.Section3MinorArcs.capacity id D_ros 1
        (s.sort (fun x1 x2 => x1 ≥ x2)) := by
      have hsort : (s.sort (fun x1 x2 => x1 ≥ x2)).Pairwise (· ≥ ·) :=
        s.pairwise_sort (fun x1 x2 => x1 ≥ x2)
      have hpos_sort : ∀ x ∈ s.sort (fun x1 x2 => x1 ≥ x2), 0 < x := fun x hx => by
        have := hP_sub x ((Finset.mem_sort _).mp hx); omega
      have hrec2 : ∀ (ps : List ℕ), (∀ x ∈ ps, 0 < x) → ps.Pairwise (· ≥ ·) → ps.prod < D_ros →
          (∀ i < ps.length, (!i.bodd) = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros) →
          ∀ (k : ℕ), k ≤ ps.length →
            Task73ba2e7b574_base_proof.Section3MinorArcs.capacity id D_ros (ps.take k).prod (ps.drop k) := by
        intro ps hpos_ps hpw hprod_lt hev k hk
        have : ∀ n, ∀ m, n = ps.length - m → m ≤ ps.length →
            Task73ba2e7b574_base_proof.Section3MinorArcs.capacity id D_ros (ps.take m).prod (ps.drop m) := by
          intro n
          induction n with
          | zero =>
            intro m hnm hm
            have hm_eq : m = ps.length := by omega
            rw [hm_eq, List.drop_length]; trivial
          | succ n ih =>
            intro m hnm hm
            have hm_lt : m < ps.length := by omega
            have hdrop : ps.drop m = ps[m] :: ps.drop (m + 1) := List.drop_eq_getElem_cons hm_lt
            rw [hdrop]
            have htake_succ : (ps.take (m + 1)).prod = (ps.take m).prod * ps[m] := by
              rw [List.take_succ_eq_append_getElem hm_lt, List.prod_append, List.prod_singleton]
            refine ⟨?_, ?_⟩
            · by_cases hb : m.bodd = false
              · have hevm := hev m hm_lt (by rw [hb]; rfl)
                have hget : ps.getD m 0 = ps[m] := List.getD_eq_getElem _ _ hm_lt
                rw [htake_succ, hget] at hevm
                have hpos_m : 1 ≤ ps[m] := hpos_ps ps[m] (List.getElem_mem hm_lt)
                have hle_cube : (ps.take m).prod * ps[m] ^ 2 ≤ (ps.take m).prod * ps[m] * ps[m] ^ 2 := by
                  calc (ps.take m).prod * ps[m] ^ 2 = (ps.take m).prod * 1 * ps[m] ^ 2 := by ring
                    _ ≤ (ps.take m).prod * ps[m] * ps[m] ^ 2 :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpos_m)
                exact hle_cube.trans hevm.le
              · have hm1_pos : 0 < m := by
                  cases m with
                  | zero => exact absurd rfl hb
                  | succ _ => exact Nat.succ_pos _
                have hm1_lt : m - 1 < ps.length := by omega
                have hb1 : m.bodd = true := Bool.eq_true_of_not_eq_false hb
                have hm1_even : (!(m - 1).bodd) = true := by
                  have hsucc : m = (m - 1) + 1 := by omega
                  rw [hsucc, Nat.bodd_succ] at hb1
                  exact hb1
                have hevm1 := hev (m - 1) hm1_lt hm1_even
                have hget1 : ps.getD (m - 1) 0 = ps[m - 1] := List.getD_eq_getElem _ _ hm1_lt
                have hle_el : ps[m] ≤ ps[m - 1] :=
                  List.pairwise_iff_getElem.mp hpw (m - 1) m hm1_lt hm_lt (by omega)
                have htake_m : (ps.take m).prod = (ps.take (m - 1 + 1)).prod := by congr 2; omega
                rw [hget1] at hevm1
                have hsq : ps[m] ^ 2 ≤ ps[m - 1] ^ 2 := Nat.pow_le_pow_left hle_el 2
                calc (ps.take m).prod * ps[m] ^ 2
                    ≤ (ps.take (m - 1 + 1)).prod * ps[m - 1] ^ 2 := by
                      rw [← htake_m]; exact Nat.mul_le_mul_left _ hsq
                  _ ≤ D_ros := hevm1.le
            · rw [id_eq, ← htake_succ]
              exact ih (m + 1) (by omega) (by omega)
        exact this (ps.length - k) k rfl hk
      have hprod_ps : (s.sort (fun x1 x2 => x1 ≥ x2)).prod = s.prod id := by
        rw [← Multiset.prod_coe, Finset.sort_eq]; simp
      have h0 := hrec2 (s.sort (fun x1 x2 => x1 ≥ x2)) hpos_sort hsort (hprod_ps ▸ hlt) hstep 0 (Nat.zero_le _)
      simpa using h0
    exact ⟨hcard_s, hcap_s⟩
  have hL_ge2 : 2 ≤ L_low := by
    have h1 : (2 * (X : ℝ)) ^ (99 / 100 : ℝ) < (Task73ba2e7b574_base_proof.Section3MinorArcs.L_cut X : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (Task73ba2e7b574_base_proof.Section3MinorArcs.L_cut X : ℝ) := by linarith
    have h3 : 2 ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.L_cut X := by exact_mod_cast h2
    omega
  have hwt_eq : ∀ p ∈ Finset.Ioc L_low U_hi,
      CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
        (∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
          if d ∣ p then
            MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
              (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
          else 0) =
      Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
        B_set P_prime_set w_b sign_ros p := by
    intro p hp
    have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp).1; omega
    have hbr := brun_upper_Bset_gen_impl P r P₁ D_b hP_elem hDisj hchoices hp_pos
    have hbr_eq : CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r =
        ∑ d ∈ B_set, if d ∣ p then w_b d else 0 := hbr
    have hros_eq :
        (∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
          if d ∣ p then
            MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
              (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
          else 0) =
        ∑ s ∈ P_prime_set.powerset,
          have ps := s.sort (fun x1 x2 => x1 ≥ x2)
          if s.prod id < D_ros ∧
              ∀ i < ps.length, (!i.bodd) = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros then
            sign_ros s.card * (if s.prod id ∣ p then 1 else 0)
          else 0 := by
      have hsf : Squarefree (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) :=
        (CompactCramer.ChenBridge.totientSieve P₁ wM3 hP1_5).prodPrimes_squarefree
      have hpf : (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).primeFactors = P_prime_set := by
        ext q
        rw [CompactCramer.mem_primeFactors_prodPrimesIco]
        simp only [P_prime_set, Finset.mem_filter, Finset.mem_Ico]
        tauto
      rw [← hpf]
      have hbij : (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors =
          (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).primeFactors.powerset.image (fun s => s.prod id) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨hdvd, hne⟩
          refine ⟨d.primeFactors, Nat.primeFactors_mono hdvd hne, ?_⟩
          exact Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hdvd)
        · rintro ⟨t, ht, rfl⟩
          have hne : CompactCramer.ChenBridge.prodPrimesIco P₁ wM3 ≠ 0 :=
            CompactCramer.ChenBridge.prodPrimesIco_ne_zero P₁ wM3
          have hdvd : t.prod id ∣ ∏ p ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).primeFactors, p :=
            Finset.prod_dvd_prod_of_subset _ _ id ht
          rw [Nat.prod_primeFactors_of_squarefree hsf] at hdvd
          exact ⟨hdvd, hne⟩
      have hinj : Set.InjOn (fun s : Finset ℕ => s.prod id)
          ((CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).primeFactors.powerset : Set (Finset ℕ)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        have h1 : ∀ q ∈ s₁, Nat.Prime q := fun q hq =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₁ hq)
        have h2 : ∀ q ∈ s₂, Nat.Prime q := fun q hq =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₂ hq)
        have hpf1 : (s₁.prod id).primeFactors = s₁ := by
          ext q; rw [Nat.mem_primeFactors]
          have hpos1 : 0 < s₁.prod id := Finset.prod_pos fun r hr => (h1 r hr).pos
          refine ⟨fun ⟨hq, hqd, _⟩ => ?_, fun hq => ⟨h1 q hq, Finset.dvd_prod_of_mem id hq, hpos1.ne'⟩⟩
          obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hqd
          rwa [(Nat.prime_dvd_prime_iff_eq hq (h1 r hr)).mp hqr]
        have hpf2 : (s₂.prod id).primeFactors = s₂ := by
          ext q; rw [Nat.mem_primeFactors]
          have hpos2 : 0 < s₂.prod id := Finset.prod_pos fun r hr => (h2 r hr).pos
          refine ⟨fun ⟨hq, hqd, _⟩ => ?_, fun hq => ⟨h2 q hq, Finset.dvd_prod_of_mem id hq, hpos2.ne'⟩⟩
          obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hqd
          rwa [(Nat.prime_dvd_prime_iff_eq hq (h2 r hr)).mp hqr]
        rw [← hpf1, ← hpf2, heq]
      rw [hbij, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun s hs => ?_
      have h1 : ∀ q ∈ s, Nat.Prime q := fun q hq =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hq)
      have hpos1 : 0 < s.prod id := Finset.prod_pos fun r hr => (h1 r hr).pos
      have hpf1 : (s.prod id).primeFactors = s := by
        ext q; rw [Nat.mem_primeFactors]
        refine ⟨fun ⟨hq, hqd, _⟩ => ?_, fun hq => ⟨h1 q hq, Finset.dvd_prod_of_mem id hq, hpos1.ne'⟩⟩
        obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hqd
        rwa [(Nat.prime_dvd_prime_iff_eq hq (h1 r hr)).mp hqr]
      have hsf_s : Squarefree (s.prod id) := by
        exact hsf.squarefree_of_dvd (Nat.mem_divisors.mp (hbij ▸ Finset.mem_image_of_mem _ hs)).1
      have hmem_div_set : s.prod id ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors :=
        hbij ▸ Finset.mem_image_of_mem _ hs
      rw [MathlibNt.SieveTheory.LinearSieve.upperRosserWeight]
      simp only [hpf1]
      by_cases hD1 : D_ros = 1
      · subst hD1
        by_cases hs0 : s = ∅
        · subst hs0
          simp [MathlibNt.SieveTheory.LinearSieve.UpperRosserAdmissibleSet,
            MathlibNt.SieveTheory.LinearSieve.UpperRosserAdmissible, sign_ros]
        · have hprod_ge : 2 ≤ s.prod id := by
            obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
            exact (h1 q hq).two_le.trans (Nat.le_of_dvd hpos1 (Finset.dvd_prod_of_mem id hq))
          have hnotlt : ¬ s.prod id < 1 := by omega
          simp only [hnotlt, false_and, and_false, ↓reduceIte, ite_self]
      · have hD2 : 1 < D_ros := by omega
        have hbodd_iff : ∀ i : ℕ, (!i.bodd) = true ↔ Even i := fun i => by
          rw [Nat.even_iff, Nat.mod_two_of_bodd]
          cases i.bodd <;> decide
        have hstep_eq : ∀ (ps : List ℕ) (i : ℕ) (hi : i < ps.length),
            (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 = (ps.take i).prod * ps[i] ^ 3 := fun ps i hi => by
          rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton,
            List.getD_eq_getElem _ _ hi]
          ring
        have hadm' : MathlibNt.SieveTheory.LinearSieve.UpperRosserAdmissibleSet D_ros s ↔
            (s.prod id < D_ros ∧
              let ps := s.sort (fun x1 x2 => x1 ≥ x2)
              ∀ i < ps.length, (!i.bodd) = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_ros) := by
          rw [MathlibNt.SieveTheory.LinearSieve.upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt]
          constructor
          · intro h
            refine ⟨?_, fun i hi hb => ?_⟩
            · -- Prove s.prod id < D_ros directly from h and hD2:
              by_cases hs0 : s = ∅
              · subst hs0; simpa using hD2
              · set ps := s.sort (fun x1 x2 => x1 ≥ x2)
                have hlen : 0 < ps.length := by
                  rw [Finset.length_sort]; exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
                have hprod_ps : ps.prod = s.prod id := by
                  dsimp [ps]; rw [← Multiset.prod_coe, Finset.sort_eq]; simp
                rw [← hprod_ps]
                have hsplit1 : ps.prod = (ps.take (ps.length - 1)).prod * ps[ps.length - 1] := by
                  have : ps = ps.take (ps.length - 1) ++ [ps[ps.length - 1]] := by
                    rw [← List.take_succ_eq_append_getElem (by omega : ps.length - 1 < ps.length),
                      show ps.length - 1 + 1 = ps.length by omega, List.take_length]
                  conv_lhs => rw [this, List.prod_append, List.prod_singleton]
                by_cases hlast : Even (ps.length - 1)
                · have hl := h (ps.length - 1) (by omega) hlast
                  have hge1 : 1 ≤ ps[ps.length - 1] :=
                    (h1 _ ((Finset.mem_sort _).mp (List.getElem_mem _))).one_lt.le
                  have hcube : ps[ps.length - 1] ≤ ps[ps.length - 1] ^ 3 := by
                    have hsq : ps[ps.length - 1] ≤ ps[ps.length - 1] * ps[ps.length - 1] := Nat.le_mul_self _
                    calc ps[ps.length - 1] ≤ ps[ps.length - 1] * ps[ps.length - 1] := hsq
                      _ ≤ ps[ps.length - 1] * ps[ps.length - 1] * ps[ps.length - 1] :=
                          Nat.le_mul_of_pos_right _ hge1
                      _ = ps[ps.length - 1] ^ 3 := by ring
                  rw [hsplit1]
                  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hcube) hl
                · have hlen2 : 2 ≤ ps.length := by
                    by_contra hlt2; have : ps.length - 1 = 0 := by omega
                    exact hlast (this ▸ Even.zero)
                  have hprev : Even (ps.length - 2) := by
                    rw [Nat.even_iff] at hlast ⊢; omega
                  have hl := h (ps.length - 2) (by omega) hprev
                  have hpw : ps.Pairwise (· ≥ ·) := s.pairwise_sort _
                  have hlast_le : ps[ps.length - 1] ≤ ps[ps.length - 2] :=
                    List.pairwise_iff_getElem.mp hpw (ps.length - 2) (ps.length - 1) (by omega) (by omega) (by omega)
                  have hge1 : 1 ≤ ps[ps.length - 2] :=
                    (h1 _ ((Finset.mem_sort _).mp (List.getElem_mem _))).one_lt.le
                  have htake2 : (ps.take (ps.length - 1)).prod =
                      (ps.take (ps.length - 2)).prod * ps[ps.length - 2] := by
                    have : ps.take (ps.length - 1) = ps.take (ps.length - 2) ++ [ps[ps.length - 2]] := by
                      rw [show ps.length - 1 = ps.length - 2 + 1 by omega]
                      exact List.take_succ_eq_append_getElem (by omega)
                    rw [this, List.prod_append, List.prod_singleton]
                  have hsplit2 : ps.prod =
                      (ps.take (ps.length - 2)).prod * (ps[ps.length - 2] * ps[ps.length - 1]) := by
                    rw [hsplit1, htake2, mul_assoc]
                  have hcube : ps[ps.length - 2] * ps[ps.length - 1] ≤ ps[ps.length - 2] ^ 3 := by
                    calc ps[ps.length - 2] * ps[ps.length - 1]
                        ≤ ps[ps.length - 2] * ps[ps.length - 2] := Nat.mul_le_mul_left _ hlast_le
                      _ ≤ ps[ps.length - 2] * ps[ps.length - 2] * ps[ps.length - 2] :=
                          Nat.le_mul_of_pos_right _ hge1
                      _ = ps[ps.length - 2] ^ 3 := by ring
                  rw [hsplit2]
                  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hcube) hl
            · rw [hstep_eq _ i hi]
              exact h i hi ((hbodd_iff i).mp hb)
          · rintro ⟨_, h⟩ i hi hev
            rw [← hstep_eq _ i hi]
            exact h i hi ((hbodd_iff i).mpr hev)
        unfold MathlibNt.SieveTheory.LinearSieve.UpperRosserAdmissible
        rw [hpf1, hadm']
        simp only [hmem_div_set, true_and, and_self_left]
        dsimp only [sign_ros]
        split_ifs <;> ring
    rw [hbr_eq, hros_eq]
    have hbridge := Task73ba2e7b574_base_proof.Section3MinorArcs.rosser_bridge_field
      P₁ D_b 1 p false (fun i => !i.bodd) cap {1} P_prime_set w_b 1
      hP1_5 (by simp) (fun _ h _ => by have := Nat.le_of_dvd one_pos h; omega) rfl hPprime_cond
    simp only [one_mul, Nat.div_one, Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton] at hbridge
    exact hbridge.symm
  -- Rewrite the sum using `hwt_eq` and swap summation order to `(m, n)`
  have hswap_sum :
      (∑ p ∈ Finset.Ioc L_low U_hi,
        if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 then
              (a m : ℂ) * (b n : ℂ) *
                ((CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                  ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
                    if d ∣ p then
                      MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                        (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
                    else 0 : ℝ) : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0) =
      (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
        if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
          (a m : ℂ) * (b n : ℂ) *
            (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
              B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
            Ex (α * ((m * n - 2 : ℕ) : ℝ))
        else 0) +
      (∑ p ∈ (Finset.Ioc L_low U_hi).filter (fun p => 2 * X < p + 2),
        if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros p : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0) := by
    have h1 : ∀ p ∈ Finset.Ioc L_low U_hi,
        (if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 then
              (a m : ℂ) * (b n : ℂ) *
                ((CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                  ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
                    if d ∣ p then
                      MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                        (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
                    else 0 : ℝ) : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0) =
        (if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros p : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0) := fun p hp => by
      split_ifs
      · congr 1; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        split_ifs
        · rw [hwt_eq p hp]
        · rfl
      · rfl
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc L_low U_hi) (fun p => p + 2 ≤ 2 * X)]
    congr 1
    · trans (∑ p ∈ (Finset.Ioc L_low U_hi).filter (fun p => p + 2 ≤ 2 * X),
          ∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 ∧ Nat.ModEq 18 p c then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros p : ℂ) * Ex (α * (p : ℝ))
            else 0)
      · refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hc : Nat.ModEq 18 p c
        · rw [if_pos hc, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hmn : m * n = p + 2 <;> simp [hc, hmn]
        · rw [if_neg hc]; symm
          exact Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => by simp [hc]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hcond : L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c
        · rw [if_pos hcond]
          have hmem : m * n - 2 ∈ (Finset.Ioc L_low U_hi).filter (fun p => p + 2 ≤ 2 * X) := by
            simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
          rw [Finset.sum_eq_single (m * n - 2)]
          · rw [if_pos ⟨by omega, hcond.2.2⟩]
          · intro p _ hne
            rw [if_neg]; intro h; apply hne; omega
          · intro h; exact absurd hmem h
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [if_neg]; intro h; apply hcond
          have hp' := Finset.mem_filter.mp hp
          have hpi := Finset.mem_Ioc.mp hp'.1
          refine ⟨by omega, by omega, ?_⟩
          have : m * n - 2 = p := by omega
          rw [this]; exact h.2
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, not_le]
  -- Dyadic decomposition for the main `(m, n)` sum
  let JA := Finset.Icc (Nat.log 2 A_lo) (Nat.log 2 A_hi)
  let JB := Finset.Icc (Nat.log 2 B_lo) (Nat.log 2 B_hi)
  have hcovA : Finset.Ioc A_lo A_hi = JA.biUnion (fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun m => A_lo < m ∧ m ≤ A_hi)) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_filter, JA, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨Nat.log 2 (m - 1), ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩, ⟨?_, ?_⟩, h1, h2⟩
      · have := Nat.pow_log_le_self 2 (by omega : m - 1 ≠ 0); omega
      · have := Nat.lt_pow_succ_log_self Nat.one_lt_two (m - 1); rw [pow_succ'] at this; omega
    · rintro ⟨_, _, _, h1, h2⟩; exact ⟨h1, h2⟩
  have hdisjA : (JA : Set ℕ).PairwiseDisjoint
      (fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun m => A_lo < m ∧ m ≤ A_hi)) := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro m hm1 hm2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
        calc 2 * 2 ^ j₁ = 2 ^ (j₁ + 1) := (pow_succ' 2 j₁).symm
          _ ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
        calc 2 * 2 ^ j₂ = 2 ^ (j₂ + 1) := (pow_succ' 2 j₂).symm
          _ ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by decide) hlt
      omega
  have hcovB : Finset.Ioc B_lo B_hi = JB.biUnion (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun n => B_lo < n ∧ n ≤ B_hi)) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_filter, JB, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨Nat.log 2 (n - 1), ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩, ⟨?_, ?_⟩, h1, h2⟩
      · have := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0); omega
      · have := Nat.lt_pow_succ_log_self Nat.one_lt_two (n - 1); rw [pow_succ'] at this; omega
    · rintro ⟨_, _, _, h1, h2⟩; exact ⟨h1, h2⟩
  have hdisjB : (JB : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun n => B_lo < n ∧ n ≤ B_hi)) := by
    intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n hn1 hn2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
        calc 2 * 2 ^ k₁ = 2 ^ (k₁ + 1) := (pow_succ' 2 k₁).symm
          _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
        calc 2 * 2 ^ k₂ = 2 ^ (k₂ + 1) := (pow_succ' 2 k₂).symm
          _ ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) hlt
      omega
  have hmain_bnd :
      ‖∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
        if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
          (a m : ℂ) * (b n : ℂ) *
            (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
              B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
            Ex (α * ((m * n - 2 : ℕ) : ℝ))
        else 0‖ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
    have hbox_eq :
        (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
          if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
            (a m : ℂ) * (b n : ℂ) *
              (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
              Ex (α * ((m * n - 2 : ℕ) : ℝ))
          else 0) =
        ∑ j ∈ JA, ∑ k ∈ JB,
          ∑ m ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
            ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
              if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
                (a m : ℂ) * (b n : ℂ) *
                  (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                    B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
                  Ex (α * ((m * n - 2 : ℕ) : ℝ))
              else 0 := by
      rw [hcovA, Finset.sum_biUnion hdisjA]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfltA : (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun m => A_lo < m ∧ m ≤ A_hi) =
          Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, le_min_iff]; omega
      rw [hfltA]
      have hswap : ∀ m, (∑ n ∈ Finset.Ioc B_lo B_hi,
            if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
                Ex (α * ((m * n - 2 : ℕ) : ℝ))
            else 0) =
          ∑ k ∈ JB, ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
            if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
                Ex (α * ((m * n - 2 : ℕ) : ℝ))
            else 0 := fun m => by
        rw [hcovB, Finset.sum_biUnion hdisjB]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hfltB : (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun n => B_lo < n ∧ n ≤ B_hi) =
            Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, le_min_iff]; omega
        rw [hfltB]
      rw [Finset.sum_congr rfl fun m _ => hswap m, Finset.sum_comm]
    rw [hbox_eq]
    have hbox_bnd : ∀ j ∈ JA, ∀ k ∈ JB,
        ‖∑ m ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
          ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
            if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
                Ex (α * ((m * n - 2 : ℕ) : ℝ))
            else 0‖ ≤ 324 * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ) := by
      intro j hj k hk
      by_cases hne_m : max A_lo (2 ^ j) < min A_hi (2 * 2 ^ j)
      · by_cases hne_n : max B_lo (2 ^ k) < min B_hi (2 * 2 ^ k)
        · by_cases hprod : 2 ^ j * 2 ^ k ≤ 2 * X
          · have hmin_box : min ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ) ≤
                2 * Real.sqrt (2 * (X : ℝ)) := by
              have hle_j : ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
              have hle_k : ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
              have hmin_jk : min ((2 ^ j : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
                have hp : ((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hprod
                rw [Real.le_sqrt (by positivity) (by positivity)]
                by_cases hjk : ((2 ^ j : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
                · rw [min_eq_left hjk]; nlinarith [show (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) by positivity]
                · rw [min_eq_right (le_of_not_ge hjk)]; nlinarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) by positivity]
              calc min ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ)
                  ≤ min (2 * ((2 ^ j : ℕ) : ℝ)) (2 * ((2 ^ k : ℕ) : ℝ)) := min_le_min hle_j hle_k
                _ = 2 * min ((2 ^ j : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ) := by rw [← mul_min_of_nonneg _ _ (by norm_num)]
                _ ≤ 2 * Real.sqrt (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hmin_jk (by norm_num)
            have hPm4_nn : 0 ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4 := by positivity
            have hdim2_jk : 64 * (D_ros : ℝ) * (D_b : ℝ) ^ 2 *
                min ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ) *
                Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4 ≤ 2 * (X : ℝ) :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmin_box (by positivity)) hPm4_nn).trans hdim2
            have hA_lo_pm : 32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤
                ((max A_lo (2 ^ j) : ℕ) : ℝ) := by
              have hmaxA : (A_lo : ℝ) ≤ ((max A_lo (2 ^ j) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
              exact hPmA.trans (le_trans (by linarith [show (0 : ℝ) ≤ (A_lo : ℝ) by positivity]) hmaxA)
            have hB_lo_pm : 32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤
                ((max B_lo (2 ^ k) : ℕ) : ℝ) := by
              have hmaxB : (B_lo : ℝ) ≤ ((max B_lo (2 ^ k) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
              exact hPmB.trans (le_trans (by linarith [show (0 : ℝ) ≤ (B_lo : ℝ) by positivity]) hmaxB)
            have hDros_2X : D_ros ≤ 2 * X := by
              have h1 : (D_ros : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
                rw [h2X_cast]
                exact hDros_le.trans ((Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)).trans_eq (Real.rpow_one _))
              exact_mod_cast h1
            have hDprod : D_ros * D_b ≤ 2 * X := by
              have h1 : (D_ros : ℝ) * (D_b : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
                rw [h2X_cast]
                calc (D_ros : ℝ) * (D_b : ℝ)
                    ≤ (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by gcongr
                  _ = (2 * (X : ℝ)) ^ ((496 / 1000 : ℝ) + 16 / 10000) := by rw [← Real.rpow_add h2X_pos]
                  _ ≤ (2 * (X : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
                  _ = 2 * (X : ℝ) := Real.rpow_one _
              exact_mod_cast h1
            have hbox := hmod18_X D_ros D_b P₁
              (L_low + 2) (min (U_hi + 2) (2 * X))
              (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j))
              (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)) c
              false (fun i => !i.bodd) cap {1} B_set P_prime_set w_b sign_ros α 1 1
              hmin hcR18 (by omega) hne_m.le ((min_le_left _ _).trans hA2X)
              (by omega) hne_n.le ((min_le_left _ _).trans hB2X)
              (min_le_right _ _) hA_lo_pm hB_lo_pm
              hDros_pos hDb_pos hP1_5 hDros_2X hDprod
              hdim1 hdim2_jk zero_le_one zero_le_one rfl hB_cond hw_b_bnd
              (fun _ => by dsimp [sign_ros]; split_ifs <;> norm_num)
              (fun p₁ hp₁ => by rw [Finset.mem_singleton] at hp₁; subst hp₁; dsimp [cap]; simp)
              hPprime_cond hros_cap
              (fun m => (a m : ℂ)) (fun n => (b n : ℂ))
              (fun m hm => by
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact ha m (Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hm).1,
                  (Finset.mem_Ioc.mp hm).2.trans (min_le_left _ _)⟩))
              (fun n hn => by
                rw [Complex.norm_real, Real.norm_eq_abs]
                exact hb n (Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hn).1,
                  (Finset.mem_Ioc.mp hn).2.trans (min_le_left _ _)⟩))
            simpa only [mul_one] using hbox
          · have hzero : (∑ m ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
                ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
                  if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
                    (a m : ℂ) * (b n : ℂ) *
                      (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                        B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
                      Ex (α * ((m * n - 2 : ℕ) : ℝ))
                  else 0) = 0 := by
              refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
              have hm1 : 2 ^ j < m := lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp hm).1
              have hn1 : 2 ^ k < n := lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp hn).1
              have hgt : 2 * X < m * n := lt_of_lt_of_le (Nat.not_le.mp hprod) (Nat.mul_le_mul hm1.le hn1.le)
              rw [if_neg]; intro h; omega
            rw [hzero, norm_zero]; positivity
        · have hemp : Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)) = ∅ :=
            Finset.Ioc_eq_empty hne_n
          simp [hemp]; positivity
      · have hemp : Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)) = ∅ :=
          Finset.Ioc_eq_empty hne_m
        simp [hemp]; positivity
    have htri : ‖∑ j ∈ JA, ∑ k ∈ JB,
          ∑ m ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
            ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
              if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
                (a m : ℂ) * (b n : ℂ) *
                  (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                    B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
                  Ex (α * ((m * n - 2 : ℕ) : ℝ))
              else 0‖ ≤
        (JA.card : ℝ) * (JB.card : ℝ) * (324 * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ)) := by
      calc _ ≤ ∑ j ∈ JA, ∑ k ∈ JB,
              ‖∑ m ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
                ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
                  if L_low + 2 < m * n ∧ m * n ≤ min (U_hi + 2) (2 * X) ∧ Nat.ModEq 18 (m * n - 2) c then
                    (a m : ℂ) * (b n : ℂ) *
                      (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                        B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
                      Ex (α * ((m * n - 2 : ℕ) : ℝ))
                  else 0‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
        _ ≤ ∑ _j ∈ JA, ∑ _k ∈ JB, (324 * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ)) :=
            Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hbox_bnd j hj k hk
        _ = (JA.card : ℝ) * (JB.card : ℝ) * (324 * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hlog2_le : (Nat.log 2 (2 * X) : ℝ) + 1 ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 (2 * X) ≤ 2 * (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * X ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [show (0 : ℝ) ≤ (Nat.log 2 (2 * X) : ℝ) by positivity]
    have hJA_le : (JA.card : ℝ) ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
      have h1 : JA.card ≤ Nat.log 2 (2 * X) + 1 := by
        dsimp [JA]; rw [Nat.card_Icc]
        have := Nat.log_mono_right (b := 2) hA2X; omega
      exact (by exact_mod_cast h1 : (JA.card : ℝ) ≤ (Nat.log 2 (2 * X) : ℝ) + 1).trans hlog2_le
    have hJB_le : (JB.card : ℝ) ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
      have h1 : JB.card ≤ Nat.log 2 (2 * X) + 1 := by
        dsimp [JB]; rw [Nat.card_Icc]
        have := Nat.log_mono_right (b := 2) hB2X; omega
      exact (by exact_mod_cast h1 : (JB.card : ℝ) ≤ (Nat.log 2 (2 * X) : ℝ) + 1).trans hlog2_le
    have hcoeff_le : (JA.card : ℝ) * (JB.card : ℝ) * 324 ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (2 / 1000000 : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (2 * (X : ℝ)) + 1 := by linarith [Real.log_nonneg h2X1]
      have h1 : (JA.card : ℝ) * (JB.card : ℝ) * 324 ≤ 1296 * (Real.log (2 * (X : ℝ)) + 1) ^ 2 := by
        calc (JA.card : ℝ) * (JB.card : ℝ) * 324
            ≤ (2 * (Real.log (2 * (X : ℝ)) + 1)) * (2 * (Real.log (2 * (X : ℝ)) + 1)) * 324 := by gcongr
          _ = 1296 * (Real.log (2 * (X : ℝ)) + 1) ^ 2 := by ring
      have h2 : 2592 * (Real.log (2 * (X : ℝ)) + 1) ^ 2 ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) :=
        (mul_le_mul_of_nonneg_right (by norm_num : (2592 : ℝ) ≤ 3000) (by positivity)).trans hpolyX
      have h3 : (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) ≤ (X : ℝ) ^ (2 / 1000000 : ℝ) := by
        have h2le : (2 : ℝ) ^ (1 / 1000000 : ℝ) ≤ (X : ℝ) ^ (1 / 1000000 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X)) (by norm_num)
        rw [Real.mul_rpow (by norm_num) hX_pos.le]
        calc (2 : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ)
            ≤ (X : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ) := by gcongr
          _ = (X : ℝ) ^ (2 / 1000000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      linarith
    calc _ ≤ (JA.card : ℝ) * (JB.card : ℝ) * (324 * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ)) := htri
      _ = ((JA.card : ℝ) * (JB.card : ℝ) * 324) * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ) := by ring
      _ ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (2 / 1000000 : ℝ)) * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * ((X : ℝ) ^ (2 / 1000000 : ℝ) * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; congr 2; norm_num
  -- Endpoint bound (`2 * X < p + 2`, i.e., `p ∈ {2 * X - 1, 2 * X}`: at most 2 values of `p`)
  have hend_bnd :
      ‖∑ p ∈ (Finset.Ioc L_low U_hi).filter (fun p => 2 * X < p + 2),
        if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros p : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0‖ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
    have hcard_p : ((Finset.Ioc L_low U_hi).filter (fun p => 2 * X < p + 2)).card ≤ 2 := by
      have hsub : (Finset.Ioc L_low U_hi).filter (fun p => 2 * X < p + 2) ⊆ {2 * X - 1, 2 * X} := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_Ioc.mp h1.1
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hpt : ∀ p ∈ (Finset.Ioc L_low U_hi).filter (fun p => 2 * X < p + 2),
        ‖if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros p : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0‖ ≤ (1 / 4 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
      intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp_mem).1; omega
      have hp_le : p ≤ 2 * X := (Finset.mem_Ioc.mp hp_mem).2.trans hU2X
      split_ifs
      · rw [norm_mul, norm_Ex, mul_one]
        have hros_p : |Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
            B_set P_prime_set w_b sign_ros p| ≤ (p.divisors.card : ℝ) * (p.divisors.card : ℝ) := by
          rw [← hwt_eq p hp_mem]
          have hbr_le : |CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r| ≤
              (p.divisors.card : ℝ) := by
            rw [brun_upper_Bset_gen_impl P r P₁ D_b hP_elem hDisj hchoices hp_pos]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ d ∈ (Finset.Icc 1 D_b).filter (fun d => d ∣ CompactCramer.ChenBridge.prodPrimesIco 5 P₁),
                  |if d ∣ p then CompactCramer.ChenBridge.brunWeights P (fun j => 2 * r j) d else 0|
                ≤ ∑ d ∈ (Finset.Icc 1 D_b).filter (fun d => d ∣ CompactCramer.ChenBridge.prodPrimesIco 5 P₁),
                    if d ∣ p then (1 : ℝ) else 0 := Finset.sum_le_sum fun d hd => by
                  split_ifs
                  · exact hw_b_bnd d hd
                  · simp
              _ = (((Finset.Icc 1 D_b).filter (fun d => d ∣ CompactCramer.ChenBridge.prodPrimesIco 5 P₁)).filter (· ∣ p)).card := by
                  rw [Finset.sum_boole]
              _ ≤ (p.divisors.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card fun d hd =>
                    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hp_pos.ne'⟩
          have hrw_le : |∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
              if d ∣ p then MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d else 0| ≤
              (p.divisors.card : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc _ ≤ ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
                  if d ∣ p then (1 : ℝ) else 0 := Finset.sum_le_sum fun d _ => by
                    split_ifs
                    · unfold MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                      split_ifs <;> norm_num
                    · norm_num
              _ ≤ (p.divisors.card : ℝ) := by
                  rw [Finset.sum_boole]
                  exact_mod_cast Finset.card_le_card fun d hd =>
                    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hp_pos.ne'⟩
          rw [abs_mul]; exact mul_le_mul hbr_le hrw_le (abs_nonneg _) (by positivity)
        have hpair_le : ‖∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 then
              (a m : ℂ) * (b n : ℂ) *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun i => !i.bodd) cap {1}
                  B_set P_prime_set w_b sign_ros p : ℂ)
            else 0‖ ≤ ((p + 2).divisors.card : ℝ) * ((p.divisors.card : ℝ) * (p.divisors.card : ℝ)) := by
          calc _ ≤ ∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
                if m * n = p + 2 then (p.divisors.card : ℝ) * (p.divisors.card : ℝ) else 0 := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_))
                  split_ifs
                  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
                    calc |a m| * |b n| * |Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false
                            (fun i => !i.bodd) cap {1} B_set P_prime_set w_b sign_ros p|
                        ≤ 1 * 1 * ((p.divisors.card : ℝ) * (p.divisors.card : ℝ)) := by
                          gcongr; exact ha m hm; exact hb n hn
                      _ = _ := by ring
                  · simp
            _ = ∑ m ∈ Finset.Ioc A_lo A_hi,
                  (∑ n ∈ Finset.Ioc B_lo B_hi, if m * n = p + 2 then (1 : ℝ) else 0) *
                    ((p.divisors.card : ℝ) * (p.divisors.card : ℝ)) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
            _ ≤ ((p + 2).divisors.card : ℝ) * ((p.divisors.card : ℝ) * (p.divisors.card : ℝ)) := by
                rw [← Finset.sum_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have h1 : ∀ m ∈ Finset.Ioc A_lo A_hi,
                    (∑ n ∈ Finset.Ioc B_lo B_hi, if m * n = p + 2 then (1 : ℝ) else 0) ≤
                      if m ∣ p + 2 then (1 : ℝ) else 0 := fun m hm => by
                  have hm_pos : 0 < m := hA1.trans (Finset.mem_Ioc.mp hm).1.le
                  by_cases hd : m ∣ p + 2
                  · rw [if_pos hd, Finset.sum_boole]
                    have hc : ((Finset.Ioc B_lo B_hi).filter (fun n => m * n = p + 2)).card ≤ 1 :=
                      Finset.card_le_one.mpr fun n₁ h₁ n₂ h₂ =>
                        Nat.eq_of_mul_eq_mul_left hm_pos ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
                    exact_mod_cast hc
                  · rw [if_neg hd]
                    exact (Finset.sum_eq_zero fun n _ => by rw [if_neg]; intro h; exact hd ⟨n, h.symm⟩).le
                calc _ ≤ ∑ m ∈ Finset.Ioc A_lo A_hi, if m ∣ p + 2 then (1 : ℝ) else 0 :=
                      Finset.sum_le_sum h1
                  _ ≤ ((p + 2).divisors.card : ℝ) := by
                      rw [Finset.sum_boole]
                      exact_mod_cast Finset.card_le_card fun m hm =>
                        Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2, by omega⟩
        have hτ1 : (p.divisors.card : ℝ) ≤ C_τ * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) :=
          (hτ_all p hp_pos).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_le) (by norm_num)) hC_τ.le)
        have hτ2 : ((p + 2).divisors.card : ℝ) ≤ C_τ * (4 * (X : ℝ)) ^ (1 / 1000000 : ℝ) :=
          (hτ_all (p + 2) (by omega)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : p + 2 ≤ 4 * X)) (by norm_num)) hC_τ.le)
        have h4_le : (4 * (X : ℝ)) ^ (1 / 1000000 : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := by
          rw [show 4 * (X : ℝ) = 2 * (2 * (X : ℝ)) by ring, Real.mul_rpow (by norm_num) h2X_pos.le]
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 1000000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
        have hC3 : (C_τ : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := by linarith [hCτX]
        have h16_le : (16 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := by linarith [hCτX]
        have hprod3 : ((p + 2).divisors.card : ℝ) * ((p.divisors.card : ℝ) * (p.divisors.card : ℝ)) ≤
            2 * C_τ ^ 3 * (2 * (X : ℝ)) ^ (3 / 1000000 : ℝ) := by
          have hτ2' : ((p + 2).divisors.card : ℝ) ≤ C_τ * (2 * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ)) :=
            hτ2.trans (mul_le_mul_of_nonneg_left h4_le hC_τ.le)
          calc _ ≤ (C_τ * (2 * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ))) *
                ((C_τ * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ)) * (C_τ * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ))) :=
                mul_le_mul hτ2'
                  (mul_le_mul hτ1 hτ1 (Nat.cast_nonneg _)
                    (mul_nonneg hC_τ.le (Real.rpow_nonneg h2X_pos.le _)))
                  (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                  (mul_nonneg hC_τ.le (mul_nonneg (by norm_num) (Real.rpow_nonneg h2X_pos.le _)))
            _ = 2 * C_τ ^ 3 * ((2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) *
                (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ)) := by ring
            _ = 2 * C_τ ^ 3 * (2 * (X : ℝ)) ^ (3 / 1000000 : ℝ) := by
                rw [← Real.rpow_add h2X_pos, ← Real.rpow_add h2X_pos]; congr 2; norm_num
        have hsmall : 2 * C_τ ^ 3 * (2 * (X : ℝ)) ^ (3 / 1000000 : ℝ) ≤
            (1 / 4 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
          have hC3_le : 8 * C_τ ^ 3 ≤ (2 * (X : ℝ)) ^ (4 / 1000000 : ℝ) := by
            calc 8 * C_τ ^ 3 ≤ 16 * ((2 * (X : ℝ)) ^ (1 / 1000000 : ℝ)) ^ 3 := by gcongr; norm_num
              _ ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) * ((2 * (X : ℝ)) ^ (1 / 1000000 : ℝ)) ^ 3 := by gcongr
              _ = (2 * (X : ℝ)) ^ (4 / 1000000 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul h2X_pos.le, ← Real.rpow_add h2X_pos]; norm_num
          have h2X_7 : (2 * (X : ℝ)) ^ (7 / 1000000 : ℝ) ≤ (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
            have h2_le_X : 2 * (X : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) := by
              rw [Real.rpow_two]
              have h2X : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
              nlinarith
            calc (2 * (X : ℝ)) ^ (7 / 1000000 : ℝ)
                ≤ ((X : ℝ) ^ (2 : ℝ)) ^ (7 / 1000000 : ℝ) := Real.rpow_le_rpow (by positivity) h2_le_X (by norm_num)
              _ = (X : ℝ) ^ (14 / 1000000 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
              _ ≤ (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          have : 8 * C_τ ^ 3 * (2 * (X : ℝ)) ^ (3 / 1000000 : ℝ) ≤ (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
            calc 8 * C_τ ^ 3 * (2 * (X : ℝ)) ^ (3 / 1000000 : ℝ)
                ≤ (2 * (X : ℝ)) ^ (4 / 1000000 : ℝ) * (2 * (X : ℝ)) ^ (3 / 1000000 : ℝ) := by gcongr
              _ = (2 * (X : ℝ)) ^ (7 / 1000000 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
              _ ≤ (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := h2X_7
          linarith
        exact hpair_le.trans (hprod3.trans hsmall)
      · rw [norm_zero]; positivity
    calc _ ≤ ∑ p ∈ (Finset.Ioc L_low U_hi).filter (fun p => 2 * X < p + 2),
            ((1 / 4 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ = (((Finset.Ioc L_low U_hi).filter (fun p => 2 * X < p + 2)).card : ℝ) *
            ((1 / 4 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((1 / 4 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ)) := by
          gcongr; exact_mod_cast hcard_p
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by ring
  rw [hswap_sum]
  exact (norm_add_le _ _).trans (by linarith [hmain_bnd, hend_bnd])

/-! ## Part 3: Closing `minor_tailSplit19`, `minor_S3_19`, `ChenGrhInputs.minor_S2_tail`, `ChenGrhInputs.minor_S3` -/

private lemma minor_S2_tail_gen (b_fn : ℕ → ℕ → ℕ → ℝ)
    (hb_bnd : ∀ X c n, |b_fn X c n| ≤ 1) :
    ∀ᶠ X : ℕ in atTop,
      ∀ (P₁ D_ros D_b wM3 : ℕ)
        (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
        5 ≤ P₁ →
        (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (P₁ : ℝ) →
        P₁ ≤ wM3 →
        wM3 ≤ CompactCramer.ChenBridge.chen10_wM3 (2 * X) →
        0 < D_ros →
        D_ros ≤ CompactCramer.ChenBridge.chen10_D (2 * X) →
        D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) →
        (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
        Pairwise (fun j k => Disjoint (P j) (P k)) →
        (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
          ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
        ∀ (L_low U_hi c : ℕ) (α : ℝ),
          ¬ CompactCramer.ChenBridge.IsMajorArc X α →
          c ∈ CompactCramer.R18 →
          CompactCramer.ChenBridge.L_cut X ≤ L_low →
          L_low ≤ U_hi → U_hi ≤ 2 * X →
          ‖∑ p ∈ Finset.Ioc L_low U_hi,
              if Nat.ModEq 18 p c then
                (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
                  if m * n = p + 2 then
                    (CompactCramer.ChenBridge.chen10_S2_tail_a X m : ℂ) * (b_fn X c n : ℂ) *
                      ((CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                        ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
                          if d ∣ p then
                            MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                              (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
                          else 0 : ℝ) : ℂ)
                  else 0) * Ex (α * (p : ℝ))
              else 0‖ ≤
            (X : ℝ) ^ (1 - 56 / 1000000 : ℝ) := by
  have hp := Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_params_eventually 1 zero_lt_one
  filter_upwards [minor_arc_bilinear_primeShift_16, hp, eventually_ge_atTop (100 : ℕ)] with
      X hps_X hpX hX100
  intro P₁ D_ros D_b wM3 ι instF instD P r hP1_5 hP1_lb hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
    hP_elem hDisj hchoices L_low U_hi c α hmin hcR18 hLcut hLU hU2X
  rcases hpX with ⟨_, _, _, hPcut_y, _, _, _, _, _, _, _, _, _, _, _, hPmA, hPmB, _, _⟩
  let A_lo := Task73ba2e7b574_base_proof.Section3MinorArcs.P_cut_chen X
  let A_hi := Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_root (2 * X)
  let B_lo := Task73ba2e7b574_base_proof.Section3MinorArcs.L_cut X / (3 * Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_root (2 * X))
  let B_hi := 2 * X
  have hy_le : A_hi ≤ 2 * X := by
    have h1 : (A_hi : ℝ) ≤ ((2 * X : ℕ) : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have h2X1 : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    exact_mod_cast h1.trans ((Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hPm1 : (1 : ℝ) ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 :=
    one_le_pow₀ (by
      unfold Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 4 * X)) (by norm_num))
  have hA1 : 1 ≤ A_lo := by
    by_contra h0; have : (A_lo : ℝ) = 0 := by exact_mod_cast (by omega : A_lo = 0)
    linarith
  have hB1 : 1 ≤ B_lo := by
    by_contra h0; have : (B_lo : ℝ) = 0 := by exact_mod_cast Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    linarith
  have hB_le : B_lo ≤ B_hi := (Nat.div_le_self _ _).trans (hLcut.trans (hLU.trans hU2X))
  let w_p : ℕ → ℝ := fun p =>
    CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
      ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
        if d ∣ p then
          MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
            (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
        else 0
  have hsum_eq :
      (∑ p ∈ Finset.Ioc L_low U_hi,
        if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
            if m * n = p + 2 then
              (CompactCramer.ChenBridge.chen10_S2_tail_a X m : ℂ) * (b_fn X c n : ℂ) * (w_p p : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0) =
      ∑ p ∈ Finset.Ioc L_low U_hi,
        if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
            if m * n = p + 2 then
              (CompactCramer.ChenBridge.chen10_S2_tail_a X m : ℂ) * (b_fn X c n : ℂ) * (w_p p : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs with hc
    · congr 1
      have hsubA : Finset.Ioc A_lo A_hi ⊆ Finset.Ioc 0 (2 * X) := Finset.Ioc_subset_Ioc (Nat.zero_le _) hy_le
      have hzero_m : ∀ m ∈ Finset.Ioc 0 (2 * X) \ Finset.Ioc A_lo A_hi,
          (∑ n ∈ Finset.Ioc 0 (2 * X),
            if m * n = p + 2 then
              (CompactCramer.ChenBridge.chen10_S2_tail_a X m : ℂ) * (b_fn X c n : ℂ) * (w_p p : ℂ)
            else 0) = 0 := by
        intro m hm
        have hnot : ¬ (Nat.Prime m ∧ A_lo < m ∧ m ≤ A_hi) := by
          intro h; rw [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc] at hm
          exact hm.2 ⟨h.2.1, h.2.2⟩
        have hza : CompactCramer.ChenBridge.chen10_S2_tail_a X m = 0 := by
          change (if Nat.Prime m ∧ A_lo < m ∧ m ≤ A_hi then (1 : ℝ) else 0) = 0
          exact if_neg hnot
        exact Finset.sum_eq_zero fun n _ => by split_ifs <;> simp [hza]
      rw [← Finset.sum_sdiff hsubA, Finset.sum_eq_zero hzero_m, zero_add]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ A_hi := (Finset.mem_Ioc.mp hm).2
      have hsubB : Finset.Ioc B_lo B_hi ⊆ Finset.Ioc 0 (2 * X) := Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
      have hzero_n : ∀ n ∈ Finset.Ioc 0 (2 * X) \ Finset.Ioc B_lo B_hi,
          (if m * n = p + 2 then
            (CompactCramer.ChenBridge.chen10_S2_tail_a X m : ℂ) * (b_fn X c n : ℂ) * (w_p p : ℂ)
          else 0) = 0 := by
        intro n hn
        rw [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc] at hn
        rw [ite_eq_right_iff]; intro heq; exfalso
        have hp_gt : Task73ba2e7b574_base_proof.Section3MinorArcs.L_cut X < p :=
          lt_of_le_of_lt hLcut (Finset.mem_Ioc.mp hp).1
        have hprod_gt : Task73ba2e7b574_base_proof.Section3MinorArcs.L_cut X < m * n := by omega
        have hmul_le : m * n ≤ (3 * A_hi) * n := Nat.mul_le_mul_right n (by omega)
        have hdiv : B_lo < n := by
          dsimp [B_lo]; rw [Nat.div_lt_iff_lt_mul (by omega)]
          exact lt_of_lt_of_le hprod_gt (hmul_le.trans_eq (Nat.mul_comm _ _))
        exact hn.2 ⟨hdiv, hn.1.2⟩
      rw [← Finset.sum_sdiff hsubB, Finset.sum_eq_zero hzero_n, zero_add]
    · rfl
  rw [hsum_eq]
  have hmain := hps_X P₁ D_ros D_b wM3 ι P r hP1_5 hP1_lb hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
    hP_elem hDisj hchoices L_low U_hi A_lo A_hi B_lo B_hi c α
    (CompactCramer.ChenBridge.chen10_S2_tail_a X) (b_fn X c) hmin hcR18 hLcut hLU hU2X
    hA1 hPcut_y.le hy_le hB1 hB_le le_rfl hPmA hPmB
    (fun m _ => by dsimp [CompactCramer.ChenBridge.chen10_S2_tail_a]; split_ifs <;> norm_num)
    (fun n _ => hb_bnd X c n)
  exact hmain.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))

set_option maxHeartbeats 800000 in
private lemma minor_S3_gen :
    ∀ᶠ X : ℕ in atTop,
      ∀ (P₁ D_ros D_b wM3 : ℕ)
        (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
        5 ≤ P₁ →
        (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (P₁ : ℝ) →
        P₁ ≤ wM3 →
        wM3 ≤ CompactCramer.ChenBridge.chen10_wM3 (2 * X) →
        0 < D_ros →
        D_ros ≤ CompactCramer.ChenBridge.chen10_D (2 * X) →
        D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) →
        (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
        Pairwise (fun j k => Disjoint (P j) (P k)) →
        (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
          ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
        ∀ (L_low U_hi c : ℕ) (α : ℝ),
          ¬ CompactCramer.ChenBridge.IsMajorArc X α →
          c ∈ CompactCramer.R18 →
          CompactCramer.ChenBridge.L_cut X ≤ L_low →
          L_low ≤ U_hi → U_hi ≤ 2 * X →
          ‖∑ k ∈ Finset.range (CompactCramer.ChenBridge.chen10_e3_K (2 * X)),
            ∑ p ∈ Finset.Ioc L_low U_hi,
              if Nat.ModEq 18 p c then
                (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
                  if m * n = p + 2 then
                    (CompactCramer.ChenBridge.chen10_e3_a (2 * X) k m : ℂ) *
                    (CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k n : ℂ) *
                      ((CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                        ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
                          if d ∣ p then
                            MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                              (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
                          else 0 : ℝ) : ℂ)
                  else 0) * Ex (α * (p : ℝ))
              else 0‖ ≤
            (X : ℝ) ^ (1 - 56 / 1000000 : ℝ) := by
  have hp := Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_params_eventually 1 zero_lt_one
  have hpolyK := log_pow_le_rpow_ev (1000 : ℝ) 1 (1 / 1000000 : ℝ) (by norm_num)
  filter_upwards [minor_arc_bilinear_primeShift_16, hp, hpolyK, eventually_ge_atTop (100 : ℕ)] with
      X hps_X hpX hpolyKX hX100
  intro P₁ D_ros D_b wM3 ι instF instD P r hP1_5 hP1_lb hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
    hP_elem hDisj hchoices L_low U_hi c α hmin hcR18 hLcut hLU hU2X
  rcases hpX with ⟨_, hP1_z, hz_Pcut, hPcut_y, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPm_y, _⟩
  let y := Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_root (2 * X)
  let z := Task73ba2e7b574_base_proof.Section3MinorArcs.chen10_z (2 * X)
  let A_lo := z * y - 1
  let A_hi := 2 * X
  let B_lo := y
  let B_hi := 2 * X
  have hPm1 : (1 : ℝ) ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 :=
    one_le_pow₀ (by
      unfold Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 4 * X)) (by norm_num))
  have hy2 : 2 ≤ y := by
    have : (2 : ℝ) ≤ (y : ℝ) := by linarith
    exact_mod_cast this
  have hz2 : 2 ≤ z := by omega
  have hzy_ge4 : 4 ≤ z * y := by nlinarith
  have hPm_Alo : 32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤ (A_lo : ℝ) / 2 := by
    have hcast : (A_lo : ℝ) = ((z * y : ℕ) : ℝ) - 1 := by
      dsimp [A_lo]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hyz : (y : ℝ) ≤ ((z * y : ℕ) : ℝ) - 1 := by
      push_cast
      have hz2r : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
      have hy2r : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
      nlinarith
    linarith
  have hA1 : 1 ≤ A_lo := by omega
  have hzy_le : z * y ≤ 2 * X := by
    have hz_le : (z : ℝ) ≤ ((2 * X : ℕ) : ℝ) ^ (1 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hy_le : (y : ℝ) ≤ ((2 * X : ℕ) : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have h2X1 : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    have h2X_pos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by linarith
    have hz2_le : (z : ℝ) ≤ 2 * ((2 * X : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2X1 (by norm_num)
      linarith
    have hprod : (z : ℝ) * (y : ℝ) ≤ 2 * ((2 * X : ℕ) : ℝ) ^ (11 / 24 : ℝ) := by
      calc (z : ℝ) * (y : ℝ) ≤ (2 * ((2 * X : ℕ) : ℝ) ^ (1 / 8 : ℝ)) * ((2 * X : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by gcongr
        _ = 2 * (((2 * X : ℕ) : ℝ) ^ (1 / 8 : ℝ) * ((2 * X : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = 2 * ((2 * X : ℕ) : ℝ) ^ (11 / 24 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
    have h2_le : (2 : ℝ) ≤ ((2 * X : ℕ) : ℝ) ^ (13 / 24 : ℝ) := by
      have h100 : (100 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 100 ≤ 2 * X)
      have h10 : (2 : ℝ) ≤ (100 : ℝ) ^ (13 / 24 : ℝ) := by
        calc (2 : ℝ) ≤ (100 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (100 : ℝ) ^ (13 / 24 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h10.trans (Real.rpow_le_rpow (by norm_num) h100 (by norm_num))
    have hle2X : (z : ℝ) * (y : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by
      calc (z : ℝ) * (y : ℝ) ≤ 2 * ((2 * X : ℕ) : ℝ) ^ (11 / 24 : ℝ) := hprod
        _ ≤ ((2 * X : ℕ) : ℝ) ^ (13 / 24 : ℝ) * ((2 * X : ℕ) : ℝ) ^ (11 / 24 : ℝ) := by gcongr
        _ = ((2 * X : ℕ) : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
        _ = ((2 * X : ℕ) : ℝ) := Real.rpow_one _
    exact_mod_cast hle2X
  have hA_le : A_lo ≤ A_hi := by dsimp [A_lo, A_hi]; omega
  have hB_le : B_lo ≤ B_hi := by
    have hy_le : y ≤ z * y := Nat.le_mul_of_pos_left y (by omega)
    dsimp [B_lo, B_hi]; exact hy_le.trans hzy_le
  let w_p : ℕ → ℝ := fun p =>
    CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
      ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
        if d ∣ p then
          MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
            (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
        else 0
  have hk_bnd : ∀ k ∈ Finset.range (CompactCramer.ChenBridge.chen10_e3_K (2 * X)),
      ‖∑ p ∈ Finset.Ioc L_low U_hi,
        if Nat.ModEq 18 p c then
          (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
            if m * n = p + 2 then
              (CompactCramer.ChenBridge.chen10_e3_a (2 * X) k m : ℂ) *
              (CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k n : ℂ) * (w_p p : ℂ)
            else 0) * Ex (α * (p : ℝ))
        else 0‖ ≤ (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
    intro k _
    have hsum_eq :
        (∑ p ∈ Finset.Ioc L_low U_hi,
          if Nat.ModEq 18 p c then
            (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
              if m * n = p + 2 then
                (CompactCramer.ChenBridge.chen10_e3_a (2 * X) k m : ℂ) *
                (CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k n : ℂ) * (w_p p : ℂ)
              else 0) * Ex (α * (p : ℝ))
          else 0) =
        ∑ p ∈ Finset.Ioc L_low U_hi,
          if Nat.ModEq 18 p c then
            (∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
              if m * n = p + 2 then
                (CompactCramer.ChenBridge.chen10_e3_a (2 * X) k m : ℂ) *
                (CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k n : ℂ) * (w_p p : ℂ)
              else 0) * Ex (α * (p : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hc
      · congr 1
        have hsubA : Finset.Ioc A_lo A_hi ⊆ Finset.Ioc 0 (2 * X) := Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
        have hzero_m : ∀ m ∈ Finset.Ioc 0 (2 * X) \ Finset.Ioc A_lo A_hi,
            (∑ n ∈ Finset.Ioc 0 (2 * X),
              if m * n = p + 2 then
                (CompactCramer.ChenBridge.chen10_e3_a (2 * X) k m : ℂ) *
                (CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k n : ℂ) * (w_p p : ℂ)
              else 0) = 0 := by
          intro m hm
          have hza : CompactCramer.ChenBridge.chen10_e3_a (2 * X) k m = 0 := by
            dsimp [CompactCramer.ChenBridge.chen10_e3_a]
            rw [if_neg]; rintro ⟨p₁, p₂, _, _, hp1, _, hp2, _, rfl⟩
            rw [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc] at hm
            have hV_ge : y ≤ CompactCramer.ChenBridge.chen10_e3_V y k := by
              dsimp [CompactCramer.ChenBridge.chen10_e3_V]
              have h1 : (1 : ℝ) ≤ (201 / 200 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              have : (y : ℝ) ≤ (y : ℝ) * (201 / 200 : ℝ) ^ k := le_mul_of_one_le_right (by positivity) h1
              exact Nat.le_floor this
            have hp2_ge : y < p₂ := lt_of_le_of_lt hV_ge hp2
            have hprod_ge : z * y ≤ p₁ * p₂ := Nat.mul_le_mul hp1 hp2_ge.le
            exact hm.2 ⟨by omega, hm.1.2⟩
          exact Finset.sum_eq_zero fun n _ => by split_ifs <;> simp [hza]
        rw [← Finset.sum_sdiff hsubA, Finset.sum_eq_zero hzero_m, zero_add]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsubB : Finset.Ioc B_lo B_hi ⊆ Finset.Ioc 0 (2 * X) := Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
        have hzero_n : ∀ n ∈ Finset.Ioc 0 (2 * X) \ Finset.Ioc B_lo B_hi,
            (if m * n = p + 2 then
              (CompactCramer.ChenBridge.chen10_e3_a (2 * X) k m : ℂ) *
              (CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k n : ℂ) * (w_p p : ℂ)
            else 0) = 0 := by
          intro n hn
          have hzb : CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k n = 0 := by
            dsimp [CompactCramer.ChenBridge.chen10_e3_b]
            rw [if_neg]; rintro ⟨_, _, hgt⟩
            rw [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc] at hn
            have hy_lt : y < n / CompactCramer.sOf c := lt_of_le_of_lt (le_max_left _ _) hgt
            have : n / CompactCramer.sOf c ≤ n := Nat.div_le_self _ _
            exact hn.2 ⟨lt_of_lt_of_le hy_lt this, hn.1.2⟩
          split_ifs <;> simp [hzb]
        rw [← Finset.sum_sdiff hsubB, Finset.sum_eq_zero hzero_n, zero_add]
      · rfl
    rw [hsum_eq]
    exact hps_X P₁ D_ros D_b wM3 ι P r hP1_5 hP1_lb hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
      hP_elem hDisj hchoices L_low U_hi A_lo A_hi B_lo B_hi c α
      (CompactCramer.ChenBridge.chen10_e3_a (2 * X) k) (CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k)
      hmin hcR18 hLcut hLU hU2X hA1 hA_le le_rfl (by omega) hB_le le_rfl hPm_Alo hPm_y
      (fun m _ => by dsimp [CompactCramer.ChenBridge.chen10_e3_a]; split_ifs <;> norm_num)
      (fun n _ => by dsimp [CompactCramer.ChenBridge.chen10_e3_b]; split_ifs <;> norm_num)
  have hK_le : (CompactCramer.ChenBridge.chen10_e3_K (2 * X) : ℝ) ≤ (X : ℝ) ^ (2 / 1000000 : ℝ) := by
    have hlog201 : (1 / 300 : ℝ) ≤ Real.log (201 / 200 : ℝ) := by
      have h1 : (201 / 200 : ℝ) ≥ Real.exp (1 / 300 : ℝ) := by
        have hneg : 1 - (1 / 300 : ℝ) ≤ Real.exp (-(1 / 300 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 300 : ℝ))]
        rw [Real.exp_neg] at hneg
        have hpos : 0 < Real.exp (1 / 300 : ℝ) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right hneg hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      rw [← Real.log_exp (1 / 300 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have hlog_pos : 0 < Real.log (201 / 200 : ℝ) := lt_of_lt_of_le (by norm_num) hlog201
    have h2X_add : ((2 * X : ℕ) : ℝ) + 2 ≤ 4 * (X : ℝ) := by push_cast; linarith [show (2 : ℝ) ≤ (X : ℝ) by exact_mod_cast (by omega : 2 ≤ X)]
    have hlog_num : Real.log (((2 * X : ℕ) : ℝ) + 2) ≤ Real.log (2 * (X : ℝ)) + 1 := by
      calc Real.log (((2 * X : ℕ) : ℝ) + 2) ≤ Real.log (4 * (X : ℝ)) :=
            Real.log_le_log (by positivity) h2X_add
        _ = Real.log 2 + Real.log (2 * (X : ℝ)) := by
            rw [show 4 * (X : ℝ) = 2 * (2 * (X : ℝ)) by ring, Real.log_mul (by norm_num) (by positivity)]
        _ ≤ Real.log (2 * (X : ℝ)) + 1 := by linarith [Real.log_two_lt_d9]
    have hK_r : (CompactCramer.ChenBridge.chen10_e3_K (2 * X) : ℝ) ≤
        300 * (Real.log (2 * (X : ℝ)) + 1) + 2 := by
      dsimp [CompactCramer.ChenBridge.chen10_e3_K]
      push_cast
      have hcl : (Nat.ceil (Real.log (((2 * X : ℕ) : ℝ) + 2) / Real.log (201 / 200)) : ℝ) ≤
          Real.log (((2 * X : ℕ) : ℝ) + 2) / Real.log (201 / 200) + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by push_cast; linarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast (by omega : 1 ≤ X)])) hlog_pos.le)).le
      have hdiv : Real.log (((2 * X : ℕ) : ℝ) + 2) / Real.log (201 / 200) ≤
          300 * (Real.log (2 * (X : ℝ)) + 1) := by
        have hlog_nn : 0 ≤ Real.log (2 * (X : ℝ)) + 1 := by
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * X))]
        rw [div_le_iff₀ hlog_pos]
        nlinarith
      have hcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; rfl
      rw [hcast] at hcl hdiv
      linarith
    have h1 : 300 * (Real.log (2 * (X : ℝ)) + 1) + 2 ≤ 1000 * (Real.log (2 * (X : ℝ)) + 1) ^ 1 := by
      have hlog_ge : 1 ≤ Real.log (2 * (X : ℝ)) + 1 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * X))]
      simp only [pow_one]; linarith
    have h2 : (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) ≤ (X : ℝ) ^ (2 / 1000000 : ℝ) := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have h2le : (2 : ℝ) ^ (1 / 1000000 : ℝ) ≤ (X : ℝ) ^ (1 / 1000000 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X)) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hX_pos.le]
      calc (2 : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ)
          ≤ (X : ℝ) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 / 1000000 : ℝ) := by gcongr
        _ = (X : ℝ) ^ (2 / 1000000 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact hK_r.trans (h1.trans (hpolyKX.trans h2))
  calc _ ≤ ∑ k ∈ Finset.range (CompactCramer.ChenBridge.chen10_e3_K (2 * X)),
          (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hk_bnd)
    _ = (CompactCramer.ChenBridge.chen10_e3_K (2 * X) : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X : ℝ) ^ (2 / 1000000 : ℝ) * (X : ℝ) ^ (1 - 58 / 1000000 : ℝ) := by gcongr
    _ = (X : ℝ) ^ (1 - 56 / 1000000 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; norm_num

/-! ## Part 4: Closing `Step4ExtraInputs.minor_sieved_prime19_minusTwo` via Vaughan's identity -/

private lemma norm_sum_Ex_ap_Ioc_le (α : ℝ) (M r L U : ℕ) (hM : 0 < M) :
    ‖∑ n ∈ (Finset.Ioc L U).filter (fun n => n % M = r), Ex (α * (n : ℝ))‖ ≤
      OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / (M : ℝ) + 1)
        (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (M : ℝ))) := by
  by_cases hne : ((Finset.Ioc L U).filter (fun n => n % M = r)).Nonempty
  · by_cases hr : r < M
    · let t_lo := (L + M - r) / M
      let t_hi := (U - r) / M
      have hbi : (Finset.Ioc L U).filter (fun n => n % M = r) =
          (Finset.Icc t_lo t_hi).image (fun t => r + M * t) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hLn, hnU⟩, hmod⟩
          refine ⟨n / M, ⟨?_, ?_⟩, ?_⟩
          · dsimp [t_lo]
            have hn_eq : n = r + M * (n / M) := by
              have := (Nat.div_add_mod n M).symm; rw [hmod] at this; omega
            have h1 : L + M - r < M * (n / M + 1) := by rw [Nat.mul_succ]; omega
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr (by rw [mul_comm]; exact h1))
          · dsimp [t_hi]
            have : M * (n / M) ≤ U - r := by
              have := (Nat.div_add_mod n M).symm; rw [hmod] at this; omega
            exact Nat.le_div_iff_mul_le hM |>.mpr (by rw [mul_comm]; exact this)
          · have := Nat.div_add_mod n M; rw [hmod] at this; omega
        · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
          have hmod : (r + M * t) % M = r := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
          have ht_hi_le : M * t ≤ U - r := by
            have := Nat.mul_le_mul_left M ht2
            exact this.trans (Nat.mul_div_le (U - r) M)
          have hU_ge_r : r ≤ U := by
            obtain ⟨n0, hn0⟩ := hne
            have h0 := Finset.mem_filter.mp hn0
            have h0' := Finset.mem_Ioc.mp h0.1
            have : n0 % M ≤ n0 := Nat.mod_le _ _
            omega
          have hL_lt : L < r + M * t := by
            have hmul : L + M - r < M * t + M := by
              have hdiv : L + M - r < M * (t_lo + 1) := by
                dsimp [t_lo]; exact Nat.lt_mul_div_succ _ hM
              have hle : M * (t_lo + 1) ≤ M * (t + 1) := Nat.mul_le_mul_left M (by omega)
              have heq : M * (t + 1) = M * t + M := Nat.mul_succ M t
              omega
            omega
          exact ⟨⟨hL_lt, by omega⟩, hmod⟩
      have hinj : Set.InjOn (fun t => r + M * t) (Finset.Icc t_lo t_hi : Set ℕ) := by
        intro t₁ _ t₂ _ h
        exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)
      rw [hbi, Finset.sum_image hinj]
      let K := (Finset.Icc t_lo t_hi).card
      have hK_le : (K : ℝ) ≤ (U : ℝ) / (M : ℝ) + 1 := by
        have hK_nat : K ≤ t_hi + 1 := by
          dsimp [K]; rw [Nat.card_Icc]; exact Nat.sub_le (t_hi + 1) t_lo
        have hth : (t_hi : ℝ) ≤ (U : ℝ) / (M : ℝ) := by
          dsimp [t_hi]
          exact (Nat.cast_div_le (m := U - r) (n := M)).trans
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le U r) (by positivity))
        have hcast : (K : ℝ) ≤ (t_hi : ℝ) + 1 := by exact_mod_cast hK_nat
        linarith
      have hK_eq : ∑ t ∈ Finset.Icc t_lo t_hi, Ex (α * ((r + M * t : ℕ) : ℝ)) =
          ∑ j ∈ Finset.range K,
            OAI.Problem337.RealPhase.phase ((α * (M : ℝ)) * ((t_lo : ℝ) + (j : ℝ)) + α * (r : ℝ)) := by
        have hIcc : Finset.Icc t_lo t_hi = (Finset.range K).image (fun j => t_lo + j) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          dsimp [K]; rw [Nat.card_Icc]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨t - t_lo, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold Ex OAI.Problem337.RealPhase.phase
        congr 1; push_cast; ring
      rw [hK_eq]
      exact (OAI.Problem337.RealPhase.norm_sum_shift_phase_le_envelope
          (α * (M : ℝ)) (α * (r : ℝ)) (t_lo : ℝ) K).trans
        (OAI.Problem337.RealTypeI.geometric_envelope_le_truncated_real
          (α * (M : ℝ)) K ((U : ℝ) / (M : ℝ) + 1) hK_le)
    · have hemp : (Finset.Ioc L U).filter (fun n => n % M = r) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        have hlt := Nat.mod_lt n hM
        have heq := (Finset.mem_filter.mp hn).2
        omega
      rw [hemp, Finset.sum_empty, norm_zero]
      exact OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
        (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
    exact OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
      (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)

private lemma norm_sum_w_ap_bound (α : ℝ) (s c m d_b L U : ℕ)
    (hs : s = 1 ∨ s = 3) (hm : 0 < m) (hd : 0 < d_b) (hcop18 : Nat.Coprime 18 d_b)
    (hL : 2 ≤ L) :
    ‖∑ n ∈ Finset.Ioc L U,
        if (s * (m * n) - 2) ≡ c [MOD 18] ∧ d_b ∣ (s * (m * n) - 2) then
          Ex (α * ((s * (m * n) - 2 : ℕ) : ℝ))
        else 0‖ ≤
      18 * OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1)
        (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) := by
  have hs_pos : 0 < s := by omega
  have hM_pos : 0 < 18 * d_b := by omega
  have hEx_shift : ∀ n ∈ Finset.Ioc L U,
      Ex (α * ((s * (m * n) - 2 : ℕ) : ℝ)) =
        Ex (-2 * α) * Ex ((α * ((s * m : ℕ) : ℝ)) * (n : ℝ)) := by
    intro n hn
    have hn_ge2 : 2 ≤ s * (m * n) := by
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      calc 2 = 1 * (1 * 2) := by norm_num
        _ ≤ s * (m * n) := Nat.mul_le_mul hs_pos (Nat.mul_le_mul hm hn2)
    have hcast : ((s * (m * n) - 2 : ℕ) : ℝ) = ((s * m : ℕ) : ℝ) * (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn_ge2]; push_cast; ring
    rw [hcast, show α * (((s * m : ℕ) : ℝ) * (n : ℝ) - 2) = -2 * α + (α * ((s * m : ℕ) : ℝ)) * (n : ℝ) by ring]
    exact Ex_add _ _
  -- Check if there is any solution at all; if not, sum is 0.
  by_cases hcop_smd : Nat.Coprime (s * m) d_b
  · -- For each `r ∈ range (18 * d_b)` satisfying the congruence, `r mod d_b` is unique!
    let R_sol := (Finset.range (18 * d_b)).filter (fun r =>
      (s * (m * r)) % 18 = (c + 2) % 18 ∧ (s * (m * r)) % d_b = 2 % d_b)
    have hR_card : R_sol.card ≤ 18 := by
      have hinj : Set.InjOn (fun r => r % 18) (R_sol : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have h1 := Finset.mem_filter.mp hr₁
        have h2 := Finset.mem_filter.mp hr₂
        have hlt1 := Finset.mem_range.mp h1.1
        have hlt2 := Finset.mem_range.mp h2.1
        have h18 : r₁ ≡ r₂ [MOD 18] := heq
        have hd_mul : (s * m) * r₁ ≡ (s * m) * r₂ [MOD d_b] := by
          change ((s * m) * r₁) % d_b = ((s * m) * r₂) % d_b
          rw [mul_assoc, mul_assoc, h1.2.2, h2.2.2]
        have hd_r : r₁ ≡ r₂ [MOD d_b] := Nat.ModEq.cancel_left_of_coprime hcop_smd.symm hd_mul
        have h18d : r₁ ≡ r₂ [MOD 18 * d_b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop18).mp ⟨h18, hd_r⟩
        change r₁ % (18 * d_b) = r₂ % (18 * d_b) at h18d
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h18d
      calc R_sol.card = (R_sol.image (fun r => r % 18)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 18).card := Finset.card_le_card fun x hx => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Nat.mod_lt r (by decide))
        _ = 18 := Finset.card_range 18
    have hcond_iff : ∀ n ∈ Finset.Ioc L U,
        ((s * (m * n) - 2) ≡ c [MOD 18] ∧ d_b ∣ (s * (m * n) - 2)) ↔ n % (18 * d_b) ∈ R_sol := by
      intro n hn
      have hn_ge2 : 2 ≤ s * (m * n) := by
        have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        calc 2 = 1 * (1 * 2) := by norm_num
          _ ≤ s * (m * n) := Nat.mul_le_mul hs_pos (Nat.mul_le_mul hm hn2)
      have h18_iff : (s * (m * n) - 2) ≡ c [MOD 18] ↔ (s * (m * (n % (18 * d_b)))) % 18 = (c + 2) % 18 := by
        have hmod18 : n % (18 * d_b) ≡ n [MOD 18] :=
          (Nat.mod_modEq n (18 * d_b)).of_dvd (dvd_mul_right 18 d_b)
        have hsm : s * (m * (n % (18 * d_b))) ≡ s * (m * n) [MOD 18] :=
          (hmod18.mul_left m).mul_left s
        change (s * (m * n) - 2) % 18 = c % 18 ↔ _
        have hstep : (s * (m * n) - 2) % 18 = c % 18 ↔ (s * (m * n)) % 18 = (c + 2) % 18 := by
          have : s * (m * n) = (s * (m * n) - 2) + 2 := by omega
          constructor <;> intro h <;> omega
        rw [hstep, show (s * (m * (n % (18 * d_b)))) % 18 = (s * (m * n)) % 18 from hsm]
      have hd_iff : d_b ∣ (s * (m * n) - 2) ↔ (s * (m * (n % (18 * d_b)))) % d_b = 2 % d_b := by
        have hmodd : n % (18 * d_b) ≡ n [MOD d_b] :=
          (Nat.mod_modEq n (18 * d_b)).of_dvd (dvd_mul_left d_b 18)
        have hsm : s * (m * (n % (18 * d_b))) ≡ s * (m * n) [MOD d_b] :=
          (hmodd.mul_left m).mul_left s
        rw [show (s * (m * (n % (18 * d_b)))) % d_b = (s * (m * n)) % d_b from hsm]
        constructor
        · rintro ⟨k, hk⟩
          have : s * (m * n) = d_b * k + 2 := by omega
          rw [this, Nat.mul_add_mod]
        · intro h
          have : (s * (m * n) - 2) % d_b = 0 := by
            have h1 : s * (m * n) = (s * (m * n) - 2) + 2 := by omega
            have h2 := Nat.modEq_iff_dvd.mp (show s * (m * n) ≡ 2 [MOD d_b] from h)
            have h3 : (d_b : ℤ) ∣ ((s * (m * n) - 2 : ℕ) : ℤ) := by
              have : ((s * (m * n) - 2 : ℕ) : ℤ) = (s * (m * n) : ℤ) - 2 := by
                rw [Nat.cast_sub hn_ge2]; simp
              rw [this]; exact dvd_neg.mp (by simpa using h2)
            exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp h3)
          exact Nat.dvd_of_mod_eq_zero this
      simp only [R_sol, Finset.mem_filter, Finset.mem_range, Nat.mod_lt n hM_pos, true_and]
      exact and_congr h18_iff hd_iff
    have hsplit :
        (∑ n ∈ Finset.Ioc L U,
          if (s * (m * n) - 2) ≡ c [MOD 18] ∧ d_b ∣ (s * (m * n) - 2) then
            Ex (α * ((s * (m * n) - 2 : ℕ) : ℝ))
          else 0) =
        Ex (-2 * α) * ∑ r ∈ R_sol,
          ∑ n ∈ (Finset.Ioc L U).filter (fun n => n % (18 * d_b) = r),
            Ex ((α * ((s * m : ℕ) : ℝ)) * (n : ℝ)) := by
      rw [Finset.mul_sum]
      have hdisj : (R_sol : Set ℕ).PairwiseDisjoint (fun r => (Finset.Ioc L U).filter (fun n => n % (18 * d_b) = r)) := by
        intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcov : (Finset.Ioc L U).filter (fun n => (s * (m * n) - 2) ≡ c [MOD 18] ∧ d_b ∣ (s * (m * n) - 2)) =
          R_sol.biUnion (fun r => (Finset.Ioc L U).filter (fun n => n % (18 * d_b) = r)) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · intro ⟨hn, hcond⟩
          exact ⟨n % (18 * d_b), (hcond_iff n hn).mp hcond, hn, rfl⟩
        · rintro ⟨r, hr, hn, rfl⟩
          exact ⟨hn, (hcond_iff n hn).mpr hr⟩
      rw [← Finset.sum_filter, hcov, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => hEx_shift n (Finset.mem_filter.mp hn).1
    rw [hsplit, norm_mul, norm_Ex, one_mul]
    calc _ ≤ ∑ r ∈ R_sol,
            ‖∑ n ∈ (Finset.Ioc L U).filter (fun n => n % (18 * d_b) = r),
              Ex ((α * ((s * m : ℕ) : ℝ)) * (n : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ R_sol,
            OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1)
              (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun r _ => by
            have h := norm_sum_Ex_ap_Ioc_le (α * ((s * m : ℕ) : ℝ)) (18 * d_b) r L U hM_pos
            have heq : α * ((s * m : ℕ) : ℝ) * ((18 * d_b : ℕ) : ℝ) =
                α * ((s * m * (18 * d_b) : ℕ) : ℝ) := by push_cast; ring
            rwa [heq] at h
      _ = (R_sol.card : ℝ) * OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1)
            (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 18 * _ := by
          have hnn : 0 ≤ OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1)
              (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) :=
            OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
              (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)
          gcongr; exact_mod_cast hR_card
  · -- Not coprime: `g = gcd (s * m) d_b > 1` divides `d_b` (which is coprime to 18, hence odd!),
    -- so `g` cannot divide `2`, hence NO `n` satisfies `d_b ∣ s * (m * n) - 2`!
    have hzero : (∑ n ∈ Finset.Ioc L U,
        if (s * (m * n) - 2) ≡ c [MOD 18] ∧ d_b ∣ (s * (m * n) - 2) then
          Ex (α * ((s * (m * n) - 2 : ℕ) : ℝ))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [if_neg]; rintro ⟨_, hdvd⟩
      have hn_ge2 : 2 ≤ s * (m * n) := by
        have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        calc 2 = 1 * (1 * 2) := by norm_num
          _ ≤ s * (m * n) := Nat.mul_le_mul hs_pos (Nat.mul_le_mul hm hn2)
      set g := Nat.gcd (s * m) d_b
      have hg1 : g ≠ 1 := hcop_smd
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
      have hg_d : g ∣ d_b := Nat.gcd_dvd_right _ _
      have hg_sm : g ∣ s * m := Nat.gcd_dvd_left _ _
      have hg_smn : g ∣ s * (m * n) := by
        rw [← mul_assoc]; exact hg_sm.trans (dvd_mul_right _ _)
      have hg_sub : g ∣ s * (m * n) - 2 := hg_d.trans hdvd
      have hg_2 : g ∣ 2 := by
        have hadd : (s * (m * n) - 2) + 2 = s * (m * n) := by omega
        exact (Nat.dvd_add_right hg_sub).mp (hadd ▸ hg_smn)
      have hg_eq2 : g = 2 := by
        have := Nat.le_of_dvd (by decide) hg_2; omega
      have h2_d : 2 ∣ d_b := hg_eq2 ▸ hg_d
      have h2_18 : 2 ∣ 18 := by decide
      have : 2 ∣ Nat.gcd 18 d_b := Nat.dvd_gcd h2_18 h2_d
      rw [hcop18] at this
      omega
    rw [hzero, norm_zero]
    have hnn : 0 ≤ OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1)
        (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) :=
      OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
        (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)
    positivity

set_option maxHeartbeats 1600000 in
private lemma minor_sieved_vonMangoldt_minusTwo_Ioc :
    ∀ᶠ X : ℕ in atTop,
      ∀ (D_b P₁ L_low U_hi c s : ℕ) (B_set : Finset ℕ) (w_b : ℕ → ℝ) (α : ℝ),
        ¬ CompactCramer.ChenBridge.IsMajorArc X α →
        c ∈ CompactCramer.R18 →
        (s = 1 ∨ s = 3) →
        CompactCramer.ChenBridge.L_cut X / 4 ≤ L_low →
        L_low ≤ U_hi →
        s * U_hi ≤ 2 * X →
        0 < D_b →
        5 ≤ P₁ →
        (D_b : ℝ) ≤ (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) →
        (∀ d_b ∈ B_set, 1 ≤ d_b ∧ d_b ≤ D_b ∧ ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < P₁) →
        (∀ d_b ∈ B_set, |w_b d_b| ≤ 1) →
        ‖∑ q ∈ Finset.Ioc L_low U_hi,
            if (s * q - 2) ≡ c [MOD 18] then
              (ArithmeticFunction.vonMangoldt q : ℂ) *
                ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
                Ex (α * ((s * q - 2 : ℕ) : ℝ))
            else 0‖ ≤ (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
  have hmod18 := Task73ba2e7b574_base_proof.Section3MinorArcs.minor_arc_bilinear_mod18_caseA_minusTwo 0
  obtain ⟨C_τ, hC_τ, hτ_all⟩ := Task73ba2e7b574_base_proof.divisor_card_le_rpow (1 / 1000000 : ℝ) (by norm_num)
  have hpoly4 := log_pow_le_rpow_ev (1000000 * (C_τ + 1) ^ 2) 4 (1 / 1000000 : ℝ) (by norm_num)
  have hL_vs_U := rpow_ev_ge_impl (100 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)
  have hU_vs_Pm := rpow_ev_ge_impl (2048 : ℝ) (by norm_num : (0 : ℝ) < 1 / 20)
  have hQ_ev := Task73ba2e7b574_base_proof.ev_rpow_ge_const (by norm_num : (0 : ℝ) < 1 / 1000) (1000 : ℝ)
  have hX_gap := Task73ba2e7b574_base_proof.ev_rpow_ge_const (by norm_num : (0 : ℝ) < 1 / 1000000) (100000 : ℝ)
  filter_upwards [hmod18, hpoly4, hL_vs_U, hU_vs_Pm, hQ_ev, hX_gap, eventually_ge_atTop (10000 : ℕ)] with
      X hmod18_X hpoly4X hLU_ev hUPm_ev hQ_X hXgap hX10000
  intro D_b P₁ L_low U_hi c s B_set w_b α hmin hcR18 hs hLcut hLU hsU hDb_pos hP1_5 hDb_le hB_cond hw_b
  have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
  have h2X1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hs_pos : 0 < s := by omega
  have hU2X : U_hi ≤ 2 * X := by nlinarith
  let U : ℕ := Nat.floor ((2 * (X : ℝ)) ^ (1 / 10 : ℝ))
  have hU_le : (U : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hU_ge : (2 * (X : ℝ)) ^ (1 / 10 : ℝ) / 2 ≤ (U : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((2 * (X : ℝ)) ^ (1 / 10 : ℝ))
    have : (2 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 10 : ℝ) := by linarith
    linarith
  have hU_pos : 2 ≤ U := by
    have : (50 : ℝ) ≤ (U : ℝ) := by linarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (U : ℝ))
  have hU_lt_L : U < L_low := by
    have hLcut_r : (2 * (X : ℝ)) ^ (99 / 100 : ℝ) - 1 ≤ (CompactCramer.ChenBridge.L_cut X : ℝ) := by
      dsimp [CompactCramer.ChenBridge.L_cut]
      have := Nat.lt_floor_add_one ((2 * (X : ℝ)) ^ (99 / 100 : ℝ)); linarith
    have h99_vs_10 : 8 * (2 * (X : ℝ)) ^ (1 / 10 : ℝ) + 8 ≤ (2 * (X : ℝ)) ^ (99 / 100 : ℝ) := by
      have h89 : (100 : ℝ) ≤ (2 * (X : ℝ)) ^ (89 / 100 : ℝ) :=
        hLU_ev.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num))
      have h10 : (100 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 10 : ℝ) := hLU_ev
      have hprod : (2 * (X : ℝ)) ^ (89 / 100 : ℝ) * (2 * (X : ℝ)) ^ (1 / 10 : ℝ) = (2 * (X : ℝ)) ^ (99 / 100 : ℝ) := by
        rw [← Real.rpow_add h2X_pos]; norm_num
      nlinarith
    have hL_div : ((CompactCramer.ChenBridge.L_cut X / 4 : ℕ) : ℝ) ≥ (CompactCramer.ChenBridge.L_cut X : ℝ) / 4 - 1 := by
      have := Nat.div_add_mod (CompactCramer.ChenBridge.L_cut X) 4
      have hmod := Nat.mod_lt (CompactCramer.ChenBridge.L_cut X) (by decide : 0 < 4)
      have hcast : 4 * ((CompactCramer.ChenBridge.L_cut X / 4 : ℕ) : ℝ) + ((CompactCramer.ChenBridge.L_cut X % 4 : ℕ) : ℝ) =
          (CompactCramer.ChenBridge.L_cut X : ℝ) := by exact_mod_cast this
      have hm : ((CompactCramer.ChenBridge.L_cut X % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : CompactCramer.ChenBridge.L_cut X % 4 ≤ 3)
      linarith
    have hL_r : (U : ℝ) < (L_low : ℝ) := by
      have hle : ((CompactCramer.ChenBridge.L_cut X / 4 : ℕ) : ℝ) ≤ (L_low : ℝ) := by exact_mod_cast hLcut
      linarith
    exact_mod_cast hL_r
  let w : ℕ → ℂ := fun q =>
    if (s * q - 2) ≡ c [MOD 18] then
      ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
        Ex (α * ((s * q - 2 : ℕ) : ℝ))
    else 0
  let w' : ℕ → ℂ := fun q => if L_low < q then w q else 0
  have hLHS_eq :
      (∑ q ∈ Finset.Ioc L_low U_hi,
        if (s * q - 2) ≡ c [MOD 18] then
          (ArithmeticFunction.vonMangoldt q : ℂ) *
            ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
            Ex (α * ((s * q - 2 : ℕ) : ℝ))
        else 0) =
      OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w' Λ := by
    unfold OAI.Problem337.Vaughan.weightedSum
    have hsub : Finset.Ioc L_low U_hi ⊆ Finset.Ioc 0 U_hi := Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hLq : L_low < q := (Finset.mem_Ioc.mp hq).1
      dsimp [w', w]; rw [if_pos hLq]; split_ifs <;> ring
    · intro q hq hnot
      have hle : ¬ L_low < q := by
        intro hlt; exact hnot (Finset.mem_Ioc.mpr ⟨hlt, (Finset.mem_Ioc.mp hq).2⟩)
      dsimp [w']; rw [if_neg hle, mul_zero]
  rw [hLHS_eq, OAI.Problem337.Vaughan.weighted_identity (Finset.Ioc 0 U_hi) w' U U]
  -- Term 0: shortPart U Λ vanishes on `w'` since `U < L_low`!
  have hT0 : OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
      (OAI.Problem337.Vaughan.shortPart U Λ) = 0 := by
    unfold OAI.Problem337.Vaughan.weightedSum
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hqU : q ≤ U
    · have : ¬ L_low < q := by omega
      dsimp [w']; rw [if_neg this, mul_zero]
    · have : OAI.Problem337.Vaughan.shortPart U Λ q = 0 := by
        simp [OAI.Problem337.Vaughan.shortPart, hqU]
      simp [this]
  -- Common Type I bound via `minor_arc_dirichlet` + `first_typeI_bound` / `second_typeI_bound`
  have hQ_le_X : Task73ba2e7b574_base_proof.Section3MinorArcs.Q_width X ≤ X := by
    have h1 : (Task73ba2e7b574_base_proof.Section3MinorArcs.Q_width X : ℝ) ≤ (X : ℝ) ^ (17 / 10000 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (X : ℝ) ^ (17 / 10000 : ℝ) + 1 ≤ (X : ℝ) := by
      have hr : (X : ℝ) ^ (17 / 10000 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hsq : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have hge10 : (10 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 100 ≤ X)
        calc (10 : ℝ) = (100 : ℝ) ^ (1 / 2 : ℝ) := by
              rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) this (by norm_num)
      nlinarith
    exact_mod_cast h1.trans h2
  obtain ⟨q₀, a₀, hq0_gt, hq0_le, hcop_a0, happrox_a0, _⟩ :=
    Task73ba2e7b574_base_proof.Section3MinorArcs.minor_arc_dirichlet X (by omega) hQ_le_X α hmin
  have hq0_pos : 0 < q₀ := by
    have : 1 ≤ Task73ba2e7b574_base_proof.Section3MinorArcs.Q_arc X := Nat.ceil_pos.mpr (by positivity)
    omega
  have hcop18_db : ∀ d_b ∈ B_set, Nat.Coprime 18 d_b := fun d_b hd_b => by
    refine Nat.coprime_of_dvd fun p hp hp18 hpd => ?_
    have hp5 := (hB_cond d_b hd_b).2.2 p hpd hp
    have hp23 : p = 2 ∨ p = 3 := by
      have h18_eq : (18 : ℕ) = 2 * (3 * 3) := by norm_num
      rw [h18_eq] at hp18
      rcases hp.dvd_mul.mp hp18 with h2 | h9
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h2)
      · rcases hp.dvd_mul.mp h9 with h3 | h3 <;>
          exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3)
    omega
  let B_m : ℕ → ℝ := fun m =>
    ∑ d_b ∈ B_set,
      18 * OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U_hi / m : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1)
        (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ)))
  have hU2_lt_L : 2 * (U * U) < L_low := by
    have h2U2 : (2 * (U * U) : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by
      calc (2 * (U * U) : ℝ) ≤ 2 * ((2 * (X : ℝ)) ^ (1 / 10 : ℝ) * (2 * (X : ℝ)) ^ (1 / 10 : ℝ)) := by gcongr
        _ = 2 * (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
    have hLcut_r : (2 * (X : ℝ)) ^ (99 / 100 : ℝ) - 1 ≤ (CompactCramer.ChenBridge.L_cut X : ℝ) := by
      dsimp [CompactCramer.ChenBridge.L_cut]
      have := Nat.lt_floor_add_one ((2 * (X : ℝ)) ^ (99 / 100 : ℝ)); linarith
    have h79 : (100 : ℝ) ≤ (2 * (X : ℝ)) ^ (79 / 100 : ℝ) :=
      hLU_ev.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num))
    have h20 : (100 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) :=
      hLU_ev.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num))
    have hprod : (2 * (X : ℝ)) ^ (79 / 100 : ℝ) * (2 * (X : ℝ)) ^ (1 / 5 : ℝ) = (2 * (X : ℝ)) ^ (99 / 100 : ℝ) := by
      rw [← Real.rpow_add h2X_pos]; norm_num
    have hL_div : ((CompactCramer.ChenBridge.L_cut X / 4 : ℕ) : ℝ) ≥ (CompactCramer.ChenBridge.L_cut X : ℝ) / 4 - 1 := by
      have := Nat.div_add_mod (CompactCramer.ChenBridge.L_cut X) 4
      have hmod := Nat.mod_lt (CompactCramer.ChenBridge.L_cut X) (by decide : 0 < 4)
      have hcast : 4 * ((CompactCramer.ChenBridge.L_cut X / 4 : ℕ) : ℝ) + ((CompactCramer.ChenBridge.L_cut X % 4 : ℕ) : ℝ) =
          (CompactCramer.ChenBridge.L_cut X : ℝ) := by exact_mod_cast this
      have hm' : ((CompactCramer.ChenBridge.L_cut X % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : CompactCramer.ChenBridge.L_cut X % 4 ≤ 3)
      linarith
    have hle : ((CompactCramer.ChenBridge.L_cut X / 4 : ℕ) : ℝ) ≤ (L_low : ℝ) := by exact_mod_cast hLcut
    have hlt_r : ((2 * (U * U) : ℕ) : ℝ) < (L_low : ℝ) := by push_cast; nlinarith
    exact_mod_cast hlt_r
  have hBm_bnd : ∀ m ∈ Finset.Ioc 0 (U * U), ∀ K ≤ U_hi / m,
      ‖∑ n ∈ Finset.Ioc 0 K, w' (m * n)‖ ≤ B_m m := by
    intro m hm K hK
    have hm_pos : 0 < m := (Finset.mem_Ioc.mp hm).1
    have hm_le : m ≤ U * U := (Finset.mem_Ioc.mp hm).2
    have hLm2 : 2 ≤ L_low / m := Nat.le_div_iff_mul_le hm_pos |>.mpr (by nlinarith)
    have hrew : (∑ n ∈ Finset.Ioc 0 K, w' (m * n)) = ∑ n ∈ Finset.Ioc (L_low / m) K, w (m * n) := by
      by_cases hLK : L_low / m ≤ K
      · have hsub : Finset.Ioc (L_low / m) K ⊆ Finset.Ioc 0 K := Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hgt : L_low < m * n := by
            have := (Finset.mem_Ioc.mp hn).1
            rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm_pos).mp this
          dsimp [w']; rw [if_pos hgt]
        · intro n hn hnot
          have hle : m * n ≤ L_low := by
            by_contra hgt; push Not at hgt
            have : L_low / m < n := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [mul_comm]; exact hgt)
            exact hnot (Finset.mem_Ioc.mpr ⟨this, (Finset.mem_Ioc.mp hn).2⟩)
          dsimp [w']; rw [if_neg (by omega)]
      · rw [Finset.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hLK)), Finset.sum_empty]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnK : n ≤ K := (Finset.mem_Ioc.mp hn).2
        have hle : m * n ≤ L_low := by
          have : n ≤ L_low / m := by omega
          exact (Nat.mul_le_mul_left m this).trans (Nat.mul_div_le L_low m)
        dsimp [w']; rw [if_neg (by omega)]
    rw [hrew]
    have hswap_db : (∑ n ∈ Finset.Ioc (L_low / m) K, w (m * n)) =
        ∑ d_b ∈ B_set, (w_b d_b : ℂ) * ∑ n ∈ Finset.Ioc (L_low / m) K,
          if (s * (m * n) - 2) ≡ c [MOD 18] ∧ d_b ∣ (s * (m * n) - 2) then
            Ex (α * ((s * (m * n) - 2 : ℕ) : ℝ))
          else 0 := by
      have h1 : ∀ n ∈ Finset.Ioc (L_low / m) K,
          w (m * n) = ∑ d_b ∈ B_set, (w_b d_b : ℂ) *
            if (s * (m * n) - 2) ≡ c [MOD 18] ∧ d_b ∣ (s * (m * n) - 2) then
              Ex (α * ((s * (m * n) - 2 : ℕ) : ℝ))
            else 0 := fun n _ => by
        dsimp [w]
        by_cases h18 : (s * (m * n) - 2) ≡ c [MOD 18]
        · rw [if_pos h18, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d_b _ => ?_
          by_cases hd : d_b ∣ (s * (m * n) - 2) <;> simp [h18, hd]
        · rw [if_neg h18]; symm
          exact Finset.sum_eq_zero fun d_b _ => by simp [h18]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d_b _ => (Finset.mul_sum _ _ _).symm
    rw [hswap_db]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_b hd_b => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_sum_w_ap_bound α s c m d_b (L_low / m) K hs hm_pos
      (hB_cond d_b hd_b).1 (hcop18_db d_b hd_b) hLm2
    have hmono : (K : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1 ≤
        (U_hi / m : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1 := by
      gcongr
      exact (by exact_mod_cast hK : (K : ℝ) ≤ ((U_hi / m : ℕ) : ℝ)).trans Nat.cast_div_le
    have h2 := OAI.Problem337.RationalPhaseSpacing.truncatedInv_mono_cap hmono
      (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ)))
    calc |w_b d_b| * ‖_‖ ≤ 1 * (18 * _) := by
          gcongr; exact hw_b d_b hd_b; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = _ := one_mul _
  have hsum_Bm : ∀ A : ℕ, A ≤ U * U →
      (2 * Real.log (U_hi : ℝ)) * (∑ m ∈ Finset.Ioc 0 A, B_m m) ≤ (1 / 8 : ℝ) * (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
    intro A hAU2
    let K_max := 54 * A * D_b
    have hKmax_le_54 : K_max ≤ 54 * (2 * X) := by
      have hAD : (A : ℝ) * (D_b : ℝ) ≤ 2 * (X : ℝ) := by
        have hA_r : (A : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by
          calc (A : ℝ) ≤ (U : ℝ) * (U : ℝ) := by exact_mod_cast hAU2
            _ ≤ (2 * (X : ℝ)) ^ (1 / 10 : ℝ) * (2 * (X : ℝ)) ^ (1 / 10 : ℝ) := by gcongr
            _ = (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
        calc (A : ℝ) * (D_b : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by gcongr
          _ = (2 * (X : ℝ)) ^ ((1 / 5 : ℝ) + 16 / 10000) := by rw [← Real.rpow_add h2X_pos]
          _ ≤ (2 * (X : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
          _ = 2 * (X : ℝ) := Real.rpow_one _
      have : A * D_b ≤ 2 * X := by exact_mod_cast hAD
      dsimp [K_max]
      calc 54 * A * D_b = 54 * (A * D_b) := by ring
        _ ≤ 54 * (2 * X) := Nat.mul_le_mul_left 54 this
    have hgroup : (∑ m ∈ Finset.Ioc 0 A, B_m m) ≤
        (18 * C_τ * (54 * (2 * (X : ℝ))) ^ (1 / 1000000 : ℝ)) *
          ((∑ k ∈ Finset.Ioc 0 K_max,
            OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / (k : ℝ))
              (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (k : ℝ)))) + (K_max : ℝ)) := by
      have hsub_add : ∀ m ∈ Finset.Ioc 0 A, ∀ d_b ∈ B_set,
          OAI.Problem337.RationalPhaseSpacing.truncatedInv ((U_hi / m : ℝ) / ((18 * d_b : ℕ) : ℝ) + 1)
            (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) ≤
          OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / ((s * m * (18 * d_b) : ℕ) : ℝ))
            (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) + 1 := by
        intro m hm d_b hd_b
        have hcap : (U_hi / m : ℝ) / ((18 * d_b : ℕ) : ℝ) ≤ (2 * (X : ℝ)) / ((s * m * (18 * d_b) : ℕ) : ℝ) := by
          rw [div_div]
          have h1 : (U_hi : ℝ) * (s : ℝ) ≤ 2 * (X : ℝ) := by
            have : s * U_hi ≤ 2 * X := hsU; exact_mod_cast (by linarith : U_hi * s ≤ 2 * X)
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).1
          have hd_pos : (0 : ℝ) < ((18 * d_b : ℕ) : ℝ) := by exact_mod_cast (by have := (hB_cond d_b hd_b).1; omega : 0 < 18 * d_b)
          have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
          have hden_pos : (0 : ℝ) < ((s * m * (18 * d_b) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_pos (Nat.mul_pos hs_pos (Finset.mem_Ioc.mp hm).1) (by have := (hB_cond d_b hd_b).1; omega)
          rw [div_le_div_iff₀ (mul_pos hm_pos hd_pos) hden_pos]
          have hcast : ((s * m * (18 * d_b) : ℕ) : ℝ) = (s : ℝ) * (m : ℝ) * ((18 * d_b : ℕ) : ℝ) := by push_cast; ring
          rw [hcast]
          calc (U_hi : ℝ) * ((s : ℝ) * (m : ℝ) * ((18 * d_b : ℕ) : ℝ))
              = ((U_hi : ℝ) * (s : ℝ)) * ((m : ℝ) * ((18 * d_b : ℕ) : ℝ)) := by ring
            _ ≤ (2 * (X : ℝ)) * ((m : ℝ) * ((18 * d_b : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        unfold OAI.Problem337.RationalPhaseSpacing.truncatedInv
        split_ifs with h0
        · linarith
        · rcases le_total ((2 * (X : ℝ)) / ((s * m * (18 * d_b) : ℕ) : ℝ))
              (1 / OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) with h | h
          · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
      have hfib : (∑ m ∈ Finset.Ioc 0 A, ∑ d_b ∈ B_set,
            (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / ((s * m * (18 * d_b) : ℕ) : ℝ))
              (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) + 1)) ≤
          (C_τ * (54 * (2 * (X : ℝ))) ^ (1 / 1000000 : ℝ)) *
            ∑ k ∈ Finset.Ioc 0 K_max,
              (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / (k : ℝ))
                (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (k : ℝ))) + 1) := by
        rw [← Finset.sum_product']
        have hmaps : ∀ x ∈ Finset.Ioc 0 A ×ˢ B_set, s * x.1 * (18 * x.2) ∈ Finset.Ioc 0 K_max := by
          intro ⟨m, d_b⟩ hx
          have hm := Finset.mem_Ioc.mp (Finset.mem_product.mp hx).1
          have hd := hB_cond d_b (Finset.mem_product.mp hx).2
          rw [Finset.mem_Ioc]
          refine ⟨Nat.mul_pos (Nat.mul_pos hs_pos hm.1) (by omega), ?_⟩
          have hs3 : s ≤ 3 := by omega
          dsimp [K_max]
          calc s * m * (18 * d_b) ≤ 3 * A * (18 * D_b) :=
                Nat.mul_le_mul (Nat.mul_le_mul hs3 hm.2) (Nat.mul_le_mul_left 18 hd.2.1)
            _ = 54 * A * D_b := by ring
        rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_pos : 1 ≤ k := (Finset.mem_Ioc.mp hk).1
        have hk_le : k ≤ 54 * (2 * X) := (Finset.mem_Ioc.mp hk).2.trans hKmax_le_54
        have hfib_eq : ∑ x ∈ (Finset.Ioc 0 A ×ˢ B_set).filter (fun x => s * x.1 * (18 * x.2) = k),
              (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / ((s * x.1 * (18 * x.2) : ℕ) : ℝ))
                (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * x.1 * (18 * x.2) : ℕ) : ℝ))) + 1) =
            (((Finset.Ioc 0 A ×ˢ B_set).filter (fun x => s * x.1 * (18 * x.2) = k)).card : ℝ) *
              (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / (k : ℝ))
                (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (k : ℝ))) + 1) := by
          rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
            Finset.sum_const, nsmul_eq_mul]
        rw [hfib_eq]
        have hcard_k : ((Finset.Ioc 0 A ×ˢ B_set).filter (fun x => s * x.1 * (18 * x.2) = k)).card ≤
            k.divisors.card := by
          refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
          · intro ⟨m, d_b⟩ hx
            have h1 := Finset.mem_filter.mp hx
            exact Nat.mem_divisors.mpr ⟨⟨s * (18 * d_b), by linarith [h1.2]⟩, by omega⟩
          · intro ⟨m₁, d₁⟩ h1 ⟨m₂, d₂⟩ h2 heq
            dsimp only at heq; subst heq
            have hm1 : 0 < m₁ := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1
            have he1 := (Finset.mem_filter.mp h1).2
            have he2 := (Finset.mem_filter.mp h2).2
            have hmul : (s * m₁ * 18) * d₁ = (s * m₁ * 18) * d₂ := by linarith
            exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by positivity) hmul)
        have hτk : (k.divisors.card : ℝ) ≤ C_τ * (54 * (2 * (X : ℝ))) ^ (1 / 1000000 : ℝ) :=
          (hτ_all k hk_pos).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk_le) (by norm_num)) hC_τ.le)
        have hnn : 0 ≤ OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / (k : ℝ))
            (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (k : ℝ))) + 1 := add_nonneg
            (OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
            (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)) zero_le_one
        gcongr; exact (by exact_mod_cast hcard_k : _ ≤ (k.divisors.card : ℝ)).trans hτk
      calc _ ≤ ∑ m ∈ Finset.Ioc 0 A, ∑ d_b ∈ B_set,
              18 * (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / ((s * m * (18 * d_b) : ℕ) : ℝ))
                (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) + 1) :=
            Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun d_b hd_b =>
              mul_le_mul_of_nonneg_left (hsub_add m hm d_b hd_b) (by norm_num)
        _ = 18 * ∑ m ∈ Finset.Ioc 0 A, ∑ d_b ∈ B_set,
              (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / ((s * m * (18 * d_b) : ℕ) : ℝ))
                (OAI.Problem337.RationalPhaseSpacing.intDistance (α * ((s * m * (18 * d_b) : ℕ) : ℝ))) + 1) := by
            simp only [Finset.mul_sum]
        _ ≤ 18 * ((C_τ * (54 * (2 * (X : ℝ))) ^ (1 / 1000000 : ℝ)) *
              ∑ k ∈ Finset.Ioc 0 K_max,
                (OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / (k : ℝ))
                  (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (k : ℝ))) + 1)) := by gcongr
        _ = (18 * C_τ * (54 * (2 * (X : ℝ))) ^ (1 / 1000000 : ℝ)) *
              ((∑ k ∈ Finset.Ioc 0 K_max,
                OAI.Problem337.RationalPhaseSpacing.truncatedInv ((2 * (X : ℝ)) / (k : ℝ))
                  (OAI.Problem337.RationalPhaseSpacing.intDistance (α * (k : ℝ)))) + (K_max : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]; ring
    have hhyp := OAI.Problem337.VaughanHyperbolic.sum_variable_reciprocal_Ioc_le
      α a₀ q₀ hq0_pos hcop_a0 happrox_a0 (2 * X) K_max
    have h2X_c : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; rfl
    rw [h2X_c] at hhyp
    have hq_le_54 : q₀ ≤ 54 * (2 * X) := hq0_le.trans ((Nat.div_le_self _ _).trans (by omega))
    have hlogq : 0 ≤ 1 + Real.log (2 * (q₀ : ℝ)) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (q₀ : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * q₀))]
    have hlogN : 1 + Real.log (2 * (q₀ : ℝ)) ≤ 1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ)) := by
      gcongr
    have hlogK : 1 + Real.log ((K_max : ℝ) + 1) ≤ 1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ)) := by
      gcongr
      have : (K_max : ℝ) ≤ ((54 * (2 * X) : ℕ) : ℝ) := by exact_mod_cast hKmax_le_54
      have : (1 : ℝ) ≤ ((54 * (2 * X) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 54 * (2 * X))
      linarith
    have hhyp_le : OAI.Problem337.RealTypeI.hyperbolicCost (2 * (X : ℝ)) K_max q₀ ≤
        8 * ((2 * (X : ℝ)) / (q₀ : ℝ) + (K_max : ℝ) + (q₀ : ℝ)) *
          (1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ))) := by
      unfold OAI.Problem337.RealTypeI.hyperbolicCost
      have hH_nn : 0 ≤ 1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ)) := hlogq.trans hlogN
      have hdiv_nn : 0 ≤ 2 * (X : ℝ) / (q₀ : ℝ) := by positivity
      calc 8 * ((K_max : ℝ) + (q₀ : ℝ)) * (1 + Real.log (2 * (q₀ : ℝ))) +
            4 * (2 * (X : ℝ)) / (q₀ : ℝ) * (1 + Real.log ((K_max : ℝ) + 1))
          ≤ 8 * ((K_max : ℝ) + (q₀ : ℝ)) * (1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ))) +
            4 * (2 * (X : ℝ)) / (q₀ : ℝ) * (1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ))) := by gcongr
        _ ≤ 8 * ((2 * (X : ℝ)) / (q₀ : ℝ) + (K_max : ℝ) + (q₀ : ℝ)) *
              (1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ))) := by
            rw [mul_div_assoc]; nlinarith [mul_nonneg hdiv_nn hH_nn]
    have hq0_lb : (X : ℝ) ^ (17 / 10000 : ℝ) ≤ (q₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hq0_gt.le)
    have hq0_ub : (q₀ : ℝ) ≤ (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by
      have h1 : (q₀ : ℝ) ≤ (X : ℝ) / (Task73ba2e7b574_base_proof.Section3MinorArcs.Q_width X : ℝ) :=
        (by exact_mod_cast hq0_le : (q₀ : ℝ) ≤ ((X / Task73ba2e7b574_base_proof.Section3MinorArcs.Q_width X : ℕ) : ℝ)).trans Nat.cast_div_le
      have hQw : (X : ℝ) ^ (17 / 10000 : ℝ) ≤ (Task73ba2e7b574_base_proof.Section3MinorArcs.Q_width X : ℝ) := Nat.le_ceil _
      calc (q₀ : ℝ) ≤ (X : ℝ) / (X : ℝ) ^ (17 / 10000 : ℝ) := h1.trans (div_le_div_of_nonneg_left hX_pos.le (by positivity) hQw)
        _ = (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by rw [Real.rpow_sub hX_pos, Real.rpow_one]
    have hdiv_ub : (2 * (X : ℝ)) / (q₀ : ℝ) ≤ 2 * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by
      calc (2 * (X : ℝ)) / (q₀ : ℝ) ≤ (2 * (X : ℝ)) / (X : ℝ) ^ (17 / 10000 : ℝ) :=
            div_le_div_of_nonneg_left h2X_pos.le (by positivity) hq0_lb
        _ = 2 * ((X : ℝ) / (X : ℝ) ^ (17 / 10000 : ℝ)) := by ring
        _ = 2 * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by rw [Real.rpow_sub hX_pos, Real.rpow_one]
    have hKmax_ub : (K_max : ℝ) ≤ 108 * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by
      have hA_r : (A : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by
        calc (A : ℝ) ≤ (U : ℝ) * (U : ℝ) := by exact_mod_cast hAU2
          _ ≤ (2 * (X : ℝ)) ^ (1 / 10 : ℝ) * (2 * (X : ℝ)) ^ (1 / 10 : ℝ) := by gcongr
          _ = (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
      have hprod : (A : ℝ) * (D_b : ℝ) ≤ (2 * (X : ℝ)) ^ (1 - 17 / 10000 : ℝ) := by
        calc (A : ℝ) * (D_b : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by gcongr
          _ = (2 * (X : ℝ)) ^ ((1 / 5 : ℝ) + 16 / 10000) := by rw [← Real.rpow_add h2X_pos]
          _ ≤ (2 * (X : ℝ)) ^ (1 - 17 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
      have h2_le : (2 * (X : ℝ)) ^ (1 - 17 / 10000 : ℝ) ≤ 2 * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hX_pos.le]; gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 - 17 / 10000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
      have hKcast : (K_max : ℝ) = 54 * ((A : ℝ) * (D_b : ℝ)) := by dsimp [K_max]; push_cast; ring
      linarith
    have hlog54 : 1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ)) ≤ 6 * (Real.log (2 * (X : ℝ)) + 1) := by
      have heq : 2 * ((54 * (2 * X) : ℕ) : ℝ) = 108 * (2 * (X : ℝ)) := by push_cast; ring
      rw [heq, Real.log_mul (by norm_num) h2X_pos.ne']
      have h108 : Real.log 108 ≤ 5 := by
        have hlt : (108 : ℝ) ≤ Real.exp 5 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 7
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.factorial] at this
          norm_num at this; linarith
        rw [← Real.log_exp 5]; exact Real.log_le_log (by norm_num) hlt
      have hlog_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg h2X1
      linarith
    have h54r : (54 * (2 * (X : ℝ))) ^ (1 / 1000000 : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) h2X_pos.le]; gcongr
      calc (54 : ℝ) ^ (1 / 1000000 : ℝ) ≤ (64 : ℝ) ^ (1 / 6 : ℝ) :=
            (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)).trans
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
        _ = 2 := by rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hlog1_ge : 1 ≤ Real.log (2 * (X : ℝ)) + 1 := by linarith [Real.log_nonneg h2X1]
    have hlogU : Real.log (U_hi : ℝ) ≤ Real.log (2 * (X : ℝ)) + 1 := by
      have hUpos : (0 : ℝ) < (U_hi : ℝ) := by exact_mod_cast (by omega : 0 < U_hi)
      have hUle : (U_hi : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hU2X
      linarith [Real.log_le_log hUpos hUle]
    have hlogU_nn : 0 ≤ Real.log (U_hi : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U_hi))
    have hinner : 8 * ((2 * (X : ℝ)) / (q₀ : ℝ) + (K_max : ℝ) + (q₀ : ℝ)) *
          (1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ))) + (K_max : ℝ) ≤
        6000 * (Real.log (2 * (X : ℝ)) + 1) * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by
      have hsum3 : (2 * (X : ℝ)) / (q₀ : ℝ) + (K_max : ℝ) + (q₀ : ℝ) ≤
          111 * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by linarith
      have h1 : 8 * ((2 * (X : ℝ)) / (q₀ : ℝ) + (K_max : ℝ) + (q₀ : ℝ)) *
          (1 + Real.log (2 * ((54 * (2 * X) : ℕ) : ℝ))) ≤
          8 * (111 * (X : ℝ) ^ (1 - 17 / 10000 : ℝ)) * (6 * (Real.log (2 * (X : ℝ)) + 1)) :=
        mul_le_mul (by linarith) hlog54 (hlogq.trans hlogN) (by positivity)
      have h2 : (K_max : ℝ) ≤ 108 * (Real.log (2 * (X : ℝ)) + 1) * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by
        nlinarith [show 0 ≤ (X : ℝ) ^ (1 - 17 / 10000 : ℝ) by positivity]
      linarith
    have h2X_pow : (2 * (X : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) ≤
        (1 / 8 : ℝ) * (X : ℝ) ^ (1645 / 1000000 : ℝ) := by
      have h1 : (2 * (X : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) =
          (2 * (X : ℝ)) ^ (11 / 1000000 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
      rw [h1, Real.mul_rpow (by norm_num) hX_pos.le]
      have h2r : (2 : ℝ) ^ (11 / 1000000 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (11 / 1000000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
      have h16 : (16 : ℝ) ≤ (X : ℝ) ^ (1634 / 1000000 : ℝ) := by
        calc (16 : ℝ) ≤ (1000 : ℝ) := by norm_num
          _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := hQ_X
          _ ≤ (X : ℝ) ^ (1634 / 1000000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      calc (2 : ℝ) ^ (11 / 1000000 : ℝ) * (X : ℝ) ^ (11 / 1000000 : ℝ)
          ≤ ((1 / 8 : ℝ) * (X : ℝ) ^ (1634 / 1000000 : ℝ)) * (X : ℝ) ^ (11 / 1000000 : ℝ) := by
            gcongr; linarith
        _ = (1 / 8 : ℝ) * (X : ℝ) ^ (1645 / 1000000 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; norm_num
    have hcoeff : 2 * (Real.log (2 * (X : ℝ)) + 1) * (18 * C_τ * 2) * (6000 * (Real.log (2 * (X : ℝ)) + 1)) ≤
        (2 * (X : ℝ)) ^ (1 / 100000 : ℝ) := by
      have hC_sq : C_τ ≤ (C_τ + 1) ^ 2 := by nlinarith
      have hl24 : (Real.log (2 * (X : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (X : ℝ)) + 1) ^ 4 :=
        pow_le_pow_right₀ hlog1_ge (by decide)
      calc 2 * (Real.log (2 * (X : ℝ)) + 1) * (18 * C_τ * 2) * (6000 * (Real.log (2 * (X : ℝ)) + 1))
          = 432000 * C_τ * (Real.log (2 * (X : ℝ)) + 1) ^ 2 := by ring
        _ ≤ 1000000 * (C_τ + 1) ^ 2 * (Real.log (2 * (X : ℝ)) + 1) ^ 4 := by
            have : C_τ * (Real.log (2 * (X : ℝ)) + 1) ^ 2 ≤ (C_τ + 1) ^ 2 * (Real.log (2 * (X : ℝ)) + 1) ^ 4 :=
              mul_le_mul hC_sq hl24 (by positivity) (by positivity)
            nlinarith
        _ ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := hpoly4X
        _ ≤ (2 * (X : ℝ)) ^ (1 / 100000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
    calc (2 * Real.log (U_hi : ℝ)) * (∑ m ∈ Finset.Ioc 0 A, B_m m)
        ≤ (2 * (Real.log (2 * (X : ℝ)) + 1)) *
            ((18 * C_τ * (2 * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ))) *
              (6000 * (Real.log (2 * (X : ℝ)) + 1) * (X : ℝ) ^ (1 - 17 / 10000 : ℝ))) := by
          refine mul_le_mul (by linarith) ?_ (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun d_b _ =>
            mul_nonneg (by norm_num) (OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
              (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _))) (by positivity)
          exact hgroup.trans (mul_le_mul (mul_le_mul_of_nonneg_left h54r (by positivity))
            ((add_le_add (hhyp.trans hhyp_le) le_rfl).trans hinner)
            (add_nonneg (Finset.sum_nonneg fun k _ =>
              OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
                (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _)) (by positivity))
            (by positivity))
      _ = (2 * (Real.log (2 * (X : ℝ)) + 1) * (18 * C_τ * 2) * (6000 * (Real.log (2 * (X : ℝ)) + 1))) *
            (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by ring
      _ ≤ (2 * (X : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by gcongr
      _ ≤ ((1 / 8 : ℝ) * (X : ℝ) ^ (1645 / 1000000 : ℝ)) * (X : ℝ) ^ (1 - 17 / 10000 : ℝ) := by gcongr
      _ = (1 / 8 : ℝ) * (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; norm_num
  -- Term 1: first Type I (`shortPart U μ * log`)
  have hT1 : ‖OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
      (OAI.Problem337.Vaughan.shortPart U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ ≤
      (1 / 8 : ℝ) * (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
    have h1 := OAI.Problem337.Vaughan.first_typeI_bound w' U_hi U B_m fun m hm K hK =>
      hBm_bnd m (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,
        (Finset.mem_Ioc.mp hm).2.trans ((min_le_left _ _).trans (Nat.le_mul_self U))⟩) K hK
    exact h1.trans (hsum_Bm (min U U_hi) ((min_le_left _ _).trans (Nat.le_mul_self U)))
  -- Term 2: second Type I (`typeICoefficient U U * ζ`)
  have hT2 : ‖OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
      (OAI.Problem337.Vaughan.typeICoefficient U U * ArithmeticFunction.zeta)‖ ≤
      (1 / 8 : ℝ) * (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
    have h1 := OAI.Problem337.Vaughan.second_typeI_bound w' U_hi U U B_m fun m hm =>
      hBm_bnd m (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hm).1,
        (Finset.mem_Ioc.mp hm).2.trans (min_le_left _ _)⟩) (U_hi / m) le_rfl
    have hlog_nn : 0 ≤ Real.log (U_hi : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U_hi))
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ioc 0 (min (U * U) U_hi), B_m m :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun d_b _ =>
        mul_nonneg (by norm_num) (OAI.Problem337.RationalPhaseSpacing.truncatedInv_nonneg (by positivity)
          (OAI.Problem337.RationalPhaseSpacing.intDistance_nonneg _))
    exact (h1.trans (by nlinarith)).trans (hsum_Bm (min (U * U) U_hi) (min_le_left _ _))
  -- Term 3: Type II (`typeIICoefficient U * longPart U Λ`) via `minor_arc_bilinear_mod18_caseA_minusTwo 0`
  have hT3 : ‖OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
      (OAI.Problem337.Vaughan.typeIICoefficient U * OAI.Problem337.Vaughan.longPart U Λ)‖ ≤
      (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
    rw [OAI.Problem337.Vaughan.weightedSum_mul]
    -- Reindex `m' = s * m` (`m ∈ Ioc U (U_hi / U)`, `n ∈ Ioc U (U_hi / U)`)
    let A_lo := s * U
    let A_hi := s * U_hi
    let B_lo := U
    let B_hi := U_hi
    let a_fn : ℕ → ℂ := fun m' =>
      if s ∣ m' then (OAI.Problem337.Vaughan.typeIICoefficient U (m' / s) : ℂ) else 0
    let b_fn : ℕ → ℂ := fun n => (Λ n : ℂ)
    have hrew :
        (∑ m ∈ Finset.Ioc 0 U_hi, (OAI.Problem337.Vaughan.typeIICoefficient U m : ℂ) *
          ∑ n ∈ Finset.Ioc 0 (U_hi / m), (OAI.Problem337.Vaughan.longPart U Λ n : ℂ) * w' (m * n)) =
        ∑ m' ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
          if s * L_low < m' * n ∧ m' * n ≤ s * U_hi ∧ Nat.ModEq 18 (m' * n - 2) c then
            a_fn m' * b_fn n *
              (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
                {1} B_set ∅ w_b (fun _ => 1) (m' * n - 2) : ℂ) *
              Ex (α * ((m' * n - 2 : ℕ) : ℝ))
          else 0 := by
      have hros_simp : ∀ q : ℕ,
          Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
            {1} B_set ∅ w_b (fun _ => 1) q =
          ∑ d_b ∈ B_set, if d_b ∣ q then w_b d_b else 0 := fun q => by
        unfold Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal
        simp only [Finset.sum_singleton, Finset.powerset_empty, Bool.false_eq_true, ↓reduceIte,
          mul_one, Finset.prod_empty, Nat.one_lt_ofNat, true_and,
          Finset.sort_empty, List.length_nil, not_lt_zero, IsEmpty.forall_iff, implies_true, one_mul]
        refine Finset.sum_congr rfl fun d_b _ => by split_ifs <;> ring
      -- Restrict outer `m` to `Ioc U U_hi` and inner `n` to `Ioc U U_hi`
      have h1 : (∑ m ∈ Finset.Ioc 0 U_hi, (OAI.Problem337.Vaughan.typeIICoefficient U m : ℂ) *
            ∑ n ∈ Finset.Ioc 0 (U_hi / m), (OAI.Problem337.Vaughan.longPart U Λ n : ℂ) * w' (m * n)) =
          ∑ m ∈ Finset.Ioc U U_hi, ∑ n ∈ Finset.Ioc U U_hi,
            if L_low < m * n ∧ m * n ≤ U_hi then
              (OAI.Problem337.Vaughan.typeIICoefficient U m : ℂ) * (Λ n : ℂ) * w (m * n)
            else 0 := by
        have hsubU : Finset.Ioc U U_hi ⊆ Finset.Ioc 0 U_hi := Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
        rw [← Finset.sum_subset hsubU]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
          rw [Finset.mul_sum]
          have hsub_n : Finset.Ioc U (U_hi / m) ⊆ Finset.Ioc 0 (U_hi / m) := Finset.Ioc_subset_Ioc (Nat.zero_le _) le_rfl
          rw [← Finset.sum_subset hsub_n]
          · have hsub_n2 : Finset.Ioc U (U_hi / m) ⊆ Finset.Ioc U U_hi :=
              Finset.Ioc_subset_Ioc le_rfl (Nat.div_le_self _ _)
            rw [← Finset.sum_subset hsub_n2]
            · refine Finset.sum_congr rfl fun n hn => ?_
              have hnU : U < n := (Finset.mem_Ioc.mp hn).1
              have hmnU : m * n ≤ U_hi := (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp hn).2).trans (Nat.mul_div_le U_hi m)
              have hlp : OAI.Problem337.Vaughan.longPart U Λ n = Λ n := by
                simp [OAI.Problem337.Vaughan.longPart, hnU]
              rw [hlp]; dsimp [w']
              by_cases hLmn : L_low < m * n <;> simp [hLmn, hmnU, mul_assoc]
            · intro n hn hnot
              have hgt : ¬ m * n ≤ U_hi := by
                intro hle; exact hnot (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1,
                  (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact hle)⟩)
              simp [hgt]
          · intro n hn hnot
            have hle : ¬ U < n := by
              intro hlt; exact hnot (Finset.mem_Ioc.mpr ⟨hlt, (Finset.mem_Ioc.mp hn).2⟩)
            have hlp : OAI.Problem337.Vaughan.longPart U Λ n = 0 := by
              simp [OAI.Problem337.Vaughan.longPart, hle]
            simp [hlp]
        · intro m hm hnot
          have hle : m ≤ U := by
            by_contra hgt; exact hnot (Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hgt, (Finset.mem_Ioc.mp hm).2⟩)
          have h0 := OAI.Problem337.Vaughan.typeIICoefficient_eq_zero U m hle
          simp [h0]
      rw [h1]
      -- Reindex `m ↦ s * m` on RHS
      have hfilt : (Finset.Ioc A_lo A_hi).filter (fun m' => s ∣ m') = (Finset.Ioc U U_hi).image (fun m => s * m) := by
        ext m'; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, A_lo, A_hi]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
          exact ⟨m, ⟨lt_of_mul_lt_mul_left h1 (Nat.zero_le _), Nat.le_of_mul_le_mul_left h2 hs_pos⟩, rfl⟩
        · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨Nat.mul_lt_mul_of_pos_left h1 hs_pos, Nat.mul_le_mul_left s h2⟩, ⟨m, rfl⟩⟩
      symm
      rw [← Finset.sum_filter_of_ne (p := fun m' => s ∣ m')]
      · rw [hfilt, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hs_pos h)]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        have hdvd : s ∣ s * m := dvd_mul_right s m
        have hdiv : s * m / s = m := Nat.mul_div_cancel_left m hs_pos
        dsimp [a_fn, b_fn, w]
        rw [if_pos hdvd, hdiv, hros_simp, mul_assoc s m n]
        have hiff1 : s * L_low < s * (m * n) ↔ L_low < m * n := Nat.mul_lt_mul_left hs_pos
        have hiff2 : s * (m * n) ≤ s * U_hi ↔ m * n ≤ U_hi := Nat.mul_le_mul_left_iff hs_pos
        simp only [hiff1, hiff2]
        by_cases hA : L_low < m * n ∧ m * n ≤ U_hi <;> by_cases hB : (s * (m * n) - 2) ≡ c [MOD 18] <;>
          simp [hA, hB, mul_assoc]
      · intro m' _ hne
        by_contra hndvd
        apply hne
        refine Finset.sum_eq_zero fun n _ => ?_
        dsimp [a_fn]; rw [if_neg hndvd]; simp
    rw [hrew]
    -- Dyadic decomposition on `Ioc A_lo A_hi` and `Ioc B_lo B_hi`
    let JA := Finset.Icc (Nat.log 2 A_lo) (Nat.log 2 A_hi)
    let JB := Finset.Icc (Nat.log 2 B_lo) (Nat.log 2 B_hi)
    have hAlo1 : 1 ≤ A_lo := by
      dsimp [A_lo]; exact Nat.mul_pos hs_pos (by omega)
    have hcovA : Finset.Ioc A_lo A_hi = JA.biUnion (fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun m => A_lo < m ∧ m ≤ A_hi)) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_filter, JA, Finset.mem_Icc]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨Nat.log 2 (m - 1), ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩, ⟨?_, ?_⟩, h1, h2⟩
        · have := Nat.pow_log_le_self 2 (by omega : m - 1 ≠ 0); omega
        · have := Nat.lt_pow_succ_log_self Nat.one_lt_two (m - 1); rw [pow_succ'] at this; omega
      · rintro ⟨_, _, _, h1, h2⟩; exact ⟨h1, h2⟩
    have hdisjA : (JA : Set ℕ).PairwiseDisjoint
        (fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun m => A_lo < m ∧ m ≤ A_hi)) := by
      intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro m hm1 hm2
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm1).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2).1
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : 2 * 2 ^ j₁ ≤ 2 ^ j₂ :=
          (pow_succ' 2 j₁).symm.le.trans (Nat.pow_le_pow_right (by decide) hlt)
        omega
      · have : 2 * 2 ^ j₂ ≤ 2 ^ j₁ :=
          (pow_succ' 2 j₂).symm.le.trans (Nat.pow_le_pow_right (by decide) hlt)
        omega
    have hcovB : Finset.Ioc B_lo B_hi = JB.biUnion (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun n => B_lo < n ∧ n ≤ B_hi)) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_filter, JB, Finset.mem_Icc]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨Nat.log 2 (n - 1), ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩, ⟨?_, ?_⟩, h1, h2⟩
        · have := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0); omega
        · have := Nat.lt_pow_succ_log_self Nat.one_lt_two (n - 1); rw [pow_succ'] at this; omega
      · rintro ⟨_, _, _, h1, h2⟩; exact ⟨h1, h2⟩
    have hdisjB : (JB : Set ℕ).PairwiseDisjoint
        (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun n => B_lo < n ∧ n ≤ B_hi)) := by
      intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n hn1 hn2
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn1).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : 2 * 2 ^ k₁ ≤ 2 ^ k₂ :=
          (pow_succ' 2 k₁).symm.le.trans (Nat.pow_le_pow_right (by decide) hlt)
        omega
      · have : 2 * 2 ^ k₂ ≤ 2 ^ k₁ :=
          (pow_succ' 2 k₂).symm.le.trans (Nat.pow_le_pow_right (by decide) hlt)
        omega
    let A_max : ℝ := C_τ * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ)
    let B_max : ℝ := Real.log (2 * (X : ℝ)) + 1
    have hA_max_nn : 0 ≤ A_max := by positivity
    have hB_max_nn : 0 ≤ B_max := by linarith [Real.log_nonneg h2X1]
    have h4X_cast : ((4 * X : ℕ) : ℝ) = 2 * (2 * (X : ℝ)) := by push_cast; ring
    have hPm4_le : Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4 ≤ 2 * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ) := by
      unfold Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor
      rw [h4X_cast, Real.mul_rpow (by norm_num) h2X_pos.le, mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 * (X : ℝ)) ^ _), ← Real.rpow_mul h2X_pos.le]
      norm_num
      have h2r : (2 : ℝ) ^ (7 / 12500 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (7 / 12500 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
      rw [show (7 / 12500 : ℝ) = 56 / 100000 by norm_num] at h2r ⊢
      exact mul_le_mul_of_nonneg_right h2r (by positivity)
    have hPm12_le_U : 32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤ (U : ℝ) := by
      have h12 : Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤ 8 * (2 * (X : ℝ)) ^ (168 / 100000 : ℝ) := by
        calc Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12
            = (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 3 := by ring
          _ ≤ (2 * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) ^ 3 := by gcongr
          _ = 8 * ((2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) ^ 3 := by ring
          _ = 8 * (2 * (X : ℝ)) ^ (168 / 100000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h2X_pos.le]; congr 2; norm_num
      calc 32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12
          ≤ 256 * (2 * (X : ℝ)) ^ (168 / 100000 : ℝ) := by linarith
        _ ≤ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (1 / 20 : ℝ) * (2 * (X : ℝ)) ^ (1 / 20 : ℝ) := by
            have h1 : (512 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 20 : ℝ) := by linarith [hUPm_ev]
            have h2 : (2 * (X : ℝ)) ^ (168 / 100000 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 20 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
            have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
            linarith
        _ = (2 * (X : ℝ)) ^ (1 / 10 : ℝ) / 2 := by rw [mul_assoc, ← Real.rpow_add h2X_pos]; norm_num; ring
        _ ≤ (U : ℝ) := hU_ge
    have hdim1 : 512 * ((2 : ℕ) : ℝ) ^ 2 * (D_b : ℝ) ^ 2 *
        (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 2 ≤ 2 * (X : ℝ) := by
      have hDb2 : (D_b : ℝ) ^ 2 ≤ (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) := by
        calc (D_b : ℝ) ^ 2 ≤ ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) ^ 2 := by gcongr
          _ = (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h2X_pos.le]; congr 1; norm_num
      have hPm8 : (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 2 ≤ 4 * (2 * (X : ℝ)) ^ (112 / 100000 : ℝ) := by
        calc _ ≤ (2 * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) ^ 2 := by gcongr
          _ = 4 * (2 * (X : ℝ)) ^ (112 / 100000 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((2 * (X : ℝ)) ^ _), ← Real.rpow_mul h2X_pos.le]; norm_num
      have h8192 : (8192 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := by
        have h1 : (2048 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 20 : ℝ) := hUPm_ev
        have h2 : (4 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 20 : ℝ) := by linarith
        calc (8192 : ℝ) = 2048 * 4 := by norm_num
          _ ≤ (2 * (X : ℝ)) ^ (1 / 20 : ℝ) * (2 * (X : ℝ)) ^ (1 / 20 : ℝ) := by gcongr
          _ = (2 * (X : ℝ)) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
          _ ≤ (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
      calc 512 * ((2 : ℕ) : ℝ) ^ 2 * (D_b : ℝ) ^ 2 * (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 2
          = 2048 * ((D_b : ℝ) ^ 2 * (Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) ^ 2) := by push_cast; ring
        _ ≤ 2048 * ((2 * (X : ℝ)) ^ (32 / 10000 : ℝ) * (4 * (2 * (X : ℝ)) ^ (112 / 100000 : ℝ))) := by gcongr
        _ = 8192 * ((2 * (X : ℝ)) ^ (32 / 10000 : ℝ) * (2 * (X : ℝ)) ^ (112 / 100000 : ℝ)) := by ring
        _ ≤ (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * ((2 * (X : ℝ)) ^ (32 / 10000 : ℝ) * (2 * (X : ℝ)) ^ (112 / 100000 : ℝ)) := by gcongr
        _ = (2 * (X : ℝ)) ^ ((1 / 2 : ℝ) + 32 / 10000 + 112 / 100000) := by simp only [← Real.rpow_add h2X_pos]; ring_nf
        _ ≤ (2 * (X : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
        _ = 2 * (X : ℝ) := Real.rpow_one _
    have hdim2 : 64 * ((2 : ℕ) : ℝ) * (D_b : ℝ) ^ 2 * (2 * Real.sqrt (2 * (X : ℝ))) *
        Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4 ≤ 2 * (X : ℝ) := by
      have hDb2 : (D_b : ℝ) ^ 2 ≤ (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) := by
        calc (D_b : ℝ) ^ 2 ≤ ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) ^ 2 := by gcongr
          _ = (2 * (X : ℝ)) ^ (32 / 10000 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h2X_pos.le]; congr 1; norm_num
      have hsqrt : Real.sqrt (2 * (X : ℝ)) = (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      calc 64 * ((2 : ℕ) : ℝ) * (D_b : ℝ) ^ 2 * (2 * Real.sqrt (2 * (X : ℝ))) *
            Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4
          = 256 * ((D_b : ℝ) ^ 2 * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) *
              Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4) := by rw [hsqrt]; push_cast; ring
        _ ≤ 256 * ((2 * (X : ℝ)) ^ (32 / 10000 : ℝ) * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) *
              (2 * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ))) := by gcongr
        _ = 512 * ((2 * (X : ℝ)) ^ (32 / 10000 : ℝ) * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) := by ring
        _ ≤ (2 * (X : ℝ)) ^ (1 / 20 : ℝ) *
              ((2 * (X : ℝ)) ^ (32 / 10000 : ℝ) * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (56 / 100000 : ℝ)) := by
            gcongr; linarith [hUPm_ev]
        _ = (2 * (X : ℝ)) ^ ((1 / 20 : ℝ) + 32 / 10000 + 1 / 2 + 56 / 100000) := by simp only [← Real.rpow_add h2X_pos]; ring_nf
        _ ≤ (2 * (X : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
        _ = 2 * (X : ℝ) := Real.rpow_one _
    have hbox_eq :
        (∑ m' ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
          if s * L_low < m' * n ∧ m' * n ≤ s * U_hi ∧ Nat.ModEq 18 (m' * n - 2) c then
            a_fn m' * b_fn n *
              (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
                {1} B_set ∅ w_b (fun _ => 1) (m' * n - 2) : ℂ) *
              Ex (α * ((m' * n - 2 : ℕ) : ℝ))
          else 0) =
        ∑ j ∈ JA, ∑ k ∈ JB,
          ∑ m' ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
            ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
              if s * L_low < m' * n ∧ m' * n ≤ s * U_hi ∧ Nat.ModEq 18 (m' * n - 2) c then
                a_fn m' * b_fn n *
                  (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
                    {1} B_set ∅ w_b (fun _ => 1) (m' * n - 2) : ℂ) *
                  Ex (α * ((m' * n - 2 : ℕ) : ℝ))
              else 0 := by
      rw [hcovA, Finset.sum_biUnion hdisjA]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfltA : (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun m => A_lo < m ∧ m ≤ A_hi) =
          Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, le_min_iff]; omega
      rw [hfltA]
      have hswap : ∀ m', (∑ n ∈ Finset.Ioc B_lo B_hi,
            if s * L_low < m' * n ∧ m' * n ≤ s * U_hi ∧ Nat.ModEq 18 (m' * n - 2) c then
              a_fn m' * b_fn n *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
                  {1} B_set ∅ w_b (fun _ => 1) (m' * n - 2) : ℂ) *
                Ex (α * ((m' * n - 2 : ℕ) : ℝ))
            else 0) =
          ∑ k ∈ JB, ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
            if s * L_low < m' * n ∧ m' * n ≤ s * U_hi ∧ Nat.ModEq 18 (m' * n - 2) c then
              a_fn m' * b_fn n *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
                  {1} B_set ∅ w_b (fun _ => 1) (m' * n - 2) : ℂ) *
                Ex (α * ((m' * n - 2 : ℕ) : ℝ))
            else 0 := fun m' => by
        rw [hcovB, Finset.sum_biUnion hdisjB]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hfltB : (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter (fun n => B_lo < n ∧ n ≤ B_hi) =
            Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)) := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, max_lt_iff, le_min_iff]; omega
        rw [hfltB]
      rw [Finset.sum_congr rfl fun m' _ => hswap m', Finset.sum_comm]
    rw [hbox_eq]
    have hbox_bnd : ∀ j ∈ JA, ∀ k ∈ JB,
        ‖∑ m' ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
          ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
            if s * L_low < m' * n ∧ m' * n ≤ s * U_hi ∧ Nat.ModEq 18 (m' * n - 2) c then
              a_fn m' * b_fn n *
                (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
                  {1} B_set ∅ w_b (fun _ => 1) (m' * n - 2) : ℂ) *
                Ex (α * ((m' * n - 2 : ℕ) : ℝ))
            else 0‖ ≤ 324 * A_max * B_max * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ) := by
      intro j _ k _
      by_cases hne_m : max A_lo (2 ^ j) < min A_hi (2 * 2 ^ j)
      · by_cases hne_n : max B_lo (2 ^ k) < min B_hi (2 * 2 ^ k)
        · by_cases hprod : 2 ^ j * 2 ^ k ≤ 2 * X
          · have hmin_box : min ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ) ≤
                2 * Real.sqrt (2 * (X : ℝ)) := by
              have hle_j : ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
              have hle_k : ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
              have hmin_jk : min ((2 ^ j : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
                have hp : ((2 ^ j : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hprod
                rw [Real.le_sqrt (by positivity) (by positivity)]
                by_cases hjk : ((2 ^ j : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)
                · rw [min_eq_left hjk]; nlinarith [show (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) by positivity]
                · rw [min_eq_right (le_of_not_ge hjk)]; nlinarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) by positivity]
              calc min ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ)
                  ≤ min (2 * ((2 ^ j : ℕ) : ℝ)) (2 * ((2 ^ k : ℕ) : ℝ)) := min_le_min hle_j hle_k
                _ = 2 * min ((2 ^ j : ℕ) : ℝ) ((2 ^ k : ℕ) : ℝ) := by rw [← mul_min_of_nonneg _ _ (by norm_num)]
                _ ≤ 2 * Real.sqrt (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hmin_jk (by norm_num)
            have hdim2_jk : 64 * ((2 : ℕ) : ℝ) * (D_b : ℝ) ^ 2 *
                min ((min A_hi (2 * 2 ^ j) : ℕ) : ℝ) ((min B_hi (2 * 2 ^ k) : ℕ) : ℝ) *
                Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 4 ≤ 2 * (X : ℝ) :=
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmin_box (by positivity)) (by positivity)).trans hdim2
            have hA_lo_pm : 32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤
                ((max A_lo (2 ^ j) : ℕ) : ℝ) := by
              have hU_le_Alo : (U : ℝ) ≤ ((max A_lo (2 ^ j) : ℕ) : ℝ) := by
                exact_mod_cast (show U ≤ s * U by nlinarith).trans (le_max_left _ _)
              exact hPm12_le_U.trans hU_le_Alo
            have hB_lo_pm : 32 * Task73ba2e7b574_base_proof.Section3MinorArcs.P_minor X ^ 12 ≤
                ((max B_lo (2 ^ k) : ℕ) : ℝ) :=
              hPm12_le_U.trans (Nat.cast_le.mpr (le_max_left _ _))
            have h2Db : 2 * D_b ≤ 2 * X := by
              have h1 : (D_b : ℝ) ≤ (X : ℝ) := by
                have h2X_le : (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) ≤ (X : ℝ) := by
                  have h2_le_X : 2 * (X : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) := by
                    rw [Real.rpow_two]
                    have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
                    nlinarith
                  calc (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) ≤ ((X : ℝ) ^ (2 : ℝ)) ^ (16 / 10000 : ℝ) :=
                        Real.rpow_le_rpow (by positivity) h2_le_X (by norm_num)
                    _ = (X : ℝ) ^ (32 / 10000 : ℝ) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
                    _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
                    _ = (X : ℝ) := Real.rpow_one _
                exact hDb_le.trans h2X_le
              have : D_b ≤ X := by exact_mod_cast h1
              omega
            exact hmod18_X 2 D_b P₁ (s * L_low) (s * U_hi)
              (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j))
              (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)) c
              false (fun _ => false) (fun _ => 2) {1} B_set ∅ w_b (fun _ => 1) α A_max B_max
              hmin hcR18 (hAlo1.trans (le_max_left _ _)) hne_m.le ((min_le_left _ _).trans hsU)
              (by omega) hne_n.le ((min_le_left _ _).trans hU2X)
              hsU hA_lo_pm hB_lo_pm (by decide) hDb_pos hP1_5 (by omega) h2Db hdim1 hdim2_jk
              hA_max_nn hB_max_nn rfl hB_cond hw_b (fun _ => by norm_num)
              (fun _ _ => by simp) (fun _ h => (Finset.notMem_empty _ h).elim)
              (fun s hs _ _ _ _ => by
                rw [Finset.powerset_empty, Finset.mem_singleton] at hs; subst hs
                exact ⟨by simp, by simp [Task73ba2e7b574_base_proof.Section3MinorArcs.capacity]⟩)
              a_fn b_fn
              (fun m' hm' => by
                dsimp [a_fn]
                split_ifs with hd
                · rw [Complex.norm_real, Real.norm_eq_abs]
                  have hm'_le : m' ≤ 2 * X := ((Finset.mem_Ioc.mp hm').2.trans (min_le_left _ _)).trans hsU
                  have hm'_pos : 1 ≤ m' / s := by
                    have hgt : s * U < m' := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hm').1
                    have : U < m' / s := (Nat.lt_div_iff_mul_lt' hd U).mpr hgt
                    omega
                  have hdiv_le : m' / s ≤ 2 * X := (Nat.div_le_self _ _).trans hm'_le
                  exact (OAI.Problem337.Vaughan.abs_typeIICoefficient_le_divisors_card U (m' / s)).trans
                    ((hτ_all (m' / s) hm'_pos).trans (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hdiv_le) (by norm_num)) hC_τ.le))
                · rw [norm_zero]; exact hA_max_nn)
              (fun n hn => by
                dsimp [b_fn]
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                have hn_le : n ≤ 2 * X := ((Finset.mem_Ioc.mp hn).2.trans (min_le_left _ _)).trans hU2X
                have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
                exact ArithmeticFunction.vonMangoldt_le_log.trans (by
                  linarith [Real.log_le_log (by exact_mod_cast hn_pos) (by exact_mod_cast hn_le : (n : ℝ) ≤ 2 * (X : ℝ))]))
          · have hzero : (∑ m' ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
                ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
                  if s * L_low < m' * n ∧ m' * n ≤ s * U_hi ∧ Nat.ModEq 18 (m' * n - 2) c then
                    a_fn m' * b_fn n *
                      (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
                        {1} B_set ∅ w_b (fun _ => 1) (m' * n - 2) : ℂ) *
                      Ex (α * ((m' * n - 2 : ℕ) : ℝ))
                  else 0) = 0 := by
              refine Finset.sum_eq_zero fun m' hm' => Finset.sum_eq_zero fun n hn => ?_
              have hm1 : 2 ^ j < m' := lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp hm').1
              have hn1 : 2 ^ k < n := lt_of_le_of_lt (le_max_right _ _) (Finset.mem_Ioc.mp hn).1
              have hgt : 2 * X < m' * n := lt_of_lt_of_le (Nat.not_le.mp hprod) (Nat.mul_le_mul hm1.le hn1.le)
              rw [if_neg]; intro h; omega
            rw [hzero, norm_zero]; positivity
        · simp [Finset.Ioc_eq_empty hne_n]; positivity
      · simp [Finset.Ioc_eq_empty hne_m]; positivity
    have hlog2_le : (Nat.log 2 (2 * X) : ℝ) + 1 ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 (2 * X) ≤ 2 * (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * X ≠ 0)
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [show (0 : ℝ) ≤ (Nat.log 2 (2 * X) : ℝ) by positivity]
    have hJA_le : (JA.card : ℝ) ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
      have h1 : JA.card ≤ Nat.log 2 (2 * X) + 1 := by
        dsimp [JA, A_hi]; rw [Nat.card_Icc]; have := Nat.log_mono_right (b := 2) hsU; omega
      exact (by exact_mod_cast h1 : (JA.card : ℝ) ≤ (Nat.log 2 (2 * X) : ℝ) + 1).trans hlog2_le
    have hJB_le : (JB.card : ℝ) ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
      have h1 : JB.card ≤ Nat.log 2 (2 * X) + 1 := by
        dsimp [JB, B_hi]; rw [Nat.card_Icc]; have := Nat.log_mono_right (b := 2) hU2X; omega
      exact (by exact_mod_cast h1 : (JB.card : ℝ) ≤ (Nat.log 2 (2 * X) : ℝ) + 1).trans hlog2_le
    have hlog1_ge : 1 ≤ Real.log (2 * (X : ℝ)) + 1 := by linarith [Real.log_nonneg h2X1]
    have hcoeff : (JA.card : ℝ) * (JB.card : ℝ) * (324 * A_max * B_max) ≤
        (1 / 2 : ℝ) * (X : ℝ) ^ (5 / 1000000 : ℝ) := by
      have h1 : (JA.card : ℝ) * (JB.card : ℝ) * (324 * A_max * B_max) ≤
          1296 * C_τ * (Real.log (2 * (X : ℝ)) + 1) ^ 3 * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := by
        dsimp [A_max, B_max]
        calc (JA.card : ℝ) * (JB.card : ℝ) * (324 * (C_τ * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ)) * (Real.log (2 * (X : ℝ)) + 1))
            ≤ (2 * (Real.log (2 * (X : ℝ)) + 1)) * (2 * (Real.log (2 * (X : ℝ)) + 1)) *
                (324 * (C_τ * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ)) * (Real.log (2 * (X : ℝ)) + 1)) := by gcongr
          _ = 1296 * C_τ * (Real.log (2 * (X : ℝ)) + 1) ^ 3 * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := by ring
      have h2 : 1296 * C_τ * (Real.log (2 * (X : ℝ)) + 1) ^ 3 ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := by
        have hC_sq : C_τ ≤ (C_τ + 1) ^ 2 := by nlinarith
        have hl34 : (Real.log (2 * (X : ℝ)) + 1) ^ 3 ≤ (Real.log (2 * (X : ℝ)) + 1) ^ 4 :=
          pow_le_pow_right₀ hlog1_ge (by decide)
        calc 1296 * C_τ * (Real.log (2 * (X : ℝ)) + 1) ^ 3
            = 1296 * (C_τ * (Real.log (2 * (X : ℝ)) + 1) ^ 3) := by ring
          _ ≤ 1000000 * ((C_τ + 1) ^ 2 * (Real.log (2 * (X : ℝ)) + 1) ^ 4) :=
              mul_le_mul (by norm_num) (mul_le_mul hC_sq hl34 (by positivity) (by positivity))
                (by positivity) (by norm_num)
          _ = 1000000 * (C_τ + 1) ^ 2 * (Real.log (2 * (X : ℝ)) + 1) ^ 4 := by ring
          _ ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) := hpoly4X
      have h3 : (2 * (X : ℝ)) ^ (2 / 1000000 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (5 / 1000000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hX_pos.le]
        have h2r : (2 : ℝ) ^ (2 / 1000000 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 / 1000000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
        have h4 : (4 : ℝ) ≤ (X : ℝ) ^ (3 / 1000000 : ℝ) := by
          calc (4 : ℝ) ≤ (100000 : ℝ) := by norm_num
            _ ≤ (X : ℝ) ^ (1 / 1000000 : ℝ) := hXgap
            _ ≤ (X : ℝ) ^ (3 / 1000000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        calc (2 : ℝ) ^ (2 / 1000000 : ℝ) * (X : ℝ) ^ (2 / 1000000 : ℝ)
            ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (3 / 1000000 : ℝ)) * (X : ℝ) ^ (2 / 1000000 : ℝ) := by
              gcongr; linarith
          _ = (1 / 2 : ℝ) * (X : ℝ) ^ (5 / 1000000 : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; norm_num
      calc _ ≤ (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (X : ℝ)) ^ (1 / 1000000 : ℝ) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ = (2 * (X : ℝ)) ^ (2 / 1000000 : ℝ) := by rw [← Real.rpow_add h2X_pos]; norm_num
        _ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (5 / 1000000 : ℝ) := h3
    calc _ ≤ ∑ j ∈ JA, ∑ k ∈ JB,
            ‖∑ m' ∈ Finset.Ioc (max A_lo (2 ^ j)) (min A_hi (2 * 2 ^ j)),
              ∑ n ∈ Finset.Ioc (max B_lo (2 ^ k)) (min B_hi (2 * 2 ^ k)),
                if s * L_low < m' * n ∧ m' * n ≤ s * U_hi ∧ Nat.ModEq 18 (m' * n - 2) c then
                  a_fn m' * b_fn n *
                    (Task73ba2e7b574_base_proof.Section3MinorArcs.rosserSieveVal false (fun _ => false) (fun _ => 2)
                      {1} B_set ∅ w_b (fun _ => 1) (m' * n - 2) : ℂ) *
                    Ex (α * ((m' * n - 2 : ℕ) : ℝ))
                else 0‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
      _ ≤ ∑ _j ∈ JA, ∑ _k ∈ JB, (324 * A_max * B_max * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ)) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hbox_bnd j hj k hk
      _ = ((JA.card : ℝ) * (JB.card : ℝ) * (324 * A_max * B_max)) * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((1 / 2 : ℝ) * (X : ℝ) ^ (5 / 1000000 : ℝ)) * (X : ℝ) ^ (1 - 60 / 1000000 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; norm_num
  -- Combine Terms 0, 1, 2, 3
  rw [hT0, zero_add]
  calc ‖OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
          (OAI.Problem337.Vaughan.shortPart U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log) -
        OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
          (OAI.Problem337.Vaughan.typeICoefficient U U * ArithmeticFunction.zeta) +
        OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
          (OAI.Problem337.Vaughan.typeIICoefficient U * OAI.Problem337.Vaughan.longPart U Λ)‖
      ≤ ‖OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
            (OAI.Problem337.Vaughan.shortPart U (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log)‖ +
        ‖OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
            (OAI.Problem337.Vaughan.typeICoefficient U U * ArithmeticFunction.zeta)‖ +
        ‖OAI.Problem337.Vaughan.weightedSum (Finset.Ioc 0 U_hi) w'
            (OAI.Problem337.Vaughan.typeIICoefficient U * OAI.Problem337.Vaughan.longPart U Λ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
        linarith [hT1, hT2, hT3, show (0 : ℝ) ≤ (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) by positivity]

private lemma abel_decreasing_Ioc {L U : ℕ} (a : ℕ → ℝ) (f : ℕ → ℂ) (B : ℝ)
    (hLU : L ≤ U) (hB : 0 ≤ B)
    (ha_nn : ∀ n ∈ Finset.Ioc L U, 0 ≤ a n)
    (ha_anti : ∀ n ∈ Finset.Ico (L + 1) U, a (n + 1) ≤ a n)
    (hpart : ∀ M ∈ Finset.Ioc L U, ‖∑ n ∈ Finset.Ioc L M, f n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc L U, (a n : ℂ) * f n‖ ≤ (if L < U then a (L + 1) else 0) * B := by
  by_cases hlt : L < U
  · rw [if_pos hlt]
    -- Use `S m = ∑ n ∈ Ioc L m, f n`, `S L = 0`, `f n = S n - S (n - 1)`
    let S : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc L m, f n
    have hsum_eq : ∑ n ∈ Finset.Ioc L U, (a n : ℂ) * f n =
        (a U : ℂ) * S U + ∑ k ∈ Finset.Ico (L + 1) U, ((a k - a (k + 1) : ℝ) : ℂ) * S k := by
      have hdiff : ∀ n ∈ Finset.Ioc L U, f n = S n - S (n - 1) := fun n hn => by
        have hLn : L < n := (Finset.mem_Ioc.mp hn).1
        have hsplit : Finset.Ioc L n = insert n (Finset.Ioc L (n - 1)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : n ∉ Finset.Ioc L (n - 1) := by simp only [Finset.mem_Ioc]; omega
        dsimp [S]; rw [hsplit, Finset.sum_insert hnot]; ring
      have htel : ∀ M : ℕ, L + 1 ≤ M →
          ∑ n ∈ Finset.Ioc L M, (a n : ℂ) * (S n - S (n - 1)) =
            (a M : ℂ) * S M + ∑ k ∈ Finset.Ico (L + 1) M, ((a k - a (k + 1) : ℝ) : ℂ) * S k := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          have hI : Finset.Ioc L (L + 1) = {L + 1} := by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
          have hS0 : S L = 0 := by dsimp [S]; rw [Finset.Ioc_self, Finset.sum_empty]
          rw [hI, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
          simp [hS0]
        | succ m hm ihm =>
          have hI : Finset.Ioc L (m + 1) = insert (m + 1) (Finset.Ioc L m) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Ioc L m := by simp only [Finset.mem_Ioc]; omega
          rw [hI, Finset.sum_insert hnot, ihm, Finset.sum_Ico_succ_top hm]
          push_cast; ring
      rw [Finset.sum_congr rfl fun n hn => by rw [hdiff n hn]]
      exact htel U hlt
    rw [hsum_eq]
    have htel_a : a U + ∑ k ∈ Finset.Ico (L + 1) U, (a k - a (k + 1)) = a (L + 1) := by
      have h : ∀ M, L + 1 ≤ M → a M + ∑ k ∈ Finset.Ico (L + 1) M, (a k - a (k + 1)) = a (L + 1) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ihm => rw [Finset.sum_Ico_succ_top hm]; linarith
      exact h U hlt
    calc ‖(a U : ℂ) * S U + ∑ k ∈ Finset.Ico (L + 1) U, ((a k - a (k + 1) : ℝ) : ℂ) * S k‖
        ≤ ‖(a U : ℂ) * S U‖ + ∑ k ∈ Finset.Ico (L + 1) U, ‖((a k - a (k + 1) : ℝ) : ℂ) * S k‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ = |a U| * ‖S U‖ + ∑ k ∈ Finset.Ico (L + 1) U, |a k - a (k + 1)| * ‖S k‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ a U * B + ∑ k ∈ Finset.Ico (L + 1) U, (a k - a (k + 1)) * B := by
          have haU := ha_nn U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)
          rw [abs_of_nonneg haU]
          refine add_le_add (mul_le_mul_of_nonneg_left (hpart U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)) haU)
            (Finset.sum_le_sum fun k hk => ?_)
          have hsub_nn : 0 ≤ a k - a (k + 1) := sub_nonneg.mpr (ha_anti k hk)
          rw [abs_of_nonneg hsub_nn]
          exact mul_le_mul_of_nonneg_left
            (hpart k (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega, (Finset.mem_Ico.mp hk).2.le⟩)) hsub_nn
      _ = (a U + ∑ k ∈ Finset.Ico (L + 1) U, (a k - a (k + 1))) * B := by rw [← Finset.sum_mul]; ring
      _ = a (L + 1) * B := by rw [htel_a]
  · rw [if_neg hlt, zero_mul, Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]

private lemma prime_power_card_le (U : ℕ) :
    (((Finset.Ioc 0 U).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) ≤
      (Nat.sqrt U : ℝ) * ((Nat.log 2 U : ℝ) + 1) := by
  by_cases hU : U < 4
  · have hemp : (Finset.Ioc 0 U).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro n hn
      have h1 := Finset.mem_filter.mp hn
      have h2 := Finset.mem_Ioc.mp h1.1
      have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h1.2.2
      have h2n : 2 ≤ n := hpp.two_le
      have hn3 : n ≤ 3 := by omega
      interval_cases n
      · exact h1.2.1 (by decide)
      · exact h1.2.1 (by decide)
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · -- Each `n = p^k` (`k ≥ 2`, `p` prime) has `p ≤ Nat.sqrt U` and `2 ≤ k ≤ Nat.log 2 U`!
    let S_pk := (Finset.Icc 1 (Nat.sqrt U)) ×ˢ (Finset.Icc 2 (Nat.log 2 U))
    have hsub : (Finset.Ioc 0 U).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
        S_pk.image (fun pk => pk.1 ^ pk.2) := by
      intro n hn
      have h1 := Finset.mem_filter.mp hn
      have h2 := Finset.mem_Ioc.mp h1.1
      obtain ⟨p, k, hp, hk_pos, rfl⟩ := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h1.2.2
      have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
      have hk2 : 2 ≤ k := by
        by_contra hlt2; have : k = 1 := by omega
        subst this; simp at h1; exact h1.2.1 hp_nat
      have hp_sq : p * p ≤ U := by
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp_nat.one_lt.le hk2
          _ ≤ U := h2.2
      have hp_le : p ≤ Nat.sqrt U := Nat.le_sqrt.mpr hp_sq
      have hk_le : k ≤ Nat.log 2 U := by
        have h2k : 2 ^ k ≤ U := (Nat.pow_le_pow_left hp_nat.two_le k).trans h2.2
        exact Nat.le_log_of_pow_le (by decide) h2k
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp_nat.one_lt.le, hp_le⟩,
        Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
    have hcard : ((Finset.Ioc 0 U).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
        Nat.sqrt U * (Nat.log 2 U + 1) := by
      calc _ ≤ (S_pk.image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hsub
        _ ≤ S_pk.card := Finset.card_image_le
        _ = (Finset.Icc 1 (Nat.sqrt U)).card * (Finset.Icc 2 (Nat.log 2 U)).card := Finset.card_product _ _
        _ ≤ Nat.sqrt U * (Nat.log 2 U + 1) := by
            rw [Nat.card_Icc, Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast hcard

set_option maxHeartbeats 600000 in
private lemma minor_sieved_prime19_minusTwo_impl :
    ∀ᶠ X : ℕ in atTop,
      ∀ (D_b P₁ L_low U_hi c s : ℕ) (B_set : Finset ℕ) (w_b : ℕ → ℝ) (α : ℝ),
        ¬ CompactCramer.ChenBridge.IsMajorArc X α →
        c ∈ CompactCramer.R18 →
        (s = 1 ∨ s = 3) →
        CompactCramer.ChenBridge.L_cut X / 4 ≤ L_low →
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
                Ex (α * ((s * q - 2 : ℕ) : ℝ))
            else 0‖ ≤ (X : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
  have hL_ge := rpow_ev_ge_impl (1000 : ℝ) (by norm_num : (0 : ℝ) < 99 / 100)
  have hX_big := Task73ba2e7b574_base_proof.ev_rpow_ge_const (by norm_num : (0 : ℝ) < 1 / 1000000) (1000 : ℝ)
  have hpoly := log_pow_le_rpow_ev (100 : ℝ) 2 (1 / 100 : ℝ) (by norm_num)
  filter_upwards [minor_sieved_vonMangoldt_minusTwo_Ioc, hL_ge, hX_big, hpoly,
      eventually_ge_atTop (10000 : ℕ)] with X hvm_X hLge hXbig hpolyX hX10000
  intro D_b P₁ L_low U_hi c s B_set w_b α hmin hcR18 hs hLcut hLU hsU hDb_pos hP1_5 hDb_le hB_cond hw_b
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
  have h2X1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  have hs_pos : 0 < s := by omega
  have hL_ge10 : 10 ≤ L_low := by
    have h1 : (2 * (X : ℝ)) ^ (99 / 100 : ℝ) - 1 ≤ (CompactCramer.ChenBridge.L_cut X : ℝ) := by
      dsimp [CompactCramer.ChenBridge.L_cut]
      have := Nat.lt_floor_add_one ((2 * (X : ℝ)) ^ (99 / 100 : ℝ)); linarith
    have h2 : 100 ≤ CompactCramer.ChenBridge.L_cut X := by exact_mod_cast (by linarith : (100 : ℝ) ≤ (CompactCramer.ChenBridge.L_cut X : ℝ))
    omega
  have hB_card : (B_set.card : ℝ) ≤ (D_b : ℝ) := by
    have hsub : B_set ⊆ Finset.Icc 1 D_b := fun d hd => Finset.mem_Icc.mpr ⟨(hB_cond d hd).1, (hB_cond d hd).2.1⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hsum_wb_le : ∀ n : ℕ, |∑ d_b ∈ B_set, if d_b ∣ n then w_b d_b else 0| ≤ (D_b : ℝ) := fun n => by
    calc |∑ d_b ∈ B_set, if d_b ∣ n then w_b d_b else 0|
        ≤ ∑ d_b ∈ B_set, |if d_b ∣ n then w_b d_b else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d_b ∈ B_set, (1 : ℝ) := Finset.sum_le_sum fun d hd => by split_ifs; exact hw_b d hd; simp
      _ = (B_set.card : ℝ) := by simp
      _ ≤ (D_b : ℝ) := hB_card
  let U' := min U_hi ((2 * X) / s)
  have hsU' : s * U' ≤ 2 * X := (Nat.mul_le_mul_left s (min_le_right _ _)).trans (Nat.mul_div_le (2 * X) s)
  have hU'_le_U : U' ≤ U_hi := min_le_left _ _
  have hU_sub_U' : U_hi - U' ≤ 2 := by
    have : 2 * X < s * ((2 * X) / s + 1) := Nat.lt_mul_div_succ (2 * X) hs_pos
    have : s * U_hi ≤ s * ((2 * X) / s + 1) + 2 := by omega
    have : U_hi ≤ (2 * X) / s + 2 := by nlinarith
    omega
  -- Split `Ioc L_low U_hi` into `Ioc L_low (max L_low U')` + at most 2 endpoints
  let U_m := max L_low U'
  have hsplit : (∑ q ∈ Finset.Ioc L_low U_hi,
        if Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18] then
          ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
            Ex (α * ((s * q - 2 : ℕ) : ℝ))
        else 0) =
      (∑ q ∈ Finset.Ioc L_low U_m,
        if Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18] then
          ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
            Ex (α * ((s * q - 2 : ℕ) : ℝ))
        else 0) +
      (∑ q ∈ Finset.Ioc U_m U_hi,
        if Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18] then
          ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
            Ex (α * ((s * q - 2 : ℕ) : ℝ))
        else 0) := by
    have hdisj : Disjoint (Finset.Ioc L_low U_m) (Finset.Ioc U_m U_hi) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hun : Finset.Ioc L_low U_hi = Finset.Ioc L_low U_m ∪ Finset.Ioc U_m U_hi := by
      ext q; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    rw [hun, Finset.sum_union hdisj]
  have hend_bnd : ‖∑ q ∈ Finset.Ioc U_m U_hi,
        if Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18] then
          ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
            Ex (α * ((s * q - 2 : ℕ) : ℝ))
        else 0‖ ≤ 2 * (D_b : ℝ) := by
    calc _ ≤ ∑ q ∈ Finset.Ioc U_m U_hi, (D_b : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]; exact hsum_wb_le _
          · rw [norm_zero]; positivity
      _ = ((Finset.Ioc U_m U_hi).card : ℝ) * (D_b : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (D_b : ℝ) := by
          gcongr; rw [Nat.card_Ioc]; exact_mod_cast (by omega : U_hi - U_m ≤ 2)
  -- On `Ioc L_low U_m`, if `U_m = L_low` it is 0; else `U_m = U'` and `s * U' ≤ 2 * X`!
  have hmain_bnd : ‖∑ q ∈ Finset.Ioc L_low U_m,
        if Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18] then
          ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
            Ex (α * ((s * q - 2 : ℕ) : ℝ))
        else 0‖ ≤
      (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) +
      (Nat.sqrt (2 * X) : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) * (D_b : ℝ) := by
    by_cases hLU' : L_low < U'
    · have hUm_eq : U_m = U' := max_eq_right hLU'.le
      rw [hUm_eq]
      let f_vm : ℕ → ℂ := fun q =>
        if (s * q - 2) ≡ c [MOD 18] then
          (ArithmeticFunction.vonMangoldt q : ℂ) *
            ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
            Ex (α * ((s * q - 2 : ℕ) : ℝ))
        else 0
      let a_log : ℕ → ℝ := fun q => 1 / Real.log (q : ℝ)
      have hdiff_pp :
          (∑ q ∈ Finset.Ioc L_low U',
            if Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18] then
              ((∑ d_b ∈ B_set, if d_b ∣ (s * q - 2) then w_b d_b else 0 : ℝ) : ℂ) *
                Ex (α * ((s * q - 2 : ℕ) : ℝ))
            else 0) =
          (∑ q ∈ Finset.Ioc L_low U', (a_log q : ℂ) * f_vm q) -
          (∑ q ∈ (Finset.Ioc L_low U').filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0),
            (a_log q : ℂ) * f_vm q) := by
        rw [eq_sub_iff_add_eq, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq10 : 10 < q := lt_of_le_of_lt hL_ge10 (Finset.mem_Ioc.mp hq).1
        have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
        by_cases hp : Nat.Prime q
        · have hvm_p : ArithmeticFunction.vonMangoldt q = Real.log (q : ℝ) :=
            ArithmeticFunction.vonMangoldt_apply_prime hp
          simp only [hp, true_and, not_true_eq_false, false_and, ↓reduceIte, add_zero]
          dsimp [f_vm, a_log]
          by_cases hc : (s * q - 2) ≡ c [MOD 18]
          · rw [if_pos hc, if_pos hc, hvm_p]
            symm
            rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hlog_pos.ne',
              Complex.ofReal_one, one_mul]
          · rw [if_neg hc, if_neg hc, mul_zero]
        · rw [if_neg (fun h => hp h.1), zero_add]
          by_cases hvm0 : ArithmeticFunction.vonMangoldt q = 0
          · rw [if_neg (fun h => h.2 hvm0)]
            dsimp [f_vm]; simp [hvm0]
          · rw [if_pos ⟨hp, hvm0⟩]
      rw [hdiff_pp]
      have habel : ‖∑ q ∈ Finset.Ioc L_low U', (a_log q : ℂ) * f_vm q‖ ≤
          (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) := by
        have h1 := abel_decreasing_Ioc a_log f_vm ((X : ℝ) ^ (1 - 55 / 1000000 : ℝ)) hLU'.le (by positivity)
          (fun q hq => by
            dsimp [a_log]; have hq10 : 10 < q := lt_of_le_of_lt hL_ge10 (Finset.mem_Ioc.mp hq).1
            exact div_nonneg zero_le_one (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).le)
          (fun q hq => by
            dsimp [a_log]; have hq10 : 10 < q := by have := (Finset.mem_Ico.mp hq).1; omega
            exact div_le_div_of_nonneg_left zero_le_one (Real.log_pos (by exact_mod_cast (by omega : 1 < q)))
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) (by push_cast; linarith)))
          (fun M hM => hvm_X D_b P₁ L_low M c s B_set w_b α hmin hcR18 hs hLcut
            (Finset.mem_Ioc.mp hM).1.le ((Nat.mul_le_mul_left s (Finset.mem_Ioc.mp hM).2).trans hsU')
            hDb_pos hP1_5 hDb_le hB_cond hw_b)
        rw [if_pos hLU'] at h1
        have ha_le1 : a_log (L_low + 1) ≤ 1 := by
          dsimp [a_log]
          have hlog_ge1 : (1 : ℝ) ≤ Real.log ((L_low + 1 : ℕ) : ℝ) := by
            have hexp : Real.exp 1 ≤ ((L_low + 1 : ℕ) : ℝ) := by
              have : (11 : ℝ) ≤ ((L_low + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 11 ≤ L_low + 1)
              linarith [Real.exp_one_lt_d9]
            rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp
          exact div_le_one_of_le₀ hlog_ge1 (by linarith)
        exact h1.trans (mul_le_of_le_one_left (by positivity) ha_le1)
      have hpp_bnd : ‖∑ q ∈ (Finset.Ioc L_low U').filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0),
            (a_log q : ℂ) * f_vm q‖ ≤
          (Nat.sqrt (2 * X) : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) * (D_b : ℝ) := by
        have hpt : ∀ q ∈ (Finset.Ioc L_low U').filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0),
            ‖(a_log q : ℂ) * f_vm q‖ ≤ (D_b : ℝ) := fun q hq => by
          have hq10 : 10 < q := lt_of_le_of_lt hL_ge10 (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
          have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
          dsimp [a_log, f_vm]
          split_ifs
          · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, norm_Ex, mul_one,
              abs_of_pos (div_pos one_pos hlog_pos), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hvm_le : ArithmeticFunction.vonMangoldt q ≤ Real.log (q : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            have h1 : 1 / Real.log (q : ℝ) * ArithmeticFunction.vonMangoldt q ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one hlog_pos]; exact hvm_le
            calc (1 / Real.log (q : ℝ)) * (ArithmeticFunction.vonMangoldt q * |∑ d_b ∈ B_set, if d_b ∣ s * q - 2 then w_b d_b else 0|)
                = (1 / Real.log (q : ℝ) * ArithmeticFunction.vonMangoldt q) * |∑ d_b ∈ B_set, if d_b ∣ s * q - 2 then w_b d_b else 0| := by ring
              _ ≤ 1 * (D_b : ℝ) := mul_le_mul h1 (hsum_wb_le _) (abs_nonneg _) zero_le_one
              _ = (D_b : ℝ) := one_mul _
          · simp
        have hsub : (Finset.Ioc L_low U').filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0) ⊆
            (Finset.Ioc 0 (2 * X)).filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0) :=
          Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc (Nat.zero_le _) (by nlinarith))
        calc _ ≤ ∑ _q ∈ (Finset.Ioc L_low U').filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0), (D_b : ℝ) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
          _ = (((Finset.Ioc L_low U').filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0)).card : ℝ) * (D_b : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (((Finset.Ioc 0 (2 * X)).filter (fun q => ¬ Nat.Prime q ∧ ArithmeticFunction.vonMangoldt q ≠ 0)).card : ℝ) * (D_b : ℝ) := by
              gcongr
          _ ≤ (Nat.sqrt (2 * X) : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) * (D_b : ℝ) :=
              mul_le_mul_of_nonneg_right (prime_power_card_le (2 * X)) (by positivity)
      exact (norm_sub_le _ _).trans (add_le_add habel hpp_bnd)
    · have hUm_eq : U_m = L_low := max_eq_left (Nat.le_of_not_lt hLU')
      rw [hUm_eq, Finset.Ioc_self, Finset.sum_empty, norm_zero]; positivity
  -- Numerical combination: `X^(1-55e-6) + √(2X)*(log2(2X)+1)*D_b + 2*D_b ≤ X^(1-52e-6)`
  have hcomb : (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) +
      (Nat.sqrt (2 * X) : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) * (D_b : ℝ) + 2 * (D_b : ℝ) ≤
      (X : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
    have h1 : (X : ℝ) ^ (1 - 55 / 1000000 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
      have h2_le : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 1000000 : ℝ) := by
        calc (2 : ℝ) ≤ 1000 := by norm_num
          _ ≤ (X : ℝ) ^ (1 / 1000000 : ℝ) := hXbig
          _ ≤ (X : ℝ) ^ (3 / 1000000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      calc (X : ℝ) ^ (1 - 55 / 1000000 : ℝ)
          = (1 / 2 : ℝ) * (2 * (X : ℝ) ^ (1 - 55 / 1000000 : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ (3 / 1000000 : ℝ) * (X : ℝ) ^ (1 - 55 / 1000000 : ℝ)) := by gcongr
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; congr 2; norm_num
    have h2 : (Nat.sqrt (2 * X) : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) * (D_b : ℝ) + 2 * (D_b : ℝ) ≤
        (1 / 2 : ℝ) * (X : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
      have hsq : (Nat.sqrt (2 * X) : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        rw [Real.le_sqrt (by positivity) h2X_pos.le]
        have : Nat.sqrt (2 * X) * Nat.sqrt (2 * X) ≤ 2 * X := Nat.sqrt_le (2 * X)
        rw [sq]; exact_mod_cast this
      have hlog2 : (Nat.log 2 (2 * X) : ℝ) + 1 ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 (2 * X) ≤ 2 * (X : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * X ≠ 0)
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog
        have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [show (0 : ℝ) ≤ (Nat.log 2 (2 * X) : ℝ) by positivity]
      have hlog_nn : 1 ≤ Real.log (2 * (X : ℝ)) + 1 := by linarith [Real.log_nonneg h2X1]
      have hsq_ge1 : (1 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := Real.one_le_rpow h2X1 (by norm_num)
      have h1' : (Nat.sqrt (2 * X) : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) * (D_b : ℝ) + 2 * (D_b : ℝ) ≤
          4 * (Real.log (2 * (X : ℝ)) + 1) * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by
        have ha : (Nat.sqrt (2 * X) : ℝ) * ((Nat.log 2 (2 * X) : ℝ) + 1) * (D_b : ℝ) ≤
            (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (Real.log (2 * (X : ℝ)) + 1)) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by gcongr
        have hb : 2 * (D_b : ℝ) ≤ 2 * (Real.log (2 * (X : ℝ)) + 1) * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by
          have : (1 : ℝ) ≤ (Real.log (2 * (X : ℝ)) + 1) * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := one_le_mul_of_one_le_of_one_le hlog_nn hsq_ge1
          nlinarith [show 0 ≤ (D_b : ℝ) by positivity, hDb_le]
        linarith
      have hpoly' : 8 * (Real.log (2 * (X : ℝ)) + 1) ≤ (2 * (X : ℝ)) ^ (1 / 100 : ℝ) := by
        have hl12 : Real.log (2 * (X : ℝ)) + 1 ≤ (Real.log (2 * (X : ℝ)) + 1) ^ 2 := by nlinarith
        linarith [hpolyX]
      have h2X_le : (2 * (X : ℝ)) ^ (1 / 100 + 1 / 2 + 16 / 10000 : ℝ) ≤ (X : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hX_pos.le]
        have h2r : (2 : ℝ) ^ (1 / 100 + 1 / 2 + 16 / 10000 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 100 + 1 / 2 + 16 / 10000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
        have h2X_gap : (2 : ℝ) ≤ (X : ℝ) ^ (1 - 52 / 1000000 - (1 / 100 + 1 / 2 + 16 / 10000) : ℝ) :=
          (by norm_num : (2 : ℝ) ≤ 1000).trans (hXbig.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
        calc (2 : ℝ) ^ (1 / 100 + 1 / 2 + 16 / 10000 : ℝ) * (X : ℝ) ^ (1 / 100 + 1 / 2 + 16 / 10000 : ℝ)
            ≤ (X : ℝ) ^ (1 - 52 / 1000000 - (1 / 100 + 1 / 2 + 16 / 10000) : ℝ) *
                (X : ℝ) ^ (1 / 100 + 1 / 2 + 16 / 10000 : ℝ) := by gcongr; exact h2r.trans h2X_gap
          _ = (X : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
      have hhalf : 4 * (Real.log (2 * (X : ℝ)) + 1) * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) ≤
          (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (1 / 100 + 1 / 2 + 16 / 10000 : ℝ) := by
        calc 4 * (Real.log (2 * (X : ℝ)) + 1) * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ)
            = (1 / 2 : ℝ) * ((8 * (Real.log (2 * (X : ℝ)) + 1)) * ((2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ))) := by ring
          _ ≤ (1 / 2 : ℝ) * ((2 * (X : ℝ)) ^ (1 / 100 : ℝ) * ((2 * (X : ℝ)) ^ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ))) := by gcongr
          _ = (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (1 / 100 + 1 / 2 + 16 / 10000 : ℝ) := by
              simp only [← Real.rpow_add h2X_pos]; ring_nf
      exact h1'.trans (hhalf.trans (by linarith))
    linarith
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith [hmain_bnd, hend_bnd, hcomb])

/-! ## Part 5: Instantiating `ChenGrhInputs` and `Step4ExtraInputs` -/

noncomputable def chenGrhInputs_impl : CompactCramer.ChenGrhInputs.{0, 0} where
  grh_C := Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose
  grh_C_pos := Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose_spec.1
  grh_prog := Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose_spec.2
  chen_A1_lower := by
    filter_upwards [Task73ba2e7b574_base_proof.chen_A1_density_lower] with x hx P₁ hP1 hP1z
    have h1 := hx P₁ hP1 hP1z
    dsimp only
    rw [totientSieve_sieveProduct_eq, totientSieve_mainSum_eq]
    exact h1
  chen_A2_upper := by
    filter_upwards [Task73ba2e7b574_base_proof.chen_A2_density_upper] with x hx P₁ hP1 hP1x
    obtain ⟨h1, h2⟩ := hx P₁ hP1 hP1x
    refine ⟨h1, ?_⟩
    rw [totientSieve_sieveProduct_eq]
    exact (Finset.sum_congr rfl fun (p : ℕ) _ => congrArg (fun t => 1 / ((p : ℝ) - 1) * t)
      (totientSieve_mainSum_eq P₁ (Task73ba2e7b574_base_proof.yp_a2 x p) hP1 _)).le.trans h2
  chen_M3_upper := by
    filter_upwards [Task73ba2e7b574_base_proof.chen_M3_density_upper] with x hx P₁ hP1 hP1x
    obtain ⟨h1, h2, h3⟩ := hx P₁ hP1 hP1x
    refine ⟨h1, h2, ?_⟩
    rw [totientSieve_sieveProduct_eq, totientSieve_mainSum_eq]
    exact h3
  chen_margin := Task73ba2e7b574_base_proof.chen_margin_pos
  grh_prime_twisted := Task73ba2e7b574_base_proof.grh_prime_twisted_sum
    Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose
    Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose_spec.1
    Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose_spec.2
  grh_triple_twisted := Task73ba2e7b574_base_proof.grh_triple_twisted_sum
    Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose
    Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose_spec.1
    Task73ba2e7b574_base_proof.Section3MinorArcs.grh_progression_bound.choose_spec.2
  minor_sieved_prime := fun K_max => by
    filter_upwards [Task73ba2e7b574_base_proof.Section3MinorArcs.minor_arc_sieved_prime_sum K_max] with
      X hX D_ros D_b P₁ L_low U_hi c use_p1 activeStep cap P1_set B_set P_prime_set w_b sign_ros α
      hmin hc hLcut hLU hU2X hDros hDb hP1 hDros_b hDb_b hP1_s hB_s hw_b hsign hcap hPp hros
    exact hX D_ros D_b P₁ L_low U_hi c use_p1 activeStep cap P1_set B_set P_prime_set w_b sign_ros α
      hmin hc hLcut hLU hU2X hDros hDb hP1 hDros_b hDb_b hP1_s hB_s hw_b hsign hcap hPp
      (fun s hs p₁ hp₁ hlt hst => by
        obtain ⟨hc1, hc2⟩ := hros s hs p₁ hp₁ hlt hst
        exact ⟨hc1, (capacity_iff _ _ _ _).mp hc2⟩)
  minor_S2_tail := by
    refine ⟨100, 1, le_rfl, zero_lt_one, ?_⟩
    have hP1_ev := rpow_ev_ge_impl (16 : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000)
    have h29_ev := rpow_ev_ge_impl (2 ^ 30 : ℝ) (by norm_num : (0 : ℝ) < 5 / 1000000)
    have hP1_wM3_ev := rpow_ev_ge_impl (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)
    filter_upwards [minor_S2_tail_gen CompactCramer.ChenBridge.chen10_S2_tail_b
        (fun X c n => by dsimp [CompactCramer.ChenBridge.chen10_S2_tail_b]; split_ifs <;> norm_num),
        hP1_ev, h29_ev, hP1_wM3_ev, eventually_ge_atTop (1000 : ℕ)] with
        X hS2 hP1X h29X hPwX hX1000
    intro P₁ D_ros D_b wM3 ι instF instD P r hP1_eq hwM3_eq hDros_eq hDb_eq hP_elem hDisj hchoices
      L_low U_hi c α hmin hcR18 hLcut hLU hU2X
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    have h2X1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    have h2X_cast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; rfl
    have hP1_lb : (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (P₁ : ℝ) := by
      rw [hP1_eq]; dsimp [CompactCramer.ChenBridge.chen10_P1]; rw [h2X_cast]; exact Nat.le_ceil _
    have hP1_5 : 5 ≤ P₁ := by exact_mod_cast (by linarith : (5 : ℝ) ≤ (P₁ : ℝ))
    have hDros_pos : 0 < D_ros := by
      rw [hDros_eq]; dsimp [CompactCramer.ChenBridge.chen10_D]; rw [h2X_cast]
      exact Nat.floor_pos.mpr (Real.one_le_rpow h2X1 (by norm_num))
    have hP1_le_wM3 : P₁ ≤ wM3 := by
      have hP1_ub : (P₁ : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) := by
        rw [hP1_eq]; dsimp [CompactCramer.ChenBridge.chen10_P1]; rw [h2X_cast]
        have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ))).le
        linarith
      have hD_lb : (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) / 2 ≤ (CompactCramer.ChenBridge.chen10_D (2 * X) : ℝ) := by
        dsimp [CompactCramer.ChenBridge.chen10_D]; rw [h2X_cast]
        have := Nat.lt_floor_add_one ((2 * (X : ℝ)) ^ (496 / 1000 : ℝ))
        have h16 : (16 : ℝ) ≤ (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) :=
          hPwX.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num))
        linarith
      have hw_lb : (2 * (X : ℝ)) ^ (1 / 5 : ℝ) ≤ (wM3 : ℝ) := by
        rw [hwM3_eq]; dsimp [CompactCramer.ChenBridge.chen10_wM3]
        refine le_trans ?_ (Nat.le_ceil _)
        have h1 : (2 * (X : ℝ)) ^ (3 / 10 : ℝ) ≤ (CompactCramer.ChenBridge.chen10_D (2 * X) : ℝ) := by
          calc (2 * (X : ℝ)) ^ (3 / 10 : ℝ) ≤ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (196 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (3 / 10 : ℝ) := by
                have h2 : (2 : ℝ) ≤ (2 * (X : ℝ)) ^ (196 / 1000 : ℝ) :=
                  (by norm_num : (2 : ℝ) ≤ 16).trans (hPwX.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)))
                nlinarith [show 0 ≤ (2 * (X : ℝ)) ^ (3 / 10 : ℝ) by positivity]
            _ = (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) / 2 := by rw [mul_assoc, ← Real.rpow_add h2X_pos]; norm_num; ring
            _ ≤ _ := hD_lb
        calc (2 * (X : ℝ)) ^ (1 / 5 : ℝ) = ((2 * (X : ℝ)) ^ (3 / 10 : ℝ)) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_mul h2X_pos.le]; norm_num
          _ ≤ (CompactCramer.ChenBridge.chen10_D (2 * X) : ℝ) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hcmp : 2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by
        calc 2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)
            ≤ (2 * (X : ℝ)) ^ (1 / 10 : ℝ) * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) := by gcongr; linarith
          _ = (2 * (X : ℝ)) ^ (1 / 10 + 55 / 1000000 : ℝ) := by rw [← Real.rpow_add h2X_pos]
          _ ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
      exact_mod_cast hP1_ub.trans (hcmp.trans hw_lb)
    have hchoices_nat : ∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
        ErdosStraus.BrunHooley.selectedProduct f ≤ D_b := by
      intro f hf
      have hf1 := hchoices f hf
      rw [one_mul] at hf1
      have hP1_ub : (P₁ : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) := by
        rw [hP1_eq]; dsimp [CompactCramer.ChenBridge.chen10_P1]; rw [h2X_cast]
        linarith [(Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ))).le]
      have hP29_le : (P₁ : ℝ) ^ 29 ≤ (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) - 1 := by
        have h1 : (P₁ : ℝ) ^ 29 ≤ (2 ^ 29 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ) := by
          calc (P₁ : ℝ) ^ 29 ≤ (2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)) ^ 29 := by gcongr
            _ = (2 ^ 29 : ℝ) * ((2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)) ^ 29 := by ring
            _ = (2 ^ 29 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ) := by
                rw [← Real.rpow_natCast ((2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)) 29, ← Real.rpow_mul h2X_pos.le]
                congr 2; norm_num
        have h2 : (2 ^ 29 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ) ≤
            (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by
          calc (2 ^ 29 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ)
              = (1 / 2 : ℝ) * ((2 ^ 30 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ)) := by ring
            _ ≤ (1 / 2 : ℝ) * ((2 * (X : ℝ)) ^ (5 / 1000000 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ)) := by gcongr
            _ = (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by
                rw [← Real.rpow_add h2X_pos]; congr 2; norm_num
        have hge2 : (2 : ℝ) ≤ (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) :=
          (by norm_num : (2 : ℝ) ≤ 16).trans (hP1X.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)))
        linarith
      have hDb_lb : (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) - 1 ≤ (D_b : ℝ) := by
        rw [hDb_eq]; dsimp [CompactCramer.ChenBridge.chen10_Db]; rw [h2X_cast]
        linarith [Nat.lt_floor_add_one ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ))]
      exact_mod_cast hf1.trans (hP29_le.trans hDb_lb)
    have hDb_eq' : D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) := by
      rw [hDb_eq]; dsimp [CompactCramer.ChenBridge.chen10_Db]; rw [h2X_cast]
    exact hS2 P₁ D_ros D_b wM3 ι P r hP1_5 hP1_lb hP1_le_wM3 (hwM3_eq.le) hDros_pos (hDros_eq.le)
      hDb_eq' hP_elem hDisj hchoices_nat L_low U_hi c α hmin hcR18 hLcut hLU hU2X
  minor_S3 := by
    refine ⟨100, 1, le_rfl, zero_lt_one, ?_⟩
    have hP1_ev := rpow_ev_ge_impl (16 : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000)
    have h29_ev := rpow_ev_ge_impl (2 ^ 30 : ℝ) (by norm_num : (0 : ℝ) < 5 / 1000000)
    have hP1_wM3_ev := rpow_ev_ge_impl (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)
    filter_upwards [minor_S3_gen, hP1_ev, h29_ev, hP1_wM3_ev, eventually_ge_atTop (1000 : ℕ)] with
        X hS3 hP1X h29X hPwX hX1000
    intro P₁ D_ros D_b wM3 ι instF instD P r hP1_eq hwM3_eq hDros_eq hDb_eq hP_elem hDisj hchoices
      L_low U_hi c α hmin hcR18 hLcut hLU hU2X
    have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by positivity
    have h2X1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    have h2X_cast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; rfl
    have hP1_lb : (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (P₁ : ℝ) := by
      rw [hP1_eq]; dsimp [CompactCramer.ChenBridge.chen10_P1]; rw [h2X_cast]; exact Nat.le_ceil _
    have hP1_5 : 5 ≤ P₁ := by exact_mod_cast (by linarith : (5 : ℝ) ≤ (P₁ : ℝ))
    have hDros_pos : 0 < D_ros := by
      rw [hDros_eq]; dsimp [CompactCramer.ChenBridge.chen10_D]; rw [h2X_cast]
      exact Nat.floor_pos.mpr (Real.one_le_rpow h2X1 (by norm_num))
    have hP1_le_wM3 : P₁ ≤ wM3 := by
      have hP1_ub : (P₁ : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) := by
        rw [hP1_eq]; dsimp [CompactCramer.ChenBridge.chen10_P1]; rw [h2X_cast]
        linarith [(Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ))).le]
      have hD_lb : (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) / 2 ≤ (CompactCramer.ChenBridge.chen10_D (2 * X) : ℝ) := by
        dsimp [CompactCramer.ChenBridge.chen10_D]; rw [h2X_cast]
        have := Nat.lt_floor_add_one ((2 * (X : ℝ)) ^ (496 / 1000 : ℝ))
        have h16 : (16 : ℝ) ≤ (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) :=
          hPwX.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num))
        linarith
      have hw_lb : (2 * (X : ℝ)) ^ (1 / 5 : ℝ) ≤ (wM3 : ℝ) := by
        rw [hwM3_eq]; dsimp [CompactCramer.ChenBridge.chen10_wM3]
        refine le_trans ?_ (Nat.le_ceil _)
        have h1 : (2 * (X : ℝ)) ^ (3 / 10 : ℝ) ≤ (CompactCramer.ChenBridge.chen10_D (2 * X) : ℝ) := by
          calc (2 * (X : ℝ)) ^ (3 / 10 : ℝ) ≤ (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (196 / 1000 : ℝ) * (2 * (X : ℝ)) ^ (3 / 10 : ℝ) := by
                have h2 : (2 : ℝ) ≤ (2 * (X : ℝ)) ^ (196 / 1000 : ℝ) :=
                  (by norm_num : (2 : ℝ) ≤ 16).trans (hPwX.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)))
                nlinarith [show 0 ≤ (2 * (X : ℝ)) ^ (3 / 10 : ℝ) by positivity]
            _ = (2 * (X : ℝ)) ^ (496 / 1000 : ℝ) / 2 := by rw [mul_assoc, ← Real.rpow_add h2X_pos]; norm_num; ring
            _ ≤ _ := hD_lb
        calc (2 * (X : ℝ)) ^ (1 / 5 : ℝ) = ((2 * (X : ℝ)) ^ (3 / 10 : ℝ)) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_mul h2X_pos.le]; norm_num
          _ ≤ (CompactCramer.ChenBridge.chen10_D (2 * X) : ℝ) ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have hcmp : 2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := by
        calc 2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)
            ≤ (2 * (X : ℝ)) ^ (1 / 10 : ℝ) * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) := by gcongr; linarith
          _ = (2 * (X : ℝ)) ^ (1 / 10 + 55 / 1000000 : ℝ) := by rw [← Real.rpow_add h2X_pos]
          _ ≤ (2 * (X : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)
      exact_mod_cast hP1_ub.trans (hcmp.trans hw_lb)
    have hchoices_nat : ∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
        ErdosStraus.BrunHooley.selectedProduct f ≤ D_b := by
      intro f hf
      have hf1 := hchoices f hf
      rw [one_mul] at hf1
      have hP1_ub : (P₁ : ℝ) ≤ 2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) := by
        rw [hP1_eq]; dsimp [CompactCramer.ChenBridge.chen10_P1]; rw [h2X_cast]
        linarith [(Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ))).le]
      have hP29_le : (P₁ : ℝ) ^ 29 ≤ (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) - 1 := by
        have h1 : (P₁ : ℝ) ^ 29 ≤ (2 ^ 29 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ) := by
          calc (P₁ : ℝ) ^ 29 ≤ (2 * (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)) ^ 29 := by gcongr
            _ = (2 ^ 29 : ℝ) * ((2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)) ^ 29 := by ring
            _ = (2 ^ 29 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ) := by
                rw [← Real.rpow_natCast ((2 * (X : ℝ)) ^ (55 / 1000000 : ℝ)) 29, ← Real.rpow_mul h2X_pos.le]
                congr 2; norm_num
        have h2 : (2 ^ 29 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ) ≤
            (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by
          calc (2 ^ 29 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ)
              = (1 / 2 : ℝ) * ((2 ^ 30 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ)) := by ring
            _ ≤ (1 / 2 : ℝ) * ((2 * (X : ℝ)) ^ (5 / 1000000 : ℝ) * (2 * (X : ℝ)) ^ (1595 / 1000000 : ℝ)) := by gcongr
            _ = (1 / 2 : ℝ) * (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) := by
                rw [← Real.rpow_add h2X_pos]; congr 2; norm_num
        have hge2 : (2 : ℝ) ≤ (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) :=
          (by norm_num : (2 : ℝ) ≤ 16).trans (hP1X.trans (Real.rpow_le_rpow_of_exponent_le h2X1 (by norm_num)))
        linarith
      have hDb_lb : (2 * (X : ℝ)) ^ (16 / 10000 : ℝ) - 1 ≤ (D_b : ℝ) := by
        rw [hDb_eq]; dsimp [CompactCramer.ChenBridge.chen10_Db]; rw [h2X_cast]
        linarith [Nat.lt_floor_add_one ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ))]
      exact_mod_cast hf1.trans (hP29_le.trans hDb_lb)
    have hDb_eq' : D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) := by
      rw [hDb_eq]; dsimp [CompactCramer.ChenBridge.chen10_Db]; rw [h2X_cast]
    exact hS3 P₁ D_ros D_b wM3 ι P r hP1_5 hP1_lb hP1_le_wM3 (hwM3_eq.le) hDros_pos (hDros_eq.le)
      hDb_eq' hP_elem hDisj hchoices_nat L_low U_hi c α hmin hcR18 hLcut hLU hU2X
  brun_upper_Bset := fun P r P₁ D_b Cfin hprime hDisj hsel hDb q hq =>
    Task73ba2e7b574_base_proof.Section3MinorArcs.brun_upper_Bset_field P r P₁ D_b Cfin hprime hDisj hsel hDb q hq
  brun_lower_Bset := fun P r P₁ D_b Cfin hprime hDisj hsel hDb q hq =>
    Task73ba2e7b574_base_proof.Section3MinorArcs.brun_lower_Bset_field P r P₁ D_b Cfin hprime hDisj hsel hDb q hq
  rosser_bridge := fun P₁ D_b s_div q use_p1 activeStep cap P1_set P_prime_set w_b c_brun
      hP1 hq hs_div hP1s hPp =>
    Task73ba2e7b574_base_proof.Section3MinorArcs.rosser_bridge_field P₁ D_b s_div q use_p1 activeStep
      cap P1_set P_prime_set w_b c_brun hP1 hq hs_div hP1s hPp

set_option maxHeartbeats 800000 in
private lemma minor_tailSplit19_impl :
    ∃ (X₀ : ℕ) (Cfin : ℝ), 100 ≤ X₀ ∧ 0 < Cfin ∧
    ∀ᶠ X : ℕ in atTop,
      ∀ (P₁ D_ros D_b wM3 : ℕ)
        (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
        P₁ = max 5 (CompactCramer.Y_mid X) →
        P₁ ≤ wM3 →
        wM3 ≤ CompactCramer.ChenBridge.chen10_wM3 (2 * X) →
        0 < D_ros →
        D_ros ≤ CompactCramer.ChenBridge.chen10_D (2 * X) →
        D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) →
        (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
        Pairwise (fun j k => Disjoint (P j) (P k)) →
        (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
          ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
        ∀ (L_low U_hi c : ℕ) (α : ℝ),
          ¬ CompactCramer.ChenBridge.IsMajorArc X α →
          c ∈ CompactCramer.R18 →
          CompactCramer.ChenBridge.L_cut X ≤ L_low →
          L_low ≤ U_hi → U_hi ≤ 2 * X →
          ‖∑ p ∈ Finset.Ioc L_low U_hi,
            if Nat.ModEq 18 p c then
              (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
                if m * n = p + 2 then
                  (CompactCramer.ChenBridge.chen10_S2_tail_a X m : ℂ) *
                  ((if CompactCramer.sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
                        CompactCramer.ChenBridge.chen10_z (2 * X) ≤ p₂ ∧ p₂ < p₃ ∧
                        n / CompactCramer.sOf c = p₂ * p₃
                    then (1 : ℝ) else 0) : ℂ) *
                    ((CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                      ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
                        if d ∣ p then
                          MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                            (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
                        else 0 : ℝ) : ℂ)
                else 0) * Ex (α * (p : ℝ))
            else 0‖ ≤
          (X : ℝ) ^ (1 - 56 / 1000000 : ℝ) := by
  refine ⟨100, 1, le_rfl, zero_lt_one, ?_⟩
  let b_fn : ℕ → ℕ → ℕ → ℝ := fun X c n =>
    if CompactCramer.sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
        CompactCramer.ChenBridge.chen10_z (2 * X) ≤ p₂ ∧ p₂ < p₃ ∧
        n / CompactCramer.sOf c = p₂ * p₃ then 1 else 0
  filter_upwards [minor_S2_tail_gen b_fn (fun X c n => by dsimp [b_fn]; split_ifs <;> norm_num)] with X hX
  intro P₁ D_ros D_b wM3 ι instF instD P r hP1_eq hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
    hP_elem hDisj hchoices L_low U_hi c α hmin hcR18 hLcut hLU hU2X
  have hP1_5 : 5 ≤ P₁ := hP1_eq ▸ le_max_left 5 _
  have hP1_lb : (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (P₁ : ℝ) := by
    rw [hP1_eq]
    have hY : (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (CompactCramer.Y_mid X : ℝ) := by
      dsimp [CompactCramer.Y_mid]; exact Nat.le_ceil _
    exact hY.trans (by exact_mod_cast le_max_right 5 (CompactCramer.Y_mid X))
  refine (le_of_eq ?_).trans (hX P₁ D_ros D_b wM3 ι P r hP1_5 hP1_lb hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
    hP_elem hDisj hchoices L_low U_hi c α hmin hcR18 hLcut hLU hU2X)
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc18 : p ≡ c [MOD 18]
  · rw [if_pos hc18, if_pos hc18]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    by_cases hmn : m * n = p + 2
    · rw [if_pos hmn, if_pos hmn]
      congr 2; dsimp [b_fn]; split_ifs <;> rfl
    · rw [if_neg hmn, if_neg hmn]
  · rw [if_neg hc18, if_neg hc18]

set_option maxHeartbeats 800000 in
private lemma minor_S3_19_impl :
    ∃ (X₀ : ℕ) (Cfin : ℝ), 100 ≤ X₀ ∧ 0 < Cfin ∧
    ∀ᶠ X : ℕ in atTop,
      ∀ (P₁ D_ros D_b wM3 : ℕ)
        (ι : Type) [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (r : ι → ℕ),
        P₁ = max 5 (CompactCramer.Y_mid X) →
        P₁ ≤ wM3 →
        wM3 ≤ CompactCramer.ChenBridge.chen10_wM3 (2 * X) →
        0 < D_ros →
        D_ros ≤ CompactCramer.ChenBridge.chen10_D (2 * X) →
        D_b = Nat.floor ((2 * (X : ℝ)) ^ (16 / 10000 : ℝ)) →
        (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
        Pairwise (fun j k => Disjoint (P j) (P k)) →
        (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
          ErdosStraus.BrunHooley.selectedProduct f ≤ D_b) →
        ∀ (L_low U_hi c : ℕ) (α : ℝ),
          ¬ CompactCramer.ChenBridge.IsMajorArc X α →
          c ∈ CompactCramer.R18 →
          CompactCramer.ChenBridge.L_cut X ≤ L_low →
          L_low ≤ U_hi → U_hi ≤ 2 * X →
          ‖∑ k ∈ Finset.range (CompactCramer.ChenBridge.chen10_e3_K (2 * X)),
            ∑ p ∈ Finset.Ioc L_low U_hi,
              if Nat.ModEq 18 p c then
                (∑ m ∈ Finset.Ioc 0 (2 * X), ∑ n ∈ Finset.Ioc 0 (2 * X),
                  if m * n = p + 2 then
                    (CompactCramer.ChenBridge.chen10_e3_a (2 * X) k m : ℂ) *
                    (CompactCramer.ChenBridge.chen10_e3_b (2 * X) c k n : ℂ) *
                      ((CompactCramer.ChenBridge.brunUpper P (fun q => if q ∣ p then (1 : ℝ) else 0) r *
                        ∑ d ∈ (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3).divisors,
                          if d ∣ p then
                            MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
                              (CompactCramer.ChenBridge.prodPrimesIco P₁ wM3) D_ros d
                          else 0 : ℝ) : ℂ)
                  else 0) * Ex (α * (p : ℝ))
              else 0‖ ≤
          (X : ℝ) ^ (1 - 56 / 1000000 : ℝ) := by
  refine ⟨100, 1, le_rfl, zero_lt_one, ?_⟩
  filter_upwards [minor_S3_gen] with X hX
  intro P₁ D_ros D_b wM3 ι instF instD P r hP1_eq hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
    hP_elem hDisj hchoices L_low U_hi c α hmin hcR18 hLcut hLU hU2X
  have hP1_5 : 5 ≤ P₁ := hP1_eq ▸ le_max_left 5 _
  have hP1_lb : (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (P₁ : ℝ) := by
    rw [hP1_eq]
    have hY : (2 * (X : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (CompactCramer.Y_mid X : ℝ) := by
      dsimp [CompactCramer.Y_mid]; exact Nat.le_ceil _
    exact hY.trans (by exact_mod_cast le_max_right 5 (CompactCramer.Y_mid X))
  exact hX P₁ D_ros D_b wM3 ι P r hP1_5 hP1_lb hP1_wM3 hwM3_ub hDros_pos hDros_ub hDb_eq
    hP_elem hDisj hchoices L_low U_hi c α hmin hcR18 hLcut hLU hU2X

noncomputable def step4ExtraInputs_impl : CompactCramer.Step4ExtraInputs.{0, 0} where
  minor_sieved_prime19 := chenGrhInputs_impl.minor_sieved_prime
  minor_sieved_prime19_minusTwo := minor_sieved_prime19_minusTwo_impl
  minor_tailSplit19 := minor_tailSplit19_impl
  minor_S3_19 := minor_S3_19_impl
  brun_upper_Bset_gen := fun P r P₁ D_b hprime hDisj hchoices q hq =>
    brun_upper_Bset_gen_impl P r P₁ D_b hprime hDisj hchoices hq
  brun_lower_Bset_gen := fun P r P₁ D_b hprime hDisj hchoices q hq =>
    brun_lower_Bset_gen_impl P r P₁ D_b hprime hDisj hchoices hq
  minor_bilinear_mod18_caseA := fun K_max => by
    filter_upwards [Task73ba2e7b574_base_proof.Section3MinorArcs.minor_arc_bilinear_mod18_caseA K_max] with
      X hX D_ros D_b P₁ L_low U_hi A_lo A_hi B_lo B_hi c use_p1 activeStep cap P1_set B_set P_prime_set
      w_b sign_ros α A_max B_max hmin hc hA1 hAle hA2X hB1 hBle hB2X hU2X hPmA hPmB
      hDros hDb hP1 hDros2X hDprod hdim1 hdim2 hAmax hBmax hP1s hBs hwb hsign hcap hPp hros a b ha hb
    exact hX D_ros D_b P₁ L_low U_hi A_lo A_hi B_lo B_hi c use_p1 activeStep cap P1_set B_set P_prime_set
      w_b sign_ros α A_max B_max hmin hc hA1 hAle hA2X hB1 hBle hB2X hU2X hPmA hPmB
      hDros hDb hP1 hDros2X hDprod hdim1 hdim2 hAmax hBmax hP1s hBs hwb hsign hcap hPp
      (fun s hs p₁ hp₁ hlt hst => by
        obtain ⟨hc1, hc2⟩ := hros s hs p₁ hp₁ hlt hst
        exact ⟨hc1, (capacity_iff _ _ _ _).mp hc2⟩) a b ha hb
  minor_bilinear_mod18_caseA_minusTwo := fun K_max => by
    filter_upwards [Task73ba2e7b574_base_proof.Section3MinorArcs.minor_arc_bilinear_mod18_caseA_minusTwo K_max] with
      X hX D_ros D_b P₁ L_low U_hi A_lo A_hi B_lo B_hi c use_p1 activeStep cap P1_set B_set P_prime_set
      w_b sign_ros α A_max B_max hmin hc hA1 hAle hA2X hB1 hBle hB2X hU2X hPmA hPmB
      hDros hDb hP1 hDros2X hDprod hdim1 hdim2 hAmax hBmax hP1s hBs hwb hsign hcap hPp hros a b ha hb
    exact hX D_ros D_b P₁ L_low U_hi A_lo A_hi B_lo B_hi c use_p1 activeStep cap P1_set B_set P_prime_set
      w_b sign_ros α A_max B_max hmin hc hA1 hAle hA2X hB1 hBle hB2X hU2X hPmA hPmB
      hDros hDb hP1 hDros2X hDprod hdim1 hdim2 hAmax hBmax hP1s hBs hwb hsign hcap hPp
      (fun s hs p₁ hp₁ hlt hst => by
        obtain ⟨hc1, hc2⟩ := hros s hs p₁ hp₁ hlt hst
        exact ⟨hc1, (capacity_iff _ _ _ _).mp hc2⟩) a b ha hb

end ChenBridgeImpl
