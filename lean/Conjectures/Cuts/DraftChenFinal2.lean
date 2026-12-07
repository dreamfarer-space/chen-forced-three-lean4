import Conjectures.Cuts.DraftChenFinal1

noncomputable section

namespace CompactCramer

open scoped BigOperators Classical
open Filter Finset Nat Real
open Conjectures.Goldbach AnalyticLargeSieve_aux
open OAI.Problem337 OAI.Problem337.RationalPhaseSpacing

/-! ## Part 1: Arithmetic-Progression Exponential Sums and Middle-Prime Centered Fourier Bound -/

section Final2Part1AP

private lemma Ex_eq_phase_f2 (x : ℝ) : Ex x = RealPhase.phase x := by
  unfold Ex RealPhase.phase
  rw [mul_comm Complex.I]

private lemma norm_Ex_sub_one_le (x : ℝ) : ‖Ex x - 1‖ ≤ 2 * Real.pi * |x| := by
  set t : ℝ := 2 * Real.pi * x
  have hEx : Ex x = Complex.exp ((t : ℂ) * Complex.I) := by
    unfold Ex; congr 1
  have hsq : ‖Ex x - 1‖ ^ 2 ≤ (2 * Real.pi * |x|) ^ 2 := by
    rw [hEx, Complex.exp_mul_I]
    have hrew : Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I - 1 =
        ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [hrew, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have hc : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
        have h1 := Real.cos_two_mul (t / 2)
        have h2 := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h1
        nlinarith
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith
    rw [htrig]
    have hsin : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      have h1 : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [sq_abs] using h2
    have ht_sq : (2 * Real.pi * |x|) ^ 2 = t ^ 2 := by
      dsimp [t]; rw [mul_pow, sq_abs, mul_pow]; ring
    rw [ht_sq]; linarith
  have h1 := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at h1

/-- Any arithmetic progression inside `Ioc L U` is the image of `Finset.range M` under `k ↦ a₀ + k * step`
with `M ≤ (U - L) / step + 1`. -/
private lemma ap_filter_eq_image_range (L U step r : ℕ) (hstep : 0 < step) (hLU : L ≤ U) :
    ∃ a₀ M : ℕ, M ≤ (U - L) / step + 1 ∧
      (Finset.Ioc L U).filter (fun p => p % step = r % step) =
        (Finset.range M).image (fun k => a₀ + k * step) := by
  set S := (Finset.Ioc L U).filter (fun p => p % step = r % step)
  by_cases hne : S.Nonempty
  · let a₀ := S.min' hne
    have ha0_mem : a₀ ∈ S := Finset.min'_mem S hne
    have ha0_f := Finset.mem_filter.mp ha0_mem
    have ha0_ioc := Finset.mem_Ioc.mp ha0_f.1
    let M := (U - a₀) / step + 1
    have hM_le : M ≤ (U - L) / step + 1 := by
      exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    refine ⟨a₀, M, hM_le, ?_⟩
    ext p
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · intro hp
      have hp_f := Finset.mem_filter.mp hp
      have hp_ioc := Finset.mem_Ioc.mp hp_f.1
      have ha0_le_p : a₀ ≤ p := Finset.min'_le S p hp
      have hmod_eq : p % step = a₀ % step := hp_f.2.trans ha0_f.2.symm
      have hdvd : step ∣ p - a₀ := by
        have h1 := Nat.div_add_mod p step
        have h2 := Nat.div_add_mod a₀ step
        refine ⟨p / step - a₀ / step, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      rcases hdvd with ⟨k, hk⟩
      have hk' : k * step = p - a₀ := by rw [Nat.mul_comm, ← hk]
      refine ⟨k, ?_, by omega⟩
      have hk_le : k ≤ (U - a₀) / step := by
        rw [Nat.le_div_iff_mul_le hstep]
        have : step * k ≤ U - a₀ := by omega
        linarith
      dsimp only [M]; omega
    · rintro ⟨k, hkM, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have hk_le : k ≤ (U - a₀) / step := by dsimp only [M] at hkM; omega
        have hmul : k * step ≤ U - a₀ := by
          have := (Nat.le_div_iff_mul_le hstep).mp hk_le
          linarith
        omega
      · rw [Nat.add_mul_mod_self_right, ha0_f.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, 0, Nat.zero_le _, by simp [hne]⟩

/-- Geometric sum bound on an AP in `Ioc L U` in terms of `truncatedInv` plus `1`. -/
private lemma norm_sum_Ex_ap_le_truncatedInv_add_one (L U step r : ℕ) (hstep : 0 < step) (hLU : L ≤ U)
    (cap : ℝ) (hcap : (((U - L) / step : ℕ) : ℝ) ≤ cap) (θ : ℝ) :
    ‖∑ p ∈ (Finset.Ioc L U).filter (fun p => p % step = r % step), Ex (θ * (p : ℝ))‖ ≤
      truncatedInv cap (intDistance (θ * (step : ℝ))) + 1 := by
  obtain ⟨a₀, M, hM_le, hS⟩ := ap_filter_eq_image_range L U step r hstep hLU
  rw [hS, Finset.sum_image (fun k₁ _ k₂ _ heq => by
    have : k₁ * step = k₂ * step := by omega
    exact Nat.eq_of_mul_eq_mul_right hstep this)]
  by_cases hM0 : M = 0
  · subst hM0
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    have htr : 0 ≤ truncatedInv cap (intDistance (θ * (step : ℝ))) := by
      unfold truncatedInv; split_ifs
      · exact (Nat.cast_nonneg _).trans hcap
      · exact le_min ((Nat.cast_nonneg _).trans hcap) (div_nonneg zero_le_one (intDistance_nonneg _))
    linarith
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
    have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM_pos).symm
    rw [hM1, Finset.sum_range_succ]
    have hlast : ‖Ex (θ * ((a₀ + (M - 1) * step : ℕ) : ℝ))‖ = 1 := norm_Ex _
    have hfirst : ‖∑ k ∈ Finset.range (M - 1), Ex (θ * ((a₀ + k * step : ℕ) : ℝ))‖ ≤
        truncatedInv cap (intDistance (θ * (step : ℝ))) := by
      have heq : ∑ k ∈ Finset.range (M - 1), Ex (θ * ((a₀ + k * step : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (M - 1), RealPhase.phase ((θ * (step : ℝ)) * (0 + (k : ℝ)) + θ * (a₀ : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Ex_eq_phase_f2]; congr 1; push_cast; ring
      rw [heq]
      refine (RealPhase.norm_sum_shift_phase_le_envelope (θ * (step : ℝ)) (θ * (a₀ : ℝ)) 0 (M - 1)).trans ?_
      refine RealTypeI.geometric_envelope_le_truncated_real (θ * (step : ℝ)) (M - 1) cap ?_
      exact (show ((M - 1 : ℕ) : ℝ) ≤ (((U - L) / step : ℕ) : ℝ) by exact_mod_cast (by omega)).trans hcap
    exact (norm_add_le _ _).trans (add_le_add hfirst hlast.le)

/-- Simple reciprocal bound on an AP when `intDistance (θ * step) ≥ δ > 0`. -/
private lemma norm_sum_Ex_ap_le_inv (L U step r : ℕ) (hstep : 0 < step) (hLU : L ≤ U)
    (θ δ : ℝ) (hδ : 0 < δ) (hdist : δ ≤ intDistance (θ * (step : ℝ))) :
    ‖∑ p ∈ (Finset.Ioc L U).filter (fun p => p % step = r % step), Ex (θ * (p : ℝ))‖ ≤
      1 / δ + 1 := by
  have h1 := norm_sum_Ex_ap_le_truncatedInv_add_one L U step r hstep hLU (((U - L) / step : ℕ) : ℝ) le_rfl θ
  refine h1.trans (add_le_add ?_ le_rfl)
  unfold truncatedInv
  have hne : intDistance (θ * (step : ℝ)) ≠ 0 := (hδ.trans_le hdist).ne'
  rw [if_neg hne]
  exact (min_le_right _ _).trans (one_div_le_one_div_of_le hδ hdist)

/-- Trivial cardinality bound on an AP in `Ioc L U`. -/
private lemma norm_sum_Ex_ap_le_card (L U step r : ℕ) (hstep : 0 < step) (hLU : L ≤ U) (θ : ℝ) :
    ‖∑ p ∈ (Finset.Ioc L U).filter (fun p => p % step = r % step), Ex (θ * (p : ℝ))‖ ≤
      ((U - L : ℕ) : ℝ) / (step : ℝ) + 1 := by
  obtain ⟨a₀, M, hM_le, hS⟩ := ap_filter_eq_image_range L U step r hstep hLU
  rw [hS, Finset.sum_image (fun k₁ _ k₂ _ heq => by
    have : k₁ * step = k₂ * step := by omega
    exact Nat.eq_of_mul_eq_mul_right hstep this)]
  calc ‖∑ k ∈ Finset.range M, Ex (θ * ((a₀ + k * step : ℕ) : ℝ))‖
      ≤ ∑ k ∈ Finset.range M, ‖Ex (θ * ((a₀ + k * step : ℕ) : ℝ))‖ := norm_sum_le _ _
    _ = (M : ℝ) := by simp [norm_Ex]
    _ ≤ (((U - L) / step : ℕ) : ℝ) + 1 := by exact_mod_cast hM_le
    _ ≤ ((U - L : ℕ) : ℝ) / (step : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl

/-- Comparing a sub-AP sum `∑_{k ∈ Ioc L U, k ≡ r (mod d)} Ex (α * k)` against `(1 / d) * ∑_{k ∈ Ioc L U} Ex (α * k)`
when `α` is near an integer (`|α - m| ≤ |β|`). -/
private lemma norm_sum_Ex_sub_div_le (L U d r : ℕ) (hd : 0 < d) (hLU : L ≤ U)
    (α : ℝ) (m : ℤ) :
    ‖(∑ k ∈ (Finset.Ioc L U).filter (fun k => k % d = r % d), Ex (α * (k : ℝ))) -
        ((1 / (d : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc L U, Ex (α * (k : ℝ))‖ ≤
      2 * Real.pi * |α - (m : ℝ)| * ((U - L : ℕ) : ℝ) + 2 := by
  let β : ℝ := α - (m : ℝ)
  have hEx_eq : ∀ k : ℕ, Ex (α * (k : ℝ)) = Ex (β * (k : ℝ)) := fun k => by
    have harg : α * (k : ℝ) = ((m * (k : ℤ) : ℤ) : ℝ) + β * (k : ℝ) := by dsimp [β]; push_cast; ring
    rw [harg, Ex_add, Ex_int, one_mul]
  simp_rw [hEx_eq]
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  -- Multiply both sides by `d`: we bound `‖d * S_sub - S_full‖ ≤ d * (2π|β|(U-L) + 2)`.
  suffices hmul : ‖((d : ℝ) : ℂ) *
        (∑ k ∈ (Finset.Ioc L U).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
        ∑ k ∈ Finset.Ioc L U, Ex (β * (k : ℝ))‖ ≤
      (d : ℝ) * (2 * Real.pi * |β| * ((U - L : ℕ) : ℝ) + 2) by
    have heq : (∑ k ∈ (Finset.Ioc L U).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
        ((1 / (d : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.Ioc L U, Ex (β * (k : ℝ)) =
        ((1 / (d : ℝ) : ℝ) : ℂ) * (((d : ℝ) : ℂ) *
          (∑ k ∈ (Finset.Ioc L U).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
          ∑ k ∈ Finset.Ioc L U, Ex (β * (k : ℝ))) := by
      have hd_cne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast; field_simp [hd_cne]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / (d : ℝ)) * _ ≤ (1 / (d : ℝ)) * ((d : ℝ) * (2 * Real.pi * |β| * ((U - L : ℕ) : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 * Real.pi * |β| * ((U - L : ℕ) : ℝ) + 2 := by field_simp [hd_rpos.ne']
  -- Write `Ioc L U` as `q` complete blocks of length `d` plus a remainder `< d`.
  let q := (U - L) / d
  let L_end := L + q * d
  have hL_end_le : L_end ≤ U := by
    have : q * d ≤ U - L := Nat.div_mul_le_self (U - L) d
    omega
  have hrem_lt : U - L_end < d := by
    have hdiv := Nat.div_add_mod (U - L) d
    have hmod := Nat.mod_lt (U - L) hd
    dsimp only [L_end, q]; rw [Nat.mul_comm ((U - L) / d) d]; omega
  -- Split both sums into `Ioc L L_end` and `Ioc L_end U`.
  have hsplit_Ioc : Finset.Ioc L U = Finset.Ioc L L_end ∪ Finset.Ioc L_end U := by
    ext k; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_Ioc : Disjoint (Finset.Ioc L L_end) (Finset.Ioc L_end U) :=
    Finset.disjoint_left.mpr fun k h1 h2 => by
      rw [Finset.mem_Ioc] at h1 h2; omega
  -- On each complete block `j ∈ range q`, there is a unique element `k_j ∈ Ioc (L + j*d) (L + (j+1)*d)` with `k_j % d = r % d`.
  have hblk_part : Finset.Ioc L L_end =
      (Finset.range q).biUnion (fun j => Finset.Ioc (L + j * d) (L + (j + 1) * d)) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨hLk, hkLe⟩
      refine ⟨(k - L - 1) / d, ?_, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hd]
        dsimp only [L_end] at hkLe; omega
      · have := Nat.div_mul_le_self (k - L - 1) d; omega
      · have h1 := Nat.div_add_mod (k - L - 1) d
        have h2 := Nat.mod_lt (k - L - 1) hd
        have hmul : ((k - L - 1) / d + 1) * d = d * ((k - L - 1) / d) + d := by ring
        omega
    · rintro ⟨j, hjq, h1, h2⟩
      refine ⟨by omega, ?_⟩
      have : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d hjq
      dsimp only [L_end]; omega
  have hblk_disj : (Finset.range q : Set ℕ).PairwiseDisjoint (fun j => Finset.Ioc (L + j * d) (L + (j + 1) * d)) := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (j₁ + 1) * d ≤ j₂ * d := Nat.mul_le_mul_right d hlt; omega
    · have : (j₂ + 1) * d ≤ j₁ * d := Nat.mul_le_mul_right d hlt; omega
  -- On each block `j`, `‖d * ∑_{k ≡ r} Ex(βk) - ∑_k Ex(βk)‖ ≤ 2π|β| * d^2`.
  have hblk_bd : ∀ j ∈ Finset.range q,
      ‖((d : ℝ) : ℂ) * (∑ k ∈ (Finset.Ioc (L + j * d) (L + (j + 1) * d)).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
        ∑ k ∈ Finset.Ioc (L + j * d) (L + (j + 1) * d), Ex (β * (k : ℝ))‖ ≤
        2 * Real.pi * |β| * (d : ℝ) ^ 2 := by
    intro j _
    let B := Finset.Ioc (L + j * d) (L + (j + 1) * d)
    have hB_card : B.card = d := by
      dsimp only [B]; rw [Nat.card_Ioc]; ring_nf; omega
    -- Find the unique element `k₀ ∈ B` with `k₀ % d = r % d`.
    let k₀ := L + j * d + 1 + ((r + d - (L + j * d + 1) % d) % d)
    have hk0_mem : k₀ ∈ B := by
      dsimp only [B, k₀]; rw [Finset.mem_Ioc]
      have hmod := Nat.mod_lt (r + d - (L + j * d + 1) % d) hd
      have hjd : (j + 1) * d = j * d + d := Nat.succ_mul j d
      exact ⟨by omega, by omega⟩
    have hk0_mod : k₀ % d = r % d := by
      dsimp only [k₀]
      have h1 : (L + j * d + 1) % d < d := Nat.mod_lt _ hd
      have h2 : (L + j * d + 1 + (r + d - (L + j * d + 1) % d) % d) % d =
          ((L + j * d + 1) % d + (r + d - (L + j * d + 1) % d)) % d := by
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [h2, show (L + j * d + 1) % d + (r + d - (L + j * d + 1) % d) = r + d by omega, Nat.add_mod_right]
    have huniq : B.filter (fun k => k % d = r % d) = {k₀} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hkB, hkm⟩
        have h1 := Finset.mem_Ioc.mp hkB
        have h2 := Finset.mem_Ioc.mp hk0_mem
        have hjd : (j + 1) * d = j * d + d := Nat.succ_mul j d
        have hdiv1 := Nat.div_add_mod k d
        have hdiv2 := Nat.div_add_mod k₀ d
        have hqeq : k / d = k₀ / d := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have : d * (k / d) + d ≤ d * (k₀ / d) := by nlinarith
            omega
          · have : d * (k₀ / d) + d ≤ d * (k / d) := by nlinarith
            omega
        rw [hqeq] at hdiv1; omega
      · rintro rfl; exact ⟨hk0_mem, hk0_mod⟩
    rw [huniq, Finset.sum_singleton]
    have hd_sum : ((d : ℝ) : ℂ) * Ex (β * (k₀ : ℝ)) = ∑ _k ∈ B, Ex (β * (k₀ : ℝ)) := by
      rw [Finset.sum_const, hB_card, nsmul_eq_mul]; simp
    rw [hd_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ k ∈ B, ‖Ex (β * (k₀ : ℝ)) - Ex (β * (k : ℝ))‖ ≤ 2 * Real.pi * |β| * (d : ℝ) := by
      intro k hk
      have h1 := Finset.mem_Ioc.mp hk
      have h2 := Finset.mem_Ioc.mp hk0_mem
      have hdiff : |(k₀ : ℝ) - (k : ℝ)| ≤ (d : ℝ) := by
        rw [abs_le]
        have hle1 : (k₀ : ℝ) ≤ (L + (j + 1) * d : ℕ) := by exact_mod_cast h2.2
        have hge1 : (L + j * d : ℕ) ≤ (k₀ : ℝ) := by exact_mod_cast h2.1.le
        have hle2 : (k : ℝ) ≤ (L + (j + 1) * d : ℕ) := by exact_mod_cast h1.2
        have hge2 : (L + j * d : ℕ) ≤ (k : ℝ) := by exact_mod_cast h1.1.le
        push_cast at hle1 hge1 hle2 hge2
        constructor <;> linarith
      have hEx_diff : ‖Ex (β * (k₀ : ℝ)) - Ex (β * (k : ℝ))‖ ≤ 2 * Real.pi * |β * (k₀ : ℝ) - β * (k : ℝ)| := by
        have hrew : Ex (β * (k₀ : ℝ)) - Ex (β * (k : ℝ)) =
            Ex (β * (k : ℝ)) * (Ex (β * (k₀ : ℝ) - β * (k : ℝ)) - 1) := by
          rw [mul_sub, mul_one, ← Ex_add]; congr 2; ring
        rw [hrew, norm_mul, norm_Ex, one_mul]
        exact norm_Ex_sub_one_le _
      refine hEx_diff.trans ?_
      rw [← mul_sub, abs_mul]
      have hpi : 0 ≤ 2 * Real.pi * |β| := by positivity
      calc 2 * Real.pi * (|β| * |(k₀ : ℝ) - (k : ℝ)|)
          = (2 * Real.pi * |β|) * |(k₀ : ℝ) - (k : ℝ)| := by ring
        _ ≤ (2 * Real.pi * |β|) * (d : ℝ) := mul_le_mul_of_nonneg_left hdiff hpi
    calc ∑ k ∈ B, ‖Ex (β * (k₀ : ℝ)) - Ex (β * (k : ℝ))‖
        ≤ ∑ _k ∈ B, (2 * Real.pi * |β| * (d : ℝ)) := Finset.sum_le_sum hpt
      _ = (d : ℝ) * (2 * Real.pi * |β| * (d : ℝ)) := by rw [Finset.sum_const, hB_card, nsmul_eq_mul]
      _ = 2 * Real.pi * |β| * (d : ℝ) ^ 2 := by ring
  -- Now combine `Ioc L L_end` (via blocks) and `Ioc L_end U` (trivial bound `≤ 2 * d`).
  have hmain_bd :
      ‖((d : ℝ) : ℂ) * (∑ k ∈ (Finset.Ioc L L_end).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
        ∑ k ∈ Finset.Ioc L L_end, Ex (β * (k : ℝ))‖ ≤
      (d : ℝ) * (2 * Real.pi * |β| * ((U - L : ℕ) : ℝ)) := by
    rw [hblk_part, Finset.filter_biUnion, Finset.sum_biUnion (fun j₁ hj₁ j₂ hj₂ hne =>
        (hblk_disj hj₁ hj₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.sum_biUnion hblk_disj, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range q, _ ≤ ∑ _j ∈ Finset.range q, (2 * Real.pi * |β| * (d : ℝ) ^ 2) :=
          Finset.sum_le_sum hblk_bd
      _ = (q : ℝ) * (2 * Real.pi * |β| * (d : ℝ) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) * (2 * Real.pi * |β| * ((q : ℝ) * (d : ℝ))) := by ring
      _ ≤ (d : ℝ) * (2 * Real.pi * |β| * ((U - L : ℕ) : ℝ)) := by
          have hqd : (q : ℝ) * (d : ℝ) ≤ ((U - L : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self (U - L) d
          gcongr
  have hrem_bd :
      ‖((d : ℝ) : ℂ) * (∑ k ∈ (Finset.Ioc L_end U).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
        ∑ k ∈ Finset.Ioc L_end U, Ex (β * (k : ℝ))‖ ≤ 2 * (d : ℝ) := by
    have hrem_sub_card : ((Finset.Ioc L_end U).filter (fun k => k % d = r % d)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hai := Finset.mem_Ioc.mp ha'.1
      have hbi := Finset.mem_Ioc.mp hb'.1
      have hmod : a % d = b % d := ha'.2.trans hb'.2.symm
      have hda := Nat.div_add_mod a d
      have hdb := Nat.div_add_mod b d
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : a / d < b / d := by
          by_contra hge
          have : d * (b / d) ≤ d * (a / d) := Nat.mul_le_mul_left d (by omega)
          omega
        have : d * (a / d) + d ≤ d * (b / d) := by nlinarith
        omega
      · have : b / d < a / d := by
          by_contra hge
          have : d * (a / d) ≤ d * (b / d) := Nat.mul_le_mul_left d (by omega)
          omega
        have : d * (b / d) + d ≤ d * (a / d) := by nlinarith
        omega
    have h1 : ‖((d : ℝ) : ℂ) * ∑ k ∈ (Finset.Ioc L_end U).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))‖ ≤ (d : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd_rpos.le]
      have hs : ‖∑ k ∈ (Finset.Ioc L_end U).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))‖ ≤ 1 := by
        calc _ ≤ ∑ k ∈ (Finset.Ioc L_end U).filter (fun k => k % d = r % d), ‖Ex (β * (k : ℝ))‖ := norm_sum_le _ _
          _ = (((Finset.Ioc L_end U).filter (fun k => k % d = r % d)).card : ℝ) := by simp [norm_Ex]
          _ ≤ 1 := by exact_mod_cast hrem_sub_card
      exact mul_le_of_le_one_right hd_rpos.le hs
    have h2 : ‖∑ k ∈ Finset.Ioc L_end U, Ex (β * (k : ℝ))‖ ≤ (d : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.Ioc L_end U, ‖Ex (β * (k : ℝ))‖ := norm_sum_le _ _
        _ = ((U - L_end : ℕ) : ℝ) := by simp [norm_Ex, Nat.card_Ioc]
        _ ≤ (d : ℝ) := by exact_mod_cast hrem_lt.le
    exact (norm_sub_le _ _).trans (by linarith)
  rw [hsplit_Ioc, Finset.filter_union, Finset.sum_union (hdisj_Ioc.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.sum_union hdisj_Ioc]
  have hrew : ((d : ℝ) : ℂ) *
      ((∑ k ∈ (Finset.Ioc L L_end).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) +
        ∑ k ∈ (Finset.Ioc L_end U).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
      ((∑ k ∈ Finset.Ioc L L_end, Ex (β * (k : ℝ))) + ∑ k ∈ Finset.Ioc L_end U, Ex (β * (k : ℝ))) =
      (((d : ℝ) : ℂ) * (∑ k ∈ (Finset.Ioc L L_end).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
        ∑ k ∈ Finset.Ioc L L_end, Ex (β * (k : ℝ))) +
      (((d : ℝ) : ℂ) * (∑ k ∈ (Finset.Ioc L_end U).filter (fun k => k % d = r % d), Ex (β * (k : ℝ))) -
        ∑ k ∈ Finset.Ioc L_end U, Ex (β * (k : ℝ))) := by ring
  rw [hrew]
  exact (norm_add_le _ _).trans ((add_le_add hmain_bd hrem_bd).trans_eq (by ring))

/-- Harmonic sum bound `∑_{d ∈ Ioc 0 M} 1/d ≤ log M + 1`. -/
private lemma harmonic_Ioc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Ioc 0 M, (1 : ℝ) / (d : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Ioc_succ_eq_insert 0 k (Nat.zero_le k), Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk_pos)
      rw [Real.log_div (by positivity) hk_pos.ne', inv_div] at h1
      have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

end Final2Part1AP

/-! ## Part 2: Middle-Prime Brun Sieve `bp_mid` and Centered Fourier Bound -/

section Final2Part2MidBrun

noncomputable def bp_mid (N : ℕ) (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N) :
    ChenBrunPart (Y_mid N) (P_two N) :=
  chenBrunPart29_step8 bpS_K0 (le_max_left _ _)
    (fun a b ha hab hb => DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb)
    (Y_mid N) (P_two N) hY5 hYP

noncomputable def D_mid (N : ℕ) : ℕ :=
  Nat.floor ((2 * (N : ℝ)) ^ (465 / 1000 : ℝ))

noncomputable def midBrunSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (D_mid N)).filter (fun d => d ∣ ChenBridge.prodPrimesIco (Y_mid N) (P_two N))

noncomputable def midBrunWeight (N : ℕ) (is_upper : Bool) (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N) (d : ℕ) : ℝ :=
  if is_upper then
    ChenBridge.brunWeights (bp_mid N hY5 hYP).P (fun j => 2 * (bp_mid N hY5 hYP).r j) d
  else
    ChenBridge.brunLowerWeights (bp_mid N hY5 hYP).P (bp_mid N hY5 hYP).r d

noncomputable def midBrunVal (N : ℕ) (is_upper : Bool) (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N) (q : ℕ) : ℝ :=
  if is_upper then brunU_part (bp_mid N hY5 hYP) q else brunL_part (bp_mid N hY5 hYP) q

noncomputable def midBrunMean (N : ℕ) (is_upper : Bool) (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N) : ℝ :=
  ∑ d ∈ midBrunSet N, midBrunWeight N is_upper hY5 hYP d / (d : ℝ)

lemma bp_mid_Cfin_eq (N : ℕ) (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N) :
    (bp_mid N hY5 hYP).Cfin = (bpS 0).Cfin := rfl

lemma bp_mid_exp_eq (N : ℕ) (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N) :
    (bp_mid N hY5 hYP).exp_bd = 29 := rfl

lemma bp_mid_prod_le_Dmid :
    ∀ᶠ N : ℕ in atTop, ∃ (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N),
      (bp_mid N hY5 hYP).Cfin * (P_two N : ℝ) ^ 29 ≤ (D_mid N : ℝ) ∧
      (Fintype.card (bp_mid N hY5 hYP).ι : ℝ) ≤ (bpS_K0 : ℝ) + 4 + 2 * Real.log (2 * (N : ℝ)) := by
  let C0 := (bpS 0).Cfin
  have hC0 : 0 < C0 := (bpS 0).hCfin_pos
  filter_upwards [Y_mid_ge_five_and_le_z, P_two_bounds_ev,
      rpow_ev_ge_2c (4 * 2 ^ 29 * C0 + 4) (by norm_num : (0 : ℝ) < 1 / 1000),
      eventually_ge_atTop 100] with N ⟨hY5, _, _⟩ hP2 hgap hN100
  have hYP : Y_mid N ≤ P_two N := ((le_max_right 5 (Y_mid N)).trans_lt hP2.2.2.2.2.1).le
  refine ⟨hY5, hYP, ?_, ?_⟩
  · rw [bp_mid_Cfin_eq]
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    have hP_hi : (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := hP2.2.2.2.2.2.2.2.2.1
    have hP29 : (P_two N : ℝ) ^ 29 ≤ 2 ^ 29 * (2 * (N : ℝ)) ^ (464 / 1000 : ℝ) := by
      calc (P_two N : ℝ) ^ 29 ≤ (2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) ^ 29 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hP_hi 29
        _ = 2 ^ 29 * ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) ^ 29 := by ring
        _ = 2 ^ 29 * (2 * (N : ℝ)) ^ (464 / 1000 : ℝ) := by
            rw [← Real.rpow_mul_natCast h2N_pos.le]; congr 2; norm_num
    have hDm_lb : (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) - 1 < (D_mid N : ℝ) := by
      dsimp [D_mid]; linarith [Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (465 / 1000 : ℝ))]
    have hmul : C0 * (2 ^ 29 * (2 * (N : ℝ)) ^ (464 / 1000 : ℝ)) + 1 ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (464 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      have hprod : (2 * (N : ℝ)) ^ (464 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) =
          (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg h2N_pos.le (464 / 1000 : ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hP29 hC0.le]
  · have hP2N : P_two N ≤ 2 * N := hP2.2.2.1.trans (z_chen_le_two_mul (by omega))
    have hcard : Fintype.card (bp_mid N hY5 hYP).ι ≤ (bpS_K0 + 1) + (Nat.log 2 (2 * N) + 2) := by
      have hι : (bp_mid N hY5 hYP).ι =
          (↥(@Finset.filter Nat Nat.Prime Nat.decidablePrime
              (Finset.Ico (Y_mid N) (min (P_two N) (max (Y_mid N - 1) bpS_K0 + 1)))) ⊕
            Fin (@ite Nat (P_two N ≤ max (Y_mid N - 1) bpS_K0 + 1) (Nat.decLe _ _) 0
              (Nat.log 2 (max 1 (P_two N - 1)) + 2))) := rfl
      rw [← Nat.card_eq_fintype_card, hι, Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_coe]
      have ha : (@Finset.filter Nat Nat.Prime Nat.decidablePrime
          (Finset.Ico (Y_mid N) (min (P_two N) (max (Y_mid N - 1) bpS_K0 + 1)))).card ≤ bpS_K0 + 1 := by
        refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
        rw [Nat.card_Ico]; omega
      have hb : Nat.card (Fin (@ite Nat (P_two N ≤ max (Y_mid N - 1) bpS_K0 + 1) (Nat.decLe _ _) 0
          (Nat.log 2 (max 1 (P_two N - 1)) + 2))) ≤ Nat.log 2 (2 * N) + 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        split_ifs
        · omega
        · exact Nat.add_le_add_right (Nat.log_mono_right (by omega : max 1 (P_two N - 1) ≤ 2 * N)) 2
      exact Nat.add_le_add ha hb
    have hlog2 : (Nat.log 2 (2 * N) : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) + 1 := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * N)) ≤ (2 * N : ℕ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * N ≠ 0)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hl
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (N : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * N))]
    have hrc : (Fintype.card (bp_mid N hY5 hYP).ι : ℝ) ≤ (bpS_K0 + 1 : ℕ) + ((Nat.log 2 (2 * N) : ℕ) + 2 : ℝ) := by
      exact_mod_cast hcard
    push_cast at hrc; linarith

lemma midBrunVal_eq_sum (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∃ (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N),
      ∀ (is_upper : Bool) {q : ℕ}, 0 < q →
        midBrunVal N is_upper hY5 hYP q =
          ∑ d ∈ midBrunSet N, if d ∣ q then midBrunWeight N is_upper hY5 hYP d else 0 := by
  filter_upwards [bp_mid_prod_le_Dmid] with N ⟨hY5, hYP, hDmid, _⟩
  refine ⟨hY5, hYP, fun is_upper q hq => ?_⟩
  let bp := bp_mid N hY5 hYP
  have hP_elem : ∀ j, ∀ p ∈ bp.P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P_two N ∧ 5 ≤ p :=
    fun j p hp => let h := bp.hprime j p hp; ⟨h.1, h.2.2.2, h.2.2.1, h.2.2.2⟩
  have hchoices : ∀ f ∈ @ErdosStraus.BrunHooley.choices bp.ι ℕ bp.fintype_ι bp.decEq_ι
      bp.P (fun j => 2 * bp.r j + 1), ErdosStraus.BrunHooley.selectedProduct f ≤ D_mid N := by
    intro f hf
    have hexp : bp.exp_bd = 29 := rfl
    have hprodR := (hexp ▸ bp.hprod_le f hf :
      (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ bp.Cfin * (P_two N : ℝ) ^ 29)
    exact_mod_cast hprodR.trans hDmid
  -- The `B_set`-style expansion for `5..P_two N`, then shrink to `midBrunSet N` (`Y_mid N..P_two N`).
  have hsub_supp : ∀ d ∈ (Finset.Icc 1 (D_mid N)).filter (fun d => d ∣ ChenBridge.prodPrimesIco 5 (P_two N)),
      d ∉ midBrunSet N → midBrunWeight N is_upper hY5 hYP d = 0 := by
    intro d hd hnot
    have hd_f := Finset.mem_filter.mp hd
    have hndvd : ¬ d ∣ ChenBridge.prodPrimesIco (Y_mid N) (P_two N) := fun h =>
      hnot (Finset.mem_filter.mpr ⟨hd_f.1, h⟩)
    have hzero_w : ∀ r' : bp.ι → ℕ, ChenBridge.brunWeights bp.P r' d = 0 := fun r' => by
      rw [ChenBridge.brunWeights]
      refine Finset.sum_eq_zero fun f hf => ?_
      exfalso
      have hf_f := Finset.mem_filter.mp hf
      apply hndvd
      rw [← hf_f.2, ErdosStraus.BrunHooley.selectedProduct, ChenBridge.prodPrimesIco]
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      have hpP := (ErdosStraus.BrunHooley.mem_choices.mp hf_f.1 j).1 hpj
      have hpr := bp.hprime j p hpP
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpr.2.1, hpr.2.2.1⟩, hpr.1⟩
    dsimp only [bp] at hzero_w
    unfold midBrunWeight
    cases is_upper
    · simp only [Bool.false_eq_true, ↓reduceIte, ChenBridge.brunLowerWeights, hzero_w, mul_zero,
        Finset.sum_const_zero, add_zero]
    · simp only [↓reduceIte, hzero_w]
  have hsub : midBrunSet N ⊆ (Finset.Icc 1 (D_mid N)).filter (fun d => d ∣ ChenBridge.prodPrimesIco 5 (P_two N)) := by
    intro d hd
    have hd_f := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hd_f.1, hd_f.2.trans ?_⟩
    rw [ChenBridge.prodPrimesIco, ChenBridge.prodPrimesIco]
    exact Finset.prod_dvd_prod_of_subset _ _ id fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have hi := Finset.mem_Ico.mp hp'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hY5.trans hi.1, hi.2⟩, hp'.2⟩
  cases is_upper
  · simp only [midBrunVal, Bool.false_eq_true, ↓reduceIte, brunL_part]
    have hbr := @Step4ExtraInputs.brun_lower_Bset_gen exps bp.ι bp.fintype_ι bp.decEq_ι
      bp.P bp.r (P_two N) (D_mid N) hP_elem bp.hdisj hchoices q hq
    rw [hbr, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => by simp [midBrunWeight, bp]
    · intro d hd hnot
      by_cases hdq : d ∣ q
      · rw [if_pos hdq]; exact hsub_supp d hd hnot
      · rw [if_neg hdq]
  · simp only [midBrunVal, ↓reduceIte, brunU_part]
    have hbr := @Step4ExtraInputs.brun_upper_Bset_gen exps bp.ι bp.fintype_ι bp.decEq_ι
      bp.P bp.r (P_two N) (D_mid N) hP_elem bp.hdisj hchoices q hq
    rw [hbr, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => by simp [midBrunWeight, bp]
    · intro d hd hnot
      by_cases hdq : d ∣ q
      · rw [if_pos hdq]; exact hsub_supp d hd hnot
      · rw [if_neg hdq]

private lemma elementary_le_pow_div_factorial_f2 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ p ∈ s, 0 ≤ w p) (k : ℕ) :
    ErdosStraus.RoughEstimates.elementary s w k ≤ (∑ p ∈ s, w p) ^ k / (k.factorial : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
  induction k with
  | zero => simp [ErdosStraus.RoughEstimates.elementary]
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hstep : ((k : ℝ) + 1) * ErdosStraus.RoughEstimates.elementary s w (k + 1) ≤
        ErdosStraus.RoughEstimates.elementary s w k * ∑ p ∈ s, w p := by
      unfold ErdosStraus.RoughEstimates.elementary
      have hlhs : ((k : ℝ) + 1) * ∑ t ∈ s.powersetCard (k + 1), ∏ p ∈ t, w p =
          ∑ t ∈ s.powersetCard (k + 1), ∑ a ∈ t, ∏ p ∈ t, w p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.sum_const, (Finset.mem_powersetCard.mp ht).2, nsmul_eq_mul]; push_cast; ring
      have hswap : ∑ t ∈ s.powersetCard (k + 1), ∑ a ∈ t, ∏ p ∈ t, w p =
          ∑ a ∈ s, (∑ u ∈ (s.erase a).powersetCard k, ∏ p ∈ u, w p) * w a := by
        have h1 : ∀ t ∈ s.powersetCard (k + 1), ∑ a ∈ t, ∏ p ∈ t, w p =
            ∑ a ∈ s, if a ∈ t then ∏ p ∈ t, w p else 0 := fun t ht => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp ht).1]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_bij (fun t _ => t.erase a) ?_ ?_ ?_ ?_
        · intro t ht
          have ht' := Finset.mem_filter.mp ht
          have htpc := Finset.mem_powersetCard.mp ht'.1
          exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a htpc.1,
            by rw [Finset.card_erase_of_mem ht'.2, htpc.2]; omega⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [← Finset.insert_erase (Finset.mem_filter.mp ht₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp ht₂).2, heq]
        · intro u hu
          have hupc := Finset.mem_powersetCard.mp hu
          have hnot : a ∉ u := fun h => (Finset.mem_erase.mp (hupc.1 h)).1 rfl
          refine ⟨insert a u, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset ha (hupc.1.trans (Finset.erase_subset _ _)),
             by rw [Finset.card_insert_of_notMem hnot, hupc.2]⟩, Finset.mem_insert_self a u⟩,
            Finset.erase_insert hnot⟩
        · intro t ht
          have ha_t := (Finset.mem_filter.mp ht).2
          rw [← Finset.mul_prod_erase t w ha_t, mul_comm]
      rw [hlhs, hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ (hw a ha)
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun u hu => Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp hu).1.trans (Finset.erase_subset _ _),
          (Finset.mem_powersetCard.mp hu).2⟩)
        fun u hu _ => Finset.prod_nonneg fun p hp => hw p ((Finset.mem_powersetCard.mp hu).1 hp)
    calc ErdosStraus.RoughEstimates.elementary s w (k + 1) * (((k : ℝ) + 1) * (k.factorial : ℝ))
        = (((k : ℝ) + 1) * ErdosStraus.RoughEstimates.elementary s w (k + 1)) * (k.factorial : ℝ) := by ring
      _ ≤ (ErdosStraus.RoughEstimates.elementary s w k * ∑ p ∈ s, w p) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg _)
      _ = (ErdosStraus.RoughEstimates.elementary s w k * (k.factorial : ℝ)) * ∑ p ∈ s, w p := by ring
      _ ≤ (∑ p ∈ s, w p) ^ k * ∑ p ∈ s, w p :=
          mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg hw)

/-- Exact mean bounds for `midBrunMean`:
`V ≤ μ_U ≤ V * (1 + 1/10^14)` and `V * (1 - 1/10^14) ≤ μ_L`,
where `V = ∏ p ∈ (Ico (Y_mid N) (P_two N)).filter Prime, (1 - 1/p)`. -/
lemma midBrunMean_bounds_ev :
    ∀ᶠ N : ℕ in atTop, ∃ (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N),
      let V := ∏ p ∈ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))
      V ≤ midBrunMean N true hY5 hYP ∧
      midBrunMean N true hY5 hYP ≤ V * (1 + 1 / 10 ^ 14 : ℝ) ∧
      V * (1 - 1 / 10 ^ 14 : ℝ) ≤ midBrunMean N false hY5 hYP ∧
      midBrunMean N false hY5 hYP ≤ midBrunMean N true hY5 hYP ∧
      0 ≤ V := by
  filter_upwards [bp_mid_prod_le_Dmid] with N ⟨hY5, hYP, hDmid, _⟩
  refine ⟨hY5, hYP, ?_⟩
  let bp := bp_mid N hY5 hYP
  let V := ∏ p ∈ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))
  let w : ℕ → ℝ := fun p => (1 : ℝ) / (p : ℝ)
  have hP_pr : ∀ i p, p ∈ bp.P i → Nat.Prime p := fun i p hp => (bp.hprime i p hp).1
  have hchoices_in : ∀ r' : bp.ι → ℕ, (∀ i, r' i ≤ 2 * bp.r i + 1) →
      ∀ f ∈ ErdosStraus.BrunHooley.choices bp.P r',
        ErdosStraus.BrunHooley.selectedProduct f ∈ midBrunSet N := by
    intro r' hr' f hf
    have hf1 : f ∈ ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1) := by
      rw [ErdosStraus.BrunHooley.mem_choices] at hf ⊢
      exact fun i => ⟨(hf i).1, (hf i).2.trans (hr' i)⟩
    have hexp : bp.exp_bd = 29 := rfl
    have hprod_le : ErdosStraus.BrunHooley.selectedProduct f ≤ D_mid N := by
      have hprodR := (hexp ▸ bp.hprod_le f hf1 :
        (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ bp.Cfin * (P_two N : ℝ) ^ 29)
      exact_mod_cast hprodR.trans hDmid
    have hprod_pos : 1 ≤ ErdosStraus.BrunHooley.selectedProduct f := by
      rw [ErdosStraus.BrunHooley.selectedProduct]
      exact Finset.one_le_prod' fun p hp => by
        obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
        exact (hP_pr j p ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj)).one_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩, ?_⟩
    rw [ErdosStraus.BrunHooley.selectedProduct, ChenBridge.prodPrimesIco]
    refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    have hpr := bp.hprime j p ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpr.2.1, hpr.2.2.1⟩, hpr.1⟩
  have hsum_w_eq : ∀ r' : bp.ι → ℕ, (∀ i, r' i ≤ 2 * bp.r i + 1) →
      ∑ d ∈ midBrunSet N, ChenBridge.brunWeights bp.P r' d / (d : ℝ) =
        ∏ i : bp.ι, ErdosStraus.RoughEstimates.truncation (bp.P i) w (r' i) := by
    intro r' hr'
    rw [ErdosStraus.BrunHooley.prod_truncation_eq_sum_choices]
    have hrew : ∀ f ∈ ErdosStraus.BrunHooley.choices bp.P r',
        ErdosStraus.BrunHooley.sign f * ∏ i : bp.ι, ∏ p ∈ f i, w p =
          ErdosStraus.BrunHooley.sign f / (ErdosStraus.BrunHooley.selectedProduct f : ℝ) := fun f hf => by
      have hprod_f : ∏ i : bp.ι, ∏ p ∈ f i, w p = ∏ p ∈ ErdosStraus.BrunHooley.selected f, w p := by
        symm; exact Finset.prod_biUnion fun i _ j _ hij =>
          Finset.disjoint_left.mpr fun p hpi hpj =>
            Finset.disjoint_left.mp (bp.hdisj hij)
              ((ErdosStraus.BrunHooley.mem_choices.mp hf i).1 hpi)
              ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj)
      rw [hprod_f]
      have hinv : ∏ p ∈ ErdosStraus.BrunHooley.selected f, w p =
          1 / (ErdosStraus.BrunHooley.selectedProduct f : ℝ) := by
        dsimp only [w, ErdosStraus.BrunHooley.selectedProduct]
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
      rw [hinv]; ring
    rw [Finset.sum_congr rfl hrew]
    -- Collapse `∑ d ∈ midBrunSet N, (∑ f with prod f = d, sign f) / d = ∑ f, sign f / prod f`
    have hpart : ∑ d ∈ midBrunSet N, ChenBridge.brunWeights bp.P r' d / (d : ℝ) =
        ∑ d ∈ midBrunSet N, ∑ f ∈ (ErdosStraus.BrunHooley.choices bp.P r').filter
            (fun f => ErdosStraus.BrunHooley.selectedProduct f = d),
          ErdosStraus.BrunHooley.sign f / (ErdosStraus.BrunHooley.selectedProduct f : ℝ) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [ChenBridge.brunWeights, Finset.sum_div]
      refine Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
    rw [hpart, ← Finset.sum_fiberwise_of_maps_to (fun f hf => hchoices_in r' hr' f hf)]
  -- Express `midBrunMean N true` and `midBrunMean N false` via `truncation`.
  have hμU_eq : midBrunMean N true hY5 hYP =
      ∏ i : bp.ι, ErdosStraus.RoughEstimates.truncation (bp.P i) w (2 * bp.r i) := by
    unfold midBrunMean midBrunWeight
    simp only [↓reduceIte]
    exact hsum_w_eq (fun i => 2 * bp.r i) (fun i => by omega)
  have hμL_eq : midBrunMean N false hY5 hYP =
      (1 - (Fintype.card bp.ι : ℝ)) * (∏ i : bp.ι, ErdosStraus.RoughEstimates.truncation (bp.P i) w (2 * bp.r i)) +
        ∑ j : bp.ι, ∏ i : bp.ι, ErdosStraus.RoughEstimates.truncation (bp.P i) w
          (Function.update (fun k => 2 * bp.r k) j (2 * bp.r j + 1) i) := by
    unfold midBrunMean midBrunWeight
    simp only [Bool.false_eq_true, ↓reduceIte, ChenBridge.brunLowerWeights]
    simp_rw [add_div, mul_div_assoc, Finset.sum_div]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    · rw [hsum_w_eq (fun i => 2 * bp.r i) (fun i => by omega)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact hsum_w_eq (Function.update (fun k => 2 * bp.r k) j (2 * bp.r j + 1)) (fun i => by
        by_cases hij : i = j <;> simp [Function.update, hij])
  -- Express `V = ∏ i, V_i` where `V_i = ∏ p ∈ bp.P i, (1 - 1/p)`.
  let V_i : bp.ι → ℝ := fun i => ∏ p ∈ bp.P i, (1 - w p)
  have hV_eq : V = ∏ i : bp.ι, V_i i := by
    have hbi : (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime = (Finset.univ : Finset bp.ι).biUnion bp.P := by
      ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hico, hp⟩; exact bp.hcover p hico hp
      · rintro ⟨i, hpP⟩; have h := bp.hprime i p hpP; exact ⟨Finset.mem_Ico.mpr ⟨h.2.1, h.2.2.1⟩, h.1⟩
    rw [show V = ∏ p ∈ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, (1 - w p) from rfl,
      hbi, Finset.prod_biUnion (fun i _ j _ hij => bp.hdisj hij)]
  have hVi_pos : ∀ i : bp.ι, 0 < V_i i := fun i => Finset.prod_pos fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (bp.hprime i p hp).2.2.2
    dsimp [w]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hV_pos : 0 < V := hV_eq ▸ Finset.prod_pos fun i _ => hVi_pos i
  -- Apply Bonferroni on each block `i`.
  have hw01 : ∀ i, ∀ p ∈ bp.P i, 0 ≤ w p ∧ w p ≤ 1 := fun i p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (bp.hprime i p hp).2.2.2
    dsimp [w]; exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  let T_i : bp.ι → ℝ := fun i => ErdosStraus.RoughEstimates.truncation (bp.P i) w (2 * bp.r i)
  let E_i : bp.ι → ℝ := fun i => ErdosStraus.RoughEstimates.elementary (bp.P i) w (2 * bp.r i + 1)
  have hbon : ∀ i : bp.ι, V_i i ≤ T_i i ∧ T_i i ≤ V_i i + E_i i ∧ 0 ≤ E_i i := fun i => by
    have hb := ErdosStraus.RoughEstimates.bonferroni (bp.P i) w (hw01 i) (2 * bp.r i)
    simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2], ErdosStraus.RoughEstimates.elementary_nonneg _ _ (fun p hp => (hw01 i p hp).1) _⟩
  have hEi_le : ∀ i : bp.ι, E_i i ≤ (∑ p ∈ bp.P i, w p) ^ (2 * bp.r i + 1) / ((2 * bp.r i + 1).factorial : ℝ) :=
    fun i => elementary_le_pow_div_factorial_f2 (bp.P i) w
      (fun p hp => (hw01 i p hp).1) (2 * bp.r i + 1)
  have hsum_err : ∑ i : bp.ι, E_i i / V_i i ≤ 5 / 10 ^ 15 := by
    have h1 : ∑ i : bp.ι, E_i i / V_i i ≤ bp.e_tail := by
      refine (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (hEi_le i) (hVi_pos i).le).trans bp.htail
    have he : bp.e_tail = 1 / 10 ^ 17 + 4 / 10 ^ 15 := rfl
    linarith
  have hV_le_μU : V ≤ midBrunMean N true hY5 hYP := by
    rw [hV_eq, hμU_eq]
    exact prod_le_prod_nn Finset.univ V_i T_i (fun i _ => (hVi_pos i).le) (fun i _ => (hbon i).1)
  have hμU_le : midBrunMean N true hY5 hYP ≤ V * Real.exp (5 / 10 ^ 15 : ℝ) := by
    rw [hV_eq, hμU_eq]
    have hrat : ∏ i : bp.ι, T_i i ≤ ∏ i : bp.ι, (V_i i * Real.exp (E_i i / V_i i)) := by
      refine prod_le_prod_nn Finset.univ T_i (fun i => V_i i * Real.exp (E_i i / V_i i))
        (fun i _ => (hVi_pos i).le.trans (hbon i).1) fun i _ => ?_
      have h1 : T_i i / V_i i ≤ 1 + E_i i / V_i i := by
        rw [div_le_iff₀ (hVi_pos i)]; nlinarith [(hbon i).2.1, mul_div_cancel₀ (E_i i) (hVi_pos i).ne']
      have h2 : T_i i / V_i i ≤ Real.exp (E_i i / V_i i) :=
        h1.trans (by linarith [Real.add_one_le_exp (E_i i / V_i i)])
      exact (div_le_iff₀ (hVi_pos i)).mp h2 |>.trans_eq (by ring)
    refine hrat.trans ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_err) (Finset.prod_nonneg fun i _ => (hVi_pos i).le)
  have hexp15 : Real.exp (5 / 10 ^ 15 : ℝ) ≤ 1 + 1 / 10 ^ 14 := by
    have hneg : 1 - (5 / 10 ^ 15 : ℝ) ≤ Real.exp (-(5 / 10 ^ 15 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(5 / 10 ^ 15 : ℝ))]
    rw [Real.exp_neg] at hneg
    have hp := Real.exp_pos (5 / 10 ^ 15 : ℝ)
    have hmul : (1 - (5 / 10 ^ 15 : ℝ)) * Real.exp (5 / 10 ^ 15 : ℝ) ≤ 1 := by
      calc _ ≤ (Real.exp (5 / 10 ^ 15 : ℝ))⁻¹ * Real.exp (5 / 10 ^ 15 : ℝ) :=
            mul_le_mul_of_nonneg_right hneg hp.le
        _ = 1 := inv_mul_cancel₀ hp.ne'
    linarith
  have hμU_ub : midBrunMean N true hY5 hYP ≤ V * (1 + 1 / 10 ^ 14 : ℝ) :=
    hμU_le.trans (mul_le_mul_of_nonneg_left hexp15 hV_pos.le)
  -- Lower bound on `midBrunMean N false`:
  have hμL_diff : midBrunMean N false hY5 hYP =
      midBrunMean N true hY5 hYP - ∑ j : bp.ι, E_i j * ∏ i ∈ Finset.univ.erase j, T_i i := by
    rw [hμL_eq, hμU_eq]
    have hterm : ∀ j : bp.ι,
        ∏ i : bp.ι, ErdosStraus.RoughEstimates.truncation (bp.P i) w
            (Function.update (fun k => 2 * bp.r k) j (2 * bp.r j + 1) i) =
        (∏ i : bp.ι, T_i i) - E_i j * ∏ i ∈ Finset.univ.erase j, T_i i := fun j => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ T_i (Finset.mem_univ j)]
      have hupd_eq : ∀ i ∈ Finset.univ.erase j,
          ErdosStraus.RoughEstimates.truncation (bp.P i) w
            (Function.update (fun k => 2 * bp.r k) j (2 * bp.r j + 1) i) = T_i i := fun i hi => by
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [Function.update, hne, T_i]
      rw [Finset.prod_congr rfl hupd_eq]
      have hj_eq : ErdosStraus.RoughEstimates.truncation (bp.P j) w
          (Function.update (fun k => 2 * bp.r k) j (2 * bp.r j + 1) j) = T_i j - E_i j := by
        simp only [Function.update_self]
        dsimp only [T_i, E_i, ErdosStraus.RoughEstimates.truncation]
        rw [Finset.sum_range_succ, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        ring
      rw [hj_eq]; ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have hμL_lb : V * (1 - 1 / 10 ^ 14 : ℝ) ≤ midBrunMean N false hY5 hYP := by
    rw [hμL_diff]
    have hsub_le : ∑ j : bp.ι, E_i j * ∏ i ∈ Finset.univ.erase j, T_i i ≤
        midBrunMean N true hY5 hYP * (5 / 10 ^ 15 : ℝ) := by
      have hpt : ∀ j : bp.ι, E_i j * ∏ i ∈ Finset.univ.erase j, T_i i ≤
          midBrunMean N true hY5 hYP * (E_i j / V_i j) := fun j => by
        rw [hμU_eq, ← Finset.mul_prod_erase Finset.univ T_i (Finset.mem_univ j)]
        have hTj_pos : 0 < T_i j := (hVi_pos j).trans_le (hbon j).1
        have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j, T_i i :=
          Finset.prod_nonneg fun i _ => ((hVi_pos i).trans_le (hbon i).1).le
        have h1 : E_i j ≤ T_i j * (E_i j / V_i j) := by
          rw [mul_div_assoc', le_div_iff₀ (hVi_pos j), mul_comm (E_i j)]
          exact mul_le_mul_of_nonneg_right (hbon j).1 (hbon j).2.2
        calc E_i j * ∏ i ∈ Finset.univ.erase j, T_i i
            ≤ (T_i j * (E_i j / V_i j)) * ∏ i ∈ Finset.univ.erase j, T_i i :=
              mul_le_mul_of_nonneg_right h1 hprod_nn
          _ = (T_i j * ∏ i ∈ Finset.univ.erase j, T_i i) * (E_i j / V_i j) := by ring
      calc _ ≤ ∑ j : bp.ι, midBrunMean N true hY5 hYP * (E_i j / V_i j) := Finset.sum_le_sum fun j _ => hpt j
        _ = midBrunMean N true hY5 hYP * ∑ j : bp.ι, E_i j / V_i j := (Finset.mul_sum _ _ _).symm
        _ ≤ midBrunMean N true hY5 hYP * (5 / 10 ^ 15 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_err (hV_pos.le.trans hV_le_μU)
    have h2 : midBrunMean N true hY5 hYP * (5 / 10 ^ 15 : ℝ) ≤ V * (1 / 10 ^ 14 : ℝ) := by
      calc _ ≤ (V * (1 + 1 / 10 ^ 14 : ℝ)) * (5 / 10 ^ 15 : ℝ) :=
            mul_le_mul_of_nonneg_right hμU_ub (by norm_num)
        _ ≤ V * (1 / 10 ^ 14 : ℝ) := by nlinarith
    linarith
  have hμL_le_μU : midBrunMean N false hY5 hYP ≤ midBrunMean N true hY5 hYP := by
    rw [hμL_diff]
    have hnn : 0 ≤ ∑ j : bp.ι, E_i j * ∏ i ∈ Finset.univ.erase j, T_i i :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hbon j).2.2
        (Finset.prod_nonneg fun i _ => ((hVi_pos i).trans_le (hbon i).1).le)
    linarith
  exact ⟨hV_le_μU, hμU_ub, hμL_lb, hμL_le_μU, hV_pos.le⟩

set_option maxHeartbeats 800000 in
/-- Single `(d₁, d₂)` centered middle-prime Fourier bound via Dirichlet approximation and `VaughanHyperbolic`. -/
private lemma mid_centered_single_d12_bound
    (N : ℕ) (hN1000 : 1000 ≤ N)
    (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N)
    (hY_lb : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ))
    (hDmid_le : (D_mid N : ℝ) ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ))
    (hNcut_le : N_cut N ≤ 2 * N)
    (hQ_gap : 16 * (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (51 / 100 : ℝ))
    (hQ_pos_r : (1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ))
    (c d₁ d₂ : ℕ) (hc : c ∈ R18)
    (hd1_pos : 0 < d₁) (hd2_pos : 0 < d₂)
    (hd1_cop6 : Nat.Coprime d₁ 6) (hd2_cop6 : Nat.Coprime d₂ 6)
    (hd1_ltY : ∀ p, p ∣ d₁ → Nat.Prime p → p < Y_mid N)
    (hd2_ltY : ∀ p, p ∣ d₂ → Nat.Prime p → p < Y_mid N)
    (hd12_le : ((d₁ * d₂ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (90 / 10000 : ℝ))
    (is_upper shift_flag : Bool)
    (C_mid : ℝ) (hCmid : 0 ≤ C_mid)
    (hw_mid : ∀ d ∈ midBrunSet N, |midBrunWeight N is_upper hY5 hYP d| ≤ C_mid)
    (hmean_le : |midBrunMean N is_upper hY5 hYP| ≤ C_mid)
    (θ : ℝ) :
    ‖∑ p ∈ (hiI N).filter (fun p => p ≡ c [MOD 18] ∧ d₁ ∣ p ∧ d₂ ∣ p + 2),
        ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then p + 2 else p) then
            midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) *
          Ex (θ * (p : ℝ))‖ ≤
      C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) +
          (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hRHS_nn : 0 ≤ C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
      ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) +
        (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))) := by positivity
  set S_base := (hiI N).filter (fun p => p ≡ c [MOD 18] ∧ d₁ ∣ p ∧ d₂ ∣ p + 2)
  by_cases hSne : S_base.Nonempty
  · -- Pick a witness `r_base ∈ S_base`, so `p ∈ S_base ↔ p ∈ hiI N ∧ p ≡ r_base [MOD 18 * d₁ * d₂]`.
    obtain ⟨r_base, hr_mem⟩ := hSne
    have hr_f := Finset.mem_filter.mp hr_mem
    have hcop12 : Nat.Coprime d₁ d₂ := by
      refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
      have hd1 : p ∣ r_base := hp1.trans hr_f.2.2.1
      have hd2 : p ∣ r_base + 2 := hp2.trans hr_f.2.2.2
      have h2 : p ∣ 2 := (Nat.dvd_add_right hd1).mp hd2
      have hp2' : p = 2 := (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one
      subst hp2'
      exact absurd (Nat.dvd_gcd hp1 (by decide : 2 ∣ 6)) (by rw [hd1_cop6]; decide)
    have hcop18_1 : Nat.Coprime 18 d₁ := by
      refine Nat.coprime_of_dvd fun p hp hp18 hp1 => ?_
      have hp6 : p ∣ 6 := by
        have hp18' : p ∣ 2 * 3 * 3 := hp18
        rcases hp.dvd_mul.mp hp18' with h23 | h3
        · rcases hp.dvd_mul.mp h23 with h2 | h3'
          · exact h2.trans (by decide : 2 ∣ 6)
          · exact h3'.trans (by decide : 3 ∣ 6)
        · exact h3.trans (by decide : 3 ∣ 6)
      have h1 := Nat.dvd_gcd hp1 hp6
      rw [hd1_cop6] at h1
      exact hp.not_dvd_one h1
    have hcop18_2 : Nat.Coprime 18 d₂ := by
      refine Nat.coprime_of_dvd fun p hp hp18 hp2 => ?_
      have hp6 : p ∣ 6 := by
        have hp18' : p ∣ 2 * 3 * 3 := hp18
        rcases hp.dvd_mul.mp hp18' with h23 | h3
        · rcases hp.dvd_mul.mp h23 with h2 | h3'
          · exact h2.trans (by decide : 2 ∣ 6)
          · exact h3'.trans (by decide : 3 ∣ 6)
        · exact h3.trans (by decide : 3 ∣ 6)
      have h1 := Nat.dvd_gcd hp2 hp6
      rw [hd2_cop6] at h1
      exact hp.not_dvd_one h1
    let D₁₂ := 18 * (d₁ * d₂)
    have hD12_pos : 0 < D₁₂ := by dsimp [D₁₂]; positivity
    have hD12_rpos : (0 : ℝ) < (D₁₂ : ℝ) := by exact_mod_cast hD12_pos
    have hS_base_eq : S_base = (hiI N).filter (fun p => p % D₁₂ = r_base % D₁₂) := by
      ext p; simp only [S_base, Finset.mem_filter]
      constructor
      · intro ⟨hpI, hpc, hpd1, hpd2⟩
        refine ⟨hpI, ?_⟩
        change p ≡ r_base [MOD D₁₂]
        have h18 : p ≡ r_base [MOD 18] := hpc.trans hr_f.2.1.symm
        have h1 : p ≡ r_base [MOD d₁] := by
          rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hpd1, Nat.mod_eq_zero_of_dvd hr_f.2.2.1]
        have h2 : p ≡ r_base [MOD d₂] := by
          have h2' : p + 2 ≡ r_base + 2 [MOD d₂] := by
            rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hpd2, Nat.mod_eq_zero_of_dvd hr_f.2.2.2]
          exact Nat.ModEq.add_right_cancel' 2 h2'
        have h12 : p ≡ r_base [MOD d₁ * d₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop12).mp ⟨h1, h2⟩
        exact (Nat.modEq_and_modEq_iff_modEq_mul (hcop18_1.mul_right hcop18_2)).mp ⟨h18, h12⟩
      · intro ⟨hpI, hpmod⟩
        have hmeq : p ≡ r_base [MOD D₁₂] := hpmod
        refine ⟨hpI, ?_, ?_, ?_⟩
        · exact (hmeq.of_dvd (dvd_mul_right 18 _)).trans hr_f.2.1
        · have h1 : p ≡ r_base [MOD d₁] := hmeq.of_dvd (dvd_trans (dvd_mul_right d₁ d₂) (dvd_mul_left _ 18))
          exact Nat.dvd_of_mod_eq_zero (Eq.trans h1 (Nat.mod_eq_zero_of_dvd hr_f.2.2.1))
        · have h2 : p ≡ r_base [MOD d₂] := hmeq.of_dvd (dvd_trans (dvd_mul_left d₂ d₁) (dvd_mul_left _ 18))
          have h2' := h2.add_right 2
          exact Nat.dvd_of_mod_eq_zero (Eq.trans h2' (Nat.mod_eq_zero_of_dvd hr_f.2.2.2))
    -- Express `S_base` as an image `k ↦ a₀ + k * D₁₂` for `k ∈ range M` (`M ≤ 2N / D₁₂ + 1`).
    obtain ⟨a₀, M, hM_le, hS_img⟩ := ap_filter_eq_image_range (N_cut N) (2 * N) D₁₂ r_base hD12_pos hNcut_le
    have hS_eq : S_base = (Finset.range M).image (fun k => a₀ + k * D₁₂) := hS_base_eq.trans hS_img
    have hM_le_r : (M : ℝ) ≤ (2 * (N : ℝ)) / (D₁₂ : ℝ) + 1 := by
      calc (M : ℝ) ≤ (((2 * N - N_cut N) / D₁₂ : ℕ) : ℝ) + 1 := by exact_mod_cast hM_le
        _ ≤ (((2 * N - N_cut N : ℕ) : ℝ)) / (D₁₂ : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
        _ ≤ (2 * (N : ℝ)) / (D₁₂ : ℝ) + 1 := by
            gcongr; exact_mod_cast Nat.sub_le (2 * N) (N_cut N)
    -- Every `d ∈ midBrunSet N` is coprime to `D₁₂`!
    have hcop_D12 : ∀ d ∈ midBrunSet N, Nat.Coprime D₁₂ d ∧ 1 ≤ d ∧ d ≤ D_mid N ∧
        (1 < d → Y_mid N ≤ d) := fun d hd => by
      have hd_f := Finset.mem_filter.mp hd
      have hd_icc := Finset.mem_Icc.mp hd_f.1
      have hpf : ∀ p, p ∣ d → Nat.Prime p → Y_mid N ≤ p ∧ p < P_two N := fun p hpd hp =>
        (mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono hd_f.2 (prodPrimesIco_ne_zero _ _)
          (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))).2
      refine ⟨Nat.coprime_of_dvd fun p hp hpD hpd => ?_, hd_icc.1, hd_icc.2, fun hd1 => ?_⟩
      · have hpY := (hpf p hpd hp).1
        rcases hp.dvd_mul.mp hpD with hp18 | hp12
        · have hp18' : p ∣ 2 * 3 * 3 := hp18
          have hp23 : p = 2 ∨ p = 3 := by
            rcases hp.dvd_mul.mp hp18' with h23 | h3
            · rcases hp.dvd_mul.mp h23 with h2 | h3'
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
              · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3')
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
          omega
        · rcases hp.dvd_mul.mp hp12 with hp1 | hp2
          · exact absurd (hd1_ltY p hp1 hp) (by omega)
          · exact absurd (hd2_ltY p hp2 hp) (by omega)
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
        exact (hpf p hpd hp).1.trans (Nat.le_of_dvd (by omega) hpd)
    -- Rewrite the target sum in terms of `k ∈ Ioc 0 M` (with `k - 1 ∈ range M`) and `α = θ * D₁₂`!
    let α : ℝ := θ * (D₁₂ : ℝ)
    -- For each `d ∈ midBrunSet N`, find the unique residue `r_d` mod `d` such that
    -- `d ∣ (if shift_flag then a₀ + k * D₁₂ + 2 else a₀ + k * D₁₂) ↔ k % d = r_d % d`!
    have hex_res : ∀ d ∈ midBrunSet N, ∃ r_d : ℕ, ∀ k : ℕ,
        d ∣ (if shift_flag then a₀ + k * D₁₂ + 2 else a₀ + k * D₁₂) ↔ (k + 1) % d = r_d % d := by
      intro d hd
      have ⟨hcop, hd1, _, _⟩ := hcop_D12 d hd
      -- By Bezout / gcd = 1, `D₁₂` has a multiplicative inverse mod `d`.
      let b0 : ℕ := if shift_flag then a₀ + 2 else a₀
      have hex : ∃ u : ℕ, (u * D₁₂ + b0) % d = 0 := by
        have hbez := Nat.gcd_eq_gcd_ab D₁₂ d
        rw [hcop.gcd_eq_one] at hbez
        let v : ℤ := -(b0 : ℤ) * Nat.gcdA D₁₂ d
        let u : ℕ := Int.toNat (v % (d : ℤ))
        have hd_zpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd1
        have hu_mod : (u : ℤ) ≡ v [ZMOD (d : ℤ)] := by
          rw [Int.ModEq, Int.ofNat_toNat, max_eq_left (Int.emod_nonneg v hd_zpos.ne'), Int.emod_emod]
        refine ⟨u, ?_⟩
        have h0 : ((u * D₁₂ + b0 : ℕ) : ℤ) ≡ 0 [ZMOD (d : ℤ)] := by
          have h1 : (u : ℤ) * (D₁₂ : ℤ) + (b0 : ℤ) ≡ v * (D₁₂ : ℤ) + (b0 : ℤ) [ZMOD (d : ℤ)] :=
            (hu_mod.mul_right (D₁₂ : ℤ)).add_right (b0 : ℤ)
          have h2 : v * (D₁₂ : ℤ) + (b0 : ℤ) = (b0 : ℤ) * (d : ℤ) * Nat.gcdB D₁₂ d := by
            push_cast at hbez; dsimp only [v]; nlinarith [hbez]
          have h3 : (b0 : ℤ) * (d : ℤ) * Nat.gcdB D₁₂ d ≡ 0 [ZMOD (d : ℤ)] := by
            rw [Int.modEq_zero_iff_dvd]; exact ⟨(b0 : ℤ) * Nat.gcdB D₁₂ d, by ring⟩
          simpa only [Nat.cast_add, Nat.cast_mul] using h1.trans (h2 ▸ h3)
        have hdvd_z : (d : ℤ) ∣ ((u * D₁₂ + b0 : ℕ) : ℤ) := Int.modEq_zero_iff_dvd.mp h0
        exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hdvd_z)
      obtain ⟨u, hu⟩ := hex
      refine ⟨u + 1, fun k => ?_⟩
      have hrew_if : (if shift_flag then a₀ + k * D₁₂ + 2 else a₀ + k * D₁₂) = k * D₁₂ + b0 := by
        cases shift_flag <;> dsimp only [b0] <;> simp <;> ring
      rw [hrew_if]
      constructor
      · intro hdvd
        have hmeq : k * D₁₂ + b0 ≡ u * D₁₂ + b0 [MOD d] := by
          rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hdvd, hu]
        have hkm : k * D₁₂ ≡ u * D₁₂ [MOD d] := Nat.ModEq.add_right_cancel' b0 hmeq
        have hk_eq : k ≡ u [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop.symm hkm
        exact hk_eq.add_right 1
      · intro hk1
        have hk_eq : k ≡ u [MOD d] := Nat.ModEq.add_right_cancel' 1 hk1
        have hmeq : k * D₁₂ + b0 ≡ u * D₁₂ + b0 [MOD d] := (hk_eq.mul_right D₁₂).add_right b0
        exact Nat.dvd_of_mod_eq_zero (Eq.trans hmeq hu)
    let r_fn : ℕ → ℕ := fun d => if h : d ∈ midBrunSet N then (hex_res d h).choose else 0
    have hr_fn : ∀ d ∈ midBrunSet N, ∀ k : ℕ,
        d ∣ (if shift_flag then a₀ + k * D₁₂ + 2 else a₀ + k * D₁₂) ↔ (k + 1) % d = r_fn d % d := fun d hd => by
      dsimp only [r_fn]; rw [dif_pos hd]; exact (hex_res d hd).choose_spec
    let S_sub : ℕ → ℂ := fun d => ∑ k ∈ (Finset.Ioc 0 M).filter (fun k => k % d = r_fn d % d), Ex (α * (k : ℝ))
    let S_all : ℂ := ∑ k ∈ Finset.Ioc 0 M, Ex (α * (k : ℝ))
    -- Factor out `Ex (θ * a₀ - α)` and swap sums so the norm equals `‖∑ d, w d * (S_sub d - (1/d) * S_all)‖`.
    have hnorm_rew :
        ‖∑ p ∈ S_base, ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then p + 2 else p) then
              midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) *
            Ex (θ * (p : ℝ))‖ =
        ‖∑ d ∈ midBrunSet N, (midBrunWeight N is_upper hY5 hYP d : ℂ) *
          (S_sub d - ((1 / (d : ℝ) : ℝ) : ℂ) * S_all)‖ := by
      have hphase_eq : ∀ k : ℕ,
          Ex (θ * ((a₀ + k * D₁₂ : ℕ) : ℝ)) = Ex (θ * (a₀ : ℝ) - α) * Ex (α * ((k + 1 : ℕ) : ℝ)) := fun k => by
        rw [← Ex_add]; congr 1; dsimp only [α]; push_cast; ring
      have hinner :
          ∑ p ∈ S_base, ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then p + 2 else p) then
              midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) *
            Ex (θ * (p : ℝ)) =
          Ex (θ * (a₀ : ℝ) - α) *
            ∑ d ∈ midBrunSet N, (midBrunWeight N is_upper hY5 hYP d : ℂ) *
              (S_sub d - ((1 / (d : ℝ) : ℝ) : ℂ) * S_all) := by
        rw [hS_eq, Finset.sum_image (fun k₁ _ k₂ _ heq => by
          have : k₁ * D₁₂ = k₂ * D₁₂ := by omega
          exact Nat.eq_of_mul_eq_mul_right hD12_pos this)]
        have hstep1 :
            ∑ k ∈ Finset.range M,
              ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then a₀ + k * D₁₂ + 2 else a₀ + k * D₁₂) then
                midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) *
              Ex (θ * ((a₀ + k * D₁₂ : ℕ) : ℝ)) =
            Ex (θ * (a₀ : ℝ) - α) *
              ∑ k ∈ Finset.range M,
                ∑ d ∈ midBrunSet N, (midBrunWeight N is_upper hY5 hYP d : ℂ) *
                  (((if (k + 1) % d = r_fn d % d then (1 : ℂ) else 0) - ((1 / (d : ℝ) : ℝ) : ℂ)) *
                    Ex (α * ((k + 1 : ℕ) : ℝ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hphase_eq k]
          have hdiff : ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then a₀ + k * D₁₂ + 2 else a₀ + k * D₁₂) then
                  midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) =
              ∑ d ∈ midBrunSet N, (midBrunWeight N is_upper hY5 hYP d : ℂ) *
                ((if (k + 1) % d = r_fn d % d then (1 : ℂ) else 0) - ((1 / (d : ℝ) : ℝ) : ℂ)) := by
            unfold midBrunMean
            rw [Complex.ofReal_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun d hd => ?_
            simp only [hr_fn d hd k]
            split_ifs <;> (push_cast; ring)
          rw [hdiff, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
        rw [hstep1]
        refine congrArg (Ex (θ * (a₀ : ℝ) - α) * ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum]
        refine congrArg ((midBrunWeight N is_upper hY5 hYP d : ℂ) * ·) ?_
        have hbij : ∑ k ∈ Finset.range M,
              (((if (k + 1) % d = r_fn d % d then (1 : ℂ) else 0) - ((1 / (d : ℝ) : ℝ) : ℂ)) *
                Ex (α * ((k + 1 : ℕ) : ℝ))) =
            ∑ k ∈ Finset.Ioc 0 M,
              (((if k % d = r_fn d % d then (1 : ℂ) else 0) - ((1 / (d : ℝ) : ℝ) : ℂ)) *
                Ex (α * (k : ℝ))) := by
          refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro k hk; exact Finset.mem_Ioc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hk⟩
          · intro k₁ _ k₂ _ heq; omega
          · intro k hk
            have hk' := Finset.mem_Ioc.mp hk
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        rw [hbij]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        refine congrArg (· - ((1 / (d : ℝ) : ℝ) : ℂ) * S_all) ?_
        dsimp only [S_sub]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hinner, norm_mul, norm_Ex, one_mul]
    rw [hnorm_rew]
    -- Apply Dirichlet approximation to `α` with denominator bound `Q_nat = ⌊(2N)^(51/100)⌋`.
    let Q_nat := Nat.floor ((2 * (N : ℝ)) ^ (51 / 100 : ℝ))
    have hQ_nat_pos : 0 < Q_nat := by
      have h1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (51 / 100 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      exact Nat.floor_pos.mpr h1
    obtain ⟨s, hs_le, hs_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ_nat_pos
    let q₀ := s.den
    let a := s.num
    let β := α - (a : ℝ) / (q₀ : ℝ)
    have hq0_pos : 0 < q₀ := s.pos
    have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
    have hcop_aq : IsCoprime a (q₀ : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr s.reduced
    have hq0_le_Q : (q₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (51 / 100 : ℝ) :=
      (by exact_mod_cast hs_den : (q₀ : ℝ) ≤ (Q_nat : ℝ)).trans (Nat.floor_le (by positivity))
    have hβ_Q : |β| ≤ 1 / ((2 * (N : ℝ)) ^ (51 / 100 : ℝ) * (q₀ : ℝ)) := by
      have hQ1 : (2 * (N : ℝ)) ^ (51 / 100 : ℝ) ≤ (Q_nat : ℝ) + 1 :=
        (Nat.lt_floor_add_one _).le
      calc |β| = |α - (s : ℝ)| := by dsimp [β, a, q₀]; rw [Rat.cast_def]
        _ ≤ 1 / (((Q_nat : ℝ) + 1) * (q₀ : ℝ)) := hs_le
        _ ≤ 1 / ((2 * (N : ℝ)) ^ (51 / 100 : ℝ) * (q₀ : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hQ1 hq0_rpos.le)
    have hβ_q2 : |β| ≤ 1 / (q₀ : ℝ) ^ 2 := by
      have hqQ : (q₀ : ℝ) ≤ (Q_nat : ℝ) + 1 := by exact_mod_cast hs_den.trans (Nat.le_succ Q_nat)
      calc |β| = |α - (s : ℝ)| := by dsimp [β, a, q₀]; rw [Rat.cast_def]
        _ ≤ 1 / (((Q_nat : ℝ) + 1) * (q₀ : ℝ)) := hs_le
        _ ≤ 1 / (q₀ : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    -- Helper: split triangle inequality `‖∑ d, w d * (S_sub d - (1/d) S_all)‖ ≤ C_mid * (∑ d, ‖S_sub d‖ + ‖S_all‖)`.
    have hsplit_tri :
        ‖∑ d ∈ midBrunSet N, (midBrunWeight N is_upper hY5 hYP d : ℂ) *
          (S_sub d - ((1 / (d : ℝ) : ℝ) : ℂ) * S_all)‖ ≤
        C_mid * ((∑ d ∈ midBrunSet N, ‖S_sub d‖) + ‖S_all‖) := by
      have hrew : ∑ d ∈ midBrunSet N, (midBrunWeight N is_upper hY5 hYP d : ℂ) *
            (S_sub d - ((1 / (d : ℝ) : ℝ) : ℂ) * S_all) =
          (∑ d ∈ midBrunSet N, (midBrunWeight N is_upper hY5 hYP d : ℂ) * S_sub d) -
            (midBrunMean N is_upper hY5 hYP : ℂ) * S_all := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        unfold midBrunMean
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by push_cast; ring
      rw [hrew]
      have h1 : ‖∑ d ∈ midBrunSet N, (midBrunWeight N is_upper hY5 hYP d : ℂ) * S_sub d‖ ≤
          C_mid * ∑ d ∈ midBrunSet N, ‖S_sub d‖ := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hw_mid d hd) (norm_nonneg _)
      have h2 : ‖(midBrunMean N is_upper hY5 hYP : ℂ) * S_all‖ ≤ C_mid * ‖S_all‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hmean_le (norm_nonneg _)
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hDmid_card : ((midBrunSet N).card : ℝ) ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := by
      have hsub : midBrunSet N ⊆ Finset.Icc 1 (D_mid N) := Finset.filter_subset _ _
      have hc : (midBrunSet N).card ≤ D_mid N := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      exact (by exact_mod_cast hc : ((midBrunSet N).card : ℝ) ≤ (D_mid N : ℝ)).trans hDmid_le
    have hDmid_pos : 1 ≤ D_mid N := by
      have : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      exact Nat.floor_pos.mpr this
    have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) + 1 := by
      have hD12_1 : (1 : ℝ) ≤ (D₁₂ : ℝ) := by exact_mod_cast hD12_pos
      have h1 : (2 * (N : ℝ)) / (D₁₂ : ℝ) ≤ 2 * (N : ℝ) := div_le_self h2N_pos.le hD12_1
      linarith
    have hM_le_4N : (M : ℝ) ≤ 4 * (N : ℝ) := by
      have : (1 : ℝ) ≤ 2 * (N : ℝ) := h2N1
      linarith
    have hY_le_q01 : (Y_mid N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
      have hY_ub : (Y_mid N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by
        have hc := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ))).le
        have hge1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        dsimp [Y_mid]; linarith
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 - 55 / 1000000 : ℝ) := by
        have h1 : (1000 : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 * (N : ℝ)) ^ (1 / 100 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hQ_pos_r (by norm_num)
        rw [← Real.rpow_mul h2N_pos.le] at h1
        have h2le : (2 : ℝ) ≤ (1000 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by norm_num)
        exact (h2le.trans h1).trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      calc (Y_mid N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := hY_ub
        _ ≤ (2 * (N : ℝ)) ^ (1 / 100 - 55 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
    -- Split into the 3 Dirichlet cases!
    by_cases hcase1 : (2 * (N : ℝ)) ^ (1 / 100 : ℝ) < (q₀ : ℝ)
    · -- CASE 1: `q₀ > (2N)^(1/100)` — use `VaughanHyperbolic.sum_variable_reciprocal_Ioc_le`!
      refine hsplit_tri.trans (mul_le_mul_of_nonneg_left ?_ hCmid)
      have hsub_ioc : midBrunSet N ⊆ Finset.Ioc 0 (D_mid N) := fun d hd => by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        exact Finset.mem_Ioc.mpr ⟨by omega, this.2⟩
      have hSsub_bd : ∑ d ∈ midBrunSet N, ‖S_sub d‖ ≤
          RealTypeI.hyperbolicCost (M : ℝ) (D_mid N) q₀ + ((midBrunSet N).card : ℝ) := by
        have hpt : ∀ d ∈ midBrunSet N,
            ‖S_sub d‖ ≤ truncatedInv ((M : ℝ) / (d : ℝ)) (intDistance (α * (d : ℝ))) + 1 := fun d hd => by
          have hd1 := (hcop_D12 d hd).2.1
          exact norm_sum_Ex_ap_le_truncatedInv_add_one 0 M d (r_fn d) hd1 (Nat.zero_le M)
            ((M : ℝ) / (d : ℝ)) (by simpa using (Nat.cast_div_le : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ))) α
        calc ∑ d ∈ midBrunSet N, ‖S_sub d‖
            ≤ ∑ d ∈ midBrunSet N, (truncatedInv ((M : ℝ) / (d : ℝ)) (intDistance (α * (d : ℝ))) + 1) :=
              Finset.sum_le_sum hpt
          _ = (∑ d ∈ midBrunSet N, truncatedInv ((M : ℝ) / (d : ℝ)) (intDistance (α * (d : ℝ)))) +
                ((midBrunSet N).card : ℝ) := by rw [Finset.sum_add_distrib]; simp
          _ ≤ (∑ d ∈ Finset.Ioc 0 (D_mid N), truncatedInv ((M : ℝ) / (d : ℝ)) (intDistance (α * (d : ℝ)))) +
                ((midBrunSet N).card : ℝ) := by
              refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub_ioc fun d _ _ => ?_) le_rfl
              unfold truncatedInv; split_ifs; positivity; exact le_min (by positivity) (div_nonneg zero_le_one (intDistance_nonneg _))
          _ ≤ RealTypeI.hyperbolicCost (M : ℝ) (D_mid N) q₀ + ((midBrunSet N).card : ℝ) := add_le_add
                (VaughanHyperbolic.sum_variable_reciprocal_Ioc_le α a q₀ hq0_pos hcop_aq hβ_q2 M (D_mid N)) le_rfl
      have hSall_bd : ‖S_all‖ ≤ RealTypeI.hyperbolicCost (M : ℝ) (D_mid N) q₀ + 1 := by
        have h1 : ‖S_all‖ ≤ truncatedInv ((M : ℝ) / ((1 : ℕ) : ℝ)) (intDistance (α * ((1 : ℕ) : ℝ))) + 1 := by
          have heq : S_all = ∑ k ∈ (Finset.Ioc 0 M).filter (fun k => k % 1 = 0 % 1), Ex (α * (k : ℝ)) := by
            dsimp only [S_all]; rw [Finset.filter_true_of_mem (fun k _ => by simp only [Nat.mod_one])]
          rw [heq]
          exact norm_sum_Ex_ap_le_truncatedInv_add_one 0 M 1 0 one_pos (Nat.zero_le M)
            ((M : ℝ) / ((1 : ℕ) : ℝ)) (by simp) α
        have h2 : truncatedInv ((M : ℝ) / ((1 : ℕ) : ℝ)) (intDistance (α * ((1 : ℕ) : ℝ))) ≤
            ∑ d ∈ Finset.Ioc 0 (D_mid N), truncatedInv ((M : ℝ) / (d : ℝ)) (intDistance (α * (d : ℝ))) :=
          Finset.single_le_sum (f := fun d : ℕ => truncatedInv ((M : ℝ) / (d : ℝ)) (intDistance (α * (d : ℝ))))
            (fun d _ => by unfold truncatedInv; split_ifs; positivity; exact le_min (by positivity) (div_nonneg zero_le_one (intDistance_nonneg _)))
            (Finset.mem_Ioc.mpr ⟨one_pos, hDmid_pos⟩)
        exact h1.trans (add_le_add (h2.trans (VaughanHyperbolic.sum_variable_reciprocal_Ioc_le α a q₀ hq0_pos hcop_aq hβ_q2 M (D_mid N))) le_rfl)
      have hhyp_bd : RealTypeI.hyperbolicCost (M : ℝ) (D_mid N) q₀ ≤
          40 * (Real.log (2 * (N : ℝ)) + 1) *
            ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) := by
        unfold RealTypeI.hyperbolicCost
        have hlogq : 1 + Real.log (2 * (q₀ : ℝ)) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
          have h2q : 2 * (q₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (2 : ℝ) := by
            calc 2 * (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (51 / 100 : ℝ) := by linarith
              _ ≤ (2 * (N : ℝ)) * (2 * (N : ℝ)) := by
                  have h1 : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
                  have h2 : (2 * (N : ℝ)) ^ (51 / 100 : ℝ) ≤ 2 * (N : ℝ) :=
                    (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
                  nlinarith
              _ = (2 * (N : ℝ)) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
          have hl := Real.log_le_log (by positivity) h2q
          rw [Real.log_rpow h2N_pos] at hl; linarith
        have hlogD : 1 + Real.log ((D_mid N : ℝ) + 1) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
          have hD2 : (D_mid N : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (2 : ℝ) := by
            have h1 : (D_mid N : ℝ) ≤ 2 * (N : ℝ) :=
              hDmid_le.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
            have h2 : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
            rw [Real.rpow_two, sq]; nlinarith
          have hl := Real.log_le_log (by positivity) hD2
          rw [Real.log_rpow h2N_pos] at hl; linarith
        have hDq : (D_mid N : ℝ) + (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by
          have h1 := hDmid_le.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (465 / 1000 : ℝ) ≤ 52 / 100))
          have h2 := hq0_le_Q.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (51 / 100 : ℝ) ≤ 52 / 100))
          linarith
        have hMq : (M : ℝ) / (q₀ : ℝ) ≤ (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + 1 := by
          have hY_pos : (0 : ℝ) < (Y_mid N : ℝ) := by exact_mod_cast (by omega : 0 < Y_mid N)
          have hq_geY : (Y_mid N : ℝ) ≤ (q₀ : ℝ) := hY_le_q01.trans hcase1.le
          have h1 : (M : ℝ) / (q₀ : ℝ) ≤ ((2 * (N : ℝ)) / (D₁₂ : ℝ) + 1) / (q₀ : ℝ) :=
            div_le_div_of_nonneg_right hM_le_r hq0_rpos.le
          rw [add_div] at h1
          have h2 : (2 * (N : ℝ)) / (D₁₂ : ℝ) / (q₀ : ℝ) ≤ (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) := by
            have hD_ge : ((d₁ * d₂ : ℕ) : ℝ) ≤ (D₁₂ : ℝ) := by
              dsimp [D₁₂]; push_cast; nlinarith [show (0 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) by positivity]
            have ha : (2 * (N : ℝ)) / (D₁₂ : ℝ) ≤ (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left h2N_pos.le (by positivity) hD_ge
            exact (div_le_div_of_nonneg_right ha hq0_rpos.le).trans
              (div_le_div_of_nonneg_left (by positivity) hY_pos hq_geY)
          have h3 : 1 / (q₀ : ℝ) ≤ 1 := by rw [div_le_one hq0_rpos]; exact_mod_cast hq0_pos
          linarith
        have h1le52 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        have hlogq_nn : 0 ≤ 1 + Real.log (2 * (q₀ : ℝ)) := by
          have : (1 : ℝ) ≤ 2 * (q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q₀)
          linarith only [Real.log_nonneg this]
        have hlogD_nn : 0 ≤ 1 + Real.log ((D_mid N : ℝ) + 1) := by
          have : (1 : ℝ) ≤ (D_mid N : ℝ) + 1 := by linarith only [show (0 : ℝ) ≤ (D_mid N : ℝ) from Nat.cast_nonneg _]
          linarith only [Real.log_nonneg this]
        have hA : 8 * ((D_mid N : ℝ) + (q₀ : ℝ)) * (1 + Real.log (2 * (q₀ : ℝ))) ≤
            32 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by
          calc _ ≤ 8 * (2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) * (2 * (Real.log (2 * (N : ℝ)) + 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hDq (by norm_num)) hlogq hlogq_nn (by positivity)
            _ = 32 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by ring
        have hB : 4 * (M : ℝ) / (q₀ : ℝ) * (1 + Real.log ((D_mid N : ℝ) + 1)) ≤
            8 * (Real.log (2 * (N : ℝ)) + 1) *
              ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) := by
          rw [mul_div_assoc]
          calc _ ≤ 4 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) *
                (2 * (Real.log (2 * (N : ℝ)) + 1)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hMq, h1le52]) (by norm_num)) hlogD hlogD_nn (by positivity)
            _ = _ := by ring
        have hnn1 : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) := by positivity
        linarith only [hA, hB, hnn1]
      have hcard52 : ((midBrunSet N).card : ℝ) + 1 ≤ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by
        have h1 := hDmid_card.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (465 / 1000 : ℝ) ≤ 52 / 100))
        have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith only [h1, h2]
      have hL12 : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by nlinarith only [hlog1]
      have h1L2 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by nlinarith only [hlog1]
      have hbase_nn : 0 ≤ (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by positivity
      have h985_nn : 0 ≤ (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by positivity
      have h52_nn : 0 ≤ (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by positivity
      have hs1 : (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) ≤
          (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL12 hbase_nn
      have h40s1 : 40 * (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) ≤
          40 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs1 (by norm_num)
      have hs2 : (2 * (N : ℝ)) ^ (52 / 100 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) :=
        le_mul_of_one_le_left h52_nn h1L2
      have hs3 : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by positivity
      have hs4 : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) := by positivity
      have hs5 : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by positivity
      have hexp1 : 1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
            ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) =
          1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ))) +
          1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ)) +
          1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) := by ring
      have hexp2 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) =
          (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) +
          (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by ring
      rw [hexp1]
      linarith only [hSsub_bd, hSall_bd, hhyp_bd, hcard52, h40s1, hs2, hs3, hs4, hs5, hexp2]
    · push Not at hcase1
      by_cases hcase2 : 1 < q₀
      · -- CASE 2: `1 < q₀ ≤ (2N)^(1/100)`!
        refine hsplit_tri.trans (mul_le_mul_of_nonneg_left ?_ hCmid)
        -- Helper: if `¬ q₀ ∣ d` and `1 ≤ d ≤ D_mid N`, then `intDistance (α * d) ≥ 1 / (2 * q₀)`.
        have hndvd_dist : ∀ d : ℕ, 1 ≤ d → d ≤ D_mid N → ¬ q₀ ∣ d →
            1 / (2 * (q₀ : ℝ)) ≤ intDistance (α * (d : ℝ)) := by
          intro d hd1 hd_le hndvd
          have hdβ : |(d : ℝ) * β| ≤ 1 / (16 * (q₀ : ℝ)) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
            have hd_r : (d : ℝ) ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) :=
              (by exact_mod_cast hd_le : (d : ℝ) ≤ (D_mid N : ℝ)).trans hDmid_le
            calc (d : ℝ) * |β| ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) * (1 / ((2 * (N : ℝ)) ^ (51 / 100 : ℝ) * (q₀ : ℝ))) :=
                  mul_le_mul hd_r hβ_Q (abs_nonneg _) (by positivity)
              _ = ((2 * (N : ℝ)) ^ (465 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (51 / 100 : ℝ)) / (q₀ : ℝ) := by ring
              _ ≤ (1 / 16 : ℝ) / (q₀ : ℝ) := by
                  refine div_le_div_of_nonneg_right ?_ hq0_rpos.le
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hQ_gap]
              _ = 1 / (16 * (q₀ : ℝ)) := by ring
          -- Distance of `d * a / q₀` to any integer `m` is `≥ 1 / q₀` because `q₀ ∤ d * a`.
          have hda_ndvd : ¬ ((q₀ : ℤ) ∣ (d : ℤ) * a) := by
            intro hdvd
            have hq_d : (q₀ : ℤ) ∣ (d : ℤ) := hcop_aq.symm.dvd_of_dvd_mul_right hdvd
            exact hndvd (Int.ofNat_dvd.mp hq_d)
          have hdist_rat : ∀ m : ℤ, 1 / (q₀ : ℝ) ≤ |(d : ℝ) * ((a : ℝ) / (q₀ : ℝ)) - (m : ℝ)| := fun m => by
            have hne : (d : ℤ) * a - m * (q₀ : ℤ) ≠ 0 := by
              intro h0
              have heq : (d : ℤ) * a = m * (q₀ : ℤ) := sub_eq_zero.mp h0
              exact hda_ndvd ⟨m, by linarith⟩
            have habs1 : (1 : ℝ) ≤ |((d : ℤ) * a - m * (q₀ : ℤ) : ℝ)| := by
              have h1 : (1 : ℤ) ≤ |(d : ℤ) * a - m * (q₀ : ℤ)| := Int.one_le_abs hne
              exact_mod_cast h1
            have hrew : (d : ℝ) * ((a : ℝ) / (q₀ : ℝ)) - (m : ℝ) =
                (((d : ℤ) * a - m * (q₀ : ℤ) : ℤ) : ℝ) / (q₀ : ℝ) := by
              push_cast; field_simp [hq0_rpos.ne']
            rw [hrew, abs_div, abs_of_pos hq0_rpos]
            exact div_le_div_of_nonneg_right (by simpa using habs1) hq0_rpos.le
          -- Now `intDistance (α * d) = |α * d - round (α * d)|`.
          have hId : intDistance (α * (d : ℝ)) = |α * (d : ℝ) - (round (α * (d : ℝ)) : ℝ)| :=
            (abs_sub_round_eq_min _).symm
          rw [hId]
          have h1 := hdist_rat (round (α * (d : ℝ)))
          have hsplit : (d : ℝ) * ((a : ℝ) / (q₀ : ℝ)) - (round (α * (d : ℝ)) : ℝ) =
              (α * (d : ℝ) - (round (α * (d : ℝ)) : ℝ)) - (d : ℝ) * β := by dsimp [β]; ring
          have htri : 1 / (q₀ : ℝ) ≤ |α * (d : ℝ) - (round (α * (d : ℝ)) : ℝ)| + |(d : ℝ) * β| := by
            calc 1 / (q₀ : ℝ) ≤ |(d : ℝ) * ((a : ℝ) / (q₀ : ℝ)) - (round (α * (d : ℝ)) : ℝ)| := h1
              _ = |(α * (d : ℝ) - (round (α * (d : ℝ)) : ℝ)) - (d : ℝ) * β| := by rw [hsplit]
              _ ≤ |α * (d : ℝ) - (round (α * (d : ℝ)) : ℝ)| + |(d : ℝ) * β| := abs_sub _ _
          have hq_arith : 1 / (2 * (q₀ : ℝ)) + 1 / (16 * (q₀ : ℝ)) ≤ 1 / (q₀ : ℝ) := by
            rw [show 1 / (2 * (q₀ : ℝ)) = (1 / 2) * (1 / (q₀ : ℝ)) by ring,
                show 1 / (16 * (q₀ : ℝ)) = (1 / 16) * (1 / (q₀ : ℝ)) by ring]
            have hinv_nn : 0 ≤ 1 / (q₀ : ℝ) := by positivity
            linarith only [hinv_nn]
          linarith only [htri, hdβ, hq_arith]
        -- Bound `‖S_all‖` (here `d = 1`, `¬ q₀ ∣ 1`).
        have hSall_bd : ‖S_all‖ ≤ 3 * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
          have hnd1 : ¬ q₀ ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
          have hdist1 := hndvd_dist 1 le_rfl hDmid_pos hnd1
          have heq : S_all = ∑ k ∈ (Finset.Ioc 0 M).filter (fun k => k % 1 = 0 % 1), Ex (α * (k : ℝ)) := by
            dsimp only [S_all]; rw [Finset.filter_true_of_mem (fun k _ => by simp only [Nat.mod_one])]
          rw [heq]
          have hb := norm_sum_Ex_ap_le_inv 0 M 1 0 one_pos (Nat.zero_le M) α (1 / (2 * (q₀ : ℝ))) (by positivity) (by simpa using hdist1)
          have hinv : 1 / (1 / (2 * (q₀ : ℝ))) = 2 * (q₀ : ℝ) := by field_simp
          rw [hinv] at hb
          linarith only [hb, hcase1, hQ_pos_r]
        -- Split `midBrunSet N` into `q₀ ∣ d` and `¬ q₀ ∣ d`.
        rw [← Finset.sum_filter_add_sum_filter_not (midBrunSet N) (fun d => q₀ ∣ d)]
        -- Part A: `¬ q₀ ∣ d`.
        have hpartA : ∑ d ∈ (midBrunSet N).filter (fun d => ¬ q₀ ∣ d), ‖S_sub d‖ ≤
            3 * (2 * (N : ℝ)) ^ (475 / 1000 : ℝ) := by
          have hpt : ∀ d ∈ (midBrunSet N).filter (fun d => ¬ q₀ ∣ d),
              ‖S_sub d‖ ≤ 3 * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := fun d hd => by
            have hd_f := Finset.mem_filter.mp hd
            have ⟨_, hd1, hd_le, _⟩ := hcop_D12 d hd_f.1
            have hdist := hndvd_dist d hd1 hd_le hd_f.2
            have hb := norm_sum_Ex_ap_le_inv 0 M d (r_fn d) hd1 (Nat.zero_le M) α (1 / (2 * (q₀ : ℝ))) (by positivity) hdist
            have hinv : 1 / (1 / (2 * (q₀ : ℝ))) = 2 * (q₀ : ℝ) := by field_simp
            rw [hinv] at hb; linarith only [hb, hcase1, hQ_pos_r]
          calc _ ≤ ∑ _d ∈ (midBrunSet N).filter (fun d => ¬ q₀ ∣ d), (3 * (2 * (N : ℝ)) ^ (1 / 100 : ℝ)) :=
                Finset.sum_le_sum hpt
            _ = (((midBrunSet N).filter (fun d => ¬ q₀ ∣ d)).card : ℝ) * (3 * (2 * (N : ℝ)) ^ (1 / 100 : ℝ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) * (3 * (2 * (N : ℝ)) ^ (1 / 100 : ℝ)) := by
                gcongr
                exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hDmid_card
            _ = 3 * (2 * (N : ℝ)) ^ (475 / 1000 : ℝ) := by
                rw [mul_left_comm, ← Real.rpow_add h2N_pos]; congr 2; norm_num
        -- Part B: `q₀ ∣ d`.
        have hpartB : ∑ d ∈ (midBrunSet N).filter (fun d => q₀ ∣ d), ‖S_sub d‖ ≤
            4 * (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) +
              3 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by
          set S_dvd := (midBrunSet N).filter (fun d => q₀ ∣ d)
          by_cases hSne_d : S_dvd.Nonempty
          · obtain ⟨d0, hd0⟩ := hSne_d
            have hd0_f := Finset.mem_filter.mp hd0
            -- Since `q₀ > 1` and `q₀ ∣ d0 ∈ midBrunSet N`, we must have `Y_mid N ≤ q₀`!
            have hY_le_q0 : Y_mid N ≤ q₀ := by
              obtain ⟨p, hp_pr, hp_q0⟩ := Nat.exists_prime_and_dvd (by omega : q₀ ≠ 1)
              have hp_d0 : p ∣ d0 := hp_q0.trans hd0_f.2
              have hd0_m := Finset.mem_filter.mp hd0_f.1
              have hp_Ico := (mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono (hp_d0.trans hd0_m.2)
                (prodPrimesIco_ne_zero _ _) (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_rfl, hp_pr.ne_zero⟩))).2
              exact hp_Ico.1.trans (Nat.le_of_dvd hq0_pos hp_q0)
            have hY_le_q0_r : (Y_mid N : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hY_le_q0
            -- Map `d ↦ d / q₀` injectively into `Ioc 0 (D_mid N)`.
            have hpt : ∀ d ∈ S_dvd, ‖S_sub d‖ ≤ (M : ℝ) / ((q₀ : ℝ) * ((d / q₀ : ℕ) : ℝ)) + 1 := fun d hd => by
              have hd_f := Finset.mem_filter.mp hd
              have hd1 := (hcop_D12 d hd_f.1).2.1
              have h1 := norm_sum_Ex_ap_le_card 0 M d (r_fn d) hd1 (Nat.zero_le M) α
              have hmul_eq : (d : ℝ) = (q₀ : ℝ) * ((d / q₀ : ℕ) : ℝ) := by
                exact_mod_cast (Nat.mul_div_cancel' hd_f.2).symm
              simpa [hmul_eq] using h1
            have hinj : Set.InjOn (fun d => d / q₀) (S_dvd : Set ℕ) := fun x hx y hy heq => by
              dsimp only at heq
              have hx' := (Finset.mem_filter.mp hx).2
              have hy' := (Finset.mem_filter.mp hy).2
              rw [← Nat.mul_div_cancel' hx', ← Nat.mul_div_cancel' hy', heq]
            have hmaps : Set.MapsTo (fun d => d / q₀) (S_dvd : Set ℕ) (Finset.Ioc 0 (D_mid N) : Set ℕ) := fun d hd => by
              have hd_f := Finset.mem_filter.mp hd
              have ⟨_, hd1, hd_le, _⟩ := hcop_D12 d hd_f.1
              exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hd_f.2) hq0_pos, (Nat.div_le_self _ _).trans hd_le⟩
            have hsum_inv : ∑ d ∈ S_dvd, (1 : ℝ) / ((d / q₀ : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
              have h1 : ∑ d ∈ S_dvd, (1 : ℝ) / ((d / q₀ : ℕ) : ℝ) ≤
                  ∑ t ∈ Finset.Ioc 0 (D_mid N), (1 : ℝ) / (t : ℝ) := by
                rw [← Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / (t : ℝ)) hinj]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                  (fun _ _ _ => by positivity)
              have hD_le2N : (D_mid N : ℝ) ≤ 2 * (N : ℝ) :=
                hDmid_le.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
              exact h1.trans ((harmonic_Ioc_le (D_mid N) hDmid_pos).trans
                (add_le_add (Real.log_le_log (by exact_mod_cast hDmid_pos) hD_le2N) le_rfl))
            calc ∑ d ∈ S_dvd, ‖S_sub d‖
                ≤ ∑ d ∈ S_dvd, ((M : ℝ) / ((q₀ : ℝ) * ((d / q₀ : ℕ) : ℝ)) + 1) := Finset.sum_le_sum hpt
              _ = ((M : ℝ) / (q₀ : ℝ)) * (∑ d ∈ S_dvd, (1 : ℝ) / ((d / q₀ : ℕ) : ℝ)) + (S_dvd.card : ℝ) := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1
                  · refine Finset.sum_congr rfl fun d _ => by ring
                  · simp
              _ ≤ (((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + 1)) * (Real.log (2 * (N : ℝ)) + 1) +
                    (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := by
                  have hY_pos : (0 : ℝ) < (Y_mid N : ℝ) := by exact_mod_cast (by omega : 0 < Y_mid N)
                  have hMq : (M : ℝ) / (q₀ : ℝ) ≤ (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + 1 := by
                    have h1 := div_le_div_of_nonneg_right hM_le_r hq0_rpos.le
                    rw [add_div] at h1
                    have hD_ge : ((d₁ * d₂ : ℕ) : ℝ) ≤ (D₁₂ : ℝ) := by
                      dsimp [D₁₂]; push_cast; nlinarith [show (0 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) by positivity]
                    have ha := div_le_div_of_nonneg_left h2N_pos.le (by positivity) hD_ge
                    have hb := (div_le_div_of_nonneg_right ha hq0_rpos.le).trans
                      (div_le_div_of_nonneg_left (by positivity) hY_pos hY_le_q0_r)
                    have hc : 1 / (q₀ : ℝ) ≤ 1 := by rw [div_le_one hq0_rpos]; exact_mod_cast hq0_pos
                    linarith
                  have hcard_d : (S_dvd.card : ℝ) ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) :=
                    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hDmid_card
                  exact add_le_add (mul_le_mul hMq hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) hcard_d
              _ ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) +
                    3 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by
                  have hlog_le : Real.log (2 * (N : ℝ)) + 1 ≤ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by
                    have hl : Real.log (2 * (N : ℝ)) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) - 2 := by
                      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 * (N : ℝ)) ^ (1 / 2 : ℝ))
                      rw [Real.log_rpow h2N_pos] at h1; linarith
                    have h52 := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 2 : ℝ) ≤ 52 / 100)
                    linarith
                  have h465 := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (465 / 1000 : ℝ) ≤ 52 / 100)
                  have hnn_b : (0 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) := by positivity
                  have hrew_l : ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + 1) * (Real.log (2 * (N : ℝ)) + 1) =
                      (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) + (Real.log (2 * (N : ℝ)) + 1) := by ring
                  have hrew_r : 4 * (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) =
                      4 * ((Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ))) := by ring
                  linarith only [hlog_le, h465, hnn_b, hrew_l, hrew_r]
          · rw [Finset.not_nonempty_iff_eq_empty] at hSne_d
            rw [hSne_d, Finset.sum_empty]; positivity
        have h475 := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (475 / 1000 : ℝ) ≤ 52 / 100)
        have h01 := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 100 : ℝ) ≤ 52 / 100)
        have hL12 : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by nlinarith only [hlog1]
        have h1L2 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by nlinarith only [hlog1]
        have hbase1 : 0 ≤ (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) := by positivity
        have h985_nn : 0 ≤ (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by positivity
        have h52_nn : 0 ≤ (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by positivity
        have hs1 := mul_le_mul_of_nonneg_right hL12 hbase1
        have h4s1 : 4 * (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) ≤
            4 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs1 (by norm_num)
        have hs2 := le_mul_of_one_le_left h52_nn h1L2
        have hs3 : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by positivity
        have hs1_nn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) := by positivity
        have hs2_nn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by positivity
        have hexp : 1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
              ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) =
            1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ))) +
            1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ)) +
            1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) := by ring
        rw [hexp]
        linarith only [hpartA, hpartB, hSall_bd, h475, h01, h4s1, hs2, hs3, hs1_nn, hs2_nn]
      · -- CASE 3: `q₀ = 1`, so `β = α - a` with `|β| ≤ (2N)^(-51/100)`.
        have hq0_eq1 : q₀ = 1 := by omega
        have hβ_eq : β = α - (a : ℝ) := by dsimp [β]; rw [hq0_eq1]; simp
        have hβ_le : |β| ≤ 1 / (2 * (N : ℝ)) ^ (51 / 100 : ℝ) := by
          simpa [hq0_eq1] using hβ_Q
        by_cases hcase3a : (2 * (N : ℝ)) ^ (-985 / 1000 : ℝ) < |β|
        · -- SUBCASE 3a: `|β| > (2N)^(-985/1000)`!
          have hβ_pos : 0 < |β| := lt_trans (by positivity) hcase3a
          refine hsplit_tri.trans (mul_le_mul_of_nonneg_left ?_ hCmid)
          have hdist_d : ∀ d : ℕ, 1 ≤ d → d ≤ D_mid N → (d : ℝ) * |β| ≤ intDistance (α * (d : ℝ)) := by
            intro d hd1 hd_le
            have hd_r : (d : ℝ) ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) :=
              (by exact_mod_cast hd_le : (d : ℝ) ≤ (D_mid N : ℝ)).trans hDmid_le
            have hsmall : (d : ℝ) * |β| ≤ 1 / 2 := by
              calc (d : ℝ) * |β| ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) * (1 / (2 * (N : ℝ)) ^ (51 / 100 : ℝ)) :=
                    mul_le_mul hd_r hβ_le (abs_nonneg _) (by positivity)
                _ = (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (51 / 100 : ℝ) := by ring
                _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hQ_gap, h2N1, show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) by positivity]
            have hrew : α * (d : ℝ) = ((a * (d : ℤ) : ℤ) : ℝ) + β * (d : ℝ) := by
              rw [hβ_eq]; push_cast; ring
            have hId : intDistance (α * (d : ℝ)) = |α * (d : ℝ) - (round (α * (d : ℝ)) : ℝ)| :=
              (abs_sub_round_eq_min _).symm
            rw [hId]
            -- Since `|β * d| ≤ 1/2`, the closest integer to `a*d + β*d` is `a*d` (or equally close), so distance is `|β * d|`.
            have hge_all : ∀ m : ℤ, (d : ℝ) * |β| ≤ |α * (d : ℝ) - (m : ℝ)| := fun m => by
              rw [hrew]
              by_cases hm : m = a * (d : ℤ)
              · subst hm; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), mul_comm]
              · have h1 : (1 : ℝ) ≤ |((a * (d : ℤ) - m : ℤ) : ℝ)| := by
                  have := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hm))
                  exact_mod_cast this
                have hsp : ((a * (d : ℤ) : ℤ) : ℝ) + β * (d : ℝ) - (m : ℝ) =
                    ((a * (d : ℤ) - m : ℤ) : ℝ) + β * (d : ℝ) := by push_cast; ring
                rw [hsp]
                have htri := abs_sub_abs_le_abs_sub ((a * (d : ℤ) - m : ℤ) : ℝ) (-(β * (d : ℝ)))
                rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), mul_comm |β|] at htri
                linarith
            exact hge_all (round (α * (d : ℝ)))
          have hinv_β : 1 / |β| ≤ (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by
            have h1 := one_div_le_one_div_of_le (by positivity) hcase3a.le
            refine h1.trans_eq ?_
            rw [one_div, ← Real.rpow_neg h2N_pos.le]; congr 1; norm_num
          have hSall_bd : ‖S_all‖ ≤ (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + 1 := by
            have hd1 := hdist_d 1 le_rfl hDmid_pos
            have heq : S_all = ∑ k ∈ (Finset.Ioc 0 M).filter (fun k => k % 1 = 0 % 1), Ex (α * (k : ℝ)) := by
              dsimp only [S_all]; rw [Finset.filter_true_of_mem (fun k _ => by simp only [Nat.mod_one])]
            rw [heq]
            have hb := norm_sum_Ex_ap_le_inv 0 M 1 0 one_pos (Nat.zero_le M) α |β| (by positivity) (by simpa using hd1)
            linarith only [hb, hinv_β]
          have hSsub_bd : ∑ d ∈ midBrunSet N, ‖S_sub d‖ ≤
              (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := by
            have hpt : ∀ d ∈ midBrunSet N, ‖S_sub d‖ ≤ (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ)) + 1 := fun d hd => by
              have ⟨_, hd1, hd_le, _⟩ := hcop_D12 d hd
              have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
              have hdist := hdist_d d hd1 hd_le
              have hb := norm_sum_Ex_ap_le_inv 0 M d (r_fn d) hd1 (Nat.zero_le M) α ((d : ℝ) * |β|) (by positivity) hdist
              have hdiv : 1 / ((d : ℝ) * |β|) ≤ (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ)) := by
                rw [one_div, mul_inv, ← one_div, ← one_div]
                calc (1 / (d : ℝ)) * (1 / |β|) ≤ (1 / (d : ℝ)) * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) :=
                      mul_le_mul_of_nonneg_left hinv_β (by positivity)
                  _ = _ := by ring
              linarith
            have hsub_ioc : midBrunSet N ⊆ Finset.Ioc 0 (D_mid N) := fun d hd => by
              have := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
              exact Finset.mem_Ioc.mpr ⟨by omega, this.2⟩
            have hharm : ∑ d ∈ midBrunSet N, (1 : ℝ) / (d : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
              have h1 : ∑ d ∈ midBrunSet N, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Ioc 0 (D_mid N), (1 : ℝ) / (d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_ioc (fun _ _ _ => by positivity)
              have hD_le2N : (D_mid N : ℝ) ≤ 2 * (N : ℝ) :=
                hDmid_le.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
              exact h1.trans ((harmonic_Ioc_le (D_mid N) hDmid_pos).trans
                (add_le_add (Real.log_le_log (by exact_mod_cast hDmid_pos) hD_le2N) le_rfl))
            calc ∑ d ∈ midBrunSet N, ‖S_sub d‖
                ≤ ∑ d ∈ midBrunSet N, ((2 * (N : ℝ)) ^ (985 / 1000 : ℝ) * (1 / (d : ℝ)) + 1) := Finset.sum_le_sum hpt
              _ = (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) * (∑ d ∈ midBrunSet N, (1 : ℝ) / (d : ℝ)) + ((midBrunSet N).card : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
              _ ≤ (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := add_le_add
                    (mul_le_mul_of_nonneg_left hharm (by positivity)) hDmid_card
          have h465 := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (465 / 1000 : ℝ) ≤ 52 / 100)
          have h1le985 := Real.one_le_rpow h2N1 (by norm_num : (0 : ℝ) ≤ 985 / 1000)
          have hL12 : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by nlinarith only [hlog1]
          have h1L2 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by nlinarith only [hlog1]
          have hbase1 : 0 ≤ (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) := by positivity
          have h985_nn : 0 ≤ (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by positivity
          have h52_nn : 0 ≤ (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by positivity
          have hs1 : (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ≤
              (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by
            rw [mul_comm ((Real.log (2 * (N : ℝ)) + 1) ^ 2)]
            exact mul_le_mul_of_nonneg_left hL12 h985_nn
          have hs2 := le_mul_of_one_le_left h985_nn h1L2
          have hs3 := le_mul_of_one_le_left h52_nn h1L2
          have hs4 : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ)) := by positivity
          have hs2_nn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by positivity
          have hs3_nn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) := by positivity
          have hexp : 1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
                ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) =
              1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ))) +
              1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ)) +
              1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) := by ring
          rw [hexp]
          linarith only [hSsub_bd, hSall_bd, h465, h1le985, hs1, hs2, hs3, hs4, hs2_nn, hs3_nn]
        · -- SUBCASE 3b: `|β| ≤ (2N)^(-985/1000)` — Riemann sum error on EACH `d`, main term CANCELS IDENTICALLY!
          push Not at hcase3a
          have hpt : ∀ d ∈ midBrunSet N,
              ‖(midBrunWeight N is_upper hY5 hYP d : ℂ) * (S_sub d - ((1 / (d : ℝ) : ℝ) : ℂ) * S_all)‖ ≤
                C_mid * (20 * (2 * (N : ℝ)) ^ (15 / 1000 : ℝ)) := fun d hd => by
            have hd1 := (hcop_D12 d hd).2.1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 := norm_sum_Ex_sub_div_le 0 M d (r_fn d) hd1 (Nat.zero_le M) α a
            simp only [Nat.sub_zero] at h1
            have hβM : 2 * Real.pi * |α - (a : ℝ)| * (M : ℝ) + 2 ≤ 20 * (2 * (N : ℝ)) ^ (15 / 1000 : ℝ) := by
              rw [← hβ_eq]
              have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
              have h15 : (2 * (N : ℝ)) ^ (-985 / 1000 : ℝ) * (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (15 / 1000 : ℝ) := by
                conv_lhs => arg 2; rw [← Real.rpow_one (2 * (N : ℝ))]
                rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
              have hge1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (15 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
              calc 2 * Real.pi * |β| * (M : ℝ) + 2
                  ≤ 2 * 4 * (2 * (N : ℝ)) ^ (-985 / 1000 : ℝ) * (4 * (N : ℝ)) + 2 := by
                    have h1 : 2 * Real.pi * |β| ≤ 2 * 4 * (2 * (N : ℝ)) ^ (-985 / 1000 : ℝ) :=
                      mul_le_mul (by linarith only [hpi]) hcase3a (abs_nonneg _) (by norm_num)
                    have h2 : 2 * Real.pi * |β| * (M : ℝ) ≤ 2 * 4 * (2 * (N : ℝ)) ^ (-985 / 1000 : ℝ) * (4 * (N : ℝ)) :=
                      mul_le_mul h1 hM_le_4N (Nat.cast_nonneg _) (by positivity)
                    linarith only [h2]
                _ = 16 * ((2 * (N : ℝ)) ^ (-985 / 1000 : ℝ) * (2 * (N : ℝ))) + 2 := by ring
                _ = 16 * (2 * (N : ℝ)) ^ (15 / 1000 : ℝ) + 2 := by rw [h15]
                _ ≤ 20 * (2 * (N : ℝ)) ^ (15 / 1000 : ℝ) := by linarith
            exact mul_le_mul (hw_mid d hd) (h1.trans hβM) (norm_nonneg _) hCmid
          calc _ ≤ ∑ d ∈ midBrunSet N, C_mid * (20 * (2 * (N : ℝ)) ^ (15 / 1000 : ℝ)) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
            _ = C_mid * (((midBrunSet N).card : ℝ) * (20 * (2 * (N : ℝ)) ^ (15 / 1000 : ℝ))) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ C_mid * ((2 * (N : ℝ)) ^ (465 / 1000 : ℝ) * (20 * (2 * (N : ℝ)) ^ (15 / 1000 : ℝ))) := by
                gcongr
            _ = C_mid * (20 * (2 * (N : ℝ)) ^ (48 / 100 : ℝ)) := by
                congr 1; rw [mul_left_comm, ← Real.rpow_add h2N_pos]; congr 2; norm_num
            _ ≤ C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
                  ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) +
                    (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ hCmid
                have h48 : (2 * (N : ℝ)) ^ (48 / 100 : ℝ) ≤ (2 * (N : ℝ)) ^ (52 / 100 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
                have hL2 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := one_le_pow₀ hlog1
                have hbase_nn : 0 ≤ (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) + (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) := by positivity
                calc 20 * (2 * (N : ℝ)) ^ (48 / 100 : ℝ)
                    ≤ (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (52 / 100 : ℝ) :=
                      mul_le_mul (by linarith only [hL2]) h48 (by positivity) (by positivity)
                  _ ≤ 1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
                        ((2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) +
                          (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) :=
                      mul_le_mul_of_nonneg_left (by linarith only [hbase_nn]) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simp only [hSne, Finset.sum_empty, norm_zero]
    exact hRHS_nn

set_option maxHeartbeats 800000 in
/-- Master centered middle-prime Fourier bound on `[Y_mid N, P_two N)` against arbitrary short divisor weights
`w₁, w₂` supported on squarefree `< Y_mid`-smooth integers up to `(2N)^(45/10000)`. -/
lemma mid_centered_fourier_bound (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∃ (hY5 : 5 ≤ Y_mid N) (hYP : Y_mid N ≤ P_two N),
      ∀ (c : ℕ), c ∈ R18 →
        ∀ (D₁ D₂ : Finset ℕ) (w₁ w₂ : ℕ → ℝ) (C_w : ℝ), 0 ≤ C_w →
          (∀ d ∈ D₁, 1 ≤ d ∧ (d : ℝ) ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) ∧ Nat.Coprime d 6 ∧
            (∀ p, p ∣ d → Nat.Prime p → p < Y_mid N) ∧ |w₁ d| ≤ C_w) →
          (∀ d ∈ D₂, 1 ≤ d ∧ (d : ℝ) ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) ∧ Nat.Coprime d 6 ∧
            (∀ p, p ∣ d → Nat.Prime p → p < Y_mid N) ∧ |w₂ d| ≤ C_w) →
          ∀ (is_upper shift_flag : Bool) (θ : ℝ),
            ‖realFourier (winI N) (fun p =>
              if p ∈ hiI N ∧ p ≡ c [MOD 18] then
                (∑ d₁ ∈ D₁, if d₁ ∣ p then w₁ d₁ else 0) *
                (∑ d₂ ∈ D₂, if d₂ ∣ p + 2 then w₂ d₂ else 0) *
                (midBrunVal N is_upper hY5 hYP (if shift_flag then p + 2 else p) -
                  midBrunMean N is_upper hY5 hYP)
              else 0) θ‖ ≤
            C_w ^ 2 * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := by
  let C_mid_const : ℝ := 2 * (bpS_K0 : ℝ) + 14
  filter_upwards [midBrunVal_eq_sum exps, midBrunMean_bounds_ev, bp_mid_prod_le_Dmid,
      hiI_subset_winI, hiI_bounds_ev, Y_mid_eventually,
      rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 45 / 1000),
      rpow_ev_ge_2c (1000 : ℝ) (by norm_num : (0 : ℝ) < 1 / 100),
      log_le_rpow_ev (10000 * (C_mid_const + 1)) 5 (2 / 1000000 : ℝ) (by norm_num),
      rpow_ev_ge_2c (10 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000000),
      eventually_ge_atTop 1000] with
      N hval hmean ⟨hY5, hYP, _, hcard_mid⟩ hsub_hi ⟨hNcut3, hNcut_le, _⟩ hYm hQgap hQ1000 hlog5 h10 hN1000
  obtain ⟨hY5', hYP', hval_eq⟩ := hval
  obtain ⟨hY5'', hYP'', hmean_bd⟩ := hmean
  refine ⟨hY5, hYP, fun c hc D₁ D₂ w₁ w₂ C_w hCw hD1 hD2 is_upper shift_flag θ => ?_⟩
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  -- Bound `C_mid := C_mid_const * (Real.log (2 * N) + 1)` for `|midBrunWeight|` and `|midBrunMean|`.
  let C_mid : ℝ := C_mid_const * (Real.log (2 * (N : ℝ)) + 1)
  have hCmid_nn : 0 ≤ C_mid := by dsimp [C_mid, C_mid_const]; positivity
  have hw_mid : ∀ d ∈ midBrunSet N, |midBrunWeight N is_upper hY5 hYP d| ≤ C_mid := fun d _ => by
    let bp := bp_mid N hY5 hYP
    unfold midBrunWeight
    cases is_upper
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := abs_brunLowerWeights_le bp.P (fun j p hp => (bp.hprime j p hp).1) bp.hdisj bp.r d
      dsimp [C_mid, C_mid_const]
      nlinarith [hcard_mid, hlog1]
    · simp only [↓reduceIte]
      have h1 := abs_brunWeights_le_one bp.P (fun j p hp => (bp.hprime j p hp).1) bp.hdisj (fun j => 2 * bp.r j) d
      dsimp [C_mid, C_mid_const]
      nlinarith [hlog1]
  have hmean_le : |midBrunMean N is_upper hY5 hYP| ≤ C_mid := by
    have hV_le1 : ∏ p ∈ (Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
      simpa using prod_le_prod_nn ((Finset.Ico (Y_mid N) (P_two N)).filter Nat.Prime)
        (fun p => 1 - (1 : ℝ) / (p : ℝ)) (fun _ => 1)
        (fun p hp => by
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hY5.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
          rw [sub_nonneg, div_le_one (by linarith)]; linarith)
        (fun p _ => by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) by positivity])
    cases is_upper
    · have hlow := hmean_bd.2.2.1
      have hhi := hmean_bd.2.2.2.1
      have hV_nn := hmean_bd.2.2.2.2
      exact (abs_le.mpr ⟨by linarith [hlow, hV_nn], by
        have := hhi.trans hmean_bd.2.1
        dsimp [C_mid, C_mid_const]; nlinarith [hV_le1, hlog1]⟩)
    · have h1 := hmean_bd.1
      have h2 := hmean_bd.2.1
      have hV_nn := hmean_bd.2.2.2.2
      rw [abs_of_nonneg (hV_nn.trans h1)]
      dsimp [C_mid, C_mid_const]; nlinarith [hV_le1, hlog1]
  -- Swap `realFourier (winI N)` to `hiI N`, expand `d₁ ∈ D₁, d₂ ∈ D₂`, and apply `mid_centered_single_d12_bound`!
  have hrf_eq :
      realFourier (winI N) (fun p =>
        if p ∈ hiI N ∧ p ≡ c [MOD 18] then
          (∑ d₁ ∈ D₁, if d₁ ∣ p then w₁ d₁ else 0) *
          (∑ d₂ ∈ D₂, if d₂ ∣ p + 2 then w₂ d₂ else 0) *
          (midBrunVal N is_upper hY5 hYP (if shift_flag then p + 2 else p) -
            midBrunMean N is_upper hY5 hYP)
        else 0) θ =
      ∑ d₁ ∈ D₁, (w₁ d₁ : ℂ) * ∑ d₂ ∈ D₂, (w₂ d₂ : ℂ) *
        ∑ p ∈ (hiI N).filter (fun p => p ≡ c [MOD 18] ∧ d₁ ∣ p ∧ d₂ ∣ p + 2),
          ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then p + 2 else p) then
              midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) *
            Ex (θ * (p : ℝ)) := by
    unfold realFourier
    rw [← Finset.sum_subset hsub_hi (fun p _ hnot => by simp [hnot])]
    have hpt : ∀ p ∈ hiI N,
        ((if p ∈ hiI N ∧ p ≡ c [MOD 18] then
            (∑ d₁ ∈ D₁, if d₁ ∣ p then w₁ d₁ else 0) *
            (∑ d₂ ∈ D₂, if d₂ ∣ p + 2 then w₂ d₂ else 0) *
            (midBrunVal N is_upper hY5 hYP (if shift_flag then p + 2 else p) -
              midBrunMean N is_upper hY5 hYP)
          else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ)) =
        ∑ d₁ ∈ D₁, (w₁ d₁ : ℂ) * ∑ d₂ ∈ D₂, (w₂ d₂ : ℂ) *
          if p ≡ c [MOD 18] ∧ d₁ ∣ p ∧ d₂ ∣ p + 2 then
            ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then p + 2 else p) then
                midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) *
              Ex (θ * (p : ℝ))
          else 0 := fun p hp => by
      have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp).1; omega
      have hsh_pos : 0 < (if shift_flag then p + 2 else p) := by split_ifs <;> omega
      by_cases hpc : p ≡ c [MOD 18]
      · simp only [hp, hpc, and_self, ↓reduceIte]
        rw [hval_eq is_upper hsh_pos]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_sum]
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h1 : d₁ ∣ p <;> by_cases h2 : d₂ ∣ p + 2 <;> simp [hpc, h1, h2] <;> ring
      · simp only [hp, hpc, and_false, ↓reduceIte, Complex.ofReal_zero, zero_mul]
        symm
        exact Finset.sum_eq_zero fun d₁ _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d₂ _ =>
          mul_eq_zero_of_right _ (by simp [hpc]))
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_filter]
  rw [hrf_eq]
  have hY_lb : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := Nat.le_ceil _
    linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) by positivity]
  have hDmid_le : (D_mid N : ℝ) ≤ (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hQ_gap : 16 * (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (51 / 100 : ℝ) := by
    calc 16 * (2 * (N : ℝ)) ^ (465 / 1000 : ℝ)
        ≤ (2 * (N : ℝ)) ^ (45 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (465 / 1000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (51 / 100 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hD_card_le : ∀ D : Finset ℕ,
      (∀ d ∈ D, 1 ≤ d ∧ (d : ℝ) ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ)) →
      (D.card : ℝ) ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) ∧
        ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := fun D hD => by
    let M_d := Nat.floor ((2 * (N : ℝ)) ^ (45 / 10000 : ℝ))
    have hMd_pos : 1 ≤ M_d := Nat.floor_pos.mpr (Real.one_le_rpow h2N1 (by norm_num))
    have hsub : D ⊆ Finset.Ioc 0 M_d := fun d hd =>
      Finset.mem_Ioc.mpr ⟨(hD d hd).1, Nat.le_floor (hD d hd).2⟩
    refine ⟨?_, ?_⟩
    · have hc : D.card ≤ M_d := (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])
      exact (by exact_mod_cast hc : (D.card : ℝ) ≤ (M_d : ℝ)).trans (Nat.floor_le (by positivity))
    · have h1 : ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Ioc 0 M_d, (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hMd_le2N : (M_d : ℝ) ≤ 2 * (N : ℝ) :=
        (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
      exact h1.trans ((harmonic_Ioc_le M_d hMd_pos).trans
        (add_le_add (Real.log_le_log (by exact_mod_cast hMd_pos) hMd_le2N) le_rfl))
  have hD1_bd := hD_card_le D₁ (fun d hd => ⟨(hD1 d hd).1, (hD1 d hd).2.1⟩)
  have hD2_bd := hD_card_le D₂ (fun d hd => ⟨(hD2 d hd).1, (hD2 d hd).2.1⟩)
  -- Apply `mid_centered_single_d12_bound` to every `(d₁, d₂) ∈ D₁ × D₂` and sum!
  have hsum_bd :
      ‖∑ d₁ ∈ D₁, (w₁ d₁ : ℂ) * ∑ d₂ ∈ D₂, (w₂ d₂ : ℂ) *
        ∑ p ∈ (hiI N).filter (fun p => p ≡ c [MOD 18] ∧ d₁ ∣ p ∧ d₂ ∣ p + 2),
          ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then p + 2 else p) then
              midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) *
            Ex (θ * (p : ℝ))‖ ≤
      C_w ^ 2 * (C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ((2 * (N : ℝ)) / (Y_mid N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
          (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) * ((2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))))) := by
    have hpt : ∀ d₁ ∈ D₁, ∀ d₂ ∈ D₂,
        ‖(w₁ d₁ : ℂ) * ((w₂ d₂ : ℂ) *
          ∑ p ∈ (hiI N).filter (fun p => p ≡ c [MOD 18] ∧ d₁ ∣ p ∧ d₂ ∣ p + 2),
            ((∑ d ∈ midBrunSet N, if d ∣ (if shift_flag then p + 2 else p) then
                midBrunWeight N is_upper hY5 hYP d else 0) - midBrunMean N is_upper hY5 hYP : ℂ) *
              Ex (θ * (p : ℝ)))‖ ≤
        C_w ^ 2 * (C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          ((2 * (N : ℝ)) / (Y_mid N : ℝ) * ((1 / (d₁ : ℝ)) * (1 / (d₂ : ℝ))) +
            ((2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))))) := fun d₁ hd₁ d₂ hd₂ => by
      have h1 := hD1 d₁ hd₁
      have h2 := hD2 d₂ hd₂
      have hd12_le : ((d₁ * d₂ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) := by
        rw [Nat.cast_mul]
        calc (d₁ : ℝ) * (d₂ : ℝ) ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) :=
              mul_le_mul h1.2.1 h2.2.1 (Nat.cast_nonneg _) (by positivity)
          _ = (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      have hsb := mid_centered_single_d12_bound N hN1000 hY5 hYP hY_lb hDmid_le hNcut_le hQ_gap hQ1000
        c d₁ d₂ hc h1.1 h2.1 h1.2.2.1 h2.2.2.1 h1.2.2.2.1 h2.2.2.2.1 hd12_le is_upper shift_flag
        C_mid hCmid_nn hw_mid hmean_le θ
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hrew : (2 * (N : ℝ)) / ((d₁ * d₂ : ℕ) : ℝ) / (Y_mid N : ℝ) =
          (2 * (N : ℝ)) / (Y_mid N : ℝ) * ((1 / (d₁ : ℝ)) * (1 / (d₂ : ℝ))) := by
        rw [Nat.cast_mul]; ring
      rw [hrew] at hsb
      calc |w₁ d₁| * (|w₂ d₂| * _) ≤ C_w * (C_w * _) :=
            mul_le_mul h1.2.2.2.2 (mul_le_mul h2.2.2.2.2 hsb (norm_nonneg _) hCw) (by positivity) hCw
        _ = C_w ^ 2 * _ := by ring
    calc _ ≤ ∑ d₁ ∈ D₁, ∑ d₂ ∈ D₂,
              C_w ^ 2 * (C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
                ((2 * (N : ℝ)) / (Y_mid N : ℝ) * ((1 / (d₁ : ℝ)) * (1 / (d₂ : ℝ))) +
                  ((2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))))) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₁ hd₁ => ?_)
          rw [Finset.mul_sum]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => hpt d₁ hd₁ d₂ hd₂)
      _ = C_w ^ 2 * (C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
            ((2 * (N : ℝ)) / (Y_mid N : ℝ) * ((∑ d₁ ∈ D₁, (1 : ℝ) / (d₁ : ℝ)) * (∑ d₂ ∈ D₂, (1 : ℝ) / (d₂ : ℝ))) +
              ((D₁.card : ℝ) * (D₂.card : ℝ)) * ((2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))))) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_mul_sum]
          ring
      _ ≤ _ := by
          have hcard_mul : (D₁.card : ℝ) * (D₂.card : ℝ) ≤ (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) := by
            calc _ ≤ (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (45 / 10000 : ℝ) :=
                  mul_le_mul hD1_bd.1 hD2_bd.1 (Nat.cast_nonneg _) (by positivity)
              _ = (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
          have hharm_mul : (∑ d₁ ∈ D₁, (1 : ℝ) / (d₁ : ℝ)) * (∑ d₂ ∈ D₂, (1 : ℝ) / (d₂ : ℝ)) ≤
              (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
            rw [sq]; exact mul_le_mul hD1_bd.2 hD2_bd.2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          gcongr
  -- Finish the exponent algebra: total `≤ C_w^2 * (2N)^(1 - 52/1000000)`!
  refine hsum_bd.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C_w))
  have hterm1 : (2 * (N : ℝ)) / (Y_mid N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
      2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
    have hdiv : (2 * (N : ℝ)) / (Y_mid N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Y_mid N : ℝ))]
      calc 2 * (N : ℝ) = (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by
            rw [← Real.rpow_add h2N_pos, show (1 - 55 / 1000000 : ℝ) + 55 / 1000000 = 1 by norm_num, Real.rpow_one]
        _ = (2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) * ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) := by ring
        _ ≤ (2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) * (Y_mid N : ℝ) := by gcongr
    calc _ ≤ (2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by gcongr
      _ = _ := by ring
  have hterm2 : (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) * ((2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ)) ≤
      2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
    have h52 := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (52 / 100 : ℝ) ≤ 985 / 1000)
    have h994 : (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ) ≤
        (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
      rw [← Real.rpow_add h2N_pos]
      exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hL2 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := one_le_pow₀ hlog1
    calc _ ≤ (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ)) := by gcongr; linarith
      _ = 2 * ((2 * (N : ℝ)) ^ (90 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (985 / 1000 : ℝ)) := by ring
      _ ≤ 2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by gcongr
      _ ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
          calc 2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)
              = (2 * 1) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by ring
            _ ≤ (2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) (by positivity)
  calc C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ((2 * (N : ℝ)) / (Y_mid N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
          (2 * (N : ℝ)) ^ (90 / 10000 : ℝ) * ((2 * (N : ℝ)) ^ (985 / 1000 : ℝ) + (2 * (N : ℝ)) ^ (52 / 100 : ℝ))))
      ≤ C_mid * (1000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          (4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ))) := by
        gcongr; linarith [hterm1, hterm2]
    _ = (4000 * C_mid_const * (Real.log (2 * (N : ℝ)) + 1) ^ 5) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
        dsimp [C_mid]; ring
    _ ≤ (10000 * (C_mid_const + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 5) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
        have : 0 ≤ C_mid_const := by dsimp [C_mid_const]; positivity
        gcongr <;> linarith
    _ ≤ (2 * (N : ℝ)) ^ (2 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by gcongr
    _ = (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
    _ ≤ (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)

end Final2Part2MidBrun

/-! ## Part 3: Linear-Threshold Bessel-Markov Exceptional Set Lemma -/

section Final2Part3Markov

/-- Linear-threshold Bessel-Markov lemma:
if `‖realFourier (winI N) f θ‖ ≤ (2N)^(1 - 51/10^6)` uniformly in `θ`, and `0 ≤ h b ≤ K * pairModel N c₂ b`,
then for ANY fixed `ε > 0`, the set of `m ∈ Ioc N (2N)` with `|boxConv N f h m| ≥ ε * (K + 1) * N`
has cardinality `≤ (1 / 16) * N^(1 - 1/10000)` for all large `N`. -/
lemma markov_bessel_card_linear (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (c₂ : ℕ) {K : ℝ}, 0 ≤ K →
      ∀ (f h : ℕ → ℝ),
        (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
        (∀ θ : ℝ, ‖realFourier (winI N) f θ‖ ≤ (2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ)) →
        (((Finset.Ioc N (2 * N)).filter (fun m => ε * (K + 1) * (N : ℝ) ≤ |boxConv N f h m|)).card : ℝ) ≤
          (1 / 16 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
  let C_m : ℝ := 16 * 18 * 8 / (ε ^ 2)
  filter_upwards [modelNorm5_tight_eventually,
      rpow_ev_ge_2c C_m (by norm_num : (0 : ℝ) < 1 / 1000000),
      eventually_ge_atTop 100] with N ⟨_, _, hmodZ_t, _⟩ hCm hN100 c₂ K hK f h hh hf
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let t : ℝ := ε * (K + 1) * (N : ℝ)
  have ht_pos : 0 < t := by positivity
  let E := (Finset.Ioc N (2 * N)).filter (fun m => t ≤ |boxConv N f h m|)
  have hE_sub : E ⊆ Finset.Ioc N (2 * N) := Finset.filter_subset _ _
  -- Step 1: L² bound on `h` over `winI N`: `∑ b ∈ winI N, (h b)^2 ≤ 18 * (K + 1)^2 * N * (2N)^(8/10^7)`.
  have hL2_h : ∑ b ∈ winI N, (h b) ^ 2 ≤ 18 * (K + 1) ^ 2 * (N : ℝ) * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) := by
    have hpt : ∀ b ∈ winI N, (h b) ^ 2 ≤ 9 * (K + 1) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) := fun b hb => by
      have hhb := hh b hb
      have hp_le : pairModel N c₂ b ≤ 3 * (modelNorm5 (Z_cram N)) ^ 2 := by
        unfold pairModel; split_ifs
        · have h1 := (cramer5_bounds (Z_cram N) b).2
          have h2 := (cramer5_bounds (Z_cram N) (b + 2)).2
          nlinarith [(cramer5_bounds (Z_cram N) b).1, (cramer5_bounds (Z_cram N) (b + 2)).1]
        · positivity
      have hhb2 : h b ≤ 3 * (K + 1) * (modelNorm5 (Z_cram N)) ^ 2 := by
        calc h b ≤ K * pairModel N c₂ b := hhb.2
          _ ≤ (K + 1) * (3 * (modelNorm5 (Z_cram N)) ^ 2) :=
              mul_le_mul (by linarith) hp_le (by unfold pairModel; split_ifs; exact mul_nonneg (mul_nonneg (by norm_num) (cramer5_bounds _ _).1) (cramer5_bounds _ _).1; exact le_rfl) (by positivity)
          _ = 3 * (K + 1) * (modelNorm5 (Z_cram N)) ^ 2 := by ring
      have hmod4 : (modelNorm5 (Z_cram N)) ^ 4 ≤ (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) := by
        have h1 := pow_le_pow_left₀ (modelNorm5_pos _).le hmodZ_t 4
        rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le] at h1
        exact h1.trans_eq (by congr 1; norm_num)
      calc (h b) ^ 2 ≤ (3 * (K + 1) * (modelNorm5 (Z_cram N)) ^ 2) ^ 2 := pow_le_pow_left₀ hhb.1 hhb2 2
        _ = 9 * (K + 1) ^ 2 * (modelNorm5 (Z_cram N)) ^ 4 := by ring
        _ ≤ 9 * (K + 1) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) := by gcongr
    have hcard : ((winI N).card : ℝ) ≤ 2 * (N : ℝ) := by
      dsimp [winI]; rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le (2 * N) (winLo N)
    calc ∑ b ∈ winI N, (h b) ^ 2 ≤ ∑ _b ∈ winI N, (9 * (K + 1) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = ((winI N).card : ℝ) * (9 * (K + 1) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ)) * (9 * (K + 1) ^ 2 * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) := by gcongr
      _ = 18 * (K + 1) ^ 2 * (N : ℝ) * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ) := by ring
  -- Step 2: Markov + Bessel!
  have hmarkov : (E.card : ℝ) * t ^ 2 ≤ ∑ m ∈ E, (boxConv N f h m) ^ 2 := by
    calc (E.card : ℝ) * t ^ 2 = ∑ _m ∈ E, t ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ E, (boxConv N f h m) ^ 2 := Finset.sum_le_sum fun m hm => by
          have h1 : t ≤ |boxConv N f h m| := (Finset.mem_filter.mp hm).2
          simpa [sq_abs] using pow_le_pow_left₀ ht_pos.le h1 2
  have hbessel := bessel_boxConv E hE_sub f h (by positivity) hf
  have hB2 : ((2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ)) ^ 2 = (2 * (N : ℝ)) ^ (2 - 102 / 1000000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
  have hcomb : (E.card : ℝ) * t ^ 2 ≤
      18 * (K + 1) ^ 2 * (N : ℝ) * (2 * (N : ℝ)) ^ (2 - 1012 / 10000000 : ℝ) := by
    calc (E.card : ℝ) * t ^ 2 ≤ ∑ m ∈ E, (boxConv N f h m) ^ 2 := hmarkov
      _ ≤ ((2 * (N : ℝ)) ^ (1 - 51 / 1000000 : ℝ)) ^ 2 * ∑ b ∈ winI N, (h b) ^ 2 := hbessel
      _ ≤ (2 * (N : ℝ)) ^ (2 - 102 / 1000000 : ℝ) * (18 * (K + 1) ^ 2 * (N : ℝ) * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) := by
          rw [hB2]; exact mul_le_mul_of_nonneg_left hL2_h (by positivity)
      _ = 18 * (K + 1) ^ 2 * (N : ℝ) * ((2 * (N : ℝ)) ^ (2 - 102 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (8 / 10000000 : ℝ)) := by ring
      _ = 18 * (K + 1) ^ 2 * (N : ℝ) * (2 * (N : ℝ)) ^ (2 - 1012 / 10000000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
  -- Step 3: Divide by `t^2 = ε^2 * (K + 1)^2 * N^2`.
  have h2pow : (2 : ℝ) ^ (2 - 1012 / 10000000 : ℝ) ≤ 8 := by
    have h1 : (2 : ℝ) ^ (2 - 1012 / 10000000 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact h1.trans_eq (by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num)
  have hsplit_2N : (2 * (N : ℝ)) ^ (2 - 1012 / 10000000 : ℝ) ≤ 8 * (N : ℝ) ^ (2 - 1012 / 10000000 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hN_pos.le]; gcongr
  have hCmN : C_m ≤ (N : ℝ) ^ (12 / 10000000 : ℝ) := by
    have h1 : C_m ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := hCm
    have h2 : (2 : ℝ) ^ (1 / 1000000 : ℝ) ≤ (N : ℝ) ^ (2 / 10000000 : ℝ) := by
      have hN100r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      have h2le : (2 : ℝ) ^ (5 : ℝ) ≤ (N : ℝ) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num; linarith
      have hp := Real.rpow_le_rpow (by positivity) h2le (by norm_num : (0 : ℝ) ≤ 2 / 10000000)
      rw [← Real.rpow_mul (by norm_num)] at hp
      simpa [show (5 : ℝ) * (2 / 10000000 : ℝ) = 1 / 1000000 by norm_num] using hp
    calc C_m ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := h1
      _ = (2 : ℝ) ^ (1 / 1000000 : ℝ) * (N : ℝ) ^ (1 / 1000000 : ℝ) := Real.mul_rpow (by norm_num) hN_pos.le
      _ ≤ (N : ℝ) ^ (2 / 10000000 : ℝ) * (N : ℝ) ^ (1 / 1000000 : ℝ) := by gcongr
      _ = (N : ℝ) ^ (12 / 10000000 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hdiv : (E.card : ℝ) ≤ (18 * 8 / ε ^ 2) * (N : ℝ) ^ (1 - 1012 / 10000000 : ℝ) := by
    rw [← le_div_iff₀ (pow_pos ht_pos 2)] at hcomb
    refine hcomb.trans ?_
    have hnum_le : 18 * (K + 1) ^ 2 * (N : ℝ) * (2 * (N : ℝ)) ^ (2 - 1012 / 10000000 : ℝ) ≤
        18 * 8 * (K + 1) ^ 2 * (N : ℝ) * (N : ℝ) ^ (2 - 1012 / 10000000 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsplit_2N (by positivity : 0 ≤ 18 * (K + 1) ^ 2 * (N : ℝ))
      linarith
    refine (div_le_div_of_nonneg_right hnum_le (pow_pos ht_pos 2).le).trans_eq ?_
    dsimp [t]
    have hK1_ne : K + 1 ≠ 0 := by linarith
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    have hN_pow : (N : ℝ) ^ (2 - 1012 / 10000000 : ℝ) = (N : ℝ) * (N : ℝ) ^ (1 - 1012 / 10000000 : ℝ) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    rw [hN_pow]; field_simp [hK1_ne, hN_ne, hε_ne]
  calc (E.card : ℝ) ≤ (18 * 8 / ε ^ 2) * (N : ℝ) ^ (1 - 1012 / 10000000 : ℝ) := hdiv
    _ = (1 / 16 : ℝ) * (C_m * (N : ℝ) ^ (1 - 1012 / 10000000 : ℝ)) := by dsimp [C_m]; ring
    _ ≤ (1 / 16 : ℝ) * ((N : ℝ) ^ (12 / 10000000 : ℝ) * (N : ℝ) ^ (1 - 1012 / 10000000 : ℝ)) := by gcongr
    _ = (1 / 16 : ℝ) * (N : ℝ) ^ (1 - 1 / 10000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 2; norm_num

end Final2Part3Markov

end CompactCramer
