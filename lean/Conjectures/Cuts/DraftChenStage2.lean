import Conjectures.Cuts.DraftChenStep4

noncomputable section

namespace CompactCramer

open scoped Classical BigOperators ArithmeticFunction
open Finset Filter

section Stage2

open Conjectures.Goldbach.AnalyticLargeSieve_aux

lemma abel_real_Ioc_bound (L U : ℕ) (hLU : L ≤ U) (g : ℕ → ℝ) (h : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hh : ∀ k ∈ Finset.Ioc L U, ‖∑ p ∈ Finset.Ioc L k, h p‖ ≤ B) :
    ‖∑ p ∈ Finset.Ioc L U, (g p : ℂ) * h p‖ ≤
      (|g U| + ∑ k ∈ Finset.Ico L U, |g (k + 1) - g k|) * B := by
  let S : ℕ → ℂ := fun k => ∑ p ∈ Finset.Ioc L k, h p
  have hid : ∀ m : ℕ, L ≤ m →
      ∑ p ∈ Finset.Ioc L m, (g p : ℂ) * h p =
        (g m : ℂ) * S m - ∑ k ∈ Finset.Ico L m, ((g (k + 1) - g k : ℝ) : ℂ) * S k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp [S, Ioc_self_empty]
    | succ k hk ih =>
      rw [Ioc_succ_eq_insert L k hk, Finset.sum_insert (by simp), ih, Finset.sum_Ico_succ_top hk]
      have hd : h (k + 1) = S (k + 1) - S k := by
        dsimp only [S]
        rw [Ioc_succ_eq_insert L k hk, Finset.sum_insert (by simp), add_sub_cancel_right]
      rw [hd]; push_cast; ring
  rw [hid U hLU]
  have hS_U : ‖S U‖ ≤ B := by
    by_cases hlt : L < U
    · exact hh U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)
    · have : U = L := by omega
      subst this; simpa [S, Ioc_self_empty] using hB
  have h1 : ‖(g U : ℂ) * S U‖ ≤ |g U| * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hS_U (abs_nonneg _)
  have h2 : ‖∑ k ∈ Finset.Ico L U, ((g (k + 1) - g k : ℝ) : ℂ) * S k‖ ≤
      (∑ k ∈ Finset.Ico L U, |g (k + 1) - g k|) * B := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    have hSk : ‖S k‖ ≤ B := by
      by_cases hLk : L < k
      · exact hh k (Finset.mem_Ioc.mpr ⟨hLk, hk'.2.le⟩)
      · have : k = L := by omega
        subst this; simpa [S, Ioc_self_empty] using hB
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hSk (abs_nonneg _)
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma abel_real_Ioc_sum_bound (L U : ℕ) (hLU : L ≤ U) (g h : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hh : ∀ k ∈ Finset.Ioc L U, |∑ p ∈ Finset.Ioc L k, h p| ≤ B) :
    |∑ p ∈ Finset.Ioc L U, g p * h p| ≤
      (|g U| + ∑ k ∈ Finset.Ico L U, |g (k + 1) - g k|) * B := by
  have h1 := abel_real_Ioc_bound L U hLU g (fun p => (h p : ℂ)) B hB (fun k hk => by
    have : ∑ p ∈ Finset.Ioc L k, (h p : ℂ) = ((∑ p ∈ Finset.Ioc L k, h p : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hh k hk)
  have heq : ∑ p ∈ Finset.Ioc L U, (g p : ℂ) * (h p : ℂ) =
      ((∑ p ∈ Finset.Ioc L U, g p * h p : ℝ) : ℂ) := by push_cast; rfl
  rwa [heq, Complex.norm_real, Real.norm_eq_abs] at h1

private lemma prime_coprime6_ge_five {p : ℕ} (hp : Nat.Prime p) (hc : Nat.Coprime p 6) : 5 ≤ p := by
  have hp2 : p ≠ 2 := fun h => by
    subst h; exact absurd (Nat.dvd_gcd (dvd_refl 2) (by decide : 2 ∣ 6)) (by rw [hc]; decide)
  have hp3 : p ≠ 3 := fun h => by
    subst h; exact absurd (Nat.dvd_gcd (dvd_refl 3) (by decide : 3 ∣ 6)) (by rw [hc]; decide)
  have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
  have := hp.two_le; omega

private lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have hid := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter_nn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    exact hun.trans (add_le_add le_rfl ih)

private lemma sum_Ico_sub_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

lemma tv_zero_then_antitone (L U : ℕ) (hLU : L ≤ U) (f : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ k ∈ Finset.Icc L U, 0 ≤ f k ∧ f k ≤ M)
    (hanti : ∀ k₁ k₂, L ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ U → 0 < f k₁ → 0 < f k₂ ∧ f k₂ ≤ f k₁) :
    |f U| + ∑ k ∈ Finset.Ico L U, |f (k + 1) - f k| ≤ 2 * M := by
  let g : ℕ → ℝ := fun k => max 0 (f (k + 1) - f k)
  have hstep : ∀ k ∈ Finset.Ico L U, |f (k + 1) - f k| = (f k - f (k + 1)) + 2 * g k := by
    intro k _
    dsimp [g]
    rcases le_total (f k) (f (k + 1)) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
  have hU_nn : 0 ≤ f U := (hf U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)).1
  have hL_le : f L ≤ M := (hf L (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩)).2
  rw [abs_of_nonneg hU_nn, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Ico_sub_telescope f hLU]
  have hU_eq : f U + (f L - f U + 2 * ∑ k ∈ Finset.Ico L U, g k) =
      f L + 2 * ∑ k ∈ Finset.Ico L U, g k := by ring
  rw [hU_eq]
  have hg_nn : ∀ k, 0 ≤ g k := fun k => le_max_left 0 _
  by_cases hL0 : f L = 0
  · have hpair : ∀ k₁ ∈ Finset.Ico L U, ∀ k₂ ∈ Finset.Ico L U, k₁ < k₂ → g k₁ = 0 ∨ g k₂ = 0 := by
      intro k₁ hk₁ k₂ hk₂ hlt
      by_cases hg1 : g k₁ = 0
      · exact Or.inl hg1
      · refine Or.inr ?_
        have hk1' := Finset.mem_Ico.mp hk₁
        have hk2' := Finset.mem_Ico.mp hk₂
        have hfk1_nn : 0 ≤ f k₁ := (hf k₁ (Finset.mem_Icc.mpr ⟨hk1'.1, hk1'.2.le⟩)).1
        have hpos1 : 0 < f (k₁ + 1) := by
          have hg1_pos : 0 < g k₁ := lt_of_le_of_ne (hg_nn k₁) (Ne.symm hg1)
          have hsub_pos : 0 < f (k₁ + 1) - f k₁ := by
            by_contra hc
            dsimp [g] at hg1_pos
            rw [max_eq_left (not_lt.mp hc)] at hg1_pos
            exact lt_irrefl _ hg1_pos
          linarith
        have hfk2 := hanti (k₁ + 1) k₂ (by omega) (by omega) hk2'.2.le hpos1
        have hfk2p := hanti k₂ (k₂ + 1) hk2'.1 (by omega) hk2'.2 hfk2.1
        dsimp [g]
        exact max_eq_left (sub_nonpos.mpr hfk2p.2)
    have hsum_le : ∑ k ∈ Finset.Ico L U, g k ≤ M := by
      by_cases hex : ∃ k ∈ Finset.Ico L U, 0 < g k
      · obtain ⟨k₀, hk₀, hgk0⟩ := hex
        have hother : ∀ k ∈ Finset.Ico L U, k ≠ k₀ → g k = 0 := by
          intro k hk hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (hpair k hk k₀ hk₀ hlt).resolve_right hgk0.ne'
          · exact (hpair k₀ hk₀ k hk hgt).resolve_left hgk0.ne'
        rw [Finset.sum_eq_single k₀ (fun k hk hne => hother k hk hne) (fun h => absurd hk₀ h)]
        have hk0' := Finset.mem_Ico.mp hk₀
        have hfk0_nn : 0 ≤ f k₀ := (hf k₀ (Finset.mem_Icc.mpr ⟨hk0'.1, hk0'.2.le⟩)).1
        have hfk1_le : f (k₀ + 1) ≤ M := (hf (k₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, hk0'.2⟩)).2
        dsimp [g]
        exact max_le hM (by linarith)
      · push Not at hex
        have hzero : ∀ k ∈ Finset.Ico L U, g k = 0 := fun k hk => le_antisymm (hex k hk) (hg_nn k)
        rw [Finset.sum_eq_zero hzero]; exact hM
    linarith [hL0, hsum_le]
  · have hL_pos : 0 < f L := lt_of_le_of_ne (hf L (Finset.mem_Icc.mpr ⟨le_rfl, hLU⟩)).1 (Ne.symm hL0)
    have hzero : ∀ k ∈ Finset.Ico L U, g k = 0 := by
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have hfk := hanti L k le_rfl hk'.1 hk'.2.le hL_pos
      have hfkp := hanti k (k + 1) hk'.1 (by omega) hk'.2 hfk.1
      dsimp [g]
      exact max_eq_left (sub_nonpos.mpr hfkp.2)
    rw [Finset.sum_eq_zero hzero]
    linarith

noncomputable def P_two (N : ℕ) : ℕ :=
  max 5 (Nat.ceil ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) + 1)

private noncomputable def H_bp (N : ℕ) : ℕ :=
  Nat.floor ((2 * (N : ℝ)) ^ (993 / 1000 : ℝ))

private noncomputable def H_blk (N : ℕ) : ℕ :=
  Nat.floor ((2 * (N : ℝ)) ^ (989 / 1000 : ℝ))

lemma P_two_bounds_ev :
    ∀ᶠ N : ℕ in atTop,
      5 ≤ P_two N ∧ 16 ≤ P_two N ∧ P_two N ≤ z_chen N ∧ ChenBridge.Q_arc N < P_two N ∧
      max 5 (Y_mid N) < P_two N ∧ P_two N ≤ N_cut N ∧
      Real.exp 1 ≤ ((P_two N - 1 : ℕ) : ℝ) ∧
      (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ ((P_two N - 1 : ℕ) : ℝ) ∧
      (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ∧
      16 * ((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ) / 2 := by
  have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 16 / 1000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1000
  have hgap := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
  filter_upwards [h1, hgap, Y_mid_ge_five_and_le_z, hiI_bounds_ev,
      log_le_rpow_ev 10 10 (1 / 1000 : ℝ) (by norm_num), eventually_ge_atTop 100] with
      N h1000 hgapN ⟨hY5, _, _⟩ ⟨_, hNcut2N, _⟩ hlog_rp hN100
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hNle : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hr1000 : (1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) :=
    h1000.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hNle (by norm_num))
  have hr100 : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
    hgapN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hNle (by norm_num))
  have hP5 : 5 ≤ P_two N := le_max_left _ _
  have hP_eq : P_two N = Nat.ceil ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) + 1 := by
    rw [P_two, max_eq_right]
    have hlt : (4 : ℝ) ≤ (Nat.ceil ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) : ℝ) :=
      by linarith [Nat.le_ceil ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ))]
    have : 4 ≤ Nat.ceil ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) := by exact_mod_cast hlt
    omega
  have hPm1 : ((P_two N - 1 : ℕ) : ℝ) = (Nat.ceil ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) : ℝ) := by
    rw [hP_eq]; simp
  have hlow : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ ((P_two N - 1 : ℕ) : ℝ) := by
    rw [hPm1]; exact Nat.le_ceil _
  have hhi : (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := by
    rw [hP_eq, Nat.cast_add, Nat.cast_one]
    have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) (16 / 1000 : ℝ))
    linarith
  have hP16 : 16 ≤ P_two N := by
    have : (16 : ℝ) ≤ (P_two N : ℝ) := by
      have : ((P_two N - 1 : ℕ) : ℝ) + 1 = (P_two N : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp
      linarith
    exact_mod_cast this
  have hexp1 : Real.exp 1 ≤ ((P_two N - 1 : ℕ) : ℝ) := by
    have : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    linarith
  have hPz : P_two N ≤ z_chen N := by
    have hz : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := by rw [z_chen]; exact Nat.le_ceil _
    have hpow : 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hr100 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * N) (16 / 1000 : ℝ))
      have hadd : (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤
          (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    exact_mod_cast hhi.trans (hpow.trans hz)
  have hQ : ChenBridge.Q_arc N < P_two N := by
    rw [ChenBridge.Q_arc]
    have hQc : (Nat.ceil ((N : ℝ) ^ (17 / 10000 : ℝ)) : ℝ) ≤ (N : ℝ) ^ (17 / 10000 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le
    have hN2N : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) - 10 := by
      have h1 : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hNle (by norm_num)
      have h2 : (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) * 100 ≤ (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hr100 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * N) (17 / 10000 : ℝ))
        have hadd : (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) ≤
            (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]
          exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        exact hm.trans hadd
      linarith [h1, h2, hr1000]
    have hPm1' : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) + 1 ≤ (P_two N : ℝ) := by
      have : ((P_two N - 1 : ℕ) : ℝ) + 1 = (P_two N : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      linarith
    have hlt : (Nat.ceil ((N : ℝ) ^ (17 / 10000 : ℝ)) : ℝ) < (P_two N : ℝ) := by linarith
    exact_mod_cast hlt
  have hMY : max 5 (Y_mid N) < P_two N := by
    rw [max_eq_right hY5]
    have hYc : (Y_mid N : ℝ) < (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 := by
      rw [Y_mid]; exact Nat.ceil_lt_add_one (by positivity)
    have hYl : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hPm1' : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) + 1 ≤ (P_two N : ℝ) := by
      have : ((P_two N - 1 : ℕ) : ℝ) + 1 = (P_two N : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      linarith
    exact_mod_cast (show (Y_mid N : ℝ) < (P_two N : ℝ) by linarith)
  have hPNcut : P_two N ≤ N_cut N := by
    have hln_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
    have hlog1 : (Real.log (2 * (N : ℝ))) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
      have := hlog_rp
      have hl : (Real.log (2 * (N : ℝ))) ^ 10 ≤ 10 * (Real.log (2 * (N : ℝ)) + 1) ^ 10 := by
        calc (Real.log (2 * (N : ℝ))) ^ 10 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 10 :=
              pow_le_pow_left₀ hln_pos.le (by linarith) 10
          _ ≤ 10 * (Real.log (2 * (N : ℝ)) + 1) ^ 10 := le_mul_of_one_le_left (by positivity) (by norm_num)
      exact hl.trans this
    have hdiv : 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) + 2 ≤
        2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 := by
      rw [le_div_iff₀ (pow_pos hln_pos 10)]
      have hm1 : 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) + 2 ≤ 3 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := by
        linarith
      have hm2 : 3 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * (Real.log (2 * (N : ℝ))) ^ 10 ≤
          3 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog1 (by positivity)
      have hm3 : 3 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) ≤
          2 * (N : ℝ) := by
        have h3 : (3 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by linarith
        calc 3 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 1000 + 16 / 1000 + 1 / 1000 : ℝ) := by
              rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
          _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
          _ = 2 * (N : ℝ) := Real.rpow_one _
      nlinarith [pow_pos hln_pos 10]
    have hNcut_lb : 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 - 1 < (N_cut N : ℝ) := by
      rw [N_cut]; exact Nat.sub_one_lt_floor _
    have hlt : (P_two N : ℝ) < (N_cut N : ℝ) + 1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  have hA_lo : 16 * ((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ) / 2 := by
    have h4eq : 4 * (N : ℝ) = 2 * (2 * (N : ℝ)) := by ring
    have h2le : (2 : ℝ) ^ (168 / 100000 : ℝ) ≤ 2 := by
      have : (2 : ℝ) ^ (168 / 100000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using this
    have hp12 : ((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 12 = (4 * (N : ℝ)) ^ (168 / 100000 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; norm_num
    rw [hp12, h4eq, Real.mul_rpow (by norm_num) (by positivity)]
    have hprod : 16 * ((2 : ℝ) ^ (168 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (168 / 100000 : ℝ)) ≤
        32 * (2 * (N : ℝ)) ^ (168 / 100000 : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * N) (168 / 100000 : ℝ))
      linarith
    have h64 : 64 * (2 * (N : ℝ)) ^ (168 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := by
      have h100' : (64 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by linarith
      calc 64 * (2 * (N : ℝ)) ^ (168 / 100000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (168 / 100000 : ℝ) :=
            mul_le_mul_of_nonneg_right h100' (by positivity)
        _ = (2 * (N : ℝ)) ^ (1 / 1000 + 168 / 100000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
        _ ≤ (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    linarith [hlow, hprod, h64]
  exact ⟨hP5, hP16, hPz, hQ, hMY, hPNcut, hexp1, hlow, hhi, hA_lo⟩

private noncomputable def bp_two (N : ℕ) : ChenBrunPart 5 (P_two N) :=
  chenBrunPart36 bpS_K0 (le_max_left _ _)
    (fun a b ha hab hb => DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb)
    5 (P_two N) le_rfl (le_max_left _ _)

private noncomputable def S_m (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * N / (P_two N - 1))).filter
    (fun m => Nat.Coprime m 6 ∧ Squarefree m ∧ ∀ q ∈ m.primeFactors, P_two N ≤ q)

private noncomputable def L_m (N m : ℕ) : ℕ :=
  if h : m.primeFactors.Nonempty then m.primeFactors.max' h else P_two N - 1

private lemma L_m_ge {N m : ℕ} (hm : m ∈ S_m N) : P_two N - 1 ≤ L_m N m := by
  dsimp [L_m]
  split_ifs with h
  · have hq := Finset.max'_mem m.primeFactors h
    have hp := (Finset.mem_filter.mp hm).2.2.2 _ hq
    omega
  · exact le_rfl

noncomputable def rho_N (N y : ℕ) : ℝ :=
  3 * modelNorm5 (P_two N - 1) *
    ∑ m ∈ S_m N, if m * L_m N m < y then 1 / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0

noncomputable def w_N (N y : ℕ) : ℝ :=
  (rho_N N y)⁻¹

private lemma rho_N_tv_le :
    ∀ᶠ N : ℕ in atTop, ∀ (φ : ℕ → ℕ), Monotone φ →
      ∀ (L U : ℕ), L ≤ U →
        |rho_N N (φ U)| + ∑ k ∈ Finset.Ico L U, |rho_N N (φ (k + 1)) - rho_N N (φ k)| ≤
          6 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1) := by
  filter_upwards [P_two_bounds_ev, eventually_ge_atTop 2] with N hP hN2 φ hφ L U hLU
  have hP16 : 16 ≤ P_two N := hP.2.1
  have hPm1_pos : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P_two N - 1)
  have hmn_nn : 0 ≤ modelNorm5 (P_two N - 1) := (modelNorm5_pos _).le
  have hlog_P1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) := by
    have hexp : Real.exp 1 ≤ ((P_two N - 1 : ℕ) : ℝ) := hP.2.2.2.2.2.2.1
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hpt : ∀ m ∈ S_m N,
      let f : ℕ → ℝ := fun k => if m * L_m N m < φ k then 1 / ((m : ℝ) * Real.log ((φ k : ℝ) / (m : ℝ))) else 0
      |f U| + ∑ k ∈ Finset.Ico L U, |f (k + 1) - f k| ≤ 2 * (1 / (m : ℝ)) := by
    intro m hm f
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
    have hLm : P_two N - 1 ≤ L_m N m := L_m_ge hm
    have hf_bnd : ∀ k ∈ Finset.Icc L U, 0 ≤ f k ∧ f k ≤ 1 / (m : ℝ) := by
      intro k _
      dsimp [f]
      split_ifs with hlt
      · have hgt : ((P_two N - 1 : ℕ) : ℝ) ≤ (φ k : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hmr]
          have h1 : (P_two N - 1 : ℕ) * m ≤ L_m N m * m := Nat.mul_le_mul_right m hLm
          have h2 : m * L_m N m < φ k := hlt
          exact_mod_cast (show (P_two N - 1) * m ≤ φ k by nlinarith)
        have hlog1 : 1 ≤ Real.log ((φ k : ℝ) / (m : ℝ)) :=
          hlog_P1.trans (Real.log_le_log hPm1_pos hgt)
        have hden : (m : ℝ) ≤ (m : ℝ) * Real.log ((φ k : ℝ) / (m : ℝ)) :=
          le_mul_of_one_le_right hmr.le hlog1
        refine ⟨by positivity, one_div_le_one_div_of_le hmr hden⟩
      · exact ⟨le_rfl, by positivity⟩
    have hf_anti : ∀ k₁ k₂, L ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ U → 0 < f k₁ → 0 < f k₂ ∧ f k₂ ≤ f k₁ := by
      intro k₁ k₂ _ hk12 _ hpos1
      dsimp [f] at hpos1 ⊢
      split_ifs at hpos1 with hlt1
      · have hlt2 : m * L_m N m < φ k₂ := lt_of_lt_of_le hlt1 (hφ hk12)
        simp only [hlt1, hlt2, ↓reduceIte]
        have hgt1 : ((P_two N - 1 : ℕ) : ℝ) ≤ (φ k₁ : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hmr]
          have h1 : (P_two N - 1 : ℕ) * m ≤ L_m N m * m := Nat.mul_le_mul_right m hLm
          exact_mod_cast (show (P_two N - 1) * m ≤ φ k₁ by nlinarith)
        have hdiv1_pos : (0 : ℝ) < (φ k₁ : ℝ) / (m : ℝ) := lt_of_lt_of_le hPm1_pos hgt1
        have hlog1_pos : 0 < Real.log ((φ k₁ : ℝ) / (m : ℝ)) :=
          lt_of_lt_of_le zero_lt_one (hlog_P1.trans (Real.log_le_log hPm1_pos hgt1))
        have hle_div : (φ k₁ : ℝ) / (m : ℝ) ≤ (φ k₂ : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hφ hk12) hmr.le
        have hlog_le : Real.log ((φ k₁ : ℝ) / (m : ℝ)) ≤ Real.log ((φ k₂ : ℝ) / (m : ℝ)) :=
          Real.log_le_log hdiv1_pos hle_div
        have hden_le : (m : ℝ) * Real.log ((φ k₁ : ℝ) / (m : ℝ)) ≤ (m : ℝ) * Real.log ((φ k₂ : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le hmr.le
        have hlog2_pos : 0 < Real.log ((φ k₂ : ℝ) / (m : ℝ)) := lt_of_lt_of_le hlog1_pos hlog_le
        exact ⟨div_pos one_pos (mul_pos hmr hlog2_pos), one_div_le_one_div_of_le (mul_pos hmr hlog1_pos) hden_le⟩
      · exact absurd hpos1 (lt_irrefl 0)
    exact tv_zero_then_antitone L U hLU f (1 / (m : ℝ)) (by positivity) hf_bnd hf_anti
  let C3 : ℝ := 3 * modelNorm5 (P_two N - 1)
  have hC3_nn : 0 ≤ C3 := by positivity
  have heq1 : |rho_N N (φ U)| ≤ C3 * ∑ m ∈ S_m N,
      |if m * L_m N m < φ U then 1 / ((m : ℝ) * Real.log ((φ U : ℝ) / (m : ℝ))) else 0| := by
    rw [rho_N, abs_mul, abs_of_nonneg hC3_nn]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hC3_nn
  have heq2 : ∑ k ∈ Finset.Ico L U, |rho_N N (φ (k + 1)) - rho_N N (φ k)| ≤
      C3 * ∑ m ∈ S_m N, ∑ k ∈ Finset.Ico L U,
        |(if m * L_m N m < φ (k + 1) then 1 / ((m : ℝ) * Real.log ((φ (k + 1) : ℝ) / (m : ℝ))) else 0) -
         (if m * L_m N m < φ k then 1 / ((m : ℝ) * Real.log ((φ k : ℝ) / (m : ℝ))) else 0)| := by
    have hpt_k : ∀ k ∈ Finset.Ico L U,
        |rho_N N (φ (k + 1)) - rho_N N (φ k)| ≤ C3 * ∑ m ∈ S_m N,
          |(if m * L_m N m < φ (k + 1) then 1 / ((m : ℝ) * Real.log ((φ (k + 1) : ℝ) / (m : ℝ))) else 0) -
           (if m * L_m N m < φ k then 1 / ((m : ℝ) * Real.log ((φ k : ℝ) / (m : ℝ))) else 0)| := by
      intro k _
      have hd : rho_N N (φ (k + 1)) - rho_N N (φ k) = C3 * ∑ m ∈ S_m N,
          ((if m * L_m N m < φ (k + 1) then 1 / ((m : ℝ) * Real.log ((φ (k + 1) : ℝ) / (m : ℝ))) else 0) -
           (if m * L_m N m < φ k then 1 / ((m : ℝ) * Real.log ((φ k : ℝ) / (m : ℝ))) else 0)) := by
        dsimp [C3]; rw [rho_N, rho_N, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hd, abs_mul, abs_of_nonneg hC3_nn]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hC3_nn
    refine (Finset.sum_le_sum hpt_k).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hS_sub : S_m N ⊆ Finset.Icc 1 (2 * N) := fun m hm => by
    have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_Icc.mpr ⟨hm1.1, hm1.2.trans (Nat.div_le_self _ _)⟩
  have hsum_m : ∑ m ∈ S_m N, (1 : ℝ) / m ≤ Real.log (2 * (N : ℝ)) + 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)).trans ?_
    simpa only [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ)),
      Nat.cast_mul, Nat.cast_ofNat] using sum_inv_Icc_le (2 * N)
  calc |rho_N N (φ U)| + ∑ k ∈ Finset.Ico L U, |rho_N N (φ (k + 1)) - rho_N N (φ k)|
      ≤ C3 * ∑ m ∈ S_m N,
          (|if m * L_m N m < φ U then 1 / ((m : ℝ) * Real.log ((φ U : ℝ) / (m : ℝ))) else 0| +
            ∑ k ∈ Finset.Ico L U,
              |(if m * L_m N m < φ (k + 1) then 1 / ((m : ℝ) * Real.log ((φ (k + 1) : ℝ) / (m : ℝ))) else 0) -
               (if m * L_m N m < φ k then 1 / ((m : ℝ) * Real.log ((φ k : ℝ) / (m : ℝ))) else 0)|) := by
        refine (add_le_add heq1 heq2).trans_eq ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
    _ ≤ C3 * ∑ m ∈ S_m N, (2 * (1 / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hC3_nn
    _ = 2 * C3 * ∑ m ∈ S_m N, (1 : ℝ) / m := by rw [← Finset.mul_sum]; ring
    _ ≤ 2 * C3 * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_left hsum_m (by positivity)
    _ = 6 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1) := by dsimp [C3]; ring

private lemma sum_inv_sq_Icc_le (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp
  · have h1K : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
    have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hpt : ∀ m ∈ Finset.Icc 2 K,
        (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have heq : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
        field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ) - 1 ≠ 0 by linarith]; ring
      rw [heq]
      exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)
    have htel : ∑ m ∈ Finset.Icc 2 K, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) ≤ 1 := by
      by_cases h2K : 2 ≤ K
      · have hIco : Finset.Icc 2 K = Finset.Ico 2 (K + 1) := by ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIco]
        have hrew : ∀ m ∈ Finset.Ico 2 (K + 1),
            1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = (1 / ((m - 1 : ℕ) : ℝ)) - (1 / (m : ℝ)) := by
          intro m hm
          have hm2 := (Finset.mem_Ico.mp hm).1
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [Finset.sum_congr rfl hrew]
        have hsum_t : ∑ m ∈ Finset.Ico 2 (K + 1), ((1 / ((m - 1 : ℕ) : ℝ)) - (1 / (m : ℝ))) =
            1 - 1 / (K : ℝ) := by
          clear hpt hrew hIco hsplit h1K hK
          induction K, h2K using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), ih]
            simp only [add_tsub_cancel_right]; ring
        rw [hsum_t]
        linarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]
      · have : Finset.Icc 2 K = ∅ := by ext m; simp; omega
        rw [this]; simp
    have : ((1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2) = 1 := by norm_num
    linarith [(Finset.sum_le_sum hpt).trans htel]

private lemma S_m_bd_sum_le (N L_bd y₁ y₂ H_step Q_mid : ℕ)
    (hN : 1 ≤ N) (hL1 : 1 ≤ L_bd) (hL_le : L_bd ≤ y₁) (hy12 : y₁ ≤ y₂) (hy2N : y₂ ≤ 2 * N)
    (hdiff : y₂ - y₁ ≤ H_step) (hQ1 : 1 ≤ Q_mid) (hQ2N : Q_mid ≤ 2 * N)
    (hP5 : 5 ≤ P_two N) (hPL : P_two N - 1 < L_bd) :
    ∑ m ∈ S_m N with y₁ ≤ m * L_m N m ∧ m * L_m N m < y₂, (1 : ℝ) / (m : ℝ) ≤
      (H_step : ℝ) / (L_bd : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
        (Q_mid : ℝ) ^ 2 / (L_bd : ℝ) + (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) +
        (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) := by
  let B := S_m N |>.filter (fun m => y₁ ≤ m * L_m N m ∧ m * L_m N m < y₂)
  have hm_gt1 : ∀ m ∈ B, 1 < m := by
    intro m hm
    have hmf := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmf.1).1).1
    by_contra hc
    have hmeq : m = 1 := by omega
    subst hmeq
    have hL1 : L_m N 1 = P_two N - 1 := by simp [L_m]
    rw [hL1, one_mul] at hmf
    omega
  -- Partition B into `L_m N m ≤ Q_mid` and `Q_mid < L_m N m`
  rw [← Finset.sum_filter_add_sum_filter_not B (fun m => L_m N m ≤ Q_mid)]
  let B_lo := B.filter (fun m => L_m N m ≤ Q_mid)
  let B_hi := B.filter (fun m => ¬(L_m N m ≤ Q_mid))
  have hm_factor : ∀ m ∈ B,
      Nat.Prime (L_m N m) ∧ P_two N ≤ L_m N m ∧ L_m N m ∣ m ∧
        1 ≤ m / L_m N m ∧ m = (m / L_m N m) * L_m N m ∧
        y₁ ≤ (m / L_m N m) * (L_m N m) ^ 2 ∧ (m / L_m N m) * (L_m N m) ^ 2 < y₂ := by
    intro m hm
    have hm1 := hm_gt1 m hm
    have hmf := Finset.mem_filter.mp hm
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm1
    have hLq : L_m N m = m.primeFactors.max' hne := by simp [L_m, hne]
    have hq_mem : L_m N m ∈ m.primeFactors := hLq ▸ Finset.max'_mem _ hne
    have hq_pr : Nat.Prime (L_m N m) := (Nat.mem_primeFactors.mp hq_mem).1
    have hq_dvd : L_m N m ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_P : P_two N ≤ L_m N m := (Finset.mem_filter.mp hmf.1).2.2.2 _ hq_mem
    have hmeq : m = (m / L_m N m) * L_m N m := (Nat.div_mul_cancel hq_dvd).symm
    have hmp1 : 1 ≤ m / L_m N m := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_pr.pos
    have hsq_eq : (m / L_m N m) * (L_m N m) ^ 2 = m * L_m N m := by
      calc (m / L_m N m) * (L_m N m) ^ 2 = ((m / L_m N m) * L_m N m) * L_m N m := by ring
        _ = m * L_m N m := by rw [← hmeq]
    refine ⟨hq_pr, hq_P, hq_dvd, hmp1, hmeq, hsq_eq ▸ hmf.2.1, hsq_eq ▸ hmf.2.2⟩
  -- Bound B_lo by summing over `q ∈ Icc (P_two N) Q_mid` and `m' ∈ Ioc ((y₁ - 1)/q^2) ((y₂ - 1)/q^2)`
  have hB_lo : ∑ m ∈ B_lo, (1 : ℝ) / m ≤
      (H_step : ℝ) / (L_bd : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + (Q_mid : ℝ) ^ 2 / (L_bd : ℝ) := by
    have hinj : Set.InjOn (fun m => (m / L_m N m, L_m N m)) (B_lo : Set ℕ) := by
      intro m₁ hm1 m₂ hm2 heq
      have hf1 := hm_factor m₁ (Finset.mem_filter.mp hm1).1
      have hf2 := hm_factor m₂ (Finset.mem_filter.mp hm2).1
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hfst hsnd
      exact hf1.2.2.2.2.1.trans (by rw [hfst, hsnd]; exact hf2.2.2.2.2.1.symm)
    let pairs_lo : Finset (ℕ × ℕ) := (Finset.Icc (P_two N) Q_mid).biUnion fun q =>
      (Finset.Ioc ((y₁ - 1) / q ^ 2) ((y₂ - 1) / q ^ 2)).image fun m' => (m', q)
    have himg : B_lo.image (fun m => (m / L_m N m, L_m N m)) ⊆ pairs_lo := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
      have hmf := Finset.mem_filter.mp hm
      have hf := hm_factor m hmf.1
      rw [Finset.mem_biUnion]
      refine ⟨L_m N m, Finset.mem_filter.mp hm |>.2 |> fun hQ => Finset.mem_Icc.mpr ⟨hf.2.1, hQ⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨m / L_m N m, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [Nat.div_lt_iff_lt_mul (pow_pos hf.1.pos 2)]
        have := hf.2.2.2.2.2.1; omega
      · rw [Nat.le_div_iff_mul_le (pow_pos hf.1.pos 2)]
        have := hf.2.2.2.2.2.2; omega
    have hsum_img : ∑ m ∈ B_lo, (1 : ℝ) / m =
        ∑ p ∈ B_lo.image (fun m => (m / L_m N m, L_m N m)), (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hf := hm_factor m (Finset.mem_filter.mp hm).1
      conv_lhs => rw [hf.2.2.2.2.1]
      rw [Nat.cast_mul]
    rw [hsum_img]
    have hle_pairs : ∑ p ∈ B_lo.image (fun m => (m / L_m N m, L_m N m)), (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ p ∈ pairs_lo, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    refine hle_pairs.trans ?_
    have hsum_bi : ∑ p ∈ pairs_lo, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ q ∈ Finset.Icc (P_two N) Q_mid,
          ∑ m' ∈ (Finset.Ioc ((y₁ - 1) / q ^ 2) ((y₂ - 1) / q ^ 2) : Finset ℕ), (1 : ℝ) / ((m' : ℝ) * (q : ℝ)) := by
      refine (sum_biUnion_le_sum_sum (Finset.Icc (P_two N) Q_mid)
        (fun q => ((Finset.Ioc ((y₁ - 1) / q ^ 2) ((y₂ - 1) / q ^ 2) : Finset ℕ)).image fun m' => (m', q))
        (fun p => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) (fun _ => by positivity)).trans ?_
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
    refine hsum_bi.trans ?_
    have hq_term : ∀ q ∈ Finset.Icc (P_two N) Q_mid,
        ∑ m' ∈ (Finset.Ioc ((y₁ - 1) / q ^ 2) ((y₂ - 1) / q ^ 2) : Finset ℕ), (1 : ℝ) / ((m' : ℝ) * (q : ℝ)) ≤
          (H_step : ℝ) / ((q : ℝ) * (L_bd : ℝ)) + (q : ℝ) / (L_bd : ℝ) := by
      intro q hq
      have hqP : P_two N ≤ q := (Finset.mem_Icc.mp hq).1
      have hqpos : 0 < q := by omega
      have hq2pos : 0 < q ^ 2 := pow_pos hqpos 2
      have hpt_m' : ∀ m' ∈ (Finset.Ioc ((y₁ - 1) / q ^ 2) ((y₂ - 1) / q ^ 2) : Finset ℕ),
          (1 : ℝ) / ((m' : ℝ) * (q : ℝ)) ≤ (q : ℝ) / (L_bd : ℝ) := by
        intro m' hm'
        have hmlt := (Finset.mem_Ioc.mp hm').1
        have hy1_le : y₁ ≤ m' * q ^ 2 := by
          rw [Nat.div_lt_iff_lt_mul hq2pos] at hmlt
          omega
        have hm'pos : 0 < m' := by
          by_contra hc
          have hm0 : m' = 0 := by omega
          subst hm0; simp at hy1_le; omega
        have hL_le_m : (L_bd : ℝ) ≤ (m' : ℝ) * (q : ℝ) ^ 2 := by
          exact_mod_cast (hL_le.trans hy1_le : L_bd ≤ m' * q ^ 2)
        rw [div_le_div_iff₀ (mul_pos (by exact_mod_cast hm'pos) (by exact_mod_cast hqpos))
          (by exact_mod_cast hL1)]
        calc 1 * (L_bd : ℝ) = (L_bd : ℝ) := one_mul _
          _ ≤ (m' : ℝ) * (q : ℝ) ^ 2 := hL_le_m
          _ = (q : ℝ) * ((m' : ℝ) * (q : ℝ)) := by ring
      refine (Finset.sum_le_sum hpt_m').trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      have hcard_le : (((y₂ - 1) / q ^ 2 - (y₁ - 1) / q ^ 2 : ℕ) : ℝ) ≤ (H_step : ℝ) / (q : ℝ) ^ 2 + 1 := by
        by_cases hle : (y₂ - 1) / q ^ 2 ≤ (y₁ - 1) / q ^ 2
        · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
        · have hsub_nat : (y₂ - 1) / q ^ 2 - (y₁ - 1) / q ^ 2 - 1 < (y₂ - y₁) / q ^ 2 + 1 := by
            have h1 : y₁ - 1 < ((y₁ - 1) / q ^ 2 + 1) * q ^ 2 :=
              (Nat.lt_mul_div_succ _ hq2pos).trans_eq (mul_comm _ _)
            have h2 : ((y₂ - 1) / q ^ 2) * q ^ 2 ≤ y₂ - 1 := Nat.div_mul_le_self _ _
            let d := (y₂ - 1) / q ^ 2 - (y₁ - 1) / q ^ 2 - 1
            have hd_eq : (y₂ - 1) / q ^ 2 = (y₁ - 1) / q ^ 2 + 1 + d := by omega
            have h3 : d * q ^ 2 < y₂ - y₁ := by
              rw [hd_eq, Nat.add_mul] at h2
              have hy1 : 1 ≤ y₁ := hL1.trans hL_le
              have hlt_sub : y₁ - 1 + d * q ^ 2 < y₂ - 1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 _) h2
              omega
            have h4 : y₂ - y₁ < ((y₂ - y₁) / q ^ 2 + 1) * q ^ 2 :=
              (Nat.lt_mul_div_succ (y₂ - y₁) hq2pos).trans_eq (mul_comm _ _)
            by_contra hcon
            have hle_d : (y₂ - y₁) / q ^ 2 + 1 ≤ d := Nat.le_of_not_lt hcon
            have hmul_le : ((y₂ - y₁) / q ^ 2 + 1) * q ^ 2 ≤ d * q ^ 2 := Nat.mul_le_mul_right _ hle_d
            omega
          have hreal1 : (((y₂ - 1) / q ^ 2 - (y₁ - 1) / q ^ 2 : ℕ) : ℝ) ≤
              (((y₂ - y₁) / q ^ 2 : ℕ) : ℝ) + 1 := by
            have hnat : (y₂ - 1) / q ^ 2 - (y₁ - 1) / q ^ 2 ≤ (y₂ - y₁) / q ^ 2 + 1 := by omega
            exact_mod_cast hnat
          have hdiv : (((y₂ - y₁) / q ^ 2 : ℕ) : ℝ) ≤ ((y₂ - y₁ : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
            rw [le_div_iff₀ (pow_pos (by exact_mod_cast hqpos) 2)]
            have hcast : (((y₂ - y₁) / q ^ 2 : ℕ) : ℝ) * (q : ℝ) ^ 2 =
                ((((y₂ - y₁) / q ^ 2 * q ^ 2 : ℕ)) : ℝ) := by push_cast; rfl
            rw [hcast]
            exact Nat.cast_le.mpr (Nat.div_mul_le_self (y₂ - y₁) (q ^ 2))
          have hdiff_le : ((y₂ - y₁ : ℕ) : ℝ) / (q : ℝ) ^ 2 ≤ (H_step : ℝ) / (q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hdiff) (sq_nonneg _)
          linarith only [hreal1, hdiv, hdiff_le]
      calc (((y₂ - 1) / q ^ 2 - (y₁ - 1) / q ^ 2 : ℕ) : ℝ) * ((q : ℝ) / (L_bd : ℝ))
          ≤ ((H_step : ℝ) / (q : ℝ) ^ 2 + 1) * ((q : ℝ) / (L_bd : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (H_step : ℝ) / ((q : ℝ) * (L_bd : ℝ)) + (q : ℝ) / (L_bd : ℝ) := by
            field_simp [show (q : ℝ) ≠ 0 by positivity, show (L_bd : ℝ) ≠ 0 by positivity]
    refine (Finset.sum_le_sum hq_term).trans ?_
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ q ∈ Finset.Icc (P_two N) Q_mid, (H_step : ℝ) / ((q : ℝ) * (L_bd : ℝ)) ≤
        (H_step : ℝ) / (L_bd : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
      have hrew : ∀ q ∈ Finset.Icc (P_two N) Q_mid,
          (H_step : ℝ) / ((q : ℝ) * (L_bd : ℝ)) = ((H_step : ℝ) / (L_bd : ℝ)) * ((1 : ℝ) / q) := by
        intro q _; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub : Finset.Icc (P_two N) Q_mid ⊆ Finset.Icc 1 (2 * N) :=
        Finset.Icc_subset_Icc (by omega) hQ2N
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      simpa only [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ)),
        Nat.cast_mul, Nat.cast_ofNat] using sum_inv_Icc_le (2 * N)
    have hsum2 : ∑ q ∈ Finset.Icc (P_two N) Q_mid, (q : ℝ) / (L_bd : ℝ) ≤ (Q_mid : ℝ) ^ 2 / (L_bd : ℝ) := by
      have hsub : Finset.Icc (P_two N) Q_mid ⊆ Finset.Icc 1 Q_mid := Finset.Icc_subset_Icc_left (by omega)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ∑ q ∈ Finset.Icc 1 Q_mid, (q : ℝ) ≤ ∑ _q ∈ Finset.Icc 1 Q_mid, (Q_mid : ℝ) :=
            Finset.sum_le_sum fun q hq => by exact_mod_cast (Finset.mem_Icc.mp hq).2
        _ = (Finset.Icc 1 Q_mid).card * (Q_mid : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q_mid : ℝ) * (Q_mid : ℝ) := by rw [Nat.card_Icc]; simp
        _ = (Q_mid : ℝ) ^ 2 := by ring
    exact add_le_add hsum1 hsum2
  -- Bound B_hi by summing over `m' ∈ Icc 1 (2 * N / Q_mid^2)` and `q > Q_mid`
  have hB_hi : ∑ m ∈ B_hi, (1 : ℝ) / m ≤
      (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) + (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) := by
    have hinj : Set.InjOn (fun m => (m / L_m N m, L_m N m)) (B_hi : Set ℕ) := by
      intro m₁ hm1 m₂ hm2 heq
      have hf1 := hm_factor m₁ (Finset.mem_filter.mp hm1).1
      have hf2 := hm_factor m₂ (Finset.mem_filter.mp hm2).1
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hfst hsnd
      exact hf1.2.2.2.2.1.trans (by rw [hfst, hsnd]; exact hf2.2.2.2.2.1.symm)
    let T_m' : ℕ → Finset ℕ := fun m' =>
      (Finset.Icc (Q_mid + 1) (2 * N)).filter (fun q => y₁ ≤ m' * q ^ 2 ∧ m' * q ^ 2 < y₂)
    let pairs_hi : Finset (ℕ × ℕ) := (Finset.Icc 1 (2 * N / Q_mid ^ 2)).biUnion fun m' =>
      (T_m' m').image fun q => (m', q)
    have himg : B_hi.image (fun m => (m / L_m N m, L_m N m)) ⊆ pairs_hi := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
      have hmf := Finset.mem_filter.mp hm
      have hf := hm_factor m hmf.1
      have hQgt : Q_mid < L_m N m := Nat.lt_of_not_ge hmf.2
      have hm'le : m / L_m N m ≤ 2 * N / Q_mid ^ 2 := by
        rw [Nat.le_div_iff_mul_le (pow_pos hQ1 2)]
        calc (m / L_m N m) * Q_mid ^ 2 ≤ (m / L_m N m) * (L_m N m) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQgt.le 2)
          _ ≤ y₂ := hf.2.2.2.2.2.2.le
          _ ≤ 2 * N := hy2N
      have hq_le2N : L_m N m ≤ 2 * N := by
        calc L_m N m ≤ (m / L_m N m) * (L_m N m) ^ 2 := by
              nlinarith [hf.2.2.2.1, show L_m N m ≤ (L_m N m) ^ 2 by nlinarith]
          _ ≤ 2 * N := hf.2.2.2.2.2.2.le.trans hy2N
      rw [Finset.mem_biUnion]
      refine ⟨m / L_m N m, Finset.mem_Icc.mpr ⟨hf.2.2.2.1, hm'le⟩, Finset.mem_image.mpr ⟨L_m N m, ?_, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_le2N⟩, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩
    have hsum_img : ∑ m ∈ B_hi, (1 : ℝ) / m =
        ∑ p ∈ B_hi.image (fun m => (m / L_m N m, L_m N m)), (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hf := hm_factor m (Finset.mem_filter.mp hm).1
      conv_lhs => rw [hf.2.2.2.2.1]
      rw [Nat.cast_mul]
    rw [hsum_img]
    have hle_pairs : ∑ p ∈ B_hi.image (fun m => (m / L_m N m, L_m N m)), (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ p ∈ pairs_hi, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    refine hle_pairs.trans ?_
    have hsum_bi : ∑ p ∈ pairs_hi, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ m' ∈ Finset.Icc 1 (2 * N / Q_mid ^ 2),
          ∑ q ∈ T_m' m', (1 : ℝ) / ((m' : ℝ) * (q : ℝ)) := by
      refine (sum_biUnion_le_sum_sum (Finset.Icc 1 (2 * N / Q_mid ^ 2))
        (fun m' => (T_m' m').image fun q => (m', q))
        (fun p => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))) (fun _ => by positivity)).trans ?_
      refine Finset.sum_le_sum fun m' _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    refine hsum_bi.trans ?_
    have hm'_term : ∀ m' ∈ Finset.Icc 1 (2 * N / Q_mid ^ 2),
        ∑ q ∈ T_m' m', (1 : ℝ) / ((m' : ℝ) * (q : ℝ)) ≤
          (H_step : ℝ) / (2 * (m' : ℝ) ^ 2 * (Q_mid : ℝ) ^ 2) + 1 / ((m' : ℝ) * (Q_mid : ℝ)) := by
      intro m' hm'
      have hm'1 : 1 ≤ m' := (Finset.mem_Icc.mp hm').1
      have hpt_q : ∀ q ∈ T_m' m', (1 : ℝ) / ((m' : ℝ) * (q : ℝ)) ≤ 1 / ((m' : ℝ) * (Q_mid : ℝ)) := by
        intro q hq
        have hqQ : Q_mid + 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        exact one_div_le_one_div_of_le (by exact_mod_cast Nat.mul_pos hm'1 hQ1)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : Q_mid ≤ q)) (Nat.cast_nonneg m'))
      refine (Finset.sum_le_sum hpt_q).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_T : ((T_m' m').card : ℝ) ≤ (H_step : ℝ) / (2 * (m' : ℝ) * (Q_mid : ℝ)) + 1 := by
        by_cases hne : (T_m' m').Nonempty
        · let q₁ := (T_m' m').min' hne
          let q₂ := (T_m' m').max' hne
          have hq1_mem := Finset.min'_mem (T_m' m') hne
          have hq2_mem := Finset.max'_mem (T_m' m') hne
          have hq1_le : q₁ ≤ q₂ := Finset.min'_le _ q₂ hq2_mem
          have hsub_icc : T_m' m' ⊆ Finset.Icc q₁ q₂ := fun q hq =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le _ q hq, Finset.le_max' _ q hq⟩
          have hcard_le : (T_m' m').card ≤ q₂ - q₁ + 1 :=
            (Finset.card_le_card hsub_icc).trans (by rw [Nat.card_Icc]; omega)
          have hq1_gt : Q_mid + 1 ≤ q₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1_mem).1).1
          have hq2_gt : Q_mid + 1 ≤ q₂ := hq1_gt.trans hq1_le
          have hm1_bd : y₁ ≤ m' * q₁ ^ 2 := (Finset.mem_filter.mp hq1_mem).2.1
          have hm2_bd : m' * q₂ ^ 2 < y₂ := (Finset.mem_filter.mp hq2_mem).2.2
          have hdiff_nat : m' * (q₂ ^ 2 - q₁ ^ 2) ≤ H_step := by
            have : m' * q₂ ^ 2 - m' * q₁ ^ 2 ≤ y₂ - y₁ := by omega
            calc m' * (q₂ ^ 2 - q₁ ^ 2) = m' * q₂ ^ 2 - m' * q₁ ^ 2 := Nat.mul_sub_left_distrib _ _ _
              _ ≤ y₂ - y₁ := this
              _ ≤ H_step := hdiff
          have hmul_2Q : (q₂ - q₁) * (2 * Q_mid) ≤ q₂ ^ 2 - q₁ ^ 2 := by
            have h1 : q₂ + q₁ ≥ 2 * Q_mid := by omega
            calc (q₂ - q₁) * (2 * Q_mid) ≤ (q₂ - q₁) * (q₂ + q₁) := Nat.mul_le_mul_left _ h1
              _ = q₂ ^ 2 - q₁ ^ 2 := by zify [hq1_le, show q₁ ^ 2 ≤ q₂ ^ 2 from Nat.pow_le_pow_left hq1_le 2]; ring
          have hnat_mul : (q₂ - q₁) * (2 * m' * Q_mid) ≤ H_step := by
            calc (q₂ - q₁) * (2 * m' * Q_mid) = m' * ((q₂ - q₁) * (2 * Q_mid)) := by ring
              _ ≤ m' * (q₂ ^ 2 - q₁ ^ 2) := Nat.mul_le_mul_left _ hmul_2Q
              _ ≤ H_step := hdiff_nat
          have hreal_div : ((q₂ - q₁ : ℕ) : ℝ) ≤ (H_step : ℝ) / (2 * (m' : ℝ) * (Q_mid : ℝ)) := by
            rw [le_div_iff₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos zero_lt_two hm'1) hQ1)]
            exact_mod_cast hnat_mul
          have hcard_r : ((T_m' m').card : ℝ) ≤ ((q₂ - q₁ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          positivity
      calc ((T_m' m').card : ℝ) * (1 / ((m' : ℝ) * (Q_mid : ℝ)))
          ≤ ((H_step : ℝ) / (2 * (m' : ℝ) * (Q_mid : ℝ)) + 1) * (1 / ((m' : ℝ) * (Q_mid : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_T (by positivity)
        _ = (H_step : ℝ) / (2 * (m' : ℝ) ^ 2 * (Q_mid : ℝ) ^ 2) + 1 / ((m' : ℝ) * (Q_mid : ℝ)) := by
            field_simp [show (m' : ℝ) ≠ 0 by positivity, show (Q_mid : ℝ) ≠ 0 by positivity]
    refine (Finset.sum_le_sum hm'_term).trans ?_
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ m' ∈ (Finset.Icc 1 (2 * N / Q_mid ^ 2) : Finset ℕ),
          (H_step : ℝ) / (2 * (m' : ℝ) ^ 2 * (Q_mid : ℝ) ^ 2) ≤
        (H_step : ℝ) / (Q_mid : ℝ) ^ 2 := by
      have hrew : ∀ m' ∈ (Finset.Icc 1 (2 * N / Q_mid ^ 2) : Finset ℕ),
          (H_step : ℝ) / (2 * (m' : ℝ) ^ 2 * (Q_mid : ℝ) ^ 2) =
            ((H_step : ℝ) / (2 * (Q_mid : ℝ) ^ 2)) * ((1 : ℝ) / (m' : ℝ) ^ 2) := by
        intro m' _; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      calc ((H_step : ℝ) / (2 * (Q_mid : ℝ) ^ 2)) *
            ∑ m' ∈ (Finset.Icc 1 (2 * N / Q_mid ^ 2) : Finset ℕ), (1 : ℝ) / (m' : ℝ) ^ 2
          ≤ ((H_step : ℝ) / (2 * (Q_mid : ℝ) ^ 2)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le _) (by positivity)
        _ = (H_step : ℝ) / (Q_mid : ℝ) ^ 2 := by
            field_simp [show (Q_mid : ℝ) ≠ 0 by positivity]
    have hsum2 : ∑ m' ∈ (Finset.Icc 1 (2 * N / Q_mid ^ 2) : Finset ℕ), 1 / ((m' : ℝ) * (Q_mid : ℝ)) ≤
        (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) := by
      have hrew : ∀ m' ∈ (Finset.Icc 1 (2 * N / Q_mid ^ 2) : Finset ℕ),
          1 / ((m' : ℝ) * (Q_mid : ℝ)) = (1 / (Q_mid : ℝ)) * ((1 : ℝ) / m') := by
        intro m' _; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      have hsub : (Finset.Icc 1 (2 * N / Q_mid ^ 2) : Finset ℕ) ⊆ (Finset.Icc 1 (2 * N) : Finset ℕ) :=
        Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)
      have hsum_inv : ∑ m' ∈ (Finset.Icc 1 (2 * N / Q_mid ^ 2) : Finset ℕ), (1 : ℝ) / m' ≤
          Real.log (2 * (N : ℝ)) + 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (by
          simpa only [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ)),
            Nat.cast_mul, Nat.cast_ofNat] using sum_inv_Icc_le (2 * N))
      calc (1 / (Q_mid : ℝ)) * ∑ m' ∈ (Finset.Icc 1 (2 * N / Q_mid ^ 2) : Finset ℕ), (1 : ℝ) / m'
          ≤ (1 / (Q_mid : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        _ = (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) := by ring
    exact add_le_add hsum1 hsum2
  calc ∑ m ∈ B_lo, (1 : ℝ) / m + ∑ m ∈ B_hi, (1 : ℝ) / m
      ≤ _ := add_le_add hB_lo hB_hi
    _ = _ := by ring

lemma rho_N_osc_le_at (N L_bd y₁ y₂ H_step Q_mid : ℕ)
    (hN : 1 ≤ N) (hNcut1 : 1 ≤ L_bd) (hNcut_le : L_bd ≤ y₁) (hy12 : y₁ ≤ y₂) (hy2N : y₂ ≤ 2 * N)
    (hdiff : y₂ - y₁ ≤ H_step) (hQ1 : 1 ≤ Q_mid) (hQ2N : Q_mid ≤ 2 * N)
    (hP5 : 5 ≤ P_two N) (hPNcut : P_two N - 1 < L_bd) (hexp1 : Real.exp 1 ≤ ((P_two N - 1 : ℕ) : ℝ)) :
    |rho_N N y₁ - rho_N N y₂| ≤
      3 * modelNorm5 (P_two N - 1) *
        (2 * (H_step : ℝ) / (L_bd : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
          (Q_mid : ℝ) ^ 2 / (L_bd : ℝ) + (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) +
          (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) := by
  let C3 : ℝ := 3 * modelNorm5 (P_two N - 1)
  have hC3_nn : 0 ≤ C3 := mul_nonneg (by norm_num) (modelNorm5_pos _).le
  have hPm1_pos : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P_two N - 1)
  have hlog_P1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
  let d_fn : ℕ → ℝ := fun m =>
    (if m * L_m N m < y₁ then 1 / ((m : ℝ) * Real.log ((y₁ : ℝ) / (m : ℝ))) else 0) -
    (if m * L_m N m < y₂ then 1 / ((m : ℝ) * Real.log ((y₂ : ℝ) / (m : ℝ))) else 0)
  have hdiff_eq : rho_N N y₁ - rho_N N y₂ = C3 * ∑ m ∈ S_m N, d_fn m := by
    rw [rho_N, rho_N, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff_eq, abs_mul, abs_of_nonneg hC3_nn]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hC3_nn
  -- Split S_m N by `m * L_m N m < y₁` vs `y₁ ≤ m * L_m N m ∧ m * L_m N m < y₂` vs `y₂ ≤ m * L_m N m`
  have hpt : ∀ m ∈ S_m N, |d_fn m| ≤
      (if m * L_m N m < y₁ then (H_step : ℝ) / (L_bd : ℝ) * (1 / (m : ℝ)) else 0) +
      (if y₁ ≤ m * L_m N m ∧ m * L_m N m < y₂ then 1 / ((m : ℝ) * Real.log ((y₂ : ℝ) / (m : ℝ))) else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
    have hLm : P_two N - 1 ≤ L_m N m := L_m_ge hm
    dsimp [d_fn]
    by_cases h1 : m * L_m N m < y₁
    · have h2 : m * L_m N m < y₂ := lt_of_lt_of_le h1 hy12
      have hnot : ¬ (y₁ ≤ m * L_m N m ∧ m * L_m N m < y₂) := fun h => by omega
      rw [if_pos h1, if_pos h2, if_pos h1, if_neg hnot, add_zero]
      have hgt1 : ((P_two N - 1 : ℕ) : ℝ) ≤ (y₁ : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]
        exact_mod_cast (show (P_two N - 1) * m ≤ y₁ by nlinarith)
      have hgt2 : ((P_two N - 1 : ℕ) : ℝ) ≤ (y₂ : ℝ) / (m : ℝ) :=
        hgt1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hy12) hmr.le)
      have hdiv_pos1 : (0 : ℝ) < (y₁ : ℝ) / (m : ℝ) := lt_of_lt_of_le hPm1_pos hgt1
      have hdiv_pos2 : (0 : ℝ) < (y₂ : ℝ) / (m : ℝ) := lt_of_lt_of_le hPm1_pos hgt2
      have hlog1 : 1 ≤ Real.log ((y₁ : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log hPm1_pos hgt1)
      have hlog2 : 1 ≤ Real.log ((y₂ : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log hPm1_pos hgt2)
      have hle_diff : 1 / ((m : ℝ) * Real.log ((y₂ : ℝ) / (m : ℝ))) ≤
          1 / ((m : ℝ) * Real.log ((y₁ : ℝ) / (m : ℝ))) :=
        one_div_le_one_div_of_le (mul_pos hmr (by linarith)) (mul_le_mul_of_nonneg_left (Real.log_le_log hdiv_pos1
          (div_le_div_of_nonneg_right (by exact_mod_cast hy12) hmr.le)) hmr.le)
      rw [abs_of_nonneg (sub_nonneg.mpr hle_diff)]
      have hsub_eq : 1 / ((m : ℝ) * Real.log ((y₁ : ℝ) / (m : ℝ))) - 1 / ((m : ℝ) * Real.log ((y₂ : ℝ) / (m : ℝ))) =
          (Real.log ((y₂ : ℝ) / (m : ℝ)) - Real.log ((y₁ : ℝ) / (m : ℝ))) /
            ((m : ℝ) * Real.log ((y₁ : ℝ) / (m : ℝ)) * Real.log ((y₂ : ℝ) / (m : ℝ))) := by
        field_simp [hmr.ne', (show (0 : ℝ) < Real.log ((y₁ : ℝ) / (m : ℝ)) by linarith).ne',
          (show (0 : ℝ) < Real.log ((y₂ : ℝ) / (m : ℝ)) by linarith).ne']
      rw [hsub_eq]
      have hy1_pos : (0 : ℝ) < y₁ := by exact_mod_cast (by omega : 0 < y₁)
      have hy2_pos : (0 : ℝ) < y₂ := by exact_mod_cast (by omega : 0 < y₂)
      have hlog_ratio : Real.log ((y₂ : ℝ) / (m : ℝ)) - Real.log ((y₁ : ℝ) / (m : ℝ)) ≤ (H_step : ℝ) / (L_bd : ℝ) := by
        rw [← Real.log_div hdiv_pos2.ne' hdiv_pos1.ne',
          show ((y₂ : ℝ) / (m : ℝ)) / ((y₁ : ℝ) / (m : ℝ)) = (y₂ : ℝ) / (y₁ : ℝ) by field_simp [hmr.ne']]
        have h1' : Real.log ((y₂ : ℝ) / (y₁ : ℝ)) ≤ (y₂ : ℝ) / (y₁ : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hy2_pos hy1_pos)
        have h2' : (y₂ : ℝ) / (y₁ : ℝ) - 1 = ((y₂ - y₁ : ℕ) : ℝ) / (y₁ : ℝ) := by
          rw [Nat.cast_sub hy12]; field_simp [hy1_pos.ne']
        have h3 : ((y₂ - y₁ : ℕ) : ℝ) / (y₁ : ℝ) ≤ (H_step : ℝ) / (L_bd : ℝ) :=
          div_le_div₀ (by positivity) (by exact_mod_cast hdiff) (by exact_mod_cast hNcut1) (by exact_mod_cast hNcut_le)
        linarith
      have hden_ge : (m : ℝ) ≤ (m : ℝ) * Real.log ((y₁ : ℝ) / (m : ℝ)) * Real.log ((y₂ : ℝ) / (m : ℝ)) := by
        calc (m : ℝ) ≤ (m : ℝ) * Real.log ((y₁ : ℝ) / (m : ℝ)) := le_mul_of_one_le_right hmr.le hlog1
          _ ≤ ((m : ℝ) * Real.log ((y₁ : ℝ) / (m : ℝ))) * Real.log ((y₂ : ℝ) / (m : ℝ)) :=
              le_mul_of_one_le_right (mul_nonneg hmr.le (by linarith)) hlog2
      calc (Real.log ((y₂ : ℝ) / (m : ℝ)) - Real.log ((y₁ : ℝ) / (m : ℝ))) /
              ((m : ℝ) * Real.log ((y₁ : ℝ) / (m : ℝ)) * Real.log ((y₂ : ℝ) / (m : ℝ)))
          ≤ ((H_step : ℝ) / (L_bd : ℝ)) / (m : ℝ) :=
            div_le_div₀ (by positivity) hlog_ratio hmr hden_ge
        _ = (H_step : ℝ) / (L_bd : ℝ) * (1 / (m : ℝ)) := by ring
    · by_cases h2 : m * L_m N m < y₂
      · have hle : y₁ ≤ m * L_m N m := Nat.le_of_not_lt h1
        have hboth : y₁ ≤ m * L_m N m ∧ m * L_m N m < y₂ := ⟨hle, h2⟩
        rw [if_neg h1, if_pos h2, if_neg h1, if_pos hboth, zero_sub, abs_neg, zero_add]
        have hgt2 : ((P_two N - 1 : ℕ) : ℝ) ≤ (y₂ : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hmr]
          exact_mod_cast (show (P_two N - 1) * m ≤ y₂ by nlinarith)
        have hlog2 : 1 ≤ Real.log ((y₂ : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log hPm1_pos hgt2)
        rw [abs_of_nonneg (div_nonneg one_pos.le (mul_nonneg hmr.le (by linarith)))]
      · have hnot : ¬ (y₁ ≤ m * L_m N m ∧ m * L_m N m < y₂) := fun h => h2 h.2
        rw [if_neg h1, if_neg h2, if_neg h1, if_neg hnot, sub_self, abs_zero, add_zero]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∑ m ∈ S_m N, (if m * L_m N m < y₁ then (H_step : ℝ) / (L_bd : ℝ) * (1 / (m : ℝ)) else 0) ≤
      (H_step : ℝ) / (L_bd : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
    have hpt1 : ∀ m ∈ S_m N,
        (if m * L_m N m < y₁ then (H_step : ℝ) / (L_bd : ℝ) * (1 / (m : ℝ)) else 0) ≤
          ((H_step : ℝ) / (L_bd : ℝ)) * ((1 : ℝ) / m) := fun m _ => by
      split_ifs
      · exact le_rfl
      · positivity
    refine (Finset.sum_le_sum hpt1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : S_m N ⊆ Finset.Icc 1 (2 * N) := fun m hm => by
      have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      exact Finset.mem_Icc.mpr ⟨hm1.1, hm1.2.trans (Nat.div_le_self _ _)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (by
      simpa only [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ)),
        Nat.cast_mul, Nat.cast_ofNat] using sum_inv_Icc_le (2 * N))
  have h2 : ∑ m ∈ S_m N, (if y₁ ≤ m * L_m N m ∧ m * L_m N m < y₂ then
        1 / ((m : ℝ) * Real.log ((y₂ : ℝ) / (m : ℝ))) else 0) ≤
      (H_step : ℝ) / (L_bd : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
        (Q_mid : ℝ) ^ 2 / (L_bd : ℝ) + (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) +
        (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) := by
    rw [← Finset.sum_filter]
    have hle := S_m_bd_sum_le N (L_bd) y₁ y₂ H_step Q_mid hN hNcut1 hNcut_le hy12 hy2N hdiff hQ1 hQ2N hP5 hPNcut
    refine le_trans ?_ hle
    refine Finset.sum_le_sum fun m hm => ?_
    have hmf := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmf.1).1).1
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
    have hgt : ((P_two N - 1 : ℕ) : ℝ) ≤ (y₂ : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmr]
      exact_mod_cast (show (P_two N - 1) * m ≤ y₂ by nlinarith [L_m_ge hmf.1, hmf.2.2])
    have hlog1 : 1 ≤ Real.log ((y₂ : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log hPm1_pos hgt)
    exact one_div_le_one_div_of_le hmr (le_mul_of_one_le_right hmr.le hlog1)
  exact (add_le_add h1 h2).trans_eq (by ring)


private lemma rho_N_osc_le (N y₁ y₂ H_step Q_mid : ℕ)
    (hN : 1 ≤ N) (hNcut1 : 1 ≤ N_cut N) (hNcut_le : N_cut N ≤ y₁) (hy12 : y₁ ≤ y₂) (hy2N : y₂ ≤ 2 * N)
    (hdiff : y₂ - y₁ ≤ H_step) (hQ1 : 1 ≤ Q_mid) (hQ2N : Q_mid ≤ 2 * N)
    (hP5 : 5 ≤ P_two N) (hPNcut : P_two N - 1 < N_cut N) (hexp1 : Real.exp 1 ≤ ((P_two N - 1 : ℕ) : ℝ)) :
    |rho_N N y₁ - rho_N N y₂| ≤
      3 * modelNorm5 (P_two N - 1) *
        (2 * (H_step : ℝ) / (N_cut N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
          (Q_mid : ℝ) ^ 2 / (N_cut N : ℝ) + (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) +
          (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) :=
  rho_N_osc_le_at N (N_cut N) y₁ y₂ H_step Q_mid hN hNcut1 hNcut_le hy12 hy2N hdiff hQ1 hQ2N hP5 hPNcut hexp1

lemma nonSquarefree_rough_card_le (P2 L U : ℕ) (hP5 : 5 ≤ P2) (hLU : L ≤ U) :
    (((Finset.Ioc L U).filter (fun n =>
        ¬Squarefree n ∧ Nat.Coprime n 6 ∧ ∀ r ∈ primes5 (P2 - 1), ¬r ∣ n)).card : ℝ) ≤
      (U - L : ℝ) / ((P2 - 1 : ℕ) : ℝ) + Real.sqrt (U : ℝ) := by
  have hcard : (((Finset.Ioc L U).filter (fun n =>
        ¬Squarefree n ∧ Nat.Coprime n 6 ∧ ∀ r ∈ primes5 (P2 - 1), ¬r ∣ n)).card : ℝ) ≤
      ∑ q ∈ Finset.Icc P2 (Nat.sqrt U),
        (((Finset.Ioc L U).filter (fun n => q * q ∣ n)).card : ℝ) := by
    have hcov : ∀ n, n ∈ (Finset.Ioc L U).filter (fun n =>
        ¬Squarefree n ∧ Nat.Coprime n 6 ∧ ∀ r ∈ primes5 (P2 - 1), ¬r ∣ n) →
        n ∈ (Finset.Icc P2 (Nat.sqrt U)).biUnion fun q =>
          (Finset.Ioc L U).filter (fun n => q * q ∣ n) := by
      intro n hn
      have hnf := hn
      simp only [Finset.mem_filter] at hnf
      have hn_ioc := Finset.mem_Ioc.mp hnf.1
      obtain ⟨q, hq_pr, hqq_dvd⟩ := by
        have := hnf.2.1
        rw [Nat.squarefree_iff_prime_squarefree] at this
        push Not at this
        exact this
      have hq_dvd_n : q ∣ n := (dvd_mul_right q q).trans hqq_dvd
      have hq_cop : Nat.Coprime q 6 := hnf.2.2.1.coprime_dvd_left hq_dvd_n
      have hq5 : 5 ≤ q := prime_coprime6_ge_five hq_pr hq_cop
      have hqP2 : P2 ≤ q := by
        by_contra hc
        exact hnf.2.2.2 q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq5, by omega⟩, hq_pr⟩) hq_dvd_n
      have hqq_le : q * q ≤ U := (Nat.le_of_dvd (by omega) hqq_dvd).trans hn_ioc.2
      have hq_sq : q ≤ Nat.sqrt U := Nat.le_sqrt.mpr hqq_le
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨hqP2, hq_sq⟩, Finset.mem_filter.mpr ⟨hnf.1, hqq_dvd⟩⟩
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  refine hcard.trans ?_
  have hq_bd : ∀ q ∈ Finset.Icc P2 (Nat.sqrt U),
      (((Finset.Ioc L U).filter (fun n => q * q ∣ n)).card : ℝ) ≤
        ((U - L : ℕ) : ℝ) / ((q : ℝ) ^ 2) + 1 := by
    intro q hq
    have hq1 : 1 ≤ q := by have := (Finset.mem_Icc.mp hq).1; omega
    have hqq0 : 0 < q * q := Nat.mul_pos hq1 hq1
    have hbij : ((Finset.Ioc L U).filter (fun n => q * q ∣ n)).card ≤
        (Finset.Ioc (L / (q * q)) (U / (q * q))).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / (q * q)) ?_ ?_
      · intro n hn
        have hnf := Finset.mem_filter.mp hn
        have hni := Finset.mem_Ioc.mp hnf.1
        refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hni.2⟩
        rw [Nat.div_lt_iff_lt_mul hqq0, Nat.div_mul_cancel hnf.2]
        exact hni.1
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hn₁).2
        have h2 := (Finset.mem_filter.mp hn₂).2
        rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, heq]
    rw [Nat.card_Ioc] at hbij
    have hsub_le : U / (q * q) - L / (q * q) ≤ (U - L) / (q * q) + 1 := by
      by_cases hle : U / (q * q) ≤ L / (q * q)
      · rw [Nat.sub_eq_zero_of_le hle]; exact Nat.zero_le _
      · have h1 : (L / (q * q) + 1) * (q * q) > L :=
          (Nat.lt_mul_div_succ _ hqq0).trans_eq (mul_comm _ _)
        have h2 : (U / (q * q)) * (q * q) ≤ U := Nat.div_mul_le_self _ _
        let d := U / (q * q) - L / (q * q) - 1
        have hd_eq : U / (q * q) = L / (q * q) + 1 + d := by omega
        have h3 : d * (q * q) < U - L := by
          rw [hd_eq] at h2
          exact Nat.lt_sub_of_add_lt (by nlinarith)
        have h5 : d < (U - L) / (q * q) + 1 :=
          Nat.lt_of_mul_lt_mul_right (h3.trans ((Nat.lt_mul_div_succ (U - L) hqq0).trans_eq (mul_comm _ _)))
        omega
    have hreal : (((Finset.Ioc L U).filter (fun n => q * q ∣ n)).card : ℝ) ≤
        (((U - L) / (q * q) : ℕ) : ℝ) + 1 := by
      have : ((Finset.Ioc L U).filter (fun n => q * q ∣ n)).card ≤ (U - L) / (q * q) + 1 := hbij.trans hsub_le
      exact_mod_cast this
    have hdiv : (((U - L) / (q * q) : ℕ) : ℝ) ≤ ((U - L : ℕ) : ℝ) / ((q : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : ((U - L) / (q * q) : ℕ) * (q * q) ≤ U - L := Nat.div_mul_le_self _ _
      exact_mod_cast (by simpa [sq, mul_assoc] using hmul : ((U - L) / (q * q) : ℕ) * q ^ 2 ≤ U - L)
    linarith
  refine (Finset.sum_le_sum hq_bd).trans ?_
  rw [Finset.sum_add_distrib, Nat.cast_sub hLU]
  have hsum1 : ∑ q ∈ Finset.Icc P2 (Nat.sqrt U), ((U : ℝ) - (L : ℝ)) / ((q : ℝ) ^ 2) ≤
      ((U : ℝ) - (L : ℝ)) / ((P2 - 1 : ℕ) : ℝ) := by
    have hrew : ∀ q ∈ Finset.Icc P2 (Nat.sqrt U),
        ((U : ℝ) - (L : ℝ)) / ((q : ℝ) ^ 2) = ((U : ℝ) - (L : ℝ)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hUL_nn : (0 : ℝ) ≤ (U : ℝ) - (L : ℝ) := sub_nonneg.mpr (by exact_mod_cast hLU)
    set K := Nat.sqrt U
    have hsum_inv : ∑ q ∈ Finset.Icc P2 K, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((P2 - 1 : ℕ) : ℝ) := by
      by_cases hne : P2 ≤ K
      · have hpt : ∀ q ∈ Finset.Icc P2 K,
            (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ) := by
          intro q hq
          have hq5 : 5 ≤ q := hP5.trans (Finset.mem_Icc.mp hq).1
          have hqr : (5 : ℝ) ≤ q := by exact_mod_cast hq5
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          have heq : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
            field_simp [show (q : ℝ) ≠ 0 by linarith, show (q : ℝ) - 1 ≠ 0 by linarith]; ring
          rw [heq]
          exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith)) (by nlinarith)
        refine (Finset.sum_le_sum hpt).trans ?_
        have hIco : Finset.Icc P2 K = Finset.Ico P2 (K + 1) := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIco]
        have htel_gen : ∀ m : ℕ, P2 ≤ m →
            ∑ q ∈ Finset.Ico P2 (m + 1), (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) =
              1 / ((P2 - 1 : ℕ) : ℝ) - 1 / ((m : ℕ) : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp [Nat.Ico_succ_singleton]
          | succ k hk ih =>
            rw [Finset.sum_Ico_succ_top (by omega : P2 ≤ k + 1), ih]
            simp only [add_tsub_cancel_right]; ring
        rw [htel_gen K hne]
        linarith [show (0 : ℝ) ≤ 1 / ((K : ℕ) : ℝ) by positivity]
      · have : Finset.Icc P2 K = ∅ := by
          ext q; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [this, Finset.sum_empty]
        positivity
    calc ((U : ℝ) - (L : ℝ)) * ∑ q ∈ Finset.Icc P2 K, (1 : ℝ) / ((q : ℝ) ^ 2)
        ≤ ((U : ℝ) - (L : ℝ)) * (1 / ((P2 - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsum_inv hUL_nn
      _ = ((U : ℝ) - (L : ℝ)) / ((P2 - 1 : ℕ) : ℝ) := by ring
  have hsum2 : ∑ _q ∈ Finset.Icc P2 (Nat.sqrt U), (1 : ℝ) ≤ Real.sqrt (U : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    have hle1 : Nat.sqrt U + 1 - P2 ≤ Nat.sqrt U := by omega
    have hle2 : ((Nat.sqrt U : ℕ) : ℝ) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sqrt_le' U
    exact (Nat.cast_le.mpr hle1).trans hle2
  linarith [hsum1, hsum2]

private lemma squarefree_rough_sum_eq_sigma {N L U : ℕ} (hP5 : 5 ≤ P_two N) (hL2 : 2 ≤ L) (hU2N : U ≤ 2 * N)
    (f : ℕ → ℝ) :
    ∑ n ∈ (Finset.Ioc L U).filter (fun n =>
        Nat.Coprime n 6 ∧ Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n), f n =
      ∑ m ∈ S_m N, ∑ p ∈ (Finset.Ioc (max (L / m) (L_m N m)) (U / m)).filter Nat.Prime, f (m * p) := by
  let T := (S_m N).sigma fun m => (Finset.Ioc (max (L / m) (L_m N m)) (U / m)).filter Nat.Prime
  have hT : ∑ m ∈ S_m N, ∑ p ∈ (Finset.Ioc (max (L / m) (L_m N m)) (U / m)).filter Nat.Prime, f (m * p) =
      ∑ x ∈ T, f (x.1 * x.2) := by
    rw [Finset.sum_sigma']
  rw [hT]
  refine Finset.sum_bij (fun n hn => ⟨n / n.primeFactors.max' (by
    have hnf := hn; simp only [Finset.mem_filter, Finset.mem_Ioc] at hnf
    exact Nat.nonempty_primeFactors.mpr (by omega)),
    n.primeFactors.max' (by
      have hnf := hn; simp only [Finset.mem_filter, Finset.mem_Ioc] at hnf
      exact Nat.nonempty_primeFactors.mpr (by omega))⟩) ?_ ?_ ?_ ?_
  · intro n hn
    have hnf := hn
    simp only [Finset.mem_filter] at hnf
    have hni := Finset.mem_Ioc.mp hnf.1
    have hn_gt1 : 1 < n := by omega
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn_gt1
    let p := n.primeFactors.max' hne
    have hp_mem : p ∈ n.primeFactors := Finset.max'_mem _ hne
    have hp_pr : Nat.Prime p := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp5 : 5 ≤ p := by
      have hp2 : p ≠ 2 := fun h => by
        rw [h] at hp_dvd
        exact absurd (Nat.dvd_gcd hp_dvd (by decide : 2 ∣ 6)) (by rw [hnf.2.1]; decide)
      have hp3 : p ≠ 3 := fun h => by
        rw [h] at hp_dvd
        exact absurd (Nat.dvd_gcd hp_dvd (by decide : 3 ∣ 6)) (by rw [hnf.2.1]; decide)
      have hp4 : p ≠ 4 := fun h => by rw [h] at hp_pr; norm_num at hp_pr
      have h2p := hp_pr.two_le; omega
    have hp_P2 : P_two N ≤ p := by
      by_contra hc
      exact hnf.2.2.2 p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, by omega⟩, hp_pr⟩) hp_dvd
    let m := n / p
    have hm_mul : m * p = n := Nat.div_mul_cancel hp_dvd
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pr.pos
    have hm_ub : m ≤ 2 * N / (P_two N - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < P_two N - 1)]
      calc m * (P_two N - 1) ≤ m * p := Nat.mul_le_mul_left m (by omega)
        _ = n := hm_mul
        _ ≤ 2 * N := hni.2.trans hU2N
    have hm_cop : Nat.Coprime m 6 := hnf.2.1.coprime_dvd_left (Nat.div_dvd_of_dvd hp_dvd)
    have hm_sq : Squarefree m := hnf.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
    have hm_pf : ∀ q ∈ m.primeFactors, P_two N ≤ q := by
      intro q hq
      have hqm := Nat.mem_primeFactors.mp hq
      have hqn : q ∣ n := hqm.2.1.trans (Nat.div_dvd_of_dvd hp_dvd)
      have hq5 : 5 ≤ q := by
        have hq2 : q ≠ 2 := fun h => by
          rw [h] at hqn
          exact absurd (Nat.dvd_gcd hqn (by decide : 2 ∣ 6)) (by rw [hnf.2.1]; decide)
        have hq3 : q ≠ 3 := fun h => by
          rw [h] at hqn
          exact absurd (Nat.dvd_gcd hqn (by decide : 3 ∣ 6)) (by rw [hnf.2.1]; decide)
        have hq4 : q ≠ 4 := fun h => by rw [h] at hqm; norm_num at hqm
        have h2q := hqm.1.two_le; omega
      by_contra hc
      exact hnf.2.2.2 q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq5, by omega⟩, hqm.1⟩) hqn
    have hm_mem : m ∈ S_m N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_ub⟩, hm_cop, hm_sq, hm_pf⟩
    have hp_not_m : ¬ p ∣ m := by
      intro hpm
      have hpp : p * p ∣ n := by
        rw [← hm_mul]; exact mul_dvd_mul_right hpm p
      exact (Nat.squarefree_iff_prime_squarefree.mp hnf.2.2.1 p hp_pr) hpp
    have hLm_lt : L_m N m < p := by
      dsimp [L_m]
      split_ifs with hne_m
      · let q := m.primeFactors.max' hne_m
        have hqm := Nat.mem_primeFactors.mp (Finset.max'_mem _ hne_m)
        have hqn : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨hqm.1, hqm.2.1.trans (Nat.div_dvd_of_dvd hp_dvd), by omega⟩
        have hle : q ≤ p := Finset.le_max' _ q hqn
        have hne_qp : q ≠ p := fun heq => hp_not_m (heq ▸ hqm.2.1)
        omega
      · omega
    refine Finset.mem_sigma.mpr ⟨hm_mem, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp_pr⟩⟩
    · refine max_lt ?_ hLm_lt
      rw [Nat.div_lt_iff_lt_mul hm_pos]
      rw [mul_comm]; exact hm_mul.symm ▸ hni.1
    · rw [Nat.le_div_iff_mul_le hm_pos]
      rw [mul_comm]; exact hm_mul.symm ▸ hni.2
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1f := hn₁; simp only [Finset.mem_filter, Finset.mem_Ioc] at h1f
    have h2f := hn₂; simp only [Finset.mem_filter, Finset.mem_Ioc] at h2f
    have h1 := h1f.1.1
    have h2 := h2f.1.1
    have hne1 : n₁.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hne2 : n₂.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hd1 : (n₁.primeFactors.max' hne1) ∣ n₁ := Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ hne1)
    have hd2 : (n₂.primeFactors.max' hne2) ∣ n₂ := Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ hne2)
    have hp_eq : n₁.primeFactors.max' hne1 = n₂.primeFactors.max' hne2 := congrArg Sigma.snd heq
    have hm_eq : n₁ / n₁.primeFactors.max' hne1 = n₂ / n₂.primeFactors.max' hne2 := by
      have := congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => x.1) heq
      simpa using this
    rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hm_eq, hp_eq]
  · intro ⟨m, p⟩ hmp
    rcases Finset.mem_sigma.mp hmp with ⟨hm, hp⟩
    have hm_f := Finset.mem_filter.mp hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_f.1).1
    have hp_f := Finset.mem_filter.mp hp
    have hp_ioc := Finset.mem_Ioc.mp hp_f.1
    have hp_pr := hp_f.2
    have hLm_lt : L_m N m < p := lt_of_le_of_lt (le_max_right _ _) hp_ioc.1
    have hp_P2 : P_two N ≤ p := by
      have hLm_ge := L_m_ge hm
      have hlt : P_two N - 1 < p := lt_of_le_of_lt hLm_ge hLm_lt
      have hP1 : 1 ≤ P_two N := by omega
      rw [← Nat.sub_add_cancel hP1]
      exact hlt
    have hLp : L < m * p := by
      have hdiv : L / m < p := lt_of_le_of_lt (le_max_left _ _) hp_ioc.1
      rw [Nat.div_lt_iff_lt_mul hm1] at hdiv
      simpa [mul_comm] using hdiv
    have hpU : m * p ≤ U := by
      have hdiv : p ≤ U / m := hp_ioc.2
      rw [Nat.le_div_iff_mul_le hm1] at hdiv
      simpa [mul_comm] using hdiv
    have hcop6 : Nat.Coprime (m * p) 6 := by
      refine hm_f.2.1.mul_left ?_
      exact (hp_pr.coprime_iff_not_dvd).mpr fun hd => by
        have hle6 : p ≤ 6 := Nat.le_of_dvd (by decide) hd
        rcases (by omega : p = 5 ∨ p = 6) with rfl | rfl
        · norm_num at hd
        · norm_num at hp_pr
    have hp_not_m : ¬ p ∣ m := by
      intro hpm
      have hpm_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hpm, by omega⟩
      have hne_m : m.primeFactors.Nonempty := ⟨p, hpm_mem⟩
      have hle : p ≤ m.primeFactors.max' hne_m := Finset.le_max' _ p hpm_mem
      have hL : L_m N m = m.primeFactors.max' hne_m := by simp [L_m, hne_m]
      omega
    have hsq : Squarefree (m * p) :=
      (Nat.squarefree_mul (hp_pr.coprime_iff_not_dvd.mpr hp_not_m).symm).mpr ⟨hm_f.2.2.1, hp_pr.squarefree⟩
    have hrough : ∀ r ∈ primes5 (P_two N - 1), ¬ r ∣ m * p := by
      intro r hr hr_dvd
      have hrf := primes5_prime hr
      have hrf_u := hrf.2.2
      have hm_pf := hm_f.2.2.2
      dsimp only at hm_pf
      rcases hrf.1.dvd_mul.mp hr_dvd with hrm | hrp
      · have hge := hm_pf r (Nat.mem_primeFactors.mpr ⟨hrf.1, hrm, by omega⟩)
        omega
      · have hrp_eq := (Nat.prime_dvd_prime_iff_eq hrf.1 hp_pr).mp hrp
        dsimp only at hrp_eq
        omega
    have hn_mem : m * p ∈ (Finset.Ioc L U).filter (fun n =>
        Nat.Coprime n 6 ∧ Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n) := by
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hLp, hpU⟩, hcop6, hsq, hrough⟩
    refine ⟨m * p, hn_mem, ?_⟩
    have hne : (m * p).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by nlinarith)
    have hmax : (m * p).primeFactors.max' hne = p := by
      refine le_antisymm ?_ (Finset.le_max' _ p (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_left p m, by nlinarith⟩))
      refine Finset.max'_le _ _ _ fun q hq => ?_
      have hqm := Nat.mem_primeFactors.mp hq
      rcases hqm.1.dvd_mul.mp hqm.2.1 with hqm_d | hqp_d
      · have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqm.1, hqm_d, by omega⟩
        have hne_m : m.primeFactors.Nonempty := ⟨q, hq_mem⟩
        have hL : L_m N m = m.primeFactors.max' hne_m := by simp [L_m, hne_m]
        have : q ≤ L_m N m := hL ▸ Finset.le_max' _ q hq_mem
        omega
      · exact (Nat.prime_dvd_prime_iff_eq hqm.1 hp_pr).mp hqp_d |>.le
    ext <;> simp [hmax, Nat.mul_div_cancel _ hp_pr.pos]
  · intro n hn
    have hnf := hn; simp only [Finset.mem_filter, Finset.mem_Ioc] at hnf
    have h1 := hnf.1.1
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hd : n.primeFactors.max' hne ∣ n := Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ hne)
    rw [Nat.div_mul_cancel hd]

private lemma squarefree_composite_omega_id {N n : ℕ} (hP5 : 5 ≤ P_two N)
    (hsq : Squarefree n) (hn_comp : ¬Nat.Prime n) (hn1 : 1 < n)
    (hcop : Nat.Coprime n 6) (hrough : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n) (hnU : n ≤ 2 * N) :
    (∑ m ∈ S_m N with 1 < m, ∑ p ∈ (Finset.Icc (P_two N) (2 * N / (P_two N - 1))).filter Nat.Prime,
        if m * p = n then 1 / ((m.primeFactors.card : ℝ) + 1) else 0) = 1 := by
  have hcard_pos : 0 < n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn1)
  have hrew : ∀ p ∈ n.primeFactors,
      (n / p).primeFactors.card + 1 = n.primeFactors.card := by
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hndiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm.2.1) hpm.1.pos
    have hp_not : ¬ p ∣ n / p := fun h =>
      (Nat.squarefree_iff_prime_squarefree.mp hsq p hpm.1) (by rw [← Nat.div_mul_cancel hpm.2.1]; exact mul_dvd_mul_right h p)
    have hpf_eq : n.primeFactors = insert p (n / p).primeFactors := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hqn, _⟩
        by_cases hqp : q = p
        · exact Or.inl hqp
        · refine Or.inr ⟨hq, ?_, hndiv_pos.ne'⟩
          rw [← Nat.div_mul_cancel hpm.2.1] at hqn
          exact (hq.dvd_mul.mp hqn).resolve_right fun h =>
            hqp ((Nat.prime_dvd_prime_iff_eq hq hpm.1).mp h)
      · rintro (rfl | ⟨hq, hqd, _⟩)
        · exact ⟨hpm.1, hpm.2.1, by omega⟩
        · exact ⟨hq, hqd.trans (Nat.div_dvd_of_dvd hpm.2.1), by omega⟩
    rw [hpf_eq, Finset.card_insert_of_notMem fun h => hp_not (Nat.dvd_of_mem_primeFactors h)]
  have hmem_pair : ∀ p ∈ n.primeFactors,
      (n / p) ∈ (S_m N).filter (fun m => 1 < m) ∧
      p ∈ (Finset.Icc (P_two N) (2 * N / (P_two N - 1))).filter Nat.Prime := by
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hp5 : 5 ≤ p := prime_coprime6_ge_five hpm.1 (hcop.coprime_dvd_left hpm.2.1)
    have hpP : P_two N ≤ p := by
      by_contra hc
      exact hrough p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, by omega⟩, hpm.1⟩) hpm.2.1
    let m := n / p
    have hm_gt1 : 1 < m := by
      by_contra hc
      have hm1 : m = 1 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hpm.2.1) hpm.1.pos; omega
      have hnp : n = p := by
        rw [← Nat.div_mul_cancel hpm.2.1]; change m * p = p; rw [hm1, one_mul]
      exact hn_comp (hnp ▸ hpm.1)
    have hm_ub : m ≤ 2 * N / (P_two N - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < P_two N - 1)]
      calc m * (P_two N - 1) ≤ m * p := Nat.mul_le_mul_left _ (by omega)
        _ = n := Nat.div_mul_cancel hpm.2.1
        _ ≤ 2 * N := hnU
    have hm_cop : Nat.Coprime m 6 := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpm.2.1)
    have hm_sq : Squarefree m := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpm.2.1)
    have hm_pf : ∀ q ∈ m.primeFactors, P_two N ≤ q := by
      intro q hq
      have hqm := Nat.mem_primeFactors.mp hq
      have hqn : q ∣ n := hqm.2.1.trans (Nat.div_dvd_of_dvd hpm.2.1)
      have hq5 : 5 ≤ q := prime_coprime6_ge_five hqm.1 (hcop.coprime_dvd_left hqn)
      by_contra hc
      exact hrough q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq5, by omega⟩, hqm.1⟩) hqn
    have hm_S : m ∈ S_m N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm_ub⟩, hm_cop, hm_sq, hm_pf⟩
    obtain ⟨q₀, hq0_pr, hq0_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hq0_P : P_two N ≤ q₀ := hm_pf q₀ (Nat.mem_primeFactors.mpr ⟨hq0_pr, hq0_dvd, by omega⟩)
    have hm_ge_P : P_two N ≤ m := hq0_P.trans (Nat.le_of_dvd (by omega) hq0_dvd)
    have hp_ub : p ≤ 2 * N / (P_two N - 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < P_two N - 1)]
      calc p * (P_two N - 1) ≤ p * m := Nat.mul_le_mul_left _ (by omega)
        _ = m * p := mul_comm _ _
        _ = n := Nat.div_mul_cancel hpm.2.1
        _ ≤ 2 * N := hnU
    exact ⟨Finset.mem_filter.mpr ⟨hm_S, hm_gt1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP, hp_ub⟩, hpm.1⟩⟩
  rw [Finset.sum_comm]
  have houter : ∀ p ∈ (Finset.Icc (P_two N) (2 * N / (P_two N - 1))).filter Nat.Prime,
      (∑ m ∈ S_m N with 1 < m, if m * p = n then 1 / ((m.primeFactors.card : ℝ) + 1) else 0) =
      if p ∈ n.primeFactors then 1 / (n.primeFactors.card : ℝ) else 0 := by
    intro p hp
    have hp_pr := (Finset.mem_filter.mp hp).2
    by_cases hpn : p ∈ n.primeFactors
    · simp only [hpn, ↓reduceIte]
      have hnp_mem := (hmem_pair p hpn).1
      rw [Finset.sum_eq_single (n / p)]
      · simp only [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hpn), ↓reduceIte]
        congr 1; exact_mod_cast hrew p hpn
      · intro m _ hmne
        have heq_neg : ¬ (m * p = n) := fun heq => hmne (by rw [← heq, Nat.mul_div_cancel _ hp_pr.pos])
        simp only [heq_neg, ↓reduceIte]
      · intro hnot; exact absurd hnp_mem hnot
    · simp only [hpn, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ => ?_
      have heq_neg : ¬ (m * p = n) := fun heq => hpn (Nat.mem_primeFactors.mpr ⟨hp_pr, heq ▸ dvd_mul_left p m, by omega⟩)
      simp only [heq_neg, ↓reduceIte]
  rw [Finset.sum_congr rfl houter]
  have hsub : n.primeFactors ⊆ (Finset.Icc (P_two N) (2 * N / (P_two N - 1))).filter Nat.Prime :=
    fun p hp => (hmem_pair p hp).2
  have heq_pf : ((Finset.Icc (P_two N) (2 * N / (P_two N - 1))).filter Nat.Prime).filter
      (fun p => p ∈ n.primeFactors) = n.primeFactors := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨⟨(Finset.mem_filter.mp (hsub h)).1, (Finset.mem_filter.mp (hsub h)).2⟩, h⟩⟩
  rw [← Finset.sum_filter, heq_pf, Finset.sum_const, nsmul_eq_mul]
  have hcnz : (n.primeFactors.card : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  field_simp [hcnz]

private lemma elem_le_sum_pow_div_fact {α : Type*} [DecidableEq α]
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
        have hin : ∀ x ∈ u, f x * ∏ y ∈ u.erase x, f y = ∏ y ∈ u, f y := fun x hx =>
          Finset.mul_prod_erase u f hx
        rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hu).2]
      have hrhs : (∑ x ∈ s, f x) * ∑ v ∈ s.powersetCard k, ∏ y ∈ v, f y =
          ∑ x ∈ s, ∑ v ∈ s.powersetCard k, f x * ∏ y ∈ v, f y := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      rw [hlhs, hrhs]
      have hsub_tot : ∑ u ∈ s.powersetCard (k + 1), ∑ x ∈ u, (f x * ∏ y ∈ u.erase x, f y) ≤
          ∑ x ∈ s, ∑ v ∈ s.powersetCard k with x ∉ v, f x * ∏ y ∈ v, f y := by
        have hswap : ∑ x ∈ s, ∑ v ∈ s.powersetCard k with x ∉ v, f x * ∏ y ∈ v, f y =
            ∑ u ∈ s.powersetCard (k + 1), ∑ x ∈ u, (f x * ∏ y ∈ u.erase x, f y) := by
          let P1 := (s.powersetCard (k + 1)).sigma fun u => u
          let P2 := s.sigma fun x => (s.powersetCard k).filter fun v => x ∉ v
          have hbij := Finset.sum_bij (s := P1) (t := P2)
            (f := fun p => f p.2 * ∏ y ∈ p.1.erase p.2, f y)
            (g := fun q => f q.1 * ∏ y ∈ q.2, f y)
            (fun p _ => ⟨p.2, p.1.erase p.2⟩)
            (fun ⟨u, x⟩ hp => by
              have hu := Finset.mem_sigma.mp hp
              have hu_pc := Finset.mem_powersetCard.mp hu.1
              refine Finset.mem_sigma.mpr ⟨hu_pc.1 hu.2, Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset x u).trans hu_pc.1, ?_⟩, Finset.notMem_erase x u⟩⟩
              rw [Finset.card_erase_of_mem hu.2, hu_pc.2]; omega)
            (fun ⟨u₁, x₁⟩ h1 ⟨u₂, x₂⟩ h2 heq => by
              have hx : x₁ = x₂ := congrArg Sigma.fst heq
              subst hx
              have her : u₁.erase x₁ = u₂.erase x₁ := by
                have := congrArg Sigma.snd heq; simpa using this
              have hx1 : x₁ ∈ u₁ := (Finset.mem_sigma.mp h1).2
              have hx2 : x₁ ∈ u₂ := (Finset.mem_sigma.mp h2).2
              have hu : u₁ = u₂ := by rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, her]
              subst hu; rfl)
            (fun ⟨x, v⟩ hq => by
              have hqf := Finset.mem_sigma.mp hq
              have hv := Finset.mem_filter.mp hqf.2
              have hv_pc := Finset.mem_powersetCard.mp hv.1
              refine ⟨⟨insert x v, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset_iff.mpr ⟨hqf.1, hv_pc.1⟩, ?_⟩, Finset.mem_insert_self x v⟩, ?_⟩
              · rw [Finset.card_insert_of_notMem hv.2, hv_pc.2]
              · simp [Finset.erase_insert hv.2])
            (fun ⟨_, _⟩ _ => rfl)
          have hP1 : ∑ x ∈ P1, f x.2 * ∏ y ∈ x.1.erase x.2, f y =
              ∑ u ∈ s.powersetCard (k + 1), ∑ x ∈ u, (f x * ∏ y ∈ u.erase x, f y) := by
            rw [Finset.sum_sigma']
          have hP2 : ∑ x ∈ P2, f x.1 * ∏ y ∈ x.2, f y =
              ∑ x ∈ s, ∑ v ∈ s.powersetCard k with x ∉ v, f x * ∏ y ∈ v, f y := by
            rw [Finset.sum_sigma']
          exact hP2.symm.trans (hbij.symm.trans hP1)
        rw [hswap]
      refine hsub_tot.trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun v hv _ =>
          mul_nonneg (hf x hx) (Finset.prod_nonneg fun y hy => hf y ((Finset.mem_powersetCard.mp hv).1 hy)))
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ', le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
    have h1 : (∑ x ∈ s, f x) * ErdosStraus.RoughEstimates.elementary s f k * (k.factorial : ℝ) ≤
        (∑ x ∈ s, f x) * (∑ x ∈ s, f x) ^ k := by
      have hfac_pos : (0 : ℝ) < k.factorial := by positivity
      calc (∑ x ∈ s, f x) * ErdosStraus.RoughEstimates.elementary s f k * (k.factorial : ℝ)
          ≤ (∑ x ∈ s, f x) * ((∑ x ∈ s, f x) ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (∑ x ∈ s, f x) * (∑ x ∈ s, f x) ^ k := by field_simp [hfac_pos.ne']
    calc ErdosStraus.RoughEstimates.elementary s f (k + 1) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
        = (((k + 1 : ℕ) : ℝ) * ErdosStraus.RoughEstimates.elementary s f (k + 1)) * (k.factorial : ℝ) := by ring
      _ ≤ ((∑ x ∈ s, f x) * ErdosStraus.RoughEstimates.elementary s f k) * (k.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ (∑ x ∈ s, f x) * (∑ x ∈ s, f x) ^ k := h1

private lemma card_Ioc_coprime6_dvd (a b d : ℕ) (hab : a ≤ b) (hd0 : 0 < d) (hd6 : Nat.Coprime d 6) :
    (b - a : ℝ) / (3 * (d : ℝ)) - 4 ≤
        (((Finset.Ioc a b).filter (fun n => Nat.Coprime n 6 ∧ d ∣ n)).card : ℝ) ∧
      (((Finset.Ioc a b).filter (fun n => Nat.Coprime n 6 ∧ d ∣ n)).card : ℝ) ≤
        (b - a : ℝ) / (3 * (d : ℝ)) + 4 := by
  have hbij : ((Finset.Ioc a b).filter (fun n => Nat.Coprime n 6 ∧ d ∣ n)).card =
      ((Finset.Ioc (a / d) (b / d)).filter (fun k => Nat.Coprime k 6)).card := by
    refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
    · intro n hn
      have hnf := Finset.mem_filter.mp hn
      have hni := Finset.mem_Ioc.mp hnf.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hni.2⟩,
        hnf.2.1.coprime_dvd_left (Nat.div_dvd_of_dvd hnf.2.2)⟩
      rw [Nat.div_lt_iff_lt_mul hd0, Nat.div_mul_cancel hnf.2.2]
      exact hni.1
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hn₁).2.2,
        ← Nat.div_mul_cancel (Finset.mem_filter.mp hn₂).2.2, heq]
    · intro k hk
      have hkf := Finset.mem_filter.mp hk
      have hki := Finset.mem_Ioc.mp hkf.1
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hd6.mul_left hkf.2, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k hd0⟩
      · have hlt := hki.1; rw [Nat.div_lt_iff_lt_mul hd0] at hlt; simpa [mul_comm] using hlt
      · have hle := hki.2; rw [Nat.le_div_iff_mul_le hd0] at hle; simpa [mul_comm] using hle
  rw [hbij]
  let A := a / d
  let B := b / d
  have hAB : A ≤ B := Nat.div_le_div_right hab
  have hcop_iff : ∀ k, Nat.Coprime k 6 ↔ k % 6 = 1 ∨ k % 6 = 5 := fun k => by
    have h6 : k.Coprime 6 ↔ (k % 6).Coprime 6 := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, (Nat.gcd_rec 6 k).symm, Nat.gcd_comm 6 k]
    rw [h6]
    have hk6 : k % 6 < 6 := Nat.mod_lt k (by decide)
    interval_cases k % 6 <;> decide
  have hpart : (Finset.Ioc A B).filter (fun k => Nat.Coprime k 6) =
      ((Finset.Ioc A B).filter (fun k => k % 6 = 1)) ∪
      ((Finset.Ioc A B).filter (fun k => k % 6 = 5)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, hcop_iff]; tauto
  have hdisj : Disjoint ((Finset.Ioc A B).filter (fun k => k % 6 = 1))
      ((Finset.Ioc A B).filter (fun k => k % 6 = 5)) :=
    Finset.disjoint_left.mpr fun k h1 h2 => by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hmod_bnds : ∀ r : ℕ, r < 6 →
      (B - A) / 6 ≤ ((Finset.Ioc A B).filter (fun k => k % 6 = r)).card ∧
      ((Finset.Ioc A B).filter (fun k => k % 6 = r)).card ≤ (B - A) / 6 + 1 := by
    intro r hr
    let q := (B - A) / 6
    have hq_le : A + 6 * q ≤ B := by omega
    have hB_lt : B < A + 6 * (q + 1) := by omega
    have hcnt : ∀ t : ℕ, ((Finset.Ioc A (A + 6 * t)).filter (fun k => k % 6 = r)).card = t := by
      intro t
      induction t with
      | zero => simp; omega
      | succ t ih =>
        have hstep : Finset.Ioc A (A + 6 * (t + 1)) =
            Finset.Ioc A (A + 6 * t) ∪ Finset.Ioc (A + 6 * t) (A + 6 * t + 6) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        have hdisj_s : Disjoint (Finset.Ioc A (A + 6 * t)) (Finset.Ioc (A + 6 * t) (A + 6 * t + 6)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        rw [show A + 6 * (t + 1) = A + 6 * t + 6 by ring] at *
        rw [hstep, Finset.filter_union, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_s), ih]
        congr 1
        let k₀ := A + 6 * t + 1 + ((r + 6 - (A + 6 * t + 1) % 6) % 6)
        have hk0_mem : k₀ ∈ (Finset.Ioc (A + 6 * t) (A + 6 * t + 6)).filter (fun k => k % 6 = r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        rw [Finset.card_eq_one]
        refine ⟨k₀, ?_⟩
        ext x; simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hxr⟩; omega
        · rintro rfl; exact ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hk0_mem).1), (Finset.mem_filter.mp hk0_mem).2⟩
    have hsub1 : (Finset.Ioc A (A + 6 * q)).filter (fun k => k % 6 = r) ⊆
        (Finset.Ioc A B).filter (fun k => k % 6 = r) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hq_le)
    have hsub2 : (Finset.Ioc A B).filter (fun k => k % 6 = r) ⊆
        (Finset.Ioc A (A + 6 * (q + 1))).filter (fun k => k % 6 = r) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hB_lt.le)
    have hcnt_q := hcnt q; dsimp only [q] at hcnt_q
    have hcnt_qp := hcnt (q + 1); dsimp only [q] at hcnt_qp
    exact ⟨hcnt_q ▸ Finset.card_le_card hsub1, hcnt_qp ▸ Finset.card_le_card hsub2⟩
  have h1 := hmod_bnds 1 (by decide)
  have h5 := hmod_bnds 5 (by decide)
  have hAB_r : (b - a : ℝ) / (d : ℝ) - 1 ≤ (B - A : ℝ) ∧ (B - A : ℝ) ≤ (b - a : ℝ) / (d : ℝ) + 1 := by
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    have hA1 : (a : ℝ) / d - 1 < (A : ℝ) := by
      have : a < (A + 1) * d := (Nat.lt_mul_div_succ a hd0).trans_eq (mul_comm _ _)
      have : (a : ℝ) < ((A : ℝ) + 1) * d := by exact_mod_cast this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdr]; linarith
    have hA2 : (A : ℝ) ≤ (a : ℝ) / d := by
      rw [le_div_iff₀ hdr]; exact_mod_cast Nat.div_mul_le_self a d
    have hB1 : (b : ℝ) / d - 1 < (B : ℝ) := by
      have : b < (B + 1) * d := (Nat.lt_mul_div_succ b hd0).trans_eq (mul_comm _ _)
      have : (b : ℝ) < ((B : ℝ) + 1) * d := by exact_mod_cast this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdr]; linarith
    have hB2 : (B : ℝ) ≤ (b : ℝ) / d := by
      rw [le_div_iff₀ hdr]; exact_mod_cast Nat.div_mul_le_self b d
    constructor <;> linarith [show ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) from Nat.cast_sub hAB,
      show (b - a : ℝ) / d = (b : ℝ) / d - (a : ℝ) / d from by ring]
  have hnat_l : 2 * ((B - A) / 6) ≤ ((Finset.Ioc A B).filter (fun k => k % 6 = 1)).card +
      ((Finset.Ioc A B).filter (fun k => k % 6 = 5)).card := by omega
  have hnat_u : ((Finset.Ioc A B).filter (fun k => k % 6 = 1)).card +
      ((Finset.Ioc A B).filter (fun k => k % 6 = 5)).card ≤ 2 * ((B - A) / 6) + 2 := by omega
  have hl_r : (2 : ℝ) * (((B - A) / 6 : ℕ) : ℝ) ≤
      (((Finset.Ioc A B).filter (fun k => k % 6 = 1)).card : ℝ) +
        (((Finset.Ioc A B).filter (fun k => k % 6 = 5)).card : ℝ) := by
    exact_mod_cast hnat_l
  have hu_r : (((Finset.Ioc A B).filter (fun k => k % 6 = 1)).card : ℝ) +
        (((Finset.Ioc A B).filter (fun k => k % 6 = 5)).card : ℝ) ≤
      (2 : ℝ) * (((B - A) / 6 : ℕ) : ℝ) + 2 := by
    exact_mod_cast hnat_u
  have hdiv3 : (b - a : ℝ) / (3 * (d : ℝ)) = (1 / 3 : ℝ) * ((b - a : ℝ) / (d : ℝ)) := by ring
  rw [hdiv3]
  have hm' : ((B - A : ℝ) - 5) / 6 ≤ (((B - A) / 6 : ℕ) : ℝ) ∧ (((B - A) / 6 : ℕ) : ℝ) ≤ (B - A : ℝ) / 6 := by
    have hm : ((B - A) / 6 : ℕ) * 6 ≤ B - A ∧ B - A < ((B - A) / 6 + 1) * 6 :=
      ⟨Nat.div_mul_le_self _ _, (Nat.lt_mul_div_succ (B - A) (by decide : 0 < 6)).trans_eq (mul_comm _ _)⟩
    have hm1 : (((B - A) / 6 : ℕ) : ℝ) * 6 ≤ (B - A : ℝ) := by exact_mod_cast hm.1
    have hm2' : B - A + 1 ≤ ((B - A) / 6 + 1) * 6 := hm.2
    have hm2 : (B - A : ℝ) + 1 ≤ ((((B - A) / 6 : ℕ) : ℝ) + 1) * 6 := by exact_mod_cast hm2'
    constructor <;> linarith
  rw [Nat.cast_add]
  constructor <;> linarith [hAB_r.1, hAB_r.2, hm'.1, hm'.2, hl_r, hu_r]

private lemma bp_two_ind_lt_interval_bounds (N a b : ℕ) (hab : a ≤ b) :
    let bp := bp_two N
    ((b - a : ℝ) / 3) * (modelNorm5 (P_two N - 1))⁻¹ * (1 - bp.e_tail) -
        (8 * (Fintype.card bp.ι : ℝ) + 4) *
          ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) ≤
      ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n 6), ind_lt 5 (P_two N) n ∧
    ∑ n ∈ (Finset.Ioc a b).filter (fun n => Nat.Coprime n 6), ind_lt 5 (P_two N) n ≤
      ((b - a : ℝ) / 3) * (modelNorm5 (P_two N - 1))⁻¹ * Real.exp bp.e_tail +
        4 * (ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i)).card := by
  intro bp
  let S_n := (Finset.Ioc a b).filter (fun n => Nat.Coprime n 6)
  have hP5 : 5 ≤ P_two N := le_max_left 5 _
  have hS_U : ∑ n ∈ S_n, ind_lt 5 (P_two N) n ≤ ∑ n ∈ S_n, brunU_part bp n :=
    Finset.sum_le_sum fun n _ => ind_lt_le_brunU_part bp n
  have hL_S : ∑ n ∈ S_n, brunL_part bp n ≤ ∑ n ∈ S_n, ind_lt 5 (P_two N) n :=
    Finset.sum_le_sum fun n _ => brunL_part_le_ind_lt bp n
  let I_fn : bp.ι → ℝ := fun i => ∏ p ∈ bp.P i, (1 - (1 : ℝ) / p)
  let T_fn : bp.ι → ℝ := fun i => ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => (1 : ℝ) / p) (2 * bp.r i)
  let E_fn : bp.ι → ℝ := fun i => ErdosStraus.RoughEstimates.elementary (bp.P i) (fun p => (1 : ℝ) / p) (2 * bp.r i + 1)
  have hI_pos : ∀ i, 0 < I_fn i := fun i => Finset.prod_pos fun p hp => by
    have : 5 ≤ p := (bp.hprime i p hp).2.2.2
    have : (5 : ℝ) ≤ p := by exact_mod_cast this
    linarith [show (1 : ℝ) / p ≤ 1 / 5 by exact one_div_le_one_div_of_le (by norm_num) this]
  have hbon : ∀ i, I_fn i ≤ T_fn i ∧ T_fn i ≤ I_fn i + E_fn i := fun i => by
    have hb := ErdosStraus.RoughEstimates.bonferroni (bp.P i) (fun p => (1 : ℝ) / p)
      (fun p hp => ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by have := (bp.hprime i p hp).2.2.2; omega : 1 ≤ p)) (by positivity)⟩)
      (2 * bp.r i)
    simp only [pow_mul, neg_one_sq, one_pow, one_mul] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hE_sum : ∑ i, E_fn i / I_fn i ≤ bp.e_tail := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans bp.htail
    refine div_le_div_of_nonneg_right ?_ (hI_pos i).le
    exact elem_le_sum_pow_div_fact (bp.P i) (fun p => (1 : ℝ) / p) (fun _ _ => by positivity) (2 * bp.r i + 1)
  have hprod_I : ∏ i, I_fn i = (modelNorm5 (P_two N - 1))⁻¹ := by
    rw [modelNorm5, inv_inv]
    have huniv : primes5 (P_two N - 1) = Finset.univ.biUnion bp.P := by
      ext p; simp only [primes5, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hp5, hpP⟩, hpr⟩
        exact bp.hcover p (Finset.mem_Ico.mpr ⟨hp5, by omega⟩) hpr
      · rintro ⟨i, hi⟩
        have hm := bp.hprime i p hi
        exact ⟨⟨hm.2.1, by omega⟩, hm.1⟩
    rw [huniv, Finset.prod_biUnion (fun i _ j _ hij => bp.hdisj hij)]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun p _ => by rw [one_div]
  have hprod_T_ub : ∏ i, T_fn i ≤ (modelNorm5 (P_two N - 1))⁻¹ * Real.exp bp.e_tail := by
    have hpt : ∀ i, T_fn i ≤ I_fn i * Real.exp (E_fn i / I_fn i) := fun i => by
      have hIi := hI_pos i
      calc T_fn i ≤ I_fn i + E_fn i := (hbon i).2
        _ = I_fn i * (1 + E_fn i / I_fn i) := by field_simp [hIi.ne']
        _ ≤ I_fn i * Real.exp (E_fn i / I_fn i) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (E_fn i / I_fn i)]) hIi.le
    have hmn_pos : 0 ≤ (modelNorm5 (P_two N - 1))⁻¹ :=
      inv_nonneg.mpr (modelNorm5_pos (P_two N - 1)).le
    calc ∏ i, T_fn i ≤ ∏ i, (I_fn i * Real.exp (E_fn i / I_fn i)) :=
          prod_le_prod_nn Finset.univ T_fn _ (fun i _ => (hI_pos i).le.trans (hbon i).1) (fun i _ => hpt i)
      _ = (∏ i, I_fn i) * ∏ i, Real.exp (E_fn i / I_fn i) := Finset.prod_mul_distrib
      _ = (modelNorm5 (P_two N - 1))⁻¹ * Real.exp (∑ i, E_fn i / I_fn i) := by
          rw [hprod_I, Real.exp_sum]
      _ ≤ (modelNorm5 (P_two N - 1))⁻¹ * Real.exp bp.e_tail :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE_sum) hmn_pos
  -- Helper: expand `∏ i, truncation (bp.P i) (fun p => if p ∣ n then 1 else 0) (M i)` as `∑ f ∈ choices bp.P M`
  have hexpand_prod : ∀ (M : bp.ι → ℕ) (n : ℕ),
      (∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (M i)) =
        ∑ f ∈ ErdosStraus.BrunHooley.choices bp.P M,
          ErdosStraus.BrunHooley.sign f * (if ErdosStraus.BrunHooley.selectedProduct f ∣ n then (1 : ℝ) else 0) := by
    intro M n
    rw [ErdosStraus.BrunHooley.prod_truncation_eq_sum_choices]
    refine Finset.sum_congr rfl fun f hf => ?_
    congr 1
    have hPr : ∀ p ∈ ErdosStraus.BrunHooley.selected f, Nat.Prime p := fun p hp => by
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      exact (bp.hprime j p ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj)).1
    have hprod_f : ∏ j, ∏ p ∈ f j, (if p ∣ n then (1 : ℝ) else 0) =
        ∏ p ∈ ErdosStraus.BrunHooley.selected f, (if p ∣ n then (1 : ℝ) else 0) := by
      symm; exact Finset.prod_biUnion fun j _ k _ hjk =>
        Finset.disjoint_left.mpr fun p hpj hpk =>
          Finset.disjoint_left.mp (bp.hdisj hjk)
            ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj)
            ((ErdosStraus.BrunHooley.mem_choices.mp hf k).1 hpk)
    rw [hprod_f]
    by_cases hd : ErdosStraus.BrunHooley.selectedProduct f ∣ n
    · simp only [hd, ↓reduceIte]
      exact Finset.prod_eq_one fun p hp => ite_eq_left_of_eq_true _ _ (eq_true ((Finset.dvd_prod_of_mem id hp).trans hd))
    · simp only [hd, ↓reduceIte]
      have hex : ∃ p ∈ ErdosStraus.BrunHooley.selected f, ¬ p ∣ n := by
        by_contra hall; push Not at hall
        have hdvd : ∀ p ∈ ErdosStraus.BrunHooley.selected f, p ∣ n := hall
        have hcop : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → (∀ p ∈ S, p ∣ n) → (∏ p ∈ S, p) ∣ n := by
          intro S hSp hSd
          induction S using Finset.induction_on with
          | empty => simp
          | @insert p s hps ih =>
            rw [Finset.prod_insert hps]
            have hp_pr := hSp p (Finset.mem_insert_self p s)
            have hcp : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp_pr (hSp q (Finset.mem_insert_of_mem hq))).mpr (fun h => hps (h ▸ hq))
            exact hcp.mul_dvd_of_dvd_of_dvd (hSd p (Finset.mem_insert_self p s))
              (ih (fun q hq => hSp q (Finset.mem_insert_of_mem hq)) (fun q hq => hSd q (Finset.mem_insert_of_mem hq)))
        exact hd (hcop _ hPr hdvd)
      obtain ⟨p, hp, hnp⟩ := hex
      exact Finset.prod_eq_zero hp (ite_eq_right_of_eq_false _ _ (eq_false hnp))
  have hexpand_inv : ∀ (M : bp.ι → ℕ),
      (∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => (1 : ℝ) / p) (M i)) =
        ∑ f ∈ ErdosStraus.BrunHooley.choices bp.P M,
          ErdosStraus.BrunHooley.sign f / (ErdosStraus.BrunHooley.selectedProduct f : ℝ) := by
    intro M
    rw [ErdosStraus.BrunHooley.prod_truncation_eq_sum_choices]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [div_eq_mul_inv]
    congr 1
    have hprod_f : ∏ j, ∏ p ∈ f j, (1 : ℝ) / p =
        ∏ p ∈ ErdosStraus.BrunHooley.selected f, (1 : ℝ) / p := by
      symm; exact Finset.prod_biUnion fun j _ k _ hjk =>
        Finset.disjoint_left.mpr fun p hpj hpk =>
          Finset.disjoint_left.mp (bp.hdisj hjk)
            ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj)
            ((ErdosStraus.BrunHooley.mem_choices.mp hf k).1 hpk)
    rw [hprod_f, ErdosStraus.BrunHooley.selectedProduct]
    simp only [one_div, Finset.prod_inv_distrib, Nat.cast_prod]
  have hM_avg : ∀ (M : bp.ι → ℕ),
      |∑ n ∈ S_n, (∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (M i)) -
        ((b - a : ℝ) / 3) * (∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => (1 : ℝ) / p) (M i))| ≤
      4 * ((ErdosStraus.BrunHooley.choices bp.P M).card : ℝ) := by
    intro M
    rw [Finset.sum_congr rfl (fun n _ => hexpand_prod M n), Finset.sum_comm, hexpand_inv M, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ f ∈ ErdosStraus.BrunHooley.choices bp.P M,
            |∑ n ∈ S_n, ErdosStraus.BrunHooley.sign f *
                (if ErdosStraus.BrunHooley.selectedProduct f ∣ n then (1 : ℝ) else 0) -
              ((b - a : ℝ) / 3) * (ErdosStraus.BrunHooley.sign f / (ErdosStraus.BrunHooley.selectedProduct f : ℝ))|
        ≤ ∑ _f ∈ ErdosStraus.BrunHooley.choices bp.P M, (4 : ℝ) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hPr : ∀ p ∈ ErdosStraus.BrunHooley.selected f, Nat.Prime p ∧ 5 ≤ p := fun p hp => by
            obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
            have hm := bp.hprime j p ((ErdosStraus.BrunHooley.mem_choices.mp hf j).1 hpj)
            exact ⟨hm.1, hm.2.2.2⟩
          have hd0 : 0 < ErdosStraus.BrunHooley.selectedProduct f := Nat.pos_of_ne_zero
            (Finset.prod_ne_zero_iff.mpr fun p hp => (hPr p hp).1.ne_zero)
          have hd6 : Nat.Coprime (ErdosStraus.BrunHooley.selectedProduct f) 6 :=
            Nat.Coprime.prod_left fun p hp => (hPr p hp).1.coprime_iff_not_dvd.mpr fun hd => by
              have hle6 : p ≤ 6 := Nat.le_of_dvd (by decide) hd
              have hge5 : 5 ≤ p := (hPr p hp).2
              have hprp : Nat.Prime p := (hPr p hp).1
              have hp56 : p = 5 ∨ p = 6 := by omega
              rcases hp56 with rfl | rfl
              · norm_num at hd
              · norm_num at hprp
          have hcard := card_Ioc_coprime6_dvd a b (ErdosStraus.BrunHooley.selectedProduct f) hab hd0 hd6
          have hsum_eq : ∑ n ∈ S_n, ErdosStraus.BrunHooley.sign f *
                (if ErdosStraus.BrunHooley.selectedProduct f ∣ n then (1 : ℝ) else 0) =
              ErdosStraus.BrunHooley.sign f *
                (((Finset.Ioc a b).filter (fun n => Nat.Coprime n 6 ∧ ErdosStraus.BrunHooley.selectedProduct f ∣ n)).card : ℝ) := by
            rw [← Finset.mul_sum]; congr 1
            rw [← Finset.sum_filter (p := fun n => ErdosStraus.BrunHooley.selectedProduct f ∣ n)]
            simp only [S_n, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_eq]
          have hfact : ErdosStraus.BrunHooley.sign f *
                (((Finset.Ioc a b).filter (fun n => Nat.Coprime n 6 ∧ ErdosStraus.BrunHooley.selectedProduct f ∣ n)).card : ℝ) -
              ((b - a : ℝ) / 3) * (ErdosStraus.BrunHooley.sign f / (ErdosStraus.BrunHooley.selectedProduct f : ℝ)) =
              ErdosStraus.BrunHooley.sign f *
                ((((Finset.Ioc a b).filter (fun n => Nat.Coprime n 6 ∧ ErdosStraus.BrunHooley.selectedProduct f ∣ n)).card : ℝ) -
                  (b - a : ℝ) / (3 * (ErdosStraus.BrunHooley.selectedProduct f : ℝ))) := by ring
          rw [hfact, abs_mul]
          have hsign1 : |ErdosStraus.BrunHooley.sign f| = 1 := by
            rw [ErdosStraus.BrunHooley.sign, Finset.abs_prod]
            exact Finset.prod_eq_one fun j _ => by rw [abs_pow, abs_neg, abs_one, one_pow]
          rw [hsign1, one_mul]
          exact abs_le.mpr ⟨by linarith [hcard.1], by linarith [hcard.2]⟩
      _ = 4 * ((ErdosStraus.BrunHooley.choices bp.P M).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hba0 : 0 ≤ (b - a : ℝ) / 3 := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hab)) (by norm_num)
  have hcard_le1 : ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i)).card : ℝ) ≤
      ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun f hf => ?_)
    rw [ErdosStraus.BrunHooley.mem_choices] at hf ⊢
    intro i; exact ⟨(hf i).1, Nat.le_succ_of_le (hf i).2⟩
  have hprod_I_le_T : (∏ i, I_fn i) ≤ ∏ i, T_fn i :=
    prod_le_prod_nn Finset.univ I_fn T_fn (fun i _ => (hI_pos i).le) (fun i _ => (hbon i).1)
  have hprod_T_pos : 0 < ∏ i, T_fn i :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le (hI_pos i) (hbon i).1
  -- Upper bound
  have hub : ∑ n ∈ S_n, ind_lt 5 (P_two N) n ≤
      ((b - a : ℝ) / 3) * (modelNorm5 (P_two N - 1))⁻¹ * Real.exp bp.e_tail +
        4 * (ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i)).card := by
    have havg := (abs_le.mp (hM_avg (fun i => 2 * bp.r i))).2
    have hbu_eq : ∑ n ∈ S_n, brunU_part bp n =
        ∑ n ∈ S_n, ∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i) := rfl
    have hm1 := mul_le_mul_of_nonneg_left hprod_T_ub hba0
    linarith [hS_U, havg, hm1]
  -- Lower bound via `FareyBrun.lower_as_error`
  have hlb : ((b - a : ℝ) / 3) * (modelNorm5 (P_two N - 1))⁻¹ * (1 - bp.e_tail) -
      (8 * (Fintype.card bp.ι : ℝ) + 4) *
        ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) ≤
      ∑ n ∈ S_n, ind_lt 5 (P_two N) n := by
    have hM_sub : ∀ j : bp.ι,
        ErdosStraus.BrunHooley.choices bp.P (fun i => if i = j then 2 * bp.r i + 1 else 2 * bp.r i) ⊆
          ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1) := by
      intro j f hf
      rw [ErdosStraus.BrunHooley.mem_choices] at hf ⊢
      intro i
      have hi := hf i
      split_ifs at hi
      · exact hi
      · exact ⟨hi.1, Nat.le_succ_of_le hi.2⟩
    have hterm_j : ∀ j : bp.ι,
        ∑ n ∈ S_n, ErdosStraus.RoughEstimates.elementary (bp.P j) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r j + 1) *
            ∏ i ∈ Finset.univ.erase j,
              ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i) ≤
          ((b - a : ℝ) / 3) * (E_fn j * ∏ i ∈ Finset.univ.erase j, T_fn i) +
            8 * ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) := by
      intro j
      let Mj : bp.ι → ℕ := fun i => if i = j then 2 * bp.r i + 1 else 2 * bp.r i
      have hcard_j : ((ErdosStraus.BrunHooley.choices bp.P Mj).card : ℝ) ≤
          ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (hM_sub j))
      have hE_eq : ∀ (P_s : Finset ℕ) (w : ℕ → ℝ) (r : ℕ),
          ErdosStraus.RoughEstimates.elementary P_s w (2 * r + 1) =
            ErdosStraus.RoughEstimates.truncation P_s w (2 * r) - ErdosStraus.RoughEstimates.truncation P_s w (2 * r + 1) := by
        intro P_s w r
        rw [ErdosStraus.RoughEstimates.truncation, ErdosStraus.RoughEstimates.truncation,
          Finset.sum_range_succ _ (2 * r + 1), pow_succ, pow_mul]
        norm_num
      have hprod_diff : ∀ (w : ℕ → ℝ),
          ErdosStraus.RoughEstimates.elementary (bp.P j) w (2 * bp.r j + 1) *
              ∏ i ∈ Finset.univ.erase j, ErdosStraus.RoughEstimates.truncation (bp.P i) w (2 * bp.r i) =
            (∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) w (2 * bp.r i)) -
              (∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) w (Mj i)) := by
        intro w
        have hP1 : ∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) w (2 * bp.r i) =
            ErdosStraus.RoughEstimates.truncation (bp.P j) w (2 * bp.r j) *
              ∏ i ∈ Finset.univ.erase j, ErdosStraus.RoughEstimates.truncation (bp.P i) w (2 * bp.r i) :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
        have hP2 : ∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) w (Mj i) =
            ErdosStraus.RoughEstimates.truncation (bp.P j) w (2 * bp.r j + 1) *
              ∏ i ∈ Finset.univ.erase j, ErdosStraus.RoughEstimates.truncation (bp.P i) w (2 * bp.r i) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => ErdosStraus.RoughEstimates.truncation (bp.P i) w (Mj i)) (Finset.mem_univ j)]
          congr 1
          · simp [Mj]
          · refine Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [Mj, hne]
        rw [hP1, hP2, hE_eq]; ring
      have hlhs_eq : ∑ n ∈ S_n, ErdosStraus.RoughEstimates.elementary (bp.P j) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r j + 1) *
            ∏ i ∈ Finset.univ.erase j,
              ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i) =
          (∑ n ∈ S_n, ∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i)) -
          (∑ n ∈ S_n, ∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (Mj i)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => hprod_diff _
      have hrhs_eq : E_fn j * ∏ i ∈ Finset.univ.erase j, T_fn i =
          (∏ i, T_fn i) - ∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => (1 : ℝ) / p) (Mj i) :=
        hprod_diff (fun p => (1 : ℝ) / p)
      have havg1 := (abs_le.mp (hM_avg (fun i => 2 * bp.r i))).2
      have havg2 := (abs_le.mp (hM_avg Mj)).1
      rw [hlhs_eq, hrhs_eq]
      linarith [hcard_le1, hcard_j]
    have hlow_pt : ∀ n, brunL_part bp n =
        (∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i)) -
        ∑ j : bp.ι, ErdosStraus.RoughEstimates.elementary (bp.P j) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r j + 1) *
          ∏ i ∈ Finset.univ.erase j, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i) :=
      fun n => FareyBrun.lower_as_error bp.P (fun p => if p ∣ n then (1 : ℝ) else 0) bp.r
    have hsum_L : ∑ n ∈ S_n, brunL_part bp n =
        (∑ n ∈ S_n, ∏ i, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i)) -
        ∑ j : bp.ι, ∑ n ∈ S_n, ErdosStraus.RoughEstimates.elementary (bp.P j) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r j + 1) *
          ∏ i ∈ Finset.univ.erase j, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i) := by
      rw [Finset.sum_congr rfl (fun n _ => hlow_pt n), Finset.sum_sub_distrib, Finset.sum_comm]
    have havg0 := (abs_le.mp (hM_avg (fun i => 2 * bp.r i))).1
    have hsum_E : ∑ j : bp.ι, ∑ n ∈ S_n,
          ErdosStraus.RoughEstimates.elementary (bp.P j) (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * bp.r j + 1) *
            ∏ i ∈ Finset.univ.erase j, ErdosStraus.RoughEstimates.truncation (bp.P i) (fun p => if p ∣ n then (1 : ℝ) else 0) (2 * bp.r i) ≤
        ((b - a : ℝ) / 3) * (∑ j : bp.ι, E_fn j * ∏ i ∈ Finset.univ.erase j, T_fn i) +
          8 * (Fintype.card bp.ι : ℝ) * ((ErdosStraus.BrunHooley.choices bp.P (fun i => 2 * bp.r i + 1)).card : ℝ) := by
      refine (Finset.sum_le_sum fun j _ => hterm_j j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    have hmain_lb : (modelNorm5 (P_two N - 1))⁻¹ * (1 - bp.e_tail) ≤
        (∏ i, T_fn i) - ∑ j : bp.ι, E_fn j * ∏ i ∈ Finset.univ.erase j, T_fn i := by
      have hratio : ∑ j : bp.ι, (E_fn j * ∏ i ∈ Finset.univ.erase j, T_fn i) =
          (∏ i, T_fn i) * ∑ j : bp.ι, E_fn j / T_fn j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hTj_pos : 0 < T_fn j := lt_of_lt_of_le (hI_pos j) (hbon j).1
        rw [← Finset.mul_prod_erase Finset.univ T_fn (Finset.mem_univ j)]
        field_simp [hTj_pos.ne']
      have hdiv_le : ∑ j : bp.ι, E_fn j / T_fn j ≤ bp.e_tail := by
        refine (Finset.sum_le_sum fun j _ => ?_).trans hE_sum
        exact div_le_div_of_nonneg_left (ErdosStraus.RoughEstimates.elementary_nonneg _ _ (fun _ _ => by positivity) _)
          (hI_pos j) (hbon j).1
      have h1me : 0 ≤ 1 - bp.e_tail := by
        have hbt : bp.e_tail = 1 / 10 ^ 17 + 1 / 10 ^ 21 := rfl
        linarith
      calc (modelNorm5 (P_two N - 1))⁻¹ * (1 - bp.e_tail)
          = (∏ i, I_fn i) * (1 - bp.e_tail) := by rw [hprod_I]
        _ ≤ (∏ i, T_fn i) * (1 - bp.e_tail) := mul_le_mul_of_nonneg_right hprod_I_le_T h1me
        _ ≤ (∏ i, T_fn i) * (1 - ∑ j : bp.ι, E_fn j / T_fn j) :=
            mul_le_mul_of_nonneg_left (by linarith) hprod_T_pos.le
        _ = (∏ i, T_fn i) - ∑ j : bp.ι, E_fn j * ∏ i ∈ Finset.univ.erase j, T_fn i := by
            rw [mul_sub, mul_one, hratio]
    have hm_lb := mul_le_mul_of_nonneg_left hmain_lb hba0
    linarith [hL_S, hsum_L, havg0, hsum_E, hcard_le1, hm_lb]
  exact ⟨hlb, hub⟩

private lemma chenBrunPart36_ι_eq (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ Finset.Ico (a + 1) (b + 1) with Nat.Prime p, (1 : ℝ) / p ≤ 1 / 4)
    (hi : ℕ) (h1 : 5 ≤ hi) :
    (chenBrunPart36 K₀ hK₀ hMK 5 hi (le_refl 5) h1).ι =
      (↥(@Finset.filter Nat Nat.Prime Nat.decidablePrime (Finset.Ico 5 (min hi (max (5 - 1) K₀ + 1)))) ⊕
        Fin (@ite Nat (hi ≤ max (5 - 1) K₀ + 1) (Nat.decLe _ _) 0 (Nat.log 2 (max 1 (hi - 1)) + 2))) := rfl

private lemma chenBrunPart36_Cfin_eq (K₀ : ℕ) (hK₀ : 10000 ≤ K₀)
    (hMK : ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ Finset.Ico (a + 1) (b + 1) with Nat.Prime p, (1 : ℝ) / p ≤ 1 / 4)
    (hi₁ hi₂ : ℕ) (h1 : 5 ≤ hi₁) (h2 : 5 ≤ hi₂) :
    (chenBrunPart36 K₀ hK₀ hMK 5 hi₁ (le_refl 5) h1).Cfin =
      (chenBrunPart36 K₀ hK₀ hMK 5 hi₂ (le_refl 5) h2).Cfin := rfl

lemma bp_two_meta_bounds_ev :
    ∀ᶠ N : ℕ in atTop,
      (Fintype.card (bp_two N).ι : ℝ) ≤ (bpS_K0 : ℝ) + 4 + 2 * Real.log (2 * (N : ℝ)) ∧
      ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
        (bp_two 0).Cfin * (2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) ^ 36 := by
  have hC_eq : ∀ N : ℕ, (bp_two N).Cfin = (bp_two 0).Cfin := fun N =>
    chenBrunPart36_Cfin_eq bpS_K0 (le_max_left _ _)
      (fun a b ha hab hb => DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb)
      (P_two N) (P_two 0) (le_max_left _ _) (le_max_left _ _)
  filter_upwards [P_two_bounds_ev, hiI_bounds_ev, eventually_ge_atTop 4] with N hP ⟨_, hNcut2N, _⟩ hN4
  have hι := chenBrunPart36_ι_eq bpS_K0 (le_max_left _ _)
    (fun a b ha hab hb => DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb)
    (P_two N) (le_max_left _ _)
  have hP2N : P_two N ≤ 2 * N := hP.2.2.2.2.2.1.trans hNcut2N
  have hcard : Fintype.card (bp_two N).ι ≤ (bpS_K0 + 1) + (Nat.log 2 (2 * N) + 2) := by
    rw [← Nat.card_eq_fintype_card, show (bp_two N).ι =
      (chenBrunPart36 bpS_K0 (le_max_left _ _)
        (fun a b ha hab hb => DraftStage1.mertensSecond_K0_quarter.choose_spec.2 a b ((le_max_right _ _).trans ha) hab hb)
        5 (P_two N) (le_refl 5) (le_max_left _ _)).ι from rfl, hι, Nat.card_sum,
      Nat.card_eq_fintype_card, Fintype.card_coe]
    have ha : (@Finset.filter Nat Nat.Prime Nat.decidablePrime
        (Finset.Ico 5 (min (P_two N) (max (5 - 1) bpS_K0 + 1)))).card ≤ bpS_K0 + 1 := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [Nat.card_Ico]; omega
    have hb : Nat.card (Fin (@ite Nat (P_two N ≤ max (5 - 1) bpS_K0 + 1) (Nat.decLe _ _)
        0 (Nat.log 2 (max 1 (P_two N - 1)) + 2))) ≤ Nat.log 2 (2 * N) + 2 := by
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
  have hrc : (Fintype.card (bp_two N).ι : ℝ) ≤ (bpS_K0 + 1 : ℕ) + ((Nat.log 2 (2 * N) : ℕ) + 2 : ℝ) := by
    exact_mod_cast hcard
  push_cast at hrc
  refine ⟨by linarith [hrc, hlog2], ?_⟩
  have hch_nat := ErdosStraus.BrunHooley.choices_card_le_of_product_le (bp_two N).P
    (fun i p hp => ((bp_two N).hprime i p hp).1) (bp_two N).hdisj (fun i => 2 * (bp_two N).r i + 1)
    (Nat.floor ((bp_two N).Cfin * (P_two N : ℝ) ^ (bp_two N).exp_bd))
    (fun f hf => Nat.le_floor ((bp_two N).hprod_le f hf))
  have hch_r : ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
      (bp_two N).Cfin * (P_two N : ℝ) ^ (bp_two N).exp_bd :=
    (Nat.cast_le.mpr hch_nat).trans (Nat.floor_le (mul_nonneg (bp_two N).hCfin_pos.le (by positivity)))
  have hexp36 : (bp_two N).exp_bd = 36 := rfl
  rw [hC_eq N, hexp36] at hch_r
  refine hch_r.trans (mul_le_mul_of_nonneg_left ?_ (bp_two 0).hCfin_pos.le)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hP.2.2.2.2.2.2.2.2.1 36

private lemma sum_inv_sqrt_Icc_le (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
      have hfac : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        nlinarith [hsq]
      have hle_sum : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ k + 1))
        linarith
      rw [div_le_iff₀ hk1_pos]
      calc (1 : ℝ) = (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := hfac.symm
        _ ≤ (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_sum (sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ k + 1))))
        _ = 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) * Real.sqrt ((k + 1 : ℕ) : ℝ) := by ring
    linarith [ih, hstep]

private lemma rho_N_block_prime_diff_at (inps : ChenGrhInputs.{0, 0})
    (N L_lo y Q_mid : ℕ) (hN1000 : 1000 ≤ N)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hlog2N_pos : 0 < Real.log (2 * (N : ℝ)))
    (hgap : (10 ^ 25 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N)
    (hP_hi : (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ))
    (hlog_P1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ))
    (hNcut10 : 10 ≤ L_lo)
    (hNcut_ge_rpow : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (L_lo : ℝ))
    (hH_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) ≤ (H_bp N : ℝ) ∧
      (H_bp N : ℝ) ≤ (2 * (N : ℝ)) ^ (993 / 1000 : ℝ))
    (hQ1 : 1 ≤ Q_mid) (hQ2N : Q_mid ≤ 2 * N)
    (hy' : L_lo ≤ y ∧ y ≤ 2 * N)
    (ha_ge : L_lo / 2 ≤ y - H_bp N)
    (ha_P : P_two N - 1 < y - H_bp N) :
    let a := y - H_bp N
    let b := y
    |∑ m ∈ S_m N, ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) -
      (if m * L_m N m < y then (H_bp N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0))| ≤
      4 * ((S_m N).card : ℝ) +
        (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
          3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
          (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) +
        (H_bp N : ℝ) * (6 * (H_bp N : ℝ) / (L_lo : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) +
        (12 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
          2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ)) := by
  intro a b
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hab : a ≤ b := Nat.sub_le y (H_bp N)
  have hba_eq : (b - a : ℝ) = (H_bp N : ℝ) := by
    rw [← Nat.cast_sub hab]; exact_mod_cast (show y - (y - H_bp N) = H_bp N by omega)
  let main_m : ℕ → ℝ := fun m =>
    if m * L_m N m < y then (H_bp N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0
  let E_grh : ℝ := 4 * ((S_m N).card : ℝ) +
    (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
      3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
      (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) +
    (H_bp N : ℝ) * (6 * (H_bp N : ℝ) / (L_lo : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) +
    (12 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
      2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
      (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ))
  show |∑ m ∈ S_m N, ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| ≤ E_grh
  rw [← Finset.sum_filter_add_sum_filter_not (S_m N) (fun m => m * L_m N m < a)]
  -- Part 1: `a ≤ m * L_m N m` (either `y ≤ m * L_m N m` -> 0, or `a ≤ m * L_m N m < y`)
  have hpt1 : |∑ m ∈ S_m N with ¬(m * L_m N m < a),
      ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| ≤
      2 * ((S_m N).card : ℝ) + (H_bp N : ℝ) * ∑ m ∈ S_m N with a ≤ m * L_m N m ∧ m * L_m N m < y,
        (1 : ℝ) / m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm1 : ∀ m ∈ (S_m N).filter (fun m => ¬(m * L_m N m < a)),
        |(((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m| ≤
          (2 : ℝ) + (if a ≤ m * L_m N m ∧ m * L_m N m < y then (H_bp N : ℝ) / (m : ℝ) else 0) := by
      intro m hm
      have hmS := (Finset.mem_filter.mp hm).1
      have hma : a ≤ m * L_m N m := Nat.le_of_not_lt (Finset.mem_filter.mp hm).2
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).1
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
      by_cases hmy : m * L_m N m < y
      · rw [if_pos ⟨hma, hmy⟩]
        have hcard_p : (((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) ≤
            (H_bp N : ℝ) / (m : ℝ) + 2 := by
          have hle_ioc : ((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card ≤
              b / m - a / m := by
            refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
            rw [Nat.card_Ioc]
            exact Nat.sub_le_sub_left (le_max_left _ _) _
          have hsub_bd : b / m - a / m ≤ (b - a) / m + 2 := by
            have h1 : a < (a / m + 1) * m := (Nat.lt_mul_div_succ _ hm1).trans_eq (mul_comm _ _)
            have h2 : (b / m) * m ≤ b := Nat.div_mul_le_self _ _
            by_cases hle : b / m ≤ a / m + 1
            · calc b / m - a / m ≤ 1 := by omega
                _ ≤ (b - a) / m + 2 := Nat.le_add_left _ _
            · let d := b / m - a / m - 1
              have hd_eq : b / m = a / m + 1 + d := by omega
              have h3 : d * m < b - a := by
                rw [hd_eq, Nat.add_mul] at h2
                omega
              have h4 : b - a < ((b - a) / m + 1) * m := (Nat.lt_mul_div_succ (b - a) hm1).trans_eq (mul_comm _ _)
              by_contra hcon
              have hle_d : (b - a) / m + 1 ≤ d := by omega
              have hmul_le : ((b - a) / m + 1) * m ≤ d * m := Nat.mul_le_mul_right _ hle_d
              omega
          have hcast : ((b / m - a / m : ℕ) : ℝ) ≤ (H_bp N : ℝ) / (m : ℝ) + 2 := by
            have hb_div : (((b - a) / m : ℕ) : ℝ) ≤ (H_bp N : ℝ) / (m : ℝ) := by
              rw [le_div_iff₀ hmr]
              have hba_n : b - a = H_bp N := by dsimp [a, b]; omega
              have hmul_le : (b - a) / m * m ≤ H_bp N := (Nat.div_mul_le_self (b - a) m).trans_eq hba_n
              exact_mod_cast hmul_le
            have hnat_r : ((b / m - a / m : ℕ) : ℝ) ≤ (((b - a) / m : ℕ) : ℝ) + 2 := by exact_mod_cast hsub_bd
            linarith only [hb_div, hnat_r]
          exact (Nat.cast_le.mpr hle_ioc).trans hcast
        have hmy_mul : (P_two N - 1) * m ≤ y := by
          calc (P_two N - 1) * m = m * (P_two N - 1) := mul_comm _ _
            _ ≤ m * L_m N m := Nat.mul_le_mul_left m (L_m_ge hmS)
            _ ≤ y := hmy.le
        have hP1_pos_r : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P_two N - 1)
        have hmain_le : main_m m ≤ (H_bp N : ℝ) / (m : ℝ) := by
          dsimp [main_m]; rw [if_pos hmy]
          have hgt : ((P_two N - 1 : ℕ) : ℝ) ≤ (y : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hmr]; exact_mod_cast hmy_mul
          have hlog1 : 1 ≤ Real.log ((y : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log hP1_pos_r hgt)
          have hden : (m : ℝ) ≤ (m : ℝ) * Real.log ((y : ℝ) / (m : ℝ)) := le_mul_of_one_le_right hmr.le hlog1
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmr hden
        have hmain_nn : 0 ≤ main_m m := by
          dsimp [main_m]; rw [if_pos hmy]
          have hgt : ((P_two N - 1 : ℕ) : ℝ) ≤ (y : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hmr]; exact_mod_cast hmy_mul
          have hlog1 : 1 ≤ Real.log ((y : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log (by positivity) hgt)
          positivity
        rw [abs_le]
        have hcard_nn : (0 : ℝ) ≤ (((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) :=
          Nat.cast_nonneg _
        constructor <;> linarith only [hcard_p, hmain_le, hmain_nn, hcard_nn]
      · rw [if_neg (fun h => hmy h.2), add_zero]
        have hbm : b / m ≤ L_m N m := by
          calc b / m ≤ (m * L_m N m) / m := Nat.div_le_div_right (Nat.le_of_not_lt hmy)
            _ = L_m N m := Nat.mul_div_right _ hm1
        have hemp : Finset.Ioc (max (a / m) (L_m N m)) (b / m) = ∅ := by
          ext p; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        have hzero : main_m m = 0 := by dsimp [main_m]; rw [if_neg hmy]
        rw [hemp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, hzero, sub_self, abs_zero]
        norm_num
    refine (Finset.sum_le_sum hterm1).trans ?_
    rw [Finset.sum_add_distrib]
    have hc1 : ∑ _m ∈ (S_m N).filter (fun m => ¬(m * L_m N m < a)), (2 : ℝ) ≤ 2 * ((S_m N).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_filter_le (S_m N) (fun m => ¬(m * L_m N m < a)))
      linarith only [this]
    have hc2 : ∑ m ∈ (S_m N).filter (fun m => ¬(m * L_m N m < a)),
          (if a ≤ m * L_m N m ∧ m * L_m N m < y then (H_bp N : ℝ) / (m : ℝ) else 0) ≤
        (H_bp N : ℝ) * ∑ m ∈ S_m N with a ≤ m * L_m N m ∧ m * L_m N m < y, (1 : ℝ) / m := by
      have hsub : (S_m N).filter (fun m => ¬(m * L_m N m < a)) ⊆ S_m N := Finset.filter_subset _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    linarith only [hc1, hc2]
  -- Apply S_m_bd_sum_le on `[a, y]` with `L_bd = L_lo / 2`
  have hLbd_pos : 1 ≤ L_lo / 2 := by omega
  have hLbd_P : P_two N - 1 < L_lo / 2 := by
    have h1 : ((P_two N - 1 : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast ha_P
    have h2 : (L_lo : ℝ) / 2 - 1 ≤ (L_lo / 2 : ℕ) := by
      have : L_lo ≤ 2 * (L_lo / 2) + 1 := by omega
      have : (L_lo : ℝ) ≤ 2 * ((L_lo / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith only [this]
    have hN2 : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * 4 ≤ (L_lo : ℝ) / 2 := by
      have h3 : 8 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := by
        have h8 : (8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith only [hgap]
        calc 8 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 10000 + 16 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith only [h3, hNcut_ge_rpow]
    have h1_rpow : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    have hPm1_le_P : ((P_two N - 1 : ℕ) : ℝ) ≤ (P_two N : ℝ) := by exact_mod_cast Nat.sub_le (P_two N) 1
    have hlt : ((P_two N - 1 : ℕ) : ℝ) < ((L_lo / 2 : ℕ) : ℝ) := by
      linarith only [hP_hi, h2, hN2, h1_rpow, hPm1_le_P]
    exact_mod_cast hlt
  have hbd_sum := S_m_bd_sum_le N (L_lo / 2) a y (H_bp N) Q_mid (by omega) hLbd_pos ha_ge hab hy'.2
    (by dsimp [a]; omega) hQ1 hQ2N hP5 hLbd_P
  have hLbd_r : (L_lo : ℝ) / 3 ≤ ((L_lo / 2 : ℕ) : ℝ) := by
    have h6N : (6 : ℝ) ≤ (L_lo : ℝ) := by exact_mod_cast (by omega : 6 ≤ L_lo)
    have hdiv2 : L_lo ≤ 2 * (L_lo / 2) + 1 := by omega
    have hdiv2r : (L_lo : ℝ) ≤ 2 * ((L_lo / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv2
    linarith only [h6N, hdiv2r]
  have hLbd_inv : 1 / ((L_lo / 2 : ℕ) : ℝ) ≤ 3 / (L_lo : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hLbd_pos) (by exact_mod_cast (by omega : 0 < L_lo) : (0 : ℝ) < (L_lo : ℝ))]
    linarith only [hLbd_r]
  have hpt1_tot : |∑ m ∈ S_m N with ¬(m * L_m N m < a),
      ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| ≤
      2 * ((S_m N).card : ℝ) +
        (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
          3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
          (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) := by
    have hbd' : ∑ m ∈ S_m N with a ≤ m * L_m N m ∧ m * L_m N m < y, (1 : ℝ) / (m : ℝ) ≤
        3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
          3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
          (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) := by
      have ht1 : (H_bp N : ℝ) / ((L_lo / 2 : ℕ) : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ≤
          3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
        have hsub1 : (H_bp N : ℝ) / ((L_lo / 2 : ℕ) : ℝ) ≤ 3 * (H_bp N : ℝ) / (L_lo : ℝ) := by
          calc (H_bp N : ℝ) / ((L_lo / 2 : ℕ) : ℝ)
              = (H_bp N : ℝ) * (1 / ((L_lo / 2 : ℕ) : ℝ)) := by ring
            _ ≤ (H_bp N : ℝ) * (3 / (L_lo : ℝ)) := mul_le_mul_of_nonneg_left hLbd_inv (Nat.cast_nonneg _)
            _ = 3 * (H_bp N : ℝ) / (L_lo : ℝ) := by ring
        exact mul_le_mul_of_nonneg_right hsub1 (by linarith only [hlog2N_pos])
      have ht2 : (Q_mid : ℝ) ^ 2 / ((L_lo / 2 : ℕ) : ℝ) ≤ 3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) := by
        calc (Q_mid : ℝ) ^ 2 / ((L_lo / 2 : ℕ) : ℝ)
            = (Q_mid : ℝ) ^ 2 * (1 / ((L_lo / 2 : ℕ) : ℝ)) := by ring
          _ ≤ (Q_mid : ℝ) ^ 2 * (3 / (L_lo : ℝ)) := mul_le_mul_of_nonneg_left hLbd_inv (sq_nonneg (Q_mid : ℝ))
          _ = 3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) := by ring
      linarith only [hbd_sum, ht1, ht2]
    have hmul := mul_le_mul_of_nonneg_left hbd' (Nat.cast_nonneg (H_bp N))
    linarith only [hpt1, hmul]
  -- Part 2: `m * L_m N m < a` via `inps.grh_prime_twisted _ _ 1 0 0`
  have hpt2 : |∑ m ∈ S_m N with m * L_m N m < a,
      ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| ≤
      2 * ((S_m N).card : ℝ) +
        (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) +
        (8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
          2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm2 : ∀ m ∈ (S_m N).filter (fun m => m * L_m N m < a),
        |(((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m| ≤
          2 + (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) +
          (8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
            2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) / Real.sqrt (m : ℝ) := by
      intro m hm
      have hmS := (Finset.mem_filter.mp hm).1
      have hma : m * L_m N m < a := (Finset.mem_filter.mp hm).2
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmS).1).1
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
      have hLm : P_two N - 1 ≤ L_m N m := L_m_ge hmS
      have hLm_le_a : L_m N m ≤ a / m := (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; exact hma.le)
      have hmax_eq : max (a / m) (L_m N m) = a / m := max_eq_left hLm_le_a
      have ha_div_ge2 : 2 ≤ a / m := (Nat.le_div_iff_mul_le hm1).mpr (by
        calc 2 * m ≤ (P_two N - 1) * m := Nat.mul_le_mul_right m (by omega)
          _ = m * (P_two N - 1) := mul_comm _ _
          _ ≤ m * L_m N m := Nat.mul_le_mul_left m hLm
          _ ≤ a := hma.le)
      have hab_div : a / m ≤ b / m := Nat.div_le_div_right hab
      have hbm1 : 1 ≤ b / m := by omega
      have hbm_le : ((b / m : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]
        have : (b / m) * m ≤ 2 * N := (Nat.div_mul_le_self b m).trans hy'.2
        exact_mod_cast this
      have hgrh := inps.grh_prime_twisted (a / m) (b / m) 1 0 ha_div_ge2 hab_div one_pos (Nat.coprime_one_right 0) 0
      have hEx0 : Ex 0 = 1 := by simpa using Ex_int 0
      have hmod1 : ∀ p : ℕ, p.mod 1 = Nat.mod 0 1 := fun p => by show p % 1 = 0 % 1; simp only [Nat.mod_one]
      have hsum_prime_eq : (∑ p ∈ (Finset.Ioc (a / m) (b / m)).filter (fun p => p.Prime ∧ p.mod 1 = Nat.mod 0 1),
          Ex ((p : ℝ) * 0)) =
          ((((Finset.Ioc (a / m) (b / m)).filter Nat.Prime).card : ℝ) : ℂ) := by
        have hfil : (Finset.Ioc (a / m) (b / m)).filter (fun p => p.Prime ∧ p.mod 1 = Nat.mod 0 1) =
            (Finset.Ioc (a / m) (b / m)).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, hmod1, and_true]
        rw [hfil]
        simp only [mul_zero, hEx0, Finset.sum_const, nsmul_eq_mul, mul_one]
        norm_cast
      have hsum_k_eq : (1 / ((1 : ℕ).totient : ℂ)) * ∑ k ∈ Finset.Ioc (a / m) (b / m),
            ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * 0) =
          ((∑ k ∈ Finset.Ioc (a / m) (b / m), 1 / Real.log (k : ℝ) : ℝ) : ℂ) := by
        simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul, mul_zero, hEx0, mul_one, Complex.ofReal_sum]
      rw [hsum_prime_eq, hsum_k_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hgrh
      simp only [hmod1, abs_zero, mul_zero, zero_mul, add_zero, one_mul, Nat.cast_one, mul_one] at hgrh
      have hlog_am : 1 ≤ Real.log ((a / m : ℕ) : ℝ) := by
        have h1 : ((P_two N - 1 : ℕ) : ℝ) ≤ ((a / m : ℕ) : ℝ) := by exact_mod_cast (by omega : P_two N - 1 ≤ a / m)
        exact hlog_P1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < P_two N - 1)) h1)
      have hlog_bm : Real.log (2 * ((b / m : ℕ) : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by
        have hbm2N : 2 * ((b / m : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
          have : ((b / m : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast ((Nat.div_le_self b m).trans hy'.2)
          linarith
        have : 2 * ((b / m : ℕ) : ℝ) ≤ Real.exp 1 * (2 * (N : ℝ)) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have hbm2N' : ((b / m : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast ((Nat.div_le_self b m).trans hy'.2)
          calc 2 * ((b / m : ℕ) : ℝ) ≤ 2 * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hbm2N' zero_le_two
            _ ≤ Real.exp 1 * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_right h2e (by positivity)
        calc Real.log (2 * ((b / m : ℕ) : ℝ)) ≤ Real.log (Real.exp 1 * (2 * (N : ℝ))) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (b / m))) this
          _ = 1 + Real.log (2 * (N : ℝ)) := by rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
          _ = Real.log (2 * (N : ℝ)) + 1 := by ring
      have hgrh_clean : |(((Finset.Ioc (a / m) (b / m)).filter Nat.Prime).card : ℝ) -
            ∑ k ∈ Finset.Ioc (a / m) (b / m), 1 / Real.log (k : ℝ)| ≤
          (8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
            2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) / Real.sqrt (m : ℝ) := by
        have h1 := hgrh.trans (div_le_self (by positivity) hlog_am)
        have hsq_bm : Real.sqrt ((b / m : ℕ) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ) := by
          rw [← Real.sqrt_div (by positivity)]
          exact Real.sqrt_le_sqrt hbm_le
        have hnsq_bm : (Nat.sqrt (b / m) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ) := by
          have hns : (Nat.sqrt (b / m) : ℝ) ≤ Real.sqrt ((b / m : ℕ) : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            exact_mod_cast Nat.sqrt_le' (b / m)
          exact hns.trans hsq_bm
        have hl2_bm : Real.log ((b / m : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
          have hbm2 : ((b / m : ℕ) : ℝ) ≤ 2 * ((b / m : ℕ) : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) (b / m)]
          exact (Real.log_le_log (by exact_mod_cast hbm1) hbm2).trans hlog_bm
        have hnat_log : (Nat.log 2 (b / m) : ℝ) + 1 ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
          have hm_le : Nat.log 2 (b / m) + 1 ≤ Nat.log 2 (2 * N) + 1 :=
            Nat.add_le_add_right (Nat.log_mono_right ((Nat.div_le_self b m).trans hy'.2)) 1
          have hm_r : (Nat.log 2 (b / m) : ℝ) + 1 ≤ ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by
            exact_mod_cast hm_le
          exact hm_r.trans ((nat_log2_le_real_log (2 * N) (by omega)).trans_eq (by
            rw [Nat.cast_mul, Nat.cast_ofNat]; ring))
        have hlog_sq1 : Real.log (2 * ((1 : ℕ) : ℝ) * ((b / m : ℕ) : ℝ)) ^ 2 ≤
            (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
          have hnn : 0 ≤ Real.log (2 * ((1 : ℕ) : ℝ) * ((b / m : ℕ) : ℝ)) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * 1 * (b / m)))
          simpa using pow_le_pow_left₀ hnn (by simpa using hlog_bm) 2
        have htA : 2 * (2 * inps.grh_C * Real.sqrt ((b / m : ℕ) : ℝ) *
              (Real.log (2 * ((1 : ℕ) : ℝ) * ((b / m : ℕ) : ℝ))) ^ 2) ≤
            4 * inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
          have hm1 := mul_le_mul hsq_bm hlog_sq1 (sq_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          have hm2 := mul_le_mul_of_nonneg_left hm1 (by positivity : (0 : ℝ) ≤ 4 * inps.grh_C)
          linarith only [hm2]
        have htB : (Nat.sqrt (b / m) : ℝ) * ((Nat.log 2 (b / m) : ℝ) + 1) * Real.log ((b / m : ℕ) : ℝ) ≤
            2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
          have hm1 : ((Nat.log 2 (b / m) : ℝ) + 1) * Real.log ((b / m : ℕ) : ℝ) ≤
              2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
            have h1' := mul_le_mul hnat_log hl2_bm (Real.log_nonneg (by exact_mod_cast hbm1)) (by positivity)
            linarith only [h1']
          have hm2 := mul_le_mul hnsq_bm hm1 (by positivity) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          linarith only [hm2]
        calc _ ≤ _ := h1
          _ ≤ 4 * inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) +
                2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by linarith [htA, htB]
          _ ≤ 8 * inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) +
                2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
              have hpos : 0 ≤ inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by positivity
              linarith only [hpos]
          _ = _ := by ring
      -- Now compare `∑ k ∈ Ioc (a/m) (b/m), 1 / log k` with `main_m m`
      have hmy : m * L_m N m < y := lt_of_lt_of_le hma hab
      have hmain_eq : main_m m = (H_bp N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) := by
        dsimp [main_m]; rw [if_pos hmy]
      have hP1_pos_r : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P_two N - 1)
      have hy_pos_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have hy_m_gt : ((P_two N - 1 : ℕ) : ℝ) ≤ (y : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]
        have hmul_nat : (P_two N - 1) * m ≤ y := by
          calc (P_two N - 1) * m = m * (P_two N - 1) := mul_comm _ _
            _ ≤ m * L_m N m := Nat.mul_le_mul_left m hLm
            _ ≤ y := hmy.le
        exact_mod_cast hmul_nat
      have hlog_ym : 1 ≤ Real.log ((y : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log hP1_pos_r hy_m_gt)
      have hk_diff : ∀ k ∈ Finset.Ioc (a / m) (b / m),
          |1 / Real.log (k : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ))| ≤
            3 * (H_bp N : ℝ) / (L_lo : ℝ) := by
        intro k hk
        have hki := Finset.mem_Ioc.mp hk
        have hka_n : a < m * k := by
          have := hki.1; rw [Nat.div_lt_iff_lt_mul hm1] at this; rw [mul_comm] at this; exact this
        have hky_n : m * k ≤ y := by
          have := hki.2; rw [Nat.le_div_iff_mul_le hm1] at this; rw [mul_comm] at this; exact this
        have hka : (a : ℝ) < (m : ℝ) * (k : ℝ) := by exact_mod_cast hka_n
        have hky : (m : ℝ) * (k : ℝ) ≤ (y : ℝ) := by exact_mod_cast hky_n
        have hk_ge_P : ((P_two N - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : P_two N - 1 ≤ k)
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hlog_k : 1 ≤ Real.log (k : ℝ) := hlog_P1.trans (Real.log_le_log hP1_pos_r hk_ge_P)
        have hk_le_ym : (k : ℝ) ≤ (y : ℝ) / (m : ℝ) :=
          (le_div_iff₀ hmr).mpr (by exact_mod_cast (show k * m ≤ y by rw [mul_comm]; exact hky_n))
        have hlog_k_le : Real.log (k : ℝ) ≤ Real.log ((y : ℝ) / (m : ℝ)) :=
          Real.log_le_log hk_pos hk_le_ym
        have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ)) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith only [hlog_k]) hlog_k_le)
        rw [abs_of_nonneg hdiff_nn]
        have hnum_le : Real.log ((y : ℝ) / (m : ℝ)) - Real.log (k : ℝ) ≤ 3 * (H_bp N : ℝ) / (L_lo : ℝ) := by
          rw [← Real.log_div (div_pos hy_pos_r hmr).ne' hk_pos.ne']
          have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
          have hratio : ((y : ℝ) / (m : ℝ)) / (k : ℝ) ≤ (y : ℝ) / (a : ℝ) := by
            rw [show ((y : ℝ) / (m : ℝ)) / (k : ℝ) = (y : ℝ) / ((m : ℝ) * (k : ℝ)) by ring]
            exact div_le_div_of_nonneg_left hy_pos_r.le ha_pos hka.le
          have h1 : Real.log (((y : ℝ) / (m : ℝ)) / (k : ℝ)) ≤ (y : ℝ) / (a : ℝ) - 1 :=
            (Real.log_le_log (div_pos (div_pos hy_pos_r hmr) hk_pos) hratio).trans
              (Real.log_le_sub_one_of_pos (div_pos hy_pos_r ha_pos))
          have hya : (y : ℝ) / (a : ℝ) - 1 = (H_bp N : ℝ) / (a : ℝ) := by
            have : (y : ℝ) - (a : ℝ) = (H_bp N : ℝ) := by exact_mod_cast (show y - a = H_bp N by dsimp [a]; omega)
            rw [div_sub_one ha_pos.ne', this]
          have ha_ge' : (H_bp N : ℝ) / (a : ℝ) ≤ 3 * (H_bp N : ℝ) / (L_lo : ℝ) := by
            have hinv : (1 : ℝ) / (a : ℝ) ≤ 1 / ((L_lo / 2 : ℕ) : ℝ) :=
              one_div_le_one_div_of_le (by exact_mod_cast hLbd_pos) (by exact_mod_cast ha_ge)
            have hinv2 := hinv.trans hLbd_inv
            calc (H_bp N : ℝ) / (a : ℝ) = (H_bp N : ℝ) * ((1 : ℝ) / (a : ℝ)) := by ring
              _ ≤ (H_bp N : ℝ) * (3 / (L_lo : ℝ)) := mul_le_mul_of_nonneg_left hinv2 (Nat.cast_nonneg _)
              _ = 3 * (H_bp N : ℝ) / (L_lo : ℝ) := by ring
          linarith only [h1, hya, ha_ge']
        have hsub_eq : 1 / Real.log (k : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ)) =
            (Real.log ((y : ℝ) / (m : ℝ)) - Real.log (k : ℝ)) / (Real.log (k : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) := by
          field_simp [(show (0 : ℝ) < Real.log (k : ℝ) by linarith only [hlog_k]).ne',
            (show (0 : ℝ) < Real.log ((y : ℝ) / (m : ℝ)) by linarith only [hlog_ym]).ne']
        rw [hsub_eq]
        have hmul_ge1 : 1 ≤ Real.log (k : ℝ) * Real.log ((y : ℝ) / (m : ℝ)) :=
          one_le_mul_of_one_le_of_one_le hlog_k (hlog_k.trans hlog_k_le)
        exact (div_le_self (sub_nonneg.mpr hlog_k_le) hmul_ge1).trans hnum_le
      have hsum_k_diff : |∑ k ∈ Finset.Ioc (a / m) (b / m), 1 / Real.log (k : ℝ) - main_m m| ≤
          2 + (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) := by
        have hsplit : ∑ k ∈ Finset.Ioc (a / m) (b / m), 1 / Real.log (k : ℝ) - main_m m =
            (∑ k ∈ Finset.Ioc (a / m) (b / m), (1 / Real.log (k : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ)))) +
            ((((b / m - a / m : ℕ) : ℝ) - (H_bp N : ℝ) / (m : ℝ)) / Real.log ((y : ℝ) / (m : ℝ))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, hmain_eq]
          ring
        rw [hsplit]
        have hA : |∑ k ∈ Finset.Ioc (a / m) (b / m), (1 / Real.log (k : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ)))| ≤
            ((H_bp N : ℝ) / (m : ℝ) + 1) * (3 * (H_bp N : ℝ) / (L_lo : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun k hk => hk_diff k hk).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
          have hsub_bd : b / m - a / m ≤ (b - a) / m + 1 := by
            have h1 : a < (a / m + 1) * m := (Nat.lt_mul_div_succ _ hm1).trans_eq (mul_comm _ _)
            have h2 : (b / m) * m ≤ b := Nat.div_mul_le_self _ _
            by_cases hle : b / m ≤ a / m + 1
            · calc b / m - a / m ≤ 1 := by omega
                _ ≤ (b - a) / m + 1 := Nat.le_add_left _ _
            · let d := b / m - a / m - 1
              have hd_eq : b / m = a / m + 1 + d := by omega
              have h3 : d * m < b - a := by
                rw [hd_eq, Nat.add_mul] at h2
                omega
              have h4 : b - a < ((b - a) / m + 1) * m := (Nat.lt_mul_div_succ (b - a) hm1).trans_eq (mul_comm _ _)
              by_contra hcon
              have hle_d : (b - a) / m + 1 ≤ d := by omega
              have hmul_le : ((b - a) / m + 1) * m ≤ d * m := Nat.mul_le_mul_right _ hle_d
              omega
          have hcast : ((b / m - a / m : ℕ) : ℝ) ≤ (H_bp N : ℝ) / (m : ℝ) + 1 := by
            have hba_n : b - a = H_bp N := by dsimp [a, b]; omega
            have hb_div : (((b - a) / m : ℕ) : ℝ) ≤ (H_bp N : ℝ) / (m : ℝ) := by
              rw [le_div_iff₀ hmr]
              exact_mod_cast (Nat.div_mul_le_self (b - a) m).trans_eq hba_n
            have hnat_r : ((b / m - a / m : ℕ) : ℝ) ≤ (((b - a) / m : ℕ) : ℝ) + 1 := by exact_mod_cast hsub_bd
            linarith only [hb_div, hnat_r]
          exact mul_le_mul_of_nonneg_right hcast (by positivity)
        have hB : |(((b / m - a / m : ℕ) : ℝ) - (H_bp N : ℝ) / (m : ℝ)) / Real.log ((y : ℝ) / (m : ℝ))| ≤ 1 := by
          rw [abs_div, abs_of_pos (by linarith only [hlog_ym] : (0 : ℝ) < Real.log ((y : ℝ) / (m : ℝ)))]
          have hsub_bds : (H_bp N : ℝ) / (m : ℝ) - 1 ≤ ((b / m - a / m : ℕ) : ℝ) ∧
              ((b / m - a / m : ℕ) : ℝ) ≤ (H_bp N : ℝ) / (m : ℝ) + 1 := by
            have hba_n : b - a = H_bp N := by dsimp [a, b]; omega
            have h1 : ((a : ℝ) / m - 1 < (a / m : ℕ)) ∧ ((a / m : ℕ) : ℝ) ≤ (a : ℝ) / m := by
              have := Nat.lt_mul_div_succ a hm1
              have h2 : (a / m) * m ≤ a := Nat.div_mul_le_self a m
              constructor
              · rw [sub_lt_iff_lt_add, div_lt_iff₀ hmr]; exact_mod_cast (by linarith only [this])
              · rw [le_div_iff₀ hmr]; exact_mod_cast h2
            have h2 : ((b : ℝ) / m - 1 < (b / m : ℕ)) ∧ ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / m := by
              have := Nat.lt_mul_div_succ b hm1
              have h2' : (b / m) * m ≤ b := Nat.div_mul_le_self b m
              constructor
              · rw [sub_lt_iff_lt_add, div_lt_iff₀ hmr]; exact_mod_cast (by linarith only [this])
              · rw [le_div_iff₀ hmr]; exact_mod_cast h2'
            have hcast : ((b / m - a / m : ℕ) : ℝ) = (b / m : ℕ) - (a / m : ℕ) := Nat.cast_sub hab_div
            have hba_eq' : (H_bp N : ℝ) / m = (b : ℝ) / m - (a : ℝ) / m := by
              rw [← hba_n, Nat.cast_sub hab]; ring
            constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hcast, hba_eq']
          have habs : |((b / m - a / m : ℕ) : ℝ) - (H_bp N : ℝ) / (m : ℝ)| ≤ 1 :=
            abs_le.mpr ⟨by linarith only [hsub_bds.1], by linarith only [hsub_bds.2]⟩
          exact (div_le_self (abs_nonneg _) hlog_ym).trans habs
        have hsmall : 3 * (H_bp N : ℝ) / (L_lo : ℝ) ≤ 1 := by
          have : 3 * (H_bp N : ℝ) ≤ (L_lo : ℝ) := by
            have h21 : 3 * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := by
              have h3 : (3 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
                have := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 1000)
                linarith only [hgap, this]
              calc 3 * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ)
                  ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) :=
                    mul_le_mul_of_nonneg_right h3 (by positivity)
                _ = (2 * (N : ℝ)) ^ (1 / 1000 + 993 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
                _ ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            linarith only [hH_ge.2, h21, hNcut_ge_rpow]
          exact div_le_one_of_le₀ this (Nat.cast_nonneg _)
        have htri := abs_add_le
          (∑ k ∈ Finset.Ioc (a / m) (b / m), (1 / Real.log (k : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ))))
          ((((b / m - a / m : ℕ) : ℝ) - (H_bp N : ℝ) / (m : ℝ)) / Real.log ((y : ℝ) / (m : ℝ)))
        have hsum_le : |(∑ k ∈ Finset.Ioc (a / m) (b / m), (1 / Real.log (k : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ)))) +
              ((((b / m - a / m : ℕ) : ℝ) - (H_bp N : ℝ) / (m : ℝ)) / Real.log ((y : ℝ) / (m : ℝ)))| ≤
            ((H_bp N : ℝ) / (m : ℝ) + 1) * (3 * (H_bp N : ℝ) / (L_lo : ℝ)) + 1 :=
          htri.trans (add_le_add hA hB)
        calc _ ≤ ((H_bp N : ℝ) / (m : ℝ) + 1) * (3 * (H_bp N : ℝ) / (L_lo : ℝ)) + 1 := hsum_le
          _ = (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) +
                (3 * (H_bp N : ℝ) / (L_lo : ℝ) + 1) := by ring
          _ ≤ 2 + (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) := by linarith only [hsmall]
      rw [hmax_eq]
      have htri_tot := abs_sub_le
        (((Finset.Ioc (a / m) (b / m)).filter Nat.Prime).card : ℝ)
        (∑ k ∈ Finset.Ioc (a / m) (b / m), 1 / Real.log (k : ℝ))
        (main_m m)
      linarith [hgrh_clean, hsum_k_diff]
    refine (Finset.sum_le_sum hterm2).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ _m ∈ (S_m N).filter (fun m => m * L_m N m < a), (2 : ℝ) ≤ 2 * ((S_m N).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_filter_le (S_m N) (fun m => m * L_m N m < a))
      linarith
    have hsub_Sm : (S_m N).filter (fun m => m * L_m N m < a) ⊆ Finset.Icc 1 (2 * N) := fun m hm => by
      have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
      exact Finset.mem_Icc.mpr ⟨hm1.1, hm1.2.trans (Nat.div_le_self _ _)⟩
    have h2 : ∑ m ∈ (S_m N).filter (fun m => m * L_m N m < a),
          (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) ≤
        (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) := by
      rw [← Finset.mul_sum]
      have hsum_inv : ∑ m ∈ (S_m N).filter (fun m => m * L_m N m < a), (1 : ℝ) / m ≤ Real.log (2 * (N : ℝ)) + 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Sm (fun _ _ _ => by positivity)).trans (by
          simpa only [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ)),
            Nat.cast_mul, Nat.cast_ofNat] using sum_inv_Icc_le (2 * N))
      calc ((H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ))) *
              ∑ m ∈ (S_m N).filter (fun m => m * L_m N m < a), (1 : ℝ) / (m : ℝ)
          ≤ ((H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ))) * (Real.log (2 * (N : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        _ = (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) := by ring
    have hsub_K : (S_m N).filter (fun m => m * L_m N m < a) ⊆ Finset.Icc 1 (2 * N / (P_two N - 1)) :=
      fun m hm => (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have h3 : ∑ m ∈ (S_m N).filter (fun m => m * L_m N m < a),
          (8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
            2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) / Real.sqrt (m : ℝ) ≤
        (8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
          2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ)) := by
      have hrew : ∀ m ∈ (S_m N).filter (fun m => m * L_m N m < a),
          (8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
            2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) / Real.sqrt (m : ℝ) =
          (8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
            2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (1 / Real.sqrt (m : ℝ)) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by have := inps.grh_C_pos; positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_K (fun _ _ _ => by positivity)).trans
        (sum_inv_sqrt_Icc_le _)
    linarith
  have hsplit_all :
      |∑ m ∈ S_m N, ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| ≤
        |∑ m ∈ S_m N with m * L_m N m < a,
          ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| +
        |∑ m ∈ S_m N with ¬(m * L_m N m < a),
          ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| := by
    rw [← Finset.sum_filter_add_sum_filter_not (S_m N) (fun m => m * L_m N m < a)]
    exact abs_add_le _ _
  have h4Ncut : (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ≤
      (H_bp N : ℝ) * (6 * (H_bp N : ℝ) / (L_lo : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) := by
    have hdiv36 : 3 * (H_bp N : ℝ) / (L_lo : ℝ) ≤ 6 * (H_bp N : ℝ) / (L_lo : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) (H_bp N)]) (Nat.cast_nonneg _)
    have hm : (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ≤
        (H_bp N : ℝ) * (6 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv36 (by linarith only [hlog2N_pos]))
        (Nat.cast_nonneg (α := ℝ) (H_bp N))
    linarith only [hm]
  have h812 : (8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
        2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
        (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ)) ≤
      (12 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
        2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
        (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ)) := by
    let X := Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2
    have hX : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hcoeff : 8 * inps.grh_C ≤ 12 * inps.grh_C := by linarith only [hgrh_nn]
    have hm : 8 * inps.grh_C * X ≤ 12 * inps.grh_C * X := mul_le_mul_of_nonneg_right hcoeff hX
    have h2 : 8 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
          2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
        12 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
          2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      dsimp [X] at hm; linarith only [hm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hcomb : |∑ m ∈ S_m N with m * L_m N m < a,
        ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| +
      |∑ m ∈ S_m N with ¬(m * L_m N m < a),
        ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| ≤
      E_grh := by
    dsimp [E_grh]
    linarith only [hpt1_tot, hpt2, h4Ncut, h812]
  exact (abs_add_le _ _).trans hcomb

private lemma rho_N_choices_err_le (inps : ChenGrhInputs.{0, 0}) (N : ℕ)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hlog2N_pos : 0 < Real.log (2 * (N : ℝ)))
    (hι_card : (Fintype.card (bp_two N).ι : ℝ) ≤ (bpS_K0 : ℝ) + 4 + 2 * Real.log (2 * (N : ℝ)))
    (hch_card : ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
      (bp_two 0).Cfin * (2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) ^ 36)
    (hlog_r : 12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) *
      (Real.log (2 * (N : ℝ)) + 1) ^ 14 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ)) :
    Real.sqrt (2 * (N : ℝ)) + 4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
        ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
      2 * (2 * (N : ℝ)) ^ (6 / 10 : ℝ) := by
  have hsqrt_2N : Real.sqrt (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hCfin_pos := (bp_two 0).hCfin_pos
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := hlog2N_pos.le
  have h1 : Real.sqrt (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (6 / 10 : ℝ) := by
    rw [hsqrt_2N]; exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have h2 : 4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by
    have hl : 4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) ≤
        12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) *
          (Real.log (2 * (N : ℝ)) + 1) ^ 14 := by
      have ha : 4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) ≤ 8 * ((bpS_K0 : ℝ) + 5) * (Real.log (2 * (N : ℝ)) + 1) := by
        have h0 : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
        have hK0 : (0 : ℝ) ≤ (bpS_K0 : ℝ) := Nat.cast_nonneg _
        have hK0l : 0 ≤ (bpS_K0 : ℝ) * Real.log (2 * (N : ℝ)) := mul_nonneg hK0 h0
        linarith only [hι_card, h0, hK0, hK0l]
      have hb : 8 * ((bpS_K0 : ℝ) + 5) ≤ 12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) := by
        have hK0 : (0 : ℝ) ≤ (bpS_K0 : ℝ) := Nat.cast_nonneg _
        have hc2 : (2 : ℝ) ≤ inps.grh_C + 2 := by linarith only [inps.grh_C_pos]
        have hd2 : (2 : ℝ) ≤ 2 ^ 36 * (bp_two 0).Cfin + 2 := by linarith only [(bp_two 0).hCfin_pos]
        have h12 : 8 * ((bpS_K0 : ℝ) + 5) ≤ 12 * ((bpS_K0 : ℝ) + 20) := by linarith only [hK0]
        calc 8 * ((bpS_K0 : ℝ) + 5) ≤ 12 * ((bpS_K0 : ℝ) + 20) := h12
          _ ≤ 12 * ((bpS_K0 : ℝ) + 20) * ((inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2)) :=
              le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith only [hc2]) (by linarith only [hd2]))
          _ = _ := by ring
      have hc : (Real.log (2 * (N : ℝ)) + 1) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 14 :=
        le_self_pow₀ (by linarith only [hlog2N_nn]) (by decide)
      exact ha.trans (mul_le_mul hb hc (by positivity) (by positivity))
    exact hl.trans hlog_r
  have h3 : ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
      (bp_two 0).Cfin * 2 ^ 36 * (2 * (N : ℝ)) ^ (576 / 1000 : ℝ) := by
    refine hch_card.trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num; ring
  have h4' : (bp_two 0).Cfin * 2 ^ 36 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by
    have hl : (bp_two 0).Cfin * 2 ^ 36 ≤
        12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) *
          (Real.log (2 * (N : ℝ)) + 1) ^ 14 := by
      have ha : (1 : ℝ) ≤ 12 * ((bpS_K0 : ℝ) + 20) := by linarith [show (0 : ℝ) ≤ bpS_K0 from Nat.cast_nonneg _]
      have hb : (1 : ℝ) ≤ inps.grh_C + 2 := by linarith [inps.grh_C_pos]
      have hc : (bp_two 0).Cfin * 2 ^ 36 ≤ 2 ^ 36 * (bp_two 0).Cfin + 2 := by linarith
      have hpow14 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 14 := one_le_pow₀ (by linarith)
      exact hc.trans ((le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le ha hb)).trans
        (le_mul_of_one_le_right (by positivity) hpow14))
    exact hl.trans hlog_r
  have hprod_ch : 4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
        ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
      (2 * (N : ℝ)) ^ (6 / 10 : ℝ) := by
    calc _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) *
            ((2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (576 / 1000 : ℝ)) :=
          mul_le_mul h2 (h3.trans (mul_le_mul_of_nonneg_right h4' (by positivity))) (by positivity) (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 / 10000 + (1 / 10000 + 576 / 1000) : ℝ) := by
          rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      _ ≤ (2 * (N : ℝ)) ^ (6 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  linarith

private lemma rho_N_Tbd_le_at (N L_lo Q_mid : ℕ)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hNcut_ge_rpow : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (L_lo : ℝ))
    (hH_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) ≤ (H_bp N : ℝ) ∧
      (H_bp N : ℝ) ≤ (2 * (N : ℝ)) ^ (993 / 1000 : ℝ))
    (hQ_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) ≤ (Q_mid : ℝ) ∧
      (Q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (498 / 1000 : ℝ))
    (hlog1_r : Real.log (2 * (N : ℝ)) + 1 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ)) :
    (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
      3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
      (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) +
      (H_bp N : ℝ) * (6 * (H_bp N : ℝ) / (L_lo : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ≤
      20 * (H_bp N : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
  have ha1 : (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ≤ (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
    have h := div_le_div₀ (by positivity) hH_ge.2 (by positivity) hNcut_ge_rpow
    have heq : (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) = (2 * (N : ℝ)) ^ (-6 / 1000 : ℝ) := by
      rw [← Real.rpow_sub (by positivity)]; congr 1; norm_num
    rw [heq] at h
    have hlog_nn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      linarith only [Real.log_nonneg h2N1]
    calc _ ≤ (2 * (N : ℝ)) ^ (-6 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) :=
          mul_le_mul h hlog1_r hlog_nn (by positivity)
      _ = (2 * (N : ℝ)) ^ (-6 / 1000 + 1 / 10000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
      _ ≤ (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have ha2 : (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) ≤ (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
    have hq2 : (Q_mid : ℝ) ^ 2 ≤ (2 * (N : ℝ)) ^ (996 / 1000 : ℝ) := by
      calc (Q_mid : ℝ) ^ 2 ≤ ((2 * (N : ℝ)) ^ (498 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_bnds.2 2
        _ = (2 * (N : ℝ)) ^ (996 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; norm_num
    have h := div_le_div₀ (by positivity) hq2 (by positivity) hNcut_ge_rpow
    have heq : (2 * (N : ℝ)) ^ (996 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) = (2 * (N : ℝ)) ^ (-3 / 1000 : ℝ) := by
      rw [← Real.rpow_sub (by positivity)]; congr 1; norm_num
    rw [heq] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  have ha3 : (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) ≤ 4 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
    have hq2 : (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (996 / 1000 : ℝ) ≤ (Q_mid : ℝ) ^ 2 := by
      calc (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (996 / 1000 : ℝ) = ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (498 / 1000 : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), show (498 / 1000 : ℝ) * (2 : ℕ) = 996 / 1000 by norm_num]
            norm_num
        _ ≤ (Q_mid : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_bnds.1 2
    have h := div_le_div₀ (by positivity) hH_ge.2 (by positivity) hq2
    have heq : (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) / ((1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (996 / 1000 : ℝ)) =
        4 * (2 * (N : ℝ)) ^ (-3 / 1000 : ℝ) := by
      calc (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) / ((1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (996 / 1000 : ℝ))
          = 4 * ((2 * (N : ℝ)) ^ (993 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (996 / 1000 : ℝ)) := by ring
        _ = 4 * (2 * (N : ℝ)) ^ (-3 / 1000 : ℝ) := by rw [← Real.rpow_sub (by positivity)]; congr 2; norm_num
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num))
  have ha4 : (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
    have h := div_le_div₀ (by positivity) hlog1_r (by positivity) hQ_bnds.1
    have heq : (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (498 / 1000 : ℝ)) =
        2 * (2 * (N : ℝ)) ^ (1 / 10000 - 498 / 1000 : ℝ) := by
      calc (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (498 / 1000 : ℝ))
          = 2 * ((2 * (N : ℝ)) ^ (1 / 10000 : ℝ) / (2 * (N : ℝ)) ^ (498 / 1000 : ℝ)) := by ring
        _ = 2 * (2 * (N : ℝ)) ^ (1 / 10000 - 498 / 1000 : ℝ) := by rw [← Real.rpow_sub (by positivity)]
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num))
  have ha5 : 6 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ≤ 6 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
    calc 6 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)
        = 6 * ((H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) := by ring
      _ ≤ 6 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := mul_le_mul_of_nonneg_left ha1 (by norm_num)
  have hsum_all : (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
      3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
      (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) +
      (6 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ≤ 20 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
    have hpos_r : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by positivity
    have ha1' : 3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ≤ 3 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
      calc 3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)
          = 3 * ((H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) := by ring
        _ ≤ 3 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := mul_le_mul_of_nonneg_left ha1 (by norm_num)
    have ha2' : 3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) ≤ 3 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
      calc 3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ)
          = 3 * ((Q_mid : ℝ) ^ 2 / (L_lo : ℝ)) := by ring
        _ ≤ 3 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := mul_le_mul_of_nonneg_left ha2 (by norm_num)
    linarith only [ha1', ha2', ha3, ha4, ha5, hpos_r]
  calc _ = (H_bp N : ℝ) * ((3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
        3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
        (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) +
        (6 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1))) := by ring
    _ ≤ (H_bp N : ℝ) * (20 * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg _)
    _ = 20 * (H_bp N : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by ring

private lemma rho_N_final_err_le_at (inps : ChenGrhInputs.{0, 0}) (N L_lo Q_mid : ℕ)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hlog2N_pos : 0 < Real.log (2 * (N : ℝ)))
    (hgap : (10 ^ 25 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hPm1_low : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ ((P_two N - 1 : ℕ) : ℝ))
    (hP_hi : (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ))
    (hNcut_ge_rpow : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (L_lo : ℝ))
    (hH_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) ≤ (H_bp N : ℝ) ∧
      (H_bp N : ℝ) ≤ (2 * (N : ℝ)) ^ (993 / 1000 : ℝ))
    (h1e_pos : (0 : ℝ) < (H_bp N : ℝ))
    (hQ_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) ≤ (Q_mid : ℝ) ∧
      (Q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (498 / 1000 : ℝ))
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N)
    (hmN_ub : modelNorm5 (P_two N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ))
    (hι_card : (Fintype.card (bp_two N).ι : ℝ) ≤ (bpS_K0 : ℝ) + 4 + 2 * Real.log (2 * (N : ℝ)))
    (hch_card : ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
      (bp_two 0).Cfin * (2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) ^ 36)
    (hlog_r : 12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) *
      (Real.log (2 * (N : ℝ)) + 1) ^ 14 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hSm_card : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ))
    (hpref_pos : 0 < 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ)) :
    let E_grh : ℝ := 4 * ((S_m N).card : ℝ) +
      (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
        3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
        (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) +
      (H_bp N : ℝ) * (6 * (H_bp N : ℝ) / (L_lo : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) +
      (12 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
        2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
        (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ))
    max (Real.exp (11 / 10 ^ 18 : ℝ) - 1) (11 / 10 ^ 18) +
      3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) *
        (E_grh + ((H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) +
          4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
            ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ)) ≤
      1 / 10 ^ 15 := by
  intro E_grh
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hCfin_pos := (bp_two 0).hCfin_pos
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := hlog2N_pos.le
  have hexp_err : Real.exp (11 / 10 ^ 18 : ℝ) - 1 ≤ 22 / 10 ^ 18 := by
    have h1 : Real.exp (11 / 10 ^ 18 : ℝ) ≤ 1 / (1 - (11 / 10 ^ 18 : ℝ)) := by
      have hpos : (0 : ℝ) < 1 - 11 / 10 ^ 18 := by norm_num
      have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(11 / 10 ^ 18 : ℝ)))
        (Real.exp_pos (11 / 10 ^ 18 : ℝ)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      exact (le_div_iff₀ hpos).mpr (by linarith)
    linarith
  have hmax_err : max (Real.exp (11 / 10 ^ 18 : ℝ) - 1) (11 / 10 ^ 18 : ℝ) ≤ 22 / 10 ^ 18 :=
    max_le hexp_err (by norm_num)
  -- Bound every additive term in `(E_grh + ...)` multiplied by `3 * modelNorm5 / H_bp` by `1 / 10 ^ 20`
  have hP_m1_inv : (1 : ℝ) / ((P_two N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (-16 / 1000 : ℝ) := by
    rw [show (-16 / 1000 : ℝ) = -(16 / 1000) by norm_num, Real.rpow_neg (by positivity), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hPm1_low
  have hsqrt_div : Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ) ≤
      (2 * (N : ℝ)) ^ (492 / 1000 : ℝ) := by
    have h1 : ((2 * N / (P_two N - 1) : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < P_two N - 1))]
      exact_mod_cast Nat.div_mul_le_self (2 * N) (P_two N - 1)
    have h2 : (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
      calc (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ)
          ≤ (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hPm1_low
        _ = (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
            have hm : (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) = 2 * (N : ℝ) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
            rw [div_eq_iff (Real.rpow_pos_of_pos (by positivity) _).ne', hm]
    refine (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hsqrt_2N : Real.sqrt (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hpref_ub : 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) ≤
      6 * (2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) := by
    have h1 : 3 * modelNorm5 (P_two N - 1) ≤ 3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by linarith
    calc 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ)
        ≤ (3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ)) :=
          div_le_div₀ (by positivity) h1 (by positivity) hH_ge.1
      _ = 6 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * ((2 * (N : ℝ)) ^ (993 / 1000 : ℝ))⁻¹) := by ring
      _ = 6 * (2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) := by
          rw [← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]; ring_nf
  -- Term A: `4 * S_m.card + 2 * (H_bp / (P_two - 1))` ≤ `10 * (2N)^{984/1000}`
  have hT_Sm : 4 * ((S_m N).card : ℝ) + (H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) ≤
      10 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
    have h1 : 4 * ((S_m N).card : ℝ) ≤ 8 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
      have h1' : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) :=
        hSm_card.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hPm1_low)
      have hm : (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) = 2 * (N : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have h1'' : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
        have hpos16 : (0 : ℝ) < (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
        exact le_of_mul_le_mul_right (((le_div_iff₀ hpos16).mp h1').trans_eq hm.symm) hpos16
      linarith
    have h2 : (H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
      have h2' := div_le_div₀ (by positivity) hH_ge.2 (Real.rpow_pos_of_pos (by positivity) _) hPm1_low
      have heq : (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) =
          (2 * (N : ℝ)) ^ (977 / 1000 : ℝ) := by
        rw [← Real.rpow_sub (by positivity)]; congr 1; norm_num
      rw [heq] at h2'
      exact h2'.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    linarith
  -- Term B: `H_bp * ((H_bp / N_cut) * (log + 1) + ... + Q_mid^2 / N_cut + H_bp / Q_mid^2 + (log + 1)/Q_mid)`
  have hlog1_r : Real.log (2 * (N : ℝ)) + 1 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by
    have hl1 : Real.log (2 * (N : ℝ)) + 1 ≤
        12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) *
          (Real.log (2 * (N : ℝ)) + 1) ^ 14 := by
      have hpos1 : (1 : ℝ) ≤ 12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) := by
        have ha : (1 : ℝ) ≤ 12 * ((bpS_K0 : ℝ) + 20) := by linarith [show (0 : ℝ) ≤ bpS_K0 from Nat.cast_nonneg _]
        have hb : (2 : ℝ) ≤ inps.grh_C + 2 := by linarith [inps.grh_C_pos]
        have hc : (2 : ℝ) ≤ 2 ^ 36 * (bp_two 0).Cfin + 2 := by linarith [(bp_two 0).hCfin_pos]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha (by linarith)) (by linarith)
      have hge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
      exact le_mul_of_one_le_left (by positivity) hpos1 |>.trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hge1 (by decide)) (by positivity))
    exact hl1.trans hlog_r
  have hT_bd : (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
      3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
      (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) +
      (H_bp N : ℝ) * (6 * (H_bp N : ℝ) / (L_lo : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ≤
      20 * (H_bp N : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) :=
    rho_N_Tbd_le_at N L_lo Q_mid h2N1 hNcut_ge_rpow hH_ge hQ_bnds hlog1_r
  -- Term C: GRH + sqrt + choices
  have hT_grh : (12 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
        2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
        (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ)) ≤
      2 * (2 * (N : ℝ)) ^ (992 / 1000 + 1 / 10000 : ℝ) := by
    have hfac : (12 * inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by
      have hl : (12 * inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
          12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) *
            (Real.log (2 * (N : ℝ)) + 1) ^ 14 := by
        have h1 : (12 * inps.grh_C + 2) ≤
            12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) := by
          have ha : (1 : ℝ) ≤ ((bpS_K0 : ℝ) + 20) := by linarith only [Nat.cast_nonneg (α := ℝ) bpS_K0]
          have hc : (2 : ℝ) ≤ 2 ^ 36 * (bp_two 0).Cfin + 2 := by linarith only [hCfin_pos]
          have h12 : 12 * inps.grh_C + 2 ≤ 12 * (inps.grh_C + 2) := by linarith only [hgrh_nn]
          calc 12 * inps.grh_C + 2 ≤ 12 * (inps.grh_C + 2) := h12
            _ ≤ 12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) := by
                nlinarith only [ha, show 0 ≤ inps.grh_C + 2 by linarith only [hgrh_nn]]
            _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith only [hc])
        have h2 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 14 :=
          pow_le_pow_right₀ (by linarith only [hlog2N_nn]) (by decide)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      exact hl.trans hlog_r
    have hm_rs : Real.sqrt (2 * (N : ℝ)) * (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ)) ≤
        2 * (2 * (N : ℝ)) ^ (992 / 1000 : ℝ) := by
      calc Real.sqrt (2 * (N : ℝ)) * (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ))
          ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (2 * (N : ℝ)) ^ (492 / 1000 : ℝ)) := by
            rw [hsqrt_2N]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_div (by norm_num)) (by positivity)
        _ = 2 * ((2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (492 / 1000 : ℝ)) := by ring
        _ = 2 * (2 * (N : ℝ)) ^ (992 / 1000 : ℝ) := by rw [← Real.rpow_add (by positivity)]; congr 2; norm_num
    calc _ = ((12 * inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
            (Real.sqrt (2 * (N : ℝ)) * (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ))) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (992 / 1000 : ℝ)) :=
          mul_le_mul hfac hm_rs (by positivity) (by positivity)
      _ = 2 * ((2 * (N : ℝ)) ^ (992 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000 : ℝ)) := by ring
      _ = 2 * (2 * (N : ℝ)) ^ (992 / 1000 + 1 / 10000 : ℝ) := by rw [← Real.rpow_add (by positivity)]
  have hT_ch : Real.sqrt (2 * (N : ℝ)) + 4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
        ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
      2 * (2 * (N : ℝ)) ^ (6 / 10 : ℝ) :=
    rho_N_choices_err_le inps N h2N1 hlog2N_pos hι_card hch_card hlog_r
  have hmul_sum : 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) *
        (E_grh + ((H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) +
          4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
            ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ)) ≤
      8 / 10 ^ 20 := by
    have hrpow_inv : (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) ≤ (1 / 10 ^ 25 : ℝ) := by
      have h1_neg : (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) = ((2 * (N : ℝ)) ^ (1 / 10000 : ℝ))⁻¹ := by
        rw [show (-1 / 10000 : ℝ) = -(1 / 10000 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
      calc (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ)
          = ((2 * (N : ℝ)) ^ (1 / 10000 : ℝ))⁻¹ := h1_neg
        _ ≤ (10 ^ 25 : ℝ)⁻¹ := inv_anti₀ (by positivity : (0 : ℝ) < 10 ^ 25) hgap
        _ = 1 / 10 ^ 25 := (one_div _).symm
    have h1 : 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) * (10 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ)) ≤ 1 / 10 ^ 20 := by
      calc _ ≤ 6 * (2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) * (10 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hpref_ub (by positivity)
        _ = 60 * (2 * (N : ℝ)) ^ (2 / 10000000 - 9 / 1000 : ℝ) := by
            rw [show (2 / 10000000 - 9 / 1000 : ℝ) = (2 / 10000000 - 993 / 1000) + 984 / 1000 by norm_num,
              Real.rpow_add (by positivity)]; ring
        _ ≤ 60 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
        _ ≤ 60 * (1 / 10 ^ 25 : ℝ) := mul_le_mul_of_nonneg_left hrpow_inv (by norm_num)
        _ ≤ 1 / 10 ^ 20 := by norm_num
    have h2 : 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) * (20 * (H_bp N : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ)) ≤ 1 / 10 ^ 20 := by
      have heq : 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) * (20 * (H_bp N : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ)) =
          60 * modelNorm5 (P_two N - 1) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by
        calc 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) * (20 * (H_bp N : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ))
            = 60 * modelNorm5 (P_two N - 1) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) * ((H_bp N : ℝ) / (H_bp N : ℝ)) := by ring
          _ = 60 * modelNorm5 (P_two N - 1) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) := by rw [div_self h1e_pos.ne', mul_one]
      rw [heq]
      calc _ ≤ 60 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmN_ub (by norm_num)) (by positivity)
        _ = 60 * (2 * (N : ℝ)) ^ (2 / 10000000 - 29 / 10000 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add (by positivity), show (2 / 10000000 : ℝ) + (-29 / 10000) = 2 / 10000000 - 29 / 10000 by norm_num]
        _ ≤ 60 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
        _ ≤ 60 * (1 / 10 ^ 25 : ℝ) := mul_le_mul_of_nonneg_left hrpow_inv (by norm_num)
        _ ≤ 1 / 10 ^ 20 := by norm_num
    have h3 : 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) * (2 * (2 * (N : ℝ)) ^ (992 / 1000 + 1 / 10000 : ℝ)) ≤ 1 / 10 ^ 20 := by
      calc _ ≤ 6 * (2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (992 / 1000 + 1 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hpref_ub (by positivity)
        _ = 12 * (2 * (N : ℝ)) ^ ((2 / 10000000 - 993 / 1000) + (992 / 1000 + 1 / 10000) : ℝ) := by
            calc 6 * (2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (992 / 1000 + 1 / 10000 : ℝ))
                = 12 * ((2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (992 / 1000 + 1 / 10000 : ℝ)) := by ring
              _ = 12 * (2 * (N : ℝ)) ^ ((2 / 10000000 - 993 / 1000) + (992 / 1000 + 1 / 10000) : ℝ) := by
                  rw [← Real.rpow_add (by positivity)]
        _ ≤ 12 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
        _ ≤ 12 * (1 / 10 ^ 25 : ℝ) := mul_le_mul_of_nonneg_left hrpow_inv (by norm_num)
        _ ≤ 1 / 10 ^ 20 := by norm_num
    have h4 : 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) * (2 * (2 * (N : ℝ)) ^ (6 / 10 : ℝ)) ≤ 1 / 10 ^ 20 := by
      calc _ ≤ 6 * (2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (6 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right hpref_ub (by positivity)
        _ = 12 * (2 * (N : ℝ)) ^ ((2 / 10000000 - 993 / 1000) + 6 / 10 : ℝ) := by
            calc 6 * (2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (6 / 10 : ℝ))
                = 12 * ((2 * (N : ℝ)) ^ (2 / 10000000 - 993 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (6 / 10 : ℝ)) := by ring
              _ = 12 * (2 * (N : ℝ)) ^ ((2 / 10000000 - 993 / 1000) + 6 / 10 : ℝ) := by
                  rw [← Real.rpow_add (by positivity)]
        _ ≤ 12 * (2 * (N : ℝ)) ^ (-1 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
        _ ≤ 12 * (1 / 10 ^ 25 : ℝ) := mul_le_mul_of_nonneg_left hrpow_inv (by norm_num)
        _ ≤ 1 / 10 ^ 20 := by norm_num
    have hsum_in : E_grh + ((H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) +
          4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
            ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
        10 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) +
        20 * (H_bp N : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) +
        2 * (2 * (N : ℝ)) ^ (992 / 1000 + 1 / 10000 : ℝ) +
        2 * (2 * (N : ℝ)) ^ (6 / 10 : ℝ) := by
      dsimp [E_grh]; linarith [hT_Sm, hT_bd, hT_grh, hT_ch]
    calc _ ≤ 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) *
            (10 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) +
            20 * (H_bp N : ℝ) * (2 * (N : ℝ)) ^ (-29 / 10000 : ℝ) +
            2 * (2 * (N : ℝ)) ^ (992 / 1000 + 1 / 10000 : ℝ) +
            2 * (2 * (N : ℝ)) ^ (6 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hsum_in hpref_pos.le
      _ ≤ 1 / 10 ^ 20 + 1 / 10 ^ 20 + 1 / 10 ^ 20 + 1 / 10 ^ 20 := by rw [mul_add, mul_add, mul_add]; linarith [h1, h2, h3, h4]
      _ ≤ 8 / 10 ^ 20 := by norm_num
  linarith [hmax_err, hmul_sum]

private lemma rho_N_abs_combine
    (H_bp_r mn5 e_tail S_n_sum nsq_card m_sum main_sum E_grh nsq_bd ch_term rho err_bnd : ℝ)
    (h1e_pos : 0 < H_bp_r) (hmn_pos : 0 < mn5) (hnsq_nn : 0 ≤ nsq_card)
    (hexp_b : e_tail ≤ 11 / 10 ^ 18)
    (hbp1 : (H_bp_r / 3) * mn5⁻¹ * (1 - e_tail) - ch_term ≤ S_n_sum)
    (hbp2 : S_n_sum ≤ (H_bp_r / 3) * mn5⁻¹ * Real.exp e_tail + ch_term)
    (hnsq : nsq_card ≤ nsq_bd)
    (hm_diff : |m_sum - main_sum| ≤ E_grh)
    (hsplit : S_n_sum = m_sum + nsq_card)
    (hrho : rho = 3 * mn5 / H_bp_r * main_sum)
    (herr : err_bnd = max (Real.exp (11 / 10 ^ 18 : ℝ) - 1) (11 / 10 ^ 18) +
      3 * mn5 / H_bp_r * (E_grh + nsq_bd + ch_term)) :
    |rho - 1| ≤ err_bnd := by
  have hpref_pos : 0 < 3 * mn5 / H_bp_r := div_pos (mul_pos (by norm_num) hmn_pos) h1e_pos
  have hmul_id : 3 * mn5 / H_bp_r * ((H_bp_r / 3) * mn5⁻¹) = 1 := by
    calc 3 * mn5 / H_bp_r * ((H_bp_r / 3) * mn5⁻¹)
        = (3 / 3) * (mn5 * mn5⁻¹) * (H_bp_r / H_bp_r) := by ring
      _ = 1 := by rw [div_self (by norm_num), mul_inv_cancel₀ hmn_pos.ne', div_self h1e_pos.ne', one_mul, one_mul]
  have hmain_eq : rho = 3 * mn5 / H_bp_r * (S_n_sum - nsq_card - (m_sum - main_sum)) := by
    rw [hrho, hsplit]; ring_nf
  have hdiff_abs := abs_le.mp hm_diff
  have hub_r : rho - 1 ≤ err_bnd := by
    have hexp' : (H_bp_r / 3) * mn5⁻¹ * Real.exp e_tail ≤ (H_bp_r / 3) * mn5⁻¹ * Real.exp (11 / 10 ^ 18 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_b) (mul_nonneg (div_nonneg h1e_pos.le (by norm_num)) (inv_nonneg.mpr hmn_pos.le))
    have hbp2' := hbp2.trans (add_le_add hexp' le_rfl)
    have hinner : S_n_sum - nsq_card - (m_sum - main_sum) ≤
        (H_bp_r / 3) * mn5⁻¹ * Real.exp (11 / 10 ^ 18 : ℝ) + ch_term + E_grh := by
      linarith only [hbp2', hnsq_nn, hdiff_abs.1]
    have h1 := mul_le_mul_of_nonneg_left hinner hpref_pos.le
    have h2 : 3 * mn5 / H_bp_r * ((H_bp_r / 3) * mn5⁻¹ * Real.exp (11 / 10 ^ 18 : ℝ)) =
        Real.exp (11 / 10 ^ 18 : ℝ) := by
      rw [← mul_assoc, hmul_id, one_mul]
    rw [← hmain_eq, mul_add, mul_add, h2] at h1
    have hmax1 : Real.exp (11 / 10 ^ 18 : ℝ) - 1 ≤ max (Real.exp (11 / 10 ^ 18 : ℝ) - 1) (11 / 10 ^ 18) := le_max_left _ _
    have hnn_nsq : 0 ≤ 3 * mn5 / H_bp_r * nsq_bd := mul_nonneg hpref_pos.le (hnsq_nn.trans hnsq)
    rw [herr]; linarith only [h1, hmax1, hnn_nsq]
  have hlb_r : -err_bnd ≤ rho - 1 := by
    have hexp' : (H_bp_r / 3) * mn5⁻¹ * (1 - 11 / 10 ^ 18 : ℝ) ≤ (H_bp_r / 3) * mn5⁻¹ * (1 - e_tail) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hexp_b 1) (mul_nonneg (div_nonneg h1e_pos.le (by norm_num)) (inv_nonneg.mpr hmn_pos.le))
    have hbp1' := (sub_le_sub_right hexp' _).trans hbp1
    have hinner : (H_bp_r / 3) * mn5⁻¹ * (1 - 11 / 10 ^ 18 : ℝ) - ch_term - nsq_bd - E_grh ≤
        S_n_sum - nsq_card - (m_sum - main_sum) := by
      linarith only [hbp1', hnsq, hdiff_abs.2]
    have h1 := mul_le_mul_of_nonneg_left hinner hpref_pos.le
    have h2 : 3 * mn5 / H_bp_r * ((H_bp_r / 3) * mn5⁻¹ * (1 - 11 / 10 ^ 18 : ℝ)) = 1 - 11 / 10 ^ 18 := by
      rw [← mul_assoc, hmul_id, one_mul]
    rw [← hmain_eq, mul_sub, mul_sub, mul_sub, h2] at h1
    have hmax2 : (11 / 10 ^ 18 : ℝ) ≤ max (Real.exp (11 / 10 ^ 18 : ℝ) - 1) (11 / 10 ^ 18) := le_max_right _ _
    rw [herr]; linarith only [h1, hmax2]
  exact abs_le.mpr ⟨hlb_r, hub_r⟩

private lemma rho_N_pt_bound_at (inps : ChenGrhInputs.{0, 0})
    (N L_lo y Q_mid : ℕ) (hN1000 : 1000 ≤ N)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hlog2N_pos : 0 < Real.log (2 * (N : ℝ)))
    (hgap : (10 ^ 25 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N)
    (hP_hi : (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ))
    (hlog_P1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ))
    (hNcut10 : 10 ≤ L_lo)
    (hNcut_ge_rpow : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (L_lo : ℝ))
    (hH_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) ≤ (H_bp N : ℝ) ∧
      (H_bp N : ℝ) ≤ (2 * (N : ℝ)) ^ (993 / 1000 : ℝ))
    (hPm1_low : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ ((P_two N - 1 : ℕ) : ℝ))
    (h1e_pos : (0 : ℝ) < (H_bp N : ℝ))
    (hQ1 : 1 ≤ Q_mid) (hQ2N : Q_mid ≤ 2 * N)
    (hQ_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) ≤ (Q_mid : ℝ) ∧
      (Q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (498 / 1000 : ℝ))
    (hmN_ub : modelNorm5 (P_two N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ))
    (hι_card : (Fintype.card (bp_two N).ι : ℝ) ≤ (bpS_K0 : ℝ) + 4 + 2 * Real.log (2 * (N : ℝ)))
    (hch_card : ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) ≤
      (bp_two 0).Cfin * (2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) ^ 36)
    (hlog_r : 12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) *
      (Real.log (2 * (N : ℝ)) + 1) ^ 14 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hy' : L_lo ≤ y ∧ y ≤ 2 * N) :
    1 - 1 / 10 ^ 15 ≤ rho_N N y ∧ rho_N N y ≤ 1 + 1 / 10 ^ 15 := by
  let a := y - H_bp N
  let b := y

  have hH_half : 2 * H_bp N ≤ L_lo := by
    have h2H_le : 2 * (H_bp N : ℝ) ≤ (L_lo : ℝ) := by
      have h2le : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 1000)
        linarith only [hgap, this]
      have h1 : 2 * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := by
        calc 2 * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right h2le (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 1000 + 993 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith only [hH_ge.2, h1, hNcut_ge_rpow]
    have h2H_nat : ((2 * H_bp N : ℕ) : ℝ) ≤ (L_lo : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; exact h2H_le
    exact Nat.cast_le.mp h2H_nat
  have ha_ge : L_lo / 2 ≤ a := by dsimp [a]; omega
  have ha_P : P_two N - 1 < a := by
    have hN2 : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * 4 ≤ (L_lo : ℝ) / 2 := by
      have h1 : 8 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := by
        have h8 : (8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
        calc 8 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 10000 + 16 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    have hP16_r : (16 : ℝ) ≤ (P_two N : ℝ) := by exact_mod_cast hP16
    have hPm1_le : ((P_two N - 1 : ℕ) : ℝ) ≤ (P_two N : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hP_lt : ((P_two N - 1 : ℕ) : ℝ) < (a : ℝ) := by
      have ha_r : (L_lo : ℝ) / 2 - 1 ≤ (a : ℝ) := by
        have : (L_lo - 1 : ℕ) ≤ 2 * (L_lo / 2) := by omega
        have : (L_lo : ℝ) ≤ 2 * ((a : ℝ) + 1) := by exact_mod_cast (by omega : L_lo ≤ 2 * (a + 1))
        linarith
      linarith
    exact_mod_cast hP_lt
  have ha_ge10 : 10 ≤ a := by omega
  have hab : a ≤ b := Nat.sub_le y (H_bp N)
  have hba_eq : (b - a : ℝ) = (H_bp N : ℝ) := by
    rw [← Nat.cast_sub hab]; exact_mod_cast (show y - (y - H_bp N) = H_bp N by omega)
  have hbp := bp_two_ind_lt_interval_bounds N a b hab
  dsimp only at hbp
  let S_n := (Finset.Ioc a b).filter (fun n => Nat.Coprime n 6)
  have hS_split : ∑ n ∈ S_n, ind_lt 5 (P_two N) n =
      ((S_n.filter (fun n => Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card : ℝ) +
      ((S_n.filter (fun n => ¬Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card : ℝ) := by
    have hsum_f : ∑ n ∈ S_n, ind_lt 5 (P_two N) n =
        ((S_n.filter (fun n => ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card : ℝ) := by
      have hrew : ∀ n ∈ S_n,
          ind_lt 5 (P_two N) n = if ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n then (1 : ℝ) else 0 := by
        intro n _
        unfold ind_lt primes5
        have hs : Finset.Ico 5 (P_two N) = Finset.Icc 5 (P_two N - 1) := by
          ext q; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hs]
        split_ifs <;> first | rfl | contradiction
      rw [Finset.sum_congr rfl hrew, Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one, Finset.sum_filter]
    rw [hsum_f]
    have hdisj : Disjoint (S_n.filter (fun n => Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n))
        (S_n.filter (fun n => ¬Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by
        simp only [Finset.mem_filter] at h1 h2
        exact h2.2.1 h1.2.1
    have hun : S_n.filter (fun n => ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n) =
        S_n.filter (fun n => Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n) ∪
        S_n.filter (fun n => ¬Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have hcard_eq : (S_n.filter (fun n => ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card =
        (S_n.filter (fun n => Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card +
        (S_n.filter (fun n => ¬Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card := by
      convert (congrArg Finset.card hun).trans (Finset.card_union_of_disjoint hdisj)
    rw [hcard_eq, Nat.cast_add]
  have hnsq_bd : ((S_n.filter (fun n => ¬Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card : ℝ) ≤
      (H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)) := by
    have hcard_eq : (S_n.filter (fun n => ¬Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card =
        ((Finset.Ioc a b).filter (fun n => ¬Squarefree n ∧ Nat.Coprime n 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card := by
      congr 1; ext n; simp only [S_n, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h3, h2, h4⟩, fun ⟨h1, h3, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
    rw [hcard_eq]
    refine (nonSquarefree_rough_card_le (P_two N) a b hP5 hab).trans ?_
    have hsub_eq : (b : ℝ) - (a : ℝ) = (H_bp N : ℝ) := by exact_mod_cast (show b - a = H_bp N by omega)
    have hb_le : b ≤ 2 * N := hy'.2
    rw [hsub_eq]
    have hb_le_r : (b : ℝ) ≤ 2 * (N : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hb_le
    exact add_le_add le_rfl (Real.sqrt_le_sqrt hb_le_r)
  -- Rewrite squarefree count via bijection
  have hsqf_eq : ((S_n.filter (fun n => Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card : ℝ) =
      ∑ m ∈ S_m N, (((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) := by
    have hcard_eq : (S_n.filter (fun n => Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card =
        ((Finset.Ioc a b).filter (fun n => Nat.Coprime n 6 ∧ Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card := by
      congr 1; ext n; simp only [S_n, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
    rw [hcard_eq, Finset.card_eq_sum_ones, Nat.cast_sum]
    have hbij := squarefree_rough_sum_eq_sigma hP5 (by omega : 2 ≤ a) hy'.2 (fun _ => (1 : ℝ))
    simp only [Nat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hbij ⊢
    exact hbij
  -- Now compare `∑ m, prime_count(m)` against `(H_bp N / 3 / modelNorm5) * rho_N N y = H_bp N * ∑ m, [m*Lm < y]/(m*log(y/m))`
  let main_m : ℕ → ℝ := fun m =>
    if m * L_m N m < y then (H_bp N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0
  have hrho_eq : rho_N N y = 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) * ∑ m ∈ S_m N, main_m m := by
    rw [rho_N, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [main_m]
    split_ifs
    · rw [div_mul_div_cancel₀ h1e_pos.ne', ← mul_div_assoc, mul_one]
    · ring
  -- Bound `|∑ m ∈ S_m N, (prime_count m - main_m m)|`
  let E_grh : ℝ := 4 * ((S_m N).card : ℝ) +
    (H_bp N : ℝ) * (3 * (H_bp N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
      3 * (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_bp N : ℝ) / ((Q_mid : ℝ) ^ 2) +
      (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) +
    (H_bp N : ℝ) * (6 * (H_bp N : ℝ) / (L_lo : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) +
    (12 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
      2 * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
      (2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ))
  have hdiff_m : |∑ m ∈ S_m N, ((((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ) - main_m m)| ≤
      E_grh :=
    rho_N_block_prime_diff_at inps N L_lo y Q_mid hN1000 h2N1 hlog2N_pos hgap hP5 hP16 hP_hi hlog_P1
      hNcut10 hNcut_ge_rpow hH_ge hQ1 hQ2N hy' ha_ge ha_P
  -- Now bound `|rho_N N y - 1|` via `hbp`, `hnsq_bd`, `hdiff_m`
  have hSm_card : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) := by
    have hsub : S_m N ⊆ Finset.Icc 1 (2 * N / (P_two N - 1)) := Finset.filter_subset _ _
    have hle : (S_m N).card ≤ 2 * N / (P_two N - 1) := (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    have hdiv : ((2 * N / (P_two N - 1) : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < P_two N - 1))]
      exact_mod_cast Nat.div_mul_le_self (2 * N) (P_two N - 1)
    exact (Nat.cast_le.mpr hle).trans hdiv
  have hpref_pos : 0 < 3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) :=
    div_pos (mul_pos (by norm_num) (modelNorm5_pos _)) h1e_pos
  have hexp_b : (bp_two N).e_tail ≤ 11 / 10 ^ 18 := by
    have hraw : (bp_two N).e_tail = 1 / 10 ^ 17 + 1 / 10 ^ 21 := rfl
    rw [hraw]; norm_num
  have h8eq : 8 * (Fintype.card (bp_two N).ι : ℝ) + 4 = 4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) := by ring
  rw [hba_eq, h8eq] at hbp
  have hsum_split : ∑ n ∈ S_n, ind_lt 5 (P_two N) n =
      (∑ m ∈ S_m N, (((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ)) +
      ((S_n.filter (fun n => ¬Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card : ℝ) := by
    linarith only [hS_split, hsqf_eq]
  have hmain_comb : |rho_N N y - 1| ≤
      max (Real.exp (11 / 10 ^ 18 : ℝ) - 1) (11 / 10 ^ 18) +
      3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) *
        (E_grh + ((H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) +
          4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
            ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ)) :=
    (let hch_sub : ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i) ⊆
          ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1) := by
        intro f hf
        rw [ErdosStraus.BrunHooley.mem_choices] at hf ⊢
        exact fun j => ⟨(hf j).1, (hf j).2.trans (Nat.le_succ _)⟩
      let hch_card_le : ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i)).card : ℝ) ≤
          ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hch_sub)
      let hfac1 : (1 : ℝ) ≤ 2 * (Fintype.card (bp_two N).ι : ℝ) + 1 := by
        linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (bp_two N).ι)]
      let hch_term_le : 4 * ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i)).card : ℝ) ≤
          4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
            ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) := by
        have h1 : ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i)).card : ℝ) ≤
            (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
              ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ) :=
          hch_card_le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hfac1)
        linarith only [h1]
      rho_N_abs_combine (H_bp N : ℝ) (modelNorm5 (P_two N - 1)) (bp_two N).e_tail
        (∑ n ∈ S_n, ind_lt 5 (P_two N) n)
        ((S_n.filter (fun n => ¬Squarefree n ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)).card : ℝ)
        (∑ m ∈ S_m N, (((Finset.Ioc (max (a / m) (L_m N m)) (b / m)).filter Nat.Prime).card : ℝ))
        (∑ m ∈ S_m N, main_m m) E_grh
        ((H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))
        (4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
          ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ))
        (rho_N N y) _ h1e_pos (modelNorm5_pos _) (Nat.cast_nonneg _) hexp_b hbp.1
        (hbp.2.trans (add_le_add le_rfl hch_term_le)) hnsq_bd
        (by simpa only [Finset.sum_sub_distrib] using hdiff_m) hsum_split hrho_eq rfl)
  -- Wait: use `abs_le.mpr ⟨hlb_r, by linarith [hub_r]⟩` cleanly and bound the RHS by `1 / 10 ^ 15`
  have hfinal_err : max (Real.exp (11 / 10 ^ 18 : ℝ) - 1) (11 / 10 ^ 18) +
      3 * modelNorm5 (P_two N - 1) / (H_bp N : ℝ) *
        (E_grh + ((H_bp N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) +
          4 * (2 * (Fintype.card (bp_two N).ι : ℝ) + 1) *
            ((ErdosStraus.BrunHooley.choices (bp_two N).P (fun i => 2 * (bp_two N).r i + 1)).card : ℝ)) ≤
      1 / 10 ^ 15 :=
    rho_N_final_err_le_at inps N L_lo Q_mid h2N1 hlog2N_pos hgap hPm1_low hP_hi hNcut_ge_rpow hH_ge
      h1e_pos hQ_bnds hP5 hP16 hmN_ub hι_card hch_card hlog_r hSm_card hpref_pos
  have h := abs_le.mp (hmain_comb.trans hfinal_err)
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

noncomputable def N_cut4 (N : ℕ) : ℕ := N_cut N / 4

lemma N_cut4_bounds_ev :
    ∀ᶠ N : ℕ in atTop,
      P_two N ≤ N_cut4 N ∧ 10 ≤ N_cut4 N ∧ N_cut4 N ≤ 2 * N ∧
        (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (N_cut4 N : ℝ) := by
  have hlog : ∀ᶠ N : ℕ in atTop,
      (Real.log (2 * (N : ℝ))) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by
    have hp := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400000)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (400000 : ℝ)
    filter_upwards [hp, eventually_ge_atTop 2] with N hN _
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hN' : (400000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 400000 : ℝ) :=
      hN.trans (Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by norm_num))
    have hsub := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2Npos (1 / 400000 : ℝ))).trans (by linarith)
    rw [Real.log_rpow h2Npos] at hsub
    have hl1 : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hN' (Real.rpow_nonneg h2Npos.le (1 / 400000 : ℝ))
      have hsub2 : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 400000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 400000 : ℝ) := by
        linarith
      calc Real.log (2 * (N : ℝ)) ≤ _ := hsub2
        _ = (2 * (N : ℝ)) ^ (1 / 400000 + 1 / 400000 : ℝ) := (Real.rpow_add h2Npos _ _).symm
        _ ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hln : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    calc (Real.log (2 * (N : ℝ))) ^ 10 ≤ ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ 10 := pow_le_pow_left₀ hln hl1 10
      _ = (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by rw [← Real.rpow_mul_natCast h2Npos.le]; congr 1; norm_num
  have hrp100 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (100 : ℝ)
  filter_upwards [hiI_bounds_ev, P_two_bounds_ev, hlog, hrp100,
      eventually_ge_atTop 4] with N ⟨_, hNcut2N, _⟩ hP hlog10 hrp hN4
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have h100 : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) :=
    hrp.trans (Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by norm_num))
  have hlog_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hNcut_lb : 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 - 1 < (N_cut N : ℝ) := by
    rw [N_cut]; exact Nat.sub_one_lt_floor _
  have hdiv : 2 * (N : ℝ) / (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) ≤ 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hlog_pos 10) hlog10
  have hrpow : 2 * (N : ℝ) / (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) = (2 * (N : ℝ)) ^ (9999 / 10000 : ℝ) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos h2Npos _).ne', ← Real.rpow_add h2Npos]; norm_num
  have hNcut_big : 4 * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) + 4 ≤ (N_cut N : ℝ) := by
    have hmul : 8 * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (9999 / 10000 : ℝ) := by
      calc 8 * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * (N : ℝ)) ^ (1 / 10000 + 999 / 1000 : ℝ) := (Real.rpow_add h2Npos _ _).symm
        _ ≤ (2 * (N : ℝ)) ^ (9999 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h100' : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) :=
      h100.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    linarith
  have hdiv4 : (N_cut N : ℝ) ≤ 4 * (N_cut4 N : ℝ) + 3 := by
    have : N_cut N ≤ 4 * N_cut4 N + 3 := by dsimp [N_cut4]; omega
    exact_mod_cast this
  have hr4 : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (N_cut4 N : ℝ) := by linarith
  have h10 : 10 ≤ N_cut4 N := by
    have h1 : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) :=
      h100.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    exact_mod_cast (by linarith : (10 : ℝ) ≤ (N_cut4 N : ℝ))
  have hP_le : P_two N ≤ N_cut4 N := by
    have hPz := hP.2.2.1
    have hz_lt : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := by
      rw [z_chen]; exact Nat.ceil_lt_add_one (by positivity)
    have h18 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := by
      have ha : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
        (by linarith : (2 : ℝ) ≤ 100).trans (h100.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      have hb : (2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := by
        calc (2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right ha (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 8 + 1 / 8 : ℝ) := (Real.rpow_add h2Npos _ _).symm
          _ ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    have hPr : (P_two N : ℝ) ≤ (N_cut4 N : ℝ) := by
      have hPz_r : (P_two N : ℝ) ≤ (z_chen N : ℝ) := by exact_mod_cast hPz
      linarith
    exact_mod_cast hPr
  exact ⟨hP_le, h10, (Nat.div_le_self _ _).trans hNcut2N, hr4⟩

lemma rho_N_bounds_ev4 (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ y ∈ Finset.Icc (N_cut4 N) (2 * N),
      1 - 1 / 10 ^ 15 ≤ rho_N N y ∧ rho_N N y ≤ 1 + 1 / 10 ^ 15 := by
  have hlog_rp1 := log_le_rpow_ev (12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2))
    14 (1 / 10000 : ℝ) (by norm_num)
  have hrp_main := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (10 ^ 25 : ℝ)
  filter_upwards [N_cut4_bounds_ev, P_two_bounds_ev, hiI_bounds_ev, bp_two_meta_bounds_ev, modelNorm5_tight_eventually,
      hlog_rp1, hrp_main, eventually_ge_atTop 1000] with
      N ⟨hL4_P, hL4_10, hL4_2N, hL4_rpow⟩ hP ⟨_, hNcut2N, hNcut10⟩ ⟨hι_card, hch_card⟩ hmn5 hlog_r hrpN hN1000
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hgap : (10 ^ 25 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) :=
    hrpN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  have hP5 := hP.1
  have hP16 := hP.2.1
  have hPNcut := hP.2.2.2.2.2.1
  have hexp1 := hP.2.2.2.2.2.2.1
  have hPm1_low := hP.2.2.2.2.2.2.2.1
  have hP_hi := hP.2.2.2.2.2.2.2.2.1
  have hlog_P1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
  have hmN_ub : modelNorm5 (P_two N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) :=
    (modelNorm5_mono (by omega : P_two N - 1 ≤ z_chen N - 1)).trans hmn5.2.2.2
  have hmN_ge1 : (1 : ℝ) ≤ modelNorm5 (P_two N - 1) := modelNorm5_ge_one _
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hNcut_lb : 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 - 1 < (N_cut N : ℝ) := by
    rw [N_cut]; exact Nat.sub_one_lt_floor _
  have hNcut_ge_rpow : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (N_cut N : ℝ) := by
    have hlog10 : (Real.log (2 * (N : ℝ))) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by
      have hl : (Real.log (2 * (N : ℝ))) ^ 10 ≤
          12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) *
            (Real.log (2 * (N : ℝ)) + 1) ^ 14 := by
        have hpos1 : (1 : ℝ) ≤ 12 * ((bpS_K0 : ℝ) + 20) * (inps.grh_C + 2) * (2 ^ 36 * (bp_two 0).Cfin + 2) := by
          have ha : (1 : ℝ) ≤ 12 * ((bpS_K0 : ℝ) + 20) := by linarith [show (0 : ℝ) ≤ bpS_K0 from Nat.cast_nonneg _]
          have hb : (2 : ℝ) ≤ inps.grh_C + 2 := by linarith [inps.grh_C_pos]
          have hc : (2 : ℝ) ≤ 2 ^ 36 * (bp_two 0).Cfin + 2 := by linarith [(bp_two 0).hCfin_pos]
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha (by linarith)) (by linarith)
        have h14 : (Real.log (2 * (N : ℝ))) ^ 10 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 14 := by
          calc (Real.log (2 * (N : ℝ))) ^ 10 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 10 :=
                pow_le_pow_left₀ hlog2N_pos.le (by linarith) 10
            _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 14 :=
                pow_le_pow_right₀ (by linarith) (by decide)
        exact h14.trans (le_mul_of_one_le_left (by positivity) hpos1)
      exact hl.trans hlog_r
    have hdiv : 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 ≥ 2 * (N : ℝ) / (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlog2N_pos 10) hlog10
    have hrpow : 2 * (N : ℝ) / (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) = (2 * (N : ℝ)) ^ (9999 / 10000 : ℝ) := by
      have hp : (2 * (N : ℝ)) ^ (9999 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) = 2 * (N : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [div_eq_iff (Real.rpow_pos_of_pos (by positivity) _).ne', hp]
    have hsplit : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (9999 / 10000 : ℝ) := by
      have hmul : 2 * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (9999 / 10000 : ℝ) := by
        have h1 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
        calc 2 * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 10000 + 999 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ (2 * (N : ℝ)) ^ (9999 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    linarith
  have hH_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) ≤ (H_bp N : ℝ) ∧
      (H_bp N : ℝ) ≤ (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) - 1 < (H_bp N : ℝ) := by rw [H_bp]; exact Nat.sub_one_lt_floor _
    have h2 : (H_bp N : ℝ) ≤ (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) := by rw [H_bp]; exact Nat.floor_le (by positivity)
    have h1r : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) := by
      have : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
      calc (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
        _ ≤ (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    exact ⟨by linarith, h2⟩
  have hH_le_half : 2 * H_bp N ≤ N_cut4 N := by
    have h993 : 2 * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10000 : ℝ) ≤ 1 / 1000)
        linarith
      calc 2 * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 * (N : ℝ)) ^ (1 / 1000 + 993 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
        _ ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    exact_mod_cast (show (2 * H_bp N : ℝ) ≤ (N_cut4 N : ℝ) by push_cast; linarith [hH_ge.2, h993, hL4_rpow])
  have h1e_pos : (0 : ℝ) < (H_bp N : ℝ) := by
    have : (0 : ℝ) < (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (993 / 1000 : ℝ) := by positivity
    linarith [hH_ge.1]
  have hH1 : 1 ≤ H_bp N := by exact_mod_cast (show (0 : ℝ) < (H_bp N : ℝ) from h1e_pos)
  let Q_mid := Nat.floor ((2 * (N : ℝ)) ^ (498 / 1000 : ℝ))
  have hQ_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) ≤ (Q_mid : ℝ) ∧
      (Q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) - 1 < (Q_mid : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (Q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have h1r : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) := by
      have : (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    exact ⟨by linarith, h2⟩
  have hQ1 : 1 ≤ Q_mid := by
    have : (1 : ℝ) ≤ (Q_mid : ℝ) := by
      have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (498 / 1000 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10000 : ℝ) ≤ 498 / 1000)
        linarith
      linarith [hQ_bnds.1]
    exact_mod_cast this
  have hQ2N : Q_mid ≤ 2 * N := by
    have : (Q_mid : ℝ) ≤ 2 * (N : ℝ) :=
      hQ_bnds.2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (498 / 1000 : ℝ) ≤ 1))
    exact_mod_cast this
  intro y hy
  exact rho_N_pt_bound_at inps N (N_cut4 N) y Q_mid hN1000 h2N1 hlog2N_pos hgap hP5 hP16 hP_hi hlog_P1
    hL4_10 hL4_rpow hH_ge hPm1_low h1e_pos hQ1 hQ2N hQ_bnds hmN_ub hι_card hch_card hlog_r
    (Finset.mem_Icc.mp hy)



lemma rho_N_bounds_ev (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ y ∈ Finset.Icc (N_cut N) (2 * N),
      1 - 1 / 10 ^ 15 ≤ rho_N N y ∧ rho_N N y ≤ 1 + 1 / 10 ^ 15 :=
  (rho_N_bounds_ev4 inps).mono fun _ h y hy =>
    h y (Finset.mem_Icc.mpr ⟨(Nat.div_le_self _ _).trans (Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hy).2⟩)

lemma w_N_bounds_ev4 (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop,
      (∀ y ∈ Finset.Icc (N_cut4 N) (2 * N),
        1 - 2 / 10 ^ 15 ≤ w_N N y ∧ w_N N y ≤ 1 + 2 / 10 ^ 15 ∧
        w_N N y * rho_N N y = 1) ∧
      (∀ (φ : ℕ → ℕ), Monotone φ → ∀ (L U : ℕ), L ≤ U →
        (∀ k ∈ Finset.Icc L U, φ k ∈ Finset.Icc (N_cut4 N) (2 * N)) →
          |w_N N (φ U)| + ∑ k ∈ Finset.Ico L U, |w_N N (φ (k + 1)) - w_N N (φ k)| ≤
            24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1)) ∧
      (∀ (H_step Q_mid y₁ y₂ : ℕ),
        1 ≤ Q_mid → Q_mid ≤ 2 * N → N_cut4 N ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * N → y₂ - y₁ ≤ H_step →
        |w_N N y₁ - w_N N y₂| ≤
          12 * modelNorm5 (P_two N - 1) *
            (2 * (H_step : ℝ) / (N_cut4 N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
              (Q_mid : ℝ) ^ 2 / (N_cut4 N : ℝ) + (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) +
              (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) := by
  filter_upwards [N_cut4_bounds_ev, rho_N_bounds_ev4 inps, rho_N_tv_le, P_two_bounds_ev, hiI_bounds_ev, eventually_ge_atTop 2] with
      N ⟨hL4_P, hL4_10, _, _⟩ hrho htv hP ⟨_, _, hNcut10⟩ hN2
  have hρ_half : ∀ y ∈ Finset.Icc (N_cut4 N) (2 * N), 1 / 2 ≤ rho_N N y ∧ rho_N N y ≤ 2 := fun y hy => by
    have := hrho y hy; constructor <;> linarith
  have hw_pt : ∀ y ∈ Finset.Icc (N_cut4 N) (2 * N),
      1 - 2 / 10 ^ 15 ≤ w_N N y ∧ w_N N y ≤ 1 + 2 / 10 ^ 15 ∧ w_N N y * rho_N N y = 1 := by
    intro y hy
    have hr := hrho y hy
    have hr_pos : 0 < rho_N N y := by linarith
    have heq : w_N N y * rho_N N y = 1 := by rw [w_N, inv_mul_cancel₀ hr_pos.ne']
    have hdiff : w_N N y - 1 = (1 - rho_N N y) / rho_N N y := by
      rw [w_N]; field_simp [hr_pos.ne']
    have habs : |w_N N y - 1| ≤ 2 * |rho_N N y - 1| := by
      rw [hdiff, abs_div, abs_of_pos hr_pos, abs_sub_comm 1 (rho_N N y)]
      exact div_le_iff₀ hr_pos |>.mpr (by
        calc |rho_N N y - 1| ≤ 2 * |rho_N N y - 1| * (1 / 2 : ℝ) := by linarith
          _ ≤ 2 * |rho_N N y - 1| * rho_N N y :=
              mul_le_mul_of_nonneg_left (hρ_half y hy).1 (by positivity))
    have h15 : |rho_N N y - 1| ≤ 1 / 10 ^ 15 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hb2 : |w_N N y - 1| ≤ 2 / 10 ^ 15 := habs.trans (by linarith [h15])
    exact ⟨(abs_le.mp hb2).1 |> fun h => by linarith, (abs_le.mp hb2).2 |> fun h => by linarith, heq⟩
  refine ⟨hw_pt, ?_, ?_⟩
  · intro φ hφ L U hLU hφ_mem
    have hdiff : ∀ k ∈ Finset.Ico L U, |w_N N (φ (k + 1)) - w_N N (φ k)| ≤
        4 * |rho_N N (φ (k + 1)) - rho_N N (φ k)| := by
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have hr1 := hρ_half _ (hφ_mem k (Finset.mem_Icc.mpr ⟨hk'.1, hk'.2.le⟩))
      have hr2 := hρ_half _ (hφ_mem (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩))
      have hr1_pos : 0 < rho_N N (φ k) := by linarith
      have hr2_pos : 0 < rho_N N (φ (k + 1)) := by linarith
      rw [w_N, w_N, inv_sub_inv hr2_pos.ne' hr1_pos.ne', abs_div, abs_mul,
        abs_of_pos hr2_pos, abs_of_pos hr1_pos, abs_sub_comm (rho_N N (φ k))]
      refine div_le_iff₀ (mul_pos hr2_pos hr1_pos) |>.mpr ?_
      calc |rho_N N (φ (k + 1)) - rho_N N (φ k)|
          = 4 * |rho_N N (φ (k + 1)) - rho_N N (φ k)| * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by ring
        _ ≤ 4 * |rho_N N (φ (k + 1)) - rho_N N (φ k)| * (rho_N N (φ (k + 1)) * rho_N N (φ k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hr2.1 hr1.1 (by positivity) (by positivity)) (by positivity)
    have hwU : |w_N N (φ U)| ≤ 4 * |rho_N N (φ U)| := by
      have h1 := hw_pt _ (hφ_mem U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))
      have h2 := hρ_half _ (hφ_mem U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    have htv_bnd := htv φ hφ L U hLU
    calc |w_N N (φ U)| + ∑ k ∈ Finset.Ico L U, |w_N N (φ (k + 1)) - w_N N (φ k)|
        ≤ 4 * |rho_N N (φ U)| + 4 * ∑ k ∈ Finset.Ico L U, |rho_N N (φ (k + 1)) - rho_N N (φ k)| := by
          rw [Finset.mul_sum]; linarith [Finset.sum_le_sum hdiff]
      _ ≤ 4 * (6 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1)) := by
          linarith [htv_bnd]
      _ = 24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1) := by ring
  · intro H_step Q_mid y₁ y₂ hQ1 hQ2N hNc1 hy12 hy2N hdiff
    have hr1 := hρ_half y₁ (Finset.mem_Icc.mpr ⟨hNc1, hy12.trans hy2N⟩)
    have hr2 := hρ_half y₂ (Finset.mem_Icc.mpr ⟨hNc1.trans hy12, hy2N⟩)
    have hosc := rho_N_osc_le_at N (N_cut4 N) y₁ y₂ H_step Q_mid (le_trans one_le_two hN2) (le_trans (by decide) hL4_10) hNc1 hy12 hy2N hdiff hQ1 hQ2N
      hP.1 (lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le (by decide) hP.1) one_pos) hL4_P) hP.2.2.2.2.2.2.1
    have hr1_pos : 0 < rho_N N y₁ := by linarith
    have hr2_pos : 0 < rho_N N y₂ := by linarith
    rw [w_N, w_N, inv_sub_inv hr1_pos.ne' hr2_pos.ne', abs_div, abs_mul,
      abs_of_pos hr1_pos, abs_of_pos hr2_pos, abs_sub_comm (rho_N N y₂)]
    have h1 : |rho_N N y₁ - rho_N N y₂| / (rho_N N y₁ * rho_N N y₂) ≤ 4 * |rho_N N y₁ - rho_N N y₂| := by
      rw [div_le_iff₀ (mul_pos hr1_pos hr2_pos)]
      calc |rho_N N y₁ - rho_N N y₂|
          = 4 * |rho_N N y₁ - rho_N N y₂| * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by ring
        _ ≤ 4 * |rho_N N y₁ - rho_N N y₂| * (rho_N N y₁ * rho_N N y₂) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hr1.1 hr2.1 (by positivity) (by positivity)) (by positivity)
    exact h1.trans (by linarith)

/-! ### Stage 2 Part B: `G₂_U`, `G₂_w`, and `stage2_G2_fourier_bound` -/

noncomputable def B_fn (N : ℕ) (w_b : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ B_set N, if d ∣ q then w_b d else 0

noncomputable def G₂_U (N c : ℕ) (w_b : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] then
    ArithmeticFunction.vonMangoldt p * B_fn N w_b (p + 2)
  else 0

noncomputable def G₂_w (N c : ℕ) (w_b : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] then
    B_fn N w_b (p + 2) * (w_N N p * 3 * cramer5 (P_two N - 1) p)
  else 0


lemma w_N_osc_at (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ L_lo : ℕ, N_cut4 N ≤ L_lo → L_lo ≤ 2 * N →
      ∀ H_step Q_mid y₁ y₂ : ℕ,
        1 ≤ Q_mid → Q_mid ≤ 2 * N → L_lo ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * N → y₂ - y₁ ≤ H_step →
        |w_N N y₁ - w_N N y₂| ≤
          12 * modelNorm5 (P_two N - 1) *
            (2 * (H_step : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
              (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) +
              (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) := by
  filter_upwards [w_N_bounds_ev4 inps, N_cut4_bounds_ev, P_two_bounds_ev, eventually_ge_atTop 2] with
      N ⟨hw4_pt, _, _⟩ ⟨hL4_P, hL4_10, _, _⟩ hP hN2 L_lo hLlo_ge _ H_step Q_mid y₁ y₂ hQ1 hQ2N hL1 hy12 hy2N hdiff
  have h5 : 5 ≤ P_two N := hP.1
  have hw1 := hw4_pt y₁ (Finset.mem_Icc.mpr ⟨hLlo_ge.trans hL1, hy12.trans hy2N⟩)
  have hw2 := hw4_pt y₂ (Finset.mem_Icc.mpr ⟨hLlo_ge.trans (hL1.trans hy12), hy2N⟩)
  have hN1 : 1 ≤ N := le_trans one_le_two hN2
  have hLlo1 : 1 ≤ L_lo := (le_trans (by decide : 1 ≤ 10) hL4_10).trans hLlo_ge
  have hPm1_lt : P_two N - 1 < L_lo :=
    lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 5) h5) one_pos) (hL4_P.trans hLlo_ge)
  have hosc := rho_N_osc_le_at N L_lo y₁ y₂ H_step Q_mid hN1 hLlo1 hL1 hy12 hy2N hdiff hQ1 hQ2N
    h5 hPm1_lt hP.2.2.2.2.2.2.1
  have hp1 : 1 / 2 ≤ rho_N N y₁ := by
    by_contra! hlt
    have hwpos : 0 ≤ w_N N y₁ := by linarith [hw1.1]
    have hmul : w_N N y₁ * rho_N N y₁ ≤ (1 + 2 / 10 ^ 15) * (1 / 2) := by
      rcases le_or_gt (rho_N N y₁) 0 with h0 | h0
      · have hle0 : w_N N y₁ * rho_N N y₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwpos h0
        linarith
      · exact mul_le_mul hw1.2.1 hlt.le h0.le (by positivity)
    linarith [hw1.2.2]
  have hp2 : 1 / 2 ≤ rho_N N y₂ := by
    by_contra! hlt
    have hwpos : 0 ≤ w_N N y₂ := by linarith [hw2.1]
    have hmul : w_N N y₂ * rho_N N y₂ ≤ (1 + 2 / 10 ^ 15) * (1 / 2) := by
      rcases le_or_gt (rho_N N y₂) 0 with h0 | h0
      · have hle0 : w_N N y₂ * rho_N N y₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwpos h0
        linarith
      · exact mul_le_mul hw2.2.1 hlt.le h0.le (by positivity)
    linarith [hw2.2.2]
  have hρ1_pos : 0 < rho_N N y₁ := by linarith
  have hρ2_pos : 0 < rho_N N y₂ := by linarith
  have hrw : |w_N N y₁ - w_N N y₂| ≤ 4 * |rho_N N y₁ - rho_N N y₂| := by
    rw [w_N, w_N, inv_sub_inv hρ1_pos.ne' hρ2_pos.ne', abs_div, abs_mul, abs_of_pos hρ1_pos, abs_of_pos hρ2_pos,
      abs_sub_comm (rho_N N y₂)]
    rw [div_le_iff₀ (mul_pos hρ1_pos hρ2_pos)]
    calc |rho_N N y₁ - rho_N N y₂|
        = 4 * |rho_N N y₁ - rho_N N y₂| * ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by ring
      _ ≤ 4 * |rho_N N y₁ - rho_N N y₂| * (rho_N N y₁ * rho_N N y₂) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hp1 hp2 (by positivity) (by positivity)) (by positivity)
  exact hrw.trans (by linarith)

lemma w_N_bounds_ev (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop,
      (∀ y ∈ Finset.Icc (N_cut N) (2 * N),
        1 - 2 / 10 ^ 15 ≤ w_N N y ∧ w_N N y ≤ 1 + 2 / 10 ^ 15 ∧ w_N N y * rho_N N y = 1) ∧
      (∀ (φ : ℕ → ℕ), Monotone φ → ∀ L U : ℕ, L ≤ U →
        (∀ k ∈ Finset.Icc L U, φ k ∈ Finset.Icc (N_cut N) (2 * N)) →
        |w_N N (φ U)| + ∑ k ∈ Finset.Ico L U, |w_N N (φ (k + 1)) - w_N N (φ k)| ≤
          24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1)) ∧
      (∀ H_step Q_mid y₁ y₂ : ℕ,
        1 ≤ Q_mid → Q_mid ≤ 2 * N → N_cut N ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * N → y₂ - y₁ ≤ H_step →
        |w_N N y₁ - w_N N y₂| ≤
          12 * modelNorm5 (P_two N - 1) *
            (2 * (H_step : ℝ) / (N_cut N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
              (Q_mid : ℝ) ^ 2 / (N_cut N : ℝ) + (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) +
              (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) := by
  filter_upwards [w_N_bounds_ev4 inps, w_N_osc_at inps, hiI_bounds_ev] with
      N ⟨hw4_pt, hw4_tv, _⟩ hw_osc_at ⟨_, hNcut2N, _⟩
  have hNc4 : N_cut4 N ≤ N_cut N := Nat.div_le_self _ _
  refine ⟨fun y hy => hw4_pt y (Finset.mem_Icc.mpr ⟨hNc4.trans (Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hy).2⟩),
    fun φ hφ L U hLU hφ_mem => hw4_tv φ hφ L U hLU fun k hk =>
      Finset.mem_Icc.mpr ⟨hNc4.trans (Finset.mem_Icc.mp (hφ_mem k hk)).1, (Finset.mem_Icc.mp (hφ_mem k hk)).2⟩,
    hw_osc_at (N_cut N) hNc4 hNcut2N⟩

lemma abs_B_fn_le (N : ℕ) (w_b : ℕ → ℝ) (C_b : ℝ) (hCb : 0 ≤ C_b)
    (hw_b : ∀ d ∈ B_set N, |w_b d| ≤ C_b) (q : ℕ) :
    |B_fn N w_b q| ≤ C_b * (D_b N : ℝ) := by
  rw [B_fn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ d ∈ B_set N, |if d ∣ q then w_b d else 0| ≤ C_b := fun d hd => by
    split_ifs
    · exact hw_b d hd
    · rwa [abs_zero]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (B_set N).card ≤ D_b N :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
  have hcard_r : ((B_set N).card : ℝ) ≤ (D_b N : ℝ) := by exact_mod_cast hcard
  nlinarith only [hcard_r, hCb]

lemma cramer5_Ptwo_eq_ind_lt (N p : ℕ) :
    cramer5 (P_two N - 1) p = modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p := by
  have hP5 : 5 ≤ P_two N := le_max_left 5 _
  have hs : Finset.Icc 5 (P_two N - 1) = Finset.Ico 5 (P_two N) := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hset : primes5 (P_two N - 1) = (Finset.Ico 5 (P_two N)).filter Nat.Prime := by
    rw [primes5, hs]
  unfold cramer5 ind_lt
  rw [hset]
  split_ifs with h
  · ring
  · ring

private lemma G2_w_blk_err_at (inps : ChenGrhInputs.{0, 0}) (N L_lo Q_mid : ℕ)
    (hN1000 : 1000 ≤ N) (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hlog2N_pos : 0 < Real.log (2 * (N : ℝ)))
    (hgap : (1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hgap10k : (1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hP5 : 5 ≤ P_two N) (hPNcut : P_two N ≤ L_lo)
    (hlog_P1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ))
    (hmN_ub : modelNorm5 (P_two N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ))
    (hlog1_r : Real.log (2 * (N : ℝ)) + 1 ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hNcut10 : 10 ≤ L_lo) (hNcut2N : L_lo ≤ 2 * N)
    (hNcut_ge_rpow : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (L_lo : ℝ))
    (hH_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) ≤ (H_blk N : ℝ) ∧
      (H_blk N : ℝ) ≤ (2 * (N : ℝ)) ^ (989 / 1000 : ℝ))
    (hH_pos : 0 < H_blk N)
    (hQ_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (497 / 1000 : ℝ) ≤ (Q_mid : ℝ) ∧
      (Q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (497 / 1000 : ℝ))
    (hQ1 : 1 ≤ Q_mid) (hQ2N : Q_mid ≤ 2 * N)
    (hsum_inv_Sm : ∑ m ∈ S_m N, (1 : ℝ) / m ≤ Real.log (2 * (N : ℝ)) + 1)
    (hSm_card : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ))
    (hw_pt : ∀ y ∈ Finset.Icc (L_lo) (2 * N),
      1 - 2 / 10 ^ 15 ≤ w_N N y ∧ w_N N y ≤ 1 + 2 / 10 ^ 15 ∧ w_N N y * rho_N N y = 1)
    (hw_osc : ∀ (H_step Q_mid y₁ y₂ : ℕ),
      1 ≤ Q_mid → Q_mid ≤ 2 * N → L_lo ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * N → y₂ - y₁ ≤ H_step →
      |w_N N y₁ - w_N N y₂| ≤
        12 * modelNorm5 (P_two N - 1) *
          (2 * (H_step : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
            (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_step : ℝ) / ((Q_mid : ℝ) ^ 2) +
            (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) :
    ∀ y : ℕ, L_lo + H_blk N ≤ y → y ≤ 2 * N →
      |3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
          ∑ j ∈ Finset.Ioc (max ((y - H_blk N) / m) (L_m N m)) (y / m),
            w_N N (m * j) / Real.log (j : ℝ) -
        (H_blk N : ℝ)| ≤ (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) := by
  intro y hy_lb hy2N
  have hmn_nn : 0 ≤ modelNorm5 (P_two N - 1) := (modelNorm5_pos _).le
  have h2N_nn : (0 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [h2N1]
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [h2N1]
  have hSm_nn : (0 : ℝ) ≤ ((S_m N).card : ℝ) := Nat.cast_nonneg _
  let a := y - H_blk N
  have hNc_le_a : L_lo ≤ a := by omega
  have ha_y : y - a = H_blk N := by dsimp [a]; omega
  have ha_le_y : a ≤ y := Nat.sub_le y (H_blk N)
  have hy_mem : y ∈ Finset.Icc (L_lo) (2 * N) := Finset.mem_Icc.mpr ⟨by omega, hy2N⟩
  have hw_y := hw_pt y hy_mem
  have hH_eq : (H_blk N : ℝ) = 3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
      if m * L_m N m < y then w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0 := by
    have hr_eq : (H_blk N : ℝ) = (H_blk N : ℝ) * (w_N N y * rho_N N y) := by rw [hw_y.2.2, mul_one]
    conv_lhs => rw [hr_eq, rho_N]
    have hcomm : (H_blk N : ℝ) * (w_N N y * (3 * modelNorm5 (P_two N - 1) *
        ∑ m ∈ S_m N, if m * L_m N m < y then 1 / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0)) =
        3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
          (H_blk N : ℝ) * w_N N y * (if m * L_m N m < y then 1 / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0) := by
      calc (H_blk N : ℝ) * (w_N N y * (3 * modelNorm5 (P_two N - 1) *
            ∑ m ∈ S_m N, if m * L_m N m < y then 1 / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0))
          = 3 * modelNorm5 (P_two N - 1) * ((H_blk N : ℝ) * w_N N y *
            ∑ m ∈ S_m N, if m * L_m N m < y then 1 / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0) := by ring
        _ = 3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
            (H_blk N : ℝ) * w_N N y * (if m * L_m N m < y then 1 / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0) := by
              rw [Finset.mul_sum]
    conv_lhs => rw [hcomm]
    refine congrArg (3 * modelNorm5 (P_two N - 1) * ·) (Finset.sum_congr rfl fun m _ => ?_)
    by_cases hm_lt : m * L_m N m < y
    · simp only [hm_lt, ↓reduceIte, one_div]; ring
    · simp only [hm_lt, ↓reduceIte]; ring
  have hdiff_eq :
      3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
          ∑ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m),
            w_N N (m * j) / Real.log (j : ℝ) - (H_blk N : ℝ) =
        3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
          ((∑ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m), w_N N (m * j) / Real.log (j : ℝ)) -
            (if m * L_m N m < y then w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0)) := by
    conv_lhs => rhs; rw [hH_eq]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff_eq, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (modelNorm5_pos _).le)]
  have hosc_blk : ∀ y₁ : ℕ, a ≤ y₁ → y₁ ≤ y → |w_N N y₁ - w_N N y| ≤
      12 * modelNorm5 (P_two N - 1) * (2 * (H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
        (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
        (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) := fun y₁ hy1a hy1y =>
    hw_osc (H_blk N) Q_mid y₁ y hQ1 hQ2N (hNc_le_a.trans hy1a) hy1y hy2N (by dsimp [a] at *; omega)
  have hosc_num : 12 * modelNorm5 (P_two N - 1) * (2 * (H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
      (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
      (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) ≤ (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) := by
    have ha1 : 2 * (H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ≤ (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := by
      have h999_pos : (0 : ℝ) < (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have h1_div : 2 * (H_blk N : ℝ) / (L_lo : ℝ) ≤ 2 * (H_blk N : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) h999_pos hNcut_ge_rpow
      have hd : 2 * (H_blk N : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) := by
        have hnum : 2 * (H_blk N : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤
            2 * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_bnds.2 (by norm_num)) h999_pos.le
        have heq : 2 * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) =
            2 * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) := by
          rw [mul_div_assoc, ← Real.rpow_sub (by positivity)]; congr 2; norm_num
        exact hnum.trans_eq heq
      have hm1 : 2 * (H_blk N : ℝ) / (L_lo : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) := h1_div.trans hd
      calc _ ≤ 2 * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) :=
            mul_le_mul hm1 hlog1_r (by positivity) (by positivity)
        _ ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
            have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
        _ = (2 * (N : ℝ)) ^ (1 / 100000 + (-10 / 1000) + 1 / 100000 : ℝ) := by
            rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
        _ ≤ (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have ha2 : (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) ≤ (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := by
      have hq2 : (Q_mid : ℝ) ^ 2 ≤ (2 * (N : ℝ)) ^ (994 / 1000 : ℝ) := by
        calc (Q_mid : ℝ) ^ 2 ≤ ((2 * (N : ℝ)) ^ (497 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_bnds.2 2
          _ = (2 * (N : ℝ)) ^ (994 / 1000 : ℝ) := by rw [← Real.rpow_mul_natCast (by positivity)]; push_cast; congr 1; norm_num
      have h := div_le_div₀ (by positivity) hq2 (by positivity) hNcut_ge_rpow
      have heq : (2 * (N : ℝ)) ^ (994 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) = (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := by
        rw [← Real.rpow_sub (by positivity)]; congr 1; norm_num
      linarith
    have ha3 : (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) ≤ 4 * (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := by
      have hq2 : (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (994 / 1000 : ℝ) ≤ (Q_mid : ℝ) ^ 2 := by
        calc (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (994 / 1000 : ℝ) = ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (497 / 1000 : ℝ)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
              push_cast; congr 2; norm_num
          _ ≤ (Q_mid : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_bnds.1 2
      have h := div_le_div₀ (by positivity) hH_bnds.2 (by positivity) hq2
      have heq : (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) / ((1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (994 / 1000 : ℝ)) =
          4 * (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := by
        calc (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) / ((1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (994 / 1000 : ℝ))
            = 4 * ((2 * (N : ℝ)) ^ (989 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (994 / 1000 : ℝ)) := by ring
          _ = 4 * (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := by rw [← Real.rpow_sub (by positivity)]; congr 2; norm_num
      linarith
    have ha4 : (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := by
      have h := div_le_div₀ (by positivity) hlog1_r (by positivity) hQ_bnds.1
      have heq : (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (497 / 1000 : ℝ)) =
          2 * (2 * (N : ℝ)) ^ (1 / 100000 - 497 / 1000 : ℝ) := by
        calc (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (497 / 1000 : ℝ))
            = 2 * ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ) / (2 * (N : ℝ)) ^ (497 / 1000 : ℝ)) := by ring
          _ = 2 * (2 * (N : ℝ)) ^ (1 / 100000 - 497 / 1000 : ℝ) := by rw [← Real.rpow_sub (by positivity)]
      rw [heq] at h
      exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num))
    have hsum8 : 2 * (H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
        (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
        (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ) ≤ 8 * (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ) := by linarith
    have h96 : (96 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by linarith
    calc _ ≤ 12 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (8 * (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmN_ub (by norm_num)) hsum8 (by positivity) (by positivity)
      _ = 96 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ)) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (-5 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right h96 (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 / 100000 + (2 / 10000000 + (-5 / 1000)) : ℝ) := by
          rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      _ ≤ (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  -- Bound term-by-term over `m ∈ S_m N` separating `m * L_m N m < a` vs `¬(m * L_m N m < a)`
  let oscB : ℝ := (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ)
  have hpt_m : ∀ m ∈ S_m N,
      |(∑ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m), w_N N (m * j) / Real.log (j : ℝ)) -
        (if m * L_m N m < y then w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0)| ≤
        4 + (H_blk N : ℝ) * oscB * (1 / (m : ℝ)) +
        2 * (H_blk N : ℝ) * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) +
        (if a ≤ m * L_m N m ∧ m * L_m N m < y then 2 * (H_blk N : ℝ) / (m : ℝ) else 0) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
    have hLm : P_two N - 1 ≤ L_m N m := L_m_ge hm
    by_cases hma : m * L_m N m < a
    · have hmy : m * L_m N m < y := lt_of_lt_of_le hma ha_le_y
      have hLm_le_a : L_m N m ≤ a / m := (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; exact hma.le)
      have hmax_eq : max (a / m) (L_m N m) = a / m := max_eq_left hLm_le_a
      have hnot_bd : ¬(a ≤ m * L_m N m ∧ m * L_m N m < y) := fun h => by omega
      rw [hmax_eq, ite_eq_left_of_eq_true _ _ (eq_true hmy), ite_eq_right_of_eq_false _ _ (eq_false hnot_bd), add_zero]
      have hy_m_gt : ((P_two N - 1 : ℕ) : ℝ) ≤ (y : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]
        have hmul_nat : (P_two N - 1) * m ≤ y := by
          calc (P_two N - 1) * m = m * (P_two N - 1) := mul_comm _ _
            _ ≤ m * L_m N m := Nat.mul_le_mul_left m hLm
            _ ≤ y := hmy.le
        exact_mod_cast hmul_nat
      have hP1_pos_r : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P_two N - 1)
      have hy_pos_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      have hlog_ym : 1 ≤ Real.log ((y : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log hP1_pos_r hy_m_gt)
      have hlen_bds : (H_blk N : ℝ) / (m : ℝ) - 1 ≤ ((y / m - a / m : ℕ) : ℝ) ∧
          ((y / m - a / m : ℕ) : ℝ) ≤ (H_blk N : ℝ) / (m : ℝ) + 1 := by
        have hab_div : a / m ≤ y / m := Nat.div_le_div_right ha_le_y
        have h1 : ((a : ℝ) / m - 1 < (a / m : ℕ)) ∧ ((a / m : ℕ) : ℝ) ≤ (a : ℝ) / m := by
          have := Nat.lt_mul_div_succ a hm1
          constructor
          · rw [sub_lt_iff_lt_add, div_lt_iff₀ hmr]; exact_mod_cast (by linarith only [this])
          · rw [le_div_iff₀ hmr]; exact_mod_cast Nat.div_mul_le_self a m
        have h2 : ((y : ℝ) / m - 1 < (y / m : ℕ)) ∧ ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / m := by
          have := Nat.lt_mul_div_succ y hm1
          constructor
          · rw [sub_lt_iff_lt_add, div_lt_iff₀ hmr]; exact_mod_cast (by linarith only [this])
          · rw [le_div_iff₀ hmr]; exact_mod_cast Nat.div_mul_le_self y m
        have hcast : ((y / m - a / m : ℕ) : ℝ) = (y / m : ℕ) - (a / m : ℕ) := Nat.cast_sub hab_div
        have ha_y' : (H_blk N : ℝ) / m = (y : ℝ) / m - (a : ℝ) / m := by
          rw [← ha_y, Nat.cast_sub ha_le_y]; ring
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hcast, ha_y']
      have hj_err : ∀ j ∈ Finset.Ioc (a / m) (y / m),
          |w_N N (m * j) / Real.log (j : ℝ) - w_N N y / Real.log ((y : ℝ) / (m : ℝ))| ≤
            oscB + 2 * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) := by
        intro j hj
        have hji := Finset.mem_Ioc.mp hj
        have hja : a < m * j := by
          have := hji.1; rw [Nat.div_lt_iff_lt_mul hm1] at this; rw [mul_comm] at this; exact this
        have hjy : m * j ≤ y := by
          have := hji.2; rw [Nat.le_div_iff_mul_le hm1] at this; rw [mul_comm] at this; exact this
        have hj_ge_P : ((P_two N - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : P_two N - 1 ≤ j)
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
        have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
        have hNcut_pos : (0 : ℝ) < (L_lo : ℝ) := by exact_mod_cast (by omega : 0 < L_lo)
        have hlog_j : 1 ≤ Real.log (j : ℝ) := hlog_P1.trans (Real.log_le_log hP1_pos_r hj_ge_P)
        have hosc_j := (hosc_blk (m * j) hja.le hjy).trans hosc_num
        have hinv_diff : |1 / Real.log (j : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ))| ≤
            3 * (H_blk N : ℝ) / (L_lo : ℝ) := by
          have hj_le_ym : (j : ℝ) ≤ (y : ℝ) / (m : ℝ) :=
            (le_div_iff₀ hmr).mpr (by exact_mod_cast (show j * m ≤ y by rw [mul_comm]; exact hjy))
          have hlog_j_le := Real.log_le_log hj_pos hj_le_ym
          have hdiff_nn : 0 ≤ 1 / Real.log (j : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ)) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith only [hlog_j]) hlog_j_le)
          rw [abs_of_nonneg hdiff_nn]
          have hnum : Real.log ((y : ℝ) / (m : ℝ)) - Real.log (j : ℝ) ≤ 3 * (H_blk N : ℝ) / (L_lo : ℝ) := by
            rw [← Real.log_div (div_pos hy_pos_r hmr).ne' hj_pos.ne']
            have hm_j_r : (a : ℝ) ≤ (m : ℝ) * (j : ℝ) := by
              have : ((a : ℕ) : ℝ) ≤ ((m * j : ℕ) : ℝ) := Nat.cast_le.mpr hja.le
              simpa only [Nat.cast_mul] using this
            have hratio : ((y : ℝ) / (m : ℝ)) / (j : ℝ) ≤ (y : ℝ) / (a : ℝ) := by
              rw [show ((y : ℝ) / (m : ℝ)) / (j : ℝ) = (y : ℝ) / ((m : ℝ) * (j : ℝ)) by ring]
              exact div_le_div_of_nonneg_left hy_pos_r.le ha_pos hm_j_r
            have h1 : Real.log (((y : ℝ) / (m : ℝ)) / (j : ℝ)) ≤ (y : ℝ) / (a : ℝ) - 1 :=
              (Real.log_le_log (div_pos (div_pos hy_pos_r hmr) hj_pos) hratio).trans
                (Real.log_le_sub_one_of_pos (div_pos hy_pos_r ha_pos))
            have hya : (y : ℝ) / (a : ℝ) - 1 = (H_blk N : ℝ) / (a : ℝ) := by
              have : (y : ℝ) - (a : ℝ) = (H_blk N : ℝ) := by exact_mod_cast ha_y
              rw [div_sub_one ha_pos.ne', this]
            have hle_a : (H_blk N : ℝ) / (a : ℝ) ≤ 3 * (H_blk N : ℝ) / (L_lo : ℝ) := by
              rw [div_le_div_iff₀ ha_pos hNcut_pos]
              have hNa : (L_lo : ℝ) ≤ (a : ℝ) := by exact_mod_cast hNc_le_a
              have hHa : 0 ≤ (H_blk N : ℝ) * (a : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have h1a := mul_le_mul_of_nonneg_left hNa (Nat.cast_nonneg (H_blk N))
              linarith only [h1a, hHa]
            linarith only [h1, hya, hle_a]
          have hsub_eq : 1 / Real.log (j : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ)) =
              (Real.log ((y : ℝ) / (m : ℝ)) - Real.log (j : ℝ)) / (Real.log (j : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) := by
            field_simp [(show (0 : ℝ) < Real.log (j : ℝ) by linarith only [hlog_j]).ne',
              (show (0 : ℝ) < Real.log ((y : ℝ) / (m : ℝ)) by linarith only [hlog_ym]).ne']
          rw [hsub_eq]
          have hmul_ge1 : 1 ≤ Real.log (j : ℝ) * Real.log ((y : ℝ) / (m : ℝ)) :=
            one_le_mul_of_one_le_of_one_le hlog_j (hlog_j.trans hlog_j_le)
          exact (div_le_self (sub_nonneg.mpr hlog_j_le) hmul_ge1).trans hnum
        have hrew_j : w_N N (m * j) / Real.log (j : ℝ) - w_N N y / Real.log ((y : ℝ) / (m : ℝ)) =
            (w_N N (m * j) - w_N N y) / Real.log (j : ℝ) +
            w_N N y * (1 / Real.log (j : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ))) := by ring
        rw [hrew_j]
        have ht1 : |(w_N N (m * j) - w_N N y) / Real.log (j : ℝ)| ≤ oscB := by
          rw [abs_div, abs_of_pos (by linarith only [hlog_j] : (0 : ℝ) < Real.log (j : ℝ))]
          exact (div_le_self (abs_nonneg _) hlog_j).trans hosc_j
        have ht2 : |w_N N y * (1 / Real.log (j : ℝ) - 1 / Real.log ((y : ℝ) / (m : ℝ)))| ≤
            2 * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (by linarith only [hw_y.1] : 0 ≤ w_N N y)]
          exact mul_le_mul (by linarith only [hw_y.2.1]) hinv_diff (abs_nonneg _) (by norm_num)
        exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
      have hsum_j1 : |∑ j ∈ Finset.Ioc (a / m) (y / m),
            (w_N N (m * j) / Real.log (j : ℝ) - w_N N y / Real.log ((y : ℝ) / (m : ℝ)))| ≤
          ((H_blk N : ℝ) / (m : ℝ) + 1) * (oscB + 2 * (3 * (H_blk N : ℝ) / (L_lo : ℝ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun j hj => hj_err j hj).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
        exact mul_le_mul_of_nonneg_right hlen_bds.2 (by positivity)
      have hsum_j2 : |((y / m - a / m : ℕ) : ℝ) * (w_N N y / Real.log ((y : ℝ) / (m : ℝ))) -
            w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ)))| ≤ 2 := by
        have hrew : ((y / m - a / m : ℕ) : ℝ) * (w_N N y / Real.log ((y : ℝ) / (m : ℝ))) -
              w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) =
            (((y / m - a / m : ℕ) : ℝ) - (H_blk N : ℝ) / (m : ℝ)) * (w_N N y / Real.log ((y : ℝ) / (m : ℝ))) := by
          ring
        rw [hrew, abs_mul, abs_div, abs_of_nonneg (by linarith only [hw_y.1] : 0 ≤ w_N N y),
          abs_of_pos (by linarith only [hlog_ym] : (0 : ℝ) < Real.log ((y : ℝ) / (m : ℝ)))]
        have h1 : |((y / m - a / m : ℕ) : ℝ) - (H_blk N : ℝ) / (m : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨by linarith only [hlen_bds.1], by linarith only [hlen_bds.2]⟩
        have h2 : w_N N y / Real.log ((y : ℝ) / (m : ℝ)) ≤ 2 := by
          exact (div_le_self (by linarith only [hw_y.1]) hlog_ym).trans (by linarith only [hw_y.2.1])
        exact (mul_le_mul h1 h2 (div_nonneg (by linarith only [hw_y.1]) (by linarith only [hlog_ym])) zero_le_one).trans (by norm_num)
      have hosc_le1 : oscB + 2 * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) ≤ 2 := by
        have ho1 : oscB ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2N1 (by norm_num)
        have ho2 : 3 * (H_blk N : ℝ) / (L_lo : ℝ) ≤ 1 / 2 := by
          have : 6 * (H_blk N : ℝ) ≤ (L_lo : ℝ) := by
            have h6 : (6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith only [hgap10k]
            have hm : 6 * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := by
              calc _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) :=
                    mul_le_mul_of_nonneg_right h6 (by positivity)
                _ = (2 * (N : ℝ)) ^ (1 / 10000 + 989 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
                _ ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            linarith only [hH_bnds.2, hm, hNcut_ge_rpow]
          rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L_lo) : (0 : ℝ) < (L_lo : ℝ))]
          linarith only [this]
        linarith only [ho1, ho2]
      have hdiff_split : (∑ j ∈ Finset.Ioc (a / m) (y / m), w_N N (m * j) / Real.log (j : ℝ)) -
            w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) =
          (∑ j ∈ Finset.Ioc (a / m) (y / m), (w_N N (m * j) / Real.log (j : ℝ) - w_N N y / Real.log ((y : ℝ) / (m : ℝ)))) +
          (((y / m - a / m : ℕ) : ℝ) * (w_N N y / Real.log ((y : ℝ) / (m : ℝ))) -
            w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ)))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]; ring
      rw [hdiff_split]
      have htri := (abs_add_le _ _).trans (add_le_add hsum_j1 hsum_j2)
      have hexp : ((H_blk N : ℝ) / (m : ℝ) + 1) * (oscB + 2 * (3 * (H_blk N : ℝ) / (L_lo : ℝ))) + 2 =
          (oscB + 2 * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) + 2) +
          (H_blk N : ℝ) * oscB * (1 / (m : ℝ)) +
          2 * (H_blk N : ℝ) * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) := by ring
      rw [hexp] at htri
      linarith only [htri, hosc_le1]
    · have hma' : a ≤ m * L_m N m := Nat.le_of_not_lt hma
      by_cases hmy : m * L_m N m < y
      · rw [if_pos hmy, if_pos ⟨hma', hmy⟩]
        have hpt_j : ∀ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m), |w_N N (m * j) / Real.log (j : ℝ)| ≤ 2 := by
          intro j hj
          have hji := Finset.mem_Ioc.mp hj
          have hj_le_y : m * j ≤ y := by
            have := hji.2; rw [Nat.le_div_iff_mul_le hm1] at this; rw [mul_comm] at this; exact this
          have hj_gt_a : a < m * j := by
            have : a / m < j := lt_of_le_of_lt (le_max_left _ _) hji.1
            rw [Nat.div_lt_iff_lt_mul hm1] at this; rw [mul_comm] at this; exact this
          have hmj_mem : m * j ∈ Finset.Icc (L_lo) (2 * N) := Finset.mem_Icc.mpr ⟨by omega, hj_le_y.trans hy2N⟩
          have hj_ge_P : ((P_two N - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
            have : L_m N m < j := lt_of_le_of_lt (le_max_right _ _) hji.1
            exact_mod_cast (by omega : P_two N - 1 ≤ j)
          have hlog_j : 1 ≤ Real.log (j : ℝ) := hlog_P1.trans (Real.log_le_log
            (by exact_mod_cast (by omega : 0 < P_two N - 1) : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ)) hj_ge_P)
          have hw_mj := hw_pt (m * j) hmj_mem
          rw [abs_div, abs_of_nonneg (by linarith only [hw_mj.1] : 0 ≤ w_N N (m * j)),
            abs_of_pos (by linarith only [hlog_j] : (0 : ℝ) < Real.log (j : ℝ))]
          exact (div_le_self (by linarith only [hw_mj.1]) hlog_j).trans (by linarith only [hw_mj.2.1])
        have hcard_j : (((Finset.Ioc (max (a / m) (L_m N m)) (y / m)).card : ℝ)) ≤ (H_blk N : ℝ) / (m : ℝ) + 1 := by
          rw [Nat.card_Ioc]
          have h1 : y / m - max (a / m) (L_m N m) ≤ y / m - a / m := Nat.sub_le_sub_left (le_max_left _ _) _
          have h2 : y / m - a / m ≤ (y - a) / m + 1 := by
            have ha1 : a < (a / m + 1) * m := (Nat.lt_mul_div_succ _ hm1).trans_eq (mul_comm _ _)
            have hy2 : (y / m) * m ≤ y := Nat.div_mul_le_self _ _
            by_cases hle : y / m ≤ a / m + 1
            · calc y / m - a / m ≤ 1 := by omega
                _ ≤ (y - a) / m + 1 := Nat.le_add_left _ _
            · let d := y / m - a / m - 1
              have hd_eq : y / m = a / m + 1 + d := by omega
              have h3 : d * m < y - a := by
                rw [hd_eq, Nat.add_mul] at hy2
                omega
              have h4 : y - a < ((y - a) / m + 1) * m := (Nat.lt_mul_div_succ (y - a) hm1).trans_eq (mul_comm _ _)
              by_contra hcon
              have hle_d : (y - a) / m + 1 ≤ d := by omega
              have hmul_le : ((y - a) / m + 1) * m ≤ d * m := Nat.mul_le_mul_right _ hle_d
              omega
          have h3 : (((y - a) / m : ℕ) : ℝ) ≤ (H_blk N : ℝ) / (m : ℝ) := by
            rw [le_div_iff₀ hmr, ← ha_y]; exact_mod_cast Nat.div_mul_le_self (y - a) m
          have h4 : ((y / m - max (a / m) (L_m N m) : ℕ) : ℝ) ≤ (((y - a) / m : ℕ) : ℝ) + 1 := by
            exact_mod_cast (h1.trans h2)
          linarith only [h3, h4]
        have hsum_abs : |∑ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m), w_N N (m * j) / Real.log (j : ℝ)| ≤
            2 * (H_blk N : ℝ) / (m : ℝ) + 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine (Finset.sum_le_sum fun j hj => hpt_j j hj).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          calc (((Finset.Ioc (max (a / m) (L_m N m)) (y / m)).card : ℝ)) * 2
              ≤ ((H_blk N : ℝ) / (m : ℝ) + 1) * 2 := mul_le_mul_of_nonneg_right hcard_j zero_le_two
            _ = 2 * (H_blk N : ℝ) / (m : ℝ) + 2 := by ring
        have hP1_pos_r : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P_two N - 1)
        have hgt_ym : ((P_two N - 1 : ℕ) : ℝ) ≤ (y : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hmr]
          have hmul_nat : (P_two N - 1) * m ≤ y := by
            calc (P_two N - 1) * m = m * (P_two N - 1) := mul_comm _ _
              _ ≤ m * L_m N m := Nat.mul_le_mul_left m hLm
              _ ≤ y := hmy.le
          exact_mod_cast hmul_nat
        have hlog_ym : 1 ≤ Real.log ((y : ℝ) / (m : ℝ)) := hlog_P1.trans (Real.log_le_log hP1_pos_r hgt_ym)
        have hterm_nn : 0 ≤ w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) := by
          have := hw_y.1; positivity
        have hterm_le : w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) ≤
            2 * (H_blk N : ℝ) / (m : ℝ) := by
          have hden : (m : ℝ) ≤ (m : ℝ) * Real.log ((y : ℝ) / (m : ℝ)) := le_mul_of_one_le_right hmr.le hlog_ym
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith only [hw_y.2.1]) (Nat.cast_nonneg _)) hmr hden
        have hdiff_tri : 0 ≤ (H_blk N : ℝ) * oscB * (1 / (m : ℝ)) +
            2 * (H_blk N : ℝ) * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) := by positivity
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m), w_N N (m * j) / Real.log (j : ℝ) := by
          refine Finset.sum_nonneg fun j hj => ?_
          have hji := Finset.mem_Ioc.mp hj
          have hj_le_y : m * j ≤ y := by
            have := hji.2; rw [Nat.le_div_iff_mul_le hm1] at this; rw [mul_comm] at this; exact this
          have hj_gt_a : a < m * j := by
            have : a / m < j := lt_of_le_of_lt (le_max_left _ _) hji.1
            rw [Nat.div_lt_iff_lt_mul hm1] at this; rw [mul_comm] at this; exact this
          have hmj_mem : m * j ∈ Finset.Icc (L_lo) (2 * N) :=
            Finset.mem_Icc.mpr ⟨hNc_le_a.trans hj_gt_a.le, hj_le_y.trans hy2N⟩
          have hj_ge_P : ((P_two N - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
            have : L_m N m < j := lt_of_le_of_lt (le_max_right _ _) hji.1
            exact_mod_cast (by omega : P_two N - 1 ≤ j)
          have hlog_j : 1 ≤ Real.log (j : ℝ) := hlog_P1.trans (Real.log_le_log
            (by exact_mod_cast (by omega : 0 < P_two N - 1) : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ)) hj_ge_P)
          have hw_mj := hw_pt (m * j) hmj_mem
          exact div_nonneg (by linarith only [hw_mj.1]) (by linarith only [hlog_j])
        have hsum_ub : ∑ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m), w_N N (m * j) / Real.log (j : ℝ) ≤
            2 * (H_blk N : ℝ) / (m : ℝ) + 2 := (le_abs_self _).trans hsum_abs
        have habs_max : |∑ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m), w_N N (m * j) / Real.log (j : ℝ) -
            w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ)))| ≤ 2 * (H_blk N : ℝ) / (m : ℝ) + 2 :=
          abs_le.mpr ⟨by linarith only [hsum_nn, hterm_le], by linarith only [hsum_ub, hterm_nn]⟩
        linarith only [habs_max, hdiff_tri]
      · rw [if_neg hmy, if_neg (fun h => hmy h.2), sub_zero]
        have hym : y / m ≤ L_m N m := by
          calc y / m ≤ (m * L_m N m) / m := Nat.div_le_div_right (Nat.le_of_not_lt hmy)
            _ = L_m N m := Nat.mul_div_right _ hm1
        have hemp : Finset.Ioc (max (a / m) (L_m N m)) (y / m) = ∅ := by
          ext j; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, abs_zero]
        positivity
  have hbd_m := S_m_bd_sum_le N (L_lo) a y (H_blk N) Q_mid (by omega) (by omega : 1 ≤ L_lo) hNc_le_a ha_le_y hy2N
    (by dsimp [a]; omega) hQ1 hQ2N hP5 (by omega)
  have hsum_all_m : ∑ m ∈ S_m N,
        |(∑ j ∈ Finset.Ioc (max (a / m) (L_m N m)) (y / m), w_N N (m * j) / Real.log (j : ℝ)) -
          (if m * L_m N m < y then w_N N y * (H_blk N : ℝ) / ((m : ℝ) * Real.log ((y : ℝ) / (m : ℝ))) else 0)| ≤
      4 * ((S_m N).card : ℝ) +
        ((H_blk N : ℝ) * oscB + 2 * (H_blk N : ℝ) * (3 * (H_blk N : ℝ) / (L_lo : ℝ))) *
          (Real.log (2 * (N : ℝ)) + 1) +
        2 * (H_blk N : ℝ) *
          ((H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
            (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
            (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) := by
    refine (Finset.sum_le_sum hpt_m).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ _m ∈ S_m N, (4 : ℝ) = 4 * ((S_m N).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hs2 : ∑ m ∈ S_m N, (H_blk N : ℝ) * oscB * (1 / (m : ℝ)) ≤
        (H_blk N : ℝ) * oscB * (Real.log (2 * (N : ℝ)) + 1) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_inv_Sm (by positivity)
    have hs3 : ∑ m ∈ S_m N, 2 * (H_blk N : ℝ) * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) * (1 / (m : ℝ)) ≤
        2 * (H_blk N : ℝ) * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_inv_Sm (by positivity)
    have hs4 : ∑ m ∈ S_m N, (if a ≤ m * L_m N m ∧ m * L_m N m < y then 2 * (H_blk N : ℝ) / (m : ℝ) else 0) ≤
        2 * (H_blk N : ℝ) *
          ((H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
            (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
            (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) := by
      rw [← Finset.sum_filter]
      have hrew : ∑ m ∈ S_m N with a ≤ m * L_m N m ∧ m * L_m N m < y, 2 * (H_blk N : ℝ) / (m : ℝ) =
          2 * (H_blk N : ℝ) * ∑ m ∈ S_m N with a ≤ m * L_m N m ∧ m * L_m N m < y, (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hbd_m (by positivity)
    linarith
  have htri_all := (Finset.abs_sum_le_sum_abs _ _).trans hsum_all_m
  have hcomb_blk := mul_le_mul_of_nonneg_left htri_all (by positivity : (0 : ℝ) ≤ 3 * modelNorm5 (P_two N - 1))
  -- Now bound `3 * modelNorm5 * (...) ≤ (2N)^{989/1000 - 48/10000}`
  have hpre_ub : 3 * modelNorm5 (P_two N - 1) ≤ 3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by linarith
  have ht1 : 3 * modelNorm5 (P_two N - 1) * (4 * ((S_m N).card : ℝ)) ≤ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) := by
    have h12 : (12 : ℝ) ≤ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by linarith
    calc _ ≤ (3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) * (4 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ)) :=
          mul_le_mul hpre_ub (mul_le_mul_of_nonneg_left hSm_card (by norm_num))
            (mul_nonneg (by norm_num) hSm_nn) (mul_nonneg (by norm_num) (Real.rpow_nonneg h2N_nn _))
      _ = 12 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ)) := by ring
      _ ≤ ((1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right h12 (mul_nonneg (Real.rpow_nonneg h2N_nn _) (Real.rpow_nonneg h2N_nn _))
      _ = (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 + (2 / 10000000 + 984 / 1000) : ℝ) := by
          rw [Real.rpow_add h2N_pos, Real.rpow_add h2N_pos]; ring
      _ ≤ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have ht2 : 3 * modelNorm5 (P_two N - 1) * (((H_blk N : ℝ) * oscB +
        2 * (H_blk N : ℝ) * (3 * (H_blk N : ℝ) / (L_lo : ℝ))) * (Real.log (2 * (N : ℝ)) + 1)) ≤
      (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) := by
    have hdiv_Nc : 3 * (H_blk N : ℝ) / (L_lo : ℝ) ≤ 3 * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) := by
      have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 3 * (H_blk N : ℝ))
        (Real.rpow_pos_of_pos h2N_pos (999 / 1000 : ℝ)) hNcut_ge_rpow
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_bnds.2 (by norm_num : (0 : ℝ) ≤ 3))
        (Real.rpow_pos_of_pos h2N_pos (999 / 1000 : ℝ)).le
      have heq : 3 * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) =
          3 * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) := by
        rw [mul_div_assoc, ← Real.rpow_sub (by positivity)]; congr 2; norm_num
      linarith only [h1, h2, heq]
    have h6_le : 6 * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) := by
      have h6 : (6 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by linarith
      calc 6 * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (-10 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = (2 * (N : ℝ)) ^ (1 / 100000 + (-10 / 1000) : ℝ) := (Real.rpow_add (by positivity) _ _).symm
        _ ≤ (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hosc2 : oscB + 2 * (3 * (H_blk N : ℝ) / (L_lo : ℝ)) ≤ 2 * (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) := by
      dsimp [oscB]; linarith
    have h6 : (6 : ℝ) ≤ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by linarith
    calc _ = 3 * modelNorm5 (P_two N - 1) * (H_blk N : ℝ) * (oscB + 2 * (3 * (H_blk N : ℝ) / (L_lo : ℝ))) *
            (Real.log (2 * (N : ℝ)) + 1) := by ring
      _ ≤ (3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) *
            (2 * (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ)) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
          have m1 := mul_le_mul hpre_ub hH_bnds.2 (Nat.cast_nonneg _) (by positivity)
          have m2 := mul_le_mul m1 hosc2 (by positivity) (by positivity)
          exact mul_le_mul m2 hlog1_r (by positivity) (by positivity)
      _ = 6 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) *
            (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) := by ring
      _ ≤ ((1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) *
            ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) *
            (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 + 2 / 10000000 + 989 / 1000 + (-498 / 100000) + 1 / 100000 : ℝ) := by
          rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity),
            Real.rpow_add (by positivity), Real.rpow_add (by positivity)]; ring
      _ ≤ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have ht3 : 3 * modelNorm5 (P_two N - 1) * (2 * (H_blk N : ℝ) *
        ((H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
          (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
          (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) := by
    have hrew : 3 * modelNorm5 (P_two N - 1) * (2 * (H_blk N : ℝ) *
          ((H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
            (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
            (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) ≤
        (1 / 2 : ℝ) * (H_blk N : ℝ) * (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) := by
      have heq : 3 * modelNorm5 (P_two N - 1) * (2 * (H_blk N : ℝ) *
            ((H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
              (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
              (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) ≤
          (1 / 2 : ℝ) * (H_blk N : ℝ) * (12 * modelNorm5 (P_two N - 1) *
            (2 * (H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
              (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
              (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) := by
        have hnn1 : 0 ≤ modelNorm5 (P_two N - 1) * (H_blk N : ℝ) * ((Q_mid : ℝ) ^ 2 / (L_lo : ℝ) +
            (H_blk N : ℝ) / (Q_mid : ℝ) ^ 2 + (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ)) := by
          exact mul_nonneg (mul_nonneg hmn_nn (Nat.cast_nonneg _)) (by positivity)
        have hnn2 : 0 ≤ modelNorm5 (P_two N - 1) * (H_blk N : ℝ) * ((H_blk N : ℝ) / (L_lo : ℝ) *
            (Real.log (2 * (N : ℝ)) + 1)) := by
          exact mul_nonneg (mul_nonneg hmn_nn (Nat.cast_nonneg _))
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hlog2N_pos]))
        have hdiff_eq' :
            (1 / 2 : ℝ) * (H_blk N : ℝ) * (12 * modelNorm5 (P_two N - 1) *
              (2 * (H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
                (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
                (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) -
            3 * modelNorm5 (P_two N - 1) * (2 * (H_blk N : ℝ) *
              ((H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
                (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
                (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) =
            6 * (modelNorm5 (P_two N - 1) * (H_blk N : ℝ) * ((H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1))) := by ring
        linarith only [hdiff_eq', hnn2]
      exact heq.trans (mul_le_mul_of_nonneg_left hosc_num (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    calc _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (-498 / 100000 : ℝ) :=
          hrew.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_bnds.2 (by norm_num))
            (Real.rpow_nonneg h2N_nn _))
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 + (-498 / 100000) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add h2N_pos]
      _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have hsum_all_blk : 3 * modelNorm5 (P_two N - 1) *
        (4 * ((S_m N).card : ℝ) +
          ((H_blk N : ℝ) * oscB + 2 * (H_blk N : ℝ) * (3 * (H_blk N : ℝ) / (L_lo : ℝ))) *
            (Real.log (2 * (N : ℝ)) + 1) +
          2 * (H_blk N : ℝ) *
            ((H_blk N : ℝ) / (L_lo : ℝ) * (Real.log (2 * (N : ℝ)) + 1) +
              (Q_mid : ℝ) ^ 2 / (L_lo : ℝ) + (H_blk N : ℝ) / ((Q_mid : ℝ) ^ 2) +
              (Real.log (2 * (N : ℝ)) + 1) / (Q_mid : ℝ))) ≤
      (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) := by
    rw [mul_add, mul_add]; linarith only [ht1, ht2, ht3]
  exact hcomb_blk.trans hsum_all_blk

private lemma G2_w_rem_err_at (N L_lo k q_k : ℕ)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hP5 : 5 ≤ P_two N)
    (hgap : (1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hlog_P1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ))
    (hmN_ub : modelNorm5 (P_two N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ))
    (hlog1_r : Real.log (2 * (N : ℝ)) + 1 ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hH_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) ≤ (H_blk N : ℝ) ∧
      (H_blk N : ℝ) ≤ (2 * (N : ℝ)) ^ (989 / 1000 : ℝ))
    (hsum_inv_Sm : ∑ m ∈ S_m N, (1 : ℝ) / m ≤ Real.log (2 * (N : ℝ)) + 1)
    (hSm_card : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ))
    (hki : L_lo < k ∧ k ≤ 2 * N)
    (ha_mono : Monotone (fun t => L_lo + t * H_blk N))
    (hrem_lt : k - (L_lo + q_k * H_blk N) ≤ H_blk N)
    (hw_pt : ∀ y ∈ Finset.Icc (L_lo) (2 * N),
      1 - 2 / 10 ^ 15 ≤ w_N N y ∧ w_N N y ≤ 1 + 2 / 10 ^ 15 ∧ w_N N y * rho_N N y = 1) :
    let a_t : ℕ → ℕ := fun t => L_lo + t * H_blk N
    |3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
        ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) -
      ((k - a_t q_k : ℕ) : ℝ)| ≤ (2 * (N : ℝ)) ^ (990 / 1000 : ℝ) := by
  intro a_t
  have ha0 : a_t 0 = L_lo := by simp [a_t]
  have hgap10k : (1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) :=
    hgap.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  have hsum_nn : 0 ≤ ∑ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m),
      w_N N (m * j) / Real.log (j : ℝ) := by
    refine Finset.sum_nonneg fun m hm => Finset.sum_nonneg fun j hj => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hji := Finset.mem_Ioc.mp hj
    have hjy : m * j ≤ k := by have := hji.2; rw [Nat.le_div_iff_mul_le hm1] at this; linarith
    have hjgt : a_t q_k < m * j := by
      have := lt_of_le_of_lt (le_max_left _ _) hji.1
      rw [Nat.div_lt_iff_lt_mul hm1] at this; linarith
    have hmj_mem : m * j ∈ Finset.Icc (L_lo) (2 * N) := Finset.mem_Icc.mpr ⟨by
      have : L_lo ≤ a_t q_k := ha0 ▸ ha_mono (Nat.zero_le q_k)
      omega, hjy.trans hki.2⟩
    have hj_ge_P : ((P_two N - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
      have : L_m N m < j := lt_of_le_of_lt (le_max_right _ _) hji.1
      have := L_m_ge hm
      exact_mod_cast (by omega : P_two N - 1 ≤ j)
    have hlog_j : 1 ≤ Real.log (j : ℝ) := hlog_P1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < P_two N - 1)) hj_ge_P)
    exact div_nonneg (by linarith [(hw_pt (m * j) hmj_mem).1]) (by linarith)
  have hsum_ub : ∑ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m),
        w_N N (m * j) / Real.log (j : ℝ) ≤
      2 * ((H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ)) := by
    have hpt_m : ∀ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m),
          w_N N (m * j) / Real.log (j : ℝ) ≤ 2 * ((H_blk N : ℝ) / (m : ℝ) + 1) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
      have hpt_j : ∀ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m),
          w_N N (m * j) / Real.log (j : ℝ) ≤ 2 := by
        intro j hj
        have hji := Finset.mem_Ioc.mp hj
        have hjy : m * j ≤ k := by have := hji.2; rw [Nat.le_div_iff_mul_le hm1] at this; linarith
        have hjgt : a_t q_k < m * j := by
          have := lt_of_le_of_lt (le_max_left _ _) hji.1
          rw [Nat.div_lt_iff_lt_mul hm1] at this; linarith
        have hmj_mem : m * j ∈ Finset.Icc (L_lo) (2 * N) := Finset.mem_Icc.mpr ⟨by
          have : L_lo ≤ a_t q_k := ha0 ▸ ha_mono (Nat.zero_le q_k)
          omega, hjy.trans hki.2⟩
        have hj_ge_P : ((P_two N - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
          have : L_m N m < j := lt_of_le_of_lt (le_max_right _ _) hji.1
          have := L_m_ge hm
          exact_mod_cast (by omega : P_two N - 1 ≤ j)
        have hlog_j : 1 ≤ Real.log (j : ℝ) := hlog_P1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < P_two N - 1)) hj_ge_P)
        have hw_mj := hw_pt (m * j) hmj_mem
        exact (div_le_self (by linarith [hw_mj.1]) hlog_j).trans (by linarith [hw_mj.2.1])
      refine (Finset.sum_le_sum hpt_j).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      have h1 : k / m - max (a_t q_k / m) (L_m N m) ≤ k / m - a_t q_k / m := Nat.sub_le_sub_left (le_max_left _ _) _
      have h2 : k / m - a_t q_k / m ≤ (k - a_t q_k) / m + 1 := by
        have ha1 : a_t q_k < (a_t q_k / m + 1) * m := (Nat.lt_mul_div_succ _ hm1).trans_eq (mul_comm _ _)
        have hk2 : (k / m) * m ≤ k := Nat.div_mul_le_self _ _
        by_cases hle : k / m ≤ a_t q_k / m
        · calc k / m - a_t q_k / m = 0 := Nat.sub_eq_zero_of_le hle
            _ ≤ (k - a_t q_k) / m + 1 := Nat.zero_le _
        · have hq_ge : a_t q_k / m + 1 ≤ k / m := by omega
          have h3 : (k / m - a_t q_k / m - 1) * m ≤ k / m * m - (a_t q_k / m + 1) * m := by
            rw [Nat.sub_mul, Nat.sub_mul, one_mul, Nat.sub_sub, ← Nat.succ_mul]
          have h5 : k - a_t q_k < ((k - a_t q_k) / m + 1) * m :=
            (Nat.lt_mul_div_succ (k - a_t q_k) hm1).trans_eq (mul_comm _ _)
          by_contra hcon
          have hlt : (k - a_t q_k) / m + 1 ≤ k / m - a_t q_k / m - 1 := by omega
          have hmul : ((k - a_t q_k) / m + 1) * m ≤ (k / m - a_t q_k / m - 1) * m :=
            Nat.mul_le_mul_right _ hlt
          omega
      have h3 : (((k - a_t q_k) / m : ℕ) : ℝ) ≤ (H_blk N : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]
        have : ((k - a_t q_k) / m) * m ≤ k - a_t q_k := Nat.div_mul_le_self _ _
        exact_mod_cast this.trans hrem_lt
      have h4 : ((k / m - max (a_t q_k / m) (L_m N m) : ℕ) : ℝ) ≤ (((k - a_t q_k) / m : ℕ) : ℝ) + 1 := by
        exact_mod_cast h1.trans h2
      linarith only [h3, h4]
    refine (Finset.sum_le_sum hpt_m).trans ?_
    have hrew : ∑ m ∈ S_m N, 2 * ((H_blk N : ℝ) / (m : ℝ) + 1) =
        2 * ((H_blk N : ℝ) * ∑ m ∈ S_m N, (1 : ℝ) / (m : ℝ) + ((S_m N).card : ℝ)) := by
      calc ∑ m ∈ S_m N, 2 * ((H_blk N : ℝ) / (m : ℝ) + 1)
          = 2 * ∑ m ∈ S_m N, ((H_blk N : ℝ) / (m : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
        _ = 2 * ((∑ m ∈ S_m N, (H_blk N : ℝ) / (m : ℝ)) + ((S_m N).card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = 2 * ((H_blk N : ℝ) * ∑ m ∈ S_m N, (1 : ℝ) / (m : ℝ) + ((S_m N).card : ℝ)) := by
            congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hrew]
    have h0 : (H_blk N : ℝ) * ∑ m ∈ S_m N, (1 : ℝ) / (m : ℝ) + ((S_m N).card : ℝ) ≤
        (H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ) := add_le_add
        (mul_le_mul_of_nonneg_left hsum_inv_Sm (Nat.cast_nonneg (α := ℝ) (H_blk N))) le_rfl
    exact mul_le_mul_of_nonneg_left h0 (by norm_num)
  have hlog_nn : (0 : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith only [Real.log_nonneg h2N1]
  have h6 : 6 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) *
        ((H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ)) + (H_blk N : ℝ) ≤
      (2 * (N : ℝ)) ^ (990 / 1000 : ℝ) := by
    have ha1 : (H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ≤ (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ) := by
      calc _ ≤ (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) :=
            mul_le_mul hH_bnds.2
              (hlog1_r.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
              hlog_nn (by positivity)
        _ = _ := (Real.rpow_add (by positivity) _ _).symm
    have ha2 : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ) :=
      hSm_card.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    have h13 : (13 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
    calc _ ≤ 6 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ)) +
            (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ) := by
          have hrp_pos : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by positivity
          have hH_le : (H_blk N : ℝ) ≤ (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ) :=
            hH_bnds.2.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
          have hsum_le : (H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ) ≤
              2 * (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ) := by linarith only [ha1, ha2]
          have hm1 : 6 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) *
                ((H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ)) ≤
              6 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by norm_num) hrp_pos)
          linarith only [hm1, hH_le]
      _ ≤ 13 * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ)) := by
          have h1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
          have hpos : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ) := by positivity
          have hle := mul_le_mul_of_nonneg_right h1 hpos
          linarith only [hle]
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 + 1 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_right h13 (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 / 10000 + (2 / 10000000 + (989 / 1000 + 1 / 10000)) : ℝ) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      _ ≤ (2 * (N : ℝ)) ^ (990 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hrem_nn : (0 : ℝ) ≤ ((k - a_t q_k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem_le_H : ((k - a_t q_k : ℕ) : ℝ) ≤ (H_blk N : ℝ) := by exact_mod_cast hrem_lt
  have hprod_nn : 0 ≤ 3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
      ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (modelNorm5_pos _).le) hsum_nn
  have hprod_ub : 3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
        ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) ≤
      6 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * ((H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ)) := by
    have harg_nn : 0 ≤ 2 * ((H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ)) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog_nn) (Nat.cast_nonneg _))
    calc 3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
          ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ)
        ≤ 3 * modelNorm5 (P_two N - 1) * (2 * ((H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_ub (mul_nonneg (by norm_num) (modelNorm5_pos _).le)
      _ ≤ 3 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * ((H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmN_ub (by norm_num)) harg_nn
      _ = 6 * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * ((H_blk N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) + ((S_m N).card : ℝ)) := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma G2_w_main_approx_at (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ L_lo : ℕ, N_cut4 N ≤ L_lo → L_lo ≤ 2 * N →
      ∀ k ∈ Finset.Ioc L_lo (2 * N),
        |3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
            ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m),
              w_N N (m * j) / Real.log (j : ℝ) -
          ((k - L_lo : ℕ) : ℝ)| ≤ (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) := by
  have hlog_rp := log_le_rpow_ev 2000 14 (1 / 100000 : ℝ) (by norm_num)
  have hrp_big := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1000 : ℝ)
  filter_upwards [w_N_bounds_ev4 inps, w_N_osc_at inps, N_cut4_bounds_ev, P_two_bounds_ev, hiI_bounds_ev, modelNorm5_tight_eventually,
      hlog_rp, hrp_big, eventually_ge_atTop 1000] with
      N ⟨hw_pt, _, _⟩ hw_osc_at ⟨hL4_P, hL4_10, _, hL4_rpow⟩ hP ⟨_, hNcut2N, hNcut10⟩ hmn5 hlog_r hrpN hN1000
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hN_le : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hgap : (1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) :=
    hrpN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num))
  have hgap10k : (1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) :=
    hgap.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  have hP5 := hP.1
  have hPNcut := hP.2.2.2.2.2.1
  have hexp1 := hP.2.2.2.2.2.2.1
  have hPm1_low := hP.2.2.2.2.2.2.2.1
  have hlog_P1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp1
  have hmN_ub : modelNorm5 (P_two N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) :=
    (modelNorm5_mono (by omega : P_two N - 1 ≤ z_chen N - 1)).trans hmn5.2.2.2
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hlog1_r : Real.log (2 * (N : ℝ)) + 1 ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
    have hge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
    have hl : Real.log (2 * (N : ℝ)) + 1 ≤ 2000 * (Real.log (2 * (N : ℝ)) + 1) ^ 14 :=
      (le_self_pow₀ hge1 (by decide)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact hl.trans hlog_r
  have hNcut_ge_rpow : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (N_cut N : ℝ) := by
    have hNcut_lb : 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 - 1 < (N_cut N : ℝ) := by
      rw [N_cut]; exact Nat.sub_one_lt_floor _
    have hlog10 : (Real.log (2 * (N : ℝ))) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
      have hl : (Real.log (2 * (N : ℝ))) ^ 10 ≤ 2000 * (Real.log (2 * (N : ℝ)) + 1) ^ 14 := by
        have h14 : (Real.log (2 * (N : ℝ))) ^ 10 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 14 :=
          (pow_le_pow_left₀ hlog2N_pos.le (by linarith) 10).trans (pow_le_pow_right₀ (by linarith) (by decide))
        exact h14.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
      exact hl.trans hlog_r
    have hdiv : 2 * (N : ℝ) / (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) ≤ 2 * (N : ℝ) / (Real.log (2 * (N : ℝ))) ^ 10 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlog2N_pos 10) hlog10
    have hrpow : 2 * (N : ℝ) / (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) = (2 * (N : ℝ)) ^ (99999 / 100000 : ℝ) := by
      have hp : (2 * (N : ℝ)) ^ (99999 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) = 2 * (N : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [div_eq_iff (Real.rpow_pos_of_pos (by positivity) _).ne', hp]
    have hsplit : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (99999 / 100000 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by linarith
      have hm : 2 * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (99999 / 100000 : ℝ) := by
        calc 2 * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 100000 + 999 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ (2 * (N : ℝ)) ^ (99999 / 100000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    linarith
  have hH_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) ≤ (H_blk N : ℝ) ∧
      (H_blk N : ℝ) ≤ (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) - 1 < (H_blk N : ℝ) := by rw [H_blk]; exact Nat.sub_one_lt_floor _
    have h2 : (H_blk N : ℝ) ≤ (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) := by rw [H_blk]; exact Nat.floor_le (by positivity)
    have h1r : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) := by
      have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
      exact this.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    exact ⟨by linarith, h2⟩
  have hH_pos : 0 < H_blk N := by
    have : (0 : ℝ) < (H_blk N : ℝ) := lt_of_lt_of_le (by positivity) hH_bnds.1
    exact_mod_cast this
  let Q_mid := Nat.floor ((2 * (N : ℝ)) ^ (497 / 1000 : ℝ))
  have hQ_bnds : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (497 / 1000 : ℝ) ≤ (Q_mid : ℝ) ∧
      (Q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (497 / 1000 : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (497 / 1000 : ℝ) - 1 < (Q_mid : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (Q_mid : ℝ) ≤ (2 * (N : ℝ)) ^ (497 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have h1r : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (497 / 1000 : ℝ) := by
      have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
      exact this.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    exact ⟨by linarith, h2⟩
  have hQ1 : 1 ≤ Q_mid := by
    have : (1 : ℝ) ≤ (Q_mid : ℝ) := by
      have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (497 / 1000 : ℝ) := by
        have : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
        exact this.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      linarith [hQ_bnds.1]
    exact_mod_cast this
  have hQ2N : Q_mid ≤ 2 * N := by
    have : (Q_mid : ℝ) ≤ 2 * (N : ℝ) :=
      hQ_bnds.2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (497 / 1000 : ℝ) ≤ 1))
    exact_mod_cast this
  have hSm_sub : S_m N ⊆ Finset.Icc 1 (2 * N) := fun m hm => by
    have hm1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_Icc.mpr ⟨hm1.1, hm1.2.trans (Nat.div_le_self _ _)⟩
  have hsum_inv_Sm : ∑ m ∈ S_m N, (1 : ℝ) / m ≤ Real.log (2 * (N : ℝ)) + 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSm_sub (fun _ _ _ => by positivity)).trans (by
      simpa only [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ)),
        Nat.cast_mul, Nat.cast_ofNat] using sum_inv_Icc_le (2 * N))
  have hSm_card : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
    have hsub : S_m N ⊆ Finset.Icc 1 (2 * N / (P_two N - 1)) := Finset.filter_subset _ _
    have hle : ((S_m N).card : ℝ) ≤ (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) := by
      have h1 : (S_m N).card ≤ 2 * N / (P_two N - 1) :=
        (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      have h2 : ((2 * N / (P_two N - 1) : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < P_two N - 1))]
        exact_mod_cast Nat.div_mul_le_self (2 * N) (P_two N - 1)
      exact (Nat.cast_le.mpr h1).trans h2
    have hdiv := hle.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hPm1_low)
    have hm : (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) = 2 * (N : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)] at hdiv
    exact le_of_mul_le_mul_right (hdiv.trans_eq hm.symm) (Real.rpow_pos_of_pos (by positivity) _)
  -- Main block-error bound for any single block `(y - H_blk N, y]` with `y - H_blk N ≥ N_cut N` and `y ≤ 2 * N`
  intro L_lo hLlo_ge hLlo_2N
  have hLlo_P : P_two N ≤ L_lo := hL4_P.trans hLlo_ge
  have hLlo_10 : 10 ≤ L_lo := hL4_10.trans hLlo_ge
  have hLlo_rpow : (2 * (N : ℝ)) ^ (999 / 1000 : ℝ) ≤ (L_lo : ℝ) :=
    hL4_rpow.trans (by exact_mod_cast hLlo_ge)
  have hw_pt' : ∀ y ∈ Finset.Icc L_lo (2 * N),
      1 - 2 / 10 ^ 15 ≤ w_N N y ∧ w_N N y ≤ 1 + 2 / 10 ^ 15 ∧ w_N N y * rho_N N y = 1 := fun y hy =>
    hw_pt y (Finset.mem_Icc.mpr ⟨hLlo_ge.trans (Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hy).2⟩)
  have hw_osc' := hw_osc_at L_lo hLlo_ge hLlo_2N
  have hblk_err : ∀ y : ℕ, L_lo + H_blk N ≤ y → y ≤ 2 * N →
      |3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
          ∑ j ∈ Finset.Ioc (max ((y - H_blk N) / m) (L_m N m)) (y / m),
            w_N N (m * j) / Real.log (j : ℝ) -
        (H_blk N : ℝ)| ≤ (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) :=
    G2_w_blk_err_at inps N L_lo Q_mid hN1000 h2N1 hlog2N_pos hgap hgap10k hP5 hLlo_P hlog_P1 hmN_ub hlog1_r
      hLlo_10 hLlo_2N hLlo_rpow hH_bnds hH_pos hQ_bnds hQ1 hQ2N hsum_inv_Sm hSm_card hw_pt' hw_osc'
  -- Now partition `[L_lo, k]` into `q_k := (k - L_lo) / H_blk N` blocks + remainder
  intro k hk
  have hki := Finset.mem_Ioc.mp hk
  have hNck : L_lo ≤ k := hki.1.le
  let q_k := (k - L_lo) / H_blk N
  let a_t : ℕ → ℕ := fun t => L_lo + t * H_blk N
  have ha0 : a_t 0 = L_lo := by simp [a_t]
  have ha_mono : Monotone a_t := fun t₁ t₂ ht => Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
  have ha_qk_le : a_t q_k ≤ k := by
    have : q_k * H_blk N ≤ k - L_lo := Nat.div_mul_le_self _ _
    dsimp [a_t]; omega
  have hrem_lt : k - a_t q_k ≤ H_blk N := by
    have : k - L_lo < (q_k + 1) * H_blk N := (Nat.lt_mul_div_succ _ hH_pos).trans_eq (mul_comm _ _)
    rw [Nat.add_mul, Nat.one_mul] at this
    dsimp [a_t] at *; omega
  -- Exact partition of `Ioc (max (L_lo / m) (L_m N m)) (k / m)` by `t ∈ range q_k` + remainder
  have hpart_j : ∀ (m : ℕ) (hm1 : 1 ≤ m),
      (∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ)) =
        (∑ t ∈ Finset.range q_k,
          ∑ j ∈ Finset.Ioc (max (a_t t / m) (L_m N m)) (a_t (t + 1) / m), w_N N (m * j) / Real.log (j : ℝ)) +
        ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) := by
    intro m hm1
    have hstep_div : ∀ (A B C : ℕ), A ≤ B → B ≤ C →
        (∑ j ∈ Finset.Ioc (max (A / m) (L_m N m)) (C / m), w_N N (m * j) / Real.log (j : ℝ)) =
          (∑ j ∈ Finset.Ioc (max (A / m) (L_m N m)) (B / m), w_N N (m * j) / Real.log (j : ℝ)) +
          (∑ j ∈ Finset.Ioc (max (B / m) (L_m N m)) (C / m), w_N N (m * j) / Real.log (j : ℝ)) := by
      intro A B C hAB hBC
      have hdisj : Disjoint (Finset.Ioc (max (A / m) (L_m N m)) (B / m))
          (Finset.Ioc (max (B / m) (L_m N m)) (C / m)) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 => by
          have := (Finset.mem_Ioc.mp hj1).2
          have := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hj2).1
          omega
      have hun : Finset.Ioc (max (A / m) (L_m N m)) (C / m) =
          Finset.Ioc (max (A / m) (L_m N m)) (B / m) ∪ Finset.Ioc (max (B / m) (L_m N m)) (C / m) := by
        ext j; simp only [Finset.mem_Ioc, Finset.mem_union]
        have hABm : A / m ≤ B / m := Nat.div_le_div_right hAB
        have hBCm : B / m ≤ C / m := Nat.div_le_div_right hBC
        omega
      rw [hun, Finset.sum_union hdisj]
    have htel : ∀ r : ℕ, a_t r ≤ k →
        (∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (a_t r / m), w_N N (m * j) / Real.log (j : ℝ)) =
          ∑ t ∈ Finset.range r,
            ∑ j ∈ Finset.Ioc (max (a_t t / m) (L_m N m)) (a_t (t + 1) / m), w_N N (m * j) / Real.log (j : ℝ) := by
      intro r hr
      induction r with
      | zero => dsimp [a_t]; rw [Nat.zero_mul, Nat.add_zero, Finset.Ioc_eq_empty (by simp [le_max_left])]; simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ← ih ((ha_mono (Nat.le_succ t)).trans hr)]
        exact hstep_div (L_lo) (a_t t) (a_t (t + 1)) (ha0 ▸ ha_mono (Nat.zero_le t)) (ha_mono (Nat.le_succ t))
    rw [hstep_div (L_lo) (a_t q_k) k (ha0 ▸ ha_mono (Nat.zero_le q_k)) ha_qk_le, htel q_k ha_qk_le]
  -- Remainder block bound
  have hrem_err : |3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
        ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) -
      ((k - a_t q_k : ℕ) : ℝ)| ≤ (2 * (N : ℝ)) ^ (990 / 1000 : ℝ) :=
    G2_w_rem_err_at N L_lo k q_k h2N1 hP5 hgap hlog_P1 hmN_ub hlog1_r hH_bnds hsum_inv_Sm hSm_card
      hki ha_mono hrem_lt hw_pt'
  -- Combine `q_k` blocks + remainder
  have hsum_part : 3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
        ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) =
      (∑ t ∈ Finset.range q_k, 3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
        ∑ j ∈ Finset.Ioc (max (a_t t / m) (L_m N m)) (a_t (t + 1) / m), w_N N (m * j) / Real.log (j : ℝ)) +
      3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
        ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) := by
    have h1 : ∑ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) =
        (∑ t ∈ Finset.range q_k, ∑ m ∈ S_m N,
          ∑ j ∈ Finset.Ioc (max (a_t t / m) (L_m N m)) (a_t (t + 1) / m), w_N N (m * j) / Real.log (j : ℝ)) +
        ∑ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) := by
      calc ∑ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ)
          = ∑ m ∈ S_m N,
              ((∑ t ∈ Finset.range q_k,
                ∑ j ∈ Finset.Ioc (max (a_t t / m) (L_m N m)) (a_t (t + 1) / m), w_N N (m * j) / Real.log (j : ℝ)) +
              ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ)) :=
            Finset.sum_congr rfl fun m hm =>
              hpart_j m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        _ = (∑ m ∈ S_m N, ∑ t ∈ Finset.range q_k,
              ∑ j ∈ Finset.Ioc (max (a_t t / m) (L_m N m)) (a_t (t + 1) / m), w_N N (m * j) / Real.log (j : ℝ)) +
            ∑ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (a_t q_k / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) :=
            Finset.sum_add_distrib
        _ = _ := congr_arg₂ (· + ·) Finset.sum_comm rfl
    rw [h1, mul_add, Finset.mul_sum]
  have hk_part : ((k - L_lo : ℕ) : ℝ) = (∑ _t ∈ Finset.range q_k, (H_blk N : ℝ)) + ((k - a_t q_k : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hnat : k - L_lo = q_k * H_blk N + (k - a_t q_k) := by
      have ha_eq : a_t q_k = L_lo + q_k * H_blk N := rfl
      have hle : L_lo ≤ a_t q_k := by rw [ha_eq]; exact Nat.le_add_right _ _
      omega
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at this; exact this
  rw [hsum_part, hk_part, add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hblk_tot : |∑ t ∈ Finset.range q_k, (3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
        ∑ j ∈ Finset.Ioc (max (a_t t / m) (L_m N m)) (a_t (t + 1) / m), w_N N (m * j) / Real.log (j : ℝ) -
      (H_blk N : ℝ))| ≤ (q_k : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ t ∈ Finset.range q_k,
        |3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
          ∑ j ∈ Finset.Ioc (max (a_t t / m) (L_m N m)) (a_t (t + 1) / m), w_N N (m * j) / Real.log (j : ℝ) -
        (H_blk N : ℝ)| ≤ (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) := by
      intro t ht
      have htk : t + 1 ≤ q_k := Finset.mem_range.mp ht
      have hy_lb : L_lo + H_blk N ≤ a_t (t + 1) := by dsimp [a_t]; rw [add_mul, one_mul]; omega
      have hy_ub : a_t (t + 1) ≤ 2 * N := ((ha_mono htk).trans ha_qk_le).trans hki.2
      have hsub_eq : a_t (t + 1) - H_blk N = a_t t := by dsimp [a_t]; ring_nf; omega
      simpa [hsub_eq] using hblk_err (a_t (t + 1)) hy_lb hy_ub
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hqk_le : (q_k : ℝ) ≤ 2 * (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) := by
    have h1 : (q_k : ℝ) * (H_blk N : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast ((Nat.div_mul_le_self (k - L_lo) (H_blk N)).trans (by omega : k - L_lo ≤ 2 * N))
    have h2 : (q_k : ℝ) ≤ 2 * (N : ℝ) / (H_blk N : ℝ) := (le_div_iff₀ (by exact_mod_cast hH_pos)).mpr h1
    exact h2.trans (by
      calc 2 * (N : ℝ) / (H_blk N : ℝ) ≤ 2 * (N : ℝ) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hH_bnds.1
        _ = 2 * (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) := by ring)
  have htermA : (q_k : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) := by
    have h4 : (4 : ℝ) ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (4 / 10000 : ℝ) := by
      have : (8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
      have : (8 : ℝ) ≤ (2 * (N : ℝ)) ^ (4 / 10000 : ℝ) :=
        this.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      linarith
    have hqk_pow : (q_k : ℝ) ≤ 4 * (2 * (N : ℝ)) ^ (1 - 989 / 1000 : ℝ) := by
      calc (q_k : ℝ) ≤ 2 * (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (989 / 1000 : ℝ) := hqk_le
        _ = 2 * ((2 * (N : ℝ)) ^ (1 : ℝ) / (2 * (N : ℝ)) ^ (989 / 1000 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 2 * (2 * (N : ℝ)) ^ (1 - 989 / 1000 : ℝ) := by rw [← Real.rpow_sub (by positivity)]
        _ ≤ 4 * (2 * (N : ℝ)) ^ (1 - 989 / 1000 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc _ ≤ 4 * (2 * (N : ℝ)) ^ (1 - 989 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (989 / 1000 - 48 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hqk_pow (by positivity)
      _ = 4 * (2 * (N : ℝ)) ^ ((1 - 989 / 1000) + (989 / 1000 - 48 / 10000) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
      _ ≤ ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (4 / 10000 : ℝ)) * (2 * (N : ℝ)) ^ ((1 - 989 / 1000) + (989 / 1000 - 48 / 10000) : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (4 / 10000 + ((1 - 989 / 1000) + (989 / 1000 - 48 / 10000)) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) := by congr 2; norm_num
  have htermB : (2 * (N : ℝ)) ^ (990 / 1000 : ℝ) ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) := by
    have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by linarith
    calc (2 * (N : ℝ)) ^ (990 / 1000 : ℝ) = (1 / 2 : ℝ) * (2 * (2 * (N : ℝ)) ^ (990 / 1000 : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (990 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by norm_num)
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000 + 990 / 1000 : ℝ) := by
          rw [← Real.rpow_add (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  exact (abs_add_le _ _).trans (by linarith [hblk_tot, hrem_err, htermA, htermB])


private lemma G2_w_main_approx (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
      |3 * modelNorm5 (P_two N - 1) * ∑ m ∈ S_m N,
          ∑ j ∈ Finset.Ioc (max (N_cut N / m) (L_m N m)) (k / m),
            w_N N (m * j) / Real.log (j : ℝ) -
        ((k - N_cut N : ℕ) : ℝ)| ≤ (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) := by
  filter_upwards [G2_w_main_approx_at inps, hiI_bounds_ev] with N h ⟨_, hNcut2N, _⟩
  exact h (N_cut N) (Nat.div_le_self _ _) hNcut2N

private lemma stage2_minor_sqf_pt_p
    (N k c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ)
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N) (hLcut : 2 ≤ N_cut N)
    (hki : N_cut N < k ∧ k ≤ 2 * N)
    (hCb : 0 < C_b) (hw_b : ∀ d ∈ B_set N, |w_b d| ≤ C_b)
    (hcR18 : c ∈ R18) (hp_cop6 : ∀ p, p ≡ c [MOD 18] → Nat.Coprime p 6) :
    let P_sqf_comp : ℕ → ℂ := fun p => if ¬Nat.Prime p ∧ Squarefree p ∧ p ≡ c [MOD 18] ∧
        (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0
    let a_bil : ℕ → ℂ := fun m =>
      if m ∈ S_m N ∧ 1 < m then ((1 / ((m.primeFactors.card : ℝ) + 1) : ℝ) : ℂ) else 0
    let b_bil : ℕ → ℂ := fun q => if Nat.Prime q then 1 else 0
    let innerSum : ℕ → ℂ := fun p =>
      ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          if m * n = p ∧ p ≡ c [MOD 18] then
            a_bil m * b_bil n * (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))
          else 0
    ∀ p ∈ Finset.Ioc (N_cut N) k, ‖P_sqf_comp p - innerSum p‖ ≤
      if ¬Squarefree p ∧ Nat.Coprime p 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p then
        C_b * (D_b N : ℝ) * (Nat.log 2 (2 * N) : ℝ)
      else 0 := by
  intro P_sqf_comp a_bil b_bil innerSum
  intro p hp
  have hpI := Finset.mem_Ioc.mp hp
  have hpU : p ≤ 2 * N := hpI.2.trans hki.2
  have hp_gt1 : 1 < p := by omega
  have ha_nz : ∀ {m n}, m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)) →
      n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)) → m * n = p →
      a_bil m ≠ 0 → b_bil n ≠ 0 →
      m ∈ S_m N ∧ 1 < m ∧ Nat.Prime n ∧ P_two N ≤ n ∧
        Nat.Coprime p 6 ∧ (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) ∧ ¬Nat.Prime p := by
    intro m n hm hn hmn ha hb
    dsimp [a_bil] at ha
    dsimp [b_bil] at hb
    have hmS : m ∈ S_m N ∧ 1 < m := by by_contra hc; simp [hc] at ha
    have hnP : Nat.Prime n := by by_contra hc; simp [hc] at hb
    have hnI := Finset.mem_Ioc.mp hn
    have hnP2 : P_two N ≤ n := by omega
    have hm_cop := (Finset.mem_filter.mp hmS.1).2.1
    have hn_cop : Nat.Coprime n 6 := hnP.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd; omega
    have hp_cop : Nat.Coprime p 6 := hmn ▸ hm_cop.mul_left hn_cop
    have hp_rough : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p := by
      intro r hr hrd
      have hrf := primes5_prime hr
      rw [← hmn] at hrd
      rcases hrf.1.dvd_mul.mp hrd with hrm | hrn
      · have := (Finset.mem_filter.mp hmS.1).2.2.2 r (Nat.mem_primeFactors.mpr ⟨hrf.1, hrm, by omega⟩)
        omega
      · rw [(Nat.prime_dvd_prime_iff_eq hrf.1 hnP).mp hrn] at hrf; omega
    have hp_comp : ¬Nat.Prime p := by
      intro hpr
      rw [← hmn] at hpr
      rcases hpr.eq_one_or_self_of_dvd m (dvd_mul_right m n) with h1 | hs
      · exact absurd h1 (by omega)
      · have : n = 1 := by
          have hm_pos : 0 < m := by omega
          exact (Nat.mul_left_cancel hm_pos ((mul_one m).trans hs)).symm
        exact absurd this hnP.ne_one
    exact ⟨hmS.1, hmS.2, hnP, hnP2, hp_cop, hp_rough, hp_comp⟩
  by_cases hcomp_cond : ¬Nat.Prime p ∧ p ≡ c [MOD 18] ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p
  · have hp_cop : Nat.Coprime p 6 := hp_cop6 p hcomp_cond.2.1
    by_cases hsq : Squarefree p
    · -- Squarefree composite: `innerSum p = P_sqf_comp p` by `squarefree_composite_omega_id`
      have hinner_eq : innerSum p = P_sqf_comp p := by
        dsimp [innerSum, P_sqf_comp]
        rw [if_pos ⟨hcomp_cond.1, hsq, hcomp_cond.2.1, hcomp_cond.2.2⟩]
        have hsum_id := squarefree_composite_omega_id hP5 hsq hcomp_cond.1 hp_gt1 hp_cop hcomp_cond.2.2 hpU
        have hrew_sum : (∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
              ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
                if m * n = p ∧ p ≡ c [MOD 18] then
                  a_bil m * b_bil n * (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))
                else 0) =
            ((∑ m ∈ S_m N with 1 < m,
                ∑ n ∈ (Finset.Icc (P_two N) (2 * N / (P_two N - 1))).filter Nat.Prime,
                  if m * n = p then 1 / ((m.primeFactors.card : ℝ) + 1) else 0 : ℝ) : ℂ) *
              ((B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))) := by
          have hsub1 : (S_m N).filter (fun m => 1 < m) ⊆ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)) := by
            intro m hm
            have hmf := Finset.mem_filter.mp hm
            have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hmf.1).1
            obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hmf.2.ne'
            have hqP := (Finset.mem_filter.mp hmf.1).2.2.2 q (Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩)
            have hmP : P_two N ≤ m := hqP.trans (Nat.le_of_dvd (by omega) hqd)
            exact Finset.mem_Ioc.mpr ⟨by omega, hmI.2⟩
          have hsub2 : (Finset.Icc (P_two N) (2 * N / (P_two N - 1))).filter Nat.Prime ⊆
              Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)) := by
            intro n hn
            have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            exact Finset.mem_Ioc.mpr ⟨by omega, hnI.2⟩
          rw [Complex.ofReal_sum, Finset.sum_mul]
          symm
          rw [← Finset.sum_subset hsub1]
          · refine Finset.sum_congr rfl fun m hm => ?_
            have hmf := Finset.mem_filter.mp hm
            rw [Complex.ofReal_sum, Finset.sum_mul]
            symm
            rw [← Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun n hn => ?_
              have hnf := Finset.mem_filter.mp hn
              by_cases hmn : m * n = p
              · simp only [a_bil, b_bil, hmf.1, hmf.2, hnf.2, hmn, hcomp_cond.2.1,
                  and_self, ↓reduceIte, mul_one]
                push_cast; ring
              · simp only [b_bil, hnf.2, hmn, false_and, ↓reduceIte, Complex.ofReal_zero, zero_mul]
            · intro n hnI hnot
              have hnI' := Finset.mem_Ioc.mp hnI
              have hb0 : b_bil n = 0 := by
                dsimp [b_bil]
                rw [if_neg]
                intro hnP
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnI'.2⟩, hnP⟩)
              split_ifs
              · rw [hb0, mul_zero, zero_mul, zero_mul]
              · rfl
          · intro m _ hnot
            have ha0 : a_bil m = 0 := by
              dsimp [a_bil]
              rw [if_neg (fun h => hnot (Finset.mem_filter.mpr h))]
            refine Finset.sum_eq_zero fun n _ => ?_
            split_ifs
            · rw [ha0, zero_mul, zero_mul, zero_mul]
            · rfl
        rw [hrew_sum, hsum_id, Complex.ofReal_one, one_mul]
      rw [hinner_eq, sub_self, norm_zero]
      split_ifs <;> positivity
    · -- Non-squarefree: bound `‖innerSum p‖` by `C_b * D_b * log₂(2N)` and `‖P_sqf_comp p‖ = 0`
      rw [if_pos ⟨hsq, hp_cop, hcomp_cond.2.2⟩]
      have hP0 : P_sqf_comp p = 0 := by dsimp [P_sqf_comp]; rw [if_neg (fun h => hsq h.2.1)]
      rw [hP0, zero_sub, norm_neg]
      dsimp [innerSum]
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans ?_
      have hpt_n : ∀ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          ‖∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
              if m * n = p ∧ p ≡ c [MOD 18] then
                a_bil m * b_bil n * (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))
              else 0‖ ≤
            if n ∈ p.primeFactors then C_b * (D_b N : ℝ) else 0 := by
        intro n _
        by_cases hnp : n ∈ p.primeFactors
        · rw [if_pos hnp]
          have hn_pos : 0 < n := (Nat.mem_primeFactors.mp hnp).1.pos
          have hm_uniq : ∀ m₁ m₂, m₁ * n = p → m₂ * n = p → m₁ = m₂ := fun m₁ m₂ e1 e2 =>
            Nat.eq_of_mul_eq_mul_right hn_pos (e1.trans e2.symm)
          refine (norm_sum_le _ _).trans ?_
          by_cases hex : ∃ m₀ ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)), m₀ * n = p
          · obtain ⟨m₀, hm0, hm0_eq⟩ := hex
            rw [Finset.sum_eq_single m₀]
            · split_ifs
              · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]
                have ha1 : ‖a_bil m₀‖ ≤ 1 := by
                  dsimp [a_bil]; split_ifs
                  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                    exact div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) m₀.primeFactors.card]) (by positivity)
                  · simp
                have hb1 : ‖b_bil n‖ ≤ 1 := by dsimp [b_bil]; split_ifs <;> simp
                have hB := abs_B_fn_le N w_b C_b hCb.le hw_b (p + 2)
                calc ‖a_bil m₀‖ * ‖b_bil n‖ * |B_fn N w_b (p + 2)|
                    ≤ 1 * 1 * (C_b * (D_b N : ℝ)) :=
                      mul_le_mul (mul_le_mul ha1 hb1 (norm_nonneg _) zero_le_one) hB (abs_nonneg _) (by positivity)
                  _ = C_b * (D_b N : ℝ) := by ring
              · rw [norm_zero]; positivity
            · intro m _ hne; rw [if_neg (fun h => hne (hm_uniq m m₀ h.1 hm0_eq)), norm_zero]
            · intro hnot; exact absurd hm0 hnot
          · push Not at hex
            rw [Finset.sum_eq_zero (fun m hm => by rw [if_neg (fun h => hex m hm h.1), norm_zero])]
            positivity
        · rw [if_neg hnp]
          have hzero : ∀ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
              (if m * n = p ∧ p ≡ c [MOD 18] then
                a_bil m * b_bil n * (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0) = 0 := by
            intro m _
            by_cases h1 : m * n = p ∧ p ≡ c [MOD 18]
            · have hb0 : b_bil n = 0 := by
                dsimp [b_bil]; rw [if_neg]
                intro hnP
                exact hnp (Nat.mem_primeFactors.mpr ⟨hnP, h1.1 ▸ dvd_mul_left n m, by omega⟩)
              rw [if_pos h1, hb0, mul_zero, zero_mul, zero_mul]
            · rw [if_neg h1]
          rw [Finset.sum_eq_zero hzero, norm_zero]
      refine (Finset.sum_le_sum hpt_n).trans ?_
      have hsum_f : (∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
            if n ∈ p.primeFactors then C_b * (D_b N : ℝ) else 0) =
          (((Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1))).filter (· ∈ p.primeFactors)).card : ℝ) *
            (C_b * (D_b N : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_f]
      have h2pow : 2 ^ p.primeFactors.card ≤ 2 * N := by
        calc 2 ^ p.primeFactors.card = ∏ _q ∈ p.primeFactors, 2 := by simp
          _ ≤ ∏ q ∈ p.primeFactors, q :=
              Finset.prod_le_prod' fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le
          _ ≤ p := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd p)
          _ ≤ 2 * N := hpU
      have hlog_card : ((Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1))).filter (· ∈ p.primeFactors)).card ≤
          Nat.log 2 (2 * N) := by
        refine (Finset.card_le_card (Finset.filter_subset_filter _ Finset.Subset.rfl |>.trans ?_)).trans
          (Nat.le_log_of_pow_le Nat.one_lt_two h2pow)
        intro n hn
        exact (Finset.mem_filter.mp hn).2
      have hlog_card_r : (((Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1))).filter (· ∈ p.primeFactors)).card : ℝ) ≤
          (Nat.log 2 (2 * N) : ℝ) := by exact_mod_cast hlog_card
      exact (mul_le_mul_of_nonneg_right hlog_card_r (by positivity)).trans_eq (by ring)
  · have hP0 : P_sqf_comp p = 0 := by
      dsimp [P_sqf_comp]; rw [if_neg (fun h => hcomp_cond ⟨h.1, h.2.2.1, h.2.2.2⟩)]
    have hI0 : innerSum p = 0 := by
      dsimp [innerSum]
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
      by_cases hcond : m * n = p ∧ p ≡ c [MOD 18]
      · by_cases ha0 : a_bil m = 0
        · rw [if_pos hcond, ha0, zero_mul, zero_mul, zero_mul]
        · by_cases hb0 : b_bil n = 0
          · rw [if_pos hcond, hb0, mul_zero, zero_mul, zero_mul]
          · obtain ⟨_, _, _, _, _, hp_rough, hp_comp⟩ := ha_nz hm hn hcond.1 ha0 hb0
            exact absurd ⟨hp_comp, hcond.2, hp_rough⟩ hcomp_cond
      · rw [if_neg hcond]
    rw [hP0, hI0, sub_self, norm_zero]
    split_ifs <;> positivity

private lemma stage2_minor_sqf_diff_bil
    (N k c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ)
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N) (hLcut : 2 ≤ N_cut N)
    (hki : N_cut N < k ∧ k ≤ 2 * N)
    (hCb : 0 < C_b) (hw_b : ∀ d ∈ B_set N, |w_b d| ≤ C_b)
    (hcR18 : c ∈ R18) (hp_cop6 : ∀ p, p ≡ c [MOD 18] → Nat.Coprime p 6) :
    let P_sqf_comp : ℕ → ℂ := fun p => if ¬Nat.Prime p ∧ Squarefree p ∧ p ≡ c [MOD 18] ∧
        (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0
    let a_bil : ℕ → ℂ := fun m =>
      if m ∈ S_m N ∧ 1 < m then ((1 / ((m.primeFactors.card : ℝ) + 1) : ℝ) : ℂ) else 0
    let b_bil : ℕ → ℂ := fun q => if Nat.Prime q then 1 else 0
    let S_bil : ℂ := ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c then
          a_bil m * b_bil n * (B_fn N w_b (m * n + 2) : ℂ) * Ex (θ * ((m * n : ℕ) : ℝ))
        else 0
    ‖(∑ p ∈ Finset.Ioc (N_cut N) k, P_sqf_comp p) - S_bil‖ ≤
      C_b * (D_b N : ℝ) * (Nat.log 2 (2 * N) : ℝ) *
        (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) := by
  intro P_sqf_comp a_bil b_bil S_bil
  let innerSum : ℕ → ℂ := fun p =>
    ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        if m * n = p ∧ p ≡ c [MOD 18] then
          a_bil m * b_bil n * (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))
        else 0
  have hS_bil_p : S_bil = ∑ p ∈ Finset.Ioc (N_cut N) k, innerSum p := by
    let fiber : ℕ → ℕ → ℂ := fun m n =>
      if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c then
        a_bil m * b_bil n * (B_fn N w_b (m * n + 2) : ℂ) * Ex (θ * ((m * n : ℕ) : ℝ))
      else 0
    have h1 : S_bil = ∑ p ∈ Finset.Ioc (N_cut N) k,
        ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
            if m * n = p then fiber m n else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [fiber]
      by_cases hc : N_cut N < m * n ∧ m * n ≤ k
      · rw [Finset.sum_eq_single (m * n)]
        · rw [if_pos rfl]
        · intro p _ hne; rw [if_neg hne.symm]
        · intro hnot; exact absurd (Finset.mem_Ioc.mpr hc) hnot
      · have hzero : ∀ p ∈ Finset.Ioc (N_cut N) k,
            (if m * n = p then if N_cut N < m * n ∧ m * n ≤ k ∧ m * n ≡ c [MOD 18] then
              a_bil m * b_bil n * (B_fn N w_b (m * n + 2) : ℂ) * Ex (θ * ((m * n : ℕ) : ℝ))
            else 0 else 0) = (0 : ℂ) := by
          intro p hp
          split_ifs with h1 h2
          · exact absurd ⟨h2.1, h2.2.1⟩ hc
          · rfl
          · rfl
        rw [Finset.sum_eq_zero hzero, if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
    rw [h1]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    have hpI := Finset.mem_Ioc.mp hp
    dsimp [fiber]
    by_cases hmn : m * n = p
    · subst hmn
      by_cases h18 : m * n ≡ c [MOD 18]
      · simp [hpI.1, hpI.2, h18]
      · simp [h18]
    · simp [hmn]
  rw [hS_bil_p, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hpt_p : ∀ p ∈ Finset.Ioc (N_cut N) k, ‖P_sqf_comp p - innerSum p‖ ≤
      if ¬Squarefree p ∧ Nat.Coprime p 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p then
        C_b * (D_b N : ℝ) * (Nat.log 2 (2 * N) : ℝ)
      else 0 :=
    stage2_minor_sqf_pt_p N k c θ w_b C_b hP5 hP16 hLcut hki hCb hw_b hcR18 hp_cop6
  refine (Finset.sum_le_sum hpt_p).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hnsq := nonSquarefree_rough_card_le (P_two N) (N_cut N) k hP5 hki.1.le
  have hle1 : (k : ℝ) - (N_cut N : ℝ) ≤ 2 * (N : ℝ) := by
    have : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hki.2
    linarith only [this, Nat.cast_nonneg (α := ℝ) (N_cut N)]
  have hle2 : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hki.2)
  have hnsq' := hnsq.trans (add_le_add (div_le_div_of_nonneg_right hle1 (by positivity)) hle2)
  have hpos : 0 ≤ C_b * (D_b N : ℝ) * (Nat.log 2 (2 * N) : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hnsq') hpos
  exact_mod_cast Finset.card_le_card (fun p hp => by simpa only [Finset.mem_filter] using hp)

private lemma stage2_minor_bil_rew
    (N k c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ) (hCb : 0 < C_b) (a_bil b_bil : ℕ → ℂ) :
    (∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c then
          a_bil m * b_bil n * (B_fn N w_b (m * n + 2) : ℂ) * Ex (θ * ((m * n : ℕ) : ℝ))
        else 0) =
    (C_b : ℂ) *
      (∑ p₁ ∈ ({1} : Finset ℕ), ∑ d_b ∈ B_set N, ((w_b d_b / C_b : ℝ) : ℂ) *
        ∑ s ∈ (∅ : Finset ℕ).powerset,
          have ps := s.sort (fun x1 x2 => x1 ≥ x2)
          if s.prod id < 2 ∧ ∀ i < ps.length, false = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < 2 then
            ((1 : ℝ) : ℂ) * ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
              ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
                if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c ∧
                    (d_b * (if false = true then p₁ else 1)) * s.prod id ∣ m * n + 2 then
                  a_bil m * b_bil n * Ex (θ * ((m * n : ℕ) : ℝ))
                else 0
          else 0) := by
  simp only [Finset.sum_singleton, Finset.powerset_empty, Finset.prod_empty,
    show (1 : ℕ) < 2 by decide, Bool.false_eq_true, IsEmpty.forall_iff, implies_true,
    and_self, ↓reduceIte, Complex.ofReal_one, one_mul, mul_one]
  have hwb : (∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c then
            a_bil m * b_bil n * (B_fn N w_b (m * n + 2) : ℂ) * Ex (θ * ((m * n : ℕ) : ℝ))
          else 0) =
      ∑ d_b ∈ B_set N, (w_b d_b : ℂ) *
        ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
            (if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c ∧ d_b ∣ m * n + 2 then
              a_bil m * b_bil n * Ex (θ * ((m * n : ℕ) : ℝ))
            else 0) := by
    calc (∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
            if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c then
              a_bil m * b_bil n * (B_fn N w_b (m * n + 2) : ℂ) * Ex (θ * ((m * n : ℕ) : ℝ))
            else 0)
        = ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
            ∑ d_b ∈ B_set N,
              (if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c ∧ d_b ∣ m * n + 2 then
                (w_b d_b : ℂ) * (a_bil m * b_bil n * Ex (θ * ((m * n : ℕ) : ℝ)))
              else 0) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            by_cases hc_mn : N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c
            · rw [if_pos hc_mn, B_fn, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d_b _ => ?_
              by_cases hd : d_b ∣ m * n + 2
              · rw [if_pos hd, if_pos ⟨hc_mn.1, hc_mn.2.1, hc_mn.2.2, hd⟩]; ring
              · rw [if_neg hd, if_neg (fun h => hd h.2.2.2), Complex.ofReal_zero, mul_zero, zero_mul]
            · rw [if_neg hc_mn, Finset.sum_eq_zero fun d_b _ => if_neg (fun h => hc_mn ⟨h.1, h.2.1, h.2.2.1⟩)]
      _ = ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          ∑ d_b ∈ B_set N,
            ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
              (if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c ∧ d_b ∣ m * n + 2 then
                (w_b d_b : ℂ) * (a_bil m * b_bil n * Ex (θ * ((m * n : ℕ) : ℝ)))
              else 0) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ d_b ∈ B_set N,
          ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
            ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
              (if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c ∧ d_b ∣ m * n + 2 then
                (w_b d_b : ℂ) * (a_bil m * b_bil n * Ex (θ * ((m * n : ℕ) : ℝ)))
              else 0) := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun d_b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases hc : N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c ∧ d_b ∣ m * n + 2
            · rw [if_pos hc, if_pos hc]
            · rw [if_neg hc, if_neg hc, mul_zero]
  rw [hwb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d_b _ => ?_
  have hw_eq : (w_b d_b : ℂ) = (C_b : ℂ) * ((w_b d_b / C_b : ℝ) : ℂ) := by
    push_cast; field_simp [hCb.ne']
  rw [hw_eq, mul_assoc]

private def MinorBilinearProp (N : ℕ) : Prop :=
  ∀ (D_ros D_b P₁ L_low U_hi A_lo A_hi B_lo B_hi c : ℕ)
    (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
    (P1_set B_set P_prime_set : Finset ℕ) (w_b sign_ros : ℕ → ℝ) (α A_max B_max : ℝ),
    ¬ChenBridge.IsMajorArc N α → c ∈ R18 →
    1 ≤ A_lo → A_lo ≤ A_hi → A_hi ≤ 2 * N →
    1 ≤ B_lo → B_lo ≤ B_hi → B_hi ≤ 2 * N →
    U_hi ≤ 2 * N →
    32 * (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ (A_lo : ℝ) →
    32 * (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ (B_lo : ℝ) →
    0 < D_ros → 0 < D_b → 5 ≤ P₁ → D_ros ≤ 2 * N → D_ros * D_b ≤ 2 * N →
    512 * (D_ros : ℝ) ^ 2 * (D_b : ℝ) ^ 2 * ((((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2 ≤ 2 * (N : ℝ) →
    64 * (D_ros : ℝ) * (D_b : ℝ) ^ 2 * min (A_hi : ℝ) (B_hi : ℝ) * (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (N : ℝ) →
    0 ≤ A_max → 0 ≤ B_max →
    (if use_p1 = true then
        ∀ p₁ ∈ P1_set, Nat.Prime p₁ ∧ P₁ ≤ p₁ ∧
          p₁ ≤ min D_ros (Nat.floor (min ((A_lo : ℝ) / 2) ((B_lo : ℝ) / 2) / (8 * (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4)))
      else P1_set = {1}) →
    (∀ d_b ∈ B_set, 1 ≤ d_b ∧ d_b ≤ D_b ∧ ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < P₁) →
    (∀ d_b ∈ B_set, |w_b d_b| ≤ 1) →
    (∀ k : ℕ, |sign_ros k| ≤ 1) →
    (∀ p₁ ∈ P1_set, cap p₁ * (if use_p1 = true then p₁ else 1) ≤ D_ros) →
    (∀ p ∈ P_prime_set, Nat.Prime p ∧ P₁ ≤ p ∧ (if use_p1 = true then ∀ p₁ ∈ P1_set, p < p₁ else True)) →
    (∀ s ∈ P_prime_set.powerset, ∀ p₁ ∈ P1_set, s.prod id < cap p₁ →
      (let ps := s.sort (fun x1 x2 => x1 ≥ x2)
       ∀ i < ps.length, activeStep i = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁) →
      s.card ≤ 0 ∧ ChenBridge.capacity id (cap p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2))) →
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
        324 * A_max * B_max * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ)

private def MinorBrunProp (N : ℕ) : Prop :=
  ∀ (L_low U_hi c : ℕ) (α : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ),
    ¬ChenBridge.IsMajorArc N α → c ∈ R18 →
    ChenBridge.L_cut N ≤ L_low → L_low ≤ U_hi → U_hi ≤ 2 * N → 0 < C_b → (∀ d ∈ B_set N, |w_b d| ≤ C_b) →
    ‖∑ p ∈ Finset.Ioc L_low U_hi, if Nat.Prime p ∧ p ≡ c [MOD 18] then
        ((∑ d ∈ B_set N, if d ∣ p + 2 then w_b d else 0 : ℝ) : ℂ) * Ex (α * (p : ℝ)) else 0‖ ≤
      C_b * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)

private lemma stage2_minor_bil_apply
    (N k c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ)
    (hP5 : 5 ≤ P_two N)
    (hA_lo_bnd : 16 * ((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ) / 2)
    (hY5 : 5 ≤ Y_mid N) (hMY : max 5 (Y_mid N) ≤ 2 * N)
    (hDb_pos : 0 < D_b N) (hDb_le : D_b N ≤ N)
    (h512 : 512 * (2 : ℝ) ^ 2 * (D_b N : ℝ) ^ 2 * ((((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2) ≤ 2 * (N : ℝ))
    (h64 : 64 * (2 : ℝ) * (D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
      ((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (N : ℝ))
    (hA_lo' : 1 ≤ P_two N - 1 ∧ P_two N - 1 ≤ 2 * N / (P_two N - 1) ∧ 2 * N / (P_two N - 1) ≤ 2 * N)
    (hki : N_cut N < k ∧ k ≤ 2 * N)
    (hCb : 0 < C_b) (hw_b : ∀ d ∈ B_set N, |w_b d| ≤ C_b)
    (hmin : ¬ChenBridge.IsMajorArc N θ) (hcR18 : c ∈ R18)
    (hbil : MinorBilinearProp N)
    (a_bil b_bil : ℕ → ℂ)
    (ha_bnd : ∀ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)), ‖a_bil m‖ ≤ 1)
    (hb_bnd : ∀ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)), ‖b_bil n‖ ≤ 1) :
    ‖∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c then
          a_bil m * b_bil n * (B_fn N w_b (m * n + 2) : ℂ) * Ex (θ * ((m * n : ℕ) : ℝ))
        else 0‖ ≤ C_b * (324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ)) := by
  let wb_norm : ℕ → ℝ := fun d => w_b d / C_b
  have hbil_raw := hbil 2 (D_b N) (max 5 (Y_mid N)) (N_cut N) k
    (P_two N - 1) (2 * N / (P_two N - 1)) (P_two N - 1) (2 * N / (P_two N - 1)) c
    false (fun _ => false) (fun _ => 2) {1} (B_set N) ∅ wb_norm (fun _ => 1) θ 1 1
    hmin hcR18 hA_lo'.1 hA_lo'.2.1 hA_lo'.2.2 hA_lo'.1 hA_lo'.2.1 hA_lo'.2.2 hki.2
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using show 32 * ((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ) by linarith only [hA_lo_bnd])
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using show 32 * ((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ) by linarith only [hA_lo_bnd])
    (by omega) hDb_pos (le_max_left _ _) (by omega)
    (Nat.mul_le_mul_left 2 hDb_le)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h512)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h64)
    zero_le_one zero_le_one
    rfl
    (fun d hd => by
      have hm := Finset.mem_filter.mp hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hm.1).1
      refine ⟨hdpos, (Finset.mem_Icc.mp hm.1).2, fun p hpd hp => ?_⟩
      exact (mem_primeFactors_prodPrimesIco.mp
        (Nat.primeFactors_mono hm.2 (prodPrimesIco_ne_zero _ _) (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdpos.ne'⟩))).2)
    (fun d hd => by
      dsimp [wb_norm]; rw [abs_div, abs_of_pos hCb]
      exact div_le_one_of_le₀ (hw_b d hd) hCb.le)
    (fun _ => by norm_num)
    (fun p1 hp1 => by rw [Finset.mem_singleton] at hp1; subst hp1; simp)
    (fun _ hp => by simp at hp)
    (fun s hs p1 hp1 _ _ => by
      rw [Finset.powerset_empty, Finset.mem_singleton] at hs; subst hs
      rw [Finset.mem_singleton] at hp1; subst hp1
      exact ⟨by simp, by simp [ChenBridge.capacity]⟩)
    a_bil b_bil ha_bnd hb_bnd
  have hS_bil_eq := stage2_minor_bil_rew N k c θ w_b C_b hCb a_bil b_bil
  rw [hS_bil_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hCb.le]
  have hbil_raw' := hbil_raw
  simp only [mul_one] at hbil_raw'
  exact mul_le_mul_of_nonneg_left hbil_raw' hCb.le

private lemma stage2_minor_sqf_comp_bound
    (N k c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ)
    (hN100 : 100 ≤ N) (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N)
    (hA_lo_bnd : 16 * ((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ) / 2)
    (hY5 : 5 ≤ Y_mid N) (hMY : max 5 (Y_mid N) ≤ 2 * N)
    (hLcut : 2 ≤ N_cut N) (hNcut2N : N_cut N ≤ 2 * N)
    (hDb_pos : 0 < D_b N) (hDb_le : D_b N ≤ N)
    (h512 : 512 * (2 : ℝ) ^ 2 * (D_b N : ℝ) ^ 2 * ((((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2) ≤ 2 * (N : ℝ))
    (h64 : 64 * (2 : ℝ) * (D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
      ((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (N : ℝ))
    (hA_lo' : 1 ≤ P_two N - 1 ∧ P_two N - 1 ≤ 2 * N / (P_two N - 1) ∧ 2 * N / (P_two N - 1) ≤ 2 * N)
    (hki : N_cut N < k ∧ k ≤ 2 * N)
    (hCb : 0 < C_b) (hw_b : ∀ d ∈ B_set N, |w_b d| ≤ C_b)
    (hmin : ¬ChenBridge.IsMajorArc N θ) (hcR18 : c ∈ R18)
    (hp_cop6 : ∀ p, p ≡ c [MOD 18] → Nat.Coprime p 6)
    (hbil : MinorBilinearProp N) :
    ‖∑ p ∈ Finset.Ioc (N_cut N) k,
      if ¬Nat.Prime p ∧ Squarefree p ∧ p ≡ c [MOD 18] ∧
          (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then
        (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))
      else 0‖ ≤
      C_b * (324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
        (D_b N : ℝ) * (Nat.log 2 (2 * N) : ℝ) *
          (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) := by
  have hdiff_bil := stage2_minor_sqf_diff_bil N k c θ w_b C_b hP5 hP16 hLcut hki hCb hw_b hcR18 hp_cop6
  dsimp only at hdiff_bil
  let a_bil : ℕ → ℂ := fun m =>
    if m ∈ S_m N ∧ 1 < m then ((1 / ((m.primeFactors.card : ℝ) + 1) : ℝ) : ℂ) else 0
  let b_bil : ℕ → ℂ := fun q => if Nat.Prime q then 1 else 0
  let S_bil := ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
    ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      if N_cut N < m * n ∧ m * n ≤ k ∧ Nat.ModEq 18 (m * n) c then
        a_bil m * b_bil n * (B_fn N w_b (m * n + 2) : ℂ) * Ex (θ * ((m * n : ℕ) : ℝ))
      else 0
  have hbil_app : ‖S_bil‖ ≤ C_b * (324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ)) :=
    stage2_minor_bil_apply N k c θ w_b C_b hP5 hA_lo_bnd hY5 hMY hDb_pos hDb_le h512 h64
      hA_lo' hki hCb hw_b hmin hcR18 hbil a_bil b_bil
      (fun m _ => by
        dsimp [a_bil]; split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (by linarith only [show (0 : ℝ) ≤ m.primeFactors.card from Nat.cast_nonneg _]) (by positivity)
        · simp)
      (fun n _ => by dsimp [b_bil]; split_ifs <;> simp)
  have hdiff_bil' : ‖(∑ p ∈ Finset.Ioc (N_cut N) k,
        if ¬Nat.Prime p ∧ Squarefree p ∧ p ≡ c [MOD 18] ∧
            (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then
          (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))
        else 0) - S_bil‖ ≤
      C_b * ((D_b N : ℝ) * (Nat.log 2 (2 * N) : ℝ) *
        (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) := by
    refine le_trans (le_of_eq ?_) (hdiff_bil.trans_eq (by ring))
    congr 2
  have h2_split : (∑ p ∈ Finset.Ioc (N_cut N) k,
        if ¬Nat.Prime p ∧ Squarefree p ∧ p ≡ c [MOD 18] ∧
            (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then
          (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))
        else 0) =
      S_bil + ((∑ p ∈ Finset.Ioc (N_cut N) k,
        if ¬Nat.Prime p ∧ Squarefree p ∧ p ≡ c [MOD 18] ∧
            (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then
          (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ))
        else 0) - S_bil) := by ring
  rw [h2_split]
  refine ((norm_add_le _ _).trans (add_le_add hbil_app hdiff_bil')).trans_eq (mul_add C_b _ _).symm

private lemma stage2_G2_minor_split_hw
    (N k c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (hP5 : 5 ≤ P_two N) (hLcut_lt : ∀ p ∈ Finset.Ioc (N_cut N) k, P_two N ≤ p) :
    (∑ p ∈ Finset.Ioc (N_cut N) k,
        if p ≡ c [MOD 18] then ((B_fn N w_b (p + 2) * ind_lt 5 (P_two N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
      (∑ p ∈ Finset.Ioc (N_cut N) k,
        if Nat.Prime p ∧ p ≡ c [MOD 18] then (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0) +
      (∑ p ∈ Finset.Ioc (N_cut N) k,
        if ¬Nat.Prime p ∧ Squarefree p ∧ p ≡ c [MOD 18] ∧ (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then
          (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0) +
      (∑ p ∈ Finset.Ioc (N_cut N) k,
        if ¬Squarefree p ∧ p ≡ c [MOD 18] ∧ (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then
          (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
  have hind_iff : ∀ p, ind_lt 5 (P_two N) p = if ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p then (1 : ℝ) else 0 := fun p => by
    unfold ind_lt primes5
    have hs : Finset.Ico 5 (P_two N) = Finset.Icc 5 (P_two N - 1) := by
      ext q; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hs]
    split_ifs <;> first | rfl | contradiction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hPp := hLcut_lt p hp
  rw [hind_iff]
  by_cases h18 : p ≡ c [MOD 18]
  · by_cases hpr : Nat.Prime p
    · have hrough : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p := fun r hr hd => by
        have hrp := (primes5_prime hr).1
        have hre := (Nat.prime_dvd_prime_iff_eq hrp hpr).mp hd
        have := (primes5_prime hr).2.2
        omega
      have hnsq_p : Squarefree p := hpr.squarefree
      rw [if_pos h18, if_pos hrough, mul_one,
        if_pos ⟨hpr, h18⟩,
        if_neg (fun h => h.1 hpr),
        if_neg (fun h => h.1 hnsq_p), add_zero, add_zero]
    · by_cases hsq : Squarefree p
      · by_cases hr : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p
        · rw [if_pos h18, if_pos hr, mul_one,
            if_neg (fun h => hpr h.1),
            if_pos ⟨hpr, hsq, h18, hr⟩,
            if_neg (fun h => h.1 hsq),
            zero_add, add_zero]
        · rw [if_pos h18, if_neg hr, mul_zero, Complex.ofReal_zero, zero_mul,
            if_neg (fun h => hpr h.1),
            if_neg (fun h => hr h.2.2.2),
            if_neg (fun h => h.1 hsq), add_zero, add_zero]
      · by_cases hr : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p
        · rw [if_pos h18, if_pos hr, mul_one,
            if_neg (fun h => hpr h.1),
            if_neg (fun h => hsq h.2.1),
            if_pos ⟨hsq, h18, hr⟩,
            zero_add, zero_add]
        · rw [if_pos h18, if_neg hr, mul_zero, Complex.ofReal_zero, zero_mul,
            if_neg (fun h => hpr h.1),
            if_neg (fun h => hsq h.2.1),
            if_neg (fun h => hr h.2.2), add_zero, add_zero]
  · rw [if_neg h18,
      if_neg (fun h => h18 h.2),
      if_neg (fun h => h18 h.2.2.1),
      if_neg (fun h => h18 h.2.1), add_zero, add_zero]

private lemma stage2_G2_minor_w_bound
    (N c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ)
    (hN100 : 100 ≤ N) (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N)
    (hA_lo_bnd : 16 * ((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ) / 2)
    (hY5 : 5 ≤ Y_mid N) (hMY : max 5 (Y_mid N) ≤ 2 * N)
    (hLcut : 2 ≤ N_cut N) (hLcut_br : ChenBridge.L_cut N ≤ N_cut N) (hPNcut : P_two N ≤ N_cut N) (hNcut2N : N_cut N ≤ 2 * N)
    (hDb_pos : 0 < D_b N) (hDb_le : D_b N ≤ N)
    (h512 : 512 * (2 : ℝ) ^ 2 * (D_b N : ℝ) ^ 2 * ((((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2) ≤ 2 * (N : ℝ))
    (h64 : 64 * (2 : ℝ) * (D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
      ((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (N : ℝ))
    (hA_lo' : 1 ≤ P_two N - 1 ∧ P_two N - 1 ≤ 2 * N / (P_two N - 1) ∧ 2 * N / (P_two N - 1) ≤ 2 * N)
    (hCb : 0 < C_b) (hw_b : ∀ d ∈ B_set N, |w_b d| ≤ C_b)
    (hmin : ¬ChenBridge.IsMajorArc N θ) (hcR18 : c ∈ R18)
    (hw_tv : ∀ (φ : ℕ → ℕ), Monotone φ → ∀ (L U : ℕ), L ≤ U →
      (∀ k ∈ Finset.Icc L U, φ k ∈ Finset.Icc (N_cut N) (2 * N)) →
        |w_N N (φ U)| + ∑ k ∈ Finset.Ico L U, |w_N N (φ (k + 1)) - w_N N (φ k)| ≤
          24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1))
    (hbr_min : MinorBrunProp N)
    (hbil : MinorBilinearProp N) :
    ‖realFourier (hiI N) (G₂_w N c w_b) θ‖ ≤
      C_b * ((72 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1)) *
        ((N : ℝ) ^ (1 - 52 / 1000000 : ℝ) + 324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
          (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
            (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))))) := by
  let g_w : ℕ → ℝ := fun p => 3 * modelNorm5 (P_two N - 1) * w_N N p
  let h_w : ℕ → ℂ := fun p =>
    if p ≡ c [MOD 18] then ((B_fn N w_b (p + 2) * ind_lt 5 (P_two N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0
  have hG2w_eq : realFourier (hiI N) (G₂_w N c w_b) θ =
      ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (g_w p : ℂ) * h_w p := by
    rw [realFourier]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpI : p ∈ hiI N := hp
    dsimp [G₂_w, g_w, h_w]
    by_cases h18 : p ≡ c [MOD 18]
    · rw [if_pos ⟨hpI, h18⟩, if_pos h18, cramer5_Ptwo_eq_ind_lt]; push_cast; ring
    · rw [if_neg (fun h => h18 h.2), if_neg h18]; simp
  have htv_gw : |g_w (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |g_w (k + 1) - g_w k| ≤
      72 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hmn_nn : 0 ≤ 3 * modelNorm5 (P_two N - 1) := mul_nonneg (by norm_num) (modelNorm5_pos _).le
    have hrew1 : |g_w (2 * N)| = 3 * modelNorm5 (P_two N - 1) * |w_N N (2 * N)| := by
      dsimp [g_w]; rw [abs_mul, abs_of_nonneg hmn_nn]
    have hrew2 : ∀ k, |g_w (k + 1) - g_w k| = 3 * modelNorm5 (P_two N - 1) * |w_N N (k + 1) - w_N N k| := fun k => by
      dsimp [g_w]; rw [← mul_sub, abs_mul, abs_of_nonneg hmn_nn]
    rw [hrew1, Finset.sum_congr rfl (fun k _ => hrew2 k), ← Finset.mul_sum, ← mul_add]
    have htv := hw_tv id monotone_id (N_cut N) (2 * N) hNcut2N (fun k hk => hk)
    have hm_le := mul_le_mul_of_nonneg_left htv hmn_nn
    exact hm_le.trans_eq (by ring)
  have hhw_bnd : ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
      ‖∑ p ∈ Finset.Ioc (N_cut N) k, h_w p‖ ≤
        C_b * ((N : ℝ) ^ (1 - 52 / 1000000 : ℝ) + 324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
          (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
            (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) := by
    intro k hk
    have hki := Finset.mem_Ioc.mp hk
    have hc_cop6 : Nat.Coprime c 6 := by
      rcases Finset.mem_insert.mp hcR18 with rfl | h
      · decide
      rcases Finset.mem_insert.mp h with rfl | h
      · decide
      rcases Finset.mem_insert.mp h with rfl | h
      · decide
      rcases Finset.mem_insert.mp h with rfl | h
      · decide
      · rw [Finset.mem_singleton.mp h]; decide
    have hp_cop6 : ∀ p, p ≡ c [MOD 18] → Nat.Coprime p 6 := fun p hp =>
      modEq_coprime (hp.of_dvd (by decide : 6 ∣ 18)) hc_cop6
    let P_pr := fun p => if Nat.Prime p ∧ p ≡ c [MOD 18] then (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0
    let P_sqf_comp := fun p => if ¬Nat.Prime p ∧ Squarefree p ∧ p ≡ c [MOD 18] ∧
        (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0
    let P_nsq := fun p => if ¬Squarefree p ∧ p ≡ c [MOD 18] ∧
        (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) then (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0
    have hsplit_hw : ∑ p ∈ Finset.Ioc (N_cut N) k, h_w p =
        (∑ p ∈ Finset.Ioc (N_cut N) k, P_pr p) + (∑ p ∈ Finset.Ioc (N_cut N) k, P_sqf_comp p) +
          (∑ p ∈ Finset.Ioc (N_cut N) k, P_nsq p) := by
      dsimp only [h_w, P_pr, P_sqf_comp, P_nsq]
      convert stage2_G2_minor_split_hw N k c θ w_b hP5 fun p hp =>
        (hPNcut.trans (Finset.mem_Ioc.mp hp).1.le)
    -- Bound (1) via `hbr_min`
    have h1 : ‖∑ p ∈ Finset.Ioc (N_cut N) k, P_pr p‖ ≤ C_b * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
      have heq : ∑ p ∈ Finset.Ioc (N_cut N) k, P_pr p =
          ∑ p ∈ Finset.Ioc (N_cut N) k, if Nat.Prime p ∧ p ≡ c [MOD 18] then
            ((∑ d ∈ B_set N, if d ∣ p + 2 then w_b d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0 := rfl
      rw [heq]
      exact hbr_min (N_cut N) k c θ w_b C_b hmin hcR18 hLcut_br hki.1.le hki.2 hCb hw_b
    -- Bound (3) via `nonSquarefree_rough_card_le`
    have h3 : ‖∑ p ∈ Finset.Ioc (N_cut N) k, P_nsq p‖ ≤
        C_b * (D_b N : ℝ) * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) := by
      refine (norm_sum_le _ _).trans ?_
      have hsum_f : ∑ p ∈ Finset.Ioc (N_cut N) k, ‖P_nsq p‖ ≤
          (C_b * (D_b N : ℝ)) * (((Finset.Ioc (N_cut N) k).filter (fun p =>
            ¬Squarefree p ∧ Nat.Coprime p 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        dsimp [P_nsq]
        split_ifs with h1 h2 h2
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one, Nat.cast_one, mul_one]
          exact abs_B_fn_le N w_b C_b hCb.le hw_b (p + 2)
        · exact absurd ⟨h1.1, hp_cop6 p h1.2.1, h1.2.2⟩ h2
        · rw [norm_zero, Nat.cast_one, mul_one]; positivity
        · rw [norm_zero, Nat.cast_zero, mul_zero]
      have hnsq := nonSquarefree_rough_card_le (P_two N) (N_cut N) k hP5 hki.1.le
      have hle1 : (k : ℝ) - (N_cut N : ℝ) ≤ 2 * (N : ℝ) := by
        have : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hki.2
        linarith only [this, Nat.cast_nonneg (α := ℝ) (N_cut N)]
      have hle2 : Real.sqrt (k : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hki.2)
      have hnsq' := hnsq.trans (add_le_add (div_le_div_of_nonneg_right hle1 (by positivity)) hle2)
      exact hsum_f.trans (mul_le_mul_of_nonneg_left hnsq' (by positivity))
    -- Bound (2) via `minor_bilinear_mod18_caseA 0` + non-squarefree `(m, q)` overlap
    have h2 : ‖∑ p ∈ Finset.Ioc (N_cut N) k, P_sqf_comp p‖ ≤
        C_b * (324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
          (D_b N : ℝ) * (Nat.log 2 (2 * N) : ℝ) *
            (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) := by
      convert stage2_minor_sqf_comp_bound N k c θ w_b C_b hN100 h2N1 hP5 hP16 hA_lo_bnd hY5
        (by omega : max 5 (Y_mid N) ≤ 2 * N)
        hLcut hNcut2N hDb_pos hDb_le h512 h64 hA_lo' hki hCb hw_b hmin hcR18 hp_cop6 hbil
    rw [hsplit_hw]
    have h123 : ‖(∑ p ∈ Finset.Ioc (N_cut N) k, P_pr p) + (∑ p ∈ Finset.Ioc (N_cut N) k, P_sqf_comp p) +
          (∑ p ∈ Finset.Ioc (N_cut N) k, P_nsq p)‖ ≤
        C_b * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) +
          C_b * (324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
            (D_b N : ℝ) * (Nat.log 2 (2 * N) : ℝ) *
              (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) +
          C_b * (D_b N : ℝ) * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) :=
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add h1 h2) h3)
    exact h123.trans_eq (by push_cast; ring)
  have hB_nn : 0 ≤ C_b * ((N : ℝ) ^ (1 - 52 / 1000000 : ℝ) + 324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
      (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
        (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) := by positivity
  rw [hG2w_eq]
  have habel := abel_real_Ioc_bound (N_cut N) (2 * N) hNcut2N g_w h_w _ hB_nn hhw_bnd
  exact habel.trans ((mul_le_mul_of_nonneg_right htv_gw hB_nn).trans_eq (by ring))

private lemma stage2_G2_minor_combine
    (N c : ℕ) (θ : ℝ) (w_b : ℕ → ℝ) (C_b : ℝ)
    (hN100 : 100 ≤ N) (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (hPm1_low : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ ((P_two N - 1 : ℕ) : ℝ))
    (hDb_ub : (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ))
    (hmN_ub : modelNorm5 (P_two N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ))
    (hlog_r : 200000 * (Real.log (2 * (N : ℝ)) + 1) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ))
    (hlog_pp' : 100 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hCb : 0 < C_b)
    (hG2U : ‖realFourier (hiI N) (G₂_U N c w_b) θ‖ ≤
      C_b * (2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) +
        (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ))))
    (hG2w : ‖realFourier (hiI N) (G₂_w N c w_b) θ‖ ≤
      C_b * ((72 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1)) *
        ((N : ℝ) ^ (1 - 52 / 1000000 : ℝ) + 324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
          (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
            (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))))) :
    ‖realFourier (hiI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ‖ ≤
      C_b * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by

  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hlog_pow : 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 10 := one_le_pow₀ hlog_ge1
  have hlog_pow4 : 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := one_le_pow₀ hlog_ge1
  have hlog_le : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 10 := le_self_pow₀ hlog_ge1 (by decide)
  have hlog1_r : 200000 * (Real.log (2 * (N : ℝ)) + 1) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans hlog_r
  have h200k : (200000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by
    calc (200000 : ℝ) = 200000 * 1 := (mul_one _).symm
      _ ≤ 200000 * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_left hlog_ge1 (by norm_num)
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := hlog1_r
  have h100_le : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
    calc (100 : ℝ) = 100 * 1 := (mul_one _).symm
      _ ≤ 100 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 := mul_le_mul_of_nonneg_left hlog_pow4 (by norm_num)
      _ ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := hlog_pp'
  have hlog2_le : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) :=
    (nat_log2_le_real_log (2 * N) (by omega)).trans_eq (by rw [Nat.cast_mul, Nat.cast_ofNat]; ring)
  have hlog2_r : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
    have h1 : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      have hm1 := mul_le_mul hlog2_le (by linarith : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1) hlog2N_nn (by positivity)
      exact hm1.trans_eq (by ring)
    have h2 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
      pow_le_pow_right₀ hlog_ge1 (by decide)
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans (by linarith [hlog_pp'])
  have hmN_sq : (modelNorm5 (P_two N - 1)) ^ 2 ≤ (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) := by
    calc (modelNorm5 (P_two N - 1)) ^ 2 ≤ ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (modelNorm5_pos _).le hmN_ub 2
      _ = (2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) := by
          rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; norm_num
  have hN_lt_2N : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have hN52 : (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hN_lt_2N (by norm_num)
  have hN60 : (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 60 / 1000000 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hN_lt_2N (by norm_num)
  have hsqrt_r : Real.sqrt (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
  have hnsqrt_r : (Nat.sqrt (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have : ((Nat.sqrt (2 * N) : ℝ) ^ 2) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sqrt_le' (2 * N)
    calc (Nat.sqrt (2 * N) : ℝ) = ((Nat.sqrt (2 * N) : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hdivP_r : 2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
    have hdiv := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hPm1_low
    have hm : (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) = 2 * (N : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc 2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ)
        ≤ 2 * (N : ℝ) / (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := hdiv
      _ = (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
          rw [div_eq_iff (Real.rpow_pos_of_pos (by positivity) _).ne', hm]
  have hU_sub1 : 2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) ≤
      (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
    have hl : 2 * Real.log (2 * (N : ℝ)) ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by linarith
    calc _ ≤ ((1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) :=
          mul_le_mul hl hN52 (by positivity) (by positivity)
      _ = (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 + (1 - 52 / 1000000) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
      _ ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)
  have hU_sub2 : (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) ≤
      (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
    have heq : (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) =
        (D_b N : ℝ) * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))) * (Nat.sqrt (2 * N) : ℝ) := by ring
    rw [heq]
    have hmul : (D_b N : ℝ) * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))) * (Nat.sqrt (2 * N) : ℝ) ≤
        (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      mul_le_mul (mul_le_mul hDb_ub hlog2_r (by positivity) (by positivity)) hnsqrt_r (by positivity) (by positivity)
    have h1_6 : (1 : ℝ) ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by linarith
    calc _ ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) *
            ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) := by
          have := mul_le_mul h1_6 hmul (by positivity) (by positivity)
          simpa only [one_mul] using this
      _ = (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 + (19 / 10000 + 1 / 100000 + 1 / 2) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      _ ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)
  have hw_t1 : 72 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) ≤
      (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
    have hl : 72 * (Real.log (2 * (N : ℝ)) + 1) ≤ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by linarith
    calc _ = (72 * (Real.log (2 * (N : ℝ)) + 1)) * ((modelNorm5 (P_two N - 1)) ^ 2 * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) := by ring
      _ ≤ ((1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) *
            ((2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ)) :=
          mul_le_mul hl (mul_le_mul hmN_sq hN52 (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 + (4 / 10000000 + (1 - 52 / 1000000)) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      _ ≤ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)
  have hw_t2 : 72 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) *
        (324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ)) ≤
      (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
    have hl : 72 * 324 * (Real.log (2 * (N : ℝ)) + 1) ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by linarith
    calc _ = (72 * 324 * (Real.log (2 * (N : ℝ)) + 1)) * ((modelNorm5 (P_two N - 1)) ^ 2 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ)) := by ring
      _ ≤ ((1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) *
            ((2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 60 / 1000000 : ℝ)) :=
          mul_le_mul hl (mul_le_mul hmN_sq hN60 (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 + (4 / 10000000 + (1 - 60 / 1000000)) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      _ ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)
  have hw_t3 : 72 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) *
        ((D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
          (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) ≤
      (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
    have hl : 144 * (Real.log (2 * (N : ℝ)) + 1) ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by linarith
    have hsum_R : 2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)) ≤
        2 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
      have hs : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith [hdivP_r, hsqrt_r, hs]
    have hlog2_r1 : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
      have : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := hlog2_le
      have h4 : (Real.log (2 * (N : ℝ)) + 1) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
        le_self_pow₀ hlog_ge1 (by decide)
      linarith [h4, hlog_pp']
    calc _ ≤ (144 * (Real.log (2 * (N : ℝ)) + 1)) *
            ((modelNorm5 (P_two N - 1)) ^ 2 * (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
              (2 * (N : ℝ)) ^ (984 / 1000 : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_R
            (by positivity : 0 ≤ 72 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) *
              ((D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)))
          linarith [hmul]
      _ ≤ ((1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) *
            ((2 * (N : ℝ)) ^ (4 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) *
              (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ)) :=
          mul_le_mul hl (mul_le_mul (mul_le_mul (mul_le_mul hmN_sq hDb_ub (by positivity) (by positivity))
            hlog2_r1 (by positivity) (by positivity)) le_rfl (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10000000 + (4 / 10000000 + 19 / 10000 + 1 / 100000 + 984 / 1000) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
            ← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      _ ≤ (1 / 6 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)
  have hG2U_le : ‖realFourier (hiI N) (G₂_U N c w_b) θ‖ ≤
      C_b * ((1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ)) :=
    hG2U.trans (mul_le_mul_of_nonneg_left (by linarith [hU_sub1, hU_sub2]) hCb.le)
  have hG2w_le : ‖realFourier (hiI N) (G₂_w N c w_b) θ‖ ≤
      C_b * ((2 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ)) := by
    refine hG2w.trans (mul_le_mul_of_nonneg_left ?_ hCb.le)
    rw [mul_add, mul_add]
    linarith [hw_t1, hw_t2, hw_t3]
  have hsplit_rf : realFourier (hiI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ =
      realFourier (hiI N) (G₂_U N c w_b) θ - realFourier (hiI N) (G₂_w N c w_b) θ := by
    simp only [realFourier, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hsplit_rf]
  exact (norm_sub_le _ _).trans (by linarith [hG2U_le, hG2w_le])


private lemma stage2_G2_minor_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ (c : ℕ), c ∈ R18 →
      ∀ (w_b : ℕ → ℝ) (C_b : ℝ), 0 < C_b → (∀ d ∈ B_set N, |w_b d| ≤ C_b) →
        ∀ θ : ℝ, ¬ChenBridge.IsMajorArc N θ →
          ‖realFourier (hiI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ‖ ≤
            C_b * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  have hlog_rp := log_le_rpow_ev 200000 10 (1 / 10000000 : ℝ) (by norm_num)
  have hlog_pp := log_le_rpow_ev 100 4 (1 / 100000 : ℝ) (by norm_num)
  filter_upwards [minor_brun_sum_le inps exps, exps.minor_bilinear_mod18_caseA 0,
      w_N_bounds_ev inps, P_two_bounds_ev, Y_mid_ge_five_and_le_z, hiI_bounds_ev, Db_bounds_ev,
      modelNorm5_tight_eventually, hlog_rp, hlog_pp, eventually_ge_atTop 100] with
      N hbr_min hbil ⟨hw_pt, hw_tv, _⟩ hP ⟨hY5, _, _⟩ ⟨hLcut, hNcut2N, hNcut10⟩ ⟨hDb_pos, hDb_ub⟩
      hmn5 hlog_r hlog_pp' hN100
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have h4N1 : (1 : ℝ) ≤ 4 * (N : ℝ) := by linarith
  have h4N2 : (4 * (N : ℝ)) = 2 * (2 * (N : ℝ)) := by ring
  have hP5 := hP.1
  have hP16 := hP.2.1
  have hMY := hP.2.2.2.2.1
  have hPNcut := hP.2.2.2.2.2.1
  have hPm1_low := hP.2.2.2.2.2.2.2.1
  have hP_hi := hP.2.2.2.2.2.2.2.2.1
  have hA_lo_bnd := hP.2.2.2.2.2.2.2.2.2
  have hmN_ub : modelNorm5 (P_two N - 1) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) :=
    (modelNorm5_mono (by omega : P_two N - 1 ≤ z_chen N - 1)).trans hmn5.2.2.2
  have h4000 : (4000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ 200000 * (Real.log (2 * (N : ℝ)) + 1) ^ 10 := by
      have hln1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith [Real.log_nonneg h2N1]
      have hp1 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 10 := one_le_pow₀ hln1
      linarith
    exact h1.trans hlog_r
  have h512 : 512 * (2 : ℝ) ^ 2 * (D_b N : ℝ) ^ 2 * ((((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2) ≤ 2 * (N : ℝ) := by
    have hDb2 : (D_b N : ℝ) ^ 2 ≤ (2 * (N : ℝ)) ^ (38 / 10000 : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hDb_ub 2
      rw [← Real.rpow_mul_natCast (by positivity)] at this
      exact this.trans_eq (by congr 1; norm_num)
    have h4pow : ((((4 * (N : ℝ)) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2) =
        (4 * (N : ℝ)) ^ (112 / 100000 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      congr 1; norm_num
    rw [h4pow, h4N2, Real.mul_rpow (by norm_num) (by positivity)]
    have h2r : (2 : ℝ) ^ (112 / 100000 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (112 / 100000 : ℝ) ≤ 1)
    have h4096 : 512 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (112 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
      have h2_4000 : 4096 ≤ (4000 : ℝ) ^ 2 := by norm_num
      have hsq : (4000 : ℝ) ^ 2 ≤ ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h4000 2
      have hsq_eq : ((2 * (N : ℝ)) ^ (1 / 10000000 : ℝ)) ^ 2 = (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; norm_num
      nlinarith [h2r, h2_4000, hsq, hsq_eq]
    calc 512 * (2 : ℝ) ^ 2 * (D_b N : ℝ) ^ 2 * ((2 : ℝ) ^ (112 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (112 / 100000 : ℝ))
        = (512 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (112 / 100000 : ℝ)) * ((D_b N : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (112 / 100000 : ℝ)) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * ((2 * (N : ℝ)) ^ (38 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (112 / 100000 : ℝ)) :=
          mul_le_mul h4096 (mul_le_mul hDb2 le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (2 * (N : ℝ)) ^ (2 / 10000000 + (38 / 10000 + 112 / 100000) : ℝ) := by
          rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      _ = 2 * (N : ℝ) := Real.rpow_one _
  have h64 : 64 * (2 : ℝ) * (D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
        ((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (N : ℝ) := by
    have hmin_le : min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) ≤
        (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
      rw [min_self]
      have h1 : ((2 * N / (P_two N - 1) : ℕ) : ℝ) ≤ (2 * (N : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < P_two N - 1))]
        exact_mod_cast Nat.div_mul_le_self (2 * N) (P_two N - 1)
      have h2 := h1.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hPm1_low)
      have hm : (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) = 2 * (N : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)] at h2
      exact le_of_mul_le_mul_right (h2.trans_eq hm.symm) (Real.rpow_pos_of_pos (by positivity) _)
    have hDb2 : (D_b N : ℝ) ^ 2 ≤ (2 * (N : ℝ)) ^ (38 / 10000 : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hDb_ub 2
      rw [← Real.rpow_mul_natCast (by positivity)] at this
      exact this.trans_eq (by congr 1; norm_num)
    have h4p4 : ((4 * (N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 =
        (2 : ℝ) ^ (56 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (56 / 100000 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      have heq : (4 : ℝ) * (N : ℝ) = 2 * (2 * (N : ℝ)) := by ring
      rw [heq, Real.mul_rpow (by norm_num) (by positivity)]
      congr 1 <;> congr 1 <;> norm_num
    rw [h4p4]
    have h256 : 64 * (2 : ℝ) * (2 : ℝ) ^ (56 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by
      have h2r : (2 : ℝ) ^ (56 / 100000 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (56 / 100000 : ℝ) ≤ 1)
      linarith [h4000, h2r]
    calc 64 * (2 : ℝ) * (D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
            ((2 : ℝ) ^ (56 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (56 / 100000 : ℝ))
        = (64 * (2 : ℝ) * (2 : ℝ) ^ (56 / 100000 : ℝ)) *
            ((D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
              (2 * (N : ℝ)) ^ (56 / 100000 : ℝ)) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) *
            ((2 * (N : ℝ)) ^ (38 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (56 / 100000 : ℝ)) :=
          mul_le_mul h256 (mul_le_mul (mul_le_mul hDb2 hmin_le (by positivity) (by positivity))
            le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 / 10000000 + (38 / 10000 + 984 / 1000 + 56 / 100000) : ℝ) := by
          rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      _ = 2 * (N : ℝ) := Real.rpow_one _
  have hA_lo' : 1 ≤ P_two N - 1 ∧ P_two N - 1 ≤ 2 * N / (P_two N - 1) ∧ 2 * N / (P_two N - 1) ≤ 2 * N := by
    have hP2N_sq : (P_two N - 1) ^ 2 ≤ 2 * N := by
      have h1 : ((P_two N - 1 : ℕ) : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) := by
        have : ((P_two N - 1 : ℕ) : ℝ) ≤ (P_two N : ℝ) := by exact_mod_cast Nat.sub_le _ _
        exact this.trans hP_hi
      have hsq : ((P_two N - 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (2 * (N : ℝ)) ^ (32 / 1000 : ℝ) := by
        calc _ ≤ (2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = 4 * ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ)) ^ 2 := by ring
          _ = 4 * (2 * (N : ℝ)) ^ (32 / 1000 : ℝ) := by
              rw [← Real.rpow_mul_natCast (by positivity)]; congr 2; norm_num
      have h4le : 4 * (2 * (N : ℝ)) ^ (32 / 1000 : ℝ) ≤ 2 * (N : ℝ) := by
        have h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by linarith [h4000]
        calc _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (32 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 10000000 + 32 / 1000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
          _ = 2 * (N : ℝ) := Real.rpow_one _
      exact_mod_cast hsq.trans h4le
    refine ⟨by omega, (Nat.le_div_iff_mul_le (by omega : 0 < P_two N - 1)).mpr ((sq (P_two N - 1)).symm ▸ hP2N_sq),
      Nat.div_le_self _ _⟩
  have hDb_le : D_b N ≤ N := by
    have h2_le : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) := by linarith only [h4000]
    have hmul : 2 * (D_b N : ℝ) ≤ 2 * (N : ℝ) := by
      calc 2 * (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) :=
            mul_le_mul h2_le hDb_ub (Nat.cast_nonneg _) (by positivity)
        _ = (2 * (N : ℝ)) ^ (1 / 10000000 + 19 / 10000 : ℝ) := (Real.rpow_add (by positivity) _ _).symm
        _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        _ = 2 * (N : ℝ) := Real.rpow_one _
    exact_mod_cast (by linarith only [hmul] : (D_b N : ℝ) ≤ (N : ℝ))
  intro c hcR18 w_b C_b hCb hw_b θ hmin
  -- 1) Bound `realFourier (hiI N) (G₂_U N c w_b) θ`
  have hG2U : ‖realFourier (hiI N) (G₂_U N c w_b) θ‖ ≤
      C_b * (2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) +
        (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ))) := by
    let gU : ℕ → ℂ := fun p =>
      if Nat.Prime p ∧ p ≡ c [MOD 18] then (B_fn N w_b (p + 2) : ℂ) * Ex (θ * (p : ℝ)) else 0
    have hsplit : realFourier (hiI N) (G₂_U N c w_b) θ =
        (∑ p ∈ Finset.Ioc (N_cut N) (2 * N), ((Real.log (p : ℝ) : ℝ) : ℂ) * gU p) +
        (∑ p ∈ Finset.Ioc 0 (2 * N),
          if ¬Nat.Prime p then
            ((ArithmeticFunction.vonMangoldt p *
              (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0) := by
      rw [realFourier]
      have hsub : hiI N ⊆ Finset.Ioc 0 (2 * N) := Finset.Ioc_subset_Ioc_left (Nat.zero_le _)
      have hpp_eq : (∑ p ∈ Finset.Ioc 0 (2 * N), if ¬Nat.Prime p then
            ((ArithmeticFunction.vonMangoldt p *
              (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
          ∑ p ∈ hiI N, if ¬Nat.Prime p then
            ((ArithmeticFunction.vonMangoldt p * (if p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0 := by
        symm
        calc (∑ p ∈ hiI N, if ¬Nat.Prime p then
              ((ArithmeticFunction.vonMangoldt p * (if p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
              else 0)
            = ∑ p ∈ hiI N, if ¬Nat.Prime p then
                ((ArithmeticFunction.vonMangoldt p *
                  (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
              else 0 := Finset.sum_congr rfl fun p hp => by
                by_cases hnp : ¬Nat.Prime p
                · rw [if_pos hnp, if_pos hnp]
                  by_cases h18 : p ≡ c [MOD 18]
                  · rw [if_pos h18, if_pos ⟨hp, h18⟩]
                  · rw [if_neg h18, if_neg (fun h => h18 h.2)]
                · rw [if_neg hnp, if_neg hnp]
          _ = ∑ p ∈ Finset.Ioc 0 (2 * N), if ¬Nat.Prime p then
                ((ArithmeticFunction.vonMangoldt p *
                  (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
              else 0 := by
                refine Finset.sum_subset hsub fun p _ hpni => ?_
                by_cases hnp : ¬Nat.Prime p
                · rw [if_pos hnp, if_neg (fun h => hpni h.1)]; simp
                · rw [if_neg hnp]
      rw [hpp_eq]
      change (∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (G₂_U N c w_b p : ℂ) * Ex (θ * (p : ℝ))) =
          (∑ p ∈ Finset.Ioc (N_cut N) (2 * N), ((Real.log (p : ℝ) : ℝ) : ℂ) * gU p) +
          (∑ p ∈ Finset.Ioc (N_cut N) (2 * N), if ¬Nat.Prime p then
            ((ArithmeticFunction.vonMangoldt p * (if p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp [G₂_U, gU]
      by_cases hpr : Nat.Prime p <;> by_cases h18 : p ≡ c [MOD 18]
      · rw [if_pos ⟨hp, h18⟩, if_pos ⟨hpr, h18⟩, if_neg (not_not.mpr hpr),
          ArithmeticFunction.vonMangoldt_apply_prime hpr]; push_cast; ring
      · rw [if_neg (fun h => h18 h.2), if_neg (fun h => h18 h.2), if_neg (not_not.mpr hpr)]; simp
      · rw [if_pos ⟨hp, h18⟩, if_neg (fun h => hpr h.1), if_pos hpr, if_pos h18]; push_cast; ring
      · rw [if_neg (fun h => h18 h.2), if_neg (fun h => h18 h.2), if_pos hpr, if_neg h18]; simp
    have hgU_bnd : ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
        ‖∑ p ∈ Finset.Ioc (N_cut N) k, gU p‖ ≤ C_b * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
      intro k hk
      have heq : (∑ p ∈ Finset.Ioc (N_cut N) k, gU p) =
          ∑ p ∈ Finset.Ioc (N_cut N) k, if Nat.Prime p ∧ p ≡ c [MOD 18] then
            ((∑ d ∈ B_set N, if d ∣ p + 2 then w_b d else 0 : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0 :=
        Finset.sum_congr rfl fun p _ => rfl
      rw [heq]
      exact hbr_min (N_cut N) k c θ w_b C_b hmin hcR18 hLcut (Finset.mem_Ioc.mp hk).1.le (Finset.mem_Ioc.mp hk).2 hCb hw_b
    have h1 := abel_Ioc_log_bound (N_cut N) (2 * N) (by omega) hNcut2N gU
      (C_b * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) (by positivity) hgU_bnd
    have h2 := prime_power_Bfn_norm_le (2 * N) (by omega) θ
      (fun p => if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0)
      (C_b * (D_b N : ℝ)) (by positivity) (fun p _ => by
        split_ifs
        · exact abs_B_fn_le N w_b C_b hCb.le hw_b (p + 2)
        · rw [abs_zero]; positivity)
    have ht12 := (norm_add_le _ _).trans (add_le_add h1 h2)
    have ht12' : ‖realFourier (hiI N) (G₂_U N c w_b) θ‖ ≤
        2 * Real.log (2 * (N : ℝ)) * (C_b * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) +
          C_b * (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log (2 * (N : ℝ)) := by
      rw [hsplit]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using ht12
    exact ht12'.trans_eq (by ring)
  -- 2) Bound `realFourier (hiI N) (G₂_w N c w_b) θ` via Abel on `w_N` + `minor_brun_sum_le` + `minor_bilinear_mod18_caseA 0`
  have hG2w : ‖realFourier (hiI N) (G₂_w N c w_b) θ‖ ≤
      C_b * ((72 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1)) *
        ((N : ℝ) ^ (1 - 52 / 1000000 : ℝ) + 324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
          (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) *
            (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))))) :=
    stage2_G2_minor_w_bound N c θ w_b C_b hN100 h2N1 hP5 hP16 hA_lo_bnd hY5
      (by omega : max 5 (Y_mid N) ≤ 2 * N)
      (by omega : 2 ≤ N_cut N) hLcut hPNcut hNcut2N hDb_pos hDb_le h512 h64 hA_lo' hCb hw_b hmin hcR18 hw_tv hbr_min hbil
  exact stage2_G2_minor_combine N c θ w_b C_b hN100 h2N1 hPm1_low hDb_ub hmN_ub hlog_r hlog_pp' hCb hG2U hG2w


private lemma stage2_major_G2w_hm_err_at (inps : ChenGrhInputs.{0, 0})
    (N L_lo M₀ u₀ k : ℕ) (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (hP5 : 5 ≤ P_two N) (hlogP1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ))
    (hNcut2N : L_lo ≤ 2 * N) (hki : L_lo < k ∧ k ≤ 2 * N)
    (hM0_pos : 0 < M₀) (hu0_cop : Nat.Coprime u₀ M₀)
    (hM0_tot_ge1 : (1 : ℝ) ≤ (M₀.totient : ℝ))
    (hlog_M0_2N : Real.log (2 * (M₀ : ℝ) * (2 * (N : ℝ))) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1))
    (hmn_pos : 0 < modelNorm5 (P_two N - 1)) (hmn_ge1 : 1 ≤ modelNorm5 (P_two N - 1))
    (hw_pt : ∀ y ∈ Finset.Icc (L_lo) (2 * N),
      1 - 2 / 10 ^ 15 ≤ w_N N y ∧ w_N N y ≤ 1 + 2 / 10 ^ 15 ∧ w_N N y * rho_N N y = 1)
    (hw_tv : ∀ (φ : ℕ → ℕ), Monotone φ → ∀ (L U : ℕ), L ≤ U →
      (∀ k ∈ Finset.Icc L U, φ k ∈ Finset.Icc (L_lo) (2 * N)) →
        |w_N N (φ U)| + ∑ k ∈ Finset.Ico L U, |w_N N (φ (k + 1)) - w_N N (φ k)| ≤
          24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1)) :
    ∀ m ∈ S_m N,
      |(∑ j ∈ (Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m)).filter Nat.Prime,
          if m * j ≡ u₀ [MOD M₀] then w_N N (m * j) else 0) -
        (1 / (M₀.totient : ℝ)) *
          ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m),
            w_N N (m * j) / Real.log (j : ℝ)| ≤
        if Nat.Coprime m M₀ then
          (24 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) + 2) *
            ((2 + 2 * 0) * (2 * inps.grh_C * Real.sqrt (2 * (N : ℝ) / (m : ℝ)) *
                (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) +
              Real.sqrt (2 * (N : ℝ) / (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ)))
        else 2 * (2 * (N : ℝ) / (m : ℝ)) := by
  have hM0_pos_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0_pos
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  have hLm : P_two N - 1 ≤ L_m N m := L_m_ge hm
  let L := max (L_lo / m) (L_m N m)
  let U := k / m
  have hL2 : 2 ≤ L := le_trans (by omega) (le_trans hLm (le_max_right _ _))
  have hLP : P_two N - 1 ≤ L := le_trans hLm (le_max_right _ _)
  have hmU_le : m * U ≤ 2 * N := (Nat.mul_div_le k m).trans hki.2
  have hU_le_2N : (U : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmr]
    exact_mod_cast ((Nat.div_mul_le_self k m).trans hki.2 : U * m ≤ 2 * N)
  by_cases hLU : L < U
  · by_cases hm_cop : Nat.Coprime m M₀
    · rw [if_pos hm_cop]
      haveI : NeZero M₀ := ⟨hM0_pos.ne'⟩
      let u_m : (ZMod M₀)ˣ := ZMod.unitOfCoprime m hm_cop
      let u_u0 : (ZMod M₀)ˣ := ZMod.unitOfCoprime u₀ hu0_cop
      let a_m : ℕ := ((u_m⁻¹ * u_u0 : (ZMod M₀)ˣ) : ZMod M₀).val
      have ha_m_cast : (a_m : ZMod M₀) = ((u_m⁻¹ * u_u0 : (ZMod M₀)ˣ) : ZMod M₀) := ZMod.natCast_zmod_val _
      have ha_m_cop : Nat.Coprime a_m M₀ := by
        rw [← ZMod.isUnit_iff_coprime, ha_m_cast]
        exact Units.isUnit _
      have hm_cong_iff : ∀ j : ℕ, m * j ≡ u₀ [MOD M₀] ↔ Nat.mod j M₀ = Nat.mod a_m M₀ := by
        intro j
        rw [← ZMod.natCast_eq_natCast_iff]
        have hmod_iff : j.mod M₀ = a_m.mod M₀ ↔ (j : ZMod M₀) = (a_m : ZMod M₀) :=
          (ZMod.natCast_eq_natCast_iff j a_m M₀).symm
        rw [hmod_iff, Nat.cast_mul, ha_m_cast]
        have hum : (m : ZMod M₀) = (u_m : ZMod M₀) := rfl
        have huu : (u₀ : ZMod M₀) = (u_u0 : ZMod M₀) := rfl
        rw [hum, huu, Units.val_mul]
        constructor
        · intro h
          calc (j : ZMod M₀) = ((u_m⁻¹ : (ZMod M₀)ˣ) : ZMod M₀) * ((u_m : (ZMod M₀)ˣ) * (j : ZMod M₀)) := by
                rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            _ = ((u_m⁻¹ : (ZMod M₀)ˣ) : ZMod M₀) * (u_u0 : ZMod M₀) := by rw [h]
        · intro h
          calc (u_m : ZMod M₀) * (j : ZMod M₀) = (u_m : ZMod M₀) * (((u_m⁻¹ : (ZMod M₀)ˣ) : ZMod M₀) * (u_u0 : ZMod M₀)) := by rw [h]
            _ = (u_u0 : ZMod M₀) := by rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      let φ : ℕ → ℕ := fun j => max (L_lo) (m * j)
      have hφ_mono : Monotone φ := fun x y hxy => max_le_max_left _ (Nat.mul_le_mul_left m hxy)
      have hφ_mem : ∀ j ∈ Finset.Icc L U, φ j ∈ Finset.Icc (L_lo) (2 * N) := fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le hNcut2N ((Nat.mul_le_mul_left m hj'.2).trans hmU_le)⟩
      let g_m : ℕ → ℝ := fun j => w_N N (φ j)
      let h_m : ℕ → ℝ := fun j =>
        (if Nat.Prime j ∧ Nat.mod j M₀ = Nat.mod a_m M₀ then (1 : ℝ) else 0) -
          (1 / (M₀.totient : ℝ)) / Real.log (j : ℝ)
      have hrew_diff :
          (∑ j ∈ (Finset.Ioc L U).filter Nat.Prime, if m * j ≡ u₀ [MOD M₀] then w_N N (m * j) else 0) -
            (1 / (M₀.totient : ℝ)) * ∑ j ∈ Finset.Ioc L U, w_N N (m * j) / Real.log (j : ℝ) =
          ∑ j ∈ Finset.Ioc L U, g_m j * h_m j := by
        have h1 : (∑ j ∈ (Finset.Ioc L U).filter Nat.Prime, if m * j ≡ u₀ [MOD M₀] then w_N N (m * j) else 0) =
            ∑ j ∈ Finset.Ioc L U, g_m j * (if Nat.Prime j ∧ Nat.mod j M₀ = Nat.mod a_m M₀ then (1 : ℝ) else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjL : L_lo / m < j := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hj).1
          have hmj : L_lo < m * j := by rw [Nat.div_lt_iff_lt_mul hm1] at hjL; linarith only [hjL]
          have hφ_eq : φ j = m * j := max_eq_right hmj.le
          dsimp [g_m]
          rw [hφ_eq]
          by_cases hjp : Nat.Prime j <;> by_cases hjc : m * j ≡ u₀ [MOD M₀]
          · have hjc' := (hm_cong_iff j).mp hjc
            simp only [hjp, hjc, hjc', and_self, ↓reduceIte, mul_one]
          · have hjc' : ¬j.mod M₀ = a_m.mod M₀ := fun h => hjc ((hm_cong_iff j).mpr h)
            simp only [hjp, hjc, hjc', and_false, ↓reduceIte, mul_zero]
          · simp only [hjp, false_and, ↓reduceIte, mul_zero]
          · simp only [hjp, false_and, ↓reduceIte, mul_zero]
        have h2 : (1 / (M₀.totient : ℝ)) * ∑ j ∈ Finset.Ioc L U, w_N N (m * j) / Real.log (j : ℝ) =
            ∑ j ∈ Finset.Ioc L U, g_m j * ((1 / (M₀.totient : ℝ)) / Real.log (j : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjL : L_lo / m < j := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hj).1
          have hmj : L_lo < m * j := by rw [Nat.div_lt_iff_lt_mul hm1] at hjL; linarith only [hjL]
          have hφ_eq : φ j = m * j := max_eq_right hmj.le
          dsimp [g_m]
          rw [hφ_eq]
          ring
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [h_m]; ring
      have htv_gm : |g_m U| + ∑ j ∈ Finset.Ico L U, |g_m (j + 1) - g_m j| ≤
          24 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) + 2 := by
        have h1 := hw_tv φ hφ_mono L U hLU.le hφ_mem
        have hlog1_pos : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith only [Real.log_nonneg h2N1]
        have hmn_le_sq : modelNorm5 (P_two N - 1) ≤ (modelNorm5 (P_two N - 1)) ^ 2 := by
          calc modelNorm5 (P_two N - 1) = modelNorm5 (P_two N - 1) * 1 := (mul_one _).symm
            _ ≤ modelNorm5 (P_two N - 1) * modelNorm5 (P_two N - 1) := mul_le_mul_of_nonneg_left hmn_ge1 hmn_pos.le
            _ = (modelNorm5 (P_two N - 1)) ^ 2 := (sq _).symm
        have h2 : 24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1) ≤
            24 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn_le_sq (by norm_num)) hlog1_pos
        linarith only [h1, h2]
      have hhm_bnd : ∀ u ∈ Finset.Ioc L U, |∑ j ∈ Finset.Ioc L u, h_m j| ≤
          (2 + 2 * 0) * (2 * inps.grh_C * Real.sqrt (2 * (N : ℝ) / (m : ℝ)) *
              (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) +
            Real.sqrt (2 * (N : ℝ) / (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ)) := by
        intro u hu
        have hui := Finset.mem_Ioc.mp hu
        have hgrh := inps.grh_prime_twisted L u M₀ a_m hL2 hui.1.le hM0_pos ha_m_cop 0
        have hEx0 : ∀ x : ℝ, Ex (x * 0) = 1 := fun x => by simp [Ex]
        have heq_sum : ((∑ j ∈ Finset.Ioc L u, h_m j : ℝ) : ℂ) =
            (∑ p ∈ (Finset.Ioc L u).filter (fun p => p.Prime ∧ Nat.mod p M₀ = Nat.mod a_m M₀), Ex ((p : ℝ) * 0)) -
              (1 / (M₀.totient : ℂ)) * ∑ k ∈ Finset.Ioc L u, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * 0) := by
          have h1 : ((∑ j ∈ Finset.Ioc L u, if Nat.Prime j ∧ Nat.mod j M₀ = Nat.mod a_m M₀ then (1 : ℝ) else 0 : ℝ) : ℂ) =
              ∑ p ∈ (Finset.Ioc L u).filter (fun p => p.Prime ∧ Nat.mod p M₀ = Nat.mod a_m M₀), Ex ((p : ℝ) * 0) := by
            rw [Finset.sum_filter]
            push_cast
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hEx0]; split_ifs <;> simp
          have h2 : ((∑ j ∈ Finset.Ioc L u, (1 / (M₀.totient : ℝ)) / Real.log (j : ℝ) : ℝ) : ℂ) =
              (1 / (M₀.totient : ℂ)) * ∑ k ∈ Finset.Ioc L u, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * 0) := by
            rw [Finset.mul_sum]
            push_cast
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hEx0]; ring
          have h3 : (∑ j ∈ Finset.Ioc L u, h_m j) =
              (∑ j ∈ Finset.Ioc L u, if Nat.Prime j ∧ Nat.mod j M₀ = Nat.mod a_m M₀ then (1 : ℝ) else 0) -
                ∑ j ∈ Finset.Ioc L u, (1 / (M₀.totient : ℝ)) / Real.log (j : ℝ) := by
            rw [← Finset.sum_sub_distrib]
          rw [h3, Complex.ofReal_sub, h1, h2]
        have hnorm_eq : |∑ j ∈ Finset.Ioc L u, h_m j| =
            ‖(∑ p ∈ (Finset.Ioc L u).filter (fun p => p.Prime ∧ Nat.mod p M₀ = Nat.mod a_m M₀), Ex ((p : ℝ) * 0)) -
              (1 / (M₀.totient : ℂ)) * ∑ k ∈ Finset.Ioc L u, ((1 / Real.log (k : ℝ) : ℝ) : ℂ) * Ex ((k : ℝ) * 0)‖ := by
          rw [← heq_sum, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq]
        refine hgrh.trans ?_
        have hu_le_2N : u ≤ 2 * N := (hui.2.trans (Nat.le_mul_of_pos_left U hm1)).trans hmU_le
        have hu_le_r : (u : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := (by exact_mod_cast hui.2 : (u : ℝ) ≤ U).trans hU_le_2N
        have hsqrt_u : Real.sqrt (u : ℝ) ≤ Real.sqrt (2 * (N : ℝ) / (m : ℝ)) := Real.sqrt_le_sqrt hu_le_r
        have hnsqrt_u : (Nat.sqrt u : ℝ) ≤ Real.sqrt (2 * (N : ℝ) / (m : ℝ)) := by
          have h1 : (Nat.sqrt u : ℝ) ≤ Real.sqrt (u : ℝ) := by
            rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            exact_mod_cast Nat.sqrt_le' u
          exact h1.trans hsqrt_u
        have hlog_u_le : Real.log (u : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < u)) (by exact_mod_cast hu_le_2N)
        have hM0_pos_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0_pos
        have hu_pos_r : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have hP1_pos_r : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P_two N - 1)
        have hlog_u_M0 : Real.log (2 * (M₀ : ℝ) * (u : ℝ)) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) :=
          (Real.log_le_log (mul_pos (mul_pos zero_lt_two hM0_pos_r) hu_pos_r)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le_2N) (by positivity))).trans hlog_M0_2N
        have hlog2_u : (Nat.log 2 u : ℝ) ≤ (Nat.log 2 (2 * N) : ℝ) := by
          exact_mod_cast Nat.log_mono_right hu_le_2N
        have hlogL1 : 1 ≤ Real.log (L : ℝ) := hlogP1.trans (Real.log_le_log hP1_pos_r (by exact_mod_cast hLP))
        have hnum : ((2 + 2 * Real.pi * |0| * (u : ℝ)) * (2 * inps.grh_C * Real.sqrt (u : ℝ) *
              (Real.log (2 * (M₀ : ℝ) * (u : ℝ))) ^ 2) +
              (Nat.sqrt u : ℝ) * ((Nat.log 2 u : ℝ) + 1) * Real.log (u : ℝ)) ≤
            (2 + 2 * 0) * (2 * inps.grh_C * Real.sqrt (2 * (N : ℝ) / (m : ℝ)) *
                (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) +
              Real.sqrt (2 * (N : ℝ) / (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ)) := by
          simp only [abs_zero, mul_zero, zero_mul, add_zero]
          have hlog_u_M0_nn : 0 ≤ Real.log (2 * (M₀ : ℝ) * (u : ℝ)) :=
            Real.log_nonneg (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) hM0_pos) (by omega : 0 < u))
          have hlog_u_nn : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u))
          have hsq1 : (Real.log (2 * (M₀ : ℝ) * (u : ℝ))) ^ 2 ≤ (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 :=
            pow_le_pow_left₀ hlog_u_M0_nn hlog_u_M0 2
          have ht1 : 2 * (2 * inps.grh_C * Real.sqrt (u : ℝ) * (Real.log (2 * (M₀ : ℝ) * (u : ℝ))) ^ 2) ≤
              2 * (2 * inps.grh_C * Real.sqrt (2 * (N : ℝ) / (m : ℝ)) * (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_u (mul_nonneg zero_le_two inps.grh_C_pos.le))
              hsq1 (sq_nonneg _) (by positivity)) (by norm_num)
          have ht2 : (Nat.sqrt u : ℝ) * ((Nat.log 2 u : ℝ) + 1) * Real.log (u : ℝ) ≤
              Real.sqrt (2 * (N : ℝ) / (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ)) :=
            mul_le_mul (mul_le_mul hnsqrt_u (by linarith only [hlog2_u]) (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Real.sqrt_nonneg _))
              hlog_u_le hlog_u_nn (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one))
          linarith only [ht1, ht2]
        exact (div_le_self (by positivity) hlogL1).trans hnum
      rw [hrew_diff]
      have h2N_div_nn : 0 ≤ 2 * (N : ℝ) / (m : ℝ) := div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hmr.le
      have hlog2N_nn' : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
      have hB_nn : 0 ≤ (2 + 2 * 0) * (2 * inps.grh_C * Real.sqrt (2 * (N : ℝ) / (m : ℝ)) *
            (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) +
          Real.sqrt (2 * (N : ℝ) / (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ)) := by
        refine add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two inps.grh_C_pos.le)
          (Real.sqrt_nonneg _)) (sq_nonneg _)))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) hlog2N_nn')
      exact (abel_real_Ioc_sum_bound L U hLU.le g_m h_m _ hB_nn hhm_bnd).trans
        (mul_le_mul_of_nonneg_right htv_gm hB_nn)
    · rw [if_neg hm_cop]
      have hzero : ∀ j ∈ (Finset.Ioc L U).filter Nat.Prime,
          (if m * j ≡ u₀ [MOD M₀] then w_N N (m * j) else 0) = 0 := by
        intro j _
        rw [if_neg]
        intro hmj
        exact hm_cop (Nat.Coprime.coprime_dvd_left (dvd_mul_right m j) (modEq_coprime hmj hu0_cop))
      have hP1_pos_r : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P_two N - 1)
      have hsum_j_nn : 0 ≤ ∑ j ∈ Finset.Ioc L U, w_N N (m * j) / Real.log (j : ℝ) := by
        refine Finset.sum_nonneg fun j hj => ?_
        have hjL : L_lo / m < j := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hj).1
        have hmj : L_lo < m * j := by rw [Nat.div_lt_iff_lt_mul hm1] at hjL; linarith only [hjL]
        have hmjp : m * j ∈ Finset.Icc (L_lo) (2 * N) :=
          Finset.mem_Icc.mpr ⟨hmj.le, (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp hj).2).trans hmU_le⟩
        have hw := hw_pt (m * j) hmjp
        have hj1_n : 1 ≤ j := (by omega : 1 ≤ L).trans (Finset.mem_Ioc.mp hj).1.le
        exact div_nonneg (by linarith only [hw.1]) (Real.log_nonneg (by exact_mod_cast hj1_n))
      rw [Finset.sum_eq_zero hzero, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) hsum_j_nn)]
      have hpt_j : ∀ j ∈ Finset.Ioc L U, w_N N (m * j) / Real.log (j : ℝ) ≤ 2 := by
        intro j hj
        have hjL : L_lo / m < j := lt_of_le_of_lt (le_max_left _ _) (Finset.mem_Ioc.mp hj).1
        have hmj : L_lo < m * j := by rw [Nat.div_lt_iff_lt_mul hm1] at hjL; linarith only [hjL]
        have hmjp : m * j ∈ Finset.Icc (L_lo) (2 * N) :=
          Finset.mem_Icc.mpr ⟨hmj.le, (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp hj).2).trans hmU_le⟩
        have hw := hw_pt (m * j) hmjp
        have hjP : P_two N - 1 ≤ j := le_trans hLP (Finset.mem_Ioc.mp hj).1.le
        have hlogj : 1 ≤ Real.log (j : ℝ) := hlogP1.trans (Real.log_le_log hP1_pos_r (by exact_mod_cast hjP))
        exact (div_le_self (by linarith only [hw.1]) hlogj).trans (by linarith only [hw.2.1])
      have hsum_j : ∑ j ∈ Finset.Ioc L U, w_N N (m * j) / Real.log (j : ℝ) ≤ 2 * (2 * (N : ℝ) / (m : ℝ)) := by
        calc ∑ j ∈ Finset.Ioc L U, w_N N (m * j) / Real.log (j : ℝ)
            ≤ ∑ _j ∈ Finset.Ioc L U, (2 : ℝ) := Finset.sum_le_sum hpt_j
          _ = (((U - L : ℕ) : ℝ)) * 2 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
          _ ≤ (U : ℝ) * 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le U L) zero_le_two
          _ ≤ (2 * (N : ℝ) / (m : ℝ)) * 2 := mul_le_mul_of_nonneg_right hU_le_2N zero_le_two
          _ = 2 * (2 * (N : ℝ) / (m : ℝ)) := by ring
      calc (1 / (M₀.totient : ℝ)) * ∑ j ∈ Finset.Ioc L U, w_N N (m * j) / Real.log (j : ℝ)
          ≤ 1 * (2 * (2 * (N : ℝ) / (m : ℝ))) :=
            mul_le_mul (one_div_le_one_div_of_le zero_lt_one hM0_tot_ge1 |>.trans_eq one_div_one) hsum_j hsum_j_nn zero_le_one
        _ = 2 * (2 * (N : ℝ) / (m : ℝ)) := one_mul _
  · have hIoc_e : Finset.Ioc L U = ∅ := Finset.Ioc_eq_empty hLU
    simp only [L, U] at hIoc_e
    rw [hIoc_e, Finset.filter_empty, Finset.sum_empty, Finset.sum_empty, mul_zero, sub_zero, abs_zero]
    have hlog2N_nn' : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    split_ifs
    · refine mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (add_nonneg hlog2N_nn' zero_le_one)) zero_le_two)
        (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two inps.grh_C_pos.le)
          (Real.sqrt_nonneg _)) (sq_nonneg _)))
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Nat.cast_nonneg _) zero_le_one)) hlog2N_nn'))
    · exact mul_nonneg zero_le_two (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hmr.le)

private lemma stage2_major_G2w_ncop_sum
    (N M₀ : ℕ) (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hN100 : 100 ≤ N) (hP5 : 5 ≤ P_two N)
    (hM0_pos : 0 < M₀) (hM0_le : M₀ ≤ (2 * N) ^ 2) :
    ∑ m ∈ (S_m N).filter (¬Nat.Coprime · M₀), 2 * (2 * (N : ℝ) / (m : ℝ)) ≤
      4 * (2 * (N : ℝ)) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Real.log (2 * (N : ℝ)) + 1) / ((P_two N : ℝ)) := by
  have hex_q : ∀ m ∈ (S_m N).filter (¬Nat.Coprime · M₀),
      ∃ q ∈ M₀.primeFactors, P_two N ≤ q ∧ q ∣ m := by
    intro m hm
    have hmf := Finset.mem_filter.mp hm
    have hnot : 1 < Nat.gcd m M₀ := by
      rw [Nat.Coprime] at hmf
      have hpos := Nat.gcd_pos_of_pos_right m hM0_pos
      omega
    let q := (Nat.gcd m M₀).minFac
    have hqp : Nat.Prime q := Nat.minFac_prime hnot.ne'
    have hqd : q ∣ Nat.gcd m M₀ := Nat.minFac_dvd _
    have hqm : q ∣ m := hqd.trans (Nat.gcd_dvd_left m M₀)
    have hqM : q ∣ M₀ := hqd.trans (Nat.gcd_dvd_right m M₀)
    have hmpos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmf.1).1).1
    have hqP : P_two N ≤ q := (Finset.mem_filter.mp hmf.1).2.2.2 q (Nat.mem_primeFactors.mpr ⟨hqp, hqm, hmpos.ne'⟩)
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqM, hM0_pos.ne'⟩, hqP, hqm⟩
  let Mf := M₀.primeFactors.filter (P_two N ≤ ·)
  have hsub_m : ∀ m ∈ (S_m N).filter (¬Nat.Coprime · M₀),
      m ∈ Mf.biUnion fun q => (Finset.Icc 1 (2 * N / q)).image (q * ·) := by
    intro m hm
    obtain ⟨q, hqM, hqP, k', rfl⟩ := hex_q m hm
    have hm_le : q * k' ≤ 2 * N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).2.trans (Nat.div_le_self _ _)
    have hm_pos : 0 < q * k' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqM, hqP⟩, Finset.mem_image.mpr ⟨k', Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact Nat.pos_of_mul_pos_left hm_pos
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by rw [mul_comm]; exact hm_le)
  have hsum1 : ∑ m ∈ (S_m N).filter (¬Nat.Coprime · M₀), 2 * (2 * (N : ℝ) / (m : ℝ)) ≤
      ∑ q ∈ Mf, ∑ m ∈ (Finset.Icc 1 (2 * N / q)).image (q * ·), 2 * (2 * (N : ℝ) / (m : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun _ _ _ => by positivity)).trans
      (sum_biUnion_le_sum_sum _ _ _ (fun _ => by positivity))
  have hpt_q : ∀ q ∈ Mf, ∑ m ∈ (Finset.Icc 1 (2 * N / q)).image (q * ·), 2 * (2 * (N : ℝ) / (m : ℝ)) ≤
      2 * (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) / (P_two N : ℝ) := by
    intro q hq
    have hqP : P_two N ≤ q := (Finset.mem_filter.mp hq).2
    have hq_pos : 0 < q := by omega
    have hle1 : ∑ m ∈ (Finset.Icc 1 (2 * N / q)).image (q * ·), 2 * (2 * (N : ℝ) / (m : ℝ)) ≤
        ∑ t ∈ Finset.Icc 1 (2 * N / q), 2 * (2 * (N : ℝ) / ((q * t : ℕ) : ℝ)) :=
      Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    have hle2 : ∑ t ∈ Finset.Icc 1 (2 * N / q), 2 * (2 * (N : ℝ) / ((q * t : ℕ) : ℝ)) =
        (2 * (2 * (N : ℝ)) / (q : ℝ)) * ∑ t ∈ Finset.Icc 1 (2 * N / q), (1 : ℝ) / t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by push_cast; ring
    have hsum_t : ∑ t ∈ Finset.Icc 1 (2 * N / q), (1 : ℝ) / t ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have hsub : Finset.Icc 1 (2 * N / q) ⊆ Finset.Icc 1 (2 * N) :=
        Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      simpa only [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N) : (1 : ℝ) ≤ 2 * (N : ℝ)),
        Nat.cast_mul, Nat.cast_ofNat] using sum_inv_Icc_le (2 * N)
    have hq_div : 2 * (2 * (N : ℝ)) / (q : ℝ) ≤ 2 * (2 * (N : ℝ)) / (P_two N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < P_two N)) (by exact_mod_cast hqP)
    calc _ ≤ (2 * (2 * (N : ℝ)) / (q : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) :=
          hle1.trans (hle2 ▸ mul_le_mul_of_nonneg_left hsum_t (by positivity))
      _ ≤ (2 * (2 * (N : ℝ)) / (P_two N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hq_div (by linarith [Real.log_nonneg h2N1])
      _ = _ := by ring
  have hMf_card : Mf.card ≤ 2 * (Nat.log 2 (2 * N) + 1) := by
    have h2pow : 2 ^ M₀.primeFactors.card ≤ (2 * N) ^ 2 := by
      calc 2 ^ M₀.primeFactors.card = ∏ _q ∈ M₀.primeFactors, 2 := by simp
        _ ≤ ∏ q ∈ M₀.primeFactors, q :=
            Finset.prod_le_prod' fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le
        _ ≤ M₀ := Nat.le_of_dvd hM0_pos (Nat.prod_primeFactors_dvd M₀)
        _ ≤ (2 * N) ^ 2 := hM0_le
    have hlog_M : M₀.primeFactors.card ≤ Nat.log 2 ((2 * N) ^ 2) := Nat.le_log_of_pow_le Nat.one_lt_two h2pow
    have hlog_sq : Nat.log 2 ((2 * N) ^ 2) ≤ 2 * (Nat.log 2 (2 * N) + 1) := by
      have hp : (2 * N) ^ 2 < 2 ^ (2 * (Nat.log 2 (2 * N) + 1)) := by
        have h1 : 2 * N < 2 ^ (Nat.log 2 (2 * N) + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
        calc (2 * N) ^ 2 < (2 ^ (Nat.log 2 (2 * N) + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
          _ = 2 ^ (2 * (Nat.log 2 (2 * N) + 1)) := by rw [← pow_mul, mul_comm]
      have hlt := Nat.log_lt_of_lt_pow (by positivity) hp
      omega
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hlog_M.trans hlog_sq)
  refine hsum1.trans ((Finset.sum_le_sum hpt_q).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc_r : (Mf.card : ℝ) ≤ 2 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) := by exact_mod_cast hMf_card
  have hq_nn : 0 ≤ 2 * (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) / (P_two N : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (by linarith only [Real.log_nonneg h2N1])) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right hc_r hq_nn).trans_eq (by ring)

private lemma stage2_major_G2w_cop_sum (inps : ChenGrhInputs.{0, 0})
    (N M₀ : ℕ) (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) (hN100 : 100 ≤ N) (hP5 : 5 ≤ P_two N)
    (hmn_ge1 : 1 ≤ modelNorm5 (P_two N - 1)) :
    ∑ m ∈ (S_m N).filter (Nat.Coprime · M₀),
      (24 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) + 2) *
        ((2 + 2 * 0) * (2 * inps.grh_C * Real.sqrt (2 * (N : ℝ) / (m : ℝ)) *
            (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) +
          Real.sqrt (2 * (N : ℝ) / (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ))) ≤
      1976 * (modelNorm5 (P_two N - 1)) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 *
        ((2 * (N : ℝ)) / Real.sqrt ((P_two N - 1 : ℕ) : ℝ)) := by
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hlog2_le : ((Nat.log 2 (2 * N) : ℝ) + 1) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
    have := nat_log2_le_real_log (2 * N) (by omega)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
    linarith only [this]
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith only [hlog2N_nn]
  have hsq_pos : 0 ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_nonneg _
  let C_m : ℝ := (24 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) + 2) *
    (36 * inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2 + 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
    Real.sqrt (2 * (N : ℝ))
  have hC_m_pos : 0 ≤ C_m := by
    exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hlog1_ge1])) zero_le_two)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) inps.grh_C_pos.le) (sq_nonneg _)) (mul_nonneg zero_le_two (sq_nonneg _)))) hsq_pos
  have hpt_cop : ∀ m ∈ (S_m N).filter (Nat.Coprime · M₀),
      (24 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) + 2) *
        ((2 + 2 * 0) * (2 * inps.grh_C * Real.sqrt (2 * (N : ℝ) / (m : ℝ)) *
            (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) +
          Real.sqrt (2 * (N : ℝ) / (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ))) ≤
        C_m * ((1 : ℝ) / Real.sqrt (m : ℝ)) := by
    intro m _
    have hsq_div : Real.sqrt (2 * (N : ℝ) / (m : ℝ)) = Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ) :=
      Real.sqrt_div (by positivity) (m : ℝ)
    rw [hsq_div]
    have h1 : (2 + 2 * (0 : ℝ)) * (2 * inps.grh_C * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) *
          (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) +
          (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ)) ≤
        (36 * inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2 + 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
      have h1a : (2 + 2 * (0 : ℝ)) * (2 * inps.grh_C * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) *
            (3 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2) =
          (36 * inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
            (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by ring
      have h2a : ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log (2 * (N : ℝ)) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
        have := mul_le_mul hlog2_le (by linarith only : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1) hlog2N_nn (by positivity)
        exact this.trans_eq (by ring)
      have h2b := mul_le_mul_of_nonneg_right h2a (div_nonneg hsq_pos (Real.sqrt_nonneg (m : ℝ)))
      linarith only [h1a, h2b]
    have hfac_nn : 0 ≤ 24 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) + 2 := add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (modelNorm5 (P_two N - 1)))) (by linarith only [hlog1_ge1])) zero_le_two
    have hm1 := mul_le_mul_of_nonneg_left h1 hfac_nn
    exact hm1.trans_eq (by dsimp [C_m]; ring)
  have hsub_K : (S_m N).filter (Nat.Coprime · M₀) ⊆ Finset.Icc 1 (2 * N / (P_two N - 1)) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum_inv_sq : ∑ m ∈ (S_m N).filter (Nat.Coprime · M₀), (1 : ℝ) / Real.sqrt (m : ℝ) ≤
      2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_K (fun _ _ _ => by positivity)).trans
      (sum_inv_sqrt_Icc_le (2 * N / (P_two N - 1)))
  have hsqrt_divP : Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ) ≤
      Real.sqrt (2 * (N : ℝ)) / Real.sqrt ((P_two N - 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < P_two N - 1))]
    exact_mod_cast Nat.div_mul_le_self (2 * N) (P_two N - 1)
  have hsum_Cm : ∑ m ∈ (S_m N).filter (Nat.Coprime · M₀), C_m * ((1 : ℝ) / Real.sqrt (m : ℝ)) ≤
      C_m * (2 * Real.sqrt (2 * (N : ℝ)) / Real.sqrt ((P_two N - 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    have hdiv2 : 2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ) ≤
        2 * Real.sqrt (2 * (N : ℝ)) / Real.sqrt ((P_two N - 1 : ℕ) : ℝ) := by
      calc 2 * Real.sqrt ((2 * N / (P_two N - 1) : ℕ) : ℝ)
          ≤ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt ((P_two N - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_divP zero_le_two
        _ = 2 * Real.sqrt (2 * (N : ℝ)) / Real.sqrt ((P_two N - 1 : ℕ) : ℝ) := by ring
    exact mul_le_mul_of_nonneg_left (hsum_inv_sq.trans hdiv2) hC_m_pos
  have hC_m_le : C_m ≤ 988 * (modelNorm5 (P_two N - 1)) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 *
      Real.sqrt (2 * (N : ℝ)) := by
    have h1 : 24 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) + 2 ≤
        26 * (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
      have : 1 ≤ (modelNorm5 (P_two N - 1)) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hmn_ge1) hlog1_ge1
      linarith only [this]
    have h2 : 36 * inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2 + 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
        38 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      calc 36 * inps.grh_C * (Real.log (2 * (N : ℝ)) + 1) ^ 2 + 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2
          = (36 * inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
        _ ≤ 38 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [inps.grh_C_pos]) (sq_nonneg _)
    have hm12 := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hm123 := mul_le_mul_of_nonneg_right hm12 hsq_pos
    exact hm123.trans_eq (by ring)
  have hsq_mul : Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ)) = 2 * (N : ℝ) := Real.mul_self_sqrt (by positivity)
  refine (Finset.sum_le_sum hpt_cop).trans (hsum_Cm.trans ?_)
  have h_mul := mul_le_mul_of_nonneg_right hC_m_le (div_nonneg (mul_nonneg zero_le_two hsq_pos) (Real.sqrt_nonneg ((P_two N - 1 : ℕ) : ℝ)))
  refine h_mul.trans_eq ?_
  calc 988 * (modelNorm5 (P_two N - 1)) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 *
        Real.sqrt (2 * (N : ℝ)) * (2 * Real.sqrt (2 * (N : ℝ)) / Real.sqrt ((P_two N - 1 : ℕ) : ℝ))
      = 1976 * (modelNorm5 (P_two N - 1)) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 *
          ((Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ))) / Real.sqrt ((P_two N - 1 : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hsq_mul]

private lemma log_two_mul_le_three_log {N M₀ : ℕ} (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (hM0_pos : 0 < M₀) (hM0_le : M₀ ≤ (2 * N) ^ 2) :
    Real.log (2 * (M₀ : ℝ) * (2 * (N : ℝ))) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith only [h2N1]
  have hM0_pos_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0_pos
  have hM0_r : (M₀ : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
    have : ((M₀ : ℕ) : ℝ) ≤ (((2 * N) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM0_le
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using this
  have hle : 2 * (M₀ : ℝ) * (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ 3 * 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM0_r zero_le_two) h2N_pos.le).trans_eq (by ring)
  have hl := Real.log_le_log (mul_pos (mul_pos zero_lt_two hM0_pos_r) h2N_pos) hle
  rw [Real.log_mul (pow_pos h2N_pos 3).ne' (by norm_num), Real.log_pow, Nat.cast_ofNat] at hl
  linarith only [hl, Real.log_two_lt_d9]

lemma stage2_major_G2w_ap_approx_at (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ (L_lo : ℕ), N_cut4 N ≤ L_lo → L_lo ≤ 2 * N → ∀ (M₀ u₀ : ℕ), 0 < M₀ → M₀ ≤ (2 * N) ^ 2 →
      Nat.Coprime u₀ M₀ →
      (∀ p : ℕ, p ≡ u₀ [MOD M₀] → Nat.Coprime p 6) →
      ∀ k ∈ Finset.Ioc (L_lo) (2 * N),
        |∑ p ∈ Finset.Ioc (L_lo) k,
            (if p ≡ u₀ [MOD M₀] then
              w_N N p * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p
            else 0) -
          ((k - L_lo : ℕ) : ℝ) / (M₀.totient : ℝ)| ≤
          2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) := by
  have hlog_rp := log_le_rpow_ev (20000 * (inps.grh_C + 2)) 4 (1 / 10000 : ℝ) (by norm_num)
  have hrp_big := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1000 : ℝ)
  filter_upwards [w_N_bounds_ev4 inps, N_cut4_bounds_ev, P_two_bounds_ev, hiI_bounds_ev, G2_w_main_approx_at inps,
      modelNorm5_tight_eventually, hlog_rp, hrp_big, eventually_ge_atTop 100] with
      N ⟨hw4_pt, hw4_tv, _⟩ ⟨hL4_P, hL4_10, _, _⟩ hP ⟨hLcut, hNcut2N, _⟩ hmain_at hmn5 hlog_r hrpN hN100
  intro L_lo hLlo_ge hLlo_2N M₀ u₀ hM0_pos hM0_le hu0_cop hp_cop6 k hk
  let X : ℝ := 2 * (N : ℝ)
  let L : ℝ := Real.log X + 1
  let mn : ℝ := modelNorm5 (P_two N - 1)
  have hmain := hmain_at L_lo hLlo_ge hLlo_2N
  have hLcut : 2 ≤ L_lo := (by decide : 2 ≤ 10).trans (hL4_10.trans hLlo_ge)
  have hw_pt : ∀ y ∈ Finset.Icc L_lo (2 * N),
      1 - 2 / 10 ^ 15 ≤ w_N N y ∧ w_N N y ≤ 1 + 2 / 10 ^ 15 ∧ w_N N y * rho_N N y = 1 := fun y hy =>
    hw4_pt y (Finset.mem_Icc.mpr ⟨hLlo_ge.trans (Finset.mem_Icc.mp hy).1, (Finset.mem_Icc.mp hy).2⟩)
  have hw_tv : ∀ (φ : ℕ → ℕ), Monotone φ → ∀ a b : ℕ, a ≤ b →
      (∀ j ∈ Finset.Icc a b, φ j ∈ Finset.Icc L_lo (2 * N)) →
      |w_N N (φ b)| + ∑ j ∈ Finset.Ico a b, |w_N N (φ (j + 1)) - w_N N (φ j)| ≤ 24 * mn * L :=
    fun φ hφ a b hab hmem =>
      hw4_tv φ hφ a b hab fun j hj =>
        Finset.mem_Icc.mpr ⟨hLlo_ge.trans (Finset.mem_Icc.mp (hmem j hj)).1, (Finset.mem_Icc.mp (hmem j hj)).2⟩
  have hki := Finset.mem_Ioc.mp hk
  have h2N1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hX_pos : 0 < X := by linarith only [h2N1]
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg h2N1
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith only [hlogX_nn]
  have hL_pos : 0 < L := by linarith only [hL_ge1]
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hP5 := hP.1
  have hexp1 := hP.2.2.2.2.2.2.1
  have hPm1_low : X ^ (16 / 1000 : ℝ) ≤ ((P_two N - 1 : ℕ) : ℝ) := hP.2.2.2.2.2.2.2.1
  have hPm1_pos : (0 : ℝ) < ((P_two N - 1 : ℕ) : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hPm1_low
  have hmn_pos : 0 < mn := modelNorm5_pos _
  have hmn_ge1 : 1 ≤ mn := modelNorm5_ge_one _
  have hlogP1 : 1 ≤ Real.log ((P_two N - 1 : ℕ) : ℝ) :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hexp1)
  have hM0_tot_ge1 : (1 : ℝ) ≤ (M₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM0_pos
  have hlog_M0_2N : Real.log (2 * (M₀ : ℝ) * X) ≤ 3 * L := log_two_mul_le_three_log h2N1 hM0_pos hM0_le
  change 20000 * (inps.grh_C + 2) * L ^ 4 ≤ X ^ (1 / 10000 : ℝ) at hlog_r
  let f0 : ℕ → ℝ := fun p => if p ≡ u₀ [MOD M₀] then w_N N p * 3 * mn else 0
  let g_sf : ℕ → ℝ := fun p => if p ≡ u₀ [MOD M₀] then w_N N p * 3 * mn * ind_lt 5 (P_two N) p else 0
  have hind_iff : ∀ p, ind_lt 5 (P_two N) p = if ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p then (1 : ℝ) else 0 := fun p => by
    unfold ind_lt primes5
    have hs : Finset.Ico 5 (P_two N) = Finset.Icc 5 (P_two N - 1) := by
      ext q; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hs]; split_ifs <;> first | rfl | contradiction
  let S_p := (Finset.Ioc L_lo k).filter (fun p => Nat.Coprime p 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p)
  have hsum_split : ∑ p ∈ Finset.Ioc L_lo k, g_sf p =
      (∑ p ∈ S_p.filter Squarefree, f0 p) + ∑ p ∈ S_p.filter (¬Squarefree ·), f0 p := by
    rw [Finset.sum_filter_add_sum_filter_not S_p Squarefree f0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [g_sf, f0]; rw [hind_iff]
    by_cases hu : p ≡ u₀ [MOD M₀]
    · by_cases hr : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p
      · rw [if_pos hu, if_pos hr, if_pos ⟨hp_cop6 p hu, hr⟩, if_pos hu, mul_one]
      · rw [if_pos hu, if_neg hr, mul_zero, if_neg (fun h => hr h.2)]
    · rw [if_neg hu]; split_ifs <;> simp [hu]
  have hnsq_bnd : |∑ p ∈ S_p.filter (¬Squarefree ·), f0 p| ≤
      6 * mn * (X / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt X) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ p ∈ S_p.filter (¬Squarefree ·), |f0 p| ≤ 6 * mn := fun p hp => by
      simp only [S_p, Finset.mem_filter, Finset.mem_Ioc] at hp
      have hw := hw_pt p (Finset.mem_Icc.mpr ⟨hp.1.1.1.le, hp.1.1.2.trans hki.2⟩)
      dsimp [f0]; split_ifs
      · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith only [hw.1]) (by norm_num)) hmn_pos.le)]
        exact mul_le_mul_of_nonneg_right (by linarith only [hw.2.1]) hmn_pos.le
      · rw [abs_zero]; positivity
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hsub : S_p.filter (¬Squarefree ·) =
        (Finset.Ioc L_lo k).filter (fun p => ¬Squarefree p ∧ Nat.Coprime p 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) := by
      ext p; simp only [S_p, Finset.mem_filter]; tauto
    rw [hsub]
    have hk_X : (k : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hki.2
    have hle1 : (k : ℝ) - (L_lo : ℝ) ≤ X := by linarith only [hk_X, Nat.cast_nonneg (α := ℝ) L_lo]
    have hnsq := (nonSquarefree_rough_card_le (P_two N) L_lo k hP5 hki.1.le).trans
      (add_le_add (div_le_div_of_nonneg_right hle1 hPm1_pos.le) (Real.sqrt_le_sqrt hk_X))
    exact mul_le_mul_of_nonneg_left hnsq (by positivity)
  have hsf_eq : ∑ p ∈ S_p.filter Squarefree, f0 p =
      3 * mn * ∑ m ∈ S_m N,
        ∑ j ∈ (Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m)).filter Nat.Prime,
          if m * j ≡ u₀ [MOD M₀] then w_N N (m * j) else 0 := by
    have hsub : S_p.filter Squarefree =
        (Finset.Ioc L_lo k).filter (fun p => Nat.Coprime p 6 ∧ Squarefree p ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p) := by
      ext p; simp only [S_p, Finset.mem_filter]; tauto
    rw [hsub, squarefree_rough_sum_eq_sigma hP5 (by omega : 2 ≤ L_lo) hki.2 f0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp [f0]; split_ifs <;> ring
  let main_ap : ℝ := (1 / (M₀.totient : ℝ)) * (3 * mn *
    ∑ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ))
  let cErr : ℕ → ℝ := fun m =>
    (24 * mn ^ 2 * L + 2) *
      ((2 + 2 * 0) * (2 * inps.grh_C * Real.sqrt (X / (m : ℝ)) * (3 * L) ^ 2) +
        Real.sqrt (X / (m : ℝ)) * ((Nat.log 2 (2 * N) : ℝ) + 1) * Real.log X)
  have hm_err : ∀ m ∈ S_m N,
      |(∑ j ∈ (Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m)).filter Nat.Prime,
          if m * j ≡ u₀ [MOD M₀] then w_N N (m * j) else 0) -
        (1 / (M₀.totient : ℝ)) *
          ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ)| ≤
        if Nat.Coprime m M₀ then cErr m else 2 * (X / (m : ℝ)) :=
    stage2_major_G2w_hm_err_at inps N L_lo M₀ u₀ k h2N1 hP5 hlogP1 hLlo_2N hki hM0_pos hu0_cop
      hM0_tot_ge1 hlog_M0_2N hmn_pos hmn_ge1 hw_pt hw_tv
  have hsf_main_diff : |∑ p ∈ S_p.filter Squarefree, f0 p - main_ap| ≤
      3 * mn * ∑ m ∈ S_m N, if Nat.Coprime m M₀ then cErr m else 2 * (X / (m : ℝ)) := by
    have hrew_main : main_ap = 3 * mn *
        ∑ m ∈ S_m N, (1 / (M₀.totient : ℝ)) *
          ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m), w_N N (m * j) / Real.log (j : ℝ) := by
      dsimp [main_ap]; rw [mul_left_comm (1 / (M₀.totient : ℝ)) (3 * mn), Finset.mul_sum]
    rw [hsf_eq, hrew_main, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm_err)) (by positivity)
  have hncop_sum : ∑ m ∈ (S_m N).filter (¬Nat.Coprime · M₀), 2 * (X / (m : ℝ)) ≤
      4 * X * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L / (P_two N : ℝ) :=
    stage2_major_G2w_ncop_sum N M₀ h2N1 hN100 hP5 hM0_pos hM0_le
  have hcop_sum : ∑ m ∈ (S_m N).filter (Nat.Coprime · M₀), cErr m ≤
      1976 * mn ^ 2 * (inps.grh_C + 2) * L ^ 3 * (X / Real.sqrt ((P_two N - 1 : ℕ) : ℝ)) :=
    stage2_major_G2w_cop_sum inps N M₀ h2N1 hN100 hP5 hmn_ge1
  have hmN_ub : mn ≤ X ^ (2 / 10000000 : ℝ) :=
    (modelNorm5_mono (by omega : P_two N - 1 ≤ z_chen N - 1)).trans hmn5.2.2.2
  have hlog2_le : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 2 * L :=
    (nat_log2_le_real_log (2 * N) (by omega)).trans_eq (by dsimp only [X, L]; rw [Nat.cast_mul, Nat.cast_ofNat]; ring)
  have hgap : (1000 : ℝ) ≤ X ^ (1 / 10000 : ℝ) :=
    hrpN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) N]) (by norm_num))
  have hmN_cube : mn ^ 3 ≤ X ^ (6 / 10000000 : ℝ) :=
    (pow_le_pow_left₀ hmn_pos.le hmN_ub 3).trans_eq <| by rw [← Real.rpow_mul_natCast hX_pos.le]; congr 1; norm_num
  have hdiv_Pm1 : X / ((P_two N - 1 : ℕ) : ℝ) ≤ X ^ (984 / 1000 : ℝ) :=
    (div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hX_pos _) hPm1_low).trans_eq <| by
      conv_lhs => lhs; rw [← Real.rpow_one X]
      rw [← Real.rpow_sub hX_pos]; norm_num
  have hterm_cop : 3 * mn * (1976 * mn ^ 2 * (inps.grh_C + 2) * L ^ 3 * (X / Real.sqrt ((P_two N - 1 : ℕ) : ℝ))) ≤
      (1 / 3 : ℝ) * X ^ (1 - 44 / 10000 : ℝ) := by
    have hc : 3 * 1976 * (inps.grh_C + 2) * L ^ 3 ≤ (1 / 3 : ℝ) * X ^ (1 / 10000 : ℝ) := by
      have h2 := mul_le_mul (by linarith only [inps.grh_C_pos] : 3 * 3 * 1976 * (inps.grh_C + 2) ≤ 20000 * (inps.grh_C + 2))
        (pow_le_pow_right₀ hL_ge1 (by decide : 3 ≤ 4)) (by positivity) (by positivity)
      linarith only [h2, hlog_r]
    have hsqrt_Pm1 : X / Real.sqrt ((P_two N - 1 : ℕ) : ℝ) ≤ X ^ (1 - 8 / 1000 : ℝ) := by
      have hlow : X ^ (8 / 1000 : ℝ) ≤ Real.sqrt ((P_two N - 1 : ℕ) : ℝ) := by
        have heq : X ^ (8 / 1000 : ℝ) = Real.sqrt (X ^ (16 / 1000 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX_pos.le]; congr 1; norm_num
        rw [heq]; exact Real.sqrt_le_sqrt hPm1_low
      refine (div_le_div_of_nonneg_left hX_pos.le (Real.rpow_pos_of_pos hX_pos _) hlow).trans_eq ?_
      conv_lhs => lhs; rw [← Real.rpow_one X]
      rw [← Real.rpow_sub hX_pos]
    calc _ = (3 * 1976 * (inps.grh_C + 2) * L ^ 3) * (mn ^ 3 * (X / Real.sqrt ((P_two N - 1 : ℕ) : ℝ))) := by ring
      _ ≤ ((1 / 3 : ℝ) * X ^ (1 / 10000 : ℝ)) * (X ^ (6 / 10000000 : ℝ) * X ^ (1 - 8 / 1000 : ℝ)) := by gcongr
      _ = (1 / 3 : ℝ) * X ^ (1 / 10000 + (6 / 10000000 + (1 - 8 / 1000)) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      _ ≤ (1 / 3 : ℝ) * X ^ (1 - 44 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have hterm_ncop : 3 * mn * (4 * X * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L / (P_two N : ℝ)) ≤
      (1 / 3 : ℝ) * X ^ (1 - 44 / 10000 : ℝ) := by
    have hdiv : X / (P_two N : ℝ) ≤ X ^ (984 / 1000 : ℝ) :=
      (div_le_div_of_nonneg_left hX_pos.le hPm1_pos (by exact_mod_cast Nat.sub_le (P_two N) 1)).trans hdiv_Pm1
    have hlogs : 12 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L ≤ (1 / 3 : ℝ) * X ^ (1 / 10000 : ℝ) := by
      have h2 := mul_le_mul (by linarith only [inps.grh_C_pos] : (72 : ℝ) ≤ 20000 * (inps.grh_C + 2))
        (pow_le_pow_right₀ hL_ge1 (by decide : 2 ≤ 4)) (sq_nonneg _) (by positivity)
      have hm1 : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L ≤ 2 * L ^ 2 :=
        (mul_le_mul_of_nonneg_right hlog2_le hL_pos.le).trans_eq (by ring)
      linarith only [hm1, h2, hlog_r]
    calc _ = (12 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * L) * (mn * (X / (P_two N : ℝ))) := by ring
      _ ≤ ((1 / 3 : ℝ) * X ^ (1 / 10000 : ℝ)) * (X ^ (2 / 10000000 : ℝ) * X ^ (984 / 1000 : ℝ)) := by gcongr
      _ = (1 / 3 : ℝ) * X ^ (1 / 10000 + (2 / 10000000 + 984 / 1000) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      _ ≤ (1 / 3 : ℝ) * X ^ (1 - 44 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have hterm_nsq : 6 * mn * (X / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt X) ≤ (1 / 3 : ℝ) * X ^ (1 - 44 / 10000 : ℝ) := by
    have hsq : Real.sqrt X ≤ X ^ (984 / 1000 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h12 : (12 : ℝ) ≤ (1 / 3 : ℝ) * X ^ (1 / 10000 : ℝ) := by linarith only [hgap]
    calc _ ≤ 12 * (mn * X ^ (984 / 1000 : ℝ)) :=
          (mul_le_mul_of_nonneg_left (add_le_add hdiv_Pm1 hsq) (by positivity : 0 ≤ 6 * mn)).trans_eq (by ring)
      _ ≤ ((1 / 3 : ℝ) * X ^ (1 / 10000 : ℝ)) * (X ^ (2 / 10000000 : ℝ) * X ^ (984 / 1000 : ℝ)) := by gcongr
      _ = (1 / 3 : ℝ) * X ^ (1 / 10000 + (2 / 10000000 + 984 / 1000) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      _ ≤ (1 / 3 : ℝ) * X ^ (1 - 44 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have hmain_k : |main_ap - ((k - L_lo : ℕ) : ℝ) / (M₀.totient : ℝ)| ≤ X ^ (1 - 44 / 10000 : ℝ) := by
    have heq : main_ap - ((k - L_lo : ℕ) : ℝ) / (M₀.totient : ℝ) =
        (1 / (M₀.totient : ℝ)) * (3 * mn *
          (∑ m ∈ S_m N, ∑ j ∈ Finset.Ioc (max (L_lo / m) (L_m N m)) (k / m),
            w_N N (m * j) / Real.log (j : ℝ)) - ((k - L_lo : ℕ) : ℝ)) := by dsimp [main_ap]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have hinv : 1 / (M₀.totient : ℝ) ≤ 1 := (one_div_le_one_div_of_le zero_lt_one hM0_tot_ge1).trans_eq one_div_one
    exact (mul_le_mul hinv (hmain k hk) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hsf_split : (∑ m ∈ S_m N, if Nat.Coprime m M₀ then cErr m else 2 * (X / (m : ℝ))) =
      (∑ m ∈ (S_m N).filter (Nat.Coprime · M₀), cErr m) +
        ∑ m ∈ (S_m N).filter (¬Nat.Coprime · M₀), 2 * (X / (m : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S_m N) (Nat.Coprime · M₀)]
    exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ hm => if_pos (Finset.mem_filter.mp hm).2)
      (Finset.sum_congr rfl fun _ hm => if_neg (Finset.mem_filter.mp hm).2)
  have hsf_main_bnd : |∑ p ∈ S_p.filter Squarefree, f0 p - main_ap| ≤ (2 / 3 : ℝ) * X ^ (1 - 44 / 10000 : ℝ) := by
    refine hsf_main_diff.trans ?_
    rw [hsf_split, mul_add]
    have hmn_nn : 0 ≤ 3 * mn := by positivity
    linarith only [mul_le_mul_of_nonneg_left hcop_sum hmn_nn, mul_le_mul_of_nonneg_left hncop_sum hmn_nn, hterm_cop, hterm_ncop]
  change |∑ p ∈ Finset.Ioc L_lo k, g_sf p - ((k - L_lo : ℕ) : ℝ) / (M₀.totient : ℝ)| ≤ 2 * X ^ (1 - 44 / 10000 : ℝ)
  have htot : ∑ p ∈ Finset.Ioc L_lo k, g_sf p - ((k - L_lo : ℕ) : ℝ) / (M₀.totient : ℝ) =
      (∑ p ∈ S_p.filter Squarefree, f0 p - main_ap) +
      (main_ap - ((k - L_lo : ℕ) : ℝ) / (M₀.totient : ℝ)) +
      ∑ p ∈ S_p.filter (¬Squarefree ·), f0 p := by rw [hsum_split]; ring
  rw [htot]
  have h1 := abs_add_le
    ((∑ p ∈ S_p.filter Squarefree, f0 p - main_ap) + (main_ap - ((k - L_lo : ℕ) : ℝ) / (M₀.totient : ℝ)))
    (∑ p ∈ S_p.filter (¬Squarefree ·), f0 p)
  have h2 := abs_add_le
    (∑ p ∈ S_p.filter Squarefree, f0 p - main_ap)
    (main_ap - ((k - L_lo : ℕ) : ℝ) / (M₀.totient : ℝ))
  linarith only [h1, h2, hsf_main_bnd, hmain_k, hnsq_bnd, hterm_nsq]


lemma stage2_major_G2w_ap_approx (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ (M₀ u₀ : ℕ), 0 < M₀ → M₀ ≤ (2 * N) ^ 2 →
      Nat.Coprime u₀ M₀ →
      (∀ p : ℕ, p ≡ u₀ [MOD M₀] → Nat.Coprime p 6) →
      ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
        |∑ p ∈ Finset.Ioc (N_cut N) k,
            (if p ≡ u₀ [MOD M₀] then
              w_N N p * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p
            else 0) -
          ((k - N_cut N : ℕ) : ℝ) / (M₀.totient : ℝ)| ≤
          2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) := by
  filter_upwards [stage2_major_G2w_ap_approx_at inps, hiI_bounds_ev] with N h ⟨_, hNcut2N, _⟩
  exact h (N_cut N) (Nat.div_le_self _ _) hNcut2N

private lemma stage2_G2_major_bound (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ (c : ℕ), c ∈ R18 →
      ∀ (w_b : ℕ → ℝ) (C_b : ℝ), 0 < C_b → (∀ d ∈ B_set N, |w_b d| ≤ C_b) →
        ∀ θ : ℝ, ChenBridge.IsMajorArc N θ →
          ‖realFourier (hiI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ‖ ≤
            C_b * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  have hlog_rp := log_le_rpow_ev (40000 * (inps.grh_C + 2)) 4 (1 / 10000 : ℝ) (by norm_num)
  have hrp_big := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1000 : ℝ)
  filter_upwards [stage2_major_G2w_ap_approx inps, P_two_bounds_ev, hiI_bounds_ev, Db_bounds_ev,
      hlog_rp, hrp_big, eventually_ge_atTop 100] with
      N hG2w_ap hP ⟨hLcut, hNcut2N, _⟩ ⟨hDb_pos, hDb_ub⟩ hlog_r hrpN hN100
  intro c hcR18 w_b C_b hCb hw_b θ ⟨q₀, a, hq0_pos, hq0_ub, _hacop, hdist⟩
  let X : ℝ := 2 * (N : ℝ)
  let L : ℝ := Real.log X + 1
  let β : ℝ := θ - (a : ℝ) / (q₀ : ℝ)
  let K : ℝ := 1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)
  let E1 : ℝ := 18 * inps.grh_C * Real.sqrt X * L ^ 2
  let E2 : ℝ := ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * (Nat.sqrt (2 * N) : ℝ) * Real.log X
  let E3 : ℝ := 2 * X ^ (1 - 44 / 10000 : ℝ)
  let E : ℝ := E1 + E2 + E3
  let Δ : ℕ → ℂ := fun p =>
    (((if Nat.Prime p then Real.log (p : ℝ) else 0) - w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ)
  have h2N1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hX_pos : 0 < X := by linarith only [h2N1]
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hP5 := hP.1
  have hQ := hP.2.2.2.1
  have hPNcut := hP.2.2.2.2.2.1
  have hlog2N_nn : 0 ≤ Real.log X := Real.log_nonneg h2N1
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith only [hlog2N_nn]
  have hL_pos : 0 < L := by linarith only [hL_ge1]
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hE1_nn : 0 ≤ E1 := by dsimp only [E1]; positivity
  have hE2_nn : 0 ≤ E2 := by dsimp only [E2]; positivity
  have hE3_nn : 0 ≤ E3 := by dsimp only [E3]; positivity
  have hE_nn : 0 ≤ E := by dsimp only [E]; linarith only [hE1_nn, hE2_nn, hE3_nn]
  change 40000 * (inps.grh_C + 2) * L ^ 4 ≤ X ^ (1 / 10000 : ℝ) at hlog_r
  change (D_b N : ℝ) ≤ X ^ (19 / 10000 : ℝ) at hDb_ub
  have hgap : (1000 : ℝ) ≤ X ^ (1 / 10000 : ℝ) :=
    hrpN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) N]) (by norm_num))
  have hc_cop6 : Nat.Coprime c 6 := by
    simp only [R18, Finset.mem_insert, Finset.mem_singleton] at hcR18
    rcases hcR18 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hp_cop6 : ∀ p, p ≡ c [MOD 18] → Nat.Coprime p 6 := fun p hp =>
    modEq_coprime (hp.of_dvd (by decide : 6 ∣ 18)) hc_cop6
  let G2U_pr : ℕ → ℝ := fun p =>
    if p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p then Real.log (p : ℝ) * B_fn N w_b (p + 2) else 0
  let G2U_pp : ℕ → ℝ := fun p =>
    if p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime p then ArithmeticFunction.vonMangoldt p * B_fn N w_b (p + 2) else 0
  have hsplit_fn : (fun p => G₂_U N c w_b p - G₂_w N c w_b p) =
      fun p => G2U_pp p + (G2U_pr p - G₂_w N c w_b p) := by
    ext p; dsimp [G₂_U, G2U_pr, G2U_pp]
    by_cases hp : p ∈ hiI N ∧ p ≡ c [MOD 18]
    · by_cases hpr : Nat.Prime p
      · rw [if_pos hp, if_neg (fun h => h.2.2 hpr), if_pos ⟨hp.1, hp.2, hpr⟩,
          ArithmeticFunction.vonMangoldt_apply_prime hpr]; ring
      · rw [if_pos hp, if_pos ⟨hp.1, hp.2, hpr⟩, if_neg (fun h => hpr h.2.2)]; ring
    · rw [if_neg hp, if_neg (fun h => hp ⟨h.1, h.2.1⟩), if_neg (fun h => hp ⟨h.1, h.2.1⟩)]; ring
  have hpp_bnd : ‖realFourier (hiI N) G2U_pp θ‖ ≤ C_b * (D_b N : ℝ) * E2 := by
    have heq : realFourier (hiI N) G2U_pp θ =
        ∑ p ∈ Finset.Ioc 0 (2 * N),
          if ¬Nat.Prime p then
            ((ArithmeticFunction.vonMangoldt p *
              (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0 := by
      rw [realFourier]
      refine (Finset.sum_congr rfl fun p hp => by
        dsimp [G2U_pp]; by_cases hnp : ¬Nat.Prime p <;> by_cases h18 : p ≡ c [MOD 18] <;>
          simp [hnp, hp, h18]).trans
        (Finset.sum_subset (Finset.Ioc_subset_Ioc_left (Nat.zero_le _)) fun p _ hpni => by
          by_cases hnp : ¬Nat.Prime p
          · rw [if_pos hnp, if_neg (fun h => hpni h.1)]; simp
          · rw [if_neg hnp])
    rw [heq]
    have h2 := prime_power_Bfn_norm_le (2 * N) (by omega) θ
      (fun p => if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N w_b (p + 2) else 0)
      (C_b * (D_b N : ℝ)) (by positivity) (fun p _ => by
        split_ifs
        · exact abs_B_fn_le N w_b C_b hCb.le hw_b (p + 2)
        · rw [abs_zero]; positivity)
    exact (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h2 : ‖_‖ ≤ _).trans_eq (by dsimp only [E2, X]; ring)
  have hθ_eq : θ = (a : ℝ) / (q₀ : ℝ) + β := by dsimp [β]; ring
  have hdiff_B : realFourier (hiI N) (fun p => G2U_pr p - G₂_w N c w_b p) θ =
      ∑ d_b ∈ B_set N, (w_b d_b : ℂ) *
        ∑ p ∈ hiI N, if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then Δ p * Ex (θ * (p : ℝ)) else 0 := by
    rw [realFourier]
    have hpt : ∀ p ∈ hiI N,
        ((G2U_pr p - G₂_w N c w_b p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) =
          ∑ d_b ∈ B_set N, (w_b d_b : ℂ) *
            if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then Δ p * Ex (θ * (p : ℝ)) else 0 := by
      intro p hp; dsimp [G2U_pr, G₂_w, B_fn, Δ]
      by_cases h18 : p ≡ c [MOD 18]
      · have heq_w : (∑ d ∈ B_set N, if d ∣ p + 2 then w_b d else 0) * (w_N N p * 3 * cramer5 (P_two N - 1) p) =
            ∑ d ∈ B_set N, w_b d * (if d ∣ p + 2 then w_N N p * 3 * cramer5 (P_two N - 1) p else 0) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
        have heq_u : (if p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p then
              Real.log (p : ℝ) * ∑ d ∈ B_set N, if d ∣ p + 2 then w_b d else 0 else 0) =
            ∑ d ∈ B_set N, w_b d * (if d ∣ p + 2 then (if Nat.Prime p then Real.log (p : ℝ) else 0) else 0) := by
          by_cases hpr : Nat.Prime p
          · rw [if_pos ⟨hp, h18, hpr⟩, if_pos hpr, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          · rw [if_neg (fun h => hpr h.2.2), if_neg hpr]
            exact (Finset.sum_eq_zero fun _ _ => by split_ifs <;> ring).symm
        have hp18 : p ∈ hiI N ∧ p ≡ c [MOD 18] := ⟨hp, h18⟩
        rw [heq_u]
        simp only [hp18, and_self, ↓reduceIte, heq_w, ← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d_b _ => ?_
        by_cases hd : d_b ∣ p + 2
        · simp only [hd, and_self, ↓reduceIte]; push_cast; ring
        · simp only [hd, and_false, ↓reduceIte, mul_zero, sub_zero, Complex.ofReal_zero, zero_mul]
      · rw [if_neg (fun h => h18 h.2.1), if_neg (fun h => h18 h.2), sub_zero, Complex.ofReal_zero, zero_mul]
        exact (Finset.sum_eq_zero fun _ _ => by rw [if_neg (fun h => h18 h.1), mul_zero]).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  have hQ_ub : ∀ m : ℕ, (m : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 → (m : ℝ) ≤ 2 * X ^ (17 / 10000 : ℝ) := fun m hm => by
    have h2 : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ X ^ (17 / 10000 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
    have h3 : (1 : ℝ) ≤ X ^ (17 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    linarith only [hm, h2, h3]
  have hQ_arc_ub : (ChenBridge.Q_arc N : ℝ) ≤ 2 * X ^ (17 / 10000 : ℝ) :=
    hQ_ub _ (by rw [ChenBridge.Q_arc]; exact Nat.ceil_lt_add_one (by positivity))
  have hQ_wid_ub : (ChenBridge.Q_width N : ℝ) ≤ 2 * X ^ (17 / 10000 : ℝ) :=
    hQ_ub _ (by rw [ChenBridge.Q_width]; exact Nat.ceil_lt_add_one (by positivity))
  have hq0_le_arc : (q₀ : ℝ) ≤ 2 * X ^ (17 / 10000 : ℝ) :=
    (by exact_mod_cast hq0_ub : (q₀ : ℝ) ≤ ChenBridge.Q_arc N).trans hQ_arc_ub
  have hdb_sum_bnd : ‖realFourier (hiI N) (fun p => G2U_pr p - G₂_w N c w_b p) θ‖ ≤
      C_b * (D_b N : ℝ) * (q₀ : ℝ) * K * E := by
    rw [hdiff_B]
    refine (norm_sum_le _ _).trans ?_
    have hpt_db : ∀ d_b ∈ B_set N,
        ‖(w_b d_b : ℂ) * ∑ p ∈ hiI N, if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then Δ p * Ex (θ * (p : ℝ)) else 0‖ ≤
          C_b * ((q₀ : ℝ) * K * E) := by
      intro d_b hdb
      have hdb_mem := Finset.mem_filter.mp hdb
      have hdb_pos : 0 < d_b := (Finset.mem_Icc.mp hdb_mem.1).1
      have hdb_le : d_b ≤ D_b N := (Finset.mem_Icc.mp hdb_mem.1).2
      have hsplit_r : (∑ p ∈ hiI N, if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then Δ p * Ex (θ * (p : ℝ)) else 0) =
          ∑ r ∈ Finset.range q₀, Ex (((a : ℝ) * (r : ℝ)) / (q₀ : ℝ)) *
            ∑ p ∈ Finset.Ioc (N_cut N) (2 * N),
              (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r [MOD q₀] then Δ p else 0) * Ex (β * (p : ℝ)) := by
        rw [hiI]
        have hfib : ∀ p ∈ Finset.Ioc (N_cut N) (2 * N),
            (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then Δ p * Ex (θ * (p : ℝ)) else 0) =
            ∑ r ∈ Finset.range q₀,
              if p ≡ r [MOD q₀] then
                Ex (((a : ℝ) * (r : ℝ)) / (q₀ : ℝ)) *
                  ((if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r [MOD q₀] then Δ p else 0) * Ex (β * (p : ℝ)))
              else 0 := fun p _ => by
          rw [Finset.sum_eq_single (p % q₀)]
          · have hpr : p ≡ p % q₀ [MOD q₀] := (Nat.mod_modEq p q₀).symm
            rw [if_pos hpr]
            by_cases hc_db : p ≡ c [MOD 18] ∧ d_b ∣ p + 2
            · rw [if_pos hc_db, if_pos ⟨hc_db.1, hc_db.2, hpr⟩]
              have hEx_θ : Ex (θ * (p : ℝ)) = Ex (((a : ℝ) * ((p % q₀ : ℕ) : ℝ)) / (q₀ : ℝ)) * Ex (β * (p : ℝ)) := by
                have hadd : θ * (p : ℝ) = ((a : ℝ) / (q₀ : ℝ)) * (p : ℝ) + β * (p : ℝ) := by rw [hθ_eq]; ring
                rw [hadd, Ex_add, Ex_phase_modEq a q₀ p (p % q₀) hq0_pos hpr]
              rw [hEx_θ]; ring
            · rw [if_neg hc_db, if_neg (fun h => hc_db ⟨h.1, h.2.1⟩), zero_mul, mul_zero]
          · intro r hr hne
            rw [if_neg]; intro hpr
            exact hne ((Nat.mod_eq_of_lt (Finset.mem_range.mp hr)).symm.trans hpr.symm)
          · exact fun hnot => absurd (Finset.mem_range.mpr (Nat.mod_lt p hq0_pos)) hnot
        rw [Finset.sum_congr rfl hfib, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by
            by_cases hpr : p ≡ r [MOD q₀]
            · rw [if_pos hpr]
            · rw [if_neg hpr, if_neg (fun h => hpr h.2.2), zero_mul, mul_zero]
      have hwb_d : ‖(w_b d_b : ℂ)‖ ≤ C_b := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hw_b d_b hdb
      have hsum_r_bnd : ‖∑ p ∈ hiI N, if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 then Δ p * Ex (θ * (p : ℝ)) else 0‖ ≤
          (q₀ : ℝ) * K * E := by
        rw [hsplit_r]
        refine (norm_sum_le _ _).trans ?_
        have hpt_r : ∀ r ∈ Finset.range q₀,
            ‖Ex (((a : ℝ) * (r : ℝ)) / (q₀ : ℝ)) *
              ∑ p ∈ Finset.Ioc (N_cut N) (2 * N),
                (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r [MOD q₀] then Δ p else 0) * Ex (β * (p : ℝ))‖ ≤ K * E := by
          intro r _
          rw [norm_mul, norm_Ex, one_mul]
          let M₀ := Nat.lcm (Nat.lcm 18 d_b) q₀
          have hM0_pos : 0 < M₀ := Nat.lcm_pos (Nat.lcm_pos (by norm_num) hdb_pos) hq0_pos
          have h18_dvd : 18 ∣ M₀ := (Nat.dvd_lcm_left 18 d_b).trans (Nat.dvd_lcm_left _ q₀)
          have hdb_dvd : d_b ∣ M₀ := (Nat.dvd_lcm_right 18 d_b).trans (Nat.dvd_lcm_left _ q₀)
          have hq0_dvd : q₀ ∣ M₀ := Nat.dvd_lcm_right _ q₀
          let P_cong : ℕ → Prop := fun u => u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r [MOD q₀]
          let S_cong := (Finset.range M₀).filter P_cong
          by_cases hne : S_cong.Nonempty
          · obtain ⟨u₀, hu₀⟩ := hne
            have hu0_P : P_cong u₀ := (Finset.mem_filter.mp hu₀).2
            have hP_iff : ∀ p : ℕ, P_cong p ↔ p ≡ u₀ [MOD M₀] := fun p => by
              constructor
              · intro hp
                have e1 : p ≡ u₀ [MOD 18] := hp.1.trans hu0_P.1.symm
                have e2 : p ≡ u₀ [MOD d_b] := by
                  have hd : (d_b : ℤ) ∣ ((p : ℤ) + 2) - ((u₀ : ℤ) + 2) :=
                    dvd_sub (Int.natCast_dvd_natCast.mpr hp.2.1) (Int.natCast_dvd_natCast.mpr hu0_P.2.1)
                  rw [show ((p : ℤ) + 2) - ((u₀ : ℤ) + 2) = (p : ℤ) - (u₀ : ℤ) by ring] at hd
                  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd).symm
                have e3 : p ≡ u₀ [MOD q₀] := hp.2.2.trans hu0_P.2.2.symm
                rw [Nat.modEq_iff_dvd, Int.natCast_dvd] at e1 e2 e3 ⊢
                exact Nat.lcm_dvd (Nat.lcm_dvd e1 e2) e3
              · intro hp
                exact ⟨(hp.of_dvd h18_dvd).trans hu0_P.1,
                  Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans (Nat.ModEq.add_right 2 (hp.of_dvd hdb_dvd))
                    (Nat.dvd_iff_mod_eq_zero.mp hu0_P.2.1)),
                  (hp.of_dvd hq0_dvd).trans hu0_P.2.2⟩
            by_cases hu0_cop : Nat.Coprime u₀ M₀
            · have hp_cop6_u0 : ∀ p, p ≡ u₀ [MOD M₀] → Nat.Coprime p 6 := fun p hp =>
                hp_cop6 p ((hP_iff p).mpr hp).1
              have hM0_le : M₀ ≤ (2 * N) ^ 2 := by
                have hm_le : M₀ ≤ 18 * d_b * q₀ :=
                  (Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos (by decide) hdb_pos) hq0_pos) (Nat.lcm_dvd_mul _ _)).trans
                    (Nat.mul_le_mul_right q₀ (Nat.le_of_dvd (Nat.mul_pos (by decide) hdb_pos) (Nat.lcm_dvd_mul 18 d_b)))
                have hm_r : (M₀ : ℝ) ≤ X ^ 2 := by
                  have h18_le : (36 : ℝ) ≤ X ^ (1 / 10000 : ℝ) := by linarith only [hgap]
                  have hm1 : (M₀ : ℝ) ≤ 18 * (D_b N : ℝ) * (q₀ : ℝ) := by
                    exact_mod_cast hm_le.trans (Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_left 18 hdb_le))
                  calc (M₀ : ℝ) ≤ 18 * X ^ (19 / 10000 : ℝ) * (2 * X ^ (17 / 10000 : ℝ)) :=
                        hm1.trans (by gcongr)
                    _ = 36 * (X ^ (19 / 10000 : ℝ) * X ^ (17 / 10000 : ℝ)) := by ring
                    _ ≤ X ^ (1 / 10000 : ℝ) * (X ^ (19 / 10000 : ℝ) * X ^ (17 / 10000 : ℝ)) :=
                        mul_le_mul_of_nonneg_right h18_le (by positivity)
                    _ = X ^ (1 / 10000 + (19 / 10000 + 17 / 10000) : ℝ) := by
                        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
                    _ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
                    _ = X ^ 2 := Real.rpow_natCast _ 2
                exact_mod_cast (hm_r.trans_eq (by dsimp only [X]; push_cast; ring) :
                  ((M₀ : ℕ) : ℝ) ≤ (((2 * N) ^ 2 : ℕ) : ℝ))
              have hlog_M0 : Real.log (2 * (M₀ : ℝ) * X) ≤ 3 * L := log_two_mul_le_three_log h2N1 hM0_pos hM0_le
              let a_M : ℕ → ℂ := fun p => if p ≡ u₀ [MOD M₀] ∧ Nat.Prime p then (Real.log (p : ℝ) : ℂ) else 0
              let b_M : ℕ → ℂ := fun p =>
                if p ≡ u₀ [MOD M₀] then ((w_N N p * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p : ℝ) : ℂ) else 0
              have heq_ab : (∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (if P_cong p then Δ p else 0) * Ex (β * (p : ℝ))) =
                  ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (a_M p - b_M p) * Ex (β * (p : ℝ)) := by
                refine Finset.sum_congr rfl fun p _ => congrArg (· * Ex (β * (p : ℝ))) ?_
                simp only [hP_iff p]; dsimp [a_M, b_M, Δ]
                by_cases hp : p ≡ u₀ [MOD M₀] <;> by_cases hpr : Nat.Prime p <;>
                  simp [hp, hpr, cramer5_Ptwo_eq_ind_lt] <;> (try push_cast; try ring)
              rw [heq_ab]
              have hab_k : ∀ k ∈ Finset.Ioc (N_cut N) (2 * N), ‖∑ p ∈ Finset.Ioc (N_cut N) k, (a_M p - b_M p)‖ ≤ E := by
                intro k hk
                have hki := Finset.mem_Ioc.mp hk
                let mainK : ℂ := (((((k - N_cut N : ℕ) : ℝ) / (M₀.totient : ℝ)) : ℝ) : ℂ)
                have hsplit_k : ∑ p ∈ Finset.Ioc (N_cut N) k, (a_M p - b_M p) =
                    ((∑ p ∈ Finset.Ioc (N_cut N) k, a_M p) - mainK) -
                      ((∑ p ∈ Finset.Ioc (N_cut N) k, b_M p) - mainK) := by rw [Finset.sum_sub_distrib]; ring
                have ha_k : ‖(∑ p ∈ Finset.Ioc (N_cut N) k, a_M p) - mainK‖ ≤ E1 + E2 := by
                  let Λ_u : ℕ → ℝ := fun p => if p ≡ u₀ [MOD M₀] then ArithmeticFunction.vonMangoldt p else 0
                  let pp_u : ℕ → ℝ := fun p => if p ≡ u₀ [MOD M₀] ∧ ¬Nat.Prime p then ArithmeticFunction.vonMangoldt p else 0
                  have ha_split : ∑ p ∈ Finset.Ioc (N_cut N) k, a_M p =
                      ((∑ p ∈ Finset.Ioc (N_cut N) k, Λ_u p : ℝ) : ℂ) -
                        ((∑ p ∈ Finset.Ioc (N_cut N) k, pp_u p : ℝ) : ℂ) := by
                    rw [← Complex.ofReal_sub, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    dsimp [a_M, Λ_u, pp_u]
                    by_cases hp : p ≡ u₀ [MOD M₀]
                    · by_cases hpr : Nat.Prime p
                      · rw [if_pos ⟨hp, hpr⟩, if_pos hp, if_neg (fun h => h.2 hpr), sub_zero,
                          ArithmeticFunction.vonMangoldt_apply_prime hpr]
                      · rw [if_neg (fun h => hpr h.2), if_pos hp, if_pos ⟨hp, hpr⟩, sub_self, Complex.ofReal_zero]
                    · rw [if_neg (fun h => hp h.1), if_neg hp, if_neg (fun h => hp h.1), sub_zero, Complex.ofReal_zero]
                  have hgrh_k := inps.grh_prog M₀ u₀ k hM0_pos hu0_cop (by omega)
                  have hgrh_L := inps.grh_prog M₀ u₀ (N_cut N) hM0_pos hu0_cop (by omega)
                  have hΛ_eq : (∑ p ∈ Finset.Ioc (N_cut N) k, Λ_u p) - ((k - N_cut N : ℕ) : ℝ) / (M₀.totient : ℝ) =
                      ((∑ p ∈ (Finset.range (k + 1)).filter (fun p => p.mod M₀ = u₀.mod M₀), ArithmeticFunction.vonMangoldt p -
                          (k : ℝ) / (M₀.totient : ℝ)) -
                        (∑ p ∈ (Finset.range (N_cut N + 1)).filter (fun p => p.mod M₀ = u₀.mod M₀), ArithmeticFunction.vonMangoldt p -
                          (N_cut N : ℝ) / (M₀.totient : ℝ))) := by
                    have hsdiff : Finset.Ioc (N_cut N) k = Finset.range (k + 1) \ Finset.range (N_cut N + 1) := by
                      ext p; simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]; omega
                    have hsum_f : ∀ m, ∑ p ∈ Finset.range (m + 1), Λ_u p =
                        ∑ p ∈ (Finset.range (m + 1)).filter (fun p => p.mod M₀ = u₀.mod M₀), ArithmeticFunction.vonMangoldt p :=
                      fun m => by rw [Finset.sum_filter]; rfl
                    rw [hsdiff, Finset.sum_sdiff_eq_sub (Finset.range_mono (by omega)), hsum_f k, hsum_f (N_cut N),
                      Nat.cast_sub hki.1.le]; ring
                  have hΛ_bnd : |(∑ p ∈ Finset.Ioc (N_cut N) k, Λ_u p) - ((k - N_cut N : ℕ) : ℝ) / (M₀.totient : ℝ)| ≤ E1 := by
                    rw [hΛ_eq]
                    have hM0_pos_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM0_pos
                    have hgrh_m : ∀ m, 0 < m → m ≤ 2 * N →
                        inps.grh_C * Real.sqrt (m : ℝ) * (Real.log (2 * (M₀ : ℝ) * (m : ℝ))) ^ 2 ≤
                          9 * inps.grh_C * Real.sqrt X * L ^ 2 := fun m hm_pos hm_le => by
                      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
                      have hm_r : (m : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hm_le
                      have hm_log : Real.log (2 * (M₀ : ℝ) * (m : ℝ)) ≤ 3 * L :=
                        (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hm_r (by positivity))).trans hlog_M0
                      have hm_lnn : 0 ≤ Real.log (2 * (M₀ : ℝ) * (m : ℝ)) :=
                        Real.log_nonneg (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) hM0_pos) hm_pos)
                      exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm_r) hgrh_nn)
                        (pow_le_pow_left₀ hm_lnn hm_log 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
                    exact (abs_sub _ _).trans (by
                      dsimp only [E1]
                      linarith only [hgrh_k, hgrh_L, hgrh_m k (by omega) hki.2, hgrh_m (N_cut N) (by omega) hNcut2N])
                  have hpp_u_bnd : |∑ p ∈ Finset.Ioc (N_cut N) k, pp_u p| ≤ E2 := by
                    have hnn : 0 ≤ ∑ p ∈ Finset.Ioc (N_cut N) k, pp_u p :=
                      Finset.sum_nonneg fun p _ => by
                        dsimp [pp_u]; split_ifs
                        · exact ArithmeticFunction.vonMangoldt_nonneg
                        · exact le_rfl
                    rw [abs_of_nonneg hnn]
                    have hle1 : ∑ p ∈ Finset.Ioc (N_cut N) k, pp_u p ≤
                        ∑ p ∈ Finset.Ioc 0 (2 * N), if ¬Nat.Prime p then ArithmeticFunction.vonMangoldt p * (1 : ℝ) else 0 := by
                      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc (Nat.zero_le _) hki.2)
                        fun _ _ _ => by positivity).trans (Finset.sum_le_sum fun p _ => ?_)
                      dsimp [pp_u]
                      by_cases h1 : p ≡ u₀ [MOD M₀] <;> by_cases h2 : Nat.Prime p <;>
                        simp [h1, h2, @ArithmeticFunction.vonMangoldt_nonneg p]
                    have hpp_c := prime_power_vonMangoldt_sum_le (2 * N) (by omega) (fun _ => (1 : ℝ)) 1 zero_le_one
                      (fun _ _ => by rw [abs_one])
                    have heq_c : (∑ p ∈ Finset.Ioc 0 (2 * N),
                          if ¬Nat.Prime p then ((ArithmeticFunction.vonMangoldt p * (1 : ℝ) : ℝ) : ℂ) else 0) =
                        ((∑ p ∈ Finset.Ioc 0 (2 * N),
                          if ¬Nat.Prime p then ArithmeticFunction.vonMangoldt p * (1 : ℝ) else 0 : ℝ) : ℂ) := by
                      push_cast; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
                    rw [heq_c, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [ArithmeticFunction.vonMangoldt_nonneg]),
                      one_mul] at hpp_c
                    exact hle1.trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpp_c)
                  rw [ha_split]
                  have heq_c : (((∑ p ∈ Finset.Ioc (N_cut N) k, Λ_u p : ℝ) : ℂ) -
                        ((∑ p ∈ Finset.Ioc (N_cut N) k, pp_u p : ℝ) : ℂ)) - mainK =
                      ((((∑ p ∈ Finset.Ioc (N_cut N) k, Λ_u p) - ((k - N_cut N : ℕ) : ℝ) / (M₀.totient : ℝ)) -
                        (∑ p ∈ Finset.Ioc (N_cut N) k, pp_u p) : ℝ) : ℂ) := by dsimp [mainK]; push_cast; ring
                  rw [heq_c, Complex.norm_real, Real.norm_eq_abs]
                  exact (abs_sub _ _).trans (add_le_add hΛ_bnd hpp_u_bnd)
                have hb_k : ‖(∑ p ∈ Finset.Ioc (N_cut N) k, b_M p) - mainK‖ ≤ E3 := by
                  have heq_c : (∑ p ∈ Finset.Ioc (N_cut N) k, b_M p) - mainK =
                      (((∑ p ∈ Finset.Ioc (N_cut N) k,
                          if p ≡ u₀ [MOD M₀] then w_N N p * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p else 0) -
                        ((k - N_cut N : ℕ) : ℝ) / (M₀.totient : ℝ) : ℝ) : ℂ) := by
                    simp only [b_M, mainK, Complex.ofReal_sub, Complex.ofReal_sum]
                    exact congrArg (· - _) (Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
                  rw [heq_c, Complex.norm_real, Real.norm_eq_abs]
                  exact hG2w_ap M₀ u₀ hM0_pos hM0_le hu0_cop hp_cop6_u0 k hk
                rw [hsplit_k]; exact (norm_sub_le _ _).trans (by dsimp only [E]; linarith only [ha_k, hb_k])
              exact abel_Ioc_Ex_bound (N_cut N) (2 * N) hNcut2N β a_M b_M E hE_nn hab_k
            · have hsum_zero : ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (if P_cong p then Δ p else 0) * Ex (β * (p : ℝ)) = 0 := by
                refine Finset.sum_eq_zero fun p hp => ?_
                have hpI := Finset.mem_Ioc.mp hp
                by_cases hP : P_cong p
                · have hnot_cop : ¬Nat.Coprime p M₀ := fun h => hu0_cop (modEq_coprime ((hP_iff p).mp hP).symm h)
                  have h1_lt_gcd : 1 < Nat.gcd p M₀ := by
                    rw [Nat.Coprime] at hnot_cop; have := Nat.gcd_pos_of_pos_right p hM0_pos; omega
                  let q := (Nat.gcd p M₀).minFac
                  have hqp : Nat.Prime q := Nat.minFac_prime h1_lt_gcd.ne'
                  have hqd : q ∣ Nat.gcd p M₀ := Nat.minFac_dvd _
                  have hqp_dvd : q ∣ p := hqd.trans (Nat.gcd_dvd_left p M₀)
                  have hqM_dvd : q ∣ M₀ := hqd.trans (Nat.gcd_dvd_right p M₀)
                  have hq_cases : q ∣ 18 ∨ q ∣ d_b ∨ q ∣ q₀ := by
                    rcases hqp.dvd_mul.mp (hqM_dvd.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
                    · rcases hqp.dvd_mul.mp (h1.trans (Nat.lcm_dvd_mul 18 d_b)) with h18 | hdb'
                      · exact Or.inl h18
                      · exact Or.inr (Or.inl hdb')
                    · exact Or.inr (Or.inr h2)
                  have hp_c6 : Nat.Coprime p 6 := hp_cop6 p hP.1
                  have hq_ndvd6 : ¬q ∣ 6 := fun hq6 => by
                    have h := Nat.dvd_gcd hqp_dvd hq6; rw [hp_c6] at h; exact hqp.ne_one (Nat.dvd_one.mp h)
                  have hq_q0 : q ∣ q₀ := by
                    rcases hq_cases with h18 | hdb' | hq0'
                    · have : q ∣ 3 * 6 := h18
                      exact absurd ((hqp.dvd_mul.mp this).elim (·.trans (by decide)) id) hq_ndvd6
                    · exact absurd (((Nat.dvd_add_right hqp_dvd).mp (hdb'.trans hP.2.1)).trans (by decide)) hq_ndvd6
                    · exact hq0'
                  have hq_le_q0 : q ≤ q₀ := Nat.le_of_dvd hq0_pos hq_q0
                  have hq5 : 5 ≤ q := by
                    have := hqp.two_le
                    have hne2 : q ≠ 2 := fun h => hq_ndvd6 (h ▸ by decide)
                    have hne3 : q ≠ 3 := fun h => hq_ndvd6 (h ▸ by decide)
                    have hne4 : q ≠ 4 := fun h => by rw [h] at hqp; norm_num at hqp
                    omega
                  have hnp : ¬Nat.Prime p := fun hpr => by
                    have := (Nat.prime_dvd_prime_iff_eq hqp hpr).mp hqp_dvd; omega
                  have hcram0 : cramer5 (P_two N - 1) p = 0 := by
                    rw [cramer5_Ptwo_eq_ind_lt]; unfold ind_lt
                    rw [if_neg (fun h => h q (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq5, by omega⟩, hqp⟩) hqp_dvd), mul_zero]
                  dsimp [Δ]; rw [if_pos hP, if_neg hnp, hcram0]; simp
                · rw [if_neg hP, zero_mul]
              rw [hsum_zero, norm_zero]; positivity
          · have hzero : ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (if P_cong p then Δ p else 0) * Ex (β * (p : ℝ)) = 0 := by
              refine Finset.sum_eq_zero fun p _ => ?_
              rw [if_neg]; · simp
              · intro hp
                have hm := Nat.mod_modEq p M₀
                exact hne ⟨p % M₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hM0_pos),
                  (hm.of_dvd h18_dvd).trans hp.1,
                  Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans (Nat.ModEq.add_right 2 (hm.of_dvd hdb_dvd))
                    (Nat.dvd_iff_mod_eq_zero.mp hp.2.1)),
                  (hm.of_dvd hq0_dvd).trans hp.2.2⟩⟩
            rw [hzero, norm_zero]; positivity
        refine (Finset.sum_le_sum hpt_r).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; exact le_of_eq (by ring)
      rw [norm_mul]; exact mul_le_mul hwb_d hsum_r_bnd (norm_nonneg _) hCb.le
    refine (Finset.sum_le_sum hpt_db).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((B_set N).card : ℝ) ≤ (D_b N : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hlog2_le : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 2 * L :=
    (nat_log2_le_real_log (2 * N) (by omega)).trans_eq (by dsimp only [X, L]; rw [Nat.cast_mul, Nat.cast_ofNat]; ring)
  have hlog2_sq : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log X ≤ 2 * L ^ 2 :=
    (mul_le_mul hlog2_le (by dsimp only [L]; linarith only : Real.log X ≤ L) hlog2N_nn (by positivity)).trans_eq (by ring)
  have hnsqrt_r : (Nat.sqrt (2 * N) : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
    have : ((Nat.sqrt (2 * N) : ℝ) ^ 2) ≤ X := by dsimp only [X]; exact_mod_cast Nat.sqrt_le' (2 * N)
    calc (Nat.sqrt (2 * N) : ℝ) = ((Nat.sqrt (2 * N) : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
      _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hsqrt_r : Real.sqrt X ≤ X ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
  have hlog_r1 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL_ge1 (by decide)
  have hq0_fac : (q₀ : ℝ) * K ≤ 34 * X ^ (17 / 10000 : ℝ) := by
    have hq0_pos_r : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hsub_le : ((2 * N - N_cut N : ℕ) : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast Nat.sub_le (2 * N) (N_cut N)
    have hq0_β : (q₀ : ℝ) * |β| * ((2 * N - N_cut N : ℕ) : ℝ) ≤ 2 * (ChenBridge.Q_width N : ℝ) := by
      have h1 : (q₀ : ℝ) * |β| ≤ (ChenBridge.Q_width N : ℝ) / (N : ℝ) :=
        (mul_le_mul_of_nonneg_left hdist hq0_pos_r.le).trans_eq (by field_simp [hq0_pos_r.ne', hN_pos_r.ne'])
      exact (mul_le_mul h1 hsub_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by dsimp only [X]; field_simp [hN_pos_r.ne'])
    have hpi4 : 2 * Real.pi ≤ 8 := by linarith only [Real.pi_lt_d4]
    calc (q₀ : ℝ) * K = (q₀ : ℝ) + (2 * Real.pi) * ((q₀ : ℝ) * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) := by dsimp only [K]; ring
      _ ≤ 2 * X ^ (17 / 10000 : ℝ) + 8 * (2 * (ChenBridge.Q_width N : ℝ)) := add_le_add
            hq0_le_arc (mul_le_mul hpi4 hq0_β (by positivity) (by norm_num))
      _ ≤ 2 * X ^ (17 / 10000 : ℝ) + 8 * (2 * (2 * X ^ (17 / 10000 : ℝ))) := by gcongr
      _ = 34 * X ^ (17 / 10000 : ℝ) := by ring
  have hinner_sq : E1 + E2 ≤ X ^ (1 / 10000 + 1 / 2 : ℝ) := by
    have hl1 : 18 * inps.grh_C * L ^ 2 + 2 * L ^ 2 ≤ (1 / 64 : ℝ) * X ^ (1 / 10000 : ℝ) := by
      have h1 : 64 * (18 * inps.grh_C * L ^ 2 + 2 * L ^ 2) ≤ 40000 * (inps.grh_C + 2) * L ^ 4 := by
        rw [show 64 * (18 * inps.grh_C * L ^ 2 + 2 * L ^ 2) = 64 * (18 * inps.grh_C + 2) * L ^ 2 by ring]
        exact mul_le_mul (by linarith only [inps.grh_C_pos]) hlog_r1 (sq_nonneg _) (by positivity)
      linarith only [h1, hlog_r]
    calc E1 + E2 ≤ (18 * inps.grh_C * L ^ 2 + 2 * L ^ 2) * X ^ (1 / 2 : ℝ) := by
          have h1 : E1 ≤ 18 * inps.grh_C * L ^ 2 * X ^ (1 / 2 : ℝ) := by
            rw [show E1 = 18 * inps.grh_C * L ^ 2 * Real.sqrt X by dsimp only [E1]; ring]
            exact mul_le_mul_of_nonneg_left hsqrt_r (by positivity)
          have h2 : E2 ≤ 2 * L ^ 2 * X ^ (1 / 2 : ℝ) := by
            rw [show E2 = ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log X * (Nat.sqrt (2 * N) : ℝ) by dsimp only [E2]; ring]
            exact mul_le_mul hlog2_sq hnsqrt_r (Nat.cast_nonneg _) (by positivity)
          exact (add_le_add h1 h2).trans_eq (by ring)
      _ ≤ ((1 / 64 : ℝ) * X ^ (1 / 10000 : ℝ)) * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ ≤ X ^ (1 / 10000 + 1 / 2 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]
          linarith only [Real.rpow_nonneg hX_pos.le (1 / 10000 + 1 / 2 : ℝ)]
  have hpp_small : (D_b N : ℝ) * E2 ≤ (1 / 4 : ℝ) * X ^ (1 - 515 / 10000000 : ℝ) := by
    have hl : 4 * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log X) ≤ X ^ (1 / 10000 : ℝ) := by
      have h1 := mul_le_mul (by linarith only [inps.grh_C_pos] : (8 : ℝ) ≤ 40000 * (inps.grh_C + 2))
        hlog_r1 (sq_nonneg _) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hlog2_sq (by norm_num : (0 : ℝ) ≤ 4), h1, hlog_r]
    calc (D_b N : ℝ) * E2 = (D_b N : ℝ) * (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * Real.log X) * (Nat.sqrt (2 * N) : ℝ) := by
          dsimp only [E2]; ring
      _ ≤ X ^ (19 / 10000 : ℝ) * ((1 / 4 : ℝ) * X ^ (1 / 10000 : ℝ)) * X ^ (1 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul hDb_ub (by linarith only [hl]) (by positivity) (by positivity)) hnsqrt_r (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) * X ^ (19 / 10000 + 1 / 10000 + 1 / 2 : ℝ) := by
          rw [show X ^ (19 / 10000 : ℝ) * ((1 / 4 : ℝ) * X ^ (1 / 10000 : ℝ)) * X ^ (1 / 2 : ℝ) =
            (1 / 4 : ℝ) * (X ^ (19 / 10000 : ℝ) * X ^ (1 / 10000 : ℝ) * X ^ (1 / 2 : ℝ)) by ring,
            ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      _ ≤ (1 / 4 : ℝ) * X ^ (1 - 515 / 10000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have hmain_small : (D_b N : ℝ) * ((q₀ : ℝ) * K) * E ≤ (3 / 4 : ℝ) * X ^ (1 - 515 / 10000000 : ℝ) := by
    have hpref : (D_b N : ℝ) * ((q₀ : ℝ) * K) ≤ 34 * X ^ (36 / 10000 : ℝ) :=
      (mul_le_mul hDb_ub hq0_fac (by positivity) (by positivity)).trans_eq <| by
        rw [← mul_assoc, mul_comm _ 34, mul_assoc, ← Real.rpow_add hX_pos]; norm_num
    have hsum_in : E ≤ 3 * X ^ (1 - 44 / 10000 : ℝ) := by
      have h1 : X ^ (1 / 10000 + 1 / 2 : ℝ) ≤ X ^ (1 - 44 / 10000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      dsimp only [E, E3]; linarith only [hinner_sq, h1]
    have h136 : (34 * 3 : ℝ) ≤ (3 / 4 : ℝ) * X ^ (1 / 10000 : ℝ) := by linarith only [hgap]
    calc _ ≤ (34 * X ^ (36 / 10000 : ℝ)) * (3 * X ^ (1 - 44 / 10000 : ℝ)) := by gcongr
      _ = (34 * 3 : ℝ) * X ^ (36 / 10000 + (1 - 44 / 10000) : ℝ) := by
          rw [show (34 * X ^ (36 / 10000 : ℝ)) * (3 * X ^ (1 - 44 / 10000 : ℝ)) =
            (34 * 3 : ℝ) * (X ^ (36 / 10000 : ℝ) * X ^ (1 - 44 / 10000 : ℝ)) by ring, ← Real.rpow_add hX_pos]
      _ ≤ ((3 / 4 : ℝ) * X ^ (1 / 10000 : ℝ)) * X ^ (36 / 10000 + (1 - 44 / 10000) : ℝ) :=
          mul_le_mul_of_nonneg_right h136 (by positivity)
      _ = (3 / 4 : ℝ) * X ^ (1 / 10000 + (36 / 10000 + (1 - 44 / 10000)) : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hX_pos]
      _ ≤ (3 / 4 : ℝ) * X ^ (1 - 515 / 10000000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have hsplit_rf : realFourier (hiI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ =
      realFourier (hiI N) G2U_pp θ + realFourier (hiI N) (fun p => G2U_pr p - G₂_w N c w_b p) θ := by
    rw [realFourier, realFourier, realFourier, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [congrFun hsplit_fn p, Complex.ofReal_add, add_mul]
  rw [hsplit_rf]
  have hdb_sum_bnd' : ‖realFourier (hiI N) (fun p => G2U_pr p - G₂_w N c w_b p) θ‖ ≤
      C_b * ((3 / 4 : ℝ) * X ^ (1 - 515 / 10000000 : ℝ)) :=
    (hdb_sum_bnd.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hmain_small hCb.le)
  have hpp_bnd' : ‖realFourier (hiI N) G2U_pp θ‖ ≤ C_b * ((1 / 4 : ℝ) * X ^ (1 - 515 / 10000000 : ℝ)) :=
    (hpp_bnd.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hpp_small hCb.le)
  exact (norm_add_le _ _).trans ((add_le_add hpp_bnd' hdb_sum_bnd').trans_eq (by dsimp only [X]; ring))

lemma stage2_G2_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ (c : ℕ), c ∈ R18 →
      ∀ (w_b : ℕ → ℝ) (C_b : ℝ), 0 < C_b → (∀ d ∈ B_set N, |w_b d| ≤ C_b) →
        ∀ θ : ℝ,
          ‖realFourier (winI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ‖ ≤
            C_b * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  filter_upwards [stage2_G2_minor_bound inps exps, stage2_G2_major_bound inps, hiI_subset_winI] with
      N hmin hmaj hhiI c hc w_b C_b hCb hw_b θ
  have hsub : realFourier (winI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ =
      realFourier (hiI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ := by
    rw [realFourier, realFourier]
    symm
    refine Finset.sum_subset hhiI fun p _ hp => ?_
    dsimp [G₂_U, G₂_w]
    rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hp), ite_eq_right_iff.mpr (fun h => absurd h.1 hp),
      sub_self, Complex.ofReal_zero, zero_mul]
  rw [hsub]
  by_cases hM : ChenBridge.IsMajorArc N θ
  · exact hmaj c hc w_b C_b hCb hw_b θ hM
  · exact hmin c hc w_b C_b hCb hw_b θ hM

end Stage2

end CompactCramer






