import Conjectures.Cuts.DraftChenStage2
import Conjectures.Cuts.Taske724d7d203de1af512de02c5

namespace CompactCramer

open scoped BigOperators Classical
open Filter Finset Nat Real
open Conjectures.Goldbach AnalyticLargeSieve_aux
open MathlibNt.SieveTheory.LinearSieve

/-! ## Stage 2 Part C: `A₂_sieved`, `tailSplit_sieved`, `M₃_sieved`, and Chen Pointwise Lower Bound -/

section Stage2CDefinitions

noncomputable def D_M3' (N : ℕ) : ℕ := ⌊(2 * (N : ℝ)) ^ (490 / 1000 : ℝ)⌋₊

noncomputable def w_M3' (N : ℕ) : ℕ := ⌈(D_M3' N : ℝ) ^ (2 / 3 : ℝ)⌉₊

noncomputable def A2_blk_lo (N j : ℕ) : ℕ :=
  ⌈(ChenBridge.chen10_z (2 * N) : ℝ) * (10001 / 10000 : ℝ) ^ j⌉₊

noncomputable def A2_J (N : ℕ) : ℕ :=
  ⌈Real.log (2 * (N : ℝ) + 2) / Real.log (10001 / 10000 : ℝ)⌉₊ + 2

noncomputable def A2_p1_hi (N j : ℕ) : ℕ :=
  min (ChenBridge.P_cut_chen N) (A2_blk_lo N (j + 1) - 1)

noncomputable def A2_y_blk (N j : ℕ) : ℕ :=
  ChenBridge.yp_a2 (2 * N) (A2_p1_hi N j)

noncomputable def A2_P1_set (N j : ℕ) : Finset ℕ :=
  ((Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime).filter
    (fun p₁ => A2_blk_lo N j ≤ p₁ ∧ p₁ < A2_blk_lo N (j + 1))

noncomputable def A2_P_prime_set (N j : ℕ) : Finset ℕ :=
  (Finset.Ico (max 5 (Y_mid N)) (A2_y_blk N j)).filter Nat.Prime

noncomputable def A2_rosser_val (N j q : ℕ) : ℝ :=
  ChenBridge.rosserSieveVal true (fun i => !i.bodd) (fun p₁ => ChenBridge.Dp_a2 (2 * N) p₁)
    (A2_P1_set N j) (B_set N) (A2_P_prime_set N j) (w_U N)
    (fun k => if Even k then 1 else -1) q

noncomputable def A2_sieved (N c p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p then
    Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) *
      ∑ j ∈ Finset.range (A2_J N), A2_rosser_val N j (p + 2)
  else 0

noncomputable def tailSplit_core (N c p : ℕ) : ℝ :=
  (∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
    if m * n = p + 2 then
      ChenBridge.chen10_S2_tail_a N m *
        if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
            ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃
        then (1 : ℝ) else 0
    else 0) *
  (B_U N p *
    ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
      if d ∣ p then upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d else 0)

noncomputable def tailSplit_sieved (N c p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] then
    Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * tailSplit_core N c p
  else 0

noncomputable def M3_core (N c p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
    (∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
      if m * n = p + 2 then
        ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n
      else 0) *
    (B_U N p *
      ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
        if d ∣ p then upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d else 0)

noncomputable def M3_sieved (N c p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] then
    Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * M3_core N c p
  else 0

noncomputable def SqErr (N c p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p ∧
      ¬ Squarefree ((p + 2) / sOf c) ∧
      (∀ q ∈ (Finset.Ico 5 (z_chen N)).filter Nat.Prime, ¬ q ∣ p + 2) then
    Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
  else 0

noncomputable def W_sieved (N c p : ℕ) : ℝ :=
  A1_only N c p - (1 / 2 : ℝ) * A2_sieved N c p -
    (1 / 2 : ℝ) * tailSplit_sieved N c p - (1 / 2 : ℝ) * M3_sieved N c p - SqErr N c p

end Stage2CDefinitions

section Stage2CPointwise

lemma rpow_ev_ge_2c (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (2 * (N : ℝ)) ^ δ := by
  let M : ℕ := Nat.ceil (Real.exp ((max C 1) / δ)) + 1
  refine Filter.eventually_atTop.mpr ⟨M, fun N hN => ?_⟩
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hexp_le : Real.exp ((max C 1) / δ) ≤ 2 * (N : ℝ) := by
    have h1 : Real.exp ((max C 1) / δ) ≤ (M : ℝ) := by
      have hc := Nat.le_ceil (Real.exp ((max C 1) / δ))
      have hcast : (Nat.ceil (Real.exp ((max C 1) / δ)) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp ((max C 1) / δ)) ≤ M)
      linarith
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog : (max C 1) / δ ≤ Real.log (2 * (N : ℝ)) := by
    rw [← Real.log_exp ((max C 1) / δ)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have hmul : max C 1 ≤ δ * Real.log (2 * (N : ℝ)) := (div_le_iff₀' hδ).mp hlog
  have hle_exp : 1 + δ * Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ δ := by
    rw [Real.rpow_def_of_pos h2N_pos, mul_comm (Real.log _)]
    linarith [Real.add_one_le_exp (δ * Real.log (2 * (N : ℝ)))]
  linarith [le_max_left C 1, hmul, hle_exp]

lemma coprime6_of_R18_strip {c p : ℕ} (hc : c ∈ R18) (hp_mod : p ≡ c [MOD 18]) :
    Nat.Coprime ((p + 2) / sOf c) 6 ∧ ¬ 9 ∣ p + 2 := by
  have h18 : p % 18 = c % 18 := hp_mod
  change p % 18 = c % 18 at h18
  rw [R18] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  have h23 : ¬ 2 ∣ ((p + 2) / sOf c) ∧ ¬ 3 ∣ ((p + 2) / sOf c) ∧ ¬ 9 ∣ p + 2 := by
    have hdiv : ∃ k, p = 18 * k + c := ⟨p / 18, by omega⟩
    rcases hdiv with ⟨k, rfl⟩
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have hs1 : sOf 1 = 3 := by norm_num [sOf]
      rw [hs1]
      have hq : 18 * k + 1 + 2 = 3 * (6 * k + 1) := by ring
      rw [hq, Nat.mul_div_cancel_left _ (by decide)]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have hs5 : sOf 5 = 1 := by norm_num [sOf]
      rw [hs5, Nat.div_one]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have hs11 : sOf 11 = 1 := by norm_num [sOf]
      rw [hs11, Nat.div_one]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have hs13 : sOf 13 = 3 := by norm_num [sOf]
      rw [hs13]
      have hq : 18 * k + 13 + 2 = 3 * (6 * k + 5) := by ring
      rw [hq, Nat.mul_div_cancel_left _ (by decide)]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have hs17 : sOf 17 = 1 := by norm_num [sOf]
      rw [hs17, Nat.div_one]
      refine ⟨?_, ?_, ?_⟩ <;> omega
  refine ⟨Nat.coprime_iff_gcd_eq_one.mpr ?_, h23.2.2⟩
  by_contra hne
  obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hr6 : r ∣ 6 := hr_dvd.trans (Nat.gcd_dvd_right _ _)
  have hr_le : r ≤ 6 := Nat.le_of_dvd (by decide) hr6
  have hr_q : r ∣ (p + 2) / sOf c := hr_dvd.trans (Nat.gcd_dvd_left _ _)
  rcases hr_pr.eq_two_or_odd with rfl | hodd
  · exact h23.1 hr_q
  · have hr3 : r = 3 := by
      have : r ∣ 6 := hr6
      interval_cases r <;> simp_all [Nat.Prime]
    subst hr3
    exact h23.2.1 hr_q

lemma sqErr_fourier_bound :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (SqErr N c) θ‖ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  obtain ⟨Cm, hCm_pos, hm_bd⟩ := modelNorm5_le_of_mertens
  filter_upwards [hiI_subset_winI, rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8),
      log_le_rpow_ev (16 * (Cm + 1)) 2 (1 / 100 : ℝ) (by norm_num),
      eventually_ge_atTop 100] with N hsub h16 hlog_r hN100 c hc θ
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  let badR := (Finset.Icc (z_chen N) (Nat.sqrt (2 * N + 2))).biUnion (fun r =>
    ((hiI N).filter (fun p => r ^ 2 ∣ p + 2)))
  have hsq_sub : ∀ p ∈ winI N, SqErr N c p ≠ 0 → p ∈ badR := by
    intro p _ hne
    rw [SqErr] at hne
    split_ifs at hne with hp
    · rcases hp with ⟨hp_hi, hp_mod, _, hnsq, hnocov⟩
      have hp2N : p ≤ 2 * N := (Finset.mem_Ioc.mp hp_hi).2
      let q := (p + 2) / sOf c
      have hs_props := sOf_c_props c hc p hp_mod
      have hs_pos : 0 < sOf c := hs_props.2.2
      have hs_dvd : sOf c ∣ p + 2 := ⟨q, hs_props.1⟩
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hs_dvd) hs_pos
      have hq_le : q ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
      rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      obtain ⟨r, hr_pr, hr2⟩ := hnsq
      rw [← sq] at hr2
      have hr_q : r ∣ q := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2
      have hr_p2 : r ∣ p + 2 := hr_q.trans (Nat.div_dvd_of_dvd hs_dvd)
      have hr_z : z_chen N ≤ r := by
        have hr5 : 5 ≤ r := by
          have hcop6 : Nat.Coprime q 6 := (coprime6_of_R18_strip hc hp_mod).1
          have h2 : ¬ 2 ∣ r := fun h => by
            have : 2 ∣ Nat.gcd q 6 := Nat.dvd_gcd (h.trans hr_q) (by decide)
            rw [hcop6] at this; omega
          have h3 : ¬ 3 ∣ r := fun h => by
            have : 3 ∣ Nat.gcd q 6 := Nat.dvd_gcd (h.trans hr_q) (by decide)
            rw [hcop6] at this; omega
          have := hr_pr.two_le; omega
        by_contra! hlt
        exact hnocov r (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr5, hlt⟩, hr_pr⟩) hr_p2
      have hr2_le : r ^ 2 ≤ 2 * N + 2 := (Nat.le_of_dvd hq_pos hr2).trans hq_le
      have hr_sq : r ≤ Nat.sqrt (2 * N + 2) := Nat.le_sqrt.mpr (by simpa [sq] using hr2_le)
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr_z, hr_sq⟩,
        Finset.mem_filter.mpr ⟨hp_hi, dvd_trans hr2 (Nat.div_dvd_of_dvd hs_dvd)⟩⟩
    · exact absurd rfl hne
  have hnorm_sum : ‖realFourier (winI N) (SqErr N c) θ‖ ≤
      (badR.card : ℝ) * (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) := by
    rw [realFourier]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ winI N,
        ‖(SqErr N c p : ℂ) * Ex (θ * (p : ℝ))‖ ≤
          if p ∈ badR then Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) else 0 := by
      intro p hp
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]
      by_cases h0 : SqErr N c p = 0
      · rw [h0, abs_zero]; split_ifs <;> positivity
      · have hmem := hsq_sub p hp h0
        simp only [hmem, ↓reduceIte, SqErr]
        split_ifs
        · exact (abs_of_nonneg (mul_nonneg hlog_nn hmn_nn)).le
        · rw [abs_zero]; positivity
    calc ∑ p ∈ winI N, ‖(SqErr N c p : ℂ) * Ex (θ * (p : ℝ))‖
        ≤ ∑ p ∈ winI N, if p ∈ badR then Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) else 0 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ _p ∈ badR, (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) := by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ => by positivity)
      _ = (badR.card : ℝ) * (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hbad_card : (badR.card : ℝ) ≤ 8 * (2 * (N : ℝ)) ^ (7 / 8 : ℝ) := by
    have hcard_le : badR.card ≤ ∑ r ∈ Finset.Icc (z_chen N) (Nat.sqrt (2 * N + 2)),
        ((hiI N).filter (fun p => r ^ 2 ∣ p + 2)).card := Finset.card_biUnion_le
    have hz16 : 16 ≤ z_chen N := by
      have : (16 : ℝ) ≤ (z_chen N : ℝ) := h16.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hfilt_le : ∀ r ∈ Finset.Icc (z_chen N) (Nat.sqrt (2 * N + 2)),
        (((hiI N).filter (fun p => r ^ 2 ∣ p + 2)).card : ℝ) ≤ 2 * (N : ℝ) / (r : ℝ) ^ 2 + 1 := by
      intro r hr
      have hr16 : 16 ≤ r := hz16.trans (Finset.mem_Icc.mp hr).1
      have hsub_r : (hiI N).filter (fun p => r ^ 2 ∣ p + 2) ⊆
          (Finset.Ioc 0 (2 * N)).filter (fun p => r ^ 2 ∣ p + 2) :=
        Finset.filter_subset_filter _ (fun p hp =>
          Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (hsub hp)).1,
            (Finset.mem_Ioc.mp (hsub hp)).2⟩)
      have hcnt := card_Ioc_dvd_add_two (2 * N) (r ^ 2) (by positivity)
      have hdiv_r : (((2 * N + 2) / r ^ 2 : ℕ) : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h2_le : (2 : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr16
        nlinarith
      have hr_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by linarith
      calc (((hiI N).filter (fun p => r ^ 2 ∣ p + 2)).card : ℝ)
          ≤ (((Finset.Ioc 0 (2 * N)).filter (fun p => r ^ 2 ∣ p + 2)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub_r)
        _ ≤ (((2 * N + 2) / r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcnt
        _ ≤ ((2 * N + 2 : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ) := hdiv_r
        _ = 2 * (N : ℝ) / (r : ℝ) ^ 2 + 2 / (r : ℝ) ^ 2 := by push_cast; ring
        _ ≤ 2 * (N : ℝ) / (r : ℝ) ^ 2 + 1 := by
            gcongr; exact (div_le_one hr_pos).mpr h2_le
    have hsum_bd : (badR.card : ℝ) ≤
        ∑ r ∈ Finset.Icc (z_chen N) (Nat.sqrt (2 * N + 2)), (2 * (N : ℝ) / (r : ℝ) ^ 2 + 1) :=
      (Nat.cast_le.mpr hcard_le).trans (by push_cast; exact Finset.sum_le_sum hfilt_le)
    have htel : ∀ A B : ℕ, 2 ≤ A → A ≤ B + 1 →
        ∑ r ∈ Finset.Icc A B, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((A : ℝ) - 1) := by
      intro A B hA hAB
      have hA_r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      by_cases hB : B < A
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        exact div_nonneg zero_le_one (by linarith)
      · have hAB' : A ≤ B := by omega
        have hstrong : ∀ b : ℕ, A ≤ b →
            ∑ r ∈ Finset.Icc A b, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((A : ℝ) - 1) - 1 / (b : ℝ) := by
          intro b hb
          induction b, hb using Nat.le_induction with
          | base =>
            simp only [Finset.Icc_self, Finset.sum_singleton]
            rw [le_sub_iff_add_le]
            have hdiv1 : (1 : ℝ) / (A : ℝ) ^ 2 + 1 / (A : ℝ) ≤ 1 / ((A : ℝ) - 1) := by
              rw [div_add_div _ _ (by positivity) (by linarith)]
              rw [div_le_div_iff₀ (by positivity) (by linarith)]
              nlinarith
            exact hdiv1
          | succ m hm ihm =>
            rw [Finset.sum_Icc_succ_top (by omega : A ≤ m + 1)]
            have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hA hm)
            have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              push_cast
              rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity)]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
        have hnn : 0 ≤ (1 : ℝ) / (B : ℝ) := by positivity
        linarith [hstrong B hAB']
    have hinv_sum : ∑ r ∈ Finset.Icc (z_chen N) (Nat.sqrt (2 * N + 2)), (2 * (N : ℝ) / (r : ℝ) ^ 2) ≤
        2 * (N : ℝ) / ((z_chen N : ℝ) - 1) := by
      have heq : ∑ r ∈ Finset.Icc (z_chen N) (Nat.sqrt (2 * N + 2)), (2 * (N : ℝ) / (r : ℝ) ^ 2) =
          (2 * (N : ℝ)) * ∑ r ∈ Finset.Icc (z_chen N) (Nat.sqrt (2 * N + 2)), (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [heq]
      by_cases hle : z_chen N ≤ Nat.sqrt (2 * N + 2) + 1
      · have ht := htel (z_chen N) (Nat.sqrt (2 * N + 2)) (by omega) hle
        exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]
        have hz_r : (16 : ℝ) ≤ (z_chen N : ℝ) := by exact_mod_cast hz16
        exact div_nonneg (by positivity) (by linarith)
    have hsqrt_le : (Nat.sqrt (2 * N + 2) : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
      have hsq : (Nat.sqrt (2 * N + 2) : ℝ) ^ 2 ≤ 4 * (2 * (N : ℝ)) := by
        exact_mod_cast (Nat.sqrt_le' (2 * N + 2)).trans (by omega)
      have h2r : (Nat.sqrt (2 * N + 2) : ℝ) ^ 2 ≤ (2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
        calc (Nat.sqrt (2 * N + 2) : ℝ) ^ 2 ≤ 4 * (2 * (N : ℝ)) := hsq
          _ = (2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le]
              norm_num
      nlinarith [show (0 : ℝ) ≤ Nat.sqrt (2 * N + 2) by positivity,
        show (0 : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) by positivity]
    have hsum1_le : ∑ _r ∈ Finset.Icc (z_chen N) (Nat.sqrt (2 * N + 2)), (1 : ℝ) ≤
        2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
      simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have hle_s : ((Nat.sqrt (2 * N + 2) + 1 - z_chen N : ℕ) : ℝ) ≤ (Nat.sqrt (2 * N + 2) : ℝ) := by
        exact_mod_cast (by omega : Nat.sqrt (2 * N + 2) + 1 - z_chen N ≤ Nat.sqrt (2 * N + 2))
      linarith
    have hz_half : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) / 2 ≤ (z_chen N : ℝ) - 1 := by
      have hz_ce : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
      linarith [h16]
    have hterm1 : 2 * (N : ℝ) / ((z_chen N : ℝ) - 1) ≤ 4 * (2 * (N : ℝ)) ^ (7 / 8 : ℝ) := by
      calc 2 * (N : ℝ) / ((z_chen N : ℝ) - 1)
          ≤ 2 * (N : ℝ) / ((2 * (N : ℝ)) ^ (1 / 8 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hz_half
        _ = 2 * ((2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 8 : ℝ)) := by ring
        _ = 2 * (2 * (N : ℝ)) ^ (7 / 8 : ℝ) := by
            congr 1
            rw [div_eq_mul_inv, ← Real.rpow_neg h2N_pos.le]
            conv_lhs => lhs; rw [← Real.rpow_one (2 * (N : ℝ))]
            rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
        _ ≤ 4 * (2 * (N : ℝ)) ^ (7 / 8 : ℝ) := by linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (7 / 8 : ℝ) by positivity]
    have hterm2 : 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (7 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
    rw [Finset.sum_add_distrib] at hsum_bd
    linarith
  have hz2 : 2 ≤ z_chen N - 1 := by
    have : (16 : ℝ) ≤ (z_chen N : ℝ) := h16.trans (Nat.le_ceil _)
    have : 16 ≤ z_chen N := by exact_mod_cast this
    omega
  have hz_le_2N : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have hp : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hc : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsub1 : ((z_chen N - 1 : ℕ) : ℝ) = (z_chen N : ℝ) - 1 := by
      have : 1 ≤ z_chen N := by omega
      rw [Nat.cast_sub this]; simp
    linarith
  have hmn_log : modelNorm5 (z_chen N - 1) ≤ Cm * Real.log (2 * (N : ℝ)) :=
    (hm_bd (z_chen N - 1) hz2).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hz_le_2N) hCm_pos.le)
  have hprod_log : 8 * (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) ≤
      (16 * (Cm + 1)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    have hmul : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) ≤ Cm * Real.log (2 * (N : ℝ)) ^ 2 := by
      calc Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
          ≤ Real.log (2 * (N : ℝ)) * (Cm * Real.log (2 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hmn_log hlog_nn
        _ = Cm * Real.log (2 * (N : ℝ)) ^ 2 := by ring
    have hsq : Real.log (2 * (N : ℝ)) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
      pow_le_pow_left₀ hlog_nn (by linarith) 2
    nlinarith [hlog_nn, hCm_pos]
  calc ‖realFourier (winI N) (SqErr N c) θ‖
      ≤ (badR.card : ℝ) * (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) := hnorm_sum
    _ ≤ (8 * (2 * (N : ℝ)) ^ (7 / 8 : ℝ)) * (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) :=
        mul_le_mul_of_nonneg_right hbad_card (mul_nonneg hlog_nn hmn_nn)
    _ = (2 * (N : ℝ)) ^ (7 / 8 : ℝ) * (8 * (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1))) := by ring
    _ ≤ (2 * (N : ℝ)) ^ (7 / 8 : ℝ) * ((16 * (Cm + 1)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod_log (by positivity)
    _ ≤ (2 * (N : ℝ)) ^ (7 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_r (by positivity)
    _ = (2 * (N : ℝ)) ^ (7 / 8 + 1 / 100 : ℝ) := by rw [← Real.rpow_add h2N_pos]
    _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)

lemma A2_y_blk_le_z (N j : ℕ) (hN2 : 2 ≤ N) :
    A2_y_blk N j ≤ ChenBridge.chen10_z (2 * N) := by
  dsimp only [A2_y_blk, ChenBridge.yp_a2]
  split_ifs with hsp
  · exact le_rfl
  · push Not at hsp
    dsimp only [ChenBridge.sp_a2] at hsp
    have h2N1 : (1 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 < 2 * N)
    have hz1 : 1 < ChenBridge.chen10_z (2 * N) := by
      dsimp only [ChenBridge.chen10_z]
      exact Nat.lt_ceil.mpr (by simpa using Real.one_lt_rpow h2N1 (by norm_num : (0 : ℝ) < 1 / 8))
    have hlogz : 0 < Real.log (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) :=
      Real.log_pos (by exact_mod_cast hz1)
    by_cases hD0 : ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) = 0
    · rw [hD0]; simp
    · have hD1 : 1 ≤ ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) := Nat.pos_of_ne_zero hD0
      have hD_pos : (0 : ℝ) < (ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) : ℝ) := by exact_mod_cast hD1
      have hlog_lt : Real.log (ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) : ℝ) <
          (3 / 2 : ℝ) * Real.log (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) :=
        (div_lt_iff₀ hlogz).mp hsp
      have hrp_lt : (ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) : ℝ) ^ (2 / 3 : ℝ) <
          (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) := by
        have hzp : (0 : ℝ) < (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) := by
          exact_mod_cast (lt_trans Nat.zero_lt_one hz1 : 0 < Taske724d7d203de1af512de02c5_z (2 * N))
        rw [Real.rpow_def_of_pos hD_pos]
        conv_rhs => rw [← Real.exp_log hzp]
        exact Real.exp_lt_exp.mpr (by linarith)
      exact Nat.ceil_le.mpr hrp_lt.le

private lemma nodup_primeFactorsList_of_squarefree_2c {q : ℕ} (hqpos : 0 < q) (hsq : Squarefree q) :
    q.primeFactorsList.Nodup := by
  by_contra hdup
  rw [List.nodup_iff_count_le_one] at hdup
  push Not at hdup
  obtain ⟨p, hp⟩ := hdup
  have hp_mem : p ∈ q.primeFactorsList := List.count_pos_iff.mp (by omega)
  have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp_mem
  have hcount : 2 ≤ q.primeFactorsList.count p := by omega
  have hpow_dvd : p ^ 2 ∣ q.primeFactorsList.prod := by
    have hcount_dvd : ∀ (l : List ℕ) (x : ℕ), 2 ≤ l.count x → x ^ 2 ∣ l.prod := by
      intro l x hl
      induction l with
      | nil => simp at hl
      | cons a t ih =>
        rw [List.prod_cons]
        rw [List.count_cons] at hl
        split_ifs at hl with hax
        · obtain rfl : a = x := beq_iff_eq.mp hax
          have hmem_t : a ∈ t := List.count_pos_iff.mp (by omega)
          have hdvd1 : a ∣ t.prod := List.dvd_prod hmem_t
          simpa [pow_two] using mul_dvd_mul_left a hdvd1
        · exact dvd_mul_of_dvd_right (ih hl) a
    exact hcount_dvd q.primeFactorsList p hcount
  rw [Nat.prod_primeFactorsList hqpos.ne'] at hpow_dvd
  have hunit := hsq p (by simpa [sq] using hpow_dvd)
  exact hp_pr.not_isUnit hunit

private lemma prodPrimesIco_rosser_eq_powerset (P₁ y D q : ℕ) (_hP1 : 5 ≤ P₁) :
    (∑ d ∈ (ChenBridge.prodPrimesIco P₁ y).divisors,
        if d ∣ q then upperRosserWeight (ChenBridge.prodPrimesIco P₁ y) D d else 0) =
      ∑ s ∈ ((Finset.Ico P₁ y).filter Nat.Prime).powerset,
        (let ps := s.sort (fun x1 x2 => x1 ≥ x2)
         if s.prod id < D ∧ ∀ i < ps.length, (!i.bodd) = true →
            (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D then
           (if Even s.card then (1 : ℝ) else -1) * if s.prod id ∣ q then 1 else 0
         else 0) := by
  let P_set := (Finset.Ico P₁ y).filter Nat.Prime
  have hP_pr : ∀ p ∈ P_set, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hinj := powerset_prod_injOn P_set hP_pr
  have hdiv_eq := divisors_prodPrimesIco_eq_image P₁ y
  change _ = _ at hdiv_eq
  rw [hdiv_eq, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_sub : s ⊆ P_set := Finset.mem_powerset.mp hs
  have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hP_pr p (hs_sub hp)
  have hd_pf : (s.prod id).primeFactors = s := by
    have hprod_pos : 0 < s.prod id := Finset.prod_pos fun p hp => (hs_pr p hp).pos
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp_pr, hpd, _⟩
      rcases hdvd_finset_prod_prime hp_pr hpd with ⟨a, has, ha⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hs_pr a has)).mp ha]
    · intro hps
      exact ⟨hs_pr p hps, Finset.dvd_prod_of_mem id hps, hprod_pos.ne'⟩
  have hd_dvd : s.prod id ∈ (ChenBridge.prodPrimesIco P₁ y).divisors := by
    rw [hdiv_eq]
    exact Finset.mem_image_of_mem _ hs
  -- Check `UpperRosserAdmissible D (s.prod id)` ↔ descending sorted list condition
  let ps := s.sort (fun x1 x2 => x1 ≥ x2)
  have hsort : ps.Pairwise (· ≥ ·) := s.pairwise_sort (fun x1 x2 => x1 ≥ x2)
  have hnodup : ps.Nodup := s.sort_nodup (fun x1 x2 => x1 ≥ x2)
  have hbodd_false : ∀ i : ℕ, (!i.bodd) = true ↔ Even i := by
    intro i
    have hnot : i.bodd = true ↔ ¬ Even i := bodd_true_iff_not_even i
    cases hbi : i.bodd <;> simp_all
  have hadm : UpperRosserAdmissible D (s.prod id) ↔
      ∀ i < ps.length, (!i.bodd) = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D := by
    rw [UpperRosserAdmissible, UpperRosserAdmissibleSet, hd_pf]
    have hge_take : ∀ (i : ℕ) (hi : i < ps.length),
        {r ∈ s | ps[i]'hi ≤ r} = (ps.take (i + 1)).toFinset := by
      intro i hi
      ext r
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hrs, hle⟩
        have hr_ps : r ∈ ps := (Finset.mem_sort (fun x1 x2 => x1 ≥ x2)).mpr hrs
        obtain ⟨k, hk, hkr⟩ := List.getElem_of_mem hr_ps
        subst hkr
        have hki : k ≤ i := by
          by_contra! hik
          have h1 : ps[i] ≥ ps[k] := List.pairwise_iff_getElem.mp hsort i k hi hk (by omega)
          have hne : ps[i] ≠ ps[k] := hnodup.getElem_inj_iff.ne.mpr (by omega)
          omega
        exact List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩
      · intro hrm
        rw [List.mem_take_iff_getElem] at hrm
        obtain ⟨k, hk, rfl⟩ := hrm
        have hki : k ≤ i := by omega
        have hk_len : k < ps.length := by omega
        refine ⟨(Finset.mem_sort (fun x1 x2 => x1 ≥ x2)).mp (List.getElem_mem hk_len), ?_⟩
        rcases eq_or_lt_of_le hki with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsort k i hk_len hi hlt
    have htake_nodup : ∀ i, (ps.take (i + 1)).Nodup := fun i => hnodup.take
    constructor
    · intro h i hi hbi
      have hne_card : ¬ Even {r ∈ s | ps[i]'hi ≤ r}.card := by
        rw [hge_take i hi, List.toFinset_card_of_nodup (htake_nodup i),
          List.length_take_of_le (by omega)]
        intro hev
        have hevi : Even i := (hbodd_false i).mp hbi
        obtain ⟨k, hk⟩ := hevi
        obtain ⟨m, hm⟩ := hev
        omega
      have hres := h ps[i] ((Finset.mem_sort (fun x1 x2 => x1 ≥ x2)).mp (List.getElem_mem hi)) hne_card
      have hprod_eq : ({r ∈ s | ps[i]'hi ≤ r}).prod id = (ps.take (i + 1)).prod := by
        rw [hge_take i hi, List.prod_toFinset _ (htake_nodup i)]
        simp
      have hgd : ps.getD i 0 = ps[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [← hprod_eq, hgd]
      simpa using hres
    · intro h r hr hne_card
      have hr_ps : r ∈ ps := (Finset.mem_sort (fun x1 x2 => x1 ≥ x2)).mpr hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr_ps
      have hbi : (!i.bodd) = true := by
        rw [hge_take i hi, List.toFinset_card_of_nodup (htake_nodup i),
          List.length_take_of_le (by omega)] at hne_card
        have hevi : Even i := by
          by_contra hodd
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
          exact hne_card ⟨k + 1, by omega⟩
        exact (hbodd_false i).mpr hevi
      have hres := h i hi hbi
      have hgd : ps.getD i 0 = ps[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [hgd] at hres
      have hprod_eq : ({q ∈ s | ps[i]'hi ≤ q}).prod id = (ps.take (i + 1)).prod := by
        rw [hge_take i hi, List.prod_toFinset _ (htake_nodup i)]
        simp
      rw [hprod_eq]
      simpa using hres
  rw [upperRosserWeight]
  dsimp only
  by_cases hdvd : s.prod id ∣ q
  · simp only [hdvd, ↓reduceIte, hd_pf]
    by_cases hcond : s.prod id < D ∧
        ∀ i < ps.length, (!i.bodd) = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D
    · have hadm_t : UpperRosserAdmissible D (s.prod id) := hadm.mpr hcond.2
      have hcond' : s.prod id < D ∧
          ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
            ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
              (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < D := hcond
      rw [ite_cond_eq_true _ _ (eq_true ⟨hd_dvd, hcond.1, hadm_t⟩),
        ite_cond_eq_true _ _ (eq_true hcond')]
      simp only [mul_one]
    · have hnot : ¬ (s.prod id ∈ (ChenBridge.prodPrimesIco P₁ y).divisors ∧
          s.prod id < D ∧ UpperRosserAdmissible D (s.prod id)) := by
        rintro ⟨_, h1, h2⟩
        exact hcond ⟨h1, hadm.mp h2⟩
      have hcond' : ¬ (s.prod id < D ∧
          ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
            ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
              (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < D) := hcond
      rw [ite_cond_eq_false _ _ (eq_false hnot),
        ite_cond_eq_false _ _ (eq_false hcond')]
  · simp only [hdvd, ↓reduceIte, mul_zero, ite_self]

private lemma chen10_z_eq_z_chen (N : ℕ) : ChenBridge.chen10_z (2 * N) = z_chen N := by
  simp only [ChenBridge.chen10_z, z_chen, Nat.cast_mul, Nat.cast_ofNat]

private lemma task_z_eq_z_chen (N : ℕ) : Taske724d7d203de1af512de02c5_z (2 * N) = z_chen N := by
  simp only [Taske724d7d203de1af512de02c5_z, z_chen, Nat.cast_mul, Nat.cast_ofNat]

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (S.prod id) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro h
    exact hp.not_dvd_one (dvd_trans (dvd_mul_right p p) h)
  | @insert a t ha ih =>
    intro hdiv
    have hS_t : ∀ q ∈ t, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ha_pr : Nat.Prime a := hS a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, id_eq] at hdiv
    by_cases hpa : p = a
    · subst hpa
      have hd : p ∣ t.prod id := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdiv
      rcases hdvd_finset_prod_prime hp hd with ⟨r, hrt, hpr⟩
      rw [(Nat.prime_dvd_prime_iff_eq hp (hS_t r hrt)).mp hpr] at ha
      exact ha hrt
    · have hcop : Nat.Coprime (p * p) a :=
        (hp.coprime_iff_not_dvd.mpr fun h =>
          hpa ((Nat.prime_dvd_prime_iff_eq hp ha_pr).mp h)).mul_left
          (hp.coprime_iff_not_dvd.mpr fun h =>
            hpa ((Nat.prime_dvd_prime_iff_eq hp ha_pr).mp h))
      exact ih hS_t (hcop.dvd_of_dvd_mul_left hdiv)

private lemma upperRosser_divisors_ge_and_eq_one (P₁ y D q : ℕ)
    (hD1 : 1 < D) (hPD : ∀ p ∈ (Finset.Ico P₁ y).filter Nat.Prime, p < D) (_hqpos : 0 < q) :
    (0 : ℝ) ≤ (∑ d ∈ (ChenBridge.prodPrimesIco P₁ y).divisors,
        if d ∣ q then upperRosserWeight (ChenBridge.prodPrimesIco P₁ y) D d else 0) ∧
      ((∀ p ∈ (Finset.Ico P₁ y).filter Nat.Prime, ¬ p ∣ q) →
        (∑ d ∈ (ChenBridge.prodPrimesIco P₁ y).divisors,
          if d ∣ q then upperRosserWeight (ChenBridge.prodPrimesIco P₁ y) D d else 0) = 1) := by
  let P := ChenBridge.prodPrimesIco P₁ y
  have hP0 : P ≠ 0 := prodPrimesIco_ne_zero P₁ y
  have hS_pr : ∀ p ∈ (Finset.Ico P₁ y).filter Nat.Prime, Nat.Prime p :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hsq : Squarefree P := squarefree_prod_primes _ hS_pr
  have hpf : ∀ p ∈ P.primeFactors, p < D := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    rcases hdvd_finset_prod_prime hp_pr hp_dvd with ⟨r, hr, hpr⟩
    rw [(Nat.prime_dvd_prime_iff_eq hp_pr (hS_pr r hr)).mp hpr]
    exact hPD r hr
  have hcert := MathlibNt.SieveTheory.LinearSieve.upperRosserWeight_certificate hsq hP0 hD1 hpf
  let g := Nat.gcd q P
  have hgP : g ∣ P := Nat.gcd_dvd_right q P
  have hsum_eq : (∑ d ∈ P.divisors, if d ∣ q then upperRosserWeight P D d else 0) =
      ∑ d ∈ g.divisors, upperRosserWeight P D d := by
    have hsub : g.divisors ⊆ P.divisors := Nat.divisors_subset_of_dvd hP0 hgP
    have h1 : ∑ d ∈ P.divisors \ g.divisors, (if d ∣ q then upperRosserWeight P D d else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors] at hd
      have hnd : ¬ d ∣ q := fun hq => hd.2 ⟨Nat.dvd_gcd hq hd.1.1, ne_of_gt (Nat.pos_of_dvd_of_pos hgP (Nat.pos_of_ne_zero hP0))⟩
      simp [hnd]
    have h2 : ∑ d ∈ g.divisors, (if d ∣ q then upperRosserWeight P D d else 0) =
        ∑ d ∈ g.divisors, upperRosserWeight P D d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdq : d ∣ q := (Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left q P)
      simp [hdq]
    have hsplit : (∑ d ∈ P.divisors \ g.divisors,
          if d ∣ q then upperRosserWeight P D d else 0) +
        (∑ d ∈ g.divisors, if d ∣ q then upperRosserWeight P D d else 0) =
        ∑ d ∈ P.divisors, if d ∣ q then upperRosserWeight P D d else 0 := Finset.sum_sdiff hsub
    linarith
  have hge := MathlibNt.SieveTheory.LinearSieve.upperRosserWeight_divisor_sum hcert hgP
  refine ⟨?_, ?_⟩
  · rw [hsum_eq]
    have hind : (0 : ℝ) ≤ if g = 1 then 1 else 0 := by split_ifs <;> norm_num
    exact hind.trans hge
  · intro hrough
    have hg1 : g = 1 := by
      by_contra hne
      obtain ⟨p, hp_pr, hpg⟩ := Nat.exists_prime_and_dvd hne
      have hpq : p ∣ q := hpg.trans (Nat.gcd_dvd_left q P)
      have hpP : p ∣ P := hpg.trans hgP
      rcases hdvd_finset_prod_prime hp_pr hpP with ⟨r, hr, hpr⟩
      rw [(Nat.prime_dvd_prime_iff_eq hp_pr (hS_pr r hr)).mp hpr] at hpq
      exact hrough r hr hpq
    rw [hsum_eq, hg1, Nat.divisors_one, Finset.sum_singleton, upperRosserWeight]
    have h1_mem : 1 ∈ P.divisors := Nat.one_mem_divisors.mpr hP0
    have hadm1 : UpperRosserAdmissible D 1 := by
      simp [UpperRosserAdmissible, UpperRosserAdmissibleSet]
    simp [h1_mem, hD1, hadm1]

lemma B_U_nonneg (N n : ℕ) : 0 ≤ B_U N n := by
  have h := (brunU_part_sub_ind_lt_le (bpS N) n).1
  have hind : 0 ≤ ind_lt 5 (max 5 (Y_mid N)) n := by
    rw [ind_lt]; split_ifs <;> norm_num
  rw [B_U]
  linarith

lemma B_U_rough_eq_one {N n : ℕ} (h5 : 5 ≤ Y_mid N)
    (hrough : ∀ p ∈ (Finset.Ico 5 (max 5 (Y_mid N))).filter Nat.Prime, ¬ p ∣ n) :
    B_U N n = 1 := by
  have h := brunU_part_sub_ind_lt_le (bpS N) n
  have hind1 : ind_lt 5 (max 5 (Y_mid N)) n = 1 := by
    rw [ind_lt, max_eq_right h5]
    exact if_pos (by simpa [max_eq_right h5] using hrough)
  have hzero : ∀ i : (bpS N).ι,
      ErdosStraus.RoughEstimates.elementary ((bpS N).P i)
        (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * (bpS N).r i + 1) = 0 := by
    intro i
    rw [ErdosStraus.RoughEstimates.elementary]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_powersetCard] at hu
    have hne : u.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hpu⟩ := hne
    have hpP := hu.1 hpu
    have hpp := (bpS N).hprime i p hpP
    have hnd : ¬ p ∣ n := hrough p (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hpp.2.2.2, hpp.2.2.1⟩, hpp.1⟩)
    exact Finset.prod_eq_zero hpu (ite_cond_eq_false _ _ (eq_false hnd))
  have hsub0 : (∑ W ∈ Finset.univ.powerset with W.Nonempty,
      (∏ i ∈ W, ErdosStraus.RoughEstimates.elementary ((bpS N).P i)
        (fun q => if q ∣ n then (1 : ℝ) else 0) (2 * (bpS N).r i + 1)) *
        ∏ i ∈ Finset.univ \ W, ∏ p ∈ (bpS N).P i, (1 - if p ∣ n then (1 : ℝ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun W hW => ?_
    rw [Finset.mem_filter] at hW
    obtain ⟨i, hiW⟩ := hW.2
    rw [Finset.prod_eq_zero hiW (hzero i), zero_mul]
  rw [B_U]
  have h2 := h.2
  rw [hsub0] at h2
  linarith [h.1]

private lemma Dp_a2_bounds_ev :
    ∀ᶠ N : ℕ in atTop, ∀ p₁ ∈ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
      ChenBridge.chen10_z (2 * N) < ChenBridge.Dp_a2 (2 * N) p₁ ∧ 1 < ChenBridge.Dp_a2 (2 * N) p₁ := by
  filter_upwards [rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 3832 / 100000),
      rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_ge_atTop 10] with N hgap h16 hN10 p₁ hp₁
  rw [Finset.mem_filter, Finset.mem_Icc] at hp₁
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hp1_le : (p₁ : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
    refine (Nat.cast_le.mpr hp₁.1.2).trans ?_
    dsimp only [ChenBridge.P_cut_chen]
    rw [← hcast2N]
    exact Nat.floor_le (by positivity)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by
    have hz16r : (16 : ℝ) ≤ (ChenBridge.chen10_z (2 * N) : ℝ) := by
      rw [chen10_z_eq_z_chen]; exact h16.trans (Nat.le_ceil _)
    have : 16 ≤ p₁ := (by exact_mod_cast hz16r : 16 ≤ ChenBridge.chen10_z (2 * N)).trans hp₁.1.1
    exact_mod_cast (by omega : 0 < p₁)
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) := by
    rw [task_z_eq_z_chen]; exact Nat.le_ceil _
  have hz_s0 : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ≤
      (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 := by
    calc (2 * (N : ℝ)) ^ (496 / 1000 : ℝ)
        = ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ ChenBridge.chen_s0 := by
          rw [← Real.rpow_mul h2N_pos.le]; congr 1; norm_num [ChenBridge.chen_s0]
      _ ≤ (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 :=
          Real.rpow_le_rpow (by positivity) hz_ge (by norm_num [ChenBridge.chen_s0])
  have hdiv_ge : (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) ≤
      (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) := by
    have hexp_eq : (496 / 1000 : ℝ) + -(33268 / 100000 : ℝ) = 16332 / 100000 := by norm_num
    calc (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ)
        = (2 * (N : ℝ)) ^ ((496 / 1000 : ℝ) + -(33268 / 100000 : ℝ)) := by rw [hexp_eq]
      _ = (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) * ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))⁻¹ := by
          rw [Real.rpow_add h2N_pos, Real.rpow_neg h2N_pos.le]
      _ = (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) / (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
          (div_eq_mul_inv _ _).symm
      _ ≤ (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) :=
          div_le_div₀ (by positivity) hz_s0 hp1_pos hp1_le
  have hz_lt : (ChenBridge.chen10_z (2 * N) : ℝ) + 2 < (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) := by
    have hc : (ChenBridge.chen10_z (2 * N) : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := by
      rw [chen10_z_eq_z_chen]; exact Nat.ceil_lt_add_one (by positivity)
    have hmul : 4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) := by
      have hexp_eq : (3832 / 100000 : ℝ) + (1 / 8 : ℝ) = 16332 / 100000 := by norm_num
      calc 4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (3832 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hgap (by positivity)
        _ = (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) := by rw [← Real.rpow_add h2N_pos, hexp_eq]
    linarith
  have hz_lt_Dp : (ChenBridge.chen10_z (2 * N) : ℝ) < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
    dsimp only [ChenBridge.Dp_a2]
    have hfl := Nat.lt_floor_add_one ((Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ))
    linarith
  have hz_n : ChenBridge.chen10_z (2 * N) < ChenBridge.Dp_a2 (2 * N) p₁ := by exact_mod_cast hz_lt_Dp
  have hz16 : 16 ≤ ChenBridge.chen10_z (2 * N) := by
    rw [chen10_z_eq_z_chen]; exact_mod_cast (h16.trans (Nat.le_ceil _) : (16 : ℝ) ≤ z_chen N)
  exact ⟨hz_n, by omega⟩

private lemma A2_P1_set_partition (N : ℕ) (hN2 : 2 ≤ N) :
    ((Finset.range (A2_J N)).biUnion (A2_P1_set N)) =
      (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime ∧
    (Finset.range (A2_J N) : Set ℕ).PairwiseDisjoint (A2_P1_set N) := by
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have h2N1 : (1 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 < 2 * N)
  have hz_pos : 1 ≤ ChenBridge.chen10_z (2 * N) := by
    dsimp only [ChenBridge.chen10_z]; exact Nat.ceil_pos.mpr (by positivity)
  have hblk0 : A2_blk_lo N 0 = ChenBridge.chen10_z (2 * N) := by simp [A2_blk_lo]
  have hblk_mono : ∀ a b : ℕ, a ≤ b → A2_blk_lo N a ≤ A2_blk_lo N b := fun a b hab =>
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (by positivity))
  have hJ_pos : 0 < A2_J N := by dsimp [A2_J]; omega
  have hPcut_lt : ChenBridge.P_cut_chen N < A2_blk_lo N (A2_J N) := by
    have hlog_pos : 0 < Real.log (10001 / 10000 : ℝ) := Real.log_pos (by norm_num)
    have h1 : Real.log (2 * (N : ℝ) + 2) / Real.log (10001 / 10000 : ℝ) + 1 < (A2_J N : ℝ) := by
      dsimp only [A2_J]
      have hc := Nat.le_ceil (Real.log (2 * (N : ℝ) + 2) / Real.log (10001 / 10000 : ℝ))
      push_cast; linarith
    have hexp_lt : Real.log (2 * (N : ℝ) + 2) < (A2_J N : ℝ) * Real.log (10001 / 10000 : ℝ) :=
      (div_lt_iff₀ hlog_pos).mp (by linarith)
    have hpow_gt : 2 * (N : ℝ) + 2 < (10001 / 10000 : ℝ) ^ (A2_J N) := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow]; exact hexp_lt
    have hz1 : (1 : ℝ) ≤ (ChenBridge.chen10_z (2 * N) : ℝ) := by exact_mod_cast hz_pos
    have hmul : (10001 / 10000 : ℝ) ^ (A2_J N) ≤
        (ChenBridge.chen10_z (2 * N) : ℝ) * (10001 / 10000 : ℝ) ^ (A2_J N) :=
      le_mul_of_one_le_left (by positivity) hz1
    have hceil := Nat.le_ceil ((ChenBridge.chen10_z (2 * N) : ℝ) * (10001 / 10000 : ℝ) ^ (A2_J N))
    have hblk_gt : 2 * (N : ℝ) + 2 < (A2_blk_lo N (A2_J N) : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le hpow_gt hmul) hceil
    have hPcut_le : (ChenBridge.P_cut_chen N : ℝ) ≤ 2 * (N : ℝ) := by
      dsimp only [ChenBridge.P_cut_chen]
      have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (33268 / 100000 : ℝ))
      rw [hcast2N] at hfl
      exact hfl.trans ((Real.rpow_le_rpow_of_exponent_le h2N1.le (by norm_num : (33268 / 100000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast (by linarith : (ChenBridge.P_cut_chen N : ℝ) < (A2_blk_lo N (A2_J N) : ℝ))
  constructor
  · ext p₁
    simp only [Finset.mem_biUnion, Finset.mem_range, A2_P1_set, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨j, _, hmem, _⟩; exact hmem
    · intro hp₁
      let S := (Finset.range (A2_J N)).filter (fun j => p₁ < A2_blk_lo N (j + 1))
      have hSne : S.Nonempty := by
        refine ⟨A2_J N - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        rw [Nat.sub_add_cancel hJ_pos]
        exact Nat.lt_of_le_of_lt hp₁.1.2 hPcut_lt
      let j := S.min' hSne
      have hj_mem : j ∈ S := Finset.min'_mem S hSne
      rw [Finset.mem_filter, Finset.mem_range] at hj_mem
      have hlo : A2_blk_lo N j ≤ p₁ := by
        match hj_eq : j with
        | 0 => rw [hblk0]; exact hp₁.1.1
        | k + 1 =>
          by_contra! hlt
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩
          have hle : j ≤ k := Finset.min'_le S k hkS
          omega
      exact ⟨j, hj_mem.1, hp₁, hlo, hj_mem.2⟩
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p₁ hp₁ hp₂
    simp only [A2_P1_set, Finset.mem_filter] at hp₁ hp₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hblk_mono (j₁ + 1) j₂ hlt; omega
    · have := hblk_mono (j₂ + 1) j₁ hlt; omega

private lemma A2_rosser_val_bounds (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ (j : ℕ), j < A2_J N → ∀ p ∈ hiI N,
      (0 : ℝ) ≤ A2_rosser_val N j (p + 2) ∧
      ((∀ l ∈ (Finset.Ico 5 (z_chen N)).filter Nat.Prime, ¬ l ∣ p + 2) →
        A2_rosser_val N j (p + 2) =
          ∑ p₁ ∈ A2_P1_set N j, if p₁ ∣ p + 2 then (1 : ℝ) else 0) := by
  filter_upwards [Y_mid_ge_five_and_le_z, B_U_eq_Bset exps, Dp_a2_bounds_ev,
      eventually_ge_atTop 10] with N ⟨hY5, hYz, _⟩ hBU hDp _hN10 j _hj p hp
  have hp_pos : 0 < p + 2 := by omega
  have hP1_sub : A2_P1_set N j ⊆ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime :=
    fun p₁ hp₁ => (Finset.mem_filter.mp hp₁).1
  have hterm : ∀ p₁ ∈ A2_P1_set N j,
      (∑ d_b ∈ B_set N, w_U N d_b *
        ∑ s ∈ (A2_P_prime_set N j).powerset,
          have ps := s.sort (fun x1 x2 => x1 ≥ x2)
          if s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
              ∀ i < ps.length, (!i.bodd) = true →
                (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁ then
            (if Even s.card then (1 : ℝ) else -1) *
              (if (d_b * p₁) * s.prod id ∣ p + 2 then 1 else 0)
          else 0) =
      if p₁ ∣ p + 2 then
        B_U N ((p + 2) / p₁) *
          (∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j)).divisors,
            if d ∣ (p + 2) / p₁ then
              upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j))
                (ChenBridge.Dp_a2 (2 * N) p₁) d
            else 0)
      else 0 := by
    intro p₁ hp₁
    have hp1_mem := hP1_sub hp₁
    have hp1_pr : Nat.Prime p₁ := (Finset.mem_filter.mp hp1_mem).2
    by_cases hp1_dvd : p₁ ∣ p + 2
    · rw [if_pos hp1_dvd]
      let r := (p + 2) / p₁
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hp_pos hp1_dvd) hp1_pr.pos
      have hpr_eq : p + 2 = p₁ * r := (Nat.mul_div_cancel' hp1_dvd).symm
      have hd_dvd_iff : ∀ d_b ∈ B_set N, ∀ s ∈ (A2_P_prime_set N j).powerset,
          ((d_b * p₁) * s.prod id ∣ p + 2) ↔ (d_b ∣ r ∧ s.prod id ∣ r) := by
        intro d_b hd_b s hs
        rw [hpr_eq]
        have hd_mem := Finset.mem_filter.mp hd_b
        have hs_sub := Finset.mem_powerset.mp hs
        have hcop_db_s : Nat.Coprime d_b (s.prod id) := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne
          obtain ⟨q₀, hq_pr, hq_g⟩ := Nat.exists_prime_and_dvd hne
          have hqd : q₀ ∣ ChenBridge.prodPrimesIco 5 (max 5 (Y_mid N)) :=
            (hq_g.trans (Nat.gcd_dvd_left _ _)).trans hd_mem.2
          have hqs : q₀ ∣ s.prod id := hq_g.trans (Nat.gcd_dvd_right _ _)
          rcases hdvd_finset_prod_prime hq_pr hqd with ⟨a, ha, hqa⟩
          have ha_mem := Finset.mem_filter.mp ha
          have ha_eq : q₀ = a := (Nat.prime_dvd_prime_iff_eq hq_pr ha_mem.2).mp hqa
          have hq_lt : q₀ < max 5 (Y_mid N) := ha_eq ▸ (Finset.mem_Ico.mp ha_mem.1).2
          rcases hdvd_finset_prod_prime hq_pr hqs with ⟨b, hb, hqb⟩
          have hb_mem := Finset.mem_filter.mp (hs_sub hb)
          have hb_eq : q₀ = b := (Nat.prime_dvd_prime_iff_eq hq_pr hb_mem.2).mp hqb
          have hq_ge : max 5 (Y_mid N) ≤ q₀ := hb_eq ▸ (Finset.mem_Ico.mp hb_mem.1).1
          omega
        have hmul_eq : (d_b * p₁) * s.prod id = p₁ * (d_b * s.prod id) := by ring
        rw [hmul_eq, Nat.mul_dvd_mul_iff_left hp1_pr.pos]
        exact ⟨fun h => ⟨(dvd_mul_right d_b _).trans h, (dvd_mul_left _ d_b).trans h⟩,
          fun ⟨h1, h2⟩ => hcop_db_s.mul_dvd_of_dvd_of_dvd h1 h2⟩
      have hfactor : (∑ d_b ∈ B_set N, w_U N d_b *
          ∑ s ∈ (A2_P_prime_set N j).powerset,
            have ps := s.sort (fun x1 x2 => x1 ≥ x2)
            if s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
                ∀ i < ps.length, (!i.bodd) = true →
                  (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁ then
              (if Even s.card then (1 : ℝ) else -1) *
                (if (d_b * p₁) * s.prod id ∣ p + 2 then 1 else 0)
            else 0) =
          (∑ d_b ∈ B_set N, if d_b ∣ r then w_U N d_b else 0) *
          (∑ s ∈ (A2_P_prime_set N j).powerset,
            have ps := s.sort (fun x1 x2 => x1 ≥ x2)
            if s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
                ∀ i < ps.length, (!i.bodd) = true →
                  (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁ then
              (if Even s.card then (1 : ℝ) else -1) * (if s.prod id ∣ r then 1 else 0)
            else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d_b hd_b => ?_
        by_cases hdr : d_b ∣ r
        · rw [if_pos hdr]
          congr 1
          refine Finset.sum_congr rfl fun s hs => ?_
          dsimp only
          by_cases hcond : s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
              ∀ i < (s.sort fun x1 x2 => x1 ≥ x2).length, (!i.bodd) = true →
                ((s.sort fun x1 x2 => x1 ≥ x2).take (i + 1)).prod *
                  (s.sort fun x1 x2 => x1 ≥ x2).getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁
          · rw [if_pos hcond, if_pos hcond]
            by_cases hsd : s.prod id ∣ r
            · have hdp : (d_b * p₁) * s.prod id ∣ p + 2 := (hd_dvd_iff d_b hd_b s hs).mpr ⟨hdr, hsd⟩
              rw [if_pos hdp, if_pos hsd]
            · have hndp : ¬ (d_b * p₁) * s.prod id ∣ p + 2 := fun h => hsd ((hd_dvd_iff d_b hd_b s hs).mp h).2
              rw [if_neg hndp, if_neg hsd]
          · rw [if_neg hcond, if_neg hcond]
        · rw [if_neg hdr, zero_mul]
          have hs0 : (∑ s ∈ (A2_P_prime_set N j).powerset,
              have ps := s.sort (fun x1 x2 => x1 ≥ x2)
              if s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
                  ∀ i < ps.length, (!i.bodd) = true →
                    (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁ then
                (if Even s.card then (1 : ℝ) else -1) *
                  (if (d_b * p₁) * s.prod id ∣ p + 2 then 1 else 0)
              else 0) = 0 := Finset.sum_eq_zero fun s hs => by
            dsimp only
            have hnd : ¬ (d_b * p₁) * s.prod id ∣ p + 2 := fun h =>
              hdr ((hd_dvd_iff d_b hd_b s hs).mp h).1
            simp only [hnd, ↓reduceIte, mul_zero, ite_self]
          rw [hs0, mul_zero]
      rw [hfactor, ← hBU hr_pos]
      congr 1
      exact (prodPrimesIco_rosser_eq_powerset (max 5 (Y_mid N)) (A2_y_blk N j)
        (ChenBridge.Dp_a2 (2 * N) p₁) r (le_max_left 5 _)).symm
    · rw [if_neg hp1_dvd]
      refine Finset.sum_eq_zero fun d_b _ => ?_
      have hs0 : (∑ s ∈ (A2_P_prime_set N j).powerset,
          have ps := s.sort (fun x1 x2 => x1 ≥ x2)
          if s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
              ∀ i < ps.length, (!i.bodd) = true →
                (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁ then
            (if Even s.card then (1 : ℝ) else -1) *
              (if (d_b * p₁) * s.prod id ∣ p + 2 then 1 else 0)
          else 0) = 0 := Finset.sum_eq_zero fun s _ => by
        dsimp only
        have hnd : ¬ (d_b * p₁) * s.prod id ∣ p + 2 := fun h =>
          hp1_dvd (dvd_trans ⟨d_b * s.prod id, by ring⟩ h)
        simp only [hnd, ↓reduceIte, mul_zero, ite_self]
      rw [hs0, mul_zero]
  have hA2_eq : A2_rosser_val N j (p + 2) =
      ∑ p₁ ∈ A2_P1_set N j, if p₁ ∣ p + 2 then
        B_U N ((p + 2) / p₁) *
          (∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j)).divisors,
            if d ∣ (p + 2) / p₁ then
              upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j))
                (ChenBridge.Dp_a2 (2 * N) p₁) d
            else 0)
      else 0 := by
    rw [A2_rosser_val, ChenBridge.rosserSieveVal]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    simp only [↓reduceIte]
    exact hterm p₁ hp₁
  rw [hA2_eq]
  have hDp_p : ∀ p₁ ∈ A2_P1_set N j,
      (0 : ℝ) ≤ (if p₁ ∣ p + 2 then
        B_U N ((p + 2) / p₁) *
          (∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j)).divisors,
            if d ∣ (p + 2) / p₁ then
              upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j))
                (ChenBridge.Dp_a2 (2 * N) p₁) d
            else 0)
      else 0) := by
    intro p₁ hp₁
    split_ifs with hp1_dvd
    · obtain ⟨hzD, hD1⟩ := hDp p₁ (hP1_sub hp₁)
      have hy_lt_D : ∀ q ∈ (Finset.Ico (max 5 (Y_mid N)) (A2_y_blk N j)).filter Nat.Prime,
          q < ChenBridge.Dp_a2 (2 * N) p₁ := fun q hq =>
        Nat.lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
          ((A2_y_blk_le_z N j (by omega)).trans hzD.le)
      have hr_pos : 0 < (p + 2) / p₁ :=
        Nat.div_pos (Nat.le_of_dvd hp_pos hp1_dvd) (Finset.mem_filter.mp (hP1_sub hp₁)).2.pos
      exact mul_nonneg (B_U_nonneg N _) (upperRosser_divisors_ge_and_eq_one _ _ _ _ hD1 hy_lt_D hr_pos).1
    · norm_num
  refine ⟨Finset.sum_nonneg hDp_p, ?_⟩
  intro hrough
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  split_ifs with hp1_dvd
  · obtain ⟨hzD, hD1⟩ := hDp p₁ (hP1_sub hp₁)
    have hr_pos : 0 < (p + 2) / p₁ :=
      Nat.div_pos (Nat.le_of_dvd hp_pos hp1_dvd) (Finset.mem_filter.mp (hP1_sub hp₁)).2.pos
    have hr_dvd : (p + 2) / p₁ ∣ p + 2 := Nat.div_dvd_of_dvd hp1_dvd
    have hrough_B : ∀ l ∈ (Finset.Ico 5 (max 5 (Y_mid N))).filter Nat.Prime, ¬ l ∣ (p + 2) / p₁ := by
      intro l hl hd
      rw [Finset.mem_filter, Finset.mem_Ico, max_eq_right hY5] at hl
      exact hrough l (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl.1.1, by omega⟩, hl.2⟩) (hd.trans hr_dvd)
    have hrough_R : ∀ l ∈ (Finset.Ico (max 5 (Y_mid N)) (A2_y_blk N j)).filter Nat.Prime, ¬ l ∣ (p + 2) / p₁ := by
      intro l hl hd
      rw [Finset.mem_filter, Finset.mem_Ico, max_eq_right hY5] at hl
      have hy_le : A2_y_blk N j ≤ z_chen N := by
        rw [← chen10_z_eq_z_chen]; exact A2_y_blk_le_z N j (by omega)
      exact hrough l (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hY5.trans hl.1.1, by omega⟩, hl.2⟩) (hd.trans hr_dvd)
    have hy_lt_D : ∀ q ∈ (Finset.Ico (max 5 (Y_mid N)) (A2_y_blk N j)).filter Nat.Prime,
        q < ChenBridge.Dp_a2 (2 * N) p₁ := fun q hq =>
      Nat.lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
        ((A2_y_blk_le_z N j (by omega)).trans hzD.le)
    rw [B_U_rough_eq_one hY5 hrough_B,
      (upperRosser_divisors_ge_and_eq_one _ _ _ _ hD1 hy_lt_D hr_pos).2 hrough_R, mul_one]
  · rfl

lemma DM3_wM3_bounds_ev :
    ∀ᶠ N : ℕ in atTop,
      1 < D_M3' N ∧ w_M3' N < D_M3' N ∧
      max 5 (Y_mid N) ≤ N_cut N ∧ w_M3' N ≤ N_cut N ∧
      ChenBridge.chen10_z (2 * N) < ChenBridge.P_cut_chen N ∧
      ChenBridge.P_cut_chen N < ChenBridge.chen10_root (2 * N) ∧
      2 * N + 2 < (ChenBridge.chen10_root (2 * N) + 1) * (ChenBridge.chen10_root (2 * N) + 2) ^ 2 ∧
      2 * N + 2 < (ChenBridge.P_cut_chen N + 1) ^ 3 * ChenBridge.chen10_z (2 * N) ∧
      2 * N + 2 < (ChenBridge.P_cut_chen N + 1) ^ 4 ∧
      2 * N + 2 < ChenBridge.chen10_e3_V (ChenBridge.chen10_root (2 * N)) (ChenBridge.chen10_e3_K (2 * N)) ∧
      Z_cram N < z_chen N := by
  filter_upwards [Y_mid_ge_five_and_le_z, rpow_ev_ge_2c (1000000 : ℝ) (by norm_num : (0 : ℝ) < 1 / 100),
      log_le_rpow_ev (1 : ℝ) 10 (1 / 100 : ℝ) (by norm_num),
      rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_ge_atTop 100] with N ⟨hY5, hYz, _⟩ h1M hlogr h16 hN100
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h4_gap : ∀ {α : ℝ}, 1 / 10 ≤ α → (4 : ℝ) ≤ (2 * (N : ℝ)) ^ α := by
    intro α hα
    have h100 : (1000000 : ℝ) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
      calc (1000000 : ℝ) ^ 10 ≤ ((2 * (N : ℝ)) ^ (1 / 100 : ℝ)) ^ 10 := pow_le_pow_left₀ (by norm_num) h1M 10
        _ = (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; norm_num
    have h4lt : (4 : ℝ) ≤ (1000000 : ℝ) ^ 10 := by norm_num
    exact (h4lt.trans h100).trans (Real.rpow_le_rpow_of_exponent_le h2N1 hα)
  have hD_le : (D_M3' N : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
    dsimp only [D_M3']; exact Nat.floor_le (by positivity)
  have h2N_49 : (1000000 : ℝ) ^ 49 ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
    calc (1000000 : ℝ) ^ 49 ≤ ((2 * (N : ℝ)) ^ (1 / 100 : ℝ)) ^ 49 :=
          pow_le_pow_left₀ (by norm_num) h1M 49
      _ = (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
  have hD_gt_100 : (100 : ℝ) < (D_M3' N : ℝ) := by
    have hD_ge : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) - 1 < (D_M3' N : ℝ) := by
      dsimp only [D_M3']; linarith [Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))]
    have : (1000000 : ℝ) ≤ (1000000 : ℝ) ^ 49 := by norm_num
    linarith
  have hD_pos : (0 : ℝ) < (D_M3' N : ℝ) := by linarith
  have hw_lt_D : (w_M3' N : ℝ) < (D_M3' N : ℝ) := by
    dsimp only [w_M3']
    have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (D_M3' N : ℝ) ^ (2 / 3 : ℝ))
    have hD64 : (4 : ℝ) ^ (3 : ℝ) < (D_M3' N : ℝ) := by
      have : (4 : ℝ) ^ (3 : ℝ) = 64 := by norm_num
      linarith
    have h13 : (4 : ℝ) < (D_M3' N : ℝ) ^ (1 / 3 : ℝ) := by
      calc (4 : ℝ) = ((4 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ < (D_M3' N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_lt_rpow (by positivity) hD64 (by norm_num)
    have hmul : (D_M3' N : ℝ) ^ (2 / 3 : ℝ) * 4 < (D_M3' N : ℝ) := by
      have hpow : (D_M3' N : ℝ) ^ (2 / 3 : ℝ) * (D_M3' N : ℝ) ^ (1 / 3 : ℝ) = (D_M3' N : ℝ) := by
        rw [← Real.rpow_add hD_pos]; norm_num
      nlinarith [show (0 : ℝ) ≤ (D_M3' N : ℝ) ^ (2 / 3 : ℝ) by positivity]
    have hD23 : (1 : ℝ) ≤ (D_M3' N : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hNcut_ge : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) - 1 < (N_cut N : ℝ) := by
    dsimp only [N_cut]
    have hlog_pos : 0 < Real.log (2 * (N : ℝ)) ^ 10 :=
      pow_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))) 10
    have hlog_le' : Real.log (2 * (N : ℝ)) ^ 10 ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
      calc Real.log (2 * (N : ℝ)) ^ 10 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 10 :=
            pow_le_pow_left₀ (Real.log_nonneg h2N1) (by linarith) 10
        _ ≤ 1 * (Real.log (2 * (N : ℝ)) + 1) ^ 10 := by rw [one_mul]
        _ ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := hlogr
    have h1 : (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 100 : ℝ) ≤
        2 * (N : ℝ) / Real.log (2 * (N : ℝ)) ^ 10 :=
      div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le'
    have h2 : (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 100 : ℝ) = (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by
      have hexp : (1 : ℝ) + -(1 / 100 : ℝ) = 99 / 100 := by norm_num
      rw [div_eq_mul_inv, ← Real.rpow_neg h2N_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (2 * (N : ℝ))]
      rw [← Real.rpow_add h2N_pos, hexp]
    linarith [Nat.lt_floor_add_one (2 * (N : ℝ) / Real.log (2 * (N : ℝ)) ^ 10)]
  have hw_le_Ncut : w_M3' N ≤ N_cut N := by
    have hle1 : (w_M3' N : ℝ) < (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := hw_lt_D.trans_le hD_le
    have hle2 : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) - 1 := by
      have hexp : (490 / 1000 : ℝ) + 500 / 1000 = 99 / 100 := by norm_num
      have hmul : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) * 2 ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by
        calc (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) * 2
            ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (500 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith [h4_gap (by norm_num : (1 / 10 : ℝ) ≤ 500 / 1000)]) (by positivity)
          _ = (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add h2N_pos, hexp]
      have h1_49 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    exact_mod_cast (by linarith : (w_M3' N : ℝ) ≤ (N_cut N : ℝ))
  have hY_le_Ncut : max 5 (Y_mid N) ≤ N_cut N := by
    rw [max_eq_right hY5]
    have hYzR : (Y_mid N : ℝ) ≤ (z_chen N : ℝ) := by exact_mod_cast (by omega : Y_mid N ≤ z_chen N)
    have hz_ub : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h8_le : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) - 1 := by
      have hexp : (1 / 8 : ℝ) + 865 / 1000 = 99 / 100 := by norm_num
      have hmul : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * 2 ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by
        calc (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * 2
            ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (865 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith [h4_gap (by norm_num : (1 / 10 : ℝ) ≤ 865 / 1000)]) (by positivity)
          _ = (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add h2N_pos, hexp]
      linarith [h16]
    exact_mod_cast (by linarith : (Y_mid N : ℝ) ≤ (N_cut N : ℝ))
  have hz_lt_Pcut : ChenBridge.chen10_z (2 * N) < ChenBridge.P_cut_chen N := by
    have hz_ub : (ChenBridge.chen10_z (2 * N) : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := by
      rw [chen10_z_eq_z_chen]; exact Nat.ceil_lt_add_one (by positivity)
    have hPcut_lb : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) - 1 < (ChenBridge.P_cut_chen N : ℝ) := by
      dsimp only [ChenBridge.P_cut_chen]
      rw [← hcast2N]; linarith [Nat.lt_floor_add_one (((2 * N : ℕ) : ℝ) ^ (33268 / 100000 : ℝ))]
    have hexp : (1 / 8 : ℝ) + 20768 / 100000 = 33268 / 100000 := by norm_num
    have hgap : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * 2 ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
      calc (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * 2
          ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (20768 / 100000 : ℝ) :=
            mul_le_mul_of_nonneg_left (by linarith [h4_gap (by norm_num : (1 / 10 : ℝ) ≤ 20768 / 100000)]) (by positivity)
        _ = (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by rw [← Real.rpow_add h2N_pos, hexp]
    exact_mod_cast (by linarith : (ChenBridge.chen10_z (2 * N) : ℝ) < (ChenBridge.P_cut_chen N : ℝ))
  have hPcut_lt_root : ChenBridge.P_cut_chen N < ChenBridge.chen10_root (2 * N) := by
    have hP_ub : (ChenBridge.P_cut_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
      dsimp only [ChenBridge.P_cut_chen]; rw [← hcast2N]; exact Nat.floor_le (by positivity)
    have hroot_lb : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) - 1 < (ChenBridge.chen10_root (2 * N) : ℝ) := by
      dsimp only [ChenBridge.chen10_root]; rw [← hcast2N]; linarith [Nat.lt_floor_add_one (((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ))]
    have hexp : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (653 / 1000000 : ℝ) := by
      have h2_1M : (2 : ℝ) ^ (19 : ℝ) ≤ (1000000 : ℝ) := by norm_num
      have h2_r : (2 : ℝ) ≤ (1000000 : ℝ) ^ (1 / 19 : ℝ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (19 : ℝ)) ^ (1 / 19 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (1000000 : ℝ) ^ (1 / 19 : ℝ) := Real.rpow_le_rpow (by positivity) h2_1M (by norm_num)
      have h19e : (1000000 : ℝ) ^ (1 / 19 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1900 : ℝ) := by
        calc (1000000 : ℝ) ^ (1 / 19 : ℝ) ≤ ((2 * (N : ℝ)) ^ (1 / 100 : ℝ)) ^ (1 / 19 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) h1M (by norm_num)
          _ = (2 * (N : ℝ)) ^ (1 / 1900 : ℝ) := by rw [← Real.rpow_mul h2N_pos.le]; norm_num
      exact (h2_r.trans h19e).trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    have hexp2 : (33268 / 100000 : ℝ) + 653 / 1000000 = 333333 / 1000000 := by norm_num
    have hmul : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) * 2 ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
      calc (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) * 2
          ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (653 / 1000000 : ℝ) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (2 * (N : ℝ)) ^ (333333 / 1000000 : ℝ) := by rw [← Real.rpow_add h2N_pos, hexp2]
        _ ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hP1 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := h4_gap (by norm_num)
    exact_mod_cast (by linarith : (ChenBridge.P_cut_chen N : ℝ) < (ChenBridge.chen10_root (2 * N) : ℝ))
  have hroot_sqf_cube : 2 * N + 2 <
      (ChenBridge.chen10_root (2 * N) + 1) * (ChenBridge.chen10_root (2 * N) + 2) ^ 2 := by
    have h1 : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) < (ChenBridge.chen10_root (2 * N) : ℝ) + 1 := by
      dsimp only [ChenBridge.chen10_root]; rw [← hcast2N]; exact Nat.lt_floor_add_one _
    have hcub : 2 * (N : ℝ) < ((ChenBridge.chen10_root (2 * N) : ℝ) + 1) ^ 3 := by
      have : ((2 * (N : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 = 2 * (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; norm_num
      calc 2 * (N : ℝ) = ((2 * (N : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 := this.symm
        _ < ((ChenBridge.chen10_root (2 * N) : ℝ) + 1) ^ 3 :=
            pow_lt_pow_left₀ h1 (by positivity) (by decide)
    have hcub_n : 2 * N < (ChenBridge.chen10_root (2 * N) + 1) ^ 3 := by exact_mod_cast hcub
    have hroot_lb : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) - 1 < (ChenBridge.chen10_root (2 * N) : ℝ) := by
      dsimp only [ChenBridge.chen10_root]; rw [← hcast2N]; linarith [Nat.lt_floor_add_one (((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ))]
    have hroot1 : 1 ≤ ChenBridge.chen10_root (2 * N) := by
      have hgt2 : (2 : ℝ) < (ChenBridge.chen10_root (2 * N) : ℝ) := by
        linarith [h4_gap (by norm_num : (1 / 10 : ℝ) ≤ 1 / 3)]
      exact_mod_cast (by linarith : (1 : ℝ) ≤ ChenBridge.chen10_root (2 * N))
    nlinarith
  have hP_lb : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) < (ChenBridge.P_cut_chen N : ℝ) + 1 := by
    dsimp only [ChenBridge.P_cut_chen]; rw [← hcast2N]; exact Nat.lt_floor_add_one _
  have h2N2_4N : 2 * (N : ℝ) + 2 < 4 * (2 * (N : ℝ)) := by
    have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
    linarith
  have hPcut_z : 2 * N + 2 < (ChenBridge.P_cut_chen N + 1) ^ 3 * ChenBridge.chen10_z (2 * N) := by
    have hP3 : (2 * (N : ℝ)) ^ (99804 / 100000 : ℝ) < ((ChenBridge.P_cut_chen N : ℝ) + 1) ^ 3 := by
      have : ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ)) ^ 3 = (2 * (N : ℝ)) ^ (99804 / 100000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
      rw [← this]; exact pow_lt_pow_left₀ hP_lb (by positivity) (by decide)
    have hz_lb : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (ChenBridge.chen10_z (2 * N) : ℝ) := by
      rw [chen10_z_eq_z_chen]; exact Nat.le_ceil _
    have hexp1 : (99804 / 100000 : ℝ) + 1 / 8 = 112304 / 100000 := by norm_num
    have hmul : (2 * (N : ℝ)) ^ (112304 / 100000 : ℝ) <
        ((ChenBridge.P_cut_chen N : ℝ) + 1) ^ 3 * (ChenBridge.chen10_z (2 * N) : ℝ) := by
      calc (2 * (N : ℝ)) ^ (112304 / 100000 : ℝ)
          = (2 * (N : ℝ)) ^ (99804 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← hexp1, Real.rpow_add h2N_pos]
        _ < ((ChenBridge.P_cut_chen N : ℝ) + 1) ^ 3 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
            mul_lt_mul_of_pos_right hP3 (by positivity)
        _ ≤ ((ChenBridge.P_cut_chen N : ℝ) + 1) ^ 3 * (ChenBridge.chen10_z (2 * N) : ℝ) :=
            mul_le_mul_of_nonneg_left hz_lb (by positivity)
    have hexp2 : (12304 / 100000 : ℝ) + 1 = 112304 / 100000 := by norm_num
    have h4N : 4 * (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (112304 / 100000 : ℝ) := by
      calc 4 * (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (12304 / 100000 : ℝ) * (2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (h4_gap (by norm_num)) h2N_pos.le
        _ = (2 * (N : ℝ)) ^ (112304 / 100000 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (2 * (N : ℝ))]
            rw [← Real.rpow_add h2N_pos, hexp2]
    exact_mod_cast (h2N2_4N.trans (h4N.trans_lt hmul))
  have hPcut_4 : 2 * N + 2 < (ChenBridge.P_cut_chen N + 1) ^ 4 := by
    have hP4 : (2 * (N : ℝ)) ^ (133072 / 100000 : ℝ) < ((ChenBridge.P_cut_chen N : ℝ) + 1) ^ 4 := by
      have : ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ)) ^ 4 = (2 * (N : ℝ)) ^ (133072 / 100000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
      rw [← this]; exact pow_lt_pow_left₀ hP_lb (by positivity) (by decide)
    have hexp2 : (33072 / 100000 : ℝ) + 1 = 133072 / 100000 := by norm_num
    have h4N : 4 * (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (133072 / 100000 : ℝ) := by
      calc 4 * (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (33072 / 100000 : ℝ) * (2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (h4_gap (by norm_num)) h2N_pos.le
        _ = (2 * (N : ℝ)) ^ (133072 / 100000 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one (2 * (N : ℝ))]
            rw [← Real.rpow_add h2N_pos, hexp2]
    exact_mod_cast (h2N2_4N.trans (h4N.trans_lt hP4))
  have he3V : 2 * N + 2 < ChenBridge.chen10_e3_V (ChenBridge.chen10_root (2 * N)) (ChenBridge.chen10_e3_K (2 * N)) := by
    dsimp only [ChenBridge.chen10_e3_V, ChenBridge.chen10_e3_K]
    set K := ⌈Real.log (((2 * N : ℕ) : ℝ) + 2) / Real.log (201 / 200 : ℝ)⌉₊ + 1
    have hlogp : 0 < Real.log (201 / 200 : ℝ) := Real.log_pos (by norm_num)
    have hK_lt : Real.log (2 * (N : ℝ) + 2) < (K : ℝ) * Real.log (201 / 200 : ℝ) := by
      have hc := Nat.le_ceil (Real.log (((2 * N : ℕ) : ℝ) + 2) / Real.log (201 / 200 : ℝ))
      rw [hcast2N] at hc
      have hdiv : Real.log (2 * (N : ℝ) + 2) / Real.log (201 / 200 : ℝ) < (K : ℝ) := by
        dsimp only [K]; push_cast; linarith
      exact (div_lt_iff₀ hlogp).mp hdiv
    have hpow_gt : 2 * (N : ℝ) + 2 < (201 / 200 : ℝ) ^ K := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow]; exact hK_lt
    have hroot2 : (2 : ℝ) ≤ (ChenBridge.chen10_root (2 * N) : ℝ) := by
      have h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := h4_gap (by norm_num)
      rw [← hcast2N] at h4
      dsimp only [ChenBridge.chen10_root]
      linarith [Nat.lt_floor_add_one (((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ))]
    have hmul_gt : 2 * (N : ℝ) + 3 < (ChenBridge.chen10_root (2 * N) : ℝ) * (201 / 200 : ℝ) ^ K := by
      have h1 : 2 * (2 * (N : ℝ) + 2) < (ChenBridge.chen10_root (2 * N) : ℝ) * (201 / 200 : ℝ) ^ K :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hpow_gt (by positivity))
          (mul_le_mul_of_nonneg_right hroot2 (by positivity))
      have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      linarith
    have hfl := Nat.lt_floor_add_one ((ChenBridge.chen10_root (2 * N) : ℝ) * (201 / 200 : ℝ) ^ K)
    exact_mod_cast (by linarith : (2 * N + 2 : ℝ) < (⌊(ChenBridge.chen10_root (2 * N) : ℝ) * (201 / 200 : ℝ) ^ K⌋₊ : ℝ))
  have hZcram : Z_cram N < z_chen N := by
    have h1 : (Z_cram N : ℝ) < (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hexp : (20 / 10000 : ℝ) + 123 / 1000 = 1 / 8 := by norm_num
    have h2 : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) + 1 < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hmul : (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) * 2 ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
        calc (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) * 2
            ≤ (2 * (N : ℝ)) ^ (20 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (123 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith [h4_gap (by norm_num : (1 / 10 : ℝ) ≤ 123 / 1000)]) (by positivity)
          _ = (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by rw [← hexp, Real.rpow_add h2N_pos]
      linarith [h16]
    have hz_c : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
    exact_mod_cast (h1.trans (h2.trans_le hz_c))
  exact ⟨by exact_mod_cast (by linarith : (1 : ℝ) < D_M3' N),
    by exact_mod_cast hw_lt_D, hY_le_Ncut, hw_le_Ncut, hz_lt_Pcut, hPcut_lt_root,
    hroot_sqf_cube, hPcut_z, hPcut_4, he3V, hZcram⟩

noncomputable def w_M3_tail (N p : ℕ) : ℝ :=
  B_U N p *
    ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
      if d ∣ p then
        upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d
      else 0

private lemma w_M3_tail_bounds :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, 0 < p →
      (0 : ℝ) ≤ w_M3_tail N p ∧
      (p ∈ hiI N → Nat.Prime p → w_M3_tail N p = 1) := by
  filter_upwards [Y_mid_ge_five_and_le_z, DM3_wM3_bounds_ev] with N ⟨hY5, _, _⟩ hDM p hp
  rcases hDM with ⟨hD1, hw_lt_D, _hY_le, _hw_le, _⟩
  have hw_D : ∀ q ∈ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime,
      q < D_M3' N := fun q hq => Nat.lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2 hw_lt_D.le
  have hros := upperRosser_divisors_ge_and_eq_one (max 5 (Y_mid N)) (w_M3' N) (D_M3' N) p hD1 hw_D hp
  refine ⟨mul_nonneg (B_U_nonneg N p) hros.1, fun hp_hi hp_pr => ?_⟩
  have hNcut_lt : N_cut N < p := (Finset.mem_Ioc.mp hp_hi).1
  have hroughB : ∀ q ∈ (Finset.Ico 5 (max 5 (Y_mid N))).filter Nat.Prime, ¬ q ∣ p := by
    intro q hq hqp
    have hq_lt : q < max 5 (Y_mid N) := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
    have hq_pr := (Finset.mem_filter.mp hq).2
    rcases (hp_pr.eq_one_or_self_of_dvd q hqp) with h1 | rfl
    · exact absurd h1 hq_pr.ne_one
    · omega
  have hroughR : ∀ q ∈ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime, ¬ q ∣ p := by
    intro q hq hqp
    have hq_lt : q < w_M3' N := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
    have hq_pr := (Finset.mem_filter.mp hq).2
    rcases (hp_pr.eq_one_or_self_of_dvd q hqp) with h1 | rfl
    · exact absurd h1 hq_pr.ne_one
    · omega
  rw [w_M3_tail, B_U_rough_eq_one hY5 hroughB, hros.2 hroughR, mul_one]

private lemma tailSplit_core_nonneg :
    ∀ᶠ N : ℕ in atTop, ∀ c p : ℕ, 0 < p → 0 ≤ tailSplit_core N c p := by
  filter_upwards [w_M3_tail_bounds] with N hw c p hp
  rw [tailSplit_core]
  refine mul_nonneg (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_) (hw p hp).1
  by_cases hmn : m * n = p + 2
  · rw [if_pos hmn]
    refine mul_nonneg ?_ (by split_ifs <;> norm_num)
    dsimp only [ChenBridge.chen10_S2_tail_a]; split_ifs <;> norm_num
  · rw [if_neg hmn]

private lemma M3_core_nonneg :
    ∀ᶠ N : ℕ in atTop, ∀ c p : ℕ, 0 < p → 0 ≤ M3_core N c p := by
  filter_upwards [w_M3_tail_bounds] with N hw c p hp
  rw [M3_core]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => ?_) (hw p hp).1
  by_cases hmn : m * n = p + 2
  · rw [if_pos hmn]
    dsimp only [ChenBridge.chen10_e3_a, ChenBridge.chen10_e3_b]
    exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  · rw [if_neg hmn]

private lemma list_length_partition3 {α : Type*} (l : List α) (P1 P2 P3 : α → Prop)
    [DecidablePred P1] [DecidablePred P2] [DecidablePred P3]
    (hexh : ∀ x ∈ l, P1 x ∨ P2 x ∨ P3 x)
    (h12 : ∀ x ∈ l, P1 x → ¬ P2 x) (h13 : ∀ x ∈ l, P1 x → ¬ P3 x) (h23 : ∀ x ∈ l, P2 x → ¬ P3 x) :
    l.length = (l.filter (fun x => decide (P1 x))).length +
      (l.filter (fun x => decide (P2 x))).length +
      (l.filter (fun x => decide (P3 x))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => hexh x (List.mem_cons_of_mem a hx))
      (fun x hx => h12 x (List.mem_cons_of_mem a hx))
      (fun x hx => h13 x (List.mem_cons_of_mem a hx))
      (fun x hx => h23 x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.filter_cons]
    rcases hexh a List.mem_cons_self with h1 | h2 | h3
    · have ha2 := h12 a List.mem_cons_self h1
      have ha3 := h13 a List.mem_cons_self h1
      rw [if_pos (decide_eq_true h1), if_neg (by simp [ha2]), if_neg (by simp [ha3]), List.length_cons]
      omega
    · have ha1 : ¬ P1 a := fun h => h12 a List.mem_cons_self h h2
      have ha3 := h23 a List.mem_cons_self h2
      rw [if_neg (by simp [ha1]), if_pos (decide_eq_true h2), if_neg (by simp [ha3]), List.length_cons]
      omega
    · have ha1 : ¬ P1 a := fun h => h13 a List.mem_cons_self h h3
      have ha2 : ¬ P2 a := fun h => h23 a List.mem_cons_self h h3
      rw [if_neg (by simp [ha1]), if_neg (by simp [ha2]), if_pos (decide_eq_true h3), List.length_cons]
      omega

private lemma prod_list_dvd_prod_of_nodup_filter {l s : List ℕ} (hs : s.Nodup) (hl : l.Nodup)
    (hsub : ∀ x ∈ s, x ∈ l) : s.prod ∣ l.prod := by
  have hfin : s.toFinset ⊆ l.toFinset := fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  have hs_p : s.toFinset.prod id = s.prod := by simpa using List.prod_toFinset id hs
  have hl_p : l.toFinset.prod id = l.prod := by simpa using List.prod_toFinset id hl
  rw [← hs_p, ← hl_p]
  have heq : (l.toFinset \ s.toFinset).prod id * s.toFinset.prod id = l.toFinset.prod id :=
    Finset.prod_sdiff hfin
  exact ⟨(l.toFinset \ s.toFinset).prod id, by linarith⟩

private lemma prod_finset_ge_pow {s : Finset ℕ} {a : ℕ} (ha : ∀ x ∈ s, a ≤ x) :
    a ^ s.card ≤ s.prod id := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, id_eq, Nat.pow_succ, mul_comm]
    exact Nat.mul_le_mul (ha x (Finset.mem_insert_self x t))
      (ih (fun y hy => ha y (Finset.mem_insert_of_mem hy)))

private lemma chen10_tail_M3_comb (N c p : ℕ) (hN2 : 2 ≤ N)
    (hp_le : p ≤ 2 * N) (hs_pos : 0 < sOf c) (hs_eq : p + 2 = sOf c * ((p + 2) / sOf c))
    (hcop6 : Nat.Coprime ((p + 2) / sOf c) 6)
    (hrough : ∀ l ∈ (Finset.Ico 5 (z_chen N)).filter Nat.Prime, ¬ l ∣ p + 2)
    (hsqf : Squarefree ((p + 2) / sOf c)) (hlen3 : 3 ≤ ((p + 2) / sOf c).primeFactorsList.length)
    (hPcut_lt_root : ChenBridge.P_cut_chen N < ChenBridge.chen10_root (2 * N))
    (hroot_sqf_cube : 2 * N + 2 < (ChenBridge.chen10_root (2 * N) + 1) * (ChenBridge.chen10_root (2 * N) + 2) ^ 2)
    (hPcut_z : 2 * N + 2 < (ChenBridge.P_cut_chen N + 1) ^ 3 * ChenBridge.chen10_z (2 * N))
    (hPcut_4 : 2 * N + 2 < (ChenBridge.P_cut_chen N + 1) ^ 4)
    (he3V : 2 * N + 2 < ChenBridge.chen10_e3_V (ChenBridge.chen10_root (2 * N)) (ChenBridge.chen10_e3_K (2 * N))) :
    (2 : ℝ) ≤
      (∑ p₁ ∈ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
        if p₁ ∣ (p + 2) / sOf c then (1 : ℝ) else 0) +
      (∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
        if m * n = p + 2 then ChenBridge.chen10_S2_tail_a N m *
          if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
              ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃
          then (1 : ℝ) else 0 else 0) +
      (∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
        ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
          if m * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n else 0) := by
  set q := (p + 2) / sOf c
  have hcop6' : Nat.Coprime q 6 := hcop6
  have hs_dvd : sOf c ∣ p + 2 := ⟨q, hs_eq⟩
  have hq_dvd_p2 : q ∣ p + 2 := Nat.div_dvd_of_dvd hs_dvd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hs_dvd) hs_pos
  have hq_le : q ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
  have hnodup : q.primeFactorsList.Nodup := nodup_primeFactorsList_of_squarefree_2c hq_pos hsqf
  have hprod_q : q.primeFactorsList.prod = q := Nat.prod_primeFactorsList hq_pos.ne'
  have hmem_z : ∀ r ∈ q.primeFactorsList, ChenBridge.chen10_z (2 * N) ≤ r ∧ Nat.Prime r := by
    intro r hr
    have hr_pr := Nat.prime_of_mem_primeFactorsList hr
    have hr_q : r ∣ q := Nat.dvd_of_mem_primeFactorsList hr
    have hr_p2 : r ∣ p + 2 := hr_q.trans hq_dvd_p2
    have hr5 : 5 ≤ r := by
      have h2 : ¬ 2 ∣ r := fun h => by
        have hg : 2 ∣ Nat.gcd q 6 := Nat.dvd_gcd (h.trans hr_q) (by decide)
        rw [hcop6'] at hg; omega
      have h3 : ¬ 3 ∣ r := fun h => by
        have hg : 3 ∣ Nat.gcd q 6 := Nat.dvd_gcd (h.trans hr_q) (by decide)
        rw [hcop6'] at hg; omega
      have := hr_pr.two_le; omega
    have hrz : z_chen N ≤ r := by
      by_contra! hlt
      exact hrough r (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr5, hlt⟩, hr_pr⟩) hr_p2
    rw [chen10_z_eq_z_chen]
    exact ⟨hrz, hr_pr⟩
  set A2_cnt : ℝ := ∑ p₁ ∈ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
    if p₁ ∣ q then (1 : ℝ) else 0
  set tail_cnt : ℝ := ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
    if m * n = p + 2 then ChenBridge.chen10_S2_tail_a N m *
      if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
          ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃
      then (1 : ℝ) else 0 else 0
  set M3_cnt : ℝ := ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
    ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
      if m * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n else 0
  have hM3_nn : 0 ≤ M3_cnt := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by
    by_cases hmn : m * n = p + 2
    · rw [if_pos hmn]
      dsimp only [ChenBridge.chen10_e3_a, ChenBridge.chen10_e3_b]
      exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    · rw [if_neg hmn]
  let L_cut := q.primeFactorsList.filter (fun r => decide (r ≤ ChenBridge.P_cut_chen N))
  let L_mid := q.primeFactorsList.filter (fun r => decide (ChenBridge.P_cut_chen N < r ∧ r ≤ ChenBridge.chen10_root (2 * N)))
  let L_big := q.primeFactorsList.filter (fun r => decide (ChenBridge.chen10_root (2 * N) < r))
  have hpart_len : q.primeFactorsList.length = L_cut.length + L_mid.length + L_big.length :=
    list_length_partition3 q.primeFactorsList _ _ _
      (fun x _ => by
        by_cases h1 : x ≤ ChenBridge.P_cut_chen N
        · exact Or.inl h1
        · by_cases h2 : x ≤ ChenBridge.chen10_root (2 * N)
          · exact Or.inr (Or.inl ⟨by omega, h2⟩)
          · exact Or.inr (Or.inr (by omega)))
      (fun x _ h1 h2 => by omega) (fun x _ h1 h3 => by omega) (fun x _ h2 h3 => by omega)
  have hLcut_le : (L_cut.length : ℝ) ≤ A2_cnt := by
    have hnod_c : L_cut.Nodup := hnodup.filter _
    have hsub_c : L_cut.toFinset ⊆ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime := by
      intro r hr
      rw [List.mem_toFinset, List.mem_filter] at hr
      have hrz := hmem_z r hr.1
      have hrle : r ≤ ChenBridge.P_cut_chen N := by simpa using hr.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrz.1, hrle⟩, hrz.2⟩
    have hsum_s := Finset.sum_le_sum_of_subset_of_nonneg hsub_c
      (fun _ _ _ => by split_ifs <;> norm_num :
        ∀ x ∈ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
          x ∉ L_cut.toFinset → 0 ≤ if x ∣ q then (1 : ℝ) else 0)
    have hsum_c : (∑ p₁ ∈ L_cut.toFinset, if p₁ ∣ q then (1 : ℝ) else 0) = (L_cut.length : ℝ) := by
      have h1 : ∀ p₁ ∈ L_cut.toFinset, (if p₁ ∣ q then (1 : ℝ) else 0) = 1 := fun p₁ hp₁ => by
        rw [List.mem_toFinset, List.mem_filter] at hp₁
        exact if_pos (Nat.dvd_of_mem_primeFactorsList hp₁.1)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, List.toFinset_card_of_nodup hnod_c]
    linarith
  have hLbig_le2 : L_big.length ≤ 2 := by
    by_contra! h3
    have hnod_b : L_big.Nodup := hnodup.filter _
    have hbig_dvd : L_big.prod ∣ q := by
      rw [← hprod_q]
      exact prod_list_dvd_prod_of_nodup_filter hnod_b hnodup (fun x hx => (List.mem_filter.mp hx).1)
    have hbig_ge : (ChenBridge.chen10_root (2 * N) + 1) * (ChenBridge.chen10_root (2 * N) + 2) ^ 2 ≤ L_big.prod := by
      have hbp : L_big.toFinset.prod id = L_big.prod := by simpa using List.prod_toFinset id hnod_b
      rw [← hbp]
      have hcard_b : 3 ≤ L_big.toFinset.card := by
        rw [List.toFinset_card_of_nodup hnod_b]; exact h3
      have hall_gt : ∀ r ∈ L_big.toFinset, ChenBridge.chen10_root (2 * N) + 1 ≤ r := by
        intro r hr
        rw [List.mem_toFinset, List.mem_filter] at hr
        have : ChenBridge.chen10_root (2 * N) < r := by simpa using hr.2
        omega
      by_cases hmem1 : ChenBridge.chen10_root (2 * N) + 1 ∈ L_big.toFinset
      · set S' := L_big.toFinset.erase (ChenBridge.chen10_root (2 * N) + 1)
        have hS'_card : 2 ≤ S'.card := by
          have h1 := Finset.card_erase_add_one hmem1
          dsimp only [S']
          omega
        have hS'_gt : ∀ r ∈ S', ChenBridge.chen10_root (2 * N) + 2 ≤ r := fun r hr => by
          have hne := Finset.ne_of_mem_erase hr
          have hge := hall_gt r (Finset.erase_subset _ _ hr)
          omega
        have hprod_S' : (ChenBridge.chen10_root (2 * N) + 2) ^ 2 ≤ S'.prod id :=
          (Nat.pow_le_pow_right (by omega) hS'_card).trans (prod_finset_ge_pow hS'_gt)
        have hmul_b : L_big.toFinset.prod id = (ChenBridge.chen10_root (2 * N) + 1) * S'.prod id :=
          (Finset.mul_prod_erase L_big.toFinset id hmem1).symm
        rw [hmul_b]
        exact Nat.mul_le_mul_left _ hprod_S'
      · have hgt2 : ∀ r ∈ L_big.toFinset, ChenBridge.chen10_root (2 * N) + 2 ≤ r := fun r hr => by
          have hge := hall_gt r hr
          have hne : r ≠ ChenBridge.chen10_root (2 * N) + 1 := fun h => hmem1 (h ▸ hr)
          omega
        have h1 : (ChenBridge.chen10_root (2 * N) + 2) ^ 3 ≤ L_big.toFinset.prod id :=
          (Nat.pow_le_pow_right (by omega) hcard_b).trans (prod_finset_ge_pow hgt2)
        have hle_cb : (ChenBridge.chen10_root (2 * N) + 1) * (ChenBridge.chen10_root (2 * N) + 2) ^ 2 ≤
            (ChenBridge.chen10_root (2 * N) + 2) ^ 3 := by
          have hpow3 : (ChenBridge.chen10_root (2 * N) + 2) ^ 3 =
              (ChenBridge.chen10_root (2 * N) + 2) * (ChenBridge.chen10_root (2 * N) + 2) ^ 2 := by ring
          rw [hpow3]
          exact Nat.mul_le_mul_right ((ChenBridge.chen10_root (2 * N) + 2) ^ 2) (by omega)
        exact hle_cb.trans h1
    have hbig_le_q : L_big.prod ≤ q := Nat.le_of_dvd hq_pos hbig_dvd
    omega
  change (2 : ℝ) ≤ A2_cnt + tail_cnt + M3_cnt
  by_cases hLcut2 : 2 ≤ L_cut.length
  · have htail_nn : 0 ≤ tail_cnt := Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by
      by_cases hmn : m * n = p + 2
      · rw [if_pos hmn]
        refine mul_nonneg ?_ (by split_ifs <;> norm_num)
        dsimp only [ChenBridge.chen10_S2_tail_a]; split_ifs <;> norm_num
      · rw [if_neg hmn]
    have h1 : (2 : ℝ) ≤ (L_cut.length : ℝ) := by exact_mod_cast hLcut2
    linarith
  · have hLcut1 : L_cut.length ≤ 1 := by omega
    have hlen_eq3 : q.primeFactorsList.length = 3 := by
      by_contra hne3
      have hlen4 : 4 ≤ q.primeFactorsList.length := by omega
      let L_gt := q.primeFactorsList.filter (fun r => decide (ChenBridge.P_cut_chen N < r))
      have hpart2 : q.primeFactorsList.length = L_cut.length + L_gt.length := by
        have hp3 := list_length_partition3 q.primeFactorsList
          (fun r => r ≤ ChenBridge.P_cut_chen N) (fun r => ChenBridge.P_cut_chen N < r) (fun _ => False)
          (fun x _ => by
            by_cases h : x ≤ ChenBridge.P_cut_chen N
            · exact Or.inl h
            · exact Or.inr (Or.inl (by omega)))
          (fun x _ h1 h2 => by omega) (fun _ _ _ h => h) (fun _ _ _ h => h)
        have hemp : (q.primeFactorsList.filter (fun _ => decide False)).length = 0 := by simp
        rw [hemp, add_zero] at hp3
        exact hp3
      have hnod_gt : L_gt.Nodup := hnodup.filter _
      have hall_gt : ∀ r ∈ L_gt.toFinset, ChenBridge.P_cut_chen N + 1 ≤ r := by
        intro r hr
        rw [List.mem_toFinset, List.mem_filter] at hr
        have : ChenBridge.P_cut_chen N < r := by simpa using hr.2
        omega
      rcases Nat.eq_zero_or_pos L_cut.length with hc0 | hc1
      · have hgt4 : 4 ≤ L_gt.toFinset.card := by
          rw [List.toFinset_card_of_nodup hnod_gt]; omega
        have hdvd_gt : L_gt.toFinset.prod id ∣ q := by
          have hgp : L_gt.toFinset.prod id = L_gt.prod := by simpa using List.prod_toFinset id hnod_gt
          rw [hgp, ← hprod_q]
          exact prod_list_dvd_prod_of_nodup_filter hnod_gt hnodup (fun x hx => (List.mem_filter.mp hx).1)
        have hge4 : (ChenBridge.P_cut_chen N + 1) ^ 4 ≤ L_gt.toFinset.prod id :=
          (Nat.pow_le_pow_right (by omega) hgt4).trans (prod_finset_ge_pow hall_gt)
        have hle_q : L_gt.toFinset.prod id ≤ q := Nat.le_of_dvd hq_pos hdvd_gt
        omega
      · have hgt3 : 3 ≤ L_gt.toFinset.card := by
          rw [List.toFinset_card_of_nodup hnod_gt]; omega
        obtain ⟨a, ha_mem⟩ := List.exists_mem_of_ne_nil L_cut (List.length_pos_iff_ne_nil.mp hc1)
        have ha_mem' := List.mem_filter.mp ha_mem
        have ha_z : ChenBridge.chen10_z (2 * N) ≤ a := (hmem_z a ha_mem'.1).1
        have ha_not_gt : a ∉ L_gt.toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          intro h; have h1 : ChenBridge.P_cut_chen N < a := by simpa using h.2
          have h2 : a ≤ ChenBridge.P_cut_chen N := by simpa using ha_mem'.2
          omega
        have hsub_u : insert a L_gt.toFinset ⊆ q.primeFactorsList.toFinset := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxt
          · exact List.mem_toFinset.mpr ha_mem'.1
          · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hxt)).1
        have hprod_u : a * L_gt.toFinset.prod id ∣ q := by
          have heq : a * L_gt.toFinset.prod id = (insert a L_gt.toFinset).prod id :=
            (Finset.prod_insert (f := id) ha_not_gt).symm
          rw [heq]
          have hqp : q.primeFactorsList.toFinset.prod id = q := by
            have := List.prod_toFinset id hnodup
            simpa [hprod_q] using this
          have heq2 : (q.primeFactorsList.toFinset \ insert a L_gt.toFinset).prod id *
              (insert a L_gt.toFinset).prod id = q.primeFactorsList.toFinset.prod id :=
            Finset.prod_sdiff hsub_u
          rw [hqp] at heq2
          exact ⟨(q.primeFactorsList.toFinset \ insert a L_gt.toFinset).prod id, by linarith⟩
        have hge3 : (ChenBridge.P_cut_chen N + 1) ^ 3 ≤ L_gt.toFinset.prod id :=
          (Nat.pow_le_pow_right (by omega) hgt3).trans (prod_finset_ge_pow hall_gt)
        have hle_q : a * L_gt.toFinset.prod id ≤ q := Nat.le_of_dvd hq_pos hprod_u
        have hmul_gt : (ChenBridge.P_cut_chen N + 1) ^ 3 * ChenBridge.chen10_z (2 * N) ≤ a * L_gt.toFinset.prod id := by
          rw [mul_comm a]; exact Nat.mul_le_mul hge3 ha_z
        omega
    have htail_ge : (L_mid.length : ℝ) ≤ tail_cnt := by
      have hnod_m : L_mid.Nodup := hnodup.filter _
      have hroot_le_2N : ChenBridge.chen10_root (2 * N) ≤ 2 * N := by
        have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
        have hfl : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
          dsimp only [ChenBridge.chen10_root]; exact Nat.floor_le (by positivity)
        have hrp : ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
          push_cast; exact (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
        exact_mod_cast (hfl.trans hrp)
      have hsub_m : L_mid.toFinset ⊆ Finset.Ioc 0 (2 * N) := by
        intro m hm
        rw [List.mem_toFinset, List.mem_filter] at hm
        have hm_pos := (hmem_z m hm.1).2.pos
        have hm_bd : ChenBridge.P_cut_chen N < m ∧ m ≤ ChenBridge.chen10_root (2 * N) := by
          simpa using hm.2
        exact Finset.mem_Ioc.mpr ⟨hm_pos, hm_bd.2.trans hroot_le_2N⟩
      have hterm_m : ∀ m ∈ L_mid.toFinset,
          (1 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 (2 * N),
            if m * n = p + 2 then ChenBridge.chen10_S2_tail_a N m *
              if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
                  ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃
              then (1 : ℝ) else 0 else 0 := by
        intro m hm
        rw [List.mem_toFinset, List.mem_filter] at hm
        have hm_pr := (hmem_z m hm.1).2
        have hm_bd : ChenBridge.P_cut_chen N < m ∧ m ≤ ChenBridge.chen10_root (2 * N) := by
          simpa using hm.2
        have hm_2 : 2 ≤ m := hm_pr.two_le
        set rem := q.primeFactorsList.toFinset.erase m
        have hrem_card : rem.card = 2 := by
          have h1 := Finset.card_erase_add_one (List.mem_toFinset.mpr hm.1)
          have hcard3 : q.primeFactorsList.toFinset.card = 3 := by
            rw [List.toFinset_card_of_nodup hnodup]; exact hlen_eq3
          dsimp only [rem]
          omega
        obtain ⟨a, b, hab_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
        have ha_rem : a ∈ rem := hrem_eq ▸ Finset.mem_insert_self a {b}
        have hb_rem : b ∈ rem := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have ha_pf : a ∈ q.primeFactorsList := List.mem_toFinset.mp (Finset.erase_subset _ _ ha_rem)
        have hb_pf : b ∈ q.primeFactorsList := List.mem_toFinset.mp (Finset.erase_subset _ _ hb_rem)
        have ha_z := hmem_z a ha_pf
        have hb_z := hmem_z b hb_pf
        have hq_eq : q = m * (a * b) := by
          have h1 := (Finset.mul_prod_erase q.primeFactorsList.toFinset id (List.mem_toFinset.mpr hm.1)).symm
          have hqp : q.primeFactorsList.toFinset.prod id = q := by
            have := List.prod_toFinset id hnodup; simpa [hprod_q] using this
          rw [hqp] at h1
          have hrem_p : rem.prod id = a * b := by
            rw [hrem_eq]; exact Finset.prod_pair hab_ne
          rw [hrem_p] at h1
          exact h1
        let n0 := sOf c * (a * b)
        have hn0_pos : 0 < n0 := Nat.mul_pos hs_pos (Nat.mul_pos ha_z.2.pos hb_z.2.pos)
        have hmn0 : m * n0 = p + 2 := by
          calc m * n0 = sOf c * (m * (a * b)) := by ring
            _ = sOf c * q := by rw [hq_eq]
            _ = p + 2 := hs_eq.symm
        have hn0_le : n0 ≤ 2 * N := by
          have hle1 : 2 * n0 ≤ p + 2 := hmn0 ▸ Nat.mul_le_mul_right n0 hm_2
          omega
        have hn0_mem : n0 ∈ Finset.Ioc 0 (2 * N) := Finset.mem_Ioc.mpr ⟨hn0_pos, hn0_le⟩
        let fn : ℕ → ℝ := fun n =>
          if m * n = p + 2 then ChenBridge.chen10_S2_tail_a N m *
            if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
                ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃
            then (1 : ℝ) else 0 else 0
        have hfn_nn : ∀ n, 0 ≤ fn n := fun n => by
          dsimp only [fn]
          by_cases hmn : m * n = p + 2
          · rw [if_pos hmn]
            refine mul_nonneg ?_ (by split_ifs <;> norm_num)
            dsimp only [ChenBridge.chen10_S2_tail_a]; split_ifs <;> norm_num
          · rw [if_neg hmn]
        have hsingle : fn n0 ≤ ∑ n ∈ Finset.Ioc 0 (2 * N), fn n :=
          Finset.single_le_sum (fun n _ => hfn_nn n) hn0_mem
        have ha_ta : ChenBridge.chen10_S2_tail_a N m = 1 := by
          dsimp only [ChenBridge.chen10_S2_tail_a]
          exact if_pos ⟨hm_pr, hm_bd.1, hm_bd.2⟩
        have hn0_div : n0 / sOf c = a * b := Nat.mul_div_cancel_left _ hs_pos
        have hb_tb : sOf c ∣ n0 ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
            ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n0 / sOf c = p₂ * p₃ := by
          refine ⟨dvd_mul_right _ _, ?_⟩
          rcases lt_or_gt_of_ne hab_ne with hlt | hlt
          · exact ⟨a, b, ha_z.2, hb_z.2, ha_z.1, hlt, hn0_div⟩
          · exact ⟨b, a, hb_z.2, ha_z.2, hb_z.1, hlt, by rw [hn0_div, mul_comm]⟩
        have hfn0 : fn n0 = 1 := by
          dsimp only [fn]; rw [if_pos hmn0, ha_ta, if_pos hb_tb, one_mul]
        rw [hfn0] at hsingle
        exact hsingle
      let fm : ℕ → ℝ := fun m => ∑ n ∈ Finset.Ioc 0 (2 * N),
        if m * n = p + 2 then ChenBridge.chen10_S2_tail_a N m *
          if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
              ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃
          then (1 : ℝ) else 0 else 0
      have hfm_nn : ∀ m, 0 ≤ fm m := fun m => Finset.sum_nonneg fun n _ => by
        by_cases hmn : m * n = p + 2
        · rw [if_pos hmn]
          refine mul_nonneg ?_ (by split_ifs <;> norm_num)
          dsimp only [ChenBridge.chen10_S2_tail_a]; split_ifs <;> norm_num
        · rw [if_neg hmn]
      have hsum_m1 : (∑ m ∈ L_mid.toFinset, fm m) ≤ tail_cnt :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_m (fun m _ _ => hfm_nn m)
      have hsum_m2 : (L_mid.length : ℝ) ≤ ∑ m ∈ L_mid.toFinset, fm m := by
        calc (L_mid.length : ℝ) = ∑ _m ∈ L_mid.toFinset, (1 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup hnod_m]
          _ ≤ ∑ m ∈ L_mid.toFinset, fm m := Finset.sum_le_sum hterm_m
      exact hsum_m2.trans hsum_m1
    have hM3_ge : (if L_big.length = 2 then (1 : ℝ) else 0) ≤ M3_cnt := by
      by_cases hb2 : L_big.length = 2
      · rw [if_pos hb2]
        have hnod_b : L_big.Nodup := hnodup.filter _
        have hcard_b : L_big.toFinset.card = 2 := by rw [List.toFinset_card_of_nodup hnod_b]; exact hb2
        obtain ⟨a, b, hab_ne, hLbig_eq⟩ := Finset.card_eq_two.mp hcard_b
        let L_sm := q.primeFactorsList.filter (fun r => decide (r ≤ ChenBridge.chen10_root (2 * N)))
        have hpart_sb : q.primeFactorsList.length = L_sm.length + L_big.length := by
          have hp3 := list_length_partition3 q.primeFactorsList
            (fun r => r ≤ ChenBridge.chen10_root (2 * N)) (fun r => ChenBridge.chen10_root (2 * N) < r) (fun _ => False)
            (fun x _ => by
              by_cases h : x ≤ ChenBridge.chen10_root (2 * N)
              · exact Or.inl h
              · exact Or.inr (Or.inl (by omega)))
            (fun x _ h1 h2 => by omega) (fun _ _ _ h => h) (fun _ _ _ h => h)
          have hemp : (q.primeFactorsList.filter (fun _ => decide False)).length = 0 := by simp
          rw [hemp, add_zero] at hp3
          exact hp3
        have hsm1 : L_sm.length = 1 := by omega
        obtain ⟨p₁, hp1_eq⟩ := List.length_eq_one_iff.mp hsm1
        have hp1_mem : p₁ ∈ L_sm := hp1_eq ▸ by simp
        have hp1_pf : p₁ ∈ q.primeFactorsList := (List.mem_filter.mp hp1_mem).1
        have hp1_bd : p₁ ≤ ChenBridge.chen10_root (2 * N) := by simpa using (List.mem_filter.mp hp1_mem).2
        have hp1_z := hmem_z p₁ hp1_pf
        have ha_mem : a ∈ L_big := List.mem_toFinset.mp (hLbig_eq ▸ Finset.mem_insert_self a {b})
        have hb_mem : b ∈ L_big := List.mem_toFinset.mp (hLbig_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have ha_pf := (List.mem_filter.mp ha_mem).1
        have hb_pf := (List.mem_filter.mp hb_mem).1
        have ha_gt : ChenBridge.chen10_root (2 * N) < a := by simpa using (List.mem_filter.mp ha_mem).2
        have hb_gt : ChenBridge.chen10_root (2 * N) < b := by simpa using (List.mem_filter.mp hb_mem).2
        have ha_z := hmem_z a ha_pf
        have hb_z := hmem_z b hb_pf
        let p₂ := min a b
        let p₃ := max a b
        have hp2_lt_p3 : p₂ < p₃ := min_lt_max.mpr hab_ne
        have hp2_gt : ChenBridge.chen10_root (2 * N) < p₂ := lt_min ha_gt hb_gt
        have hp2_pr : Nat.Prime p₂ := by
          rcases le_total a b with h | h
          · simp only [p₂, min_eq_left h]; exact ha_z.2
          · simp only [p₂, min_eq_right h]; exact hb_z.2
        have hp3_pr : Nat.Prime p₃ := by
          rcases le_total a b with h | h
          · simp only [p₃, max_eq_right h]; exact hb_z.2
          · simp only [p₃, max_eq_left h]; exact ha_z.2
        have hp23_eq : p₂ * p₃ = a * b := min_mul_max a b
        have hsm_disj : p₁ ∉ L_big.toFinset := by
          intro h; have := List.mem_filter.mp (List.mem_toFinset.mp h)
          have : ChenBridge.chen10_root (2 * N) < p₁ := by simpa using this.2
          omega
        have hunion : insert p₁ L_big.toFinset = q.primeFactorsList.toFinset := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact List.mem_toFinset.mpr hp1_pf
            · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hxb)).1
          · rw [Finset.card_insert_of_notMem hsm_disj, hcard_b, List.toFinset_card_of_nodup hnodup, hlen_eq3]
        have hq_eq : q = p₁ * (p₂ * p₃) := by
          have h1 : L_big.toFinset.prod id = a * b := by
            rw [hLbig_eq]; exact Finset.prod_pair hab_ne
          have h2 : (insert p₁ L_big.toFinset).prod id = p₁ * L_big.toFinset.prod id :=
            Finset.prod_insert hsm_disj
          have hqp : q.primeFactorsList.toFinset.prod id = q := by
            have := List.prod_toFinset id hnodup; simpa [hprod_q] using this
          rw [← hunion, h2, h1, ← hp23_eq] at hqp
          exact hqp.symm
        let root := ChenBridge.chen10_root (2 * N)
        have hp2_le_V : p₂ < ChenBridge.chen10_e3_V root (ChenBridge.chen10_e3_K (2 * N)) := by
          have hp2_le_q : p₂ ≤ q := by
            have h13 : 0 < p₁ * p₃ := Nat.mul_pos hp1_z.2.pos hp3_pr.pos
            calc p₂ ≤ p₂ * (p₁ * p₃) := Nat.le_mul_of_pos_right p₂ h13
              _ = q := by rw [hq_eq]; ring
          exact hp2_le_q.trans_lt (Nat.lt_of_le_of_lt hq_le he3V)
        let Sk := (Finset.range (ChenBridge.chen10_e3_K (2 * N))).filter
          (fun k => p₂ ≤ ChenBridge.chen10_e3_V root (k + 1))
        have hK_pos : 0 < ChenBridge.chen10_e3_K (2 * N) := by dsimp [ChenBridge.chen10_e3_K]; omega
        have hSk_ne : Sk.Nonempty := ⟨ChenBridge.chen10_e3_K (2 * N) - 1,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
            rw [Nat.sub_add_cancel hK_pos]; exact hp2_le_V.le⟩⟩
        let k0 := Sk.min' hSk_ne
        have hk0_mem := Finset.mem_filter.mp (Finset.min'_mem Sk hSk_ne)
        have hk0_lt : k0 < ChenBridge.chen10_e3_K (2 * N) := Finset.mem_range.mp hk0_mem.1
        have hk0_hi : p₂ ≤ ChenBridge.chen10_e3_V root (k0 + 1) := hk0_mem.2
        have hk0_lo : ChenBridge.chen10_e3_V root k0 < p₂ := by
          match hk0 : k0 with
          | 0 => dsimp only [ChenBridge.chen10_e3_V]; simpa using hp2_gt
          | j + 1 =>
            by_contra! hle
            have hj_mem : j ∈ Sk := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
            have hmin_le : k0 ≤ j := Finset.min'_le Sk j hj_mem
            rw [hk0] at hmin_le; omega
        let m0 := p₁ * p₂
        let n0 := sOf c * p₃
        have hm0_pos : 0 < m0 := Nat.mul_pos hp1_z.2.pos hp2_pr.pos
        have hn0_pos : 0 < n0 := Nat.mul_pos hs_pos hp3_pr.pos
        have hmn0 : m0 * n0 = p + 2 := by
          calc m0 * n0 = sOf c * (p₁ * (p₂ * p₃)) := by ring
            _ = sOf c * q := by rw [hq_eq]
            _ = p + 2 := hs_eq.symm
        have hm0_le : m0 ≤ 2 * N := by
          have hn0_ge2 : 2 ≤ n0 := by
            calc 2 = 1 * 2 := rfl
              _ ≤ sOf c * p₃ := Nat.mul_le_mul hs_pos hp3_pr.two_le
          have hle1 : m0 * 2 ≤ p + 2 := hmn0 ▸ Nat.mul_le_mul_left m0 hn0_ge2
          omega
        have hn0_le : n0 ≤ 2 * N := by
          have hm0_ge4 : 2 ≤ m0 := by
            calc 2 ≤ p₂ := hp2_pr.two_le
              _ = 1 * p₂ := (one_mul p₂).symm
              _ ≤ p₁ * p₂ := Nat.mul_le_mul_right p₂ hp1_z.2.pos
          have hle1 : 2 * n0 ≤ p + 2 := hmn0 ▸ Nat.mul_le_mul_right n0 hm0_ge4
          omega
        have ha_e3 : ChenBridge.chen10_e3_a (2 * N) k0 m0 = 1 := by
          dsimp only [ChenBridge.chen10_e3_a]
          exact if_pos ⟨p₁, p₂, hp1_z.2, hp2_pr, hp1_z.1, hp1_bd, hk0_lo, hk0_hi, rfl⟩
        have hb_e3 : ChenBridge.chen10_e3_b (2 * N) c k0 n0 = 1 := by
          dsimp only [ChenBridge.chen10_e3_b]
          rw [Nat.mul_div_cancel_left _ hs_pos]
          exact if_pos ⟨dvd_mul_right _ _, hp3_pr,
            max_lt (hp2_gt.trans hp2_lt_p3) (hk0_lo.trans hp2_lt_p3)⟩
        let fk : ℕ → ℝ := fun k =>
          ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
            if m * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n else 0
        let fm : ℕ → ℝ := fun m => ∑ n ∈ Finset.Ioc 0 (2 * N),
          if m * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k0 m * ChenBridge.chen10_e3_b (2 * N) c k0 n else 0
        let fn : ℕ → ℝ := fun n =>
          if m0 * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k0 m0 * ChenBridge.chen10_e3_b (2 * N) c k0 n else 0
        have hfn_nn : ∀ n, 0 ≤ fn n := fun n => by
          dsimp only [fn]
          by_cases hmn : m0 * n = p + 2
          · rw [if_pos hmn]; dsimp only [ChenBridge.chen10_e3_a, ChenBridge.chen10_e3_b]
            exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
          · rw [if_neg hmn]
        have hfm_nn : ∀ k m, 0 ≤ ∑ n ∈ Finset.Ioc 0 (2 * N),
            if m * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n else 0 :=
          fun k m => Finset.sum_nonneg fun n _ => by
            by_cases hmn : m * n = p + 2
            · rw [if_pos hmn]; dsimp only [ChenBridge.chen10_e3_a, ChenBridge.chen10_e3_b]
              exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
            · rw [if_neg hmn]
        have hsingle : fk k0 ≤ M3_cnt :=
          Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun m _ => hfm_nn k m) (Finset.mem_range.mpr hk0_lt)
        have hsingle2 : fm m0 ≤ fk k0 :=
          Finset.single_le_sum (fun m _ => hfm_nn k0 m) (Finset.mem_Ioc.mpr ⟨hm0_pos, hm0_le⟩)
        have hsingle3 : fn n0 ≤ fm m0 :=
          Finset.single_le_sum (fun n _ => hfn_nn n) (Finset.mem_Ioc.mpr ⟨hn0_pos, hn0_le⟩)
        have hfn0 : fn n0 = 1 := by
          dsimp only [fn]; rw [if_pos hmn0, ha_e3, hb_e3, one_mul]
        rw [hfn0] at hsingle3
        exact hsingle3.trans (hsingle2.trans hsingle)
      · rw [if_neg hb2]; exact hM3_nn
    have hnat : 2 ≤ L_cut.length + L_mid.length + (if L_big.length = 2 then 1 else 0) := by
      split_ifs <;> omega
    have hR : (2 : ℝ) ≤ (L_cut.length : ℝ) + (L_mid.length : ℝ) +
        (if L_big.length = 2 then (1 : ℝ) else 0) := by
      exact_mod_cast hnat
    linarith

lemma W_sieved_le_F_chen (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ p : ℕ,
      W_sieved N c p ≤ F_chen N c p := by
  filter_upwards [hiI_subset_winI, Y_mid_ge_five_and_le_z, B_U_mul_R_L_add_diff_le,
      A2_rosser_val_bounds exps, DM3_wM3_bounds_ev,
      w_M3_tail_bounds, tailSplit_core_nonneg, M3_core_nonneg,
      rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_ge_atTop 100] with N hsub ⟨hY5, _, _⟩ hBUR hA2 hDM hwM3 htail_nn hM3_nn h16 hN100 c hc p
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  by_cases hbase : p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p
  · rcases hbase with ⟨hp_hi, hp_mod, hp_pr⟩
    have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp_hi).1; omega
    have hp_2N : p ≤ 2 * N := (Finset.mem_Ioc.mp hp_hi).2
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hp_pos) (by exact_mod_cast hp_2N)
    have hA2_nn : 0 ≤ A2_sieved N c p := by
      rw [A2_sieved, if_pos ⟨hp_hi, hp_mod, hp_pr⟩]
      exact mul_nonneg (mul_nonneg hlogp_nn hmn_nn)
        (Finset.sum_nonneg fun j hj => (hA2 j (Finset.mem_range.mp hj) p hp_hi).1)
    have htail_s_nn : 0 ≤ tailSplit_sieved N c p := by
      rw [tailSplit_sieved, if_pos ⟨hp_hi, hp_mod⟩]
      exact mul_nonneg (mul_nonneg hlog2N_nn hmn_nn) (htail_nn c p hp_pos)
    have hM3_s_nn : 0 ≤ M3_sieved N c p := by
      rw [M3_sieved, if_pos ⟨hp_hi, hp_mod⟩]
      exact mul_nonneg (mul_nonneg hlog2N_nn hmn_nn) (hM3_nn c p hp_pos)
    have hA1_ub_rough : A1_only N c p ≤ Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) * ind_lt 5 (z_chen N) (p + 2) := by
      rw [A1_only, if_pos ⟨hp_hi, hp_mod, hp_pr⟩]
      exact mul_le_mul_of_nonneg_left (hBUR (by omega : 0 < p + 2)) (mul_nonneg hlogp_nn hmn_nn)
    by_cases hrough : ∀ l ∈ (Finset.Ico 5 (z_chen N)).filter Nat.Prime, ¬ l ∣ p + 2
    · have hA1_le_pm : A1_only N c p ≤ Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) := by
        have hind1 : ind_lt 5 (z_chen N) (p + 2) = 1 := by
          rw [ind_lt, if_pos hrough]
        rw [hind1, mul_one] at hA1_ub_rough
        exact hA1_ub_rough
      by_cases hsqf : Squarefree ((p + 2) / sOf c)
      · have hs_props := sOf_c_props c hc p hp_mod
        have hs_pos : 0 < sOf c := hs_props.2.2
        have hcop6 := coprime6_of_R18_strip hc hp_mod
        have hSq0 : SqErr N c p = 0 := by
          rw [SqErr]
          exact if_neg (fun h => h.2.2.2.1 hsqf)
        by_cases hchen : chenStar p
        · have hwin : p ∈ winI N := hsub hp_hi
          have hZc : ∀ r ∈ primes5 (Z_cram N), ¬ r ∣ p + 2 := by
            intro r hr
            rw [primes5, Finset.mem_filter, Finset.mem_Icc] at hr
            exact hrough r (Finset.mem_filter.mpr
              ⟨Finset.mem_Ico.mpr ⟨hr.1.1, hr.1.2.trans_lt hDM.2.2.2.2.2.2.2.2.2.2⟩, hr.2⟩)
          have hF : F_chen N c p = Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) := by
            rw [F_chen, if_pos ⟨hwin, hp_mod, hchen, hZc⟩]
          have hA1_le_F : A1_only N c p ≤ F_chen N c p :=
            hA1_le_pm.trans (hF ▸ mul_le_mul_of_nonneg_right hlogp_le hmn_nn)
          rw [W_sieved, hSq0]
          linarith
        · rcases hDM with ⟨_hD1, _hw_lt_D, _hY_le_cut, _hw_le_cut, _hz_lt_Pcut, hPcut_lt_root,
              hroot_sqf_cube, hPcut_z, hPcut_4, he3V, _hZcram⟩
          have hp3 : 3 < p := by have := (Finset.mem_Ioc.mp hp_hi).1; omega
          have hs_div3 : sOf c = if 3 ∣ p + 2 then 3 else 1 := by
            have hmod : p % 18 = c % 18 := hp_mod
            have hc' := hc
            rw [R18] at hc'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
            rcases hc' with rfl | rfl | rfl | rfl | rfl
            · have hdiv : ∃ k, p = 18 * k + 1 := ⟨p / 18, by omega⟩
              rcases hdiv with ⟨k, rfl⟩
              have : sOf 1 = 3 := by norm_num [sOf]
              rw [this, if_pos ⟨6 * k + 1, by ring⟩]
            · have hdiv : ∃ k, p = 18 * k + 5 := ⟨p / 18, by omega⟩
              rcases hdiv with ⟨k, rfl⟩
              have : sOf 5 = 1 := by norm_num [sOf]
              rw [this, if_neg (fun ⟨m, hm⟩ => by omega)]
            · have hdiv : ∃ k, p = 18 * k + 11 := ⟨p / 18, by omega⟩
              rcases hdiv with ⟨k, rfl⟩
              have : sOf 11 = 1 := by norm_num [sOf]
              rw [this, if_neg (fun ⟨m, hm⟩ => by omega)]
            · have hdiv : ∃ k, p = 18 * k + 13 := ⟨p / 18, by omega⟩
              rcases hdiv with ⟨k, rfl⟩
              have : sOf 13 = 3 := by norm_num [sOf]
              rw [this, if_pos ⟨6 * k + 5, by ring⟩]
            · have hdiv : ∃ k, p = 18 * k + 17 := ⟨p / 18, by omega⟩
              rcases hdiv with ⟨k, rfl⟩
              have : sOf 17 = 1 := by norm_num [sOf]
              rw [this, if_neg (fun ⟨m, hm⟩ => by omega)]
          have hlen3 : 3 ≤ ((p + 2) / sOf c).primeFactorsList.length := by
            by_contra! hle2
            apply hchen
            refine ⟨hp3, hp_pr, hcop6.2, ?_⟩
            rw [← hs_div3]
            omega
          have hF_nn : 0 ≤ F_chen N c p := by
            rw [F_chen]; split_ifs
            · exact mul_nonneg hlog2N_nn hmn_nn
            · norm_num
          have hA2_eq : A2_sieved N c p = Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) *
              ∑ p₁ ∈ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
                if p₁ ∣ (p + 2) / sOf c then (1 : ℝ) else 0 := by
            rw [A2_sieved, if_pos ⟨hp_hi, hp_mod, hp_pr⟩]
            congr 1
            have hpart := A2_P1_set_partition N (by omega)
            calc ∑ j ∈ Finset.range (A2_J N), A2_rosser_val N j (p + 2)
                = ∑ j ∈ Finset.range (A2_J N), ∑ p₁ ∈ A2_P1_set N j, if p₁ ∣ p + 2 then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun j hj => (hA2 j (Finset.mem_range.mp hj) p hp_hi).2 hrough
              _ = ∑ p₁ ∈ (Finset.range (A2_J N)).biUnion (A2_P1_set N), if p₁ ∣ p + 2 then (1 : ℝ) else 0 :=
                  (Finset.sum_biUnion hpart.2).symm
              _ = _ := by
                  rw [hpart.1]
                  refine Finset.sum_congr rfl fun p₁ hp1 => ?_
                  have hp1_pr := (Finset.mem_filter.mp hp1).2
                  have hp1_ge : ChenBridge.chen10_z (2 * N) ≤ p₁ :=
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).1
                  have hz16N : 16 ≤ ChenBridge.chen10_z (2 * N) := by
                    rw [chen10_z_eq_z_chen]; exact_mod_cast (h16.trans (Nat.le_ceil _) : (16 : ℝ) ≤ z_chen N)
                  have hcop_s : Nat.Coprime p₁ (sOf c) := by
                    dsimp only [sOf]; split_ifs
                    · exact hp1_pr.coprime_iff_not_dvd.mpr fun h => by
                        have := Nat.le_of_dvd (by decide) h; omega
                    · exact Nat.coprime_one_right p₁
                  have hdvd_eq : p₁ ∣ p + 2 ↔ p₁ ∣ (p + 2) / sOf c := by
                    constructor
                    · intro hd; rw [hs_props.1] at hd; exact hcop_s.dvd_of_dvd_mul_left hd
                    · intro hd; rw [hs_props.1]; exact dvd_mul_of_dvd_right hd _
                  simp only [hdvd_eq]
          set A2_cnt : ℝ := ∑ p₁ ∈ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
            if p₁ ∣ (p + 2) / sOf c then (1 : ℝ) else 0
          set tail_cnt : ℝ := ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
            if m * n = p + 2 then ChenBridge.chen10_S2_tail_a N m *
              if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
                  ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃
              then (1 : ℝ) else 0 else 0
          set M3_cnt : ℝ := ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
            ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
              if m * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n else 0
          have hw1 : w_M3_tail N p = 1 := (hwM3 p hp_pos).2 hp_hi hp_pr
          have htail_eq : tailSplit_sieved N c p = Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * tail_cnt := by
            rw [tailSplit_sieved, if_pos ⟨hp_hi, hp_mod⟩, tailSplit_core]
            change Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * (tail_cnt * w_M3_tail N p) = _
            rw [hw1, mul_one]
          have hM3_eq : M3_sieved N c p = Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * M3_cnt := by
            rw [M3_sieved, if_pos ⟨hp_hi, hp_mod⟩, M3_core]
            change Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) *
              ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
                (∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
                  if m * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n else 0) *
                w_M3_tail N p = _
            congr 1; refine Finset.sum_congr rfl fun _ _ => by rw [hw1, mul_one]
          have htail_cnt_nn : 0 ≤ tail_cnt := Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by
            by_cases hmn : m * n = p + 2
            · rw [if_pos hmn]
              refine mul_nonneg ?_ (by split_ifs <;> norm_num)
              dsimp only [ChenBridge.chen10_S2_tail_a]; split_ifs <;> norm_num
            · rw [if_neg hmn]
          have hM3_cnt_nn : 0 ≤ M3_cnt := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => by
            by_cases hmn : m * n = p + 2
            · rw [if_pos hmn]
              dsimp only [ChenBridge.chen10_e3_a, ChenBridge.chen10_e3_b]
              exact mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
            · rw [if_neg hmn]
          have hcomb := chen10_tail_M3_comb N c p (by omega) hp_2N hs_pos hs_props.1 hcop6.1 hrough hsqf hlen3
            hPcut_lt_root hroot_sqf_cube hPcut_z hPcut_4 he3V
          have htail_ge' : Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) * tail_cnt ≤ tailSplit_sieved N c p := by
            rw [htail_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlogp_le hmn_nn) htail_cnt_nn
          have hM3_ge' : Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) * M3_cnt ≤ M3_sieved N c p := by
            rw [hM3_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlogp_le hmn_nn) hM3_cnt_nn
          have hcomb2 : Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) * (1 - 1 / 2 * A2_cnt - 1 / 2 * tail_cnt - 1 / 2 * M3_cnt) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlogp_nn hmn_nn) (by linarith)
          rw [W_sieved, hA2_eq, hSq0]
          change A1_only N c p - 1 / 2 * (Real.log (p : ℝ) * modelNorm5 (z_chen N - 1) * A2_cnt) -
              1 / 2 * tailSplit_sieved N c p - 1 / 2 * M3_sieved N c p - 0 ≤ F_chen N c p
          linarith
      · have hSq : SqErr N c p = Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) := by
          rw [SqErr, if_pos ⟨hp_hi, hp_mod, hp_pr, hsqf, hrough⟩]
        have hF_nn : 0 ≤ F_chen N c p := by
          rw [F_chen]; split_ifs; exact mul_nonneg hlog2N_nn hmn_nn; norm_num
        have hA1_le2 : A1_only N c p ≤ Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) :=
          hA1_le_pm.trans (mul_le_mul_of_nonneg_right hlogp_le hmn_nn)
        rw [W_sieved, hSq]
        linarith
    · have hind0 : ind_lt 5 (z_chen N) (p + 2) = 0 := by
        rw [ind_lt, if_neg hrough]
      have hA1_le0 : A1_only N c p ≤ 0 := by rw [hind0, mul_zero] at hA1_ub_rough; exact hA1_ub_rough
      have hSq_nn : 0 ≤ SqErr N c p := by
        rw [SqErr]; split_ifs; exact mul_nonneg hlog2N_nn hmn_nn; norm_num
      have hF_nn : 0 ≤ F_chen N c p := by
        rw [F_chen]; split_ifs; exact mul_nonneg hlog2N_nn hmn_nn; norm_num
      rw [W_sieved]
      linarith
  · have hF_nn : 0 ≤ F_chen N c p := by
      rw [F_chen]; split_ifs; exact mul_nonneg hlog2N_nn hmn_nn; norm_num
    have hA1_0 : A1_only N c p = 0 := by rw [A1_only, if_neg hbase]
    have hA2_0 : A2_sieved N c p = 0 := by rw [A2_sieved, if_neg hbase]
    have hSq_0 : SqErr N c p = 0 := by
      rw [SqErr]; exact if_neg (fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩)
    have htail_s_nn : 0 ≤ tailSplit_sieved N c p := by
      rw [tailSplit_sieved]
      split_ifs with h
      · have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp h.1).1; omega
        exact mul_nonneg (mul_nonneg hlog2N_nn hmn_nn) (htail_nn c p hp_pos)
      · norm_num
    have hM3_s_nn : 0 ≤ M3_sieved N c p := by
      rw [M3_sieved]
      split_ifs with h
      · have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp h.1).1; omega
        exact mul_nonneg (mul_nonneg hlog2N_nn hmn_nn) (hM3_nn c p hp_pos)
      · norm_num
    rw [W_sieved, hA1_0, hA2_0, hSq_0]
    linarith

end Stage2CPointwise

/-! ## Part 2: `A₂_sieved` Fourier Error Bound and Cut Density Upper Bound -/

section Stage2CA2Bounds

noncomputable def R_A2_blk (N j : ℕ) : ℝ :=
  ∑ p₁ ∈ A2_P1_set N j,
    (1 / ((p₁ : ℝ) - 1)) *
      @BoundingSieve.mainSum (ChenBridge.totientSieve (max 5 (Y_mid N)) (A2_y_blk N j) (le_max_left _ _))
        (upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j))
          (ChenBridge.Dp_a2 (2 * N) p₁))

noncomputable def R_A2_cut (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (A2_J N), R_A2_blk N j

noncomputable def Surr_A2 (N c p : ℕ) : ℝ :=
  modelNorm5 (z_chen N - 1) * R_A2_cut N * G₂_w N c (w_U N) p

private lemma capacity_of_not_bodd_prefix (D : ℕ) (l : List ℕ)
    (hsort : List.Pairwise (fun x1 x2 => x1 ≥ x2) l)
    (hpos : ∀ p ∈ l, 1 ≤ p)
    (hstep : ∀ i < l.length, (!i.bodd) = true →
      (List.take (i + 1) l).prod * l.getD i 0 ^ 2 < D) :
    ∀ k ≤ l.length, ChenBridge.capacity id D (List.take k l).prod (List.drop k l) := by
  have hrem : ∀ m k, l.length - k = m → k ≤ l.length →
      ChenBridge.capacity id D (List.take k l).prod (List.drop k l) := by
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
      rw [List.drop_eq_getElem_cons hkl, ChenBridge.capacity.eq_def]
      dsimp only
      have hstep_k : (List.take k l).prod * id l[k] ^ 2 ≤ D := by
        rw [id_eq]
        by_cases hkb : (!k.bodd) = true
        · have hsub := hstep k hkl hkb
          have htake := List.take_succ_eq_append_getElem hkl
          have hp1 : 1 ≤ l[k] := hpos l[k] (List.getElem_mem hkl)
          have hle1 : (List.take k l).prod ≤ (List.take (k + 1) l).prod := by
            rw [htake, List.prod_append, List.prod_singleton]
            exact Nat.le_mul_of_pos_right _ hp1
          have hget : l.getD k 0 = l[k] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
          rw [hget] at hsub
          exact le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right _ hle1) hsub)
        · have hk0 : 0 < k := by
            by_contra h0
            have hk_eq : k = 0 := by omega
            subst hk_eq
            simp at hkb
          have hk1 : k - 1 < l.length := by omega
          have hb1 : (!(k - 1).bodd) = true := by
            have h1 : k.bodd = true := by simpa using hkb
            have hk_odd : ¬Even k := (bodd_true_iff_not_even k).mp h1
            have hk1_even : Even (k - 1) := by
              rcases Nat.even_or_odd k with hk_e | ⟨t, rfl⟩
              · exact absurd hk_e hk_odd
              · exact ⟨t, by omega⟩
            have : (k - 1).bodd = false := by
              by_contra hbt
              have htrue : (k - 1).bodd = true := by
                cases h : (k - 1).bodd <;> simp_all
              exact (bodd_true_iff_not_even (k - 1)).mp htrue hk1_even
            simp [this]
          have hsub := hstep (k - 1) hk1 hb1
          have htake1 : List.take (k - 1 + 1) l = List.take k l := by congr 1; omega
          have hge : l[k - 1] ≥ l[k] := List.pairwise_iff_getElem.mp hsort (k - 1) k hk1 hkl (by omega)
          have hsq_le : l[k] ^ 2 ≤ l[k - 1] ^ 2 := Nat.pow_le_pow_left hge 2
          have hget : l.getD (k - 1) 0 = l[k - 1] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
          rw [htake1, hget] at hsub
          exact le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hsq_le) hsub)
      refine ⟨hstep_k, ?_⟩
      have htake_next : (List.take k l).prod * id l[k] = (List.take (k + 1) l).prod := by
        rw [id_eq, List.take_succ_eq_append_getElem hkl, List.prod_append, List.prod_singleton]
      rw [htake_next]
      exact ih (k + 1) (by omega) (by omega)
  intro k hk
  exact hrem (l.length - k) k rfl hk

private lemma A2_rosser_capacity :
    ∀ᶠ N : ℕ in atTop, ∀ j < A2_J N,
      ∀ s ∈ (A2_P_prime_set N j).powerset, ∀ p₁ ∈ A2_P1_set N j,
        s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ →
        (let ps := s.sort (fun x1 x2 => x1 ≥ x2)
         ∀ i < ps.length, (!i.bodd) = true →
           (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁) →
        s.card ≤ 20000 ∧ ChenBridge.capacity id (ChenBridge.Dp_a2 (2 * N) p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2)) := by
  filter_upwards [Y_mid_ge_five_and_le_z, D_ros_bounds_ev,
      rpow_ev_ge_2c (1 : ℝ) (by norm_num : (0 : ℝ) < 55 / 1000000),
      rpow_ev_ge_2c (2 : ℝ) (by norm_num : (0 : ℝ) < 604 / 1000),
      eventually_ge_atTop 100] with N ⟨hY5, _hYz, _⟩ hDros _hrp h2_le _hN100 j _hj s hs p₁ hp₁ hsD hstep
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hp1_mem : p₁ ∈ (Finset.Icc (ChenBridge.chen10_z (2 * N)) (ChenBridge.P_cut_chen N)).filter Nat.Prime :=
    (Finset.mem_filter.mp hp₁).1
  have hp1_z : ChenBridge.chen10_z (2 * N) ≤ p₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1_mem).1).1
  have hDp_le_Dros : ChenBridge.Dp_a2 (2 * N) p₁ ≤ D_ros N := by
    have hz_eq : Taske724d7d203de1af512de02c5_z (2 * N) = ChenBridge.chen10_z (2 * N) := by
      rw [task_z_eq_z_chen, chen10_z_eq_z_chen]
    have hz_pos : (0 : ℝ) < (ChenBridge.chen10_z (2 * N) : ℝ) := by
      have : 1 ≤ ChenBridge.chen10_z (2 * N) := by dsimp [ChenBridge.chen10_z]; exact Nat.ceil_pos.mpr (by positivity)
      exact_mod_cast this
    have hdiv_le : (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) ≤
        (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 / (ChenBridge.chen10_z (2 * N) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hz_pos (by exact_mod_cast hp1_z)
    have hdiv_le2 : (Taske724d7d203de1af512de02c5_z (2 * N) : ℝ) ^ ChenBridge.chen_s0 /
        (ChenBridge.chen10_z (2 * N) : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 := by
      rw [hz_eq, chen10_z_eq_z_chen]
      exact div_le_self (by positivity) (by
        have : 1 ≤ ChenBridge.chen10_z (2 * N) := by dsimp [ChenBridge.chen10_z]; exact Nat.ceil_pos.mpr (by positivity)
        rw [chen10_z_eq_z_chen] at this; exact_mod_cast this)
    have hfl_dp : (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 :=
      (Nat.floor_le (by positivity)).trans (hdiv_le.trans hdiv_le2)
    have hD_ge : (z_chen N : ℝ) ^ ChenBridge.chen_s0 - 1 < (D_ros N : ℝ) := by
      dsimp only [D_ros, ChenBridge.chen_s0]
      have : (z_chen N : ℝ) ^ (496 / 125 : ℝ) ≤ ⌈(z_chen N : ℝ) ^ (496 / 125 : ℝ)⌉₊ := Nat.le_ceil _
      linarith
    have hD_le : (z_chen N : ℝ) ^ ChenBridge.chen_s0 ≤ (D_ros N : ℝ) := by
      dsimp only [D_ros, ChenBridge.chen_s0]; exact Nat.le_ceil _
    exact_mod_cast hfl_dp.trans hD_le
  have hs_sub := Finset.mem_powerset.mp hs
  have hs_geY : ∀ x ∈ s, Y_mid N ≤ x := fun x hx => by
    have hx' := Finset.mem_Ico.mp (Finset.mem_filter.mp (hs_sub hx)).1
    exact (le_max_right 5 (Y_mid N)).trans hx'.1
  have hY_ge2 : 2 ≤ Y_mid N := by omega
  have hcard : s.card ≤ 20000 := by
    have hY_r : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := by
      dsimp only [Y_mid]; exact Nat.le_ceil _
    have hpow_le : (Y_mid N : ℝ) ^ s.card ≤ ((s.prod id : ℕ) : ℝ) := by
      have : (Y_mid N) ^ s.card ≤ s.prod id := prod_finset_ge_pow hs_geY
      exact_mod_cast this
    have hs_lt : ((s.prod id : ℕ) : ℝ) < 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast hsD.trans_le hDp_le_Dros) hDros.2.2.1
    have hpow_n : (2 * (N : ℝ)) ^ ((55 / 1000000 : ℝ) * s.card) ≤ (Y_mid N : ℝ) ^ s.card := by
      rw [Real.rpow_mul h2N_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hY_r _
    by_contra hgt
    have hs_gt : 20001 ≤ s.card := by omega
    have hexp_ge : (11 / 10 : ℝ) ≤ (55 / 1000000 : ℝ) * (s.card : ℝ) := by
      have : (20001 : ℝ) ≤ s.card := by exact_mod_cast hs_gt
      linarith
    have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have h2N_large : 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (11 / 10 : ℝ) := by
      calc 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (604 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = (2 * (N : ℝ)) ^ (11 / 10 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
    have hmono := Real.rpow_le_rpow_of_exponent_le h2N1 hexp_ge
    linarith [hpow_n, hpow_le, hs_lt, h2N_large, hmono]
  refine ⟨hcard, ?_⟩
  let ps := s.sort (fun x1 x2 => x1 ≥ x2)
  have hsort : List.Pairwise (fun x1 x2 => x1 ≥ x2) ps := s.pairwise_sort (fun x1 x2 => x1 ≥ x2)
  have hpos : ∀ q ∈ ps, 1 ≤ q := fun q hq => by
    have hqs : q ∈ s := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mp hq
    exact le_trans (by omega) (hs_geY q hqs)
  have hcap := capacity_of_not_bodd_prefix (ChenBridge.Dp_a2 (2 * N) p₁) ps hsort hpos hstep 0 (Nat.zero_le _)
  simpa using hcap

private lemma mainSum_upperRosser_eq_powerset (P₁ y D : ℕ) (hP1 : 5 ≤ P₁) (_hD1 : 1 < D) :
    @BoundingSieve.mainSum (ChenBridge.totientSieve P₁ y hP1)
        (upperRosserWeight (ChenBridge.prodPrimesIco P₁ y) D) =
      ∑ s ∈ ((Finset.Ico P₁ y).filter Nat.Prime).powerset,
        have ps := s.sort (fun x1 x2 => x1 ≥ x2)
        if s.prod id < D ∧
            ∀ i < ps.length, (!i.bodd) = true →
              (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D then
          (if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ)
        else 0 := by
  let P_prime := (Finset.Ico P₁ y).filter Nat.Prime
  let P := ChenBridge.prodPrimesIco P₁ y
  have hP0 : P ≠ 0 := prodPrimesIco_ne_zero P₁ y
  have hP_prime : ∀ p ∈ P_prime, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have himg : P.divisors = P_prime.powerset.image (fun s => s.prod id) :=
    divisors_prodPrimesIco_eq_image P₁ y
  have hinj : Set.InjOn (fun s : Finset ℕ => s.prod id) (P_prime.powerset : Set (Finset ℕ)) :=
    powerset_prod_injOn P_prime hP_prime
  unfold BoundingSieve.mainSum ChenBridge.totientSieve ChenBridge.totientNu
  dsimp only
  change ∑ d ∈ P.divisors, upperRosserWeight P D d * (if d = 0 then 0 else 1 / (d.totient : ℝ)) = _
  rw [himg, Finset.sum_image (fun s₁ hs₁ s₂ hs₂ he => hinj hs₁ hs₂ he)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_sub : s ⊆ P_prime := Finset.mem_powerset.mp hs
  have hs_prod_pos : 0 < s.prod id :=
    Finset.prod_pos fun p hp => (hP_prime p (hs_sub hp)).pos
  have hs_prod_dvd : s.prod id ∣ P := by
    have hmem : s.prod id ∈ P.divisors := himg ▸ Finset.mem_image_of_mem _ hs
    exact (Nat.mem_divisors.mp hmem).1
  have hs_mem : s.prod id ∈ P.divisors := Nat.mem_divisors.mpr ⟨hs_prod_dvd, hP0⟩
  have hsq : Squarefree (s.prod id) := squarefree_prod_primes s (fun p hp => hP_prime p (hs_sub hp))
  have hpf_set : (s.prod id).primeFactors = s := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hs_prod_pos.ne']
    constructor
    · rintro ⟨hp_pr, hpd⟩
      rcases hdvd_finset_prod_prime hp_pr hpd with ⟨r, hr, hpr⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hP_prime r (hs_sub hr))).mp hpr]
    · intro hps
      exact ⟨hP_prime p (hs_sub hps), Finset.dvd_prod_of_mem id hps⟩
  have hadm : (s.prod id < D ∧ UpperRosserAdmissible D (s.prod id)) ↔
      (s.prod id < D ∧
        ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
          ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
            (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < D) := by
    let ps := s.sort (fun x1 x2 => x1 ≥ x2)
    have hnd_ps : ps.Nodup := s.sort_nodup _
    have hpw_ge : List.Pairwise (fun x1 x2 => x1 ≥ x2) ps := s.pairwise_sort (fun x1 x2 => x1 ≥ x2)
    have hgt : ∀ {a b : ℕ} (hab : a < b) (hb : b < ps.length),
        ps[b]'hb < ps[a]'(hab.trans hb) := by
      intro a b hab hb
      have ha : a < ps.length := hab.trans hb
      have hge := List.pairwise_iff_getElem.mp hpw_ge a b ha hb hab
      have hne : ps[a] ≠ ps[b] := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd_ps).mp h
        omega
      omega
    have h_filt : ∀ i (hi : i < ps.length),
        s.filter (fun q => ps[i] ≤ q) = (ps.take (i + 1)).toFinset := by
      intro i hi
      ext q
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hqs, hle⟩
        have hqps : q ∈ ps := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mpr hqs
        obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hqps
        have hki : k ≤ i := by
          by_contra hlt
          have := hgt (by omega : i < k) hk
          rw [hqk] at this
          omega
        exact List.mem_take_iff_getElem.mpr ⟨k, by omega, hqk⟩
      · intro hqt
        obtain ⟨k, hk, hqk⟩ := List.mem_take_iff_getElem.mp hqt
        have hk_len : k < ps.length := (Nat.lt_min.mp hk).2
        have hqs : q ∈ s := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mp (hqk ▸ List.getElem_mem hk_len)
        have hle : ps[i] ≤ q := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.lt_min.mp hk).1) with hki | rfl
          · exact le_of_lt (hqk ▸ hgt hki hi)
          · exact le_of_eq hqk
        exact ⟨hqs, hle⟩
    have h_card : ∀ i (hi : i < ps.length), (s.filter (fun q => ps[i] ≤ q)).card = i + 1 := fun i hi => by
      have hnd_t : (ps.take (i + 1)).Nodup := hnd_ps.sublist (List.take_sublist _ _)
      rw [h_filt i hi, List.toFinset_card_of_nodup hnd_t, List.length_take_of_le (by omega)]
    have h_prod : ∀ i (hi : i < ps.length), (s.filter (fun q => ps[i] ≤ q)).prod id = (ps.take (i + 1)).prod :=
      fun i hi => by
        have hnd_t : (ps.take (i + 1)).Nodup := hnd_ps.sublist (List.take_sublist _ _)
        rw [h_filt i hi, List.prod_toFinset id hnd_t, List.map_id]
    have h_bodd : ∀ i : ℕ, (!i.bodd) = true ↔ ¬Even (i + 1) := fun i => by
      rw [Nat.even_add_one, not_not]
      constructor
      · intro h
        have hf : i.bodd = false := by simpa using h
        by_contra ho
        have := (bodd_true_iff_not_even i).mpr ho
        simp_all
      · intro h
        have hf : i.bodd = false := by
          by_contra ht
          have htrue : i.bodd = true := by cases hb : i.bodd <;> simp_all
          exact (bodd_true_iff_not_even i).mp htrue h
        simp [hf]
    rw [UpperRosserAdmissible, hpf_set, UpperRosserAdmissibleSet]
    refine and_congr_right fun _ => ⟨fun h i hi hb => ?_, fun h p hp hodd => ?_⟩
    · have hmem : ps[i] ∈ s := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mp (List.getElem_mem hi)
      have hodd : ¬Even (s.filter (fun q => ps[i] ≤ q)).card := by
        rw [h_card i hi]; exact (h_bodd i).mp hb
      have hres := h ps[i] hmem hodd
      rw [h_prod i hi] at hres
      have hget : ps.getD i 0 = ps[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      simpa only [ps, hget] using hres
    · have hp_ps : p ∈ ps := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mpr hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_ps
      have hb : (!i.bodd) = true := (h_bodd i).mpr (by rwa [← h_card i hi])
      have hres := h i hi hb
      have hget : ps.getD i 0 = ps[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [h_prod i hi]
      simpa only [ps, hget] using hres
  rw [upperRosserWeight]
  change (if s.prod id ∈ P.divisors ∧ s.prod id < D ∧ UpperRosserAdmissible D (s.prod id) then
      if Even (s.prod id).primeFactors.card then (1 : ℝ) else -1
    else 0) * (if s.prod id = 0 then 0 else 1 / ((s.prod id).totient : ℝ)) = _
  rw [if_neg hs_prod_pos.ne', hpf_set]
  by_cases hcond : s.prod id < D ∧
      ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
        ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
          (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < D
  · have hcond_adm := hadm.mpr hcond
    have hpos_cond : s.prod id ∈ P.divisors ∧ s.prod id < D ∧ UpperRosserAdmissible D (s.prod id) :=
      ⟨hs_mem, hcond_adm.1, hcond_adm.2⟩
    rw [if_pos hpos_cond, if_pos hcond]
    ring
  · have hneg_cond : ¬ (s.prod id ∈ P.divisors ∧ s.prod id < D ∧ UpperRosserAdmissible D (s.prod id)) := by
      intro ⟨_, hlt, ha⟩; exact hcond (hadm.mp ⟨hlt, ha⟩)
    rw [if_neg hneg_cond, if_neg hcond, zero_mul]

private lemma upperRosserWeight_mainSum_nonneg (P₁ y D : ℕ) (hP1 : 5 ≤ P₁) (hD1 : 1 < D)
    (hyD : ∀ q ∈ (Finset.Ico P₁ y).filter Nat.Prime, q < D) :
    0 ≤ @BoundingSieve.mainSum (ChenBridge.totientSieve P₁ y hP1)
      (upperRosserWeight (ChenBridge.prodPrimesIco P₁ y) D) := by
  let P := ChenBridge.prodPrimesIco P₁ y
  have hP0 : P ≠ 0 := prodPrimesIco_ne_zero P₁ y
  have hP_sq : Squarefree P := prodPrimesIco_squarefree P₁ y
  have hpf : ∀ q ∈ P.primeFactors, q < D := fun q hq => by
    have hq_mem := mem_primeFactors_prodPrimesIco.mp hq
    exact hyD q (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_mem.2.1, hq_mem.2.2⟩, hq_mem.1⟩)
  have hcert := upperRosserWeight_certificate hP_sq hP0 hD1 hpf
  let PF := P.primeFactors
  let p_wt : Finset ℕ → ℝ := fun T =>
    (∏ q ∈ PF \ T, (1 - 1 / (q.totient : ℝ))) * ∏ q ∈ T, (1 / (q.totient : ℝ))
  have hp_wt_nn : ∀ T ∈ PF.powerset, 0 ≤ p_wt T := fun T _ => by
    refine mul_nonneg (Finset.prod_nonneg fun q hq => ?_) (Finset.prod_nonneg fun q _ => by positivity)
    have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq_pr.pos
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this
  have h_inv_eq : ∀ d ∈ P.divisors,
      (1 : ℝ) / (d.totient : ℝ) = ∑ T ∈ PF.powerset, if d ∣ T.prod id then p_wt T else 0 := by
    intro d hd
    have hd_dvd : d ∣ P := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hP0)
    have hd_sq : Squarefree d := hP_sq.squarefree_of_dvd hd_dvd
    have hd_sub : d.primeFactors ⊆ PF := Nat.primeFactors_mono hd_dvd hP0
    let S := d.primeFactors
    have hS_prod : S.prod id = d := by
      have : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
      simpa using this
    have hd_dvd_iff : ∀ T ∈ PF.powerset, d ∣ T.prod id ↔ S ⊆ T := by
      intro T hT
      have hT_sub := Finset.mem_powerset.mp hT
      have hT_pr : ∀ q ∈ T, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors (hT_sub hq)
      constructor
      · intro hdT q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := (Nat.dvd_of_mem_primeFactors hq).trans hdT
        rcases hdvd_finset_prod_prime hqp hqd with ⟨r, hr, hqr⟩
        rwa [(Nat.prime_dvd_prime_iff_eq hqp (hT_pr r hr)).mp hqr]
      · intro hST
        rw [← hS_prod]
        exact Finset.prod_dvd_prod_of_subset S T id hST
    have hsum_T : (∑ T ∈ PF.powerset, if d ∣ T.prod id then p_wt T else 0) =
        ∑ U ∈ (PF \ S).powerset, p_wt (S ∪ U) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun T hT => T \ S) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 (Subset.refl S))
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        have hs1 : S ⊆ T₁ := (hd_dvd_iff T₁ (Finset.mem_powerset.mpr hT₁.1)).mp hT₁.2
        have hs2 : S ⊆ T₂ := (hd_dvd_iff T₂ (Finset.mem_powerset.mpr hT₂.1)).mp hT₂.2
        rw [← Finset.union_sdiff_of_subset hs1, ← Finset.union_sdiff_of_subset hs2, heq]
      · intro U hU
        rw [Finset.mem_powerset, Finset.subset_sdiff] at hU
        refine ⟨S ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hd_sub hU.1),
          (hd_dvd_iff (S ∪ U) (Finset.mem_powerset.mpr (Finset.union_subset hd_sub hU.1))).mpr
            Finset.subset_union_left⟩, ?_⟩
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
        · rintro ⟨hx | hx, hnx⟩; exact absurd hx hnx; exact hx
        · intro hxU; exact ⟨Or.inr hxU, Finset.disjoint_left.mp hU.2 hxU⟩
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        have hs : S ⊆ T := (hd_dvd_iff T (Finset.mem_powerset.mpr hT.1)).mp hT.2
        rw [Finset.union_sdiff_of_subset hs]
    rw [hsum_T]
    have htot_prod : ∀ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) →
        (T.prod id).totient = ∏ q ∈ T, q.totient := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        have ha_pr := hT a (Finset.mem_insert_self a U)
        have hU : ∀ q ∈ U, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime a (U.prod id) := Nat.Coprime.prod_right fun q hq =>
          ha_pr.coprime_iff_not_dvd.mpr fun h => by
            have := (Nat.prime_dvd_prime_iff_eq ha_pr (hU q hq)).mp h
            subst this; exact ha hq
        rw [Finset.prod_insert ha, id_eq, Nat.totient_mul hcop, Finset.prod_insert ha, ih hU]
    have hS_pr : ∀ q ∈ S, Nat.Prime q := fun q hq => Nat.prime_of_mem_primeFactors hq
    have hprod_S : (1 : ℝ) / (d.totient : ℝ) = ∏ q ∈ S, (1 / (q.totient : ℝ)) := by
      rw [← hS_prod, htot_prod S hS_pr, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      simp only [one_div]
    have hfactor : ∀ U ∈ (PF \ S).powerset,
        p_wt (S ∪ U) = (∏ q ∈ S, (1 / (q.totient : ℝ))) *
          ((∏ q ∈ U, (1 / (q.totient : ℝ))) * ∏ q ∈ (PF \ S) \ U, (1 - 1 / (q.totient : ℝ))) := by
      intro U hU
      have hU_sub := Finset.mem_powerset.mp hU
      have hdisj : Disjoint S U := (Finset.subset_sdiff.mp hU_sub).2.symm
      have hsdiff_eq : PF \ (S ∪ U) = (PF \ S) \ U := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      dsimp only [p_wt]
      rw [hsdiff_eq, Finset.prod_union hdisj]
      ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, hprod_S]
    have hprod_add : (∑ U ∈ (PF \ S).powerset,
        (∏ q ∈ U, (1 / (q.totient : ℝ))) * ∏ q ∈ (PF \ S) \ U, (1 - 1 / (q.totient : ℝ))) = 1 := by
      rw [← Finset.prod_add (fun q => (1 : ℝ) / (q.totient : ℝ)) (fun q => 1 - 1 / (q.totient : ℝ)) (PF \ S)]
      exact Finset.prod_eq_one fun q _ => by ring
    rw [hprod_add, mul_one]
  unfold BoundingSieve.mainSum ChenBridge.totientSieve ChenBridge.totientNu
  dsimp only
  change 0 ≤ ∑ d ∈ P.divisors, upperRosserWeight P D d * (if d = 0 then 0 else 1 / (d.totient : ℝ))
  have hsum_rewrite : ∑ d ∈ P.divisors, upperRosserWeight P D d * (if d = 0 then 0 else 1 / (d.totient : ℝ)) =
      ∑ T ∈ PF.powerset, p_wt T * ∑ d ∈ (T.prod id).divisors, upperRosserWeight P D d := by
    have h1 : ∀ d ∈ P.divisors, upperRosserWeight P D d * (if d = 0 then 0 else 1 / (d.totient : ℝ)) =
        ∑ T ∈ PF.powerset, if d ∣ T.prod id then p_wt T * upperRosserWeight P D d else 0 := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hP0)
      rw [if_neg hd_pos.ne', h_inv_eq d hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hT_sub := Finset.mem_powerset.mp hT
    have hTP : T.prod id ∣ P := by
      have hP_eq : P = PF.prod id := (Nat.prod_primeFactors_of_squarefree hP_sq).symm
      rw [hP_eq]; exact Finset.prod_dvd_prod_of_subset T PF id hT_sub
    have hT_div : (T.prod id).divisors ⊆ P.divisors := Nat.divisors_subset_of_dvd hP0 hTP
    have hT_pos : 0 < T.prod id := Nat.pos_of_dvd_of_pos hTP (Nat.pos_of_ne_zero hP0)
    have h2 : (∑ d ∈ P.divisors, if d ∣ T.prod id then p_wt T * upperRosserWeight P D d else 0) =
        p_wt T * ∑ d ∈ P.divisors, if d ∣ T.prod id then upperRosserWeight P D d else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [h2]
    congr 1
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset (fun d hd => Finset.mem_filter.mpr ⟨hT_div hd, (Nat.mem_divisors.mp hd).1⟩) ?_).symm
    intro d hd hnd
    rw [Finset.mem_filter] at hd
    exfalso; exact hnd (Nat.mem_divisors.mpr ⟨hd.2, hT_pos.ne'⟩)
  rw [hsum_rewrite]
  refine Finset.sum_nonneg fun T hT => ?_
  have hT_sub := Finset.mem_powerset.mp hT
  have hTP : T.prod id ∣ P := by
    rw [← Nat.prod_primeFactors_of_squarefree hP_sq]
    exact Finset.prod_dvd_prod_of_subset T PF id hT_sub
  have hge := upperRosserWeight_divisor_sum hcert hTP
  have hind_nn : (0 : ℝ) ≤ if T.prod id = 1 then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (hp_wt_nn T hT) (hind_nn.trans hge)

private lemma A2_blk_mainSum_pos_and_bound :
    ∀ᶠ N : ℕ in atTop,
      (∀ j < A2_J N, 0 ≤ R_A2_blk N j) ∧
      R_A2_cut N ≤ 32 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
  filter_upwards [Y_mid_ge_five_and_le_z, Dp_a2_bounds_ev, DM3_wM3_bounds_ev,
      rosser_div_totient_ge, D_ros_bounds_ev,
      rpow_ev_ge_2c (2 : ℝ) (by norm_num : (0 : ℝ) < 504 / 1000),
      eventually_ge_atTop 100] with N ⟨hY5, _hYz, _⟩ hDp hDM hrot hDros hN504 hN100
  have hmain_bound : ∀ j < A2_J N, ∀ p₁ ∈ A2_P1_set N j,
      0 ≤ @BoundingSieve.mainSum (ChenBridge.totientSieve (max 5 (Y_mid N)) (A2_y_blk N j) (le_max_left _ _))
        (upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j))
          (ChenBridge.Dp_a2 (2 * N) p₁)) ∧
      @BoundingSieve.mainSum (ChenBridge.totientSieve (max 5 (Y_mid N)) (A2_y_blk N j) (le_max_left _ _))
        (upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j))
          (ChenBridge.Dp_a2 (2 * N) p₁)) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by
    intro j _hj p₁ hp₁
    have hp1_mem := (Finset.mem_filter.mp hp₁).1
    obtain ⟨hzD, hD1⟩ := hDp p₁ hp1_mem
    have hy_le : A2_y_blk N j ≤ ChenBridge.Dp_a2 (2 * N) p₁ :=
      (A2_y_blk_le_z N j (by omega)).trans hzD.le
    have hyD : ∀ q ∈ (Finset.Ico (max 5 (Y_mid N)) (A2_y_blk N j)).filter Nat.Prime,
        q < ChenBridge.Dp_a2 (2 * N) p₁ := fun q hq =>
      lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2 hy_le
    refine ⟨upperRosserWeight_mainSum_nonneg _ _ _ (le_max_left _ _) hD1 hyD, ?_⟩
    rw [mainSum_upperRosser_eq_powerset (max 5 (Y_mid N)) (A2_y_blk N j)
      (ChenBridge.Dp_a2 (2 * N) p₁) (le_max_left _ _) hD1]
    have hP'_sub : A2_P_prime_set N j ⊆ (Finset.Ico (max 5 (Y_mid N)) (z_chen N)).filter Nat.Prime := by
      intro q hq
      rw [A2_P_prime_set, Finset.mem_filter, Finset.mem_Ico] at hq
      have hy_z : A2_y_blk N j ≤ z_chen N := by rw [← chen10_z_eq_z_chen]; exact A2_y_blk_le_z N j (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq.1.1, hq.1.2.trans_le hy_z⟩, hq.2⟩
    have hDp_le_Dros : ChenBridge.Dp_a2 (2 * N) p₁ ≤ D_ros N := by
      have hz_eq : Taske724d7d203de1af512de02c5_z (2 * N) = z_chen N := task_z_eq_z_chen N
      have hp1_z : z_chen N ≤ p₁ := by
        rw [← chen10_z_eq_z_chen]; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1_mem).1).1
      have hz_pos : 1 ≤ z_chen N := by dsimp [z_chen]; exact Nat.ceil_pos.mpr (by positivity)
      have hdiv : (z_chen N : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 :=
        div_le_self (by positivity) (by exact_mod_cast hz_pos.trans hp1_z)
      have hfl : (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 := by
        dsimp only [ChenBridge.Dp_a2]; rw [hz_eq]; exact (Nat.floor_le (by positivity)).trans hdiv
      have hDr : (z_chen N : ℝ) ^ ChenBridge.chen_s0 ≤ (D_ros N : ℝ) := by
        dsimp only [D_ros, ChenBridge.chen_s0]; exact Nat.le_ceil _
      exact_mod_cast hfl.trans hDr
    let S_good := (A2_P_prime_set N j).powerset.filter (fun s =>
      s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
      ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
        ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
          (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁)
    have hle1 : ∑ s ∈ (A2_P_prime_set N j).powerset,
        (have ps := s.sort (fun x1 x2 => x1 ≥ x2)
         if s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
             ∀ i < ps.length, (!i.bodd) = true →
               (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁ then
           (if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ)
         else 0) ≤ ∑ s ∈ S_good, (3 : ℝ) / ((s.prod id : ℕ) : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hs
      have hs_dvd : s.prod id ∣ ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N) := by
        have : s.prod id ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (z_chen N)).divisors := by
          rw [divisors_prodPrimesIco_eq_image]
          exact Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr (hs.1.trans hP'_sub), rfl⟩
        exact (Nat.mem_divisors.mp this).1
      have hs_lt : s.prod id < D_ros N := hs.2.1.trans_le hDp_le_Dros
      have htot := hrot (s.prod id) hs_dvd hs_lt
      have hs_pos : (0 : ℝ) < ((s.prod id).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hs.1 hq)).2.pos)
      have hnum : (if Even s.card then (1 : ℝ) else -1) ≤ 1 := by split_ifs <;> norm_num
      have h1 : (if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ) ≤
          1 / ((s.prod id).totient : ℝ) := div_le_div_of_nonneg_right hnum hs_pos.le
      have h2 : (1 : ℝ) / ((s.prod id).totient : ℝ) ≤ 3 / ((s.prod id : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hs_pos (by exact_mod_cast (Finset.prod_pos fun q hq => (Finset.mem_filter.mp (hs.1 hq)).2.pos))]
        linarith
      exact h1.trans h2
    have hinj : Set.InjOn (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)) (S_good : Set (Finset ℕ)) :=
      fun s₁ hs₁ s₂ hs₂ he => powerset_prod_injOn _ (fun q hq => (Finset.mem_filter.mp hq).2)
        (Finset.mem_filter.mp hs₁).1 (Finset.mem_filter.mp hs₂).1 he
    have himg_sub : S_good.image (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)) ⊆ Finset.Icc 1 (2 * N) := fun d hd => by
      rw [Finset.mem_image] at hd
      rcases hd with ⟨s, hs, rfl⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hs
      have hpos : 1 ≤ s.prod id := Finset.one_le_prod fun q hq => (Finset.mem_filter.mp (hs.1 hq)).2.pos
      have hD_le : D_ros N ≤ 2 * N := by
        have hD2 : (D_ros N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := hDros.2.2.1
        have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        have : 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ≤ 2 * (N : ℝ) := by
          calc 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ)
              ≤ (2 * (N : ℝ)) ^ (504 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) :=
                mul_le_mul_of_nonneg_right hN504 (by positivity)
            _ = (2 * (N : ℝ)) ^ (1 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
            _ = 2 * (N : ℝ) := Real.rpow_one _
        exact_mod_cast (hD2.trans this)
      exact Finset.mem_Icc.mpr ⟨hpos, (hs.2.1.le.trans hDp_le_Dros).trans hD_le⟩
    have hsum_img_eq : (∑ s ∈ S_good, (3 : ℝ) / ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ)) =
        3 * ∑ d ∈ S_good.image (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)), (1 : ℝ) / (d : ℝ) := by
      have himg_sum : (∑ d ∈ S_good.image (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)), (1 : ℝ) / (d : ℝ)) =
          ∑ s ∈ S_good, (1 : ℝ) / ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) :=
        Finset.sum_image (fun s₁ hs₁ s₂ hs₂ he => hinj hs₁ hs₂ he)
      rw [himg_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    calc _ ≤ ∑ s ∈ S_good, (3 : ℝ) / ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) := hle1
      _ = 3 * ∑ d ∈ S_good.image (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)), (1 : ℝ) / (d : ℝ) := hsum_img_eq
      _ ≤ 3 * ∑ d ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (d : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)) (by norm_num)
      _ ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by
          have hs_le := sum_inv_Icc_le (2 * N)
          have hmax : max (1 : ℝ) ↑(2 * N) = 2 * (N : ℝ) := by
            have : (1 : ℝ) ≤ ↑(2 * N) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
            rw [max_eq_right this]; push_cast; ring
          rw [hmax] at hs_le
          linarith
  have hblk_nn : ∀ j < A2_J N, 0 ≤ R_A2_blk N j := fun j hj => Finset.sum_nonneg fun p₁ hp₁ => by
    have hp1_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have h1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.one_lt
    exact mul_nonneg (one_div_nonneg.mpr (by linarith)) (hmain_bound j hj p₁ hp₁).1
  refine ⟨hblk_nn, ?_⟩
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    linarith [Real.log_nonneg this]
  have hpart := A2_P1_set_partition N (by omega)
  have hsum_cut : R_A2_cut N ≤
      3 * (Real.log (2 * (N : ℝ)) + 1) * ∑ p₁ ∈ Finset.Icc 1 (2 * N), (2 : ℝ) / (p₁ : ℝ) := by
    have hterm_le : ∀ j ∈ Finset.range (A2_J N), R_A2_blk N j ≤
        ∑ p₁ ∈ A2_P1_set N j, (3 * (Real.log (2 * (N : ℝ)) + 1)) * (2 / (p₁ : ℝ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine Finset.sum_le_sum fun p₁ hp₁ => ?_
      have hp1_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have hp1_ge2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_pr.two_le
      have hdiv_le : 1 / ((p₁ : ℝ) - 1) ≤ 2 / (p₁ : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have hmb := hmain_bound j hj p₁ hp₁
      calc (1 / ((p₁ : ℝ) - 1)) * _ ≤ (2 / (p₁ : ℝ)) * (3 * (Real.log (2 * (N : ℝ)) + 1)) :=
            mul_le_mul hdiv_le hmb.2 hmb.1 (by positivity)
        _ = _ := by ring
    calc R_A2_cut N ≤ ∑ j ∈ Finset.range (A2_J N),
          ∑ p₁ ∈ A2_P1_set N j, (3 * (Real.log (2 * (N : ℝ)) + 1)) * (2 / (p₁ : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = ∑ p₁ ∈ (Finset.range (A2_J N)).biUnion (A2_P1_set N),
          (3 * (Real.log (2 * (N : ℝ)) + 1)) * (2 / (p₁ : ℝ)) :=
          (Finset.sum_biUnion (fun a ha b hb hab => hpart.2 ha hb hab)).symm
      _ ≤ ∑ p₁ ∈ Finset.Icc 1 (2 * N), (3 * (Real.log (2 * (N : ℝ)) + 1)) * (2 / (p₁ : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p₁ hp₁ => ?_) (fun _ _ _ => by positivity)
          rw [hpart.1, Finset.mem_filter, Finset.mem_Icc] at hp₁
          have hP_le : ChenBridge.P_cut_chen N ≤ 2 * N := by
            dsimp only [ChenBridge.P_cut_chen]
            have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
            have hfl : (⌊((2 * N : ℕ) : ℝ) ^ (33268 / 100000 : ℝ)⌋₊ : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
              simpa using Nat.floor_le (by positivity : (0 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (33268 / 100000 : ℝ))
            exact_mod_cast hfl.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
          exact Finset.mem_Icc.mpr ⟨hp₁.2.pos, hp₁.1.2.trans hP_le⟩
      _ = _ := by rw [← Finset.mul_sum]
  have hs_inv := sum_inv_Icc_le (2 * N)
  have hmax : max (1 : ℝ) ↑(2 * N) = 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ ↑(2 * N) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    rw [max_eq_right this]; push_cast; ring
  rw [hmax] at hs_inv
  have h2sum : ∑ p₁ ∈ Finset.Icc 1 (2 * N), (2 : ℝ) / (p₁ : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
    have : ∑ p₁ ∈ Finset.Icc 1 (2 * N), (2 : ℝ) / (p₁ : ℝ) = 2 * ∑ p₁ ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (p₁ : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith
  calc R_A2_cut N ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (Real.log (2 * (N : ℝ)) + 1)) :=
        hsum_cut.trans (mul_le_mul_of_nonneg_left h2sum (by positivity))
    _ = 6 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
    _ ≤ 32 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by nlinarith [sq_nonneg (Real.log (2 * (N : ℝ)) + 1)]

lemma abs_w_U_le_one (N d : ℕ) : |w_U N d| ≤ 1 :=
  abs_brunWeights_le_one (bpS N).P (fun j p hp => ((bpS N).hprime j p hp).1) (bpS N).hdisj
    (fun j => 2 * (bpS N).r j) d

private lemma totient_lcm_ge_of_squarefree (a b : ℕ) (ha : 0 < a) (hb : Squarefree b) :
    a.totient * b.totient ≤ (Nat.lcm a b).totient * Nat.gcd a b := by
  have hprod_eq : b.primeFactors.prod id = b := Nat.prod_primeFactors_of_squarefree hb
  let S := b.primeFactors
  have hpf_pr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← hprod_eq]
  change a.totient * (S.prod id).totient ≤ (Nat.lcm a (S.prod id)).totient * Nat.gcd a (S.prod id)
  clear hb hprod_eq
  revert hpf_pr
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert p U hpU ih =>
    intro hpf_pr
    have hp_pr := hpf_pr p (Finset.mem_insert_self p U)
    have hU_pr : ∀ q ∈ U, Nat.Prime q := fun q hq => hpf_pr q (Finset.mem_insert_of_mem hq)
    have hcop_pU : Nat.Coprime p (U.prod id) := Nat.Coprime.prod_right fun q hq =>
      hp_pr.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hp_pr (hU_pr q hq)).mp h
        subst this; exact hpU hq
    have ih' := ih hU_pr
    have hU_pos : 0 < U.prod id := Finset.prod_pos fun q hq => (hU_pr q hq).pos
    rw [Finset.prod_insert hpU, id_eq, Nat.totient_mul hcop_pU, Nat.totient_prime hp_pr]
    by_cases hpa : p ∣ a
    · have hlcm : Nat.lcm a (p * U.prod id) = Nat.lcm a (U.prod id) := by
        refine Nat.dvd_antisymm ?_
          (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ((dvd_mul_left _ p).trans (Nat.dvd_lcm_right _ _)))
        exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
          (hcop_pU.mul_dvd_of_dvd_of_dvd (hpa.trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _))
      have hgcd : Nat.gcd a (p * U.prod id) = p * Nat.gcd a (U.prod id) := by
        rcases hpa with ⟨a', rfl⟩
        rw [Nat.gcd_mul_left, hcop_pU.gcd_mul_left_cancel a']
      rw [hlcm, hgcd]
      calc a.totient * ((p - 1) * (U.prod id).totient)
          ≤ a.totient * (p * (U.prod id).totient) := by gcongr; omega
        _ = p * (a.totient * (U.prod id).totient) := by ring
        _ ≤ p * ((Nat.lcm a (U.prod id)).totient * Nat.gcd a (U.prod id)) :=
            Nat.mul_le_mul_left p ih'
        _ = (Nat.lcm a (U.prod id)).totient * (p * Nat.gcd a (U.prod id)) := by ring
    · have hcop_pa : Nat.Coprime p a := hp_pr.coprime_iff_not_dvd.mpr hpa
      have hcop_plcm : Nat.Coprime p (Nat.lcm a (U.prod id)) :=
        (hcop_pa.mul_right hcop_pU).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      have hlcm : Nat.lcm a (p * U.prod id) = p * Nat.lcm a (U.prod id) := by
        refine Nat.dvd_antisymm ?_ ?_
        · exact Nat.lcm_dvd ((Nat.dvd_lcm_left _ _).trans (dvd_mul_left _ p))
            (mul_dvd_mul_left p (Nat.dvd_lcm_right _ _))
        · exact hcop_plcm.mul_dvd_of_dvd_of_dvd ((dvd_mul_right p _).trans (Nat.dvd_lcm_right _ _))
            (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ((dvd_mul_left _ p).trans (Nat.dvd_lcm_right _ _)))
      have hgcd : Nat.gcd a (p * U.prod id) = Nat.gcd a (U.prod id) := by
        rw [Nat.gcd_comm, hcop_pa.gcd_mul_left_cancel (U.prod id), Nat.gcd_comm]
      rw [hlcm, Nat.totient_mul hcop_plcm, Nat.totient_prime hp_pr, hgcd]
      calc a.totient * ((p - 1) * (U.prod id).totient)
          = (p - 1) * (a.totient * (U.prod id).totient) := by ring
        _ ≤ (p - 1) * ((Nat.lcm a (U.prod id)).totient * Nat.gcd a (U.prod id)) :=
            Nat.mul_le_mul_left (p - 1) ih'
        _ = (p - 1) * (Nat.lcm a (U.prod id)).totient * Nat.gcd a (U.prod id) := by ring

private lemma prod_le_prod_nn_local {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 := hf a (Finset.mem_insert_self _ _)
    have hag := hfg a (Finset.mem_insert_self _ _)
    have ht_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) ht_nn (ha0.trans hag)

lemma nat_div_totient_le_log_sq (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 2 := by
  have hn_pos : 0 < n := hn
  have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn_pos
  have hq : ((n.totient : ℚ) : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have ht : (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℚ))⁻¹) :=
      Nat.totient_eq_mul_prod_factors n
    have htr := congrArg (fun x : ℚ => (x : ℝ)) ht
    push_cast at htr
    exact htr
  have htot_r : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    simpa using hq
  have hn_div : (n : ℝ) / (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    have hprod_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [sub_pos, inv_lt_one_iff₀]
      exact Or.inr (by linarith)
    have hinv_eq : (∏ p ∈ n.primeFactors, (1 - ((p : ℝ))⁻¹))⁻¹ =
        ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [← hinv_eq, htot_r]
    have hn_r : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_r, hprod_pos.ne']
  have hsq_le : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) ≤
      (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))) ^ 2 := by
    rw [← Finset.prod_pow]
    refine prod_le_prod_nn_local n.primeFactors _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have h1 : 1 + 1 / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
        rw [add_le_add_iff_left, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have h2 : 1 + 2 / (p : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ 2 := by
        have : (1 + 1 / (p : ℝ)) ^ 2 = 1 + 2 / (p : ℝ) + (1 / (p : ℝ)) ^ 2 := by ring
        linarith [sq_nonneg (1 / (p : ℝ))]
      exact h1.trans h2
  have hprod_sum : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) =
      ∑ s ∈ n.primeFactors.powerset, (1 : ℝ) / ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) := by
    have hadd := Finset.prod_add (fun p : ℕ => 1 / (p : ℝ)) (fun _ : ℕ => (1 : ℝ)) n.primeFactors
    have h1 : ∀ t : Finset ℕ, (∏ _x ∈ n.primeFactors \ t, (1 : ℝ)) = 1 := fun _ => Finset.prod_const_one
    have hcomm : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ)) = ∏ p ∈ n.primeFactors, (1 / (p : ℝ) + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, hadd]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h1 s, mul_one, one_div, Nat.cast_prod, ← Finset.prod_inv_distrib]
    simp only [id_eq, one_div]
  have hinj : Set.InjOn (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)) (n.primeFactors.powerset : Set (Finset ℕ)) :=
    powerset_prod_injOn n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have himg_sub : n.primeFactors.powerset.image (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)) ⊆ Finset.Icc 1 n := by
    intro d hd
    rw [Finset.mem_image] at hd
    rcases hd with ⟨s, hs, rfl⟩
    have hs_sub := Finset.mem_powerset.mp hs
    have hpos : 1 ≤ s.prod id := Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (hs_sub hp)).pos
    have hdvd : s.prod id ∣ n := by
      have : s.prod id ∣ n.primeFactors.prod id := Finset.prod_dvd_prod_of_subset s n.primeFactors id hs_sub
      exact this.trans (Nat.prod_primeFactors_dvd n)
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_of_dvd hn_pos hdvd⟩
  have hsum_le : ∑ s ∈ n.primeFactors.powerset, (1 : ℝ) / ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 := by
    have himg : (∑ d ∈ n.primeFactors.powerset.image (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)), (1 : ℝ) / (d : ℝ)) =
        ∑ s ∈ n.primeFactors.powerset, (1 : ℝ) / ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) :=
      Finset.sum_image (fun s₁ hs₁ s₂ hs₂ he => hinj hs₁ hs₂ he)
    have hs_inv := sum_inv_Icc_le n
    have hmax : max (1 : ℝ) (n : ℝ) = (n : ℝ) := max_eq_right (by exact_mod_cast hn)
    rw [hmax] at hs_inv
    calc ∑ s ∈ n.primeFactors.powerset, (1 : ℝ) / ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ)
        = ∑ d ∈ n.primeFactors.powerset.image (fun s : Finset ℕ => s.prod (id : ℕ → ℕ)), (1 : ℝ) / (d : ℝ) := himg.symm
      _ ≤ ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
      _ ≤ Real.log (n : ℝ) + 1 := hs_inv
  have hsum_nn : 0 ≤ ∑ s ∈ n.primeFactors.powerset, (1 : ℝ) / ((s.prod (id : ℕ → ℕ) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [hn_div]
  exact hsq_le.trans (by rw [hprod_sum]; exact pow_le_pow_left₀ hsum_nn hsum_le 2)

private lemma count_range_dvd_add_two (q g : ℕ) (_hq : 0 < q) (hg : 0 < g) (hgq : g ∣ q) :
    ((Finset.range q).filter (fun r => g ∣ r + 2)).card ≤ q / g := by
  have himg : ((Finset.range q).filter (fun r => g ∣ r + 2)).image (fun r => r / g) ⊆
      Finset.range (q / g) := fun k hk => by
    rw [Finset.mem_image] at hk
    rcases hk with ⟨r, hr, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hgq]; exact hr.1)
  have hinj : Set.InjOn (fun r => r / g) (((Finset.range q).filter (fun r => g ∣ r + 2)) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
    have hmod_eq : r₁ % g = r₂ % g := by
      rcases eq_or_ne g 1 with rfl | hg1
      · simp only [Nat.mod_one]
      · have hg2 : 2 ≤ g := by omega
        have h1 : g ∣ r₁ + 2 := hr₁.2
        have h2 : g ∣ r₂ + 2 := hr₂.2
        rcases eq_or_ne g 2 with rfl | hg3
        · omega
        · have h1m : (r₁ % g + 2) % g = 0 := by simpa [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] using h1
          have h2m : (r₂ % g + 2) % g = 0 := by simpa [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] using h2
          have hl1 := Nat.mod_lt r₁ hg
          have hl2 := Nat.mod_lt r₂ hg
          have h1s : r₁ % g + 2 = g := by
            by_cases hc : r₁ % g + 2 < g
            · rw [Nat.mod_eq_of_lt hc] at h1m; omega
            · have : r₁ % g + 2 < 2 * g := by omega
              have hmod2 : (r₁ % g + 2) % g = r₁ % g + 2 - g := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          have h2s : r₂ % g + 2 = g := by
            by_cases hc : r₂ % g + 2 < g
            · rw [Nat.mod_eq_of_lt hc] at h2m; omega
            · have : r₂ % g + 2 < 2 * g := by omega
              have hmod2 : (r₂ % g + 2) % g = r₂ % g + 2 - g := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          omega
    dsimp only at heq
    calc r₁ = g * (r₁ / g) + r₁ % g := (Nat.div_add_mod r₁ g).symm
      _ = g * (r₂ / g) + r₂ % g := by rw [heq, hmod_eq]
      _ = r₂ := Nat.div_add_mod r₂ g
  calc ((Finset.range q).filter (fun r => g ∣ r + 2)).card
      = (((Finset.range q).filter (fun r => g ∣ r + 2)).image (fun r => r / g)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (q / g)).card := Finset.card_le_card himg
    _ = q / g := Finset.card_range _

private lemma G2_w_wU_minor_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ¬ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (fun p => G₂_w N c (w_U N) p) θ‖ ≤
        (3 * Real.log (2 * (N : ℝ)) + 2) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  filter_upwards [exps.minor_sieved_prime19 2, hiI_bounds_ev, hiI_subset_winI,
      Y_mid_ge_five_and_le_z, Db_bounds_ev, Db_bounds_ev16, B_U_eq_Bset exps,
      stage2_G2_fourier_bound inps exps,
      log_le_rpow_ev 1 1 (1 / 100 : ℝ) (by norm_num),
      rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 4 / 10),
      eventually_ge_atTop 100] with N hmin hhi hsub ⟨hY5, _⟩ hDb hDb16 hBU hg2 hlog1 h4_4 _hN100 c hc θ hnm
  have hhi_le : N_cut N ≤ 2 * N := hhi.2.1
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hG2U : ‖realFourier (winI N) (fun p => G₂_U N c (w_U N) p) θ‖ ≤
      (3 * Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
    have heq_win : realFourier (winI N) (fun p => G₂_U N c (w_U N) p) θ =
        ∑ p ∈ hiI N, (if p ≡ c [MOD 18] then
          (ArithmeticFunction.vonMangoldt p * B_fn N (w_U N) (p + 2) : ℝ) else 0) * Ex (θ * (p : ℝ)) := by
      unfold realFourier
      have hzero : ∀ p ∈ winI N, p ∉ hiI N → ((G₂_U N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) = 0 := by
        intro p _ hp_hi
        simp only [G₂_U, hp_hi, false_and, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      rw [← Finset.sum_subset hsub hzero]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hpc : p ≡ c [MOD 18]
      · simp [G₂_U, hp, hpc]
      · simp [G₂_U, hp, hpc]
    rw [heq_win]
    have hi_sub_Ioc : hiI N ⊆ Finset.Ioc 0 (2 * N) := fun p hp =>
      Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hp).1; omega, (Finset.mem_Ioc.mp hp).2⟩
    have hsplit_pp : ∑ p ∈ hiI N, (if p ≡ c [MOD 18] then
          (ArithmeticFunction.vonMangoldt p * B_fn N (w_U N) (p + 2) : ℝ) else 0) * Ex (θ * (p : ℝ)) =
        (∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
            ((Real.log (p : ℝ) * B_fn N (w_U N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) +
        (∑ p ∈ Finset.Ioc 0 (2 * N), if ¬Nat.Prime p then
          ((ArithmeticFunction.vonMangoldt p * (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N (w_U N) (p + 2) else 0) : ℝ) : ℂ) *
            Ex (θ * (p : ℝ)) else 0) := by
      have hA : ∑ p ∈ Finset.Ioc 0 (2 * N), (if ¬Nat.Prime p then
          ((ArithmeticFunction.vonMangoldt p * (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N (w_U N) (p + 2) else 0) : ℝ) : ℂ) *
            Ex (θ * (p : ℝ)) else 0) =
          ∑ p ∈ hiI N, (if ¬Nat.Prime p then
            ((ArithmeticFunction.vonMangoldt p * (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N (w_U N) (p + 2) else 0) : ℝ) : ℂ) *
              Ex (θ * (p : ℝ)) else 0) := by
        refine (Finset.sum_subset hi_sub_Ioc fun p _ hp_hi => ?_).symm
        by_cases hp_pr : Nat.Prime p <;> simp [hp_hi, hp_pr]
      rw [hA, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp_pr : Nat.Prime p <;> by_cases hpc : p ≡ c [MOD 18] <;>
        simp [hp, hpc, hp_pr, ArithmeticFunction.vonMangoldt_apply_prime]
    have hprime_part : ‖∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
          ((Real.log (p : ℝ) * B_fn N (w_U N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
        2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
      have hg : ∀ k ∈ hiI N, ‖∑ p ∈ Finset.Ioc (N_cut N) k,
          (if Nat.Prime p ∧ p ≡ c [MOD 18] then ((B_fn N (w_U N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
          (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
        intro k hk
        rw [hiI, Finset.mem_Ioc] at hk
        have hros_eq : ∀ q : ℕ, ChenBridge.rosserSieveVal false (fun _ => false) (fun _ => 2)
            {1} (B_set N) ∅ (w_U N) (fun _ => 1) (q + 2) = B_fn N (w_U N) (q + 2) := fun q => by
          rw [ChenBridge.rosserSieveVal, B_fn]
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_singleton, one_mul, Finset.powerset_empty,
            Finset.prod_empty, mul_one]
          refine Finset.sum_congr rfl fun d _ => by by_cases hd : d ∣ q + 2 <;> simp [hd]
        have hmin_k := hmin 2 (D_b N) (max 5 (Y_mid N)) (N_cut N) k c false (fun _ => false) (fun _ => 2)
          {1} (B_set N) ∅ (w_U N) (fun _ => 1) θ hnm hc hhi.1 hk.1.le hk.2 (by omega) hDb.1 (le_max_left _ _)
          (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow h2N1 (by norm_num)))
          hDb16.2 rfl
          (fun d hd => by
            rw [B_set, Finset.mem_filter, Finset.mem_Icc] at hd
            refine ⟨hd.1.1, hd.1.2, fun p hpd hp_pr => ?_⟩
            rcases hdvd_finset_prod_prime hp_pr (hpd.trans hd.2) with ⟨r, hr, hpr⟩
            have hr_mem := Finset.mem_filter.mp hr
            rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr_mem.2).mp hpr]
            exact Finset.mem_Ico.mp hr_mem.1)
          (fun d _ => abs_w_U_le_one N d)
          (fun _ => by norm_num)
          (fun _ _ => by simp)
          (fun _ hp => by simp at hp)
          (fun s hs _ _ _ _ => by rw [Finset.mem_powerset, Finset.subset_empty] at hs; subst hs; simp [ChenBridge.capacity.eq_def])
        simpa [hros_eq] using hmin_k
      have habel := abel_Ioc_log_bound (N_cut N) (2 * N) (by omega) hhi_le
        (fun p => if Nat.Prime p ∧ p ≡ c [MOD 18] then ((B_fn N (w_U N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)
        ((N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) (by positivity) hg
      have heq_f : ∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
            ((Real.log (p : ℝ) * B_fn N (w_U N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
          ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (Real.log (p : ℝ) : ℂ) *
            (if Nat.Prime p ∧ p ≡ c [MOD 18] then ((B_fn N (w_U N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : Nat.Prime p ∧ p ≡ c [MOD 18]
        · simp only [h, and_self, ↓reduceIte, Complex.ofReal_mul]; ring
        · simp [h]
      rw [heq_f]
      have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      simpa [hcast2N] using habel
    have hpp_part : ‖∑ p ∈ Finset.Ioc 0 (2 * N), if ¬Nat.Prime p then
          ((ArithmeticFunction.vonMangoldt p * (if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N (w_U N) (p + 2) else 0) : ℝ) : ℂ) *
            Ex (θ * (p : ℝ)) else 0‖ ≤
        (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * ((2 * N).sqrt : ℝ) * Real.log (2 * (N : ℝ)) := by
      refine (prime_power_Bfn_norm_le (2 * N) (by omega) θ
        (fun p => if p ∈ hiI N ∧ p ≡ c [MOD 18] then B_fn N (w_U N) (p + 2) else 0)
        (D_b N : ℝ) (by positivity) (fun p hp => ?_)).trans_eq (by push_cast; ring)
      split_ifs with hph
      · have hp0 : 0 < p := (Finset.mem_Ioc.mp hp).1
        have hBeq : B_U N (p + 2) = B_fn N (w_U N) (p + 2) := hBU (by omega)
        rw [← hBeq]
        exact abs_B_U_le N (p + 2) hBeq hY5
      · rw [abs_zero]; positivity
    have hprime_le2N : 2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) ≤
        3 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
      have hrp : (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
        (Real.rpow_le_rpow (by positivity) (by linarith : (N : ℝ) ≤ 2 * (N : ℝ)) (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
      calc 2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)
          ≤ 2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by gcongr
        _ ≤ 3 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by gcongr; norm_num
    have hpp_le2N : (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * ((2 * N).sqrt : ℝ) * Real.log (2 * (N : ℝ)) ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
      have hnlog : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) + 2 := by
        have hnl := nat_log2_le_real_log (2 * N) (by omega)
        push_cast at hnl ⊢
        linarith
      have hlog1' : Real.log (2 * (N : ℝ)) + 1 ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
        simpa only [one_mul, pow_one, one_div] using hlog1
      have hlog_one : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by linarith
      have hlog_le : 2 * Real.log (2 * (N : ℝ)) + 2 ≤ 2 * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
        linarith
      have hsqrt_le : ((2 * N).sqrt : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact_mod_cast Real.nat_sqrt_le_real_sqrt
      have hprod_le : (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * ((2 * N).sqrt : ℝ) * Real.log (2 * (N : ℝ)) ≤
          2 * (2 * (N : ℝ)) ^ (19 / 10000 + 1 / 100 + 1 / 2 + 1 / 100 : ℝ) := by
        have heq_exp : (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (2 * (N : ℝ)) ^ (1 / 100 : ℝ)) *
            (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100 : ℝ) =
            2 * (2 * (N : ℝ)) ^ (19 / 10000 + 1 / 100 + 1 / 2 + 1 / 100 : ℝ) := by
          rw [Real.rpow_add h2N_pos, Real.rpow_add h2N_pos, Real.rpow_add h2N_pos]; ring
        rw [← heq_exp]
        refine mul_le_mul (mul_le_mul (mul_le_mul hDb.2 (hnlog.trans hlog_le) (by positivity) (by positivity))
          hsqrt_le (by positivity) (by positivity)) hlog_one (Real.log_nonneg h2N1) (by positivity)
      calc _ ≤ 2 * (2 * (N : ℝ)) ^ (19 / 10000 + 1 / 100 + 1 / 2 + 1 / 100 : ℝ) := hprod_le
        _ ≤ (2 * (N : ℝ)) ^ (4 / 10 : ℝ) * (2 * (N : ℝ)) ^ (19 / 10000 + 1 / 100 + 1 / 2 + 1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (4 / 10 : ℝ)) (by positivity)
        _ = (2 * (N : ℝ)) ^ (4 / 10 + (19 / 10000 + 1 / 100 + 1 / 2 + 1 / 100) : ℝ) :=
            (Real.rpow_add h2N_pos _ _).symm
        _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    rw [hsplit_pp]
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ 2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) +
          (D_b N : ℝ) * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * ((2 * N).sqrt : ℝ) * Real.log (2 * (N : ℝ)) := add_le_add
            hprime_part hpp_part
      _ ≤ _ := by linarith
  have hdiff : ‖realFourier (winI N) (fun p => G₂_U N c (w_U N) p - G₂_w N c (w_U N) p) θ‖ ≤
      1 * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
    hg2 c hc (w_U N) 1 zero_lt_one (fun d _ => abs_w_U_le_one N d) θ
  have hsub_eq : realFourier (winI N) (fun p => G₂_w N c (w_U N) p) θ =
      realFourier (winI N) (fun p => G₂_U N c (w_U N) p) θ -
        realFourier (winI N) (fun p => G₂_U N c (w_U N) p - G₂_w N c (w_U N) p) θ := by
    rw [← realFourier_sub]
    refine Finset.sum_congr rfl fun p _ => by ring_nf
  rw [hsub_eq]
  calc ‖_ - _‖ ≤ ‖realFourier (winI N) (fun p => G₂_U N c (w_U N) p) θ‖ +
        ‖realFourier (winI N) (fun p => G₂_U N c (w_U N) p - G₂_w N c (w_U N) p) θ‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

private lemma A2_sieved_minor_bound (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ¬ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (A2_sieved N c) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  filter_upwards [exps.minor_sieved_prime19 20000, hiI_bounds_ev, hiI_subset_winI,
      Y_mid_ge_five_and_le_z, Db_bounds_ev16, D_ros_bounds_ev, A2_rosser_capacity,
      DM3_wM3_bounds_ev,
      log_le_rpow_ev (C_m * 80000 + 80000) 3 (1 / 10000000 : ℝ) (by norm_num),
      eventually_ge_atTop 100] with N hmin hhi hsub ⟨hY5, hYz, hz16⟩ hDb hDros hcap hDM hlog3 hN100 c hc θ hnm
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have heq_win : realFourier (winI N) (A2_sieved N c) θ =
      ((modelNorm5 (z_chen N - 1) : ℂ)) *
        ∑ j ∈ Finset.range (A2_J N),
          ∑ p ∈ hiI N, (Real.log (p : ℝ) : ℂ) *
            (if Nat.Prime p ∧ p ≡ c [MOD 18] then
              ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
    unfold realFourier
    have hzero : ∀ p ∈ winI N, p ∉ hiI N → ((A2_sieved N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) = 0 := by
      intro p _ hp_hi
      simp only [A2_sieved, hp_hi, false_and, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    rw [← Finset.sum_subset hsub hzero, Finset.mul_sum]
    have hcomm : ∑ j ∈ Finset.range (A2_J N), (modelNorm5 (z_chen N - 1) : ℂ) *
          ∑ p ∈ hiI N, (Real.log (p : ℝ) : ℂ) *
            (if Nat.Prime p ∧ p ≡ c [MOD 18] then
              ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
        ∑ p ∈ hiI N, ∑ j ∈ Finset.range (A2_J N), (modelNorm5 (z_chen N - 1) : ℂ) *
          ((Real.log (p : ℝ) : ℂ) *
            (if Nat.Prime p ∧ p ≡ c [MOD 18] then
              ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) := by
      have h1 : ∀ j ∈ Finset.range (A2_J N),
          (modelNorm5 (z_chen N - 1) : ℂ) *
            ∑ p ∈ hiI N, (Real.log (p : ℝ) : ℂ) *
              (if Nat.Prime p ∧ p ≡ c [MOD 18] then
                ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
          ∑ p ∈ hiI N, (modelNorm5 (z_chen N - 1) : ℂ) *
            ((Real.log (p : ℝ) : ℂ) *
              (if Nat.Prime p ∧ p ≡ c [MOD 18] then
                ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) :=
        fun j _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hcomm]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hpc : Nat.Prime p ∧ p ≡ c [MOD 18]
    · simp only [A2_sieved, hp, hpc.1, hpc.2, and_self, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_sum]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    · have h1 : ¬ (p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p) := fun h => hpc ⟨h.2.2, h.2.1⟩
      simp only [A2_sieved, h1, hpc, ↓reduceIte, Complex.ofReal_zero, zero_mul, mul_zero, Finset.sum_const_zero]
  have hm5_le : modelNorm5 (z_chen N - 1) ≤ C_m * Real.log (2 * (N : ℝ)) := by
    have hle1 := hCm (z_chen N - 1) (by omega)
    have hz_le_2N : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hfl : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hrp : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      have hcast : ((z_chen N - 1 : ℕ) : ℝ) = (z_chen N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ z_chen N), Nat.cast_one]
      linarith
    have hlog_le : Real.log ((z_chen N - 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hz_le_2N
    exact hle1.trans (mul_le_mul_of_nonneg_left hlog_le hCm_pos.le)
  have hblk_bd : ∀ j ∈ Finset.range (A2_J N),
      ‖∑ p ∈ hiI N, (Real.log (p : ℝ) : ℂ) *
          (if Nat.Prime p ∧ p ≡ c [MOD 18] then
            ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
        2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hg : ∀ k ∈ hiI N,
        ‖∑ p ∈ Finset.Ioc (N_cut N) k,
            (if Nat.Prime p ∧ p ≡ c [MOD 18] then
              ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
          (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
      intro k hk
      rw [hiI, Finset.mem_Ioc] at hk
      have hp1_prop : ∀ p₁ ∈ A2_P1_set N j,
          Nat.Prime p₁ ∧ max 5 (Y_mid N) ≤ p₁ ∧ p₁ ≤ min (D_ros N) (ChenBridge.P_cut_chen N) := by
        intro p₁ hp₁
        have hm := (Finset.mem_filter.mp hp₁).1
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        have hp_le_Dros : p₁ ≤ D_ros N := by
          have hz_le : ChenBridge.chen10_z (2 * N) ≤ z_chen N := by rw [chen10_z_eq_z_chen]
          have hP_lt_z3 : ChenBridge.P_cut_chen N < ChenBridge.chen10_root (2 * N) := hDM.2.2.2.2.2.1
          have hrt_le : ChenBridge.chen10_root (2 * N) ≤ z_chen N ^ 3 := by
            have hz8 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := by dsimp [z_chen]; exact Nat.le_ceil _
            have hr3 : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
              dsimp [ChenBridge.chen10_root]; rw [hcast2N]; exact Nat.floor_le (by positivity)
            have hexp : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (z_chen N : ℝ) ^ (3 : ℕ) := by
              have h1 : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (2 * (N : ℝ)) ^ (3 / 8 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
              have h2 : ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ (3 : ℕ) = (2 * (N : ℝ)) ^ (3 / 8 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
              exact h1.trans (h2 ▸ pow_le_pow_left₀ (by positivity) hz8 3)
            exact_mod_cast hr3.trans hexp
          have hD_ge : z_chen N ^ 3 ≤ D_ros N := by
            have h1 : (z_chen N : ℝ) ^ (3 : ℕ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z_chen N))
                (by norm_num [ChenBridge.chen_s0])
            have h2 : (z_chen N : ℝ) ^ ChenBridge.chen_s0 ≤ (D_ros N : ℝ) := by
              dsimp only [D_ros, ChenBridge.chen_s0]; exact Nat.le_ceil _
            exact_mod_cast h1.trans h2
          exact (hm.1.2.trans hP_lt_z3.le).trans (hrt_le.trans hD_ge)
        have hY_le_z : max 5 (Y_mid N) ≤ ChenBridge.chen10_z (2 * N) := by
          rw [chen10_z_eq_z_chen]; exact max_le (by omega) (by omega)
        exact ⟨hm.2, hY_le_z.trans hm.1.1, le_min hp_le_Dros hm.1.2⟩
      have hcap_cond : ∀ p₁ ∈ A2_P1_set N j,
          ChenBridge.Dp_a2 (2 * N) p₁ * p₁ ≤ D_ros N := fun p₁ hp₁ => by
        have hm := (Finset.mem_filter.mp hp₁).1
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hm.2.pos
        have hfl : (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≤
            (z_chen N : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) := by
          dsimp only [ChenBridge.Dp_a2]; rw [task_z_eq_z_chen]; exact Nat.floor_le (by positivity)
        have hmul : (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) * (p₁ : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 := by
          calc _ ≤ ((z_chen N : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ)) * (p₁ : ℝ) :=
                mul_le_mul_of_nonneg_right hfl hp1_pos.le
            _ = (z_chen N : ℝ) ^ ChenBridge.chen_s0 := div_mul_cancel₀ _ hp1_pos.ne'
        have hDr : (z_chen N : ℝ) ^ ChenBridge.chen_s0 ≤ (D_ros N : ℝ) := by
          dsimp only [D_ros, ChenBridge.chen_s0]; exact Nat.le_ceil _
        exact_mod_cast hmul.trans hDr
      have hp'_prop : ∀ p ∈ A2_P_prime_set N j,
          Nat.Prime p ∧ max 5 (Y_mid N) ≤ p ∧ ∀ p₁ ∈ A2_P1_set N j, p < p₁ := by
        intro p hp
        rw [A2_P_prime_set, Finset.mem_filter, Finset.mem_Ico] at hp
        refine ⟨hp.2, hp.1.1, fun p₁ hp₁ => ?_⟩
        have hy_z : A2_y_blk N j ≤ ChenBridge.chen10_z (2 * N) := A2_y_blk_le_z N j (by omega)
        have hm := (Finset.mem_filter.mp hp₁).1
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        exact lt_of_lt_of_le (hp.1.2.trans_le hy_z) hm.1.1
      have hmin_k := hmin (D_ros N) (D_b N) (max 5 (Y_mid N)) (N_cut N) k c true
        (fun i => !i.bodd) (fun p₁ => ChenBridge.Dp_a2 (2 * N) p₁)
        (A2_P1_set N j) (B_set N) (A2_P_prime_set N j) (w_U N) (fun k => if Even k then 1 else -1) θ
        hnm hc hhi.1 hk.1.le hk.2 hDros.1 hDb.1 (le_max_left _ _) hDros.2.2.1 hDb.2
        hp1_prop
        (fun d hd => by
          rw [B_set, Finset.mem_filter, Finset.mem_Icc] at hd
          refine ⟨hd.1.1, hd.1.2, fun p hpd hp_pr => ?_⟩
          rcases hdvd_finset_prod_prime hp_pr (hpd.trans hd.2) with ⟨r, hr, hpr⟩
          have hr_mem := Finset.mem_filter.mp hr
          rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr_mem.2).mp hpr]
          exact Finset.mem_Ico.mp hr_mem.1)
        (fun d _ => abs_w_U_le_one N d)
        (fun k => by split_ifs <;> norm_num)
        hcap_cond hp'_prop
        (fun s hs p₁ hp₁ hsD hstep => hcap j hj s hs p₁ hp₁ hsD hstep)
      have hmin_k' : ‖∑ q ∈ Finset.Ioc (N_cut N) k,
          (if Nat.Prime q ∧ q ≡ c [MOD 18] then ((A2_rosser_val N j (q + 2) : ℝ) : ℂ) * Ex (θ * (q : ℝ)) else 0)‖ ≤
          (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
        simpa only [A2_rosser_val] using hmin_k
      exact hmin_k'
    have hlog_bd := abel_Ioc_log_bound (N_cut N) (2 * N) (by omega) hhi.2.1
      (fun p => if Nat.Prime p ∧ p ≡ c [MOD 18] then ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)
      ((N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) (by positivity) hg
    simpa [hiI, hcast2N] using hlog_bd
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hJ_le : (A2_J N : ℝ) ≤ 20000 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hlog_lb : (1 / 10001 : ℝ) ≤ Real.log (10001 / 10000 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10001 / 10000)
      linarith
    have h2N2 : Real.log (2 * (N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2e : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hle : 2 * (N : ℝ) + 2 ≤ 2 * (N : ℝ) * Real.exp 1 := by
        calc 2 * (N : ℝ) + 2 ≤ 2 * (N : ℝ) + 3 * (N : ℝ) := by linarith
          _ = (2 * (N : ℝ)) * (2.5 : ℝ) := by ring
          _ ≤ (2 * (N : ℝ)) * Real.exp 1 := mul_le_mul_of_nonneg_left h2e (by positivity)
      rw [← Real.log_exp 1, ← Real.log_mul (by positivity) (Real.exp_pos 1).ne']
      exact Real.log_le_log (by positivity) hle
    dsimp only [A2_J]
    have hdiv_nn : 0 ≤ Real.log (2 * (N : ℝ) + 2) / Real.log (10001 / 10000 : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
    have hc := Nat.ceil_lt_add_one hdiv_nn
    have hdiv_le : Real.log (2 * (N : ℝ) + 2) / Real.log (10001 / 10000 : ℝ) ≤ 10001 * Real.log (2 * (N : ℝ) + 2) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have hlog_nn2 : 0 ≤ Real.log (2 * (N : ℝ) + 2) := Real.log_nonneg (by linarith)
      calc Real.log (2 * (N : ℝ) + 2) = Real.log (2 * (N : ℝ) + 2) * (10001 * (1 / 10001)) := by ring
        _ ≤ Real.log (2 * (N : ℝ) + 2) * (10001 * Real.log (10001 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_lb (by norm_num)) hlog_nn2
        _ = 10001 * Real.log (2 * (N : ℝ) + 2) * Real.log (10001 / 10000 : ℝ) := by ring
    push_cast
    linarith
  rw [heq_win, norm_mul]
  have hsum_norm : ‖∑ j ∈ Finset.range (A2_J N),
      ∑ p ∈ hiI N, (Real.log (p : ℝ) : ℂ) *
        (if Nat.Prime p ∧ p ≡ c [MOD 18] then
          ((A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
      (A2_J N : ℝ) * (2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) := by
    calc _ ≤ ∑ j ∈ Finset.range (A2_J N), ‖∑ p ∈ hiI N, (Real.log (p : ℝ) : ℂ) * _‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (A2_J N), (2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) :=
          Finset.sum_le_sum hblk_bd
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hm5_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  have hrp : (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith : (N : ℝ) ≤ 2 * (N : ℝ)) (by norm_num)
  calc ‖(modelNorm5 (z_chen N - 1) : ℂ)‖ * ‖_‖
      = modelNorm5 (z_chen N - 1) * ‖_‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hm5_nn]
    _ ≤ (C_m * Real.log (2 * (N : ℝ))) *
          ((20000 * (Real.log (2 * (N : ℝ)) + 1)) * (2 * Real.log (2 * (N : ℝ)) * (N : ℝ) ^ (1 - 52 / 1000000 : ℝ))) :=
        mul_le_mul hm5_le (hsum_norm.trans (mul_le_mul_of_nonneg_right hJ_le (by positivity))) (by positivity) (by positivity)
    _ ≤ (C_m * Real.log (2 * (N : ℝ))) *
          ((20000 * (2 * Real.log (2 * (N : ℝ)))) * (2 * Real.log (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ))) := by
        gcongr
        have h1log : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
          have hN200 : (200 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 200 ≤ 2 * N)
          have : Real.exp 1 ≤ 2 * (N : ℝ) := by linarith [Real.exp_one_lt_d9, hN200]
          exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
        linarith
    _ = (C_m * 80000) * Real.log (2 * (N : ℝ)) ^ 3 * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := by ring
    _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := by
        gcongr
        have h1 : (C_m * 80000) * Real.log (2 * (N : ℝ)) ^ 3 ≤
            (C_m * 80000 + 80000) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
          have : Real.log (2 * (N : ℝ)) ^ 3 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 3 :=
            pow_le_pow_left₀ hlog_nn (by linarith) 3
          nlinarith [pow_nonneg hlog_nn 3]
        exact h1.trans (by simpa using hlog3)
    _ = (2 * (N : ℝ)) ^ (1 / 10000000 + (1 - 52 / 1000000) : ℝ) :=
        (Real.rpow_add h2N_pos (1 / 10000000 : ℝ) (1 - 52 / 1000000 : ℝ)).symm
    _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)

lemma coprime_18_of_ge_five {d : ℕ} (hd : ∀ p : ℕ, p ∣ d → Nat.Prime p → 5 ≤ p) :
    Nat.Coprime 18 d := by
  refine Nat.coprime_of_dvd fun q hq hq18 hqd => ?_
  have h5 : 5 ≤ q := hd q hqd hq
  have hle : q ≤ 18 := Nat.le_of_dvd (by norm_num) hq18
  have hq2 : 2 ≤ q := hq.two_le
  have hnot : ¬ (q ∣ 18) := by
    intro hq18'
    rcases (show q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨
        q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hq (by decide) | exact absurd hq18' (by decide)
  exact hnot hq18

lemma count_range_modEq_le (q g : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (_hg : 0 < g) (hgq : g ∣ q)
    (hmod : ∀ r₁ ∈ Finset.range q, P r₁ → ∀ r₂ ∈ Finset.range q, P r₂ → r₁ ≡ r₂ [MOD g]) :
    ((Finset.range q).filter P).card ≤ q / g := by
  by_cases hne : ((Finset.range q).filter P).Nonempty
  · obtain ⟨r₀, hr0⟩ := hne
    have hr0_rng := (Finset.mem_filter.mp hr0).1
    have hr0_P := (Finset.mem_filter.mp hr0).2
    let f : ℕ → ℕ := fun r => r / g
    have hinj : Set.InjOn f ↑((Finset.range q).filter P) := by
      intro r₁ hr1 r₂ hr2 heq
      have h1 := Finset.mem_coe.mp hr1
      have h2 := Finset.mem_coe.mp hr2
      have hmod1 : r₁ ≡ r₀ [MOD g] :=
        hmod r₁ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2 r₀ hr0_rng hr0_P
      have hmod2 : r₂ ≡ r₀ [MOD g] :=
        hmod r₂ (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h2).2 r₀ hr0_rng hr0_P
      have hdiv_mod : r₁ % g = r₂ % g := hmod1.trans hmod2.symm
      dsimp only [f] at heq
      calc r₁ = g * (r₁ / g) + r₁ % g := (Nat.div_add_mod r₁ g).symm
        _ = g * (r₂ / g) + r₂ % g := by rw [heq, hdiv_mod]
        _ = r₂ := Nat.div_add_mod r₂ g
    have himg : ((Finset.range q).filter P).image f ⊆ Finset.range (q / g) := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨r, hr, rfl⟩
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul
        (by rw [Nat.mul_div_cancel' hgq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    calc ((Finset.range q).filter P).card
        = (((Finset.range q).filter P).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (q / g)).card := Finset.card_le_card himg
      _ = q / g := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma lcm_3_18_db_totient_ge (q₀ d_b : ℕ) (hq0 : 0 < q₀)
    (hdb_pos : 0 < d_b) (hdb_sq : Squarefree d_b) (hdb_cop18 : Nat.Coprime 18 d_b) :
    (q₀.totient * d_b.totient : ℕ) ≤
      (Nat.lcm (18 * d_b) q₀).totient * Nat.gcd (18 * d_b) q₀ := by
  have h18q_pos : 0 < Nat.lcm 18 q₀ := Nat.lcm_pos (by norm_num) hq0
  have hlcm_assoc : Nat.lcm (18 * d_b) q₀ = Nat.lcm (Nat.lcm 18 q₀) d_b := by
    have heq18 : 18 * d_b = Nat.lcm 18 d_b := hdb_cop18.lcm_eq_mul.symm
    rw [heq18, Nat.lcm_assoc, Nat.lcm_comm d_b q₀, ← Nat.lcm_assoc]
  have hgcd_eq : Nat.gcd (Nat.lcm 18 q₀) d_b = Nat.gcd q₀ d_b := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hdvd_mul : Nat.gcd (Nat.lcm 18 q₀) d_b ∣ 18 * q₀ :=
        (Nat.gcd_dvd_left _ _).trans (Nat.lcm_dvd_mul 18 q₀)
      have hcop18_g : Nat.Coprime (Nat.gcd (Nat.lcm 18 q₀) d_b) 18 :=
        (hdb_cop18.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _))
      exact hcop18_g.dvd_of_dvd_mul_left hdvd_mul
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_lcm_right 18 q₀))
        (Nat.gcd_dvd_right _ _)
  have hsq_tot := totient_lcm_ge_of_squarefree (Nat.lcm 18 q₀) d_b h18q_pos hdb_sq
  rw [hlcm_assoc]
  have hq0_tot : q₀.totient ≤ (Nat.lcm 18 q₀).totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr h18q_pos) (Nat.totient_dvd_of_dvd (Nat.dvd_lcm_right 18 q₀))
  have hgcd_le : Nat.gcd q₀ d_b ≤ Nat.gcd (18 * d_b) q₀ := by
    refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq0) ?_
    exact Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left d_b 18))
      (Nat.gcd_dvd_left _ _)
  calc q₀.totient * d_b.totient
      ≤ (Nat.lcm 18 q₀).totient * d_b.totient := Nat.mul_le_mul_right _ hq0_tot
    _ ≤ (Nat.lcm (Nat.lcm 18 q₀) d_b).totient * Nat.gcd (Nat.lcm 18 q₀) d_b := hsq_tot
    _ = (Nat.lcm (Nat.lcm 18 q₀) d_b).totient * Nat.gcd q₀ d_b := by rw [hgcd_eq]
    _ ≤ (Nat.lcm (Nat.lcm 18 q₀) d_b).totient * Nat.gcd (18 * d_b) q₀ :=
        Nat.mul_le_mul_left _ hgcd_le

lemma lcm_4_18_db_d_totient_ge (q₀ d_b d : ℕ) (hq0 : 0 < q₀)
    (hdb_pos : 0 < d_b) (hdb_sq : Squarefree d_b) (hdb_cop18 : Nat.Coprime 18 d_b)
    (hd_pos : 0 < d) (hd_sq : Squarefree d) (hd_cop : Nat.Coprime (18 * d_b) d) :
    (q₀.totient * d_b.totient * d.totient : ℕ) ≤
      (Nat.lcm (18 * d_b * d) q₀).totient * Nat.gcd (18 * d_b * d) q₀ := by
  have hmdb_pos : 0 < Nat.lcm (18 * d_b) q₀ := Nat.lcm_pos (Nat.mul_pos (by norm_num) hdb_pos) hq0
  have hlcm_assoc : Nat.lcm (18 * d_b * d) q₀ = Nat.lcm (Nat.lcm (18 * d_b) q₀) d := by
    have hmul : 18 * d_b * d = Nat.lcm (18 * d_b) d := hd_cop.lcm_eq_mul.symm
    rw [hmul, Nat.lcm_assoc, Nat.lcm_comm d q₀, ← Nat.lcm_assoc]
  have hgcd_d : Nat.gcd (Nat.lcm (18 * d_b) q₀) d = Nat.gcd d q₀ := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
      have hdvd_mul : Nat.gcd (Nat.lcm (18 * d_b) q₀) d ∣ (18 * d_b) * q₀ :=
        (Nat.gcd_dvd_left _ _).trans (Nat.lcm_dvd_mul _ _)
      have hcop : Nat.Coprime (Nat.gcd (Nat.lcm (18 * d_b) q₀) d) (18 * d_b) :=
        hd_cop.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact hcop.dvd_of_dvd_mul_left hdvd_mul
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_right _ q₀)) (Nat.gcd_dvd_left _ _)
  have hgcd_prod : Nat.gcd (18 * d_b * d) q₀ = Nat.gcd (18 * d_b) q₀ * Nat.gcd d q₀ := by
    have hcop_g : Nat.Coprime (Nat.gcd (18 * d_b) q₀) (Nat.gcd d q₀) :=
      (hd_cop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_trans ?_ (mul_dvd_mul (Nat.dvd_refl _) (Nat.dvd_refl _))
      -- Factor gcd into gcd with (18*d_b) and gcd with d
      have hgq : Nat.gcd (18 * d_b * d) q₀ ∣ q₀ := Nat.gcd_dvd_right _ _
      have hgd : Nat.gcd (18 * d_b * d) q₀ ∣ 18 * d_b * d := Nat.gcd_dvd_left _ _
      have hcop12 : ∀ a b c : ℕ, 0 < c → Nat.Coprime a b → c ∣ a * b →
          c = Nat.gcd a c * Nat.gcd b c := fun a b c hcpos hab hcab => by
        have ha : Nat.gcd a c ∣ a := Nat.gcd_dvd_left _ _
        have hb : Nat.gcd b c ∣ b := Nat.gcd_dvd_left _ _
        have hcab_cop : Nat.Coprime (Nat.gcd a c) (Nat.gcd b c) :=
          (hab.coprime_dvd_left ha).coprime_dvd_right hb
        refine Nat.dvd_antisymm ?_ (hcab_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        have hpos_g : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_right a hcpos
        have hcg : c / Nat.gcd a c ∣ (a / Nat.gcd a c) * b := by
          have hd2 : Nat.gcd a c ∣ c := Nat.gcd_dvd_right _ _
          rw [← Nat.mul_dvd_mul_iff_left hpos_g, Nat.mul_div_cancel' hd2,
            ← mul_assoc, Nat.mul_div_cancel' ha]
          exact hcab
        have hcop_quot : Nat.Coprime (c / Nat.gcd a c) (a / Nat.gcd a c) :=
          (Nat.coprime_div_gcd_div_gcd hpos_g).symm
        have hdvd_b : c / Nat.gcd a c ∣ b := hcop_quot.dvd_of_dvd_mul_left hcg
        have hdvd_g : c / Nat.gcd a c ∣ Nat.gcd b c :=
          Nat.dvd_gcd hdvd_b (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a c))
        have hd2 : Nat.gcd a c ∣ c := Nat.gcd_dvd_right _ _
        calc c = Nat.gcd a c * (c / Nat.gcd a c) := (Nat.mul_div_cancel' hd2).symm
          _ ∣ Nat.gcd a c * Nat.gcd b c := mul_dvd_mul_left _ hdvd_g
      have hgc_pos : 0 < Nat.gcd (18 * d_b * d) q₀ := Nat.gcd_pos_of_pos_right _ hq0
      have heq_gc : Nat.gcd (18 * d_b * d) q₀ =
          Nat.gcd (18 * d_b) (Nat.gcd (18 * d_b * d) q₀) * Nat.gcd d (Nat.gcd (18 * d_b * d) q₀) :=
        hcop12 (18 * d_b) d _ hgc_pos hd_cop hgd
      rw [heq_gc]
      exact mul_dvd_mul
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hgq))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hgq))
    · exact hcop_g.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ d)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left d _)) (Nat.gcd_dvd_right _ _))
  have hsq1 := totient_lcm_ge_of_squarefree (Nat.lcm (18 * d_b) q₀) d hmdb_pos hd_sq
  have hsq0 := lcm_3_18_db_totient_ge q₀ d_b hq0 hdb_pos hdb_sq hdb_cop18
  rw [hlcm_assoc, hgcd_prod]
  calc q₀.totient * d_b.totient * d.totient
      ≤ ((Nat.lcm (18 * d_b) q₀).totient * Nat.gcd (18 * d_b) q₀) * d.totient :=
        Nat.mul_le_mul_right _ hsq0
    _ = ((Nat.lcm (18 * d_b) q₀).totient * d.totient) * Nat.gcd (18 * d_b) q₀ := by ring
    _ ≤ ((Nat.lcm (Nat.lcm (18 * d_b) q₀) d).totient * Nat.gcd (Nat.lcm (18 * d_b) q₀) d) *
          Nat.gcd (18 * d_b) q₀ := Nat.mul_le_mul_right _ hsq1
    _ = (Nat.lcm (Nat.lcm (18 * d_b) q₀) d).totient * (Nat.gcd (18 * d_b) q₀ * Nat.gcd d q₀) := by
        rw [hgcd_d]; ring
open AnalyticNumberTheory.Sieve MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
  MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

private lemma totientNu_prime_local {p : ℕ} (hp : Nat.Prime p) :
    ChenBridge.totientNu p = 1 / ((p : ℝ) - 1) := by
  simp [ChenBridge.totientNu, hp.ne_zero, Nat.totient_prime hp, Nat.cast_sub hp.one_le]

private lemma mem_primeFactors_prodPrimesIco_mpr_local {lo hi p : ℕ}
    (hp : Nat.Prime p) (hlo : lo ≤ p) (hhi : p < hi) :
    p ∈ (ChenBridge.prodPrimesIco lo hi).primeFactors := by
  have hprod_pos : ChenBridge.prodPrimesIco lo hi ≠ 0 :=
    (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos).ne'
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hprod_pos⟩
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hp⟩)

private lemma totientSieve_hasDimOne_local :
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
    dsimp only [ChenBridge.totientSieve]
    rw [totientNu_prime_local (hs_p p hp).1]
  rw [hprod]
  have hb := hB s hs_p z₁ z₂ hz₁ hz₁₂ (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hlog1 : 0 < Real.log z₁ := Real.log_pos (by linarith)
  have hlog2 : 0 ≤ Real.log z₂ := Real.log_nonneg (by linarith)
  exact hb.trans (by gcongr; exact le_max_right _ _)

lemma prod_totient_sieve_split_local {lo mid hi : ℕ} (hlo : 5 ≤ lo) (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    sieveProductPrimeFactors (ChenBridge.totientSieve lo hi hlo) =
      sieveProductPrimeFactors (ChenBridge.totientSieve lo mid hlo) *
        ∏ p ∈ (Finset.Ico mid hi).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)) := by
  unfold sieveProductPrimeFactors ChenBridge.totientSieve
  dsimp only
  have hsplit : (ChenBridge.prodPrimesIco lo hi).primeFactors =
      (ChenBridge.prodPrimesIco lo mid).primeFactors ∪ (Finset.Ico mid hi).filter Nat.Prime := by
    ext p; constructor
    · intro hp
      have hpm := mem_primeFactors_prodPrimesIco.mp hp
      by_cases hlt : p < mid
      · exact Finset.mem_union_left _ (mem_primeFactors_prodPrimesIco_mpr_local hpm.1 hpm.2.1 hlt)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hpm.2.2⟩, hpm.1⟩)
    · intro hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · have hpm := mem_primeFactors_prodPrimesIco.mp hp1
        exact mem_primeFactors_prodPrimesIco_mpr_local hpm.1 hpm.2.1 (hpm.2.2.trans_le hmh)
      · have hfm := Finset.mem_filter.mp hp2
        have him := Finset.mem_Ico.mp hfm.1
        exact mem_primeFactors_prodPrimesIco_mpr_local hfm.2 (hlm.trans him.1) him.2
  have hdisj : Disjoint (ChenBridge.prodPrimesIco lo mid).primeFactors ((Finset.Ico mid hi).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 => by
      have := (mem_primeFactors_prodPrimesIco.mp hp1).2.2
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1; omega
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  exact Finset.prod_congr rfl fun p hp => by rw [totientNu_prime_local (Finset.mem_filter.mp hp).2]

lemma sieveProductPrimeFactors_totient_pos_local {lo hi : ℕ} (hlo : 5 ≤ lo) :
    0 < sieveProductPrimeFactors (ChenBridge.totientSieve lo hi hlo) := by
  unfold sieveProductPrimeFactors ChenBridge.totientSieve; dsimp only
  refine Finset.prod_pos fun p hp => ?_
  have hpm := mem_primeFactors_prodPrimesIco.mp hp
  rw [totientNu_prime_local hpm.1]
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo.trans hpm.2.1
  have : 1 / ((p : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

lemma totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (s.prod (id : ℕ → ℕ)).totient = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Nat.Prime a := hs a (Finset.mem_insert_self _ _)
    have ht : ∀ p ∈ t, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (t.prod id) := by
      refine Nat.Coprime.prod_right fun q hqt => ?_
      exact (ha.coprime_iff_not_dvd).mpr fun hqa =>
        hat (((Nat.prime_dvd_prime_iff_eq ha (ht q hqt)).mp hqa) ▸ hqt)
    rw [Finset.prod_insert hat, Finset.prod_insert hat, id_eq, Nat.totient_mul hcop,
      Nat.totient_prime ha, ih ht]

lemma sum_inv_totient_powerset_Ico_le :
    ∃ C_t : ℝ, 0 < C_t ∧ ∀ (a b : ℕ), 5 ≤ a → a ≤ b →
      ∑ s ∈ ((Finset.Ico a b).filter Nat.Prime).powerset,
        (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) ≤
        C_t * (Real.log (b : ℝ) + 1) := by
  obtain ⟨K, _, hK⟩ := totientSieve_hasDimOne_local
  refine ⟨(1 / Real.log 5) * (1 + K / Real.log 5) + 1, by positivity, ?_⟩
  intro a b ha hab
  let P := (Finset.Ico a b).filter Nat.Prime
  have hP_pr : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    exact ⟨hm.2, ha.trans (Finset.mem_Ico.mp hm.1).1⟩
  have hsum_eq : ∑ s ∈ P.powerset, (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) =
      ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) := by
    have hterm : ∀ s ∈ P.powerset,
        (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) =
          ∏ p ∈ s, (1 / ((p : ℝ) - 1)) := fun s hs => by
      have hsP : s ⊆ P := Finset.mem_powerset.mp hs
      have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => (hP_pr p (hsP hp)).1
      have htot := totient_prod_primes s hs_pr
      have hcast : (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
        rw [htot, Nat.cast_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp1 : 1 ≤ p := (hs_pr p hp).one_le
        simp [Nat.cast_sub hp1]
      rw [hcast, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => (one_div _).symm
    rw [Finset.sum_congr rfl hterm]
    have hadd := Finset.prod_add (fun p : ℕ => 1 / ((p : ℝ) - 1)) (fun _ : ℕ => (1 : ℝ)) P
    have hcomm : ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) = ∏ p ∈ P, (1 / ((p : ℝ) - 1) + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, hadd]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  have hprod_le : ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) ≤
      ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    refine prod_le_prod_nn_local P _ _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_pr p hp).2
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_pr p hp).2
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpm2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hl : 1 + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by field_simp; ring
      have hr : (1 - 1 / ((p : ℝ) - 1))⁻¹ = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        have hsub : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by field_simp; ring
        rw [hsub, inv_div]
      rw [hl, hr, div_le_div_iff₀ hpm1 hpm2]
      nlinarith
  have hdim := hK 5 b le_rfl (5 : ℝ) (b : ℝ) (by norm_num) (by exact_mod_cast (ha.trans hab))
  have hsub_P : P ⊆ (ChenBridge.totientSieve 5 b (le_refl 5)).prodPrimes.primeFactors.filter
      (fun p : ℕ => (5 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (b : ℝ)) := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    have hico := Finset.mem_Ico.mp hm.1
    refine Finset.mem_filter.mpr ⟨mem_primeFactors_prodPrimesIco_mpr_local hm.2 (ha.trans hico.1) hico.2,
      ⟨by exact_mod_cast (ha.trans hico.1), by exact_mod_cast hico.2⟩⟩
  have hge1 : ∀ p ∈ (ChenBridge.totientSieve 5 b (le_refl 5)).prodPrimes.primeFactors.filter
      (fun p : ℕ => (5 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (b : ℝ)),
      (1 : ℝ) ≤ (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹ := fun p hp => by
    have hm := mem_primeFactors_prodPrimesIco.mp (Finset.mem_filter.mp hp).1
    dsimp only [ChenBridge.totientSieve]
    rw [totientNu_prime_local hm.1]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hm.2.1
    have hlt1 : 1 - 1 / ((p : ℝ) - 1) < 1 := by
      have : (0 : ℝ) < 1 / ((p : ℝ) - 1) := one_div_pos.mpr (by linarith)
      linarith
    have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by
      have : 1 / ((p : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    exact (one_le_inv₀ hpos).mpr hlt1.le
  have hP_le_dim : ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      ∏ p ∈ (ChenBridge.totientSieve 5 b (le_refl 5)).prodPrimes.primeFactors.filter
        (fun p : ℕ => (5 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (b : ℝ)),
        (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹ := by
    have heq_f : ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))⁻¹ =
        ∏ p ∈ P, (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      dsimp only [ChenBridge.totientSieve]
      rw [totientNu_prime_local (hP_pr p hp).1]
    rw [heq_f]
    let big := (ChenBridge.totientSieve 5 b (le_refl 5)).prodPrimes.primeFactors.filter
      (fun p : ℕ => (5 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < (b : ℝ))
    have hsdiff : ∏ p ∈ big, (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹ =
        (∏ p ∈ big \ P, (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹) *
          ∏ p ∈ P, (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹ :=
      (Finset.prod_sdiff hsub_P).symm
    have hdiff_ge1 : (1 : ℝ) ≤ ∏ p ∈ big \ P, (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹ := by
      have hind : ∀ s : Finset ℕ, (∀ p ∈ s, (1 : ℝ) ≤ (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹) →
          (1 : ℝ) ≤ ∏ p ∈ s, (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹ := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert p s hps ih =>
          intro hs; rw [Finset.prod_insert hps]
          have hp1 := hs p (Finset.mem_insert_self p s)
          have hs1 := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
          nlinarith
      exact hind (big \ P) fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1
    have hP_nn : 0 ≤ ∏ p ∈ P, (1 - (ChenBridge.totientSieve 5 b (le_refl 5)).nu p)⁻¹ :=
      Finset.prod_nonneg fun p hp => le_trans zero_le_one (hge1 p (hsub_P hp))
    rw [hsdiff]
    nlinarith
  have hlog_nn : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ b))
  have hlog5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hdim_le : (Real.log (b : ℝ) / Real.log 5) * (1 + K / Real.log 5) ≤
      ((1 / Real.log 5) * (1 + K / Real.log 5) + 1) * (Real.log (b : ℝ) + 1) := by
    have h1 : (Real.log (b : ℝ) / Real.log 5) * (1 + K / Real.log 5) =
        ((1 / Real.log 5) * (1 + K / Real.log 5)) * Real.log (b : ℝ) := by ring
    rw [h1]
    have hK_nn : 0 ≤ (1 / Real.log 5) * (1 + K / Real.log 5) := by positivity
    nlinarith
  exact hsum_eq ▸ (hprod_le.trans (hP_le_dim.trans (hdim.trans hdim_le)))

lemma grh_log_ap_bound (inps : ChenGrhInputs.{0, 0}) (N M u : ℕ)
    (hN : 10 ≤ N) (hhi : ChenBridge.L_cut N ≤ N_cut N ∧ N_cut N ≤ 2 * N ∧ 10 ≤ N_cut N)
    (hM : 0 < M) (hu : Nat.Coprime u M)
    (hlogM : Real.log (2 * (M : ℝ) * (2 * (N : ℝ))) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1)) :
    ∀ k ∈ hiI N,
      ‖∑ p ∈ Finset.Ioc (N_cut N) k,
          (((if Nat.Prime p ∧ p ≡ u [MOD M] then Real.log (p : ℝ) else 0) -
              1 / (M.totient : ℝ) : ℝ) : ℂ)‖ ≤
        (40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
  intro k hk
  rw [hiI, Finset.mem_Ioc] at hk
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hk2 : 2 ≤ k := by omega
  have hNc2 : 2 ≤ N_cut N := by omega
  have hgrh_k := inps.grh_prog M u k hM hu hk2
  have hgrh_c := inps.grh_prog M u (N_cut N) hM hu hNc2
  have hk_bd : |∑ p ∈ (Finset.range (k + 1)).filter (fun p => p % M = u % M),
        ArithmeticFunction.vonMangoldt p - (k : ℝ) / (M.totient : ℝ)| ≤
      9 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
    grh_bound_mono M k N inps.grh_C _ hM (by omega) hk.2 inps.grh_C_pos.le hlogM h2N1 hgrh_k
  have hc_bd : |∑ p ∈ (Finset.range (N_cut N + 1)).filter (fun p => p % M = u % M),
        ArithmeticFunction.vonMangoldt p - (N_cut N : ℝ) / (M.totient : ℝ)| ≤
      9 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
    grh_bound_mono M (N_cut N) N inps.grh_C _ hM (by omega) hhi.2.1 inps.grh_C_pos.le hlogM h2N1 hgrh_c
  have hcomb : |∑ p ∈ Finset.Ioc (N_cut N) k,
        ((if p ≡ u [MOD M] then ArithmeticFunction.vonMangoldt p else 0) - 1 / (M.totient : ℝ))| ≤
      36 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    have hIoc_rng : ∀ m : ℕ,
        ∑ p ∈ Finset.Ioc 0 m, (if p ≡ u [MOD M] then ArithmeticFunction.vonMangoldt p else 0) =
          ∑ p ∈ (Finset.range (m + 1)).filter (fun p => p % M = u % M),
            ArithmeticFunction.vonMangoldt p := fun m => by
      have h0 : (0 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
      have hr : Finset.range (m + 1) = insert 0 (Finset.Ioc 0 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [Finset.sum_filter, hr, Finset.sum_insert (by simp)]
      have h0z : (if 0 % M = u % M then ArithmeticFunction.vonMangoldt 0 else 0) = 0 := by simp
      rw [h0z, zero_add]
      exact Finset.sum_congr rfl fun _ _ => rfl
    have hdiff_vM : ∑ p ∈ Finset.Ioc (N_cut N) k,
          (if p ≡ u [MOD M] then ArithmeticFunction.vonMangoldt p else 0) =
        (∑ p ∈ (Finset.range (k + 1)).filter (fun p => p % M = u % M), ArithmeticFunction.vonMangoldt p) -
          (∑ p ∈ (Finset.range (N_cut N + 1)).filter (fun p => p % M = u % M),
            ArithmeticFunction.vonMangoldt p) := by
      rw [← hIoc_rng k, ← hIoc_rng (N_cut N)]
      have huni : Finset.Ioc 0 k = Finset.Ioc 0 (N_cut N) ∪ Finset.Ioc (N_cut N) k := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc 0 (N_cut N)) (Finset.Ioc (N_cut N) k) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [Finset.mem_Ioc] at h1 h2; omega
      rw [huni, Finset.sum_union hdisj]; ring
    have hdiff_c : ∑ _p ∈ Finset.Ioc (N_cut N) k, (1 / (M.totient : ℝ)) =
        (k : ℝ) / (M.totient : ℝ) - (N_cut N : ℝ) / (M.totient : ℝ) := by
      simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      rw [Nat.cast_sub hk.1.le]; ring
    rw [Finset.sum_sub_distrib, hdiff_vM, hdiff_c]
    have hrew : ((∑ p ∈ (Finset.range (k + 1)).filter (fun p => p % M = u % M),
          ArithmeticFunction.vonMangoldt p -
          ∑ p ∈ (Finset.range (N_cut N + 1)).filter (fun p => p % M = u % M),
            ArithmeticFunction.vonMangoldt p) -
          ((k : ℝ) / (M.totient : ℝ) - (N_cut N : ℝ) / (M.totient : ℝ))) =
        (∑ p ∈ (Finset.range (k + 1)).filter (fun p => p % M = u % M),
          ArithmeticFunction.vonMangoldt p - (k : ℝ) / (M.totient : ℝ)) -
        (∑ p ∈ (Finset.range (N_cut N + 1)).filter (fun p => p % M = u % M),
          ArithmeticFunction.vonMangoldt p - (N_cut N : ℝ) / (M.totient : ℝ)) := by ring
    rw [hrew]
    have hC_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
    have hnn : 0 ≤ inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by positivity
    exact (abs_sub _ _).trans (by linarith [hk_bd, hc_bd, hnn])
  have hpp := prime_power_vonMangoldt_sum_le (2 * N) (by omega)
    (fun p => if p ∈ Finset.Ioc (N_cut N) k ∧ p ≡ u [MOD M] then (1 : ℝ) else 0)
    1 zero_le_one (fun p _ => by split_ifs <;> norm_num)
  have hpp_r : |∑ p ∈ Finset.Ioc (N_cut N) k,
      if p ≡ u [MOD M] then
        ((if Nat.Prime p then Real.log (p : ℝ) else 0) - ArithmeticFunction.vonMangoldt p)
      else 0| ≤
      2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * Real.sqrt (2 * (N : ℝ)) := by
    have heq_pp : ∑ p ∈ Finset.Ioc 0 (2 * N), (if ¬Nat.Prime p then
          ((ArithmeticFunction.vonMangoldt p *
            (if p ∈ Finset.Ioc (N_cut N) k ∧ p ≡ u [MOD M] then (1 : ℝ) else 0) : ℝ) : ℂ) else 0) =
        ((∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u [MOD M] then
            (ArithmeticFunction.vonMangoldt p - (if Nat.Prime p then Real.log (p : ℝ) else 0))
          else 0 : ℝ) : ℂ) := by
      have hsub_ioc : Finset.Ioc (N_cut N) k ⊆ Finset.Ioc 0 (2 * N) := fun p hp => by
        rw [Finset.mem_Ioc] at hp ⊢; omega
      rw [Complex.ofReal_sum, ← Finset.sum_subset hsub_ioc]
      · refine Finset.sum_congr rfl fun p hp => ?_
        by_cases hpr : Nat.Prime p <;> by_cases hpm : p ≡ u [MOD M] <;>
          simp [hp, hpr, hpm, ArithmeticFunction.vonMangoldt_apply_prime]
      · intro p hp hnp
        have : ¬ (p ∈ Finset.Ioc (N_cut N) k ∧ p ≡ u [MOD M]) := fun h => hnp h.1
        split_ifs <;> simp [this]
    rw [heq_pp, Complex.norm_real, Real.norm_eq_abs, ← abs_neg] at hpp
    have hneg : -(∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u [MOD M] then
          (ArithmeticFunction.vonMangoldt p - (if Nat.Prime p then Real.log (p : ℝ) else 0)) else 0) =
        ∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u [MOD M] then
          ((if Nat.Prime p then Real.log (p : ℝ) else 0) - ArithmeticFunction.vonMangoldt p) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hneg] at hpp
    have hnl : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
      have h1 := nat_log2_le_real_log (2 * N) (by omega)
      push_cast at h1 ⊢; linarith
    have hsqrt_le : ((2 * N).sqrt : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
      exact_mod_cast Real.nat_sqrt_le_real_sqrt
    have hlog_le : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
    have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    have hbound : 1 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * ((2 * N).sqrt : ℝ) * Real.log (2 * (N : ℝ)) ≤
        2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * Real.sqrt (2 * (N : ℝ)) := by
      calc 1 * ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) * ((2 * N).sqrt : ℝ) * Real.log (2 * (N : ℝ))
          ≤ 1 * (2 * (Real.log (2 * (N : ℝ)) + 1)) * Real.sqrt (2 * (N : ℝ)) *
              (Real.log (2 * (N : ℝ)) + 1) := by gcongr
        _ = 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * Real.sqrt (2 * (N : ℝ)) := by ring
    exact hpp.trans (by simpa only [hcast2N] using hbound)
  have heq_real : ((∑ p ∈ Finset.Ioc (N_cut N) k,
        (((if Nat.Prime p ∧ p ≡ u [MOD M] then Real.log (p : ℝ) else 0) - 1 / (M.totient : ℝ) : ℝ) : ℂ))) =
      ((∑ p ∈ Finset.Ioc (N_cut N) k,
        ((if p ≡ u [MOD M] then ArithmeticFunction.vonMangoldt p else 0) - 1 / (M.totient : ℝ)) +
        ∑ p ∈ Finset.Ioc (N_cut N) k,
          (if p ≡ u [MOD M] then ((if Nat.Prime p then Real.log (p : ℝ) else 0) -
            ArithmeticFunction.vonMangoldt p) else 0) : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpr : Nat.Prime p <;> by_cases hpm : p ≡ u [MOD M] <;> simp [hpr, hpm]; push_cast; ring
  rw [heq_real, Complex.norm_real, Real.norm_eq_abs]
  calc |∑ p ∈ Finset.Ioc (N_cut N) k,
          ((if p ≡ u [MOD M] then ArithmeticFunction.vonMangoldt p else 0) - 1 / (M.totient : ℝ)) +
        ∑ p ∈ Finset.Ioc (N_cut N) k,
          (if p ≡ u [MOD M] then ((if Nat.Prime p then Real.log (p : ℝ) else 0) -
            ArithmeticFunction.vonMangoldt p) else 0)|
      ≤ |∑ p ∈ Finset.Ioc (N_cut N) k,
          ((if p ≡ u [MOD M] then ArithmeticFunction.vonMangoldt p else 0) - 1 / (M.totient : ℝ))| +
        |∑ p ∈ Finset.Ioc (N_cut N) k,
          (if p ≡ u [MOD M] then ((if Nat.Prime p then Real.log (p : ℝ) else 0) -
            ArithmeticFunction.vonMangoldt p) else 0)| := abs_add_le _ _
    _ ≤ 36 * inps.grh_C * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
        2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * Real.sqrt (2 * (N : ℝ)) := add_le_add hcomb hpp_r
    _ ≤ (40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
        have hC_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
        have hsq_nn : 0 ≤ Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by positivity
        nlinarith

lemma z_chen_le_two_mul {N : ℕ} (hN : 10 ≤ N) : z_chen N ≤ 2 * N := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hfl : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hrp : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hlt : (z_chen N : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)

lemma dvd_finset_prod_primes_mem_image (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∀ {d : ℕ}, d ∣ P.prod (id : ℕ → ℕ) → d ∈ P.powerset.image (fun s => s.prod (id : ℕ → ℕ)) := by
  induction P using Finset.induction_on with
  | empty =>
    intro d hd
    have hd1 : d = 1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    subst hd1; simp
  | insert a t hat ih =>
    intro d hd
    have ha : Nat.Prime a := hP a (Finset.mem_insert_self _ _)
    have ht : ∀ p ∈ t, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hat, id_eq] at hd
    by_cases had : a ∣ d
    · rcases had with ⟨k, rfl⟩
      have hk : k ∣ t.prod id := (Nat.mul_dvd_mul_iff_left ha.pos).mp hd
      rcases Finset.mem_image.mp (ih ht hk) with ⟨u, hu, rfl⟩
      have hu_sub : u ⊆ t := Finset.mem_powerset.mp hu
      have hau : a ∉ u := fun h => hat (hu_sub h)
      refine Finset.mem_image.mpr ⟨insert a u, Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.insert_subset_insert a hu_sub
      · rw [Finset.prod_insert hau, id_eq]
    · have hcop : Nat.Coprime d a := (ha.coprime_iff_not_dvd.mpr had).symm
      have hd_t : d ∣ t.prod id := hcop.dvd_of_dvd_mul_left hd
      rcases Finset.mem_image.mp (ih ht hd_t) with ⟨u, hu, rfl⟩
      refine Finset.mem_image.mpr ⟨u, Finset.mem_powerset.mpr ?_, rfl⟩
      exact (Finset.mem_powerset.mp hu).trans (Finset.subset_insert a t)

private def A2_sign (k : ℕ) : ℝ := if Even k then 1 else -1

private noncomputable def A2_S_adm (N j p₁ : ℕ) : Finset (Finset ℕ) :=
  ((A2_P_prime_set N j).powerset).filter fun s =>
    let ps := s.sort (fun x1 x2 => x1 ≥ x2)
    s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
      ∀ i < ps.length, (!i.bodd) = true →
        (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁

private lemma A2_blk_lam_minus_main (inps : ChenGrhInputs.{0, 0})
    (N j c q₀ : ℕ) (a : ℤ) (β : ℝ)
    (hN100 : 100 ≤ N)
    (hhi : ChenBridge.L_cut N ≤ N_cut N ∧ N_cut N ≤ 2 * N ∧ 10 ≤ N_cut N)
    (hc18_cop : Nat.Coprime c 18)
    (hDb : 0 < D_b N ∧ (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ))
    (hDros : 0 < D_ros N ∧ (z_chen N : ℝ) ^ 2 ≤ (D_ros N : ℝ) ∧
      (D_ros N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ∧
      (D_ros N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ))
    (hY5 : 5 ≤ Y_mid N)
    (hq0_pos : 0 < q₀)
    (hq_beta : (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) ≤
      60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hP'_prop : ∀ p ∈ A2_P_prime_set N j, Nat.Prime p ∧ max 5 (Y_mid N) ≤ p ∧ p < z_chen N)
    (hP1_prop : ∀ p₁ ∈ A2_P1_set N j,
        Nat.Prime p₁ ∧ z_chen N ≤ p₁ ∧ p₁ ≤ ChenBridge.P_cut_chen N ∧
          ChenBridge.Dp_a2 (2 * N) p₁ * p₁ ≤ D_ros N ∧ 1 < ChenBridge.Dp_a2 (2 * N) p₁ ∧
          Nat.Coprime 18 p₁)
    (hs_prop : ∀ p₁ ∈ A2_P1_set N j, ∀ s ∈ A2_S_adm N j p₁,
        let d := p₁ * s.prod (id : ℕ → ℕ)
        0 < d ∧ Squarefree d ∧ p₁.Coprime (s.prod id) ∧
          (∀ q : ℕ, q ∣ d → Nat.Prime q → max 5 (Y_mid N) ≤ q) ∧
          Nat.Coprime 18 d ∧ d ≤ D_ros N ∧
          (∀ d_b ∈ B_set N, Nat.Coprime d_b d))
    (hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b)
    (hB_card : ((B_set N).card : ℝ) ≤ (D_b N : ℝ)) :
    ‖∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
      ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
        ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
          Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
            ((∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2 ∧
                p ≡ r₀ [MOD q₀] then ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) -
              (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
                  u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0)))‖ ≤
      ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        (2 * (N : ℝ)) ^ (1 - 4 / 10000 : ℝ) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hC_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have hhi_Ncut : N_cut N ≤ 2 * N := hhi.2.1
  let PS := (A2_P1_set N j).sigma (A2_S_adm N j)
  have hPS_card : (PS.card : ℝ) ≤ (D_ros N : ℝ) := by
    let g : (Σ _p1 : ℕ, Finset ℕ) → ℕ := fun x => x.1 * x.2.prod id
    have hinj : Set.InjOn g ↑PS := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
      have hxp1 := hP1_prop x.1 hx.1
      have hyp1 := hP1_prop y.1 hy.1
      have hxy' : x.1 * x.2.prod id = y.1 * y.2.prod id := hxy
      have hxp1_dvd : x.1 ∣ y.1 * y.2.prod id := by rw [← hxy']; exact dvd_mul_right _ _
      have hyp1_dvd : y.1 ∣ x.1 * x.2.prod id := by rw [hxy']; exact dvd_mul_right _ _
      have hx_lt_y : ¬ (x.1 ∣ y.2.prod id) := fun h => by
        rcases hdvd_finset_prod_prime hxp1.1 h with ⟨q, hqy, hxq⟩
        have hyP' := hP'_prop q (Finset.mem_powerset.mp (Finset.mem_filter.mp hy.2).1 hqy)
        rw [(Nat.prime_dvd_prime_iff_eq hxp1.1 hyP'.1).mp hxq] at hxp1
        omega
      have hy_lt_x : ¬ (y.1 ∣ x.2.prod id) := fun h => by
        rcases hdvd_finset_prod_prime hyp1.1 h with ⟨q, hqx, hyq⟩
        have hxP' := hP'_prop q (Finset.mem_powerset.mp (Finset.mem_filter.mp hx.2).1 hqx)
        rw [(Nat.prime_dvd_prime_iff_eq hyp1.1 hxP'.1).mp hyq] at hyp1
        omega
      have hx_dvd_y1 : x.1 ∣ y.1 := (hxp1.1.dvd_mul.mp hxp1_dvd).resolve_right hx_lt_y
      have hy_dvd_x1 : y.1 ∣ x.1 := (hyp1.1.dvd_mul.mp hyp1_dvd).resolve_right hy_lt_x
      have hp_eq : x.1 = y.1 := Nat.dvd_antisymm hx_dvd_y1 hy_dvd_x1
      have hs_prod_eq : x.2.prod id = y.2.prod id := by
        rw [← hp_eq] at hxy'; exact mul_left_cancel₀ hxp1.1.pos.ne' hxy'
      have hs_eq : x.2 = y.2 := by
        have pf_eq : ∀ t : Finset ℕ, (∀ q ∈ t, Nat.Prime q) → (t.prod id).primeFactors = t := fun t ht => by
          ext q; rw [Nat.mem_primeFactors]; constructor
          · rintro ⟨hq, hqd, _⟩
            rcases hdvd_finset_prod_prime hq hqd with ⟨r, hr, hqr⟩
            rwa [(Nat.prime_dvd_prime_iff_eq hq (ht r hr)).mp hqr]
          · intro hq
            exact ⟨ht q hq, Finset.dvd_prod_of_mem _ hq, (Finset.prod_pos fun r hr => (ht r hr).pos).ne'⟩
        have hx_pf : (x.2.prod id).primeFactors = x.2 :=
          pf_eq x.2 fun q hq => (hP'_prop q (Finset.mem_powerset.mp (Finset.mem_filter.mp hx.2).1 hq)).1
        have hy_pf : (y.2.prod id).primeFactors = y.2 :=
          pf_eq y.2 fun q hq => (hP'_prop q (Finset.mem_powerset.mp (Finset.mem_filter.mp hy.2).1 hq)).1
        rw [← hx_pf, ← hy_pf, hs_prod_eq]
      cases x; cases y; simp only at hp_eq hs_eq; subst hp_eq hs_eq; rfl
    have himg : PS.image g ⊆ Finset.Icc 1 (D_ros N) := fun v hv => by
      rw [Finset.mem_image] at hv; rcases hv with ⟨x, hx, rfl⟩
      rw [Finset.mem_sigma] at hx
      have hxs := hs_prop x.1 hx.1 x.2 hx.2
      exact Finset.mem_Icc.mpr ⟨hxs.1, hxs.2.2.2.2.2.1⟩
    calc (PS.card : ℝ) = ((PS.image g).card : ℝ) := by exact_mod_cast (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Icc 1 (D_ros N)).card : ℝ) := by exact_mod_cast Finset.card_le_card himg
      _ = (D_ros N : ℝ) := by rw [Nat.card_Icc]; simp
  have hterm_err : ∀ x ∈ PS, ∀ d_b ∈ B_set N, ∀ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
      ‖(∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (x.1 * x.2.prod id) ∣ p + 2 ∧
          p ≡ r₀ [MOD q₀] then ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) -
        (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (x.1 * x.2.prod id)) q₀,
            u ≡ c [MOD 18] ∧ d_b * (x.1 * x.2.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
            ((1 / (((Nat.lcm (18 * d_b * (x.1 * x.2.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
              Ex (β * (p : ℝ)) else 0))‖ ≤
        (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) *
          ((40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by
    intro x hx d_b hdb r₀ hr0
    rw [Finset.mem_sigma] at hx
    have hxs := hs_prop x.1 hx.1 x.2 hx.2
    have hdbp := hB_prop d_b hdb
    have hr0_cop : Nat.Coprime r₀ q₀ := (Finset.mem_filter.mp hr0).2
    let d := x.1 * x.2.prod id
    let M := Nat.lcm (18 * d_b * d) q₀
    have hM_pos : 0 < M := Nat.lcm_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hdbp.1) hxs.1) hq0_pos
    let S_u := (Finset.range M).filter (fun u => u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀])
    by_cases hSne : S_u.Nonempty
    · obtain ⟨u, hu⟩ := hSne
      have hu_lt : u < M := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hu_P := (Finset.mem_filter.mp hu).2
      have hP_iff : ∀ p : ℕ,
          (p ≡ c [MOD 18] ∧ d_b * d ∣ p + 2 ∧ p ≡ r₀ [MOD q₀]) ↔ p ≡ u [MOD M] := fun p => by
        have h18dbd_M : 18 * (d_b * d) ∣ M := by
          change 18 * (d_b * d) ∣ Nat.lcm (18 * d_b * d) q₀
          rw [← mul_assoc]; exact Nat.dvd_lcm_left _ _
        have h18_M : 18 ∣ M := (dvd_mul_right 18 (d_b * d)).trans h18dbd_M
        have hdbd_M : d_b * d ∣ M := (dvd_mul_left (d_b * d) 18).trans h18dbd_M
        have hq_M : q₀ ∣ M := Nat.dvd_lcm_right _ _
        constructor
        · rintro ⟨hp18, hpdbd, hpq⟩
          have h18d : 18 ∣ Int.natAbs ((p : ℤ) - u) := by
            rw [← Int.natCast_dvd]
            exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hp18.trans hu_P.1.symm)).symm
          have hdbd_i : d_b * d ∣ Int.natAbs ((p : ℤ) - u) := by
            rw [← Int.natCast_dvd]
            obtain ⟨k1, hk1⟩ := hpdbd; obtain ⟨k2, hk2⟩ := hu_P.2.1
            refine ⟨(k1 : ℤ) - k2, ?_⟩
            have h1 : (p : ℤ) + 2 = (d_b * d : ℕ) * k1 := by exact_mod_cast hk1
            have h2 : (u : ℤ) + 2 = (d_b * d : ℕ) * k2 := by exact_mod_cast hk2
            linarith
          have hcop_18_dbd : Nat.Coprime 18 (d_b * d) := hdbp.2.2.2.2.mul_right hxs.2.2.2.2.1
          have h18dbd : 18 * d_b * d ∣ Int.natAbs ((p : ℤ) - u) := by
            rw [mul_assoc]; exact hcop_18_dbd.mul_dvd_of_dvd_of_dvd h18d hdbd_i
          have hq_i : q₀ ∣ Int.natAbs ((p : ℤ) - u) := by
            rw [← Int.natCast_dvd]
            exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hpq.trans hu_P.2.2.symm)).symm
          have hM_i : M ∣ Int.natAbs ((p : ℤ) - u) := Nat.lcm_dvd h18dbd hq_i
          rw [← Int.natCast_dvd] at hM_i
          exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hM_i).symm
        · intro hpu
          refine ⟨(hpu.of_dvd h18_M).trans hu_P.1, ?_, (hpu.of_dvd hq_M).trans hu_P.2.2⟩
          exact (Nat.ModEq.dvd_iff ((hpu.of_dvd hdbd_M).add_right 2) (by rfl)).mpr hu_P.2.1
      have hu_cop : Nat.Coprime u M := by
        have hu_18 : Nat.Coprime u 18 := modEq_coprime hu_P.1 hc18_cop
        have hu_q0 : Nat.Coprime u q₀ := modEq_coprime hu_P.2.2 hr0_cop
        have hu_dbd : Nat.Coprime u (d_b * d) := by
          refine Nat.coprime_of_dvd fun q hq hqu hqd => ?_
          have hu2 : q ∣ 2 + u := Nat.add_comm u 2 ▸ (hqd.trans hu_P.2.1)
          have hq2 : q ∣ 2 := (Nat.dvd_add_left hqu).mp hu2
          have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2
          rcases hq.dvd_mul.mp hqd with hqdb | hqd'
          · have := (hdbp.2.2.2.1 q hqdb hq).1; omega
          · have := le_trans (le_max_left 5 (Y_mid N)) (hxs.2.2.2.1 q hqd' hq); omega
        have hM_mul : M ∣ 18 * (d_b * d) * q₀ := by
          calc M ∣ (18 * d_b * d) * q₀ := Nat.lcm_dvd_mul _ _
            _ = 18 * (d_b * d) * q₀ := by ring
        exact ((hu_18.mul_right hu_dbd).mul_right hu_q0).coprime_dvd_right hM_mul
      have hM_le2N2 : M ≤ (2 * N) ^ 2 := by
        have hM_le_prod : (M : ℝ) ≤ 18 * (D_b N : ℝ) * (D_ros N : ℝ) * (q₀ : ℝ) := by
          have h1 : M ≤ 18 * d_b * d * q₀ :=
            Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hdbp.1) hxs.1) hq0_pos)
              (Nat.lcm_dvd_mul _ _)
          have h1r : (M : ℝ) ≤ 18 * (d_b : ℝ) * (d : ℝ) * (q₀ : ℝ) := by exact_mod_cast h1
          calc (M : ℝ) ≤ 18 * (d_b : ℝ) * (d : ℝ) * (q₀ : ℝ) := h1r
            _ ≤ 18 * (D_b N : ℝ) * (D_ros N : ℝ) * (q₀ : ℝ) := by
                gcongr
                · exact_mod_cast hdbp.2.1
                · exact_mod_cast hxs.2.2.2.2.2.1
        have hq0_le_arc : (q₀ : ℝ) ≤ 60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
          have h1 : (1 : ℝ) ≤ 1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ) := by
            have : 0 ≤ 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ) := by positivity
            linarith
          exact (le_mul_of_one_le_right (by positivity) h1).trans hq_beta
        have hmul : (18 : ℝ) * (D_b N : ℝ) * (D_ros N : ℝ) * (q₀ : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
          have h1 : (18 : ℝ) * (D_b N : ℝ) * (D_ros N : ℝ) * (q₀ : ℝ) ≤
              1080 * (2 * (N : ℝ)) ^ (19 / 10000 + 1 / 2 + 17 / 10000 : ℝ) := by
            calc (18 : ℝ) * (D_b N : ℝ) * (D_ros N : ℝ) * (q₀ : ℝ)
                ≤ (18 * (2 * (N : ℝ)) ^ (19 / 10000 : ℝ)) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) *
                    (60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) := by
                    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hDb.2 (by norm_num))
                      hDros.2.2.2 (by positivity) (by positivity)) hq0_le_arc (by positivity) (by positivity)
              _ = 1080 * (2 * (N : ℝ)) ^ (19 / 10000 + 1 / 2 + 17 / 10000 : ℝ) := by
                  rw [Real.rpow_add h2N_pos, Real.rpow_add h2N_pos]; ring
          have h1080 : (1080 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
            have hcube : (16 : ℝ) ^ (3 : ℕ) ≤ ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) := by gcongr
            have hrp3 : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) = (2 * (N : ℝ)) ^ (3 / 100000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
            rw [hrp3] at hcube
            have hpow := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (3 / 100000 : ℝ) ≤ 1 / 10)
            linarith [hcube, hpow, show (1080 : ℝ) ≤ 16 ^ (3 : ℕ) by norm_num]
          calc (18 : ℝ) * (D_b N : ℝ) * (D_ros N : ℝ) * (q₀ : ℝ)
              ≤ 1080 * (2 * (N : ℝ)) ^ (19 / 10000 + 1 / 2 + 17 / 10000 : ℝ) := h1
            _ ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (19 / 10000 + 1 / 2 + 17 / 10000 : ℝ) :=
                mul_le_mul_of_nonneg_right h1080 (by positivity)
            _ = (2 * (N : ℝ)) ^ (1 / 10 + (19 / 10000 + 1 / 2 + 17 / 10000) : ℝ) :=
                (Real.rpow_add h2N_pos _ _).symm
            _ ≤ (2 * (N : ℝ)) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            _ = (2 * (N : ℝ)) ^ (2 : ℕ) := by norm_num
        exact_mod_cast hM_le_prod.trans hmul
      have hlogM : Real.log (2 * (M : ℝ) * (2 * (N : ℝ))) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by
        have h2M2N : 2 * (M : ℝ) * (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ 3 * 2 := by
          have hMr : (M : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by exact_mod_cast hM_le2N2
          calc 2 * (M : ℝ) * (2 * (N : ℝ)) ≤ 2 * (2 * (N : ℝ)) ^ 2 * (2 * (N : ℝ)) := by gcongr
            _ = (2 * (N : ℝ)) ^ 3 * 2 := by ring
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hle := Real.log_le_log (by positivity) h2M2N
        have hR : Real.log ((2 * (N : ℝ)) ^ 3 * 2) = 3 * Real.log (2 * (N : ℝ)) + Real.log 2 := by
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; ring
        rw [hR] at hle
        linarith
      have hgrh := grh_log_ap_bound inps N M u (by omega) hhi hM_pos hu_cop hlogM
      have hex_eq : ∃ u < M, u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] := ⟨u, hu_lt, hu_P⟩
      let a_M : ℕ → ℂ := fun p => ((if Nat.Prime p ∧ p ≡ u [MOD M] then Real.log (p : ℝ) else 0 : ℝ) : ℂ)
      let b_M : ℕ → ℂ := fun _ => ((1 / (M.totient : ℝ) : ℝ) : ℂ)
      have hab_k : ∀ k ∈ Finset.Ioc (N_cut N) (2 * N), ‖∑ p ∈ Finset.Ioc (N_cut N) k, (a_M p - b_M p)‖ ≤
          (40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := fun k hk => by
        simpa only [a_M, b_M, ← Complex.ofReal_sub] using hgrh k hk
      have hC_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
      have habel := abel_Ioc_Ex_bound (N_cut N) (2 * N) hhi_Ncut β a_M b_M
        ((40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2)
        (by positivity) hab_k
      have hdiff_eq : (∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * d ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
            ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) -
          (∑ p ∈ hiI N, (if ∃ u < M, u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
            ((1 / (M.totient : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) =
          ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (a_M p - b_M p) * Ex (β * (p : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [a_M, b_M, hP_iff p, hex_eq, ↓reduceIte]
        by_cases h : Nat.Prime p ∧ p ≡ u [MOD M]
        · simp [h]; ring
        · simp [h]
      rw [hdiff_eq]
      exact habel
    · have hno : ∀ p, ¬ (p ≡ c [MOD 18] ∧ d_b * d ∣ p + 2 ∧ p ≡ r₀ [MOD q₀]) := fun p hp =>
        hSne ⟨p % M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hM_pos),
          ⟨(Nat.mod_modEq p M |>.of_dvd
            ((dvd_mul_right 18 _).trans (by change 18 * (d_b * d) ∣ Nat.lcm (18 * d_b * d) q₀; rw [← mul_assoc]; exact Nat.dvd_lcm_left _ _))).trans hp.1,
          (Nat.ModEq.dvd_iff ((Nat.mod_modEq p M |>.of_dvd
            ((dvd_mul_left _ 18).trans (by change 18 * (d_b * d) ∣ Nat.lcm (18 * d_b * d) q₀; rw [← mul_assoc]; exact Nat.dvd_lcm_left _ _))).add_right 2)
            (by rfl)).mpr hp.2.1,
          (Nat.mod_modEq p M |>.of_dvd (Nat.dvd_lcm_right _ _)).trans hp.2.2⟩⟩⟩
      have hno_u : ¬ (∃ u < M, u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]) :=
        fun ⟨u, _, hu⟩ => hno u hu
      have hzero1 : ∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * d ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
          ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [hno p]
      have hzero2 : ∑ p ∈ hiI N, (if ∃ u < M, u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
          ((1 / (M.totient : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [hno_u]
      rw [hzero1, hzero2, sub_zero, norm_zero]
      positivity
  let f_ps : ℕ → Finset ℕ → ℂ := fun p₁ s =>
    ((A2_sign s.card : ℝ) : ℂ) *
      ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
        ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
          Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
            ((∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2 ∧
                p ≡ r₀ [MOD q₀] then ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) -
              (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
                  u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0)))
  have h_sigma : (∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, f_ps p₁ s) =
      ∑ x ∈ PS, f_ps x.1 x.2 :=
    Finset.sum_sigma' (A2_P1_set N j) (A2_S_adm N j) f_ps
  rw [h_sigma]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ PS, ‖((A2_sign x.2.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (x.1 * x.2.prod id) ∣ p + 2 ∧
                  p ≡ r₀ [MOD q₀] then ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) -
                (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (x.1 * x.2.prod id)) q₀,
                    u ≡ c [MOD 18] ∧ d_b * (x.1 * x.2.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                    ((1 / (((Nat.lcm (18 * d_b * (x.1 * x.2.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                      Ex (β * (p : ℝ)) else 0)))‖
      ≤ ∑ x ∈ PS, ∑ d_b ∈ B_set N, ∑ _r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
          (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) *
            ((40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show |A2_sign x.2.card| = 1 from by
          dsimp only [A2_sign]; split_ifs <;> norm_num, one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_b hdb => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right (abs_w_U_le_one N d_b) (norm_nonneg _)).trans ?_
        rw [one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₀ hr0 => ?_)
        rw [norm_mul, norm_Ex, one_mul]
        exact hterm_err x hx d_b hdb r₀ hr0
    _ = (PS.card : ℝ) * ((B_set N).card : ℝ) *
          ((((Finset.range q₀).filter (fun r => Nat.Coprime r q₀)).card : ℝ) *
          ((1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) *
            ((40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (D_ros N : ℝ) * (D_b N : ℝ) * ((q₀ : ℝ) *
          ((1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) *
            ((40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2))) := by
        have hq_filt : (((Finset.range q₀).filter (fun r => Nat.Coprime r q₀)).card : ℝ) ≤ (q₀ : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q₀)
        have hC_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
        have hc1 : 0 ≤ (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) *
            ((40 * inps.grh_C + 4) * Real.sqrt (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by
          positivity
        refine mul_le_mul (mul_le_mul hPS_card hB_card (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right hq_filt hc1) (by positivity) (by positivity)
    _ = (40 * inps.grh_C + 4) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          ((D_ros N : ℝ) * ((D_b N : ℝ) *
            (((q₀ : ℝ) * (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ))) *
            Real.sqrt (2 * (N : ℝ))))) := by ring
    _ ≤ (40 * inps.grh_C + 4) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          ((2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ)) * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) *
            ((60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)))) := by
        have hC_nn : 0 ≤ (40 * inps.grh_C + 4) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
          have : 0 ≤ inps.grh_C := inps.grh_C_pos.le; positivity
        refine mul_le_mul_of_nonneg_left ?_ hC_nn
        refine mul_le_mul hDros.2.2.1 ?_ (by positivity) (by positivity)
        refine mul_le_mul hDb.2 ?_ (by positivity) (by positivity)
        exact mul_le_mul hq_beta (le_of_eq (Real.sqrt_eq_rpow _)) (by positivity) (by positivity)
    _ = ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          (2 * (N : ℝ)) ^ (496 / 1000 + 19 / 10000 + 17 / 10000 + 1 / 2 : ℝ) := by
        rw [Real.rpow_add h2N_pos, Real.rpow_add h2N_pos, Real.rpow_add h2N_pos]; ring
    _ ≤ ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          (2 * (N : ℝ)) ^ (1 - 4 / 10000 : ℝ) := by
        have hC_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)

private lemma A2_bad_sum_bound
    (N j q₀ : ℕ) (C_t : ℝ)
    (hN100 : 100 ≤ N) (hCt_pos : 0 < C_t)
    (hY5 : 5 ≤ Y_mid N) (hYz : Y_mid N ≤ z_chen N)
    (hq0_pos : 0 < q₀)
    (hQ_fac_card : ((q₀.primeFactors.filter (fun r => max 5 (Y_mid N) ≤ r)).card : ℝ) ≤
      2 * (Real.log (2 * (N : ℝ)) + 1))
    (hP'_sum_tot : ∑ s ∈ (A2_P_prime_set N j).powerset,
      (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))
    (hP1_inv : ∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / ((p₁ : ℝ) - 1) ≤
      2 * (Real.log (2 * (N : ℝ)) + 1))
    (hP'_prop : ∀ p ∈ A2_P_prime_set N j, Nat.Prime p ∧ max 5 (Y_mid N) ≤ p ∧ p < z_chen N)
    (hP1_prop : ∀ p₁ ∈ A2_P1_set N j,
        Nat.Prime p₁ ∧ z_chen N ≤ p₁ ∧ p₁ ≤ ChenBridge.P_cut_chen N ∧
          ChenBridge.Dp_a2 (2 * N) p₁ * p₁ ≤ D_ros N ∧ 1 < ChenBridge.Dp_a2 (2 * N) p₁ ∧
          Nat.Coprime 18 p₁)
    (hs_prop : ∀ p₁ ∈ A2_P1_set N j, ∀ s ∈ A2_S_adm N j p₁,
        let d := p₁ * s.prod (id : ℕ → ℕ)
        0 < d ∧ Squarefree d ∧ p₁.Coprime (s.prod id) ∧
          (∀ q : ℕ, q ∣ d → Nat.Prime q → max 5 (Y_mid N) ≤ q) ∧
          Nat.Coprime 18 d ∧ d ≤ D_ros N ∧
          (∀ d_b ∈ B_set N, Nat.Coprime d_b d)) :
    ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
      (if ¬Nat.Coprime (p₁ * s.prod id) q₀ then
        (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) ≤
      (16 * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 3) *
        (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hY_ge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := Nat.le_ceil _
  let Q_fac := q₀.primeFactors.filter (fun r => max 5 (Y_mid N) ≤ r)
  have hterm_cov : ∀ p₁ ∈ A2_P1_set N j, ∀ s ∈ A2_S_adm N j p₁,
      (if ¬Nat.Coprime (p₁ * s.prod id) q₀ then
        (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) ≤
      ∑ r ∈ Q_fac,
        ((if r = p₁ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) +
         (if r ∈ s then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0)) := fun p₁ hp₁ s hs => by
    by_cases hcop : Nat.Coprime (p₁ * s.prod id) q₀
    · rw [if_neg (not_not.mpr hcop)]
      exact Finset.sum_nonneg fun _ _ => by positivity
    · rw [if_pos hcop]
      have hxs := hs_prop p₁ hp₁ s hs
      obtain ⟨r, hr_pr, hrd, hrq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
      have hr_fac : r ∈ Q_fac := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hr_pr, hrq, hq0_pos.ne'⟩, hxs.2.2.2.1 r hrd hr_pr⟩
      have hor : r = p₁ ∨ r ∈ s := by
        rcases hr_pr.dvd_mul.mp hrd with hrp1 | hrs
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr_pr (hP1_prop p₁ hp₁).1).mp hrp1)
        · rcases hdvd_finset_prod_prime hr_pr hrs with ⟨q, hqs, hrq'⟩
          have hqp := (hP'_prop q (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hqs)).1
          exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr_pr hqp).mp hrq' ▸ hqs)
      refine (Finset.single_le_sum (fun _ _ => by positivity) hr_fac).trans' ?_
      rcases hor with rfl | hrs
      · simp only [↓reduceIte, le_add_iff_nonneg_right]; split_ifs <;> positivity
      · simp only [↓reduceIte, hrs, le_add_iff_nonneg_left]; split_ifs <;> positivity
  have hY_inv : (1 : ℝ) / ((Y_mid N : ℝ) - 1) ≤ 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
    have hY5R : (5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY5
    have hYm1 : (1 / 2 : ℝ) * (Y_mid N : ℝ) ≤ (Y_mid N : ℝ) - 1 := by linarith
    calc (1 : ℝ) / ((Y_mid N : ℝ) - 1) ≤ (1 : ℝ) / ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)) := by
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
          rw [show (-55 / 1000000 : ℝ) = -(55 / 1000000) by norm_num, Real.rpow_neg h2N_pos.le]; ring
  have hr_bd : ∀ r ∈ Q_fac,
      ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
        ((if r = p₁ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) +
         (if r ∈ s then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0)) ≤
      (8 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
    intro r hr
    have hr_ge : max 5 (Y_mid N) ≤ r := (Finset.mem_filter.mp hr).2
    have hr_pr : Nat.Prime r := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have hr_m1_le : (1 : ℝ) / ((r : ℝ) - 1) ≤ 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
      have hYr : (Y_mid N : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_max_right 5 (Y_mid N)).trans hr_ge
      have hY5R : (5 : ℝ) ≤ (Y_mid N : ℝ) := by exact_mod_cast hY5
      exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans hY_inv
    have hpart1 : ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
        (if r = p₁ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) ≤
        2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) := by
      have heq_p1 : ∀ p₁ ∈ A2_P1_set N j,
          (∑ s ∈ A2_S_adm N j p₁, if r = p₁ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) ≤
          (if r = p₁ then (1 / ((r : ℝ) - 1)) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) else 0) := fun p₁ hp₁ => by
        by_cases hrp : r = p₁
        · subst hrp
          have hsplit_s : ∀ s ∈ A2_S_adm N j r,
              (1 : ℝ) / (((r * s.prod id).totient : ℕ) : ℝ) =
                (1 / ((r : ℝ) - 1)) * ((1 : ℝ) / ((s.prod id).totient : ℝ)) := fun s hs => by
            have hxs := hs_prop r hp₁ s hs
            rw [Nat.totient_mul hxs.2.2.1, Nat.totient_prime hr_pr, Nat.cast_mul,
              Nat.cast_sub hr_pr.one_le]
            norm_num; ring
          simp only [↓reduceIte]
          rw [Finset.sum_congr rfl hsplit_s, ← Finset.mul_sum]
          have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pr.two_le
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (by linarith))
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hP'_sum_tot
        · simp [hrp]
      calc ∑ p₁ ∈ A2_P1_set N j, _ ≤
            ∑ p₁ ∈ A2_P1_set N j, (if r = p₁ then (1 / ((r : ℝ) - 1)) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) else 0) :=
            Finset.sum_le_sum heq_p1
        _ ≤ (1 / ((r : ℝ) - 1)) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) := by
            by_cases hr_mem : r ∈ A2_P1_set N j
            · rw [Finset.sum_eq_single r]
              · simp
              · intro x _ hne; simp [hne.symm]
              · intro hn; exact absurd hr_mem hn
            · rw [Finset.sum_eq_zero fun x hx => if_neg (fun h : r = x => hr_mem (h ▸ hx))]
              have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pr.two_le
              exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hr_m1_le (by positivity)
    have hpart2 : ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
        (if r ∈ s then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) ≤
        2 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) *
          ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := by
      have heq_p2 : ∀ p₁ ∈ A2_P1_set N j,
          (∑ s ∈ A2_S_adm N j p₁, if r ∈ s then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) ≤
          (1 / ((p₁ : ℝ) - 1)) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) *
            ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := fun p₁ hp₁ => by
        let S_r : Finset (Finset ℕ) := (A2_S_adm N j p₁).filter (fun s => r ∈ s)
        have hSr_sum : (∑ s ∈ A2_S_adm N j p₁, if r ∈ s then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) =
            ∑ s ∈ S_r, (1 / ((p₁ : ℝ) - 1)) * (1 / ((r : ℝ) - 1)) *
              ((1 : ℝ) / (((s.erase r).prod id).totient : ℝ)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsr : r ∈ s := (Finset.mem_filter.mp hs).2
          have hs_adm : s ∈ A2_S_adm N j p₁ := (Finset.mem_filter.mp hs).1
          have hxs := hs_prop p₁ hp₁ s hs_adm
          have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq =>
            (hP'_prop q (Finset.mem_powerset.mp (Finset.mem_filter.mp hs_adm).1 hq)).1
          have htot_p1 : ((p₁ * s.prod id).totient : ℝ) = ((p₁ : ℝ) - 1) * ((s.prod id).totient : ℝ) := by
            rw [Nat.totient_mul hxs.2.2.1, Nat.totient_prime (hP1_prop p₁ hp₁).1, Nat.cast_mul,
              Nat.cast_sub (hP1_prop p₁ hp₁).1.one_le]
            norm_num
          have htot_s_nat : (s.prod id).totient = (r - 1) * ((s.erase r).prod id).totient := by
            rw [totient_prod_primes s hs_pr, ← Finset.mul_prod_erase s (fun q => q - 1) hsr,
              totient_prod_primes (s.erase r) (fun q hq => hs_pr q (Finset.mem_of_mem_erase hq))]
          have htot_s : ((s.prod id).totient : ℝ) = ((r : ℝ) - 1) * (((s.erase r).prod id).totient : ℝ) := by
            rw [htot_s_nat, Nat.cast_mul, Nat.cast_sub hr_pr.one_le]; norm_num
          rw [htot_p1, htot_s]
          simp only [one_div, mul_inv, mul_assoc]
        have hinj_er : Set.InjOn (fun s : Finset ℕ => s.erase r) ↑S_r := fun s₁ hs1 s₂ hs2 heq => by
          dsimp only [S_r] at hs1 hs2
          simp only [Finset.mem_coe, Finset.mem_filter] at hs1 hs2
          dsimp only at heq
          rw [← Finset.insert_erase hs1.2, ← Finset.insert_erase hs2.2, heq]
        have himg_er : S_r.image (fun s => s.erase r) ⊆ (A2_P_prime_set N j).powerset := fun t ht => by
          rw [Finset.mem_image] at ht; rcases ht with ⟨s, hs, rfl⟩
          rw [Finset.mem_powerset]
          exact (Finset.erase_subset r s).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
        calc ∑ s ∈ A2_S_adm N j p₁, _ =
              (1 / ((p₁ : ℝ) - 1)) * (1 / ((r : ℝ) - 1)) *
                ∑ s ∈ S_r, (1 : ℝ) / (((s.erase r).prod id).totient : ℝ) := by
                  rw [hSr_sum, Finset.mul_sum]
          _ = (1 / ((p₁ : ℝ) - 1)) * (1 / ((r : ℝ) - 1)) *
                ∑ t ∈ S_r.image (fun s => s.erase r), (1 : ℝ) / ((t.prod id).totient : ℝ) := by
                  congr 1
                  rw [Finset.sum_image (f := fun t : Finset ℕ => (1 : ℝ) / ((t.prod id).totient : ℝ))
                    (fun s₁ hs1 s₂ hs2 heq => hinj_er hs1 hs2 heq)]
          _ ≤ (1 / ((p₁ : ℝ) - 1)) * (1 / ((r : ℝ) - 1)) *
                ∑ t ∈ (A2_P_prime_set N j).powerset, (1 : ℝ) / ((t.prod id).totient : ℝ) := by
                  have hp2R : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (hP1_prop p₁ hp₁).1.two_le
                  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pr.two_le
                  refine mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg himg_er fun _ _ _ => by positivity)
                    (mul_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith)))
          _ ≤ (1 / ((p₁ : ℝ) - 1)) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ)) *
                ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) := by
                  have hp2R : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (hP1_prop p₁ hp₁).1.two_le
                  have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pr.two_le
                  have hmul1 : (1 / ((p₁ : ℝ) - 1)) * (1 / ((r : ℝ) - 1)) ≤
                      (1 / ((p₁ : ℝ) - 1)) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hr_m1_le (div_nonneg zero_le_one (by linarith))
                  exact mul_le_mul hmul1 hP'_sum_tot
                    (Finset.sum_nonneg fun _ _ => by positivity)
                    (mul_nonneg (div_nonneg zero_le_one (by linarith)) (by positivity))
          _ = _ := by ring
      calc ∑ p₁ ∈ A2_P1_set N j, _ ≤
            ∑ p₁ ∈ A2_P1_set N j, (1 / ((p₁ : ℝ) - 1)) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) *
              ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := Finset.sum_le_sum heq_p2
        _ = (∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / ((p₁ : ℝ) - 1)) *
              (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := by
            rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hP1_inv (by positivity)
    simp_rw [Finset.sum_add_distrib]
    have h1log : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
    calc _ ≤ 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) +
            2 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) *
              ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := add_le_add hpart1 hpart2
      _ ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) *
              ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) +
            2 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) *
              ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) := by
          have hnn_rhs : 0 ≤ 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) := by positivity
          have hstep : 1 * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) ≤
              (Real.log (2 * (N : ℝ)) + 1) * (2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1))) :=
            mul_le_mul_of_nonneg_right h1log hnn_rhs
          linarith [hstep]
      _ = 8 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by ring
  calc ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
        (if ¬Nat.Coprime (p₁ * s.prod id) q₀ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0)
      ≤ ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ∑ r ∈ Q_fac,
          ((if r = p₁ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) +
           (if r ∈ s then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0)) :=
          Finset.sum_le_sum fun p₁ hp₁ => Finset.sum_le_sum fun s hs => hterm_cov p₁ hp₁ s hs
    _ = ∑ r ∈ Q_fac, ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
          ((if r = p₁ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) +
           (if r ∈ s then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ ≤ ∑ _r ∈ Q_fac, (8 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := Finset.sum_le_sum hr_bd
    _ = (Q_fac.card : ℝ) * (8 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * (Real.log (2 * (N : ℝ)) + 1)) * (8 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hQ_fac_card (by positivity)) (by positivity)
    _ = 16 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by ring
    _ ≤ 16 * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 3 * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) := by
        have h1C : C_t + 1 ≤ (C_t + 1) ^ 2 := by nlinarith [hCt_pos]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1C (by norm_num)) (by positivity))
          (by positivity)

private lemma A2_blk_main_mismatch
    (N j c q₀ : ℕ) (a : ℤ) (β C_t : ℝ)
    (hN100 : 100 ≤ N) (hCt_pos : 0 < C_t)
    (hCt : ∀ a b : ℕ, 5 ≤ a → a ≤ b →
      ∑ s ∈ ((Finset.Ico a b).filter Nat.Prime).powerset,
        (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) ≤ C_t * (Real.log (b : ℝ) + 1))
    (hY5 : 5 ≤ Y_mid N) (hYz : Y_mid N ≤ z_chen N) (hj : j < A2_J N)
    (hq0_pos : 0 < q₀)
    (hq_2N : (q₀ : ℝ) ≤ 2 * (N : ℝ))
    (hY_ge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ))
    (hP'_prop : ∀ p ∈ A2_P_prime_set N j, Nat.Prime p ∧ max 5 (Y_mid N) ≤ p ∧ p < z_chen N)
    (hP1_prop : ∀ p₁ ∈ A2_P1_set N j,
        Nat.Prime p₁ ∧ z_chen N ≤ p₁ ∧ p₁ ≤ ChenBridge.P_cut_chen N ∧
          ChenBridge.Dp_a2 (2 * N) p₁ * p₁ ≤ D_ros N ∧ 1 < ChenBridge.Dp_a2 (2 * N) p₁ ∧
          Nat.Coprime 18 p₁)
    (hs_prop : ∀ p₁ ∈ A2_P1_set N j, ∀ s ∈ A2_S_adm N j p₁,
        let d := p₁ * s.prod (id : ℕ → ℕ)
        0 < d ∧ Squarefree d ∧ p₁.Coprime (s.prod id) ∧
          (∀ q : ℕ, q ∣ d → Nat.Prime q → max 5 (Y_mid N) ≤ q) ∧
          Nat.Coprime 18 d ∧ d ≤ D_ros N ∧
          (∀ d_b ∈ B_set N, Nat.Coprime d_b d))
    (hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b)
    (hB_sum_tot : ∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ) ≤ C_t * (Real.log (2 * (N : ℝ)) + 1))
    (hSβ_le : ‖∑ p ∈ hiI N, Ex (β * (p : ℝ))‖ ≤ 2 * (N : ℝ)) :
    ‖(∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
      ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
        ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
          Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
            (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
                u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                  Ex (β * (p : ℝ)) else 0))) -
      (∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                  u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0))‖ ≤
      (64 * (C_t + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 6) *
        (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hp1_s_diff : ∀ p₁ ∈ A2_P1_set N j,
      ‖∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
                    u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                    ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                      Ex (β * (p : ℝ)) else 0))) -
            (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                    u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                    ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                      Ex (β * (p : ℝ)) else 0)))‖ ≤
      ∑ s ∈ A2_S_adm N j p₁, if ¬Nat.Coprime (p₁ * s.prod id) q₀ then
        4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (C_t * (Real.log (2 * (N : ℝ)) + 1)) *
          (1 / (((p₁ * s.prod id).totient : ℕ) : ℝ)) * (2 * (N : ℝ)) else 0 := by
    intro p₁ hp₁
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
    have hxs := hs_prop p₁ hp₁ s hs
    let d := p₁ * s.prod id
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show |A2_sign s.card| = 1 from by
      dsimp only [A2_sign]; split_ifs <;> norm_num, one_mul]
    by_cases hcop_dq : Nat.Coprime d q₀
    · rw [if_neg (not_not.mpr hcop_dq)]
      have hzero : ∀ d_b ∈ B_set N,
          ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * d) q₀,
                  u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0))) -
          (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((1 / ((d.totient : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                  u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0))) = 0 := fun d_b hdb => by
        have hdbp := hB_prop d_b hdb
        let M_db := Nat.lcm (18 * d_b) q₀
        have hMdb_pos : 0 < M_db := Nat.lcm_pos (Nat.mul_pos (by norm_num) hdbp.1) hq0_pos
        have hcop_d_Mdb : Nat.Coprime d M_db := by
          have h1 : Nat.Coprime d (18 * d_b) := hxs.2.2.2.2.1.symm.mul_right (hxs.2.2.2.2.2.2 d_b hdb).symm
          exact (h1.mul_right hcop_dq).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
        have hlcm_eq : Nat.lcm (18 * d_b * d) q₀ = M_db * d := by
          have hcop18_d : Nat.Coprime (18 * d_b) d :=
            ((hxs.2.2.2.2.1.symm).mul_right (hxs.2.2.2.2.2.2 d_b hdb).symm).symm
          have hmul : 18 * d_b * d = Nat.lcm (18 * d_b) d := hcop18_d.lcm_eq_mul.symm
          rw [hmul, Nat.lcm_assoc, Nat.lcm_comm d q₀, ← Nat.lcm_assoc]
          exact hcop_d_Mdb.symm.lcm_eq_mul
        have htot_eq : (Nat.lcm (18 * d_b * d) q₀).totient = M_db.totient * d.totient := by
          rw [hlcm_eq, Nat.totient_mul hcop_d_Mdb.symm]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun r₀ _ => ?_
        have hex_iff : (∃ u < Nat.lcm (18 * d_b * d) q₀, u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]) ↔
            (∃ u < M_db, u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]) := by
          constructor
          · rintro ⟨u, _, hu18, hudbd, huq⟩
            refine ⟨u % M_db, Nat.mod_lt u hMdb_pos,
              ((Nat.mod_modEq u M_db).of_dvd ((dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _))).trans hu18,
              (Nat.ModEq.dvd_iff (((Nat.mod_modEq u M_db).of_dvd ((dvd_mul_left d_b 18).trans
                (Nat.dvd_lcm_left _ _))).add_right 2) (by rfl)).mpr ((dvd_mul_right d_b d).trans hudbd),
              ((Nat.mod_modEq u M_db).of_dvd (Nat.dvd_lcm_right _ _)).trans huq⟩
          · rintro ⟨u_db, hudb_lt, hu18, hudb, huq⟩
            let f : ℕ → ℕ := fun k => (u_db + k * M_db + 2) % d
            have hinj : Set.InjOn f ↑(Finset.range d) := fun k₁ hk1 k₂ hk2 heq => by
              have hk1_lt : k₁ < d := Finset.mem_range.mp hk1
              have hk2_lt : k₂ < d := Finset.mem_range.mp hk2
              have hmodeq : u_db + k₁ * M_db + 2 ≡ u_db + k₂ * M_db + 2 [MOD d] := heq
              have hdvd_i : (d : ℤ) ∣ ((k₁ : ℤ) - k₂) * M_db := by
                have hdvd1 := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmodeq)
                rcases hdvd1 with ⟨m, hm⟩
                refine ⟨-m, ?_⟩
                have hm' : ((u_db : ℤ) + k₂ * M_db + 2) - ((u_db : ℤ) + k₁ * M_db + 2) = d * m := by exact_mod_cast hm
                linarith
              have hcop_i : IsCoprime (d : ℤ) (M_db : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_d_Mdb
              have hdvd_k : (d : ℤ) ∣ (k₁ : ℤ) - k₂ := hcop_i.dvd_of_dvd_mul_right hdvd_i
              rcases hdvd_k with ⟨m, hm⟩
              have : |(k₁ : ℤ) - k₂| < d := by rw [abs_lt]; omega
              have hm0 : m = 0 := by
                by_contra hne
                have : (d : ℤ) ≤ |(k₁ : ℤ) - k₂| := by
                  rw [hm, abs_mul, Nat.abs_cast]
                  exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hne)
                omega
              rw [hm0, mul_zero] at hm
              omega
            have himg : (Finset.range d).image f = Finset.range d := Finset.eq_of_subset_of_card_le
              (fun v hv => by rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩; exact Finset.mem_range.mpr (Nat.mod_lt _ hxs.1))
              (by rw [Finset.card_image_of_injOn hinj])
            have h0_mem : 0 ∈ (Finset.range d).image f := by rw [himg]; exact Finset.mem_range.mpr hxs.1
            rcases Finset.mem_image.mp h0_mem with ⟨k, hk_rng, hfk⟩
            have hk_lt : k < d := Finset.mem_range.mp hk_rng
            let u := u_db + k * M_db
            have hu_lt : u < Nat.lcm (18 * d_b * d) q₀ := by
              rw [hlcm_eq]
              calc u_db + k * M_db < M_db + k * M_db := by linarith
                _ = (k + 1) * M_db := by ring
                _ ≤ d * M_db := Nat.mul_le_mul_right _ hk_lt
                _ = M_db * d := mul_comm _ _
            have hud_dvd : d ∣ u + 2 := Nat.dvd_of_mod_eq_zero hfk
            have hum_mod : u ≡ u_db [MOD M_db] := by
              show (u_db + k * M_db) % M_db = u_db % M_db
              simp [Nat.add_mul_mod_self_right]
            refine ⟨u, hu_lt,
              (hum_mod.of_dvd ((dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _))).trans hu18,
              ?_,
              (hum_mod.of_dvd (Nat.dvd_lcm_right _ _)).trans huq⟩
            have hudb_dvd : d_b ∣ u + 2 :=
              (Nat.ModEq.dvd_iff ((hum_mod.of_dvd ((dvd_mul_left d_b 18).trans
                (Nat.dvd_lcm_left _ _))).add_right 2) (by rfl)).mpr hudb
            exact (hxs.2.2.2.2.2.2 d_b hdb).mul_dvd_of_dvd_of_dvd hudb_dvd hud_dvd
        by_cases h2 : ∃ u < M_db, u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]
        · have h1 : ∃ u < Nat.lcm (18 * d_b * d) q₀, u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] :=
            hex_iff.mpr h2
          have h2' : ∃ u < Nat.lcm (18 * d_b) q₀, u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] := h2
          simp only [h1, h2', ↓reduceIte, htot_eq]
          have hMdb_pull : (∑ p ∈ hiI N,
                ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ))) =
              ((1 / (M_db.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, Ex (β * (p : ℝ)) := by
            rw [Finset.mul_sum]
          have htot_split : ((1 / ((M_db.totient * d.totient : ℕ) : ℝ) : ℝ) : ℂ) =
              ((1 / (d.totient : ℝ) : ℝ) : ℂ) * ((1 / (M_db.totient : ℝ) : ℝ) : ℂ) := by
            push_cast; rw [one_div_mul_one_div]; ring
          rw [← Finset.mul_sum, hMdb_pull, htot_split]; ring
        · have h1 : ¬ (∃ u < Nat.lcm (18 * d_b * d) q₀, u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]) :=
            mt hex_iff.mp h2
          have h2' : ¬ (∃ u < Nat.lcm (18 * d_b) q₀, u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]) := h2
          simp only [h1, h2', ↓reduceIte, Finset.sum_const_zero, mul_zero, sub_zero]
      have hzero_mul : ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
            ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * d) q₀,
                      u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0))) -
              (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) * ((1 / ((d.totient : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                      u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0))) = 0 :=
        Finset.sum_eq_zero fun d_b hdb => by rw [hzero d_b hdb, mul_zero]
      rw [hzero_mul, norm_zero]
    · rw [if_pos hcop_dq]
      refine (norm_sum_le _ _).trans ?_
      have hdb_bd : ∀ d_b ∈ B_set N,
          ‖((w_U N d_b : ℝ) : ℂ) *
            ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * d) q₀,
                      u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0))) -
              (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  ((1 / ((d.totient : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                      u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0)))‖ ≤
          4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (1 / (d_b.totient : ℝ)) *
            (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := fun d_b hdb => by
        have hdbp := hB_prop d_b hdb
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hw1 : |w_U N d_b| ≤ 1 := abs_w_U_le_one N d_b
        have hq0_sq := nat_div_totient_le_log_sq q₀ hq0_pos
        have hq0_log : (Real.log (q₀ : ℝ) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
          have hq1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq0_pos
          have hql_nn : 0 ≤ Real.log (q₀ : ℝ) + 1 := add_nonneg (Real.log_nonneg hq1) zero_le_one
          exact pow_le_pow_left₀ hql_nn (by gcongr) 2
        have hq_rat : (q₀ : ℝ) / (q₀.totient : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
          hq0_sq.trans hq0_log
        have hq_tot_pos : (0 : ℝ) < (q₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0_pos
        have hdb_tot_pos : (0 : ℝ) < (d_b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdbp.1
        have hd_tot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hxs.1
        let P1 : ℕ → Prop := fun r₀ =>
          ∃ u < Nat.lcm (18 * d_b * d) q₀, u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]
        let g1 := Nat.gcd (18 * d_b * d) q₀
        have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right _ hq0_pos
        have hP1_mod : ∀ r₁ ∈ Finset.range q₀, P1 r₁ → ∀ r₂ ∈ Finset.range q₀, P1 r₂ → r₁ ≡ r₂ [MOD g1] := by
          rintro r₁ _ ⟨u₁, _, hu1_18, hu1_dbd, hu1_q⟩ r₂ _ ⟨u₂, _, hu2_18, hu2_dbd, hu2_q⟩
          have hd18 : 18 ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
            rw [← Int.natCast_dvd]
            exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hu1_18.trans hu2_18.symm)).symm
          have hdbd_i : d_b * d ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
            rw [← Int.natCast_dvd]
            obtain ⟨k1, hk1⟩ := hu1_dbd; obtain ⟨k2, hk2⟩ := hu2_dbd
            refine ⟨(k1 : ℤ) - k2, ?_⟩
            have h1 : (u₁ : ℤ) + 2 = (d_b * d : ℕ) * k1 := by exact_mod_cast hk1
            have h2 : (u₂ : ℤ) + 2 = (d_b * d : ℕ) * k2 := by exact_mod_cast hk2
            linarith
          have hcop : Nat.Coprime 18 (d_b * d) := hdbp.2.2.2.2.mul_right hxs.2.2.2.2.1
          have h18dbd : 18 * d_b * d ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
            rw [mul_assoc]; exact hcop.mul_dvd_of_dvd_of_dvd hd18 hdbd_i
          have hg_u : g1 ∣ Int.natAbs ((u₁ : ℤ) - u₂) := (Nat.gcd_dvd_left _ _).trans h18dbd
          rw [← Int.natCast_dvd] at hg_u
          have hu_g : u₁ ≡ u₂ [MOD g1] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hg_u).symm
          exact (hu1_q.of_dvd (Nat.gcd_dvd_right _ _)).symm.trans (hu_g.trans (hu2_q.of_dvd (Nat.gcd_dvd_right _ _)))
        have hcard1 : (((Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P1 r)).card : ℝ) ≤
            (q₀ : ℝ) / (g1 : ℝ) := by
          have hle1 : ((Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P1 r)).card ≤
              ((Finset.range q₀).filter P1).card :=
            Finset.card_le_card fun r hr =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.2⟩
          exact (Nat.cast_le.mpr (hle1.trans (count_range_modEq_le q₀ g1 P1 hg1_pos (Nat.gcd_dvd_right _ _) hP1_mod))).trans
            Nat.cast_div_le
        have hT1_bd : ‖∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              (∑ p ∈ hiI N, (if P1 r₀ then
                ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0))‖ ≤
            (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (1 / (d_b.totient : ℝ)) * (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by
          have hrew1 : ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  (∑ p ∈ hiI N, (if P1 r₀ then
                    ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) =
              ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P1 r),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ p ∈ hiI N, Ex (β * (p : ℝ)) := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun r₀ _ => ?_
            by_cases hcopr : Nat.Coprime r₀ q₀ <;> by_cases hp1 : P1 r₀
            · simp [hcopr, hp1, ← Finset.mul_sum]; ring
            · simp [hcopr, hp1]
            · simp [hcopr, hp1]
            · simp [hcopr, hp1]
          rw [hrew1]
          have hM_tot_ge := lcm_4_18_db_d_totient_ge q₀ d_b d hq0_pos hdbp.1 hdbp.2.2.1 hdbp.2.2.2.2
            hxs.1 hxs.2.1 (hdbp.2.2.2.2.mul_right hxs.2.2.2.2.1 |>.symm |> fun _ =>
              ((hxs.2.2.2.2.1.symm).mul_right (hxs.2.2.2.2.2.2 d_b hdb).symm).symm)
          have hM_tot_pos : (0 : ℝ) < ((Nat.lcm (18 * d_b * d) q₀).totient : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr
              (Nat.lcm_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hdbp.1) hxs.1) hq0_pos)
          have hinv_le : ((q₀ : ℝ) / (g1 : ℝ)) * (1 / ((Nat.lcm (18 * d_b * d) q₀).totient : ℝ)) ≤
              (q₀ : ℝ) / (q₀.totient : ℝ) * (1 / (d_b.totient : ℝ)) * (1 / (d.totient : ℝ)) := by
            have hM_tot_geR : (q₀.totient : ℝ) * (d_b.totient : ℝ) * (d.totient : ℝ) ≤
                ((Nat.lcm (18 * d_b * d) q₀).totient : ℝ) * (g1 : ℝ) := by exact_mod_cast hM_tot_ge
            rw [show (q₀ : ℝ) / (g1 : ℝ) * (1 / ((Nat.lcm (18 * d_b * d) q₀).totient : ℝ)) =
                (q₀ : ℝ) / (((Nat.lcm (18 * d_b * d) q₀).totient : ℝ) * (g1 : ℝ)) by ring,
              show (q₀ : ℝ) / (q₀.totient : ℝ) * (1 / (d_b.totient : ℝ)) * (1 / (d.totient : ℝ)) =
                (q₀ : ℝ) / ((q₀.totient : ℝ) * (d_b.totient : ℝ) * (d.totient : ℝ)) by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hM_tot_geR
          refine (norm_sum_le _ _).trans ?_
          calc ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P1 r),
                  ‖Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                    ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ p ∈ hiI N, Ex (β * (p : ℝ))‖
              ≤ ∑ _r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P1 r),
                  (1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ)) * (2 * (N : ℝ)) := by
                refine Finset.sum_le_sum fun r₀ _ => ?_
                rw [norm_mul, norm_mul, norm_Ex, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left hSβ_le (by positivity)
            _ = (((Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P1 r)).card : ℝ) *
                  (1 / ((Nat.lcm (18 * d_b * d) q₀).totient : ℝ)) * (2 * (N : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ((q₀ : ℝ) / (g1 : ℝ)) * (1 / ((Nat.lcm (18 * d_b * d) q₀).totient : ℝ)) * (2 * (N : ℝ)) := by gcongr
            _ ≤ (q₀ : ℝ) / (q₀.totient : ℝ) * (1 / (d_b.totient : ℝ)) * (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by gcongr
            _ ≤ _ := by gcongr
        let P2 : ℕ → Prop := fun r₀ =>
          ∃ u < Nat.lcm (18 * d_b) q₀, u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]
        let g2 := Nat.gcd (18 * d_b) q₀
        have hg2_pos : 0 < g2 := Nat.gcd_pos_of_pos_right _ hq0_pos
        have hP2_mod : ∀ r₁ ∈ Finset.range q₀, P2 r₁ → ∀ r₂ ∈ Finset.range q₀, P2 r₂ → r₁ ≡ r₂ [MOD g2] := by
          rintro r₁ _ ⟨u₁, _, hu1_18, hu1_db, hu1_q⟩ r₂ _ ⟨u₂, _, hu2_18, hu2_db, hu2_q⟩
          have hd18 : 18 ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
            rw [← Int.natCast_dvd]
            exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hu1_18.trans hu2_18.symm)).symm
          have hdb_i : d_b ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by
            rw [← Int.natCast_dvd]
            obtain ⟨k1, hk1⟩ := hu1_db; obtain ⟨k2, hk2⟩ := hu2_db
            refine ⟨(k1 : ℤ) - k2, ?_⟩
            have h1 : (u₁ : ℤ) + 2 = (d_b : ℕ) * k1 := by exact_mod_cast hk1
            have h2 : (u₂ : ℤ) + 2 = (d_b : ℕ) * k2 := by exact_mod_cast hk2
            linarith
          have h18db : 18 * d_b ∣ Int.natAbs ((u₁ : ℤ) - u₂) := hdbp.2.2.2.2.mul_dvd_of_dvd_of_dvd hd18 hdb_i
          have hg_u : g2 ∣ Int.natAbs ((u₁ : ℤ) - u₂) := (Nat.gcd_dvd_left _ _).trans h18db
          rw [← Int.natCast_dvd] at hg_u
          have hu_g : u₁ ≡ u₂ [MOD g2] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hg_u).symm
          exact (hu1_q.of_dvd (Nat.gcd_dvd_right _ _)).symm.trans (hu_g.trans (hu2_q.of_dvd (Nat.gcd_dvd_right _ _)))
        have hcard2 : (((Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P2 r)).card : ℝ) ≤
            (q₀ : ℝ) / (g2 : ℝ) := by
          have hle1 : ((Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P2 r)).card ≤
              ((Finset.range q₀).filter P2).card :=
            Finset.card_le_card fun r hr =>
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.2⟩
          exact (Nat.cast_le.mpr (hle1.trans (count_range_modEq_le q₀ g2 P2 hg2_pos (Nat.gcd_dvd_right _ _) hP2_mod))).trans
            Nat.cast_div_le
        have hT2_bd : ‖∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) * ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
              (∑ p ∈ hiI N, (if P2 r₀ then
                ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0))‖ ≤
            (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (1 / (d_b.totient : ℝ)) * (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by
          have hrew2 : ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) * ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
                  (∑ p ∈ hiI N, (if P2 r₀ then
                    ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) =
              ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P2 r),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) * ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
                  ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ p ∈ hiI N, Ex (β * (p : ℝ)) := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun r₀ _ => ?_
            by_cases hcopr : Nat.Coprime r₀ q₀ <;> by_cases hp2 : P2 r₀
            · simp [hcopr, hp2, ← Finset.mul_sum]; ring
            · simp [hcopr, hp2]
            · simp [hcopr, hp2]
            · simp [hcopr, hp2]
          rw [hrew2]
          have hMdb_tot_ge := lcm_3_18_db_totient_ge q₀ d_b hq0_pos hdbp.1 hdbp.2.2.1 hdbp.2.2.2.2
          have hMdb_tot_pos : (0 : ℝ) < ((Nat.lcm (18 * d_b) q₀).totient : ℝ) := by
            exact_mod_cast Nat.totient_pos.mpr (Nat.lcm_pos (Nat.mul_pos (by norm_num) hdbp.1) hq0_pos)
          have hinv_le : ((q₀ : ℝ) / (g2 : ℝ)) * (1 / ((Nat.lcm (18 * d_b) q₀).totient : ℝ)) ≤
              (q₀ : ℝ) / (q₀.totient : ℝ) * (1 / (d_b.totient : ℝ)) := by
            have hgeR : (q₀.totient : ℝ) * (d_b.totient : ℝ) ≤
                ((Nat.lcm (18 * d_b) q₀).totient : ℝ) * (g2 : ℝ) := by exact_mod_cast hMdb_tot_ge
            rw [show (q₀ : ℝ) / (g2 : ℝ) * (1 / ((Nat.lcm (18 * d_b) q₀).totient : ℝ)) =
                (q₀ : ℝ) / (((Nat.lcm (18 * d_b) q₀).totient : ℝ) * (g2 : ℝ)) by ring,
              show (q₀ : ℝ) / (q₀.totient : ℝ) * (1 / (d_b.totient : ℝ)) =
                (q₀ : ℝ) / ((q₀.totient : ℝ) * (d_b.totient : ℝ)) by ring]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hgeR
          refine (norm_sum_le _ _).trans ?_
          calc ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P2 r),
                  ‖Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) * ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
                    ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ p ∈ hiI N, Ex (β * (p : ℝ))‖
              ≤ ∑ _r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P2 r),
                  (1 / (d.totient : ℝ)) * (1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ)) * (2 * (N : ℝ)) := by
                refine Finset.sum_le_sum fun r₀ _ => ?_
                rw [norm_mul, norm_mul, norm_mul, norm_Ex, one_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left hSβ_le (by positivity)
            _ = (((Finset.range q₀).filter (fun r => Nat.Coprime r q₀ ∧ P2 r)).card : ℝ) *
                  (1 / ((Nat.lcm (18 * d_b) q₀).totient : ℝ)) * (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ((q₀ : ℝ) / (g2 : ℝ)) * (1 / ((Nat.lcm (18 * d_b) q₀).totient : ℝ)) *
                  (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by gcongr
            _ ≤ (q₀ : ℝ) / (q₀.totient : ℝ) * (1 / (d_b.totient : ℝ)) * (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by gcongr
            _ ≤ _ := by gcongr
        have htri_in : ‖(∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * d) q₀,
                      u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0))) -
              (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) * ((1 / ((d.totient : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                      u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0))‖ ≤
            2 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (1 / (d_b.totient : ℝ)) *
              (1 / (d.totient : ℝ)) * (2 * (N : ℝ))) := by
          have hsub := norm_sub_le
            (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                (∑ p ∈ hiI N, (if P1 r₀ then
                  ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)))
            (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) * ((1 / (d.totient : ℝ) : ℝ) : ℂ) *
                (∑ p ∈ hiI N, (if P2 r₀ then
                  ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)))
          linarith [hsub, hT1_bd, hT2_bd]
        calc |w_U N d_b| * ‖(∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * d) q₀,
                      u ≡ c [MOD 18] ∧ d_b * d ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b * d) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0))) -
              (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) * ((1 / ((d.totient : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                      u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0))‖
            ≤ 1 * (2 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (1 / (d_b.totient : ℝ)) *
                (1 / (d.totient : ℝ)) * (2 * (N : ℝ)))) :=
              mul_le_mul hw1 htri_in (norm_nonneg _) zero_le_one
          _ ≤ _ := by
              have hnn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (1 / (d_b.totient : ℝ)) *
                  (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by positivity
              linarith
      refine (Finset.sum_le_sum hdb_bd).trans ?_
      calc ∑ d_b ∈ B_set N, 4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (1 / (d_b.totient : ℝ)) *
              (1 / (d.totient : ℝ)) * (2 * (N : ℝ))
          = 4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ)) *
              (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        _ ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (C_t * (Real.log (2 * (N : ℝ)) + 1)) *
              (1 / (d.totient : ℝ)) * (2 * (N : ℝ)) := by gcongr
  let Q_fac := q₀.primeFactors.filter (fun r => max 5 (Y_mid N) ≤ r)
  have hQ_fac_card : (Q_fac.card : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hsub_q : Q_fac ⊆ q₀.primeFactors := Finset.filter_subset _ _
    have hlen : q₀.primeFactors.card ≤ Nat.log 2 q₀ + 1 := by
      have h2pow : 2 ^ q₀.primeFactors.card ≤ q₀ := by
        have hdvd_sub : ∀ s : Finset ℕ, s ⊆ q₀.primeFactors → ∏ p ∈ s, p ∣ q₀ := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert p s hps ih =>
            intro hsub
            have hp := hsub (Finset.mem_insert_self p s)
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hqs =>
              hpr.coprime_iff_not_dvd.mpr fun h => hps <| by
                rwa [(Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_of_mem hqs)))).mp h]
            rw [Finset.prod_insert hps]
            exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
              (ih (fun q hq => hsub (Finset.mem_insert_of_mem hq)))
        have hdvd_q : ∏ p ∈ q₀.primeFactors, p ∣ q₀ := hdvd_sub q₀.primeFactors (Subset.refl _)
        calc 2 ^ q₀.primeFactors.card = ∏ _p ∈ q₀.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ q₀.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ q₀ := Nat.le_of_dvd hq0_pos hdvd_q
      exact (Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2pow).trans (Nat.le_succ _)
    have hnl : ((Nat.log 2 q₀ + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
      have hlogq : ((Nat.log 2 q₀ + 1 : ℕ) : ℝ) ≤ 2 * Real.log (q₀ : ℝ) + 2 := by
        by_cases hq2 : 2 ≤ q₀
        · exact nat_log2_le_real_log q₀ (by omega)
        · have : q₀ = 1 := by omega
          subst this; simp
      have : Real.log (q₀ : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by exact_mod_cast hq0_pos) hq_2N
      linarith
    have hcard_le : (Q_fac.card : ℝ) ≤ ((Nat.log 2 q₀ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_q).trans hlen
    exact hcard_le.trans hnl
  have hy_le_2N : (A2_y_blk N j : ℝ) ≤ 2 * (N : ℝ) := by
    have hyz : A2_y_blk N j ≤ z_chen N := by
      rw [← chen10_z_eq_z_chen]; exact A2_y_blk_le_z N j (by omega)
    exact_mod_cast hyz.trans (z_chen_le_two_mul (by omega))
  have hP'_sum_tot : ∑ s ∈ (A2_P_prime_set N j).powerset,
      (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
    by_cases hle : max 5 (Y_mid N) ≤ A2_y_blk N j
    · have hA2_pos : (0 : ℝ) < (A2_y_blk N j : ℝ) := by exact_mod_cast (by have := le_max_left 5 (Y_mid N); omega : 0 < A2_y_blk N j)
      calc _ ≤ C_t * (Real.log (A2_y_blk N j : ℝ) + 1) := hCt (max 5 (Y_mid N)) (A2_y_blk N j) (le_max_left _ _) hle
        _ ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log hA2_pos hy_le_2N) le_rfl) hCt_pos.le
        _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · push_neg at hle
      have hP_empty : A2_P_prime_set N j = ∅ := by
        rw [A2_P_prime_set, Finset.filter_eq_empty_iff]
        intro p hp; rw [Finset.mem_Ico] at hp; omega
      rw [hP_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty]
      simp only [Nat.totient_one, Nat.cast_one, div_one]
      have h1_c : (1 : ℝ) ≤ C_t + 1 := by linarith [hCt_pos]
      have h1_l : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
      exact one_le_mul_of_one_le_of_one_le h1_c h1_l
  have hP1_inv : ∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / ((p₁ : ℝ) - 1) ≤
      2 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hsub2N : A2_P1_set N j ⊆ Finset.Icc 1 (2 * N) := fun p₁ hp₁ => by
      have hp1_all := hP1_prop p₁ hp₁
      have hPcut_2N : ChenBridge.P_cut_chen N ≤ 2 * N := by
        have hfl : (ChenBridge.P_cut_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := Nat.floor_le (by positivity)
        have hrp : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ 2 * (N : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
        exact_mod_cast hfl.trans hrp
      exact Finset.mem_Icc.mpr ⟨hp1_all.1.pos, hp1_all.2.2.1.trans hPcut_2N⟩
    have hIcc := sum_inv_Icc_le (2 * N)
    have hmax : (max (1 : ℝ) ↑(2 * N)) = 2 * (N : ℝ) := by
      rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N))]; push_cast; ring
    rw [hmax] at hIcc
    calc ∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / ((p₁ : ℝ) - 1)
        ≤ ∑ p₁ ∈ A2_P1_set N j, 2 * ((1 : ℝ) / (p₁ : ℝ)) := by
          refine Finset.sum_le_sum fun p₁ hp₁ => ?_
          have hp2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (hP1_prop p₁ hp₁).1.two_le
          rw [show (2 : ℝ) * (1 / (p₁ : ℝ)) = 2 / (p₁ : ℝ) by ring, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = 2 * ∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / (p₁ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ p₁ ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (p₁ : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub2N fun _ _ _ => by positivity) zero_le_two
      _ ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by linarith
  have hbad_sum : ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
      (if ¬Nat.Coprime (p₁ * s.prod id) q₀ then
        (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) ≤
      (16 * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 3) *
        (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ) :=
    A2_bad_sum_bound N j q₀ C_t hN100 hCt_pos hY5 hYz hq0_pos hQ_fac_card hP'_sum_tot hP1_inv hP'_prop hP1_prop hs_prop
  have hmain_sub_eq :
      (∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
                  u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0))) -
      (∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                  u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0)) =
      ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
                    u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                    ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                      Ex (β * (p : ℝ)) else 0))) -
            (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                    u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                    ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                      Ex (β * (p : ℝ)) else 0))) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hmain_sub_eq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p₁ ∈ A2_P1_set N j,
        ‖∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
          ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
            ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
                      u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0))) -
              (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                  ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                  ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                      u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                      ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                        Ex (β * (p : ℝ)) else 0)))‖
      ≤ ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
          if ¬Nat.Coprime (p₁ * s.prod id) q₀ then
            4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (C_t * (Real.log (2 * (N : ℝ)) + 1)) *
              (1 / (((p₁ * s.prod id).totient : ℕ) : ℝ)) * (2 * (N : ℝ)) else 0 :=
          Finset.sum_le_sum hp1_s_diff
    _ = 4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (C_t * (Real.log (2 * (N : ℝ)) + 1)) * (2 * (N : ℝ)) *
          ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
            (if ¬Nat.Coprime (p₁ * s.prod id) q₀ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    _ ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) * (2 * (N : ℝ)) *
          ((16 * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 3) * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ)) := by
          have hnn1 : 0 ≤ ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
              if ¬Nat.Coprime (p₁ * s.prod id) q₀ then (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
          gcongr; linarith
    _ = (64 * (C_t + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 6) *
          ((2 * (N : ℝ)) ^ (1 : ℝ) * (2 * (N : ℝ)) ^ (-55 / 1000000 : ℝ)) := by
          rw [Real.rpow_one]; ring
    _ = (64 * (C_t + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 6) *
          (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 1; norm_num

private lemma A2_blk_main_minus_G2
    (N j c q₀ : ℕ) (a : ℤ) (β C_t : ℝ)
    (hN100 : 100 ≤ N)
    (hhi : ChenBridge.L_cut N ≤ N_cut N ∧ N_cut N ≤ 2 * N ∧ 10 ≤ N_cut N)
    (hc : c ∈ R18) (hc18_cop : Nat.Coprime c 18) (hCt_pos : 0 < C_t)
    (hCt : ∀ a b : ℕ, 5 ≤ a → a ≤ b →
      ∑ s ∈ ((Finset.Ico a b).filter Nat.Prime).powerset,
        (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) ≤ C_t * (Real.log (b : ℝ) + 1))
    (hY5 : 5 ≤ Y_mid N) (hYz : Y_mid N ≤ z_chen N) (hj : j < A2_J N)
    (hDb : 0 < D_b N ∧ (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ))
    (hP2_5 : 5 ≤ P_two N)
    (hG2w_ap : ∀ M₀ u₀ : ℕ, 0 < M₀ → M₀ ≤ (2 * N) ^ 2 → u₀.Coprime M₀ →
      (∀ p : ℕ, p ≡ u₀ [MOD M₀] → p.Coprime 6) →
      ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
        |(∑ p ∈ Finset.Ioc (N_cut N) k,
            if p ≡ u₀ [MOD M₀] then w_N N p * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p else 0) -
          ((k - N_cut N : ℕ) : ℝ) / (M₀.totient : ℝ)| ≤ 2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ))
    (hq0_pos : 0 < q₀)
    (hq_beta : (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) ≤
      60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hP'_prop : ∀ p ∈ A2_P_prime_set N j, Nat.Prime p ∧ max 5 (Y_mid N) ≤ p ∧ p < z_chen N)
    (hP1_prop : ∀ p₁ ∈ A2_P1_set N j,
        Nat.Prime p₁ ∧ z_chen N ≤ p₁ ∧ p₁ ≤ ChenBridge.P_cut_chen N ∧
          ChenBridge.Dp_a2 (2 * N) p₁ * p₁ ≤ D_ros N ∧ 1 < ChenBridge.Dp_a2 (2 * N) p₁ ∧
          Nat.Coprime 18 p₁)
    (hs_prop : ∀ p₁ ∈ A2_P1_set N j, ∀ s ∈ A2_S_adm N j p₁,
        let d := p₁ * s.prod (id : ℕ → ℕ)
        0 < d ∧ Squarefree d ∧ p₁.Coprime (s.prod id) ∧
          (∀ q : ℕ, q ∣ d → Nat.Prime q → max 5 (Y_mid N) ≤ q) ∧
          Nat.Coprime 18 d ∧ d ≤ D_ros N ∧
          (∀ d_b ∈ B_set N, Nat.Coprime d_b d))
    (hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b)
    (hB_card : ((B_set N).card : ℝ) ≤ (D_b N : ℝ)) :
    ‖(∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                  u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0)) -
      (∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0))‖ ≤
      (240 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
        (2 * (N : ℝ)) ^ (1 - 8 / 10000 : ℝ) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hhi_Ncut : N_cut N ≤ 2 * N := hhi.2.1
  have hq0_le_arc : (q₀ : ℝ) ≤ 60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ 1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ) := by
      have : 0 ≤ 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ) := by positivity
      linarith
    exact (le_mul_of_one_le_right (by positivity) h1).trans hq_beta
  have hcram_eq : ∀ p : ℕ, cramer5 (P_two N - 1) p = modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p := fun p => by
    dsimp only [cramer5, ind_lt, primes5]
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, and_imp]
    have hiff : (∀ q : ℕ, 5 ≤ q → q ≤ P_two N - 1 → Nat.Prime q → ¬ q ∣ p) ↔
        (∀ q : ℕ, 5 ≤ q → q < P_two N → Nat.Prime q → ¬ q ∣ p) :=
      forall_congr' fun q => ⟨fun h h5 hlt => h h5 (by have := hP2_5; omega),
        fun h h5 hle => h h5 (by have := hP2_5; omega)⟩
    by_cases h1 : ∀ q : ℕ, 5 ≤ q → q ≤ P_two N - 1 → Nat.Prime q → ¬ q ∣ p
    · rw [if_pos h1, if_pos (hiff.mp h1)]; ring
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]; ring
  have hdb_r0_bd : ∀ d_b ∈ B_set N, ∀ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
      ‖(∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
            u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
            ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) -
        (∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
            ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0))‖ ≤
      (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) * (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ)) := by
    intro d_b hdb r₀ hr0
    have hdbp := hB_prop d_b hdb
    have hr0_cop : Nat.Coprime r₀ q₀ := (Finset.mem_filter.mp hr0).2
    let M_db := Nat.lcm (18 * d_b) q₀
    have hMdb_pos : 0 < M_db := Nat.lcm_pos (Nat.mul_pos (by norm_num) hdbp.1) hq0_pos
    let S_u := (Finset.range M_db).filter (fun u => u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀])
    by_cases hSne : S_u.Nonempty
    · obtain ⟨u, hu⟩ := hSne
      have hu_lt : u < M_db := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hu_P := (Finset.mem_filter.mp hu).2
      have hP_iff : ∀ p : ℕ, (p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀]) ↔ p ≡ u [MOD M_db] := fun p => by
        have h18_M : 18 ∣ M_db := (dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _)
        have hdb_M : d_b ∣ M_db := (dvd_mul_left d_b 18).trans (Nat.dvd_lcm_left _ _)
        have hq_M : q₀ ∣ M_db := Nat.dvd_lcm_right _ _
        constructor
        · rintro ⟨hp18, hpdb, hpq⟩
          have hd18 : 18 ∣ Int.natAbs ((p : ℤ) - u) := by
            rw [← Int.natCast_dvd]
            exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hp18.trans hu_P.1.symm)).symm
          have hdb_i : d_b ∣ Int.natAbs ((p : ℤ) - u) := by
            rw [← Int.natCast_dvd]
            obtain ⟨k1, hk1⟩ := hpdb; obtain ⟨k2, hk2⟩ := hu_P.2.1
            refine ⟨(k1 : ℤ) - k2, ?_⟩
            have h1 : (p : ℤ) + 2 = (d_b : ℕ) * k1 := by exact_mod_cast hk1
            have h2 : (u : ℤ) + 2 = (d_b : ℕ) * k2 := by exact_mod_cast hk2
            linarith
          have h18db := hdbp.2.2.2.2.mul_dvd_of_dvd_of_dvd hd18 hdb_i
          have hq_i : q₀ ∣ Int.natAbs ((p : ℤ) - u) := by
            rw [← Int.natCast_dvd]
            exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hpq.trans hu_P.2.2.symm)).symm
          have hM_i : M_db ∣ Int.natAbs ((p : ℤ) - u) := Nat.lcm_dvd h18db hq_i
          rw [← Int.natCast_dvd] at hM_i
          exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hM_i).symm
        · intro hpu
          refine ⟨(hpu.of_dvd h18_M).trans hu_P.1, ?_, (hpu.of_dvd hq_M).trans hu_P.2.2⟩
          exact (Nat.ModEq.dvd_iff ((hpu.of_dvd hdb_M).add_right 2) (by rfl)).mpr hu_P.2.1
      have hu_cop : Nat.Coprime u M_db := by
        have hu_18 : Nat.Coprime u 18 := modEq_coprime hu_P.1 hc18_cop
        have hu_q0 : Nat.Coprime u q₀ := modEq_coprime hu_P.2.2 hr0_cop
        have hu_db : Nat.Coprime u d_b := by
          refine Nat.coprime_of_dvd fun q hq hqu hqd => ?_
          have hu2 : q ∣ 2 + u := Nat.add_comm u 2 ▸ (hqd.trans hu_P.2.1)
          have hq2 : q ∣ 2 := (Nat.dvd_add_left hqu).mp hu2
          have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2
          have := (hdbp.2.2.2.1 q hqd hq).1; omega
        exact ((hu_18.mul_right hu_db).mul_right hu_q0).coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      have hMdb_le : M_db ≤ (2 * N) ^ 2 := by
        have hM1 : (M_db : ℝ) ≤ 18 * (D_b N : ℝ) * (q₀ : ℝ) := by
          calc (M_db : ℝ) ≤ ((18 * d_b * q₀ : ℕ) : ℝ) :=
              Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by norm_num) hdbp.1) hq0_pos)
                (Nat.lcm_dvd_mul (18 * d_b) q₀))
            _ ≤ 18 * (D_b N : ℝ) * (q₀ : ℝ) := by push_cast; gcongr; exact_mod_cast hdbp.2.1
        have hM2 : 18 * (D_b N : ℝ) * (q₀ : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
          have h1 : 18 * (D_b N : ℝ) * (q₀ : ℝ) ≤ 1080 * (2 * (N : ℝ)) ^ (19 / 10000 + 17 / 10000 : ℝ) := by
            calc 18 * (D_b N : ℝ) * (q₀ : ℝ)
                ≤ 18 * (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) := by
                    gcongr; exact hDb.2
              _ = 1080 * (2 * (N : ℝ)) ^ (19 / 10000 + 17 / 10000 : ℝ) := by
                  rw [Real.rpow_add h2N_pos]; ring
          have h1080 : (1080 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
            have hcube : (16 : ℝ) ^ (3 : ℕ) ≤ ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) := by gcongr
            have hrp3 : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) = (2 * (N : ℝ)) ^ (3 / 100000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h2N_pos.le]; congr 1; norm_num
            rw [hrp3] at hcube
            have hpow := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (3 / 100000 : ℝ) ≤ 1 / 10)
            linarith [hcube, hpow, show (1080 : ℝ) ≤ 16 ^ (3 : ℕ) by norm_num]
          calc (18 : ℝ) * (D_b N : ℝ) * (q₀ : ℝ)
              ≤ 1080 * (2 * (N : ℝ)) ^ (19 / 10000 + 17 / 10000 : ℝ) := h1
            _ ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (19 / 10000 + 17 / 10000 : ℝ) :=
                mul_le_mul_of_nonneg_right h1080 (by positivity)
            _ = (2 * (N : ℝ)) ^ (1 / 10 + (19 / 10000 + 17 / 10000) : ℝ) := (Real.rpow_add h2N_pos _ _).symm
            _ ≤ (2 * (N : ℝ)) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
            _ = (2 * (N : ℝ)) ^ (2 : ℕ) := by norm_num
        exact_mod_cast hM1.trans hM2
      have hc6_cop : Nat.Coprime c 6 := hc18_cop.coprime_dvd_right (by norm_num : 6 ∣ 18)
      have hp_cop6 : ∀ p : ℕ, p ≡ u [MOD M_db] → Nat.Coprime p 6 := fun p hpu =>
        modEq_coprime (((hpu.of_dvd ((dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _))).trans hu_P.1).of_dvd
          (by norm_num : 6 ∣ 18)) hc6_cop
      have hap := hG2w_ap M_db u hMdb_pos hMdb_le hu_cop hp_cop6
      let a_M : ℕ → ℂ := fun _ => ((1 / (M_db.totient : ℝ) : ℝ) : ℂ)
      let b_M : ℕ → ℂ := fun p => ((if p ≡ u [MOD M_db] then
        w_N N p * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p else 0 : ℝ) : ℂ)
      have hab_k : ∀ k ∈ Finset.Ioc (N_cut N) (2 * N), ‖∑ p ∈ Finset.Ioc (N_cut N) k, (a_M p - b_M p)‖ ≤
          2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ) := fun k hk => by
        have hk_ap := hap k hk
        have hconst_c : ∑ _p ∈ Finset.Ioc (N_cut N) k, (1 / (M_db.totient : ℝ)) =
            ((k - N_cut N : ℕ) : ℝ) / (M_db.totient : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
        have hsum_eq : ∑ p ∈ Finset.Ioc (N_cut N) k, (a_M p - b_M p) =
            (((((k - N_cut N : ℕ) : ℝ) / (M_db.totient : ℝ)) -
              ∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u [MOD M_db] then
                w_N N p * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p else 0 : ℝ) : ℂ) := by
          rw [Finset.sum_sub_distrib, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub, hconst_c]
        rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact hk_ap
      have habel := abel_Ioc_Ex_bound (N_cut N) (2 * N) hhi_Ncut β a_M b_M
        (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ)) (by positivity) hab_k
      have hex_u : ∃ u < M_db, u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] := ⟨u, hu_lt, hu_P⟩
      have hdiff_eq : (∑ p ∈ hiI N, (if ∃ u < M_db, u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
            ((1 / (M_db.totient : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) -
          (∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
            ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) =
          ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (a_M p - b_M p) * Ex (β * (p : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [a_M, b_M, hex_u, hP_iff p, hcram_eq p, ↓reduceIte]
        by_cases h : p ≡ u [MOD M_db]
        · simp [h]; ring
        · simp [h]
      rw [hdiff_eq]
      exact habel
    · have hno : ∀ p, ¬ (p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀]) := fun p hp =>
        hSne ⟨p % M_db, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hMdb_pos),
          ⟨((Nat.mod_modEq p M_db).of_dvd ((dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _))).trans hp.1,
          (Nat.ModEq.dvd_iff (((Nat.mod_modEq p M_db).of_dvd ((dvd_mul_left d_b 18).trans
            (Nat.dvd_lcm_left _ _))).add_right 2) (by rfl)).mpr hp.2.1,
          ((Nat.mod_modEq p M_db).of_dvd (Nat.dvd_lcm_right _ _)).trans hp.2.2⟩⟩⟩
      have hno_u : ¬ (∃ u < Nat.lcm (18 * d_b) q₀, u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀]) :=
        fun ⟨u, _, hu⟩ => hno u hu
      rw [Finset.sum_eq_zero (fun p _ => if_neg hno_u), Finset.sum_eq_zero (fun p _ => by simp [hno p]),
        sub_zero, norm_zero]
      positivity
  have hy_le_2N : (A2_y_blk N j : ℝ) ≤ 2 * (N : ℝ) := by
    have hyz : A2_y_blk N j ≤ z_chen N := by
      rw [← chen10_z_eq_z_chen]; exact A2_y_blk_le_z N j (by omega)
    exact_mod_cast hyz.trans (z_chen_le_two_mul (by omega))
  have hP'_sum_tot : ∑ s ∈ (A2_P_prime_set N j).powerset,
      (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
    by_cases hle : max 5 (Y_mid N) ≤ A2_y_blk N j
    · have hA2_pos : (0 : ℝ) < (A2_y_blk N j : ℝ) := by exact_mod_cast (by have := le_max_left 5 (Y_mid N); omega : 0 < A2_y_blk N j)
      calc _ ≤ C_t * (Real.log (A2_y_blk N j : ℝ) + 1) := hCt (max 5 (Y_mid N)) (A2_y_blk N j) (le_max_left _ _) hle
        _ ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log hA2_pos hy_le_2N) le_rfl) hCt_pos.le
        _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · push_neg at hle
      have hP_empty : A2_P_prime_set N j = ∅ := by
        rw [A2_P_prime_set, Finset.filter_eq_empty_iff]
        intro p hp; rw [Finset.mem_Ico] at hp; omega
      rw [hP_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty]
      simp only [Nat.totient_one, Nat.cast_one, div_one]
      have h1_c : (1 : ℝ) ≤ C_t + 1 := by linarith [hCt_pos]
      have h1_l : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
      exact one_le_mul_of_one_le_of_one_le h1_c h1_l
  have hP1_inv : ∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / ((p₁ : ℝ) - 1) ≤
      2 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hsub2N : A2_P1_set N j ⊆ Finset.Icc 1 (2 * N) := fun p₁ hp₁ => by
      have hp1_all := hP1_prop p₁ hp₁
      have hPcut_2N : ChenBridge.P_cut_chen N ≤ 2 * N := by
        have hfl : (ChenBridge.P_cut_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := Nat.floor_le (by positivity)
        have hrp : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ 2 * (N : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
        exact_mod_cast hfl.trans hrp
      exact Finset.mem_Icc.mpr ⟨hp1_all.1.pos, hp1_all.2.2.1.trans hPcut_2N⟩
    have hIcc := sum_inv_Icc_le (2 * N)
    have hmax : (max (1 : ℝ) ↑(2 * N)) = 2 * (N : ℝ) := by
      rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ 2 * N))]; push_cast; ring
    rw [hmax] at hIcc
    calc ∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / ((p₁ : ℝ) - 1)
        ≤ ∑ p₁ ∈ A2_P1_set N j, 2 * ((1 : ℝ) / (p₁ : ℝ)) := by
          refine Finset.sum_le_sum fun p₁ hp₁ => ?_
          have hp2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (hP1_prop p₁ hp₁).1.two_le
          rw [show (2 : ℝ) * (1 / (p₁ : ℝ)) = 2 / (p₁ : ℝ) by ring, div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = 2 * ∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / (p₁ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ p₁ ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (p₁ : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub2N fun _ _ _ => by positivity) zero_le_two
      _ ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by linarith
  have htot_sum : ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
      (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) ≤
      2 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    calc ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ)
        = ∑ p₁ ∈ A2_P1_set N j, (1 / ((p₁ : ℝ) - 1)) *
            ∑ s ∈ A2_S_adm N j p₁, (1 : ℝ) / ((s.prod id).totient : ℝ) := by
          refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hxs := hs_prop p₁ hp₁ s hs
          rw [Nat.totient_mul hxs.2.2.1, Nat.totient_prime (hP1_prop p₁ hp₁).1, Nat.cast_mul,
            Nat.cast_sub (hP1_prop p₁ hp₁).1.one_le]
          norm_num; ring
      _ ≤ ∑ p₁ ∈ A2_P1_set N j, (1 / ((p₁ : ℝ) - 1)) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) := by
          refine Finset.sum_le_sum fun p₁ hp₁ => ?_
          have hp2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (hP1_prop p₁ hp₁).1.two_le
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (by linarith))
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hP'_sum_tot
      _ = (∑ p₁ ∈ A2_P1_set N j, (1 : ℝ) / ((p₁ : ℝ) - 1)) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (Real.log (2 * (N : ℝ)) + 1)) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) :=
          mul_le_mul_of_nonneg_right hP1_inv (by positivity)
      _ = 2 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
  have hmain_sub_eq :
      (∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                  u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                  ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    Ex (β * (p : ℝ)) else 0)) -
      (∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) =
      ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                    u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                    ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                      Ex (β * (p : ℝ)) else 0)) -
            (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                  ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0))) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hmain_sub_eq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p₁ ∈ A2_P1_set N j, ‖∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                    u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                    ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                      Ex (β * (p : ℝ)) else 0)) -
            (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                  ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)))‖
      ≤ ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) *
          ((D_b N : ℝ) * (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) *
            (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ))) := by
        refine Finset.sum_le_sum fun p₁ _ => ?_
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show |A2_sign s.card| = 1 from by
          dsimp only [A2_sign]; split_ifs <;> norm_num, one_mul]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ d_b ∈ B_set N, ‖((w_U N d_b : ℝ) : ℂ) *
              ((∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                  Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                    ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                        u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                        ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                          Ex (β * (p : ℝ)) else 0)) -
                (∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                  Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                    ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                      ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)))‖
            ≤ ∑ d_b ∈ B_set N, ∑ _r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
                (1 / (((p₁ * s.prod id).totient : ℕ) : ℝ)) *
                ((1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) * (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ))) := by
              refine Finset.sum_le_sum fun d_b hdb => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
              refine (mul_le_mul_of_nonneg_right (abs_w_U_le_one N d_b) (norm_nonneg _)).trans ?_
              rw [one_mul]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₀ hr0 => ?_)
              have hrew : Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                    ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                        u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                        ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                          Ex (β * (p : ℝ)) else 0)) -
                  Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                    ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                    (∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                      ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) =
                  (Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                    ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ)) *
                    ((∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
                        u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                        ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                          Ex (β * (p : ℝ)) else 0)) -
                      (∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                        ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0))) := by ring
              rw [hrew, norm_mul, norm_mul, norm_Ex, one_mul, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hdb_r0_bd d_b hdb r₀ hr0) (by positivity)
          _ = ((B_set N).card : ℝ) * (((Finset.range q₀).filter (fun r => Nat.Coprime r q₀)).card : ℝ) *
                ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ)) *
                  ((1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) * (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ)))) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (D_b N : ℝ) * (q₀ : ℝ) *
                ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ)) *
                  ((1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) * (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ)))) := by
              have hqf : (((Finset.range q₀).filter (fun r => Nat.Coprime r q₀)).card : ℝ) ≤ (q₀ : ℝ) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q₀)
              exact mul_le_mul_of_nonneg_right (mul_le_mul hB_card hqf (by positivity) (by positivity)) (by positivity)
          _ = (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ) *
                ((D_b N : ℝ) * (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) *
                  (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ))) := by ring
    _ = (∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, (1 : ℝ) / (((p₁ * s.prod id).totient : ℕ) : ℝ)) *
          (((D_b N : ℝ) * ((q₀ : ℝ) * (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)))) *
            (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ (2 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))) *
            (2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ))) := by
        refine mul_le_mul htot_sum (mul_le_mul_of_nonneg_right
          (mul_le_mul hDb.2 hq_beta (by positivity) (by positivity)) (by positivity))
          (by positivity) (by positivity)
    _ = (240 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (2 * (N : ℝ)) ^ (19 / 10000 + 17 / 10000 + (1 - 44 / 10000) : ℝ) := by
        rw [Real.rpow_add h2N_pos, Real.rpow_add h2N_pos]; ring
    _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by positivity)

private lemma A2_blk_props_aux (N j : ℕ)
    (hN100 : 100 ≤ N) (hY5 : 5 ≤ Y_mid N) (hYz : Y_mid N ≤ z_chen N)
    (hDros : 0 < D_ros N ∧ (z_chen N : ℝ) ^ 2 ≤ (D_ros N : ℝ) ∧
      (D_ros N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ∧
      (D_ros N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ))
    (h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b) :
    (∀ p₁ ∈ A2_P1_set N j,
      Nat.Prime p₁ ∧ z_chen N ≤ p₁ ∧ p₁ ≤ ChenBridge.P_cut_chen N ∧
        ChenBridge.Dp_a2 (2 * N) p₁ * p₁ ≤ D_ros N ∧ 1 < ChenBridge.Dp_a2 (2 * N) p₁ ∧
        Nat.Coprime 18 p₁) ∧
    (∀ p ∈ A2_P_prime_set N j, Nat.Prime p ∧ max 5 (Y_mid N) ≤ p ∧ p < z_chen N) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  refine ⟨fun p₁ hp₁ => ?_, fun p hp => ?_⟩
  · have hm := (Finset.mem_filter.mp hp₁).1
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hz_p1 : z_chen N ≤ p₁ := by rw [← chen10_z_eq_z_chen]; exact hm.1.1
    have hp1_pr := hm.2
    have hDp_p1_le : ChenBridge.Dp_a2 (2 * N) p₁ * p₁ ≤ D_ros N := by
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
      have hfl : (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≤
          (z_chen N : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) := by
        dsimp only [ChenBridge.Dp_a2]; rw [task_z_eq_z_chen]; exact Nat.floor_le (by positivity)
      have hmul : (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) * (p₁ : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 :=
        (mul_le_mul_of_nonneg_right hfl hp1_pos.le).trans_eq (div_mul_cancel₀ _ hp1_pos.ne')
      have hD_ge : (z_chen N : ℝ) ^ ChenBridge.chen_s0 ≤ (D_ros N : ℝ) := by
        dsimp only [D_ros, ChenBridge.chen_s0]; exact Nat.le_ceil _
      exact_mod_cast hmul.trans hD_ge
    have hDp_gt1 : 1 < ChenBridge.Dp_a2 (2 * N) p₁ := by
      have hp1_le2N : (p₁ : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
        (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by positivity))
      have hzs : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 := by
        have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
        have hs0 : ChenBridge.chen_s0 = 496 / 125 := rfl
        have heq : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) = ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ ChenBridge.chen_s0 := by
          rw [← Real.rpow_mul h2N_pos.le, hs0]; congr 1; norm_num
        rw [heq]; exact Real.rpow_le_rpow (by positivity) hz_ge (by rw [hs0]; norm_num)
      have hdiv_ge : (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) := by
        have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
        rw [le_div_iff₀ hp1_pos]
        calc (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) * (p₁ : ℝ)
            ≤ (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
              mul_le_mul_of_nonneg_left hp1_le2N (by positivity)
          _ = (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
          _ ≤ (z_chen N : ℝ) ^ ChenBridge.chen_s0 := hzs
      have h2p : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (16332 / 100000 : ℝ) :=
        h4.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      have hfl_lt : (z_chen N : ℝ) ^ ChenBridge.chen_s0 / (p₁ : ℝ) < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) + 1 := by
        dsimp only [ChenBridge.Dp_a2]; rw [task_z_eq_z_chen]; exact Nat.lt_floor_add_one _
      have h2r : (2 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by linarith [h2p, hdiv_ge, hfl_lt]
      exact_mod_cast h2r
    have hcop18 : Nat.Coprime 18 p₁ := coprime_18_of_ge_five fun q hqd hq => by
      rw [(Nat.prime_dvd_prime_iff_eq hq hp1_pr).mp hqd]; omega
    exact ⟨hp1_pr, hz_p1, hm.1.2, hDp_p1_le, hDp_gt1, hcop18⟩
  · rw [A2_P_prime_set, Finset.mem_filter, Finset.mem_Ico] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2.trans_le (by rw [← chen10_z_eq_z_chen]; exact A2_y_blk_le_z N j (by omega))⟩

private lemma A2_win_eq_aux (N c : ℕ) (θ : ℝ) (hsub : hiI N ⊆ winI N) :
    realFourier (winI N) (fun p => A2_sieved N c p - Surr_A2 N c p) θ =
      ((modelNorm5 (z_chen N - 1) : ℂ)) *
        ∑ j ∈ Finset.range (A2_J N),
          ((∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
              ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) -
            ((R_A2_blk N j : ℝ) : ℂ) *
              ∑ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ))) := by
  unfold realFourier
  have hzero : ∀ p ∈ winI N, p ∉ hiI N →
      ((A2_sieved N c p - Surr_A2 N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) = 0 := by
    intro p _ hnp
    simp only [A2_sieved, Surr_A2, G₂_w, hnp, false_and, ↓reduceIte, mul_zero, sub_zero,
      Complex.ofReal_zero, zero_mul]
  rw [← Finset.sum_subset hsub hzero]
  let M : ℂ := (modelNorm5 (z_chen N - 1) : ℂ)
  let F : ℕ → ℕ → ℂ := fun j p =>
    if Nat.Prime p ∧ p ≡ c [MOD 18] then
      ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0
  let G : ℕ → ℂ := fun p => ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ))
  change ∑ p ∈ hiI N, ((A2_sieved N c p - Surr_A2 N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) =
    M * ∑ j ∈ Finset.range (A2_J N), ((∑ p ∈ hiI N, F j p) - ((R_A2_blk N j : ℝ) : ℂ) * ∑ p ∈ hiI N, G p)
  have hpt : ∀ p ∈ hiI N, ((A2_sieved N c p - Surr_A2 N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) =
      M * ∑ j ∈ Finset.range (A2_J N), (F j p - ((R_A2_blk N j : ℝ) : ℂ) * G p) := fun p hp => by
    have hG : M * ∑ j ∈ Finset.range (A2_J N), ((R_A2_blk N j : ℝ) : ℂ) * G p =
        (Surr_A2 N c p : ℂ) * Ex (θ * (p : ℝ)) := by
      dsimp only [M, G, Surr_A2, R_A2_cut]
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hA2 : M * ∑ j ∈ Finset.range (A2_J N), F j p = (A2_sieved N c p : ℂ) * Ex (θ * (p : ℝ)) := by
      by_cases hpc : Nat.Prime p ∧ p ≡ c [MOD 18]
      · dsimp only [M, F, A2_sieved]
        simp only [hpc, ↓reduceIte, hp, hpc.2, hpc.1, and_self]
        simp only [Complex.ofReal_mul, Complex.ofReal_sum]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      · have h1 : ¬ (p ∈ hiI N ∧ p ≡ c [MOD 18] ∧ Nat.Prime p) := fun h => hpc ⟨h.2.2, h.2.1⟩
        dsimp only [M, F, A2_sieved]
        simp [hpc, h1]
    rw [Finset.sum_sub_distrib, mul_sub, hA2, hG, Complex.ofReal_sub, sub_mul]
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma A2_blk_A_eq_aux (N j c q₀ : ℕ) (a : ℤ) (θ : ℝ)
    (hhi : ChenBridge.L_cut N ≤ N_cut N ∧ N_cut N ≤ 2 * N ∧ 10 ≤ N_cut N)
    (hq0_pos : 0 < q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N)
    (hQ_arc_lt_P2 : ChenBridge.Q_arc N < P_two N)
    (hP2_hi : P_two N ≤ N_cut N) :
    ∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
        ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
      ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2 ∧
                  p ≡ r₀ [MOD q₀] then
                ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex ((θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) else 0) := by

    -- Swap `p` inside `A2_rosser_val` and partition `p ∈ hiI N` by `p % q₀ = r₀`
    have hros_pure : ∀ p : ℕ, A2_rosser_val N j (p + 2) =
        ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, A2_sign s.card *
          ∑ d_b ∈ B_set N, w_U N d_b * (if d_b * (p₁ * s.prod id) ∣ p + 2 then (1 : ℝ) else 0) := fun p => by
      dsimp only [A2_rosser_val, ChenBridge.rosserSieveVal, A2_sign]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      dsimp only [A2_S_adm]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hcond : s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
          ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
            ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
              (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁
      · have htrue : (s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
            ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
              ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
                (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁) = True :=
          propext ⟨fun _ => trivial, fun _ => hcond⟩
        simp only [htrue, ↓reduceIte]
        refine Finset.sum_congr rfl fun d_b _ => ?_
        by_cases hdvd : d_b * (p₁ * s.prod id) ∣ p + 2
        · have hdvd' : d_b * p₁ * s.prod id ∣ p + 2 := by rw [mul_assoc]; exact hdvd
          rw [if_pos hdvd', if_pos hdvd]; ring
        · have hdvd' : ¬ (d_b * p₁ * s.prod id ∣ p + 2) := by rw [mul_assoc]; exact hdvd
          rw [if_neg hdvd', if_neg hdvd]; ring
      · have hfalse : (s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
            ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
              ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
                (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁) = False :=
          propext ⟨hcond, False.elim⟩
        simp only [hfalse, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hros_rw : ∀ p ∈ hiI N, ((if Nat.Prime p ∧ p ≡ c [MOD 18] then
          ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) =
        ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
          ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
            (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2 then
              ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := fun p _ => by
      by_cases hpc : Nat.Prime p ∧ p ≡ c [MOD 18]
      · rw [if_pos hpc, hros_pure p]
        simp only [hpc, true_and, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun d_b _ => ?_
        by_cases hdvd : d_b * (p₁ * s.prod id) ∣ p + 2
        · rw [if_pos hdvd, if_pos hdvd]; simp only [Complex.ofReal_one]; ring
        · rw [if_neg hdvd, if_neg hdvd]; simp only [Complex.ofReal_zero, mul_zero, zero_mul]
      · rw [if_neg hpc]
        symm
        refine Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun s _ =>
          mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d_b _ =>
            mul_eq_zero_of_right _ (if_neg fun h => hpc ⟨h.1, h.2.1⟩))
    rw [Finset.sum_congr rfl hros_rw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d_b _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    -- Partition `hiI N` by `r₀ ∈ (range q₀).filter (Coprime · q₀)`
    have hpart : ∀ p ∈ hiI N,
        (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2 then
          ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
        ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
          Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
            (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
              ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex ((θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) else 0) := fun p hp => by
      by_cases hpc : Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2
      · have hp_gt_q0 : q₀ < p := by
          have hp_lo := (Finset.mem_Ioc.mp (by simpa [hiI] using hp)).1
          have : ChenBridge.L_cut N ≤ N_cut N := hhi.1
          have : q₀ < P_two N := hq0_le.trans_lt hQ_arc_lt_P2
          omega
        have hcop_pq : Nat.Coprime p q₀ := hpc.1.coprime_iff_not_dvd.mpr fun hqp => by
          have := Nat.le_of_dvd hq0_pos hqp; omega
        have hmod_r : p % q₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hq0_pos),
            modEq_coprime (Nat.mod_modEq p q₀) hcop_pq⟩
        rw [Finset.sum_eq_single (p % q₀)]
        · have hpr : p ≡ p % q₀ [MOD q₀] := (Nat.mod_modEq p q₀).symm
          have hEx_θ : Ex (θ * (p : ℝ)) = Ex (((a : ℝ) * ((p % q₀ : ℕ) : ℝ)) / (q₀ : ℝ)) * Ex ((θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) := by
            have hadd : θ * (p : ℝ) = ((a : ℝ) / (q₀ : ℝ)) * (p : ℝ) + (θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ) := by ring
            rw [hadd, Ex_add, Ex_phase_modEq a q₀ p (p % q₀) hq0_pos hpr]
          simp [hpc, hpr, hEx_θ]; ring
        · intro r₀ hr0 hne
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr0).1
          have hnr : ¬ (p ≡ r₀ [MOD q₀]) := fun h => hne (by
            have hm : p % q₀ = r₀ % q₀ := h
            rw [hm, Nat.mod_eq_of_lt hlt])
          simp [hnr]
        · intro hn; exact False.elim (hn hmod_r)
      · rw [if_neg hpc]
        symm
        exact Finset.sum_eq_zero fun r₀ _ => mul_eq_zero_of_right _ (if_neg fun h => hpc ⟨h.1, h.2.1, h.2.2.1⟩)
    rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    rw [Finset.mul_sum]

private lemma A2_blk_R_eq_aux (N j c q₀ : ℕ) (a : ℤ) (θ : ℝ)
    (hc18_cop : Nat.Coprime c 18) (hP2_5 : 5 ≤ P_two N)
    (hq0_pos : 0 < q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N)
    (hQ_arc_lt_P2 : ChenBridge.Q_arc N < P_two N)
    (hP1_prop : ∀ p₁ ∈ A2_P1_set N j,
      Nat.Prime p₁ ∧ z_chen N ≤ p₁ ∧ p₁ ≤ ChenBridge.P_cut_chen N ∧
        ChenBridge.Dp_a2 (2 * N) p₁ * p₁ ≤ D_ros N ∧ 1 < ChenBridge.Dp_a2 (2 * N) p₁ ∧
        Nat.Coprime 18 p₁)
    (hP'_prop : ∀ q ∈ A2_P_prime_set N j,
      Nat.Prime q ∧ max 5 (Y_mid N) ≤ q ∧ q < z_chen N) :
    ((R_A2_blk N j : ℝ) : ℂ) *
        ∑ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) =
      ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) *
                  Ex ((θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) else 0) := by

    have hR_eq : ((R_A2_blk N j : ℝ) : ℂ) =
        ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁,
          ((A2_sign s.card : ℝ) : ℂ) *
            ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) := by
      dsimp only [R_A2_blk]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
      have hp1_all := hP1_prop p₁ hp₁
      have hD1 : 1 < ChenBridge.Dp_a2 (2 * N) p₁ := hp1_all.2.2.2.2.1
      have hy_ge : 5 ≤ max 5 (Y_mid N) := le_max_left _ _
      have hms := mainSum_upperRosser_eq_powerset (max 5 (Y_mid N)) (A2_y_blk N j)
        (ChenBridge.Dp_a2 (2 * N) p₁) hy_ge hD1
      rw [hms, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      have hP'_eq : ((Finset.Ico (max 5 (Y_mid N)) (A2_y_blk N j)).filter Nat.Prime) =
          A2_P_prime_set N j := rfl
      rw [hP'_eq]
      dsimp only [A2_S_adm]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s hs_pow => ?_
      have hs_mem : s ∈ (A2_P_prime_set N j).powerset := hs_pow
      by_cases hcond : s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ ∧
          ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
            ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
              (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < ChenBridge.Dp_a2 (2 * N) p₁
      · rw [if_pos hcond, if_pos hcond]
        have hcop : Nat.Coprime p₁ (s.prod id) := by
          refine Nat.Coprime.prod_right fun q hqs => ?_
          have hq_lt : q < p₁ := (hP'_prop q (Finset.mem_powerset.mp hs_mem hqs)).2.2.trans_le hp1_all.2.1
          exact (hp1_all.1.coprime_iff_not_dvd).mpr fun hqp => by
            have := Nat.le_of_dvd (hP'_prop q (Finset.mem_powerset.mp hs_mem hqs)).1.pos hqp; omega
        have htot_eq : ((p₁ * s.prod id).totient : ℝ) = ((p₁ : ℝ) - 1) * ((s.prod id).totient : ℝ) := by
          rw [Nat.totient_mul hcop, Nat.totient_prime hp1_all.1, Nat.cast_mul, Nat.cast_sub hp1_all.1.one_le]
          norm_num
        have hinv_eq : ((1 / ((p₁ : ℝ) - 1) : ℝ) : ℂ) * ((1 / (((s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) =
            ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [htot_eq, ← Complex.ofReal_mul, one_div_mul_one_div]
        dsimp only [A2_sign]
        have h_real_eq : (1 / ((p₁ : ℝ) - 1)) * ((if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ)) =
            (if Even s.card then (1 : ℝ) else -1) * ((1 / ((p₁ : ℝ) - 1)) * (1 / ((s.prod id).totient : ℝ))) := by
          ring
        rw [show ((1 / ((p₁ : ℝ) - 1) : ℝ) : ℂ) * (((if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ) : ℝ) : ℂ) =
            (((1 / ((p₁ : ℝ) - 1)) * ((if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ)) : ℝ) : ℂ) from (Complex.ofReal_mul _ _).symm]
        rw [h_real_eq, Complex.ofReal_mul, Complex.ofReal_mul, hinv_eq]
      · rw [if_neg hcond, if_neg hcond]; simp
    have hG2_eq : ∑ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) =
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex ((θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) else 0) := by
      have hterm_G : ∀ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) =
          ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
            ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
              Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
                (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
                  ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex ((θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) else 0) := fun p hp => by
        by_cases hpc : p ≡ c [MOD 18]
        · by_cases hcr : cramer5 (P_two N - 1) p = 0
          · simp [G₂_w, hpc, hcr]
          · have hcop_pq : Nat.Coprime p q₀ := by
              refine Nat.coprime_of_dvd fun q hq hqp hqq0 => ?_
              have hq_lt : q < P_two N := (Nat.le_of_dvd hq0_pos hqq0).trans_lt (hq0_le.trans_lt hQ_arc_lt_P2)
              have hc6_cop : Nat.Coprime c 6 := hc18_cop.coprime_dvd_right (by norm_num : 6 ∣ 18)
              have hcop6 : Nat.Coprime p 6 := modEq_coprime (hpc.of_dvd (by norm_num : 6 ∣ 18)) hc6_cop
              by_cases hq5 : 5 ≤ q
              · have hmem5 : q ∈ primes5 (P_two N - 1) := by
                  rw [primes5, Finset.mem_filter, Finset.mem_Icc]
                  exact ⟨⟨hq5, by have := hP2_5; omega⟩, hq⟩
                have : cramer5 (P_two N - 1) p = 0 := by
                  dsimp only [cramer5]
                  rw [if_neg (not_forall.mpr ⟨q, fun h => h hmem5 hqp⟩)]
                exact hcr this
              · have hq4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
                have hq23 : q = 2 ∨ q = 3 := by have := hq.two_le; omega
                rcases hq23 with rfl | rfl
                · have h2p : 2 ∣ Nat.gcd p 6 := Nat.dvd_gcd hqp (by norm_num)
                  rw [hcop6] at h2p; omega
                · have h3p : 3 ∣ Nat.gcd p 6 := Nat.dvd_gcd hqp (by norm_num)
                  rw [hcop6] at h3p; omega
            have hmod_r : p % q₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hq0_pos),
                modEq_coprime (Nat.mod_modEq p q₀) hcop_pq⟩
            have hEx_θ : Ex (θ * (p : ℝ)) =
                Ex (((a : ℝ) * ((p % q₀ : ℕ) : ℝ)) / (q₀ : ℝ)) * Ex ((θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ)) := by
              have hadd : θ * (p : ℝ) = ((a : ℝ) / (q₀ : ℝ)) * (p : ℝ) + (θ - (a : ℝ) / (q₀ : ℝ)) * (p : ℝ) := by ring
              rw [hadd, Ex_add, Ex_phase_modEq a q₀ p (p % q₀) hq0_pos (Nat.mod_modEq p q₀).symm]
            simp only [G₂_w, hp, hpc, and_self, ↓reduceIte, B_fn, Complex.ofReal_mul, Complex.ofReal_sum]
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d_b _ => ?_
            rw [Finset.sum_eq_single (p % q₀)]
            · by_cases hdvd : d_b ∣ p + 2
              · simp only [hpc, hdvd, (Nat.mod_modEq p q₀).symm, and_self, ↓reduceIte]
                rw [hEx_θ]; ring
              · simp [hdvd]
            · intro r₀ hr0 hne
              have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hr0).1
              have hnr : ¬ (p ≡ r₀ [MOD q₀]) := fun h => hne (by
                have hm : p % q₀ = r₀ % q₀ := h
                rw [hm, Nat.mod_eq_of_lt hlt])
              simp [hnr]
            · intro hn; exact False.elim (hn hmod_r)
        · simp [G₂_w, hpc]
      rw [Finset.sum_congr rfl hterm_G, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d_b _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₀ _ => ?_
      rw [Finset.mul_sum]
    rw [hR_eq, hG2_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h_dist : ∀ X : ℂ, (((A2_sign s.card : ℝ) : ℂ) * ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ)) * X =
        ((A2_sign s.card : ℝ) : ℂ) * (((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) * X) := fun _ => by ring
    rw [h_dist]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d_b _ => ?_
    rw [mul_left_comm ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    ring

private lemma A2_blk_bd_aux (inps : ChenGrhInputs.{0, 0})
    (N j c q₀ : ℕ) (a : ℤ) (θ C_t : ℝ)
    (hN100 : 100 ≤ N)
    (hhi : ChenBridge.L_cut N ≤ N_cut N ∧ N_cut N ≤ 2 * N ∧ 10 ≤ N_cut N)
    (hc : c ∈ R18) (hc18_cop : Nat.Coprime c 18)
    (hCt_pos : 0 < C_t)
    (hCt : ∀ a b : ℕ, 5 ≤ a → a ≤ b →
      ∑ s ∈ ((Finset.Ico a b).filter Nat.Prime).powerset,
        (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) ≤ C_t * (Real.log (b : ℝ) + 1))
    (hY5 : 5 ≤ Y_mid N) (hYz : Y_mid N ≤ z_chen N)
    (hj : j ∈ Finset.range (A2_J N))
    (hDb : 0 < D_b N ∧ (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ))
    (hDros : 0 < D_ros N ∧ (z_chen N : ℝ) ^ 2 ≤ (D_ros N : ℝ) ∧
      (D_ros N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ∧
      (D_ros N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ))
    (hP2_5 : 5 ≤ P_two N)
    (hG2w_ap : ∀ M₀ u₀ : ℕ, 0 < M₀ → M₀ ≤ (2 * N) ^ 2 → Nat.Coprime u₀ M₀ →
      (∀ p : ℕ, p ≡ u₀ [MOD M₀] → Nat.Coprime p 6) →
      ∀ k ∈ Finset.Ioc (N_cut N) (2 * N),
        |(∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u₀ [MOD M₀] then
            w_N N p * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) p else 0) -
          ((k - N_cut N : ℕ) : ℝ) / ((M₀.totient : ℕ) : ℝ)| ≤
          2 * (2 * (N : ℝ)) ^ (1 - 44 / 10000 : ℝ))
    (hq0_pos : 0 < q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N)
    (hq_beta : (q₀ : ℝ) * (1 + 2 * Real.pi * |θ - (a : ℝ) / (q₀ : ℝ)| * ((2 * N - N_cut N : ℕ) : ℝ)) ≤
      60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))
    (h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hQ2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))
    (hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b)
    (hB_card : ((B_set N).card : ℝ) ≤ (D_b N : ℝ))
    (hB_sum_tot : ∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ) ≤ C_t * (Real.log (2 * (N : ℝ)) + 1))
    (hQ_arc_lt_P2 : ChenBridge.Q_arc N < P_two N)
    (hP2_hi : P_two N ≤ N_cut N)
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ)) :
    ‖(∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
        ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) -
      ((R_A2_blk N j : ℝ) : ℂ) *
        ∑ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ))‖ ≤
      ((40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000) *
        (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
  set β : ℝ := θ - (a : ℝ) / (q₀ : ℝ)
  have hq_beta : (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) ≤
      60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := hq_beta
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith [h2N1]
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  rw [Finset.mem_range] at hj
  let sign_ros : ℕ → ℝ := A2_sign
  let S_adm : ℕ → Finset (Finset ℕ) := A2_S_adm N j
  have hprops := A2_blk_props_aux N j hN100 hY5 hYz hDros h4 hB_prop
  have hP1_prop := hprops.1
  have hP'_prop := hprops.2
  have hs_prop : ∀ p₁ ∈ A2_P1_set N j, ∀ s ∈ S_adm p₁,
      let d := p₁ * s.prod (id : ℕ → ℕ)
      0 < d ∧ Squarefree d ∧ p₁.Coprime (s.prod id) ∧
        (∀ q : ℕ, q ∣ d → Nat.Prime q → max 5 (Y_mid N) ≤ q) ∧
        Nat.Coprime 18 d ∧ d ≤ D_ros N ∧
        (∀ d_b ∈ B_set N, Nat.Coprime d_b d) := by
    intro p₁ hp₁ s hs
    have hsP : s ⊆ A2_P_prime_set N j := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hslt : s.prod id < ChenBridge.Dp_a2 (2 * N) p₁ := (Finset.mem_filter.mp hs).2.1
    have hp1_all := hP1_prop p₁ hp₁
    have hs_pos : 0 < s.prod id := Finset.prod_pos fun q hq => (hP'_prop q (hsP hq)).1.pos
    have hd_pos : 0 < p₁ * s.prod id := Nat.mul_pos hp1_all.1.pos hs_pos
    have hcop_p1_s : Nat.Coprime p₁ (s.prod id) := by
      refine Nat.Coprime.prod_right fun q hqs => ?_
      have hq_lt : q < p₁ := (hP'_prop q (hsP hqs)).2.2.trans_le hp1_all.2.1
      exact (hp1_all.1.coprime_iff_not_dvd).mpr fun hqp => by
        have := Nat.le_of_dvd (hP'_prop q (hsP hqs)).1.pos hqp; omega
    have hsq_s : Squarefree (s.prod id) :=
      squarefree_prod_primes s fun q hq => (hP'_prop q (hsP hq)).1
    have hsq_d : Squarefree (p₁ * s.prod id) :=
      (Nat.squarefree_mul hcop_p1_s).mpr ⟨hp1_all.1.squarefree, hsq_s⟩
    have hpf_ge : ∀ q : ℕ, q ∣ p₁ * s.prod id → Nat.Prime q → max 5 (Y_mid N) ≤ q := fun q hqd hq => by
      rcases hq.dvd_mul.mp hqd with hqp1 | hqs
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp1_all.1).mp hqp1]; omega
      · rcases hdvd_finset_prod_prime hq hqs with ⟨r, hr, hqr⟩
        rw [(Nat.prime_dvd_prime_iff_eq hq (hP'_prop r (hsP hr)).1).mp hqr]
        exact (hP'_prop r (hsP hr)).2.1
    have hcop18_d : Nat.Coprime 18 (p₁ * s.prod id) :=
      coprime_18_of_ge_five fun q hqd hq => (le_max_left 5 (Y_mid N)).trans (hpf_ge q hqd hq)
    have hd_le : p₁ * s.prod id ≤ D_ros N := by
      have hmul : p₁ * s.prod id ≤ p₁ * ChenBridge.Dp_a2 (2 * N) p₁ := Nat.mul_le_mul_left p₁ hslt.le
      rw [mul_comm p₁ (ChenBridge.Dp_a2 (2 * N) p₁)] at hmul
      exact hmul.trans hp1_all.2.2.2.1
    have hcop_db : ∀ d_b ∈ B_set N, Nat.Coprime d_b (p₁ * s.prod id) := fun d_b hdb => by
      refine Nat.coprime_of_dvd fun q hq hqdb hqd => ?_
      have hlt := (hB_prop d_b hdb).2.2.2.1 q hqdb hq |>.2
      have hge := hpf_ge q hqd hq
      omega
    exact ⟨hd_pos, hsq_d, hcop_p1_s, hpf_ge, hcop18_d, hd_le, hcop_db⟩
  have hA2_sum_eq := A2_blk_A_eq_aux N j c q₀ a θ hhi hq0_pos hq0_le hQ_arc_lt_P2 hP2_hi
  have hR_sum_eq := A2_blk_R_eq_aux N j c q₀ a θ hc18_cop hP2_5 hq0_pos hq0_le hQ_arc_lt_P2 hP1_prop hP'_prop
  -- Helper AP sum bounds inside `r₀`
  have hhi_Ncut : N_cut N ≤ 2 * N := hhi.2.1
  have hSβ_le : ‖∑ p ∈ hiI N, Ex (β * (p : ℝ))‖ ≤ 2 * (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ _p ∈ hiI N, ‖Ex (β * (_p : ℝ))‖ ≤ ((hiI N).card : ℝ) := by
      calc ∑ p ∈ hiI N, ‖Ex (β * (p : ℝ))‖ = ∑ _p ∈ hiI N, (1 : ℝ) :=
            Finset.sum_congr rfl fun p _ => norm_Ex _
        _ = ((hiI N).card : ℝ) := by simp
        _ ≤ ((hiI N).card : ℝ) := le_rfl
    have hcard : (hiI N).card ≤ 2 * N := by
      dsimp only [hiI]; rw [Nat.card_Ioc]; exact Nat.sub_le _ _
    exact h1.trans (by exact_mod_cast hcard)
  have hq_2N : (q₀ : ℝ) ≤ 2 * (N : ℝ) := by
    have hq_le : (q₀ : ℝ) ≤ (ChenBridge.Q_arc N : ℝ) := by exact_mod_cast hq0_le
    have hQ : (ChenBridge.Q_arc N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrp : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    rw [Real.rpow_one] at hrp
    have hN100r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
    linarith
  have hY_ge : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := Nat.le_ceil _
  have hA2_M1_err := A2_blk_lam_minus_main inps N j c q₀ a β hN100 hhi hc18_cop hDb hDros hY5 hq0_pos hq_beta h16 hP'_prop hP1_prop hs_prop hB_prop hB_card
  have hM1_M2_err := A2_blk_main_mismatch N j c q₀ a β C_t hN100 hCt_pos hCt hY5 hYz hj hq0_pos hq_2N hY_ge hP'_prop hP1_prop hs_prop hB_prop hB_sum_tot hSβ_le
  have hM2_G2_err := A2_blk_main_minus_G2 N j c q₀ a β C_t hN100 hhi hc hc18_cop hCt_pos hCt hY5 hYz hj hDb hP2_5 hG2w_ap hq0_pos hq_beta h16 hP'_prop hP1_prop hs_prop hB_prop hB_card
  rw [hA2_sum_eq, hR_sum_eq]
  have hr1 : (2 * (N : ℝ)) ^ (1 - 4 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hr2 : (2 * (N : ℝ)) ^ (1 - 8 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hpow26 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 6 :=
    pow_le_pow_right₀ hlog_ge1 (by norm_num)
  have hCt1 : 1 ≤ C_t + 1 := by linarith [hCt_pos]
  have hCt1_3 : (1 : ℝ) ≤ (C_t + 1) ^ 3 := one_le_pow₀ hCt1
  have hCt1_13 : C_t + 1 ≤ (C_t + 1) ^ 3 := by nlinarith [sq_nonneg (C_t + 1)]
  have hL6_nn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 6 := by positivity
  have hr55_nn : 0 ≤ (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by positivity
  have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
  have ht1 : ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 4 / 10000 : ℝ) ≤
      ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
    have hp1 := mul_le_mul hpow26 hr1 (by positivity) (by positivity)
    have hcn1 : 0 ≤ (40 * inps.grh_C + 4) * 120 := by positivity
    calc ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 4 / 10000 : ℝ)
        = ((40 * inps.grh_C + 4) * 120) * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 4 / 10000 : ℝ)) := by ring
      _ ≤ ((40 * inps.grh_C + 4) * 120) * ((Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp1 hcn1
      _ = _ := by ring
  have ht3 : (240 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (1 - 8 / 10000 : ℝ) ≤
      (240 * (C_t + 1)) * (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
    have hp3 := mul_le_mul hpow26 hr2 (by positivity) (by positivity)
    have hcn : 0 ≤ 240 * (C_t + 1) := by positivity
    calc (240 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (1 - 8 / 10000 : ℝ)
        = (240 * (C_t + 1)) * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 8 / 10000 : ℝ)) := by ring
      _ ≤ (240 * (C_t + 1)) * ((Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp3 hcn
      _ = _ := by ring
  have hC_sum : (40 * inps.grh_C + 4) * 120 + 64 * (C_t + 1) ^ 3 + 240 * (C_t + 1) ≤
      (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000 := by
    have h1 : (40 * inps.grh_C + 4) * 120 ≤ (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 120 := by
      calc (40 * inps.grh_C + 4) * 120 ≤ (40 * inps.grh_C + 100) * 120 := by linarith [hgrh_nn]
        _ = (40 * inps.grh_C + 100) * 1 * 120 := by ring
        _ ≤ (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 120 := by gcongr
    have h2 : 64 * (C_t + 1) ^ 3 ≤ (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 := by
      have : (64 : ℝ) ≤ 40 * inps.grh_C + 100 := by linarith [hgrh_nn]
      exact mul_le_mul_of_nonneg_right this (by linarith [hCt1_3])
    have h3 : 240 * (C_t + 1) ≤ (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 3 := by
      have : (240 : ℝ) ≤ (40 * inps.grh_C + 100) * 3 := by linarith [hgrh_nn]
      calc 240 * (C_t + 1) ≤ ((40 * inps.grh_C + 100) * 3) * (C_t + 1) := by gcongr
        _ ≤ ((40 * inps.grh_C + 100) * 3) * (C_t + 1) ^ 3 := by gcongr
        _ = (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 3 := by ring
    calc (40 * inps.grh_C + 4) * 120 + 64 * (C_t + 1) ^ 3 + 240 * (C_t + 1)
        ≤ (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 120 +
            (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 +
            (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 3 := add_le_add (add_le_add h1 h2) h3
      _ = (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 124 := by ring
      _ ≤ (40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000 := by gcongr; norm_num
  have hcomb_rhs : ((40 * inps.grh_C + 4) * 120 + 64 * (C_t + 1) ^ 3 + 240 * (C_t + 1)) *
        ((Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) ≤
      ((40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000) *
        (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
    calc _ ≤ ((40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000) *
          ((Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_sum (mul_nonneg hL6_nn hr55_nn)
      _ = _ := by ring
  have htri_pure : ∀ A B C D : ℂ,
      ‖A - B‖ ≤ ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 4 / 10000 : ℝ) →
      ‖B - C‖ ≤ (64 * (C_t + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 6) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) →
      ‖C - D‖ ≤ (240 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (1 - 8 / 10000 : ℝ) →
      ‖A - D‖ ≤ ((40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000) *
        (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by
    intro A B C D hAB hBC hCD
    have htri : ‖A - D‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - D‖ := by
      have heq : A - D = (A - B) + (B - C) + (C - D) := by ring
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖A - D‖ ≤ ‖A - B‖ + ‖B - C‖ + ‖C - D‖ := htri
      _ ≤ ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (1 - 4 / 10000 : ℝ) +
          (64 * (C_t + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 6) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) +
          (240 * (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (1 - 8 / 10000 : ℝ) := add_le_add
            (add_le_add hAB hBC) hCD
      _ ≤ ((40 * inps.grh_C + 4) * 120) * (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) +
          (64 * (C_t + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 6) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) +
          (240 * (C_t + 1)) * (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := add_le_add
            (add_le_add ht1 le_rfl) ht3
      _ = ((40 * inps.grh_C + 4) * 120 + 64 * (C_t + 1) ^ 3 + 240 * (C_t + 1)) *
            ((Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) := by ring
      _ ≤ _ := hcomb_rhs
  let A_blk : ℂ := ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
    ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
      ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
        Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          ∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2 ∧
              p ≡ r₀ [MOD q₀] then ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)
  let B_blk : ℂ := ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
    ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
      ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
        Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
              u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
              ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                Ex (β * (p : ℝ)) else 0)
  let C_blk : ℂ := ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
    ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
      ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
        Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b) q₀,
              u ≡ c [MOD 18] ∧ d_b ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
              ((1 / (((Nat.lcm (18 * d_b) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                Ex (β * (p : ℝ)) else 0)
  let D_blk : ℂ := ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
    ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
      ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
        Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          ((1 / (((p₁ * s.prod id).totient : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p + 2 ∧ p ≡ r₀ [MOD q₀] then
            ((w_N N p * 3 * cramer5 (P_two N - 1) p : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)
  have hA_eq : ∑ p₁ ∈ A2_P1_set N j, ∑ s ∈ A2_S_adm N j p₁, ((A2_sign s.card : ℝ) : ℂ) *
        ∑ d_b ∈ B_set N, ((w_U N d_b : ℝ) : ℂ) *
          ∑ r₀ ∈ (Finset.range q₀).filter (fun r => Nat.Coprime r q₀),
            Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              ((∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ p + 2 ∧
                  p ≡ r₀ [MOD q₀] then ((Real.log (p : ℝ) : ℝ) : ℂ) * Ex (β * (p : ℝ)) else 0)) -
                (∑ p ∈ hiI N, (if ∃ u < Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀,
                    u ≡ c [MOD 18] ∧ d_b * (p₁ * s.prod id) ∣ u + 2 ∧ u ≡ r₀ [MOD q₀] then
                    ((1 / (((Nat.lcm (18 * d_b * (p₁ * s.prod id)) q₀).totient : ℕ) : ℝ) : ℝ) : ℂ) *
                      Ex (β * (p : ℝ)) else 0))) = A_blk - B_blk := by
    dsimp only [A_blk, B_blk]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d_b _ => ?_
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r₀ _ => ?_
    rw [← mul_sub]
  exact htri_pure A_blk B_blk C_blk D_blk (hA_eq ▸ hA2_M1_err) hM1_M2_err hM2_G2_err

private lemma A2_sieved_major_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (fun p => A2_sieved N c p - Surr_A2 N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  obtain ⟨C_t, hCt_pos, hCt⟩ := sum_inv_totient_powerset_Ico_le
  have h10 : 10 ≤ (10 : ℕ) := le_rfl
  filter_upwards [hiI_bounds_ev, hiI_subset_winI, Y_mid_ge_five_and_le_z, Db_bounds_ev,
      D_ros_bounds_ev, A2_rosser_capacity, P_two_bounds_ev,
      stage2_major_G2w_ap_approx inps,
      rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10000),
      rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 100000),
      log_le_rpow_ev ((40 * inps.grh_C + 100) * C_m * (C_t + 1) ^ 3 * 1000000000) 8
        (1 / 10000000 : ℝ) (by norm_num),
      rpow_ev_ge_2c (2 : ℝ) (by norm_num : (0 : ℝ) < 17 / 10000),
      eventually_ge_atTop 100] with N hhi hsub ⟨hY5, hYz, _⟩ hDb hDros hcap hP2 hG2w_ap h4 h16 hlog8 hQ2 hN100 c hc θ hmaj
  rcases hmaj with ⟨q₀, a, hq0_pos, hq0_le, _, hθ_bd⟩
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set β : ℝ := θ - (a : ℝ) / (q₀ : ℝ)
  have hQ_arc_le : (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
    have hq_le : (q₀ : ℝ) ≤ (ChenBridge.Q_arc N : ℝ) := by exact_mod_cast hq0_le
    have hQ : (ChenBridge.Q_arc N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrp : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    linarith
  have hQ_width_le : (ChenBridge.Q_width N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
    have hQ : (ChenBridge.Q_width N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hrp : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    linarith
  have hq_beta : (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) ≤
      60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
    have hq0_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
    have hlen : ((2 * N - N_cut N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : 2 * N - N_cut N ≤ 2 * N := Nat.sub_le _ _
      exact_mod_cast this
    have hbeta_mul : (q₀ : ℝ) * (2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ)) ≤
        4 * Real.pi * (ChenBridge.Q_width N : ℝ) := by
      have h1 : (q₀ : ℝ) * |β| ≤ (ChenBridge.Q_width N : ℝ) / (N : ℝ) := by
        calc (q₀ : ℝ) * |β| ≤ (q₀ : ℝ) * ((ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hθ_bd hq0_posR.le
          _ = (ChenBridge.Q_width N : ℝ) / (N : ℝ) := by field_simp [hq0_posR.ne', hN_pos.ne']
      calc (q₀ : ℝ) * (2 * Real.pi * |β| * ((2 * N - N_cut N : ℕ) : ℝ))
          = 2 * Real.pi * ((q₀ : ℝ) * |β|) * ((2 * N - N_cut N : ℕ) : ℝ) := by ring
        _ ≤ 2 * Real.pi * ((ChenBridge.Q_width N : ℝ) / (N : ℝ)) * (2 * (N : ℝ)) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hlen (by positivity) (by positivity)
        _ = 4 * Real.pi * (ChenBridge.Q_width N : ℝ) := by field_simp [hN_pos.ne']; ring
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith [hQ_arc_le, hQ_width_le, Real.pi_pos]
  -- Useful `B_set N` and `z_chen N` facts
  have hc18_cop : Nat.Coprime c 18 := by
    rcases (by simpa [R18] using hc : c = 1 ∨ c = 5 ∨ c = 11 ∨ c = 13 ∨ c = 17) with
      rfl | rfl | rfl | rfl | rfl <;> decide
  have hDb_posR : (0 : ℝ) < (D_b N : ℝ) := by exact_mod_cast hDb.1
  have hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b := by
    intro d_b hd
    rw [B_set, Finset.mem_filter, Finset.mem_Icc] at hd
    have hsqP : Squarefree (ChenBridge.prodPrimesIco 5 (max 5 (Y_mid N))) :=
      squarefree_prod_primes _ fun p hp => (Finset.mem_filter.mp hp).2
    have hsq_db : Squarefree d_b := hsqP.squarefree_of_dvd hd.2
    have hpf : ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N) := fun p hpd hp => by
      rcases hdvd_finset_prod_prime hp (hpd.trans hd.2) with ⟨r, hr, hpr⟩
      have hm := Finset.mem_filter.mp hr
      rw [(Nat.prime_dvd_prime_iff_eq hp hm.2).mp hpr]
      exact Finset.mem_Ico.mp hm.1
    exact ⟨hd.1.1, hd.1.2, hsq_db, hpf, coprime_18_of_ge_five fun p hpd hp => (hpf p hpd hp).1⟩
  have hB_card : ((B_set N).card : ℝ) ≤ (D_b N : ℝ) := by
    have hsubB : B_set N ⊆ Finset.Icc 1 (D_b N) := fun d hd => (Finset.mem_filter.mp hd).1
    exact_mod_cast (Finset.card_le_card hsubB).trans_eq (Nat.card_Icc 1 (D_b N))
  have hB_sum_tot : ∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ) ≤
      C_t * (Real.log (2 * (N : ℝ)) + 1) := by
    let P_B := (Finset.Ico 5 (max 5 (Y_mid N))).filter Nat.Prime
    have hsub_img : B_set N ⊆ P_B.powerset.image (fun s => s.prod (id : ℕ → ℕ)) := fun d hd => by
      have hdvd : d ∣ P_B.prod (id : ℕ → ℕ) := (Finset.mem_filter.mp hd).2
      exact dvd_finset_prod_primes_mem_image P_B (fun p hp => (Finset.mem_filter.mp hp).2) hdvd
    have hCt_B := hCt 5 (max 5 (Y_mid N)) le_rfl (le_max_left _ _)
    have hY_le_2N : ((max 5 (Y_mid N) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hz_2N : z_chen N ≤ 2 * N := z_chen_le_two_mul (by omega)
      exact_mod_cast max_le (by omega : 5 ≤ 2 * N) ((by omega : Y_mid N ≤ z_chen N).trans hz_2N)
    calc ∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ)
        ≤ ∑ d_b ∈ P_B.powerset.image (fun s => s.prod (id : ℕ → ℕ)), (1 : ℝ) / (d_b.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity
      _ ≤ ∑ s ∈ P_B.powerset, (1 : ℝ) / (((s.prod (id : ℕ → ℕ)).totient : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ ≤ C_t * (Real.log ((max 5 (Y_mid N) : ℕ) : ℝ) + 1) := hCt_B
      _ ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (Real.log_le_log (by exact_mod_cast (by omega : 0 < max 5 (Y_mid N))) hY_le_2N) le_rfl)
            hCt_pos.le
  have hQ_arc_lt_P2 : ChenBridge.Q_arc N < P_two N := hP2.2.2.2.1
  have hP2_hi : P_two N ≤ N_cut N := hP2.2.2.2.2.2.1
  have hJ_le : (A2_J N : ℝ) ≤ 20000 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hlog_lb : (1 / 10001 : ℝ) ≤ Real.log (10001 / 10000 : ℝ) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10001 / 10000)
      linarith
    have h2N2 : Real.log (2 * (N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have h2e : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hle : 2 * (N : ℝ) + 2 ≤ 2 * (N : ℝ) * Real.exp 1 := by
        calc 2 * (N : ℝ) + 2 ≤ 2 * (N : ℝ) + 3 * (N : ℝ) := by linarith
          _ = (2 * (N : ℝ)) * (2.5 : ℝ) := by ring
          _ ≤ (2 * (N : ℝ)) * Real.exp 1 := mul_le_mul_of_nonneg_left h2e (by positivity)
      rw [← Real.log_exp 1, ← Real.log_mul (by positivity) (Real.exp_pos 1).ne']
      exact Real.log_le_log (by positivity) hle
    dsimp only [A2_J]
    have hdiv_nn : 0 ≤ Real.log (2 * (N : ℝ) + 2) / Real.log (10001 / 10000 : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
    have hc := Nat.ceil_lt_add_one hdiv_nn
    have hdiv_le : Real.log (2 * (N : ℝ) + 2) / Real.log (10001 / 10000 : ℝ) ≤ 10001 * Real.log (2 * (N : ℝ) + 2) := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have hlog_nn2 : 0 ≤ Real.log (2 * (N : ℝ) + 2) := Real.log_nonneg (by linarith)
      calc Real.log (2 * (N : ℝ) + 2) = Real.log (2 * (N : ℝ) + 2) * (10001 * (1 / 10001)) := by ring
        _ ≤ Real.log (2 * (N : ℝ) + 2) * (10001 * Real.log (10001 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_lb (by norm_num)) hlog_nn2
        _ = 10001 * Real.log (2 * (N : ℝ) + 2) * Real.log (10001 / 10000 : ℝ) := by ring
    push_cast
    linarith
  have hm5_le : modelNorm5 (z_chen N - 1) ≤ C_m * Real.log (2 * (N : ℝ)) := by
    have hle1 := hCm (z_chen N - 1) (by omega)
    have hz_le_2N : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (Nat.sub_le (z_chen N) 1).trans (z_chen_le_two_mul (by omega))
    have hz_pos : (0 : ℝ) < ((z_chen N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z_chen N - 1)
    exact hle1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos hz_le_2N) hCm_pos.le)
  have hwin_eq := A2_win_eq_aux N c θ hsub
  have hblk_bd : ∀ j ∈ Finset.range (A2_J N),
      ‖(∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
          ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) -
        ((R_A2_blk N j : ℝ) : ℂ) *
          ∑ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ))‖ ≤
        ((40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000) *
          (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) :=
    fun j hj => A2_blk_bd_aux inps N j c q₀ a θ C_t hN100 hhi hc hc18_cop hCt_pos hCt
      hY5 (Nat.le_of_succ_le hYz) hj hDb hDros hP2.1 hG2w_ap hq0_pos hq0_le hq_beta h4 h16 hQ2 hB_prop hB_card
      hB_sum_tot hQ_arc_lt_P2 hP2_hi h2N1
  rw [hwin_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (modelNorm5_pos _).le]
  have hsum_blk : ‖∑ j ∈ Finset.range (A2_J N),
      ((∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
          ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) -
        ((R_A2_blk N j : ℝ) : ℂ) *
          ∑ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ)))‖ ≤
      (A2_J N : ℝ) * (((40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000) *
        (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range (A2_J N),
          ‖(∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
              ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) -
            ((R_A2_blk N j : ℝ) : ℂ) *
              ∑ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ))‖
        ≤ ∑ _j ∈ Finset.range (A2_J N), (((40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000) *
            (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ)) :=
          Finset.sum_le_sum hblk_bd
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc modelNorm5 (z_chen N - 1) * ‖∑ j ∈ Finset.range (A2_J N),
        ((∑ p ∈ hiI N, (if Nat.Prime p ∧ p ≡ c [MOD 18] then
            ((Real.log (p : ℝ) * A2_rosser_val N j (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)) -
          ((R_A2_blk N j : ℝ) : ℂ) *
            ∑ p ∈ hiI N, ((G₂_w N c (w_U N) p : ℝ) : ℂ) * Ex (θ * (p : ℝ)))‖
      ≤ (C_m * (Real.log (2 * (N : ℝ)) + 1)) *
          ((20000 * (Real.log (2 * (N : ℝ)) + 1)) *
            (((40 * inps.grh_C + 100) * (C_t + 1) ^ 3 * 50000) *
              (Real.log (2 * (N : ℝ)) + 1) ^ 6 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ))) := by
          gcongr
          · linarith [hm5_le]
          · have hgrh_nn : 0 ≤ inps.grh_C := inps.grh_C_pos.le
            exact hsum_blk.trans (mul_le_mul_of_nonneg_right hJ_le (by positivity))
    _ = ((40 * inps.grh_C + 100) * C_m * (C_t + 1) ^ 3 * 1000000000) *
          (Real.log (2 * (N : ℝ)) + 1) ^ 8 * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by ring
    _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 55 / 1000000 : ℝ) := by gcongr
    _ = (2 * (N : ℝ)) ^ (1 / 10000000 + (1 - 55 / 1000000) : ℝ) :=
        (Real.rpow_add h2N_pos _ _).symm
    _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)

lemma stage2_A2_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => A2_sieved N c p - Surr_A2 N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 5148 / 100000000 : ℝ) := by
  obtain ⟨C_m, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  filter_upwards [A2_sieved_minor_bound exps, A2_sieved_major_bound inps exps,
      G2_w_wU_minor_bound inps exps, A2_blk_mainSum_pos_and_bound, hiI_subset_winI,
      Y_mid_ge_five_and_le_z, rpow_ev_ge_2c (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 100000000),
      log_le_rpow_ev (400000 * (C_m + 1)) 4 (1 / 100000000 : ℝ) (by norm_num),
      eventually_ge_atTop 100] with N hmin hmaj hG2 hblk _hsub ⟨_hY5, _hYz, hz16⟩ h2pow hlog4 _hN100 c hc θ
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  by_cases hθ : ChenBridge.IsMajorArc N θ
  · exact (hmaj c hc θ hθ).trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  · have hA2_min := hmin c hc θ hθ
    have hG2_min := hG2 c hc θ hθ
    have hR_nn : 0 ≤ R_A2_cut N := Finset.sum_nonneg fun j hj =>
      hblk.1 j (Finset.mem_range.mp hj)
    have hR_le : R_A2_cut N ≤ 32 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := hblk.2
    have hm5_le : modelNorm5 (z_chen N - 1) ≤ C_m * (Real.log (2 * (N : ℝ)) + 1) := by
      have hle1 := hCm (z_chen N - 1) (by omega)
      have hz_le_2N : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (Nat.sub_le (z_chen N) 1).trans (z_chen_le_two_mul (by omega))
      have hz_pos : (0 : ℝ) < ((z_chen N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z_chen N - 1)
      linarith [hle1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hz_pos hz_le_2N) hCm_pos.le)]
    have hSurr_eq : realFourier (winI N) (Surr_A2 N c) θ =
        ((modelNorm5 (z_chen N - 1) * R_A2_cut N : ℝ) : ℂ) *
          realFourier (winI N) (fun p => G₂_w N c (w_U N) p) θ := by
      unfold realFourier Surr_A2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Complex.ofReal_mul]; ring
    have hSurr_min : ‖realFourier (winI N) (Surr_A2 N c) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 5149 / 100000000 : ℝ) := by
      rw [hSurr_eq, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (modelNorm5_pos _).le hR_nn)]
      have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
      have hCm_nn : 0 ≤ C_m := hCm_pos.le
      calc modelNorm5 (z_chen N - 1) * R_A2_cut N * ‖realFourier (winI N) (fun p => G₂_w N c (w_U N) p) θ‖
          ≤ (C_m * (Real.log (2 * (N : ℝ)) + 1)) *
              (32 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
              ((3 * Real.log (2 * (N : ℝ)) + 2) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ)) := by
            gcongr
        _ ≤ ((400000 * (C_m + 1)) * (Real.log (2 * (N : ℝ)) + 1) ^ 4) *
              (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
            have h32 : 3 * Real.log (2 * (N : ℝ)) + 2 ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) := by linarith
            calc _ ≤ (C_m * (Real.log (2 * (N : ℝ)) + 1)) *
                    (32 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
                    ((3 * (Real.log (2 * (N : ℝ)) + 1)) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ)) := by gcongr
              _ = (96 * C_m) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by ring
              _ ≤ _ := by gcongr <;> linarith [hCm_pos]
        _ ≤ (2 * (N : ℝ)) ^ (1 / 100000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 / 100000000 + (1 - 515 / 10000000) : ℝ) :=
            (Real.rpow_add h2N_pos _ _).symm
        _ = (2 * (N : ℝ)) ^ (1 - 5149 / 100000000 : ℝ) := by congr 1; norm_num
    have hsub_rf : realFourier (winI N) (fun p => A2_sieved N c p - Surr_A2 N c p) θ =
        realFourier (winI N) (A2_sieved N c) θ - realFourier (winI N) (Surr_A2 N c) θ :=
      realFourier_sub (winI N) (A2_sieved N c) (Surr_A2 N c) θ
    rw [hsub_rf]
    calc ‖realFourier (winI N) (A2_sieved N c) θ - realFourier (winI N) (Surr_A2 N c) θ‖
        ≤ ‖realFourier (winI N) (A2_sieved N c) θ‖ + ‖realFourier (winI N) (Surr_A2 N c) θ‖ :=
          norm_sub_le _ _
      _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) + (2 * (N : ℝ)) ^ (1 - 5149 / 100000000 : ℝ) := add_le_add
            hA2_min hSurr_min
      _ ≤ 2 * (2 * (N : ℝ)) ^ (1 - 5149 / 100000000 : ℝ) := by
          have hrp : (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) ≤
              (2 * (N : ℝ)) ^ (1 - 5149 / 100000000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
          linarith
      _ ≤ (2 * (N : ℝ)) ^ (1 / 100000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 5149 / 100000000 : ℝ) :=
          mul_le_mul_of_nonneg_right h2pow (by positivity)
      _ = (2 * (N : ℝ)) ^ (1 - 5148 / 100000000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 1; norm_num

private lemma chen_A2_Dp_common_aux (N D₀ : ℕ)
    (h2pow : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hpow_N : max (D₀ : ℝ) 1000 ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (hN100k : 100000 ≤ N) :
    ∀ q : ℕ, z_chen N ≤ q → (q : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) →
      (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) q : ℝ) ∧
        D₀ ≤ ChenBridge.Dp_a2 (2 * N) q ∧
        (ChenBridge.Dp_a2 (2 * N) q : ℝ) ≤ (z_chen N : ℝ) ^ (3 : ℝ) ∧
        ChenBridge.sp_a2 (2 * N) q ≤ 3 := by
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  let z := z_chen N
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz_ge
  have hz1000 : 1000 ≤ z := by
    have ha : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) ≥ 16 ^ (3 : ℕ) := by gcongr
    have hb : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) = (2 * (N : ℝ)) ^ (3 / 100000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2Npos.le]; congr 1; norm_num
    rw [hb] at ha
    have hc : (2 * (N : ℝ)) ^ (3 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    exact_mod_cast (by linarith : (1000 : ℝ) ≤ (z : ℝ))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  let s₀ : ℝ := ChenBridge.chen_s0
  have hs0_eq : s₀ = 496 / 125 := rfl
  intro q hzq hq_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le hz_pos (by exact_mod_cast hzq)
  have hz_s0_ge : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ≤ (z : ℝ) ^ s₀ := by
    have h1 : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) = ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ s₀ := by
      rw [← Real.rpow_mul h2Npos.le, hs0_eq]; congr 1; norm_num
    rw [h1]; exact Real.rpow_le_rpow (by positivity) hz_ge (by rw [hs0_eq]; norm_num)
  have hq_ge : (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) ≤ (z : ℝ) ^ s₀ / (q : ℝ) := by
    have hsub : (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) * (q : ℝ) ≤ (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
      calc _ ≤ (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by rw [← Real.rpow_add h2Npos]; congr 1; norm_num
    exact (le_div_iff₀ hq_pos).mpr (hsub.trans hz_s0_ge)
  have hDp_ge_17 : (2 * (N : ℝ)) ^ (1 / 7 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) q : ℝ) := by
    have hdiff : (2 * (N : ℝ)) ^ (1 / 7 : ℝ) * ((2 * (N : ℝ)) ^ (416 / 21000 : ℝ) - 1) ≥ 1 := by
      have hx17 : (5 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 7 : ℝ) :=
        (by norm_num : (5 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      have hx416 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (416 / 21000 : ℝ) :=
        h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      nlinarith
    have hmul : (2 * (N : ℝ)) ^ (1 / 7 : ℝ) * (2 * (N : ℝ)) ^ (416 / 21000 : ℝ) =
        (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) := by
      rw [← Real.rpow_add h2Npos]; congr 1; norm_num
    have hfl : (z : ℝ) ^ s₀ / (q : ℝ) - 1 < (ChenBridge.Dp_a2 (2 * N) q : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((z : ℝ) ^ s₀ / (q : ℝ))
      dsimp only [ChenBridge.Dp_a2, s₀]; rw [task_z_eq_z_chen]; linarith
    linarith
  have hDp_ge : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) q : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 10 : ℝ) ≤ 1 / 7)).trans hDp_ge_17
  have hDp_ge_D0 : D₀ ≤ ChenBridge.Dp_a2 (2 * N) q := by
    have h1 : (D₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := (le_max_left (D₀ : ℝ) 1000).trans hpow_N
    have h2 : (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    exact_mod_cast h1.trans (h2.trans hDp_ge)
  have hDp_le_zs0 : (ChenBridge.Dp_a2 (2 * N) q : ℝ) ≤ (z : ℝ) ^ s₀ / (q : ℝ) := by
    dsimp only [ChenBridge.Dp_a2, s₀]; rw [task_z_eq_z_chen]; exact Nat.floor_le (by positivity)
  have hDp_le_z3 : (ChenBridge.Dp_a2 (2 * N) q : ℝ) ≤ (z : ℝ) ^ (3 : ℝ) := by
    have hqz : (z : ℝ) ≤ (q : ℝ) := by exact_mod_cast hzq
    have h1 : (z : ℝ) ^ s₀ / (q : ℝ) ≤ (z : ℝ) ^ s₀ / (z : ℝ) := div_le_div_of_nonneg_left (by positivity) hz_pos hqz
    have h2 : (z : ℝ) ^ s₀ / (z : ℝ) = (z : ℝ) ^ (s₀ - 1) := by
      nth_rw 2 [← Real.rpow_one (z : ℝ)]; rw [← Real.rpow_sub hz_pos]
    have h3 : (z : ℝ) ^ (s₀ - 1) ≤ (z : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z)) (by rw [hs0_eq]; norm_num)
    rw [← h2] at h3
    exact hDp_le_zs0.trans (h1.trans h3)
  have hDp_pos : 0 < (ChenBridge.Dp_a2 (2 * N) q : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos h2Npos _) hDp_ge
  have hsp_le3 : ChenBridge.sp_a2 (2 * N) q ≤ 3 := by
    dsimp only [ChenBridge.sp_a2]; rw [task_z_eq_z_chen, div_le_iff₀ hlogz_pos]
    have h1 := Real.log_le_log hDp_pos hDp_le_z3
    rw [Real.log_rpow hz_pos] at h1; linarith
  exact ⟨hDp_ge, hDp_ge_D0, hDp_le_z3, hsp_le3⟩

private lemma chen_A2_blk_p1_else_aux (N D₀ : ℕ) (K : ℝ) (hK_nn : 0 ≤ K)
    (hK : ∀ lo hi : ℕ, ∀ hlo : 5 ≤ lo, HasDimensionOneLocalProductBound (ChenBridge.totientSieve lo hi hlo) K)
    (hgen : ∀ D : ℕ, D₀ ≤ D → ∀ (S : BoundingSieve), HasDimensionOneLocalProductBound S K →
      ∀ s : ℝ, 3 / 2 ≤ s → s ≤ 3 → ∀ {z : ℕ}, (2 : ℝ) ≤ (z : ℝ) →
      (∀ p ∈ S.prodPrimes.primeFactors, p < z) → Nat.ceil ((D : ℝ) ^ (1 / s)) = z →
      S.mainSum (upperRosserWeight S.prodPrimes D) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / s +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100) *
          suzukiVProduct S (z : ℝ))
    (j p₁ : ℕ)
    (hN100k : 100000 ≤ N)
    (hY5 : 5 ≤ Y_mid N)
    (h2pow : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hlog2N_ge : 20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) + 10000 * K / (1 / 10000 : ℝ) +
      1000 ≤ Real.log (2 * (N : ℝ)))
    (hP1 : 5 ≤ max 5 (Y_mid N))
    (hz_pos : (0 : ℝ) < (z_chen N : ℝ))
    (hlogz_pos : 0 < Real.log (z_chen N : ℝ))
    (hlogz_le : Real.log (z_chen N : ℝ) ≤ Real.log (2 * (N : ℝ)) / 8 + Real.log 2)
    (hDp_hi_pos : (0 : ℝ) < (ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) : ℝ))
    (hDp_hi_le : ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) ≤ ChenBridge.Dp_a2 (2 * N) p₁)
    (hDp_p1_D0 : D₀ ≤ ChenBridge.Dp_a2 (2 * N) p₁)
    (hp1_pos : (0 : ℝ) < (p₁ : ℝ))
    (hhi_pos : (0 : ℝ) < (A2_p1_hi N j : ℝ))
    (hhi_le_ratio : (A2_p1_hi N j : ℝ) ≤ (10001 / 10000 : ℝ) * (p₁ : ℝ))
    (hDp_p1_ge : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ))
    (hDp_hi_ge : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) : ℝ))
    (hsp_ge1 : 1 ≤ ChenBridge.sp_a2 (2 * N) p₁)
    (hP1_le_y : max 5 (Y_mid N) ≤ A2_y_blk N j)
    (hy_le_z : A2_y_blk N j ≤ z_chen N)
    (hcase : ¬ (3 / 2 ≤ ChenBridge.sp_a2 (2 * N) (A2_p1_hi N j))) :
    (ChenBridge.totientSieve (max 5 (Y_mid N)) (A2_y_blk N j) hP1).mainSum
        (upperRosserWeight (ChenBridge.totientSieve (max 5 (Y_mid N)) (A2_y_blk N j) hP1).prodPrimes
          (ChenBridge.Dp_a2 (2 * N) p₁)) ≤
      (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
        (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20) *
        sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) hP1) := by
  let P₁ : ℕ := max 5 (Y_mid N)
  let z : ℕ := z_chen N
  let p_hi : ℕ := A2_p1_hi N j
  let η : ℝ := 1 / 10000
  have hη_pos : (0 : ℝ) < η := by norm_num
  let s₀ : ℝ := ChenBridge.chen_s0
  have hs0_eq : s₀ = 496 / 125 := rfl
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hDp_p1_pos : (0 : ℝ) < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := lt_of_lt_of_le (by positivity) hDp_p1_ge
  have hVnn := (sieveProductPrimeFactors_totient_pos_local (lo := P₁) (hi := z) hP1).le
  have hcut_y : ∀ q ∈ (ChenBridge.totientSieve P₁ (A2_y_blk N j) hP1).prodPrimes.primeFactors,
      q < A2_y_blk N j := fun q hq => (mem_primeFactors_prodPrimesIco.mp hq).2.2
  have hy_eq : A2_y_blk N j = Nat.ceil ((ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ^ (2 / 3 : ℝ)) := by
    dsimp only [A2_y_blk, ChenBridge.yp_a2]
    change (if 3 / 2 ≤ ChenBridge.sp_a2 (2 * N) p_hi then _ else Nat.ceil ((ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ^ (2 / 3 : ℝ))) = _
    rw [if_neg hcase]
  let z_ros := Nat.ceil ((ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ^ (1 / (3 / 2 : ℝ)))
  have hy_le_zros : A2_y_blk N j ≤ z_ros := by
    have hDp_hi_leR : (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
      exact_mod_cast hDp_hi_le
    have hexp : (2 / 3 : ℝ) = 1 / (3 / 2 : ℝ) := by norm_num
    rw [hy_eq]; dsimp only [z_ros]; rw [← hexp]
    exact Nat.ceil_mono (Real.rpow_le_rpow (by positivity) hDp_hi_leR (by norm_num))
  have hres := hgen (ChenBridge.Dp_a2 (2 * N) p₁) hDp_p1_D0 (ChenBridge.totientSieve P₁ (A2_y_blk N j) hP1)
    (hK P₁ (A2_y_blk N j) hP1) (3 / 2 : ℝ) (by norm_num) (by norm_num) (z := z_ros)
    (by exact_mod_cast (by have := hP1_le_y; omega : 2 ≤ z_ros))
    (fun q hq => (hcut_y q hq).trans_le hy_le_zros) rfl
  have hVeq : suzukiVProduct (ChenBridge.totientSieve P₁ (A2_y_blk N j) hP1) (z_ros : ℝ) =
      sieveProductPrimeFactors (ChenBridge.totientSieve P₁ (A2_y_blk N j) hP1) := by
    unfold suzukiVProduct sieveProductPrimeFactors ChenBridge.totientSieve
    exact Finset.prod_subset (Finset.filter_subset _ _) fun q hq hnq =>
      False.elim (hnq (Finset.mem_filter.mpr ⟨hq, Nat.cast_lt.mpr ((hcut_y q hq).trans_le hy_le_zros)⟩))
  rw [hVeq] at hres
  have hsplit := prod_totient_sieve_split_local hP1 hP1_le_y hy_le_z
  have hdim := hK P₁ z hP1 (A2_y_blk N j : ℝ) (z : ℝ) (by exact_mod_cast (by have := hP1_le_y; omega : 2 ≤ A2_y_blk N j))
    (by exact_mod_cast hy_le_z)
  have hB_eq : (ChenBridge.totientSieve P₁ z hP1).prodPrimes.primeFactors.filter
      (fun q : ℕ => (A2_y_blk N j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (z : ℝ)) =
      (Finset.Ico (A2_y_blk N j) z).filter Nat.Prime := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Ico]; constructor
    · rintro ⟨hq, hq1, hq2⟩; exact ⟨⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩, (mem_primeFactors_prodPrimesIco.mp hq).1⟩
    · rintro ⟨⟨hq1, hq2⟩, hqp⟩
      exact ⟨mem_primeFactors_prodPrimesIco_mpr_local hqp (hP1_le_y.trans hq1) hq2,
        ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩⟩
  rw [hB_eq] at hdim
  have htail_pos : 0 < ∏ q ∈ (Finset.Ico (A2_y_blk N j) z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) :=
    Finset.prod_pos fun q hq => by
      have hq5 : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP1.trans hP1_le_y).trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
      have hq_sub1 : (4 : ℝ) ≤ (q : ℝ) - 1 := by linarith [hq5]
      have hinv4 : 1 / ((q : ℝ) - 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq_sub1
      linarith [hinv4]
  have hinv_le : (∏ q ∈ (Finset.Ico (A2_y_blk N j) z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)))⁻¹ ≤
      (Real.log (z : ℝ) / Real.log (A2_y_blk N j : ℝ)) * (1 + K / Real.log (A2_y_blk N j : ℝ)) := by
    rw [← Finset.prod_inv_distrib]
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun q hq => ?_)) hdim
    dsimp only [ChenBridge.totientSieve]; rw [totientNu_prime_local (Finset.mem_filter.mp hq).2]
  have hV_rel : sieveProductPrimeFactors (ChenBridge.totientSieve P₁ (A2_y_blk N j) hP1) ≤
      (Real.log (z : ℝ) / Real.log (A2_y_blk N j : ℝ)) * (1 + K / Real.log (A2_y_blk N j : ℝ)) *
        sieveProductPrimeFactors (ChenBridge.totientSieve P₁ z hP1) := by
    have h1 : sieveProductPrimeFactors (ChenBridge.totientSieve P₁ (A2_y_blk N j) hP1) =
        (∏ q ∈ (Finset.Ico (A2_y_blk N j) z).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)))⁻¹ *
          sieveProductPrimeFactors (ChenBridge.totientSieve P₁ z hP1) := by
      rw [hsplit, mul_comm (sieveProductPrimeFactors _), ← mul_assoc, inv_mul_cancel₀ htail_pos.ne', one_mul]
    rw [h1]; exact mul_le_mul_of_nonneg_right hinv_le hVnn
  have hlog_y_big : Real.log (2 * (N : ℝ)) / 15 ≤ Real.log (A2_y_blk N j : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (1 / 15 : ℝ) ≤ (A2_y_blk N j : ℝ) := by
      have hDp23 : (2 * (N : ℝ)) ^ (1 / 15 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ^ (2 / 3 : ℝ) := by
        have ha : ((2 * (N : ℝ)) ^ (1 / 10 : ℝ)) ^ (2 / 3 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hDp_hi_ge (by norm_num)
        rwa [← Real.rpow_mul h2Npos.le, show (1 / 10 : ℝ) * (2 / 3) = 1 / 15 by norm_num] at ha
      exact hDp23.trans (by rw [hy_eq]; exact Nat.le_ceil _)
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos h2Npos _) h1
    rwa [Real.log_rpow h2Npos, show (1 / 15 : ℝ) * Real.log (2 * (N : ℝ)) = Real.log (2 * (N : ℝ)) / 15 by ring] at h2
  have hlog_y_pos : 0 < Real.log (A2_y_blk N j : ℝ) := by linarith [hlog_y_big, hlog2N_pos]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK_le : 1 + K / Real.log (A2_y_blk N j : ℝ) ≤ 1 + η / 100 := by
    have h1 : 10000 * K / η ≤ Real.log (2 * (N : ℝ)) := by
      dsimp only [η]
      have : 0 ≤ 20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) := by positivity
      linarith [hlog2N_ge, this]
    have h2 : 10000 * K ≤ η * Real.log (2 * (N : ℝ)) := by linarith [(div_le_iff₀ hη_pos).mp h1]
    have h4 : K ≤ (η / 100) * (Real.log (2 * (N : ℝ)) / 15) := by linarith [h2]
    have hη100_nn : 0 ≤ η / 100 := by dsimp only [η]; norm_num
    have h5 : K / Real.log (A2_y_blk N j : ℝ) ≤ η / 100 :=
      (div_le_iff₀ hlog_y_pos).mpr (h4.trans (mul_le_mul_of_nonneg_left hlog_y_big hη100_nn))
    linarith [h5]
  have hsp_pos : 0 < ChenBridge.sp_a2 (2 * N) p₁ := by linarith [hsp_ge1]
  -- Relate `Dp_a2 (2*N) p_hi` vs `Dp_a2 (2*N) p₁`: `log(Dp_hi) ≥ (1 - η/200) * log(Dp_p1)`
  have hratio_le : Real.log (z : ℝ) / Real.log (A2_y_blk N j : ℝ) ≤
      ((3 / 2 : ℝ) / ChenBridge.sp_a2 (2 * N) p₁) * (1 + η / 100) := by
    have hDp_rel : (1 / 2 : ℝ) * (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) := by
      have hfl1 : (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≤ (z : ℝ) ^ s₀ / (p₁ : ℝ) := by
        dsimp only [ChenBridge.Dp_a2, s₀]; rw [task_z_eq_z_chen]; exact Nat.floor_le (by positivity)
      have hfl2 : (z : ℝ) ^ s₀ / (p_hi : ℝ) - 1 < (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((z : ℝ) ^ s₀ / (p_hi : ℝ))
        dsimp only [ChenBridge.Dp_a2, s₀]; rw [task_z_eq_z_chen]; linarith
      have hdiv_hi : (z : ℝ) ^ s₀ / ((10001 / 10000 : ℝ) * (p₁ : ℝ)) ≤ (z : ℝ) ^ s₀ / (p_hi : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hhi_pos hhi_le_ratio
      have hDp_big : (10 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) :=
        (by norm_num : (10 : ℝ) ≤ 16).trans ((h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 100000 : ℝ) ≤ 1 / 10))).trans hDp_p1_ge)
      have : (z : ℝ) ^ s₀ / ((10001 / 10000 : ℝ) * (p₁ : ℝ)) = (10000 / 10001 : ℝ) * ((z : ℝ) ^ s₀ / (p₁ : ℝ)) := by ring
      linarith [hfl1, hfl2, hdiv_hi, hDp_big, this]
    have hlog_p1_ge : Real.log (2 * (N : ℝ)) / 10 ≤ Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
      have h2 := Real.log_le_log (Real.rpow_pos_of_pos h2Npos (1 / 10 : ℝ)) hDp_p1_ge
      rwa [Real.log_rpow h2Npos, show (1 / 10 : ℝ) * Real.log (2 * (N : ℝ)) = Real.log (2 * (N : ℝ)) / 10 by ring] at h2
    have hlog_dp_rel : (1 - η / 200) * Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≤
        Real.log (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) := by
      have h1 : Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) - Real.log 2 ≤ Real.log (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) := by
        rw [← Real.log_div hDp_p1_pos.ne' two_ne_zero]
        exact Real.log_le_log (div_pos hDp_p1_pos two_pos) (by linarith [hDp_rel])
      have hl2_le : Real.log 2 ≤ (η / 200) * Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
        have hK10_nn : 0 ≤ 10000 * K / (1 / 10000 : ℝ) := by positivity
        have h2000 : 2000 * (Real.log 2 + 1) / η ≤ Real.log (2 * (N : ℝ)) := by
          dsimp only [η]; linarith [hlog2N_ge, hK10_nn, hlog2_nn]
        have hmul_l : 2000 * (Real.log 2 + 1) ≤ η * Real.log (2 * (N : ℝ)) := by
          linarith [(div_le_iff₀ hη_pos).mp h2000]
        have h1_nn : 0 ≤ η / 200 := by dsimp only [η]; norm_num
        have hstep1 : Real.log 2 ≤ (η / 200) * (Real.log (2 * (N : ℝ)) / 10) := by linarith [hmul_l]
        exact hstep1.trans (mul_le_mul_of_nonneg_left hlog_p1_ge h1_nn)
      linarith [h1, hl2_le]
    have hlog_y_dp : (2 / 3 : ℝ) * (1 - η / 200) * Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≤
        Real.log (A2_y_blk N j : ℝ) := by
      have h1 : (2 / 3 : ℝ) * Real.log (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ≤ Real.log (A2_y_blk N j : ℝ) := by
        have hceil : (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ^ (2 / 3 : ℝ) ≤ (A2_y_blk N j : ℝ) := by
          rw [hy_eq]; exact Nat.le_ceil _
        have ha := Real.log_le_log (Real.rpow_pos_of_pos hDp_hi_pos (2 / 3 : ℝ)) hceil
        rwa [Real.log_rpow hDp_hi_pos] at ha
      linarith [h1, hlog_dp_rel]
    have hdiv_inv : 1 / (1 - η / 200) ≤ 1 + η / 100 := by
      rw [div_le_iff₀ (by dsimp [η]; norm_num)]; dsimp [η]; norm_num
    have hlogDp_pos : 0 < Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
      linarith [hlog_p1_ge, hlog2N_pos]
    have h1_pos : (0 : ℝ) < 1 - η / 200 := by dsimp [η]; norm_num
    calc Real.log (z : ℝ) / Real.log (A2_y_blk N j : ℝ)
        ≤ Real.log (z : ℝ) / ((2 / 3 : ℝ) * (1 - η / 200) * Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ)) :=
          div_le_div_of_nonneg_left hlogz_pos.le (mul_pos (mul_pos (by norm_num) h1_pos) hlogDp_pos) hlog_y_dp
      _ = ((3 / 2 : ℝ) / ChenBridge.sp_a2 (2 * N) p₁) * (1 / (1 - η / 200)) := by
          dsimp only [ChenBridge.sp_a2, z]
          rw [task_z_eq_z_chen]
          field_simp [hlogz_pos.ne', hlogDp_pos.ne', h1_pos.ne']
      _ ≤ ((3 / 2 : ℝ) / ChenBridge.sp_a2 (2 * N) p₁) * (1 + η / 100) := by
          exact mul_le_mul_of_nonneg_left hdiv_inv (div_nonneg (by norm_num) hsp_pos.le)
  have hprod_le : (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ) +
        η * (2 * Real.exp Real.eulerMascheroniConstant) / 100) *
      (((3 / 2 : ℝ) / ChenBridge.sp_a2 (2 * N) p₁) * (1 + η / 100) * (1 + η / 100)) ≤
      2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
        η * (2 * Real.exp Real.eulerMascheroniConstant) / 20 := by
    have hsp_inv : 1 / ChenBridge.sp_a2 (2 * N) p₁ ≤ 1 := (div_le_one hsp_pos).mpr hsp_ge1
    have hsp_nn : 0 ≤ 1 / ChenBridge.sp_a2 (2 * N) p₁ := div_nonneg zero_le_one hsp_pos.le
    have hexp_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
    dsimp [η] at hsp_inv hsp_nn ⊢
    have h1 : (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ) +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100) *
        (((3 / 2 : ℝ) / ChenBridge.sp_a2 (2 * N) p₁) * (1 + (1 / 10000 : ℝ) / 100) * (1 + (1 / 10000 : ℝ) / 100)) =
        (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁) +
        (2 * Real.exp Real.eulerMascheroniConstant) * (1 / ChenBridge.sp_a2 (2 * N) p₁) *
          ((1 + 1 / 1000000) ^ 2 - 1 + (3 / 2) * (1 / 1000000) * (1 + 1 / 1000000) ^ 2) := by ring
    rw [h1]
    have hnum_le : ((1 + 1 / 1000000 : ℝ) ^ 2 - 1 + (3 / 2 : ℝ) * (1 / 1000000) * (1 + 1 / 1000000) ^ 2) ≤
        (1 / 10000 : ℝ) / 20 := by norm_num
    calc _ ≤ (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁) +
            (2 * Real.exp Real.eulerMascheroniConstant) * 1 * ((1 / 10000 : ℝ) / 20) := by
          gcongr
      _ = _ := by ring
  have hStep1 : @BoundingSieve.mainSum (ChenBridge.totientSieve P₁ (A2_y_blk N j) hP1)
        (upperRosserWeight (ChenBridge.prodPrimesIco P₁ (A2_y_blk N j)) (ChenBridge.Dp_a2 (2 * N) p₁)) ≤
      (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ) +
        η * (2 * Real.exp Real.eulerMascheroniConstant) / 100) *
        (((3 / 2 : ℝ) / ChenBridge.sp_a2 (2 * N) p₁) * (1 + η / 100) * (1 + η / 100) *
          sieveProductPrimeFactors (ChenBridge.totientSieve P₁ z hP1)) := by
    have hpref_nn : 0 ≤ 2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ) +
        η * (2 * Real.exp Real.eulerMascheroniConstant) / 100 := by dsimp only [η]; positivity
    have hhr_nn : 0 ≤ (3 / 2 : ℝ) / ChenBridge.sp_a2 (2 * N) p₁ * (1 + η / 100) := by
      dsimp only [η]; exact mul_nonneg (div_nonneg (by norm_num) hsp_pos.le) (by norm_num)
    have hKV_nn : 0 ≤ 1 + K / Real.log (A2_y_blk N j : ℝ) := add_nonneg
        zero_le_one (div_nonneg hK_nn hlog_y_pos.le)
    refine hres.trans (mul_le_mul_of_nonneg_left (hV_rel.trans ?_) hpref_nn)
    exact mul_le_mul_of_nonneg_right (mul_le_mul hratio_le hK_le hKV_nn hhr_nn) hVnn
  rw [← mul_assoc] at hStep1
  exact hStep1.trans (mul_le_mul_of_nonneg_right hprod_le hVnn)


private lemma chen_A2_blk_p1_then_aux (N D₀ : ℕ) (K : ℝ)
    (hK : ∀ lo hi : ℕ, ∀ hlo : 5 ≤ lo, HasDimensionOneLocalProductBound (ChenBridge.totientSieve lo hi hlo) K)
    (hgen : ∀ (D : ℕ), D₀ ≤ D →
      ∀ (S : BoundingSieve) (_hK : HasDimensionOneLocalProductBound S K) (s : ℝ),
      (3 / 2 : ℝ) ≤ s → s ≤ 3 →
      ∀ {z : ℕ}, (2 : ℝ) ≤ (z : ℝ) →
      (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
      (Nat.ceil ((D : ℝ) ^ (1 / s)) : ℕ) = z →
      @BoundingSieve.mainSum S (upperRosserWeight S.prodPrimes D) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / s +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100) *
          suzukiVProduct S (z : ℝ))
    (j p₁ : ℕ)
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ))
    (hP1 : 5 ≤ max 5 (Y_mid N))
    (hz_pos : (0 : ℝ) < (z_chen N : ℝ))
    (hz2 : 2 ≤ z_chen N)
    (hlogz_pos : 0 < Real.log (z_chen N : ℝ))
    (hDp_hi_pos : (0 : ℝ) < (ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) : ℝ))
    (hDp_hi_le : ChenBridge.Dp_a2 (2 * N) (A2_p1_hi N j) ≤ ChenBridge.Dp_a2 (2 * N) p₁)
    (hDp_p1_ge : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ))
    (hDp_p1_D0 : D₀ ≤ ChenBridge.Dp_a2 (2 * N) p₁)
    (hsp_p1_le3 : ChenBridge.sp_a2 (2 * N) p₁ ≤ 3)
    (hcase : 3 / 2 ≤ ChenBridge.sp_a2 (2 * N) (A2_p1_hi N j)) :
    @BoundingSieve.mainSum (ChenBridge.totientSieve (max 5 (Y_mid N)) (A2_y_blk N j) hP1)
        (upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j)) (ChenBridge.Dp_a2 (2 * N) p₁)) ≤
      (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
        (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20) *
        sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) hP1) := by
  let P₁ := max 5 (Y_mid N)
  let z := z_chen N
  let p_hi := A2_p1_hi N j
  have hDp_p1_pos : 0 < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := lt_of_lt_of_le (by positivity) hDp_p1_ge
  have hVnn := (sieveProductPrimeFactors_totient_pos_local (lo := P₁) (hi := z) hP1).le
  have hy_eq : A2_y_blk N j = z := by
    dsimp only [A2_y_blk, ChenBridge.yp_a2]
    change (if 3 / 2 ≤ ChenBridge.sp_a2 (2 * N) p_hi then Taske724d7d203de1af512de02c5_z (2 * N) else _) = z
    rw [if_pos hcase, task_z_eq_z_chen]
  have hsp_ge32 : 3 / 2 ≤ ChenBridge.sp_a2 (2 * N) p₁ := by
    dsimp only [ChenBridge.sp_a2] at hcase ⊢
    rw [task_z_eq_z_chen] at hcase ⊢
    refine hcase.trans (div_le_div_of_nonneg_right ?_ hlogz_pos.le)
    exact Real.log_le_log hDp_hi_pos (by exact_mod_cast hDp_hi_le)
  have hDp_s : (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ^ (1 / ChenBridge.sp_a2 (2 * N) p₁) = (z : ℝ) := by
    rw [← Real.exp_log (Real.rpow_pos_of_pos hDp_p1_pos _), Real.log_rpow hDp_p1_pos]
    have hlogDp_ne : Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ≠ 0 := by
      have : (1 : ℝ) < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
        have : (10 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) :=
          (by norm_num : (10 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 100000 : ℝ) ≤ 1 / 10)))
        linarith
      exact (Real.log_pos this).ne'
    have hdiv : 1 / ChenBridge.sp_a2 (2 * N) p₁ * Real.log (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) = Real.log (z : ℝ) := by
      dsimp only [ChenBridge.sp_a2]; rw [task_z_eq_z_chen, one_div_div, div_mul_cancel₀ _ hlogDp_ne]
    rw [hdiv, Real.exp_log hz_pos]
  have hceil_eq : Nat.ceil ((ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) ^ (1 / ChenBridge.sp_a2 (2 * N) p₁)) = z := by
    rw [hDp_s]; exact Nat.ceil_natCast z
  have hres := hgen (ChenBridge.Dp_a2 (2 * N) p₁) hDp_p1_D0 (ChenBridge.totientSieve P₁ z hP1)
    (hK P₁ z hP1) (ChenBridge.sp_a2 (2 * N) p₁) hsp_ge32 hsp_p1_le3 (z := z)
    (by exact_mod_cast hz2)
    (fun q hq => (mem_primeFactors_prodPrimesIco.mp hq).2.2) hceil_eq
  have hVeq : suzukiVProduct (ChenBridge.totientSieve P₁ z hP1) (z : ℝ) =
      sieveProductPrimeFactors (ChenBridge.totientSieve P₁ z hP1) := by
    unfold suzukiVProduct sieveProductPrimeFactors ChenBridge.totientSieve
    exact Finset.prod_subset (Finset.filter_subset _ _) fun q hq hnq =>
      False.elim (hnq (Finset.mem_filter.mpr ⟨hq, Nat.cast_lt.mpr (mem_primeFactors_prodPrimesIco.mp hq).2.2⟩))
  rw [hVeq] at hres; rw [hy_eq]
  refine hres.trans (mul_le_mul_of_nonneg_right ?_ hVnn)
  have hexp_nn : 0 ≤ Real.exp Real.eulerMascheroniConstant := (Real.exp_pos _).le
  linarith [hexp_nn]

private lemma chen_A2_blk_p1_bound (N D₀ : ℕ) (K : ℝ) (hK_nn : 0 ≤ K)
    (hK : ∀ lo hi : ℕ, (hlo : 5 ≤ lo) →
      HasDimensionOneLocalProductBound (ChenBridge.totientSieve lo hi hlo) K)
    (hgen : ∀ (D : ℕ), D₀ ≤ D →
      ∀ (S : BoundingSieve) (_hK : HasDimensionOneLocalProductBound S K) (s : ℝ),
      (3 / 2 : ℝ) ≤ s → s ≤ 3 →
      ∀ {z : ℕ}, (2 : ℝ) ≤ (z : ℝ) →
      (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
      (Nat.ceil ((D : ℝ) ^ (1 / s)) : ℕ) = z →
      @BoundingSieve.mainSum S (upperRosserWeight S.prodPrimes D) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / s +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100) *
          suzukiVProduct S (z : ℝ))
    (hN100k : 100000 ≤ N)
    (hY5 : 5 ≤ Y_mid N) (hYz : Y_mid N ≤ z_chen N)
    (h2pow : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hpow_N : max (D₀ : ℝ) 1000 ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (hlog2N_ge : 20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) + 10000 * K / (1 / 10000 : ℝ) +
      1000 ≤ Real.log (2 * (N : ℝ))) :
    ∀ j < A2_J N, ∀ p₁ ∈ A2_P1_set N j,
      (1 / ((p₁ : ℝ) - 1)) *
        @BoundingSieve.mainSum (ChenBridge.totientSieve (max 5 (Y_mid N)) (A2_y_blk N j) (le_max_left _ _))
          (upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (A2_y_blk N j)) (ChenBridge.Dp_a2 (2 * N) p₁)) ≤
        (1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20) *
          sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) := by
  let η : ℝ := 1 / 10000
  have hη_pos : (0 : ℝ) < η := by norm_num
  let ε : ℝ := η * (2 * Real.exp Real.eulerMascheroniConstant) / 100
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  let P₁ := max 5 (Y_mid N)
  have hP1 : 5 ≤ P₁ := le_max_left _ _
  let z := z_chen N
  let r_root := Taske724d7d203de1af512de02c5_root (2 * N)
  let r_cut := ChenBridge.P_cut_chen N
  have hz_eq_task : z = Taske724d7d203de1af512de02c5_z (2 * N) := (task_z_eq_z_chen N).symm
  have hz_eq_br : z = ChenBridge.chen10_z (2 * N) := (chen10_z_eq_z_chen N).symm
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hz_le : (z : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
    have h1 : (z : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz_ge
  have hz1000 : 1000 ≤ z := by
    have h1 : (10 : ℝ) ^ (3 : ℕ) ≤ (z : ℝ) := by
      have : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      have : (10 : ℝ) ^ (3 : ℕ) ≤ 1000 := by norm_num
      have h2' : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≥ 1000 := by
        have ha : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) ≥ 16 ^ (3 : ℕ) := by gcongr
        have hb : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) = (2 * (N : ℝ)) ^ (3 / 100000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2Npos.le]; congr 1; norm_num
        rw [hb] at ha
        have hc : (2 * (N : ℝ)) ^ (3 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        linarith
      linarith
    exact_mod_cast (by linarith [show (10 : ℝ) ^ (3 : ℕ) = 1000 by norm_num] : (1000 : ℝ) ≤ (z : ℝ))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (2 * (N : ℝ)) / 8 + Real.log 2 := by
    have h1 := Real.log_le_log hz_pos hz_le
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2Npos _).ne', Real.log_rpow h2Npos] at h1
    linarith
  have hP1_le_15 : (P₁ : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 15 : ℝ) := by
    have hY_lt : (Y_mid N : ℝ) < (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h5_15 : (5 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 15 : ℝ) :=
      (by norm_num : (5 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
    have hY_15 : (Y_mid N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 15 : ℝ) := by
      have h1 : (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) + 1 ≤ 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by
        have : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      have h2 : 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 15 : ℝ) := by
        calc 2 * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ)
            ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (55 / 1000000 : ℝ) := by gcongr
          _ = (2 * (N : ℝ)) ^ (1 / 1000 + 55 / 1000000 : ℝ) := (Real.rpow_add h2Npos _ _).symm
          _ ≤ (2 * (N : ℝ)) ^ (1 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    exact_mod_cast max_le h5_15 hY_15
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hrcut_le_root : r_cut ≤ r_root := by
    have h1 : (r_cut : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
      rw [hcast2N]; exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    exact Nat.le_floor (h1.trans h2)
  have hr_root_le : (r_root : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [← hcast2N]; exact Nat.floor_le (by positivity)
  let s₀ : ℝ := ChenBridge.chen_s0
  have hs0_eq : s₀ = 496 / 125 := rfl
  intro j _hj p₁ hp₁
  have hp1_mem := (Finset.mem_filter.mp hp₁).1
  have hp1_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp1_mem).1
  have hp1_pr := (Finset.mem_filter.mp hp1_mem).2
  have hp1_z : z ≤ p₁ := hz_eq_br ▸ hp1_Icc.1
  have hp1_rcut : p₁ ≤ r_cut := hp1_Icc.2
  have hp1_root : p₁ ≤ r_root := hp1_rcut.trans hrcut_le_root
  have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pr.pos
  have hp1_le_root : (p₁ : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
    (Nat.cast_le.mpr hp1_root).trans hr_root_le
  let p_hi := A2_p1_hi N j
  have hp1_le_hi : p₁ ≤ p_hi := by
    have hp1_blk := (Finset.mem_filter.mp hp₁).2
    exact le_min hp1_rcut (Nat.le_sub_one_of_lt hp1_blk.2)
  have hhi_le_ratio : (p_hi : ℝ) ≤ (10001 / 10000 : ℝ) * (p₁ : ℝ) := by
    have hblk := (Finset.mem_filter.mp hp₁).2
    have hceil_gt0 : (0 : ℝ) < (ChenBridge.chen10_z (2 * N) : ℝ) * (10001 / 10000 : ℝ) ^ (j + 1) := by
      have : 0 < ChenBridge.chen10_z (2 * N) := by rw [chen10_z_eq_z_chen]; omega
      positivity
    have hlt : ((A2_blk_lo N (j + 1) - 1 : ℕ) : ℝ) < (ChenBridge.chen10_z (2 * N) : ℝ) * (10001 / 10000 : ℝ) ^ (j + 1) := by
      have hpos_ceil : 1 ≤ A2_blk_lo N (j + 1) := Nat.one_le_ceil_iff.mpr hceil_gt0
      rw [Nat.cast_sub hpos_ceil, Nat.cast_one]
      have := Nat.ceil_lt_add_one hceil_gt0.le
      dsimp only [A2_blk_lo] at this ⊢; linarith
    have hlo_le : (ChenBridge.chen10_z (2 * N) : ℝ) * (10001 / 10000 : ℝ) ^ j ≤ (A2_blk_lo N j : ℝ) :=
      Nat.le_ceil _
    have hp_hi_le : (p_hi : ℝ) ≤ ((A2_blk_lo N (j + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
    have hpow_eq : (ChenBridge.chen10_z (2 * N) : ℝ) * (10001 / 10000 : ℝ) ^ (j + 1) =
        (10001 / 10000 : ℝ) * ((ChenBridge.chen10_z (2 * N) : ℝ) * (10001 / 10000 : ℝ) ^ j) := by
      rw [pow_succ]; ring
    have hp1_ge_lo : (A2_blk_lo N j : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hblk.1
    nlinarith
  have hhi_pos : (0 : ℝ) < (p_hi : ℝ) := lt_of_lt_of_le hp1_pos (by exact_mod_cast hp1_le_hi)
  have hhi_le_root : (p_hi : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
    (Nat.cast_le.mpr ((min_le_left _ _).trans hrcut_le_root)).trans hr_root_le
  have hDp_common := chen_A2_Dp_common_aux N D₀ h2pow h16 hpow_N hN100k
  obtain ⟨hDp_p1_ge, hDp_p1_D0, _, hsp_p1_le3⟩ := hDp_common p₁ hp1_z hp1_le_root
  obtain ⟨hDp_hi_ge, _, _, _⟩ := hDp_common p_hi (hp1_z.trans hp1_le_hi) hhi_le_root
  have hDp_p1_pos : 0 < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := lt_of_lt_of_le (by positivity) hDp_p1_ge
  have hDp_hi_pos : 0 < (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) := lt_of_lt_of_le (by positivity) hDp_hi_ge
  have hDp_hi_le : ChenBridge.Dp_a2 (2 * N) p_hi ≤ ChenBridge.Dp_a2 (2 * N) p₁ := by
    dsimp only [ChenBridge.Dp_a2]
    exact Nat.floor_mono (div_le_div_of_nonneg_left (by positivity) hp1_pos (by exact_mod_cast hp1_le_hi))
  have hy_le_z : A2_y_blk N j ≤ z := by
    dsimp only [z]; rw [← chen10_z_eq_z_chen]
    exact A2_y_blk_le_z N j (by omega)
  have hP1_le_y : P₁ ≤ A2_y_blk N j := by
    have hDp23 : (2 * (N : ℝ)) ^ (1 / 15 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : ((2 * (N : ℝ)) ^ (1 / 10 : ℝ)) ^ (2 / 3 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p_hi : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hDp_hi_ge (by norm_num)
      rw [← Real.rpow_mul h2Npos.le, show (1 / 10 : ℝ) * (2 / 3) = 1 / 15 by norm_num] at h1
      exact h1
    dsimp only [A2_y_blk, ChenBridge.yp_a2]; split_ifs
    · rw [task_z_eq_z_chen]
      have hz15 : (P₁ : ℝ) ≤ (z : ℝ) :=
        hP1_le_15.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 15 : ℝ) ≤ 1 / 8)).trans hz_ge)
      exact_mod_cast hz15
    · exact_mod_cast hP1_le_15.trans (hDp23.trans (Nat.le_ceil _))
  have hsp_ge1 : 1 ≤ ChenBridge.sp_a2 (2 * N) p₁ := by
    dsimp only [ChenBridge.sp_a2]; rw [task_z_eq_z_chen, le_div_iff₀ hlogz_pos]
    have hz_17 : (z : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 7 : ℝ) := by
      have h2 : (2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 7 : ℝ) := by
        have h2_56 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 56 : ℝ) :=
          h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
        calc _ ≤ (2 * (N : ℝ)) ^ (1 / 56 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by gcongr
          _ = (2 * (N : ℝ)) ^ (1 / 7 : ℝ) := by rw [← Real.rpow_add h2Npos]; congr 1; norm_num
      exact hz_le.trans h2
    have hDp17 : (2 * (N : ℝ)) ^ (1 / 7 : ℝ) ≤ (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
      have hz_s0 : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ≤ (z : ℝ) ^ s₀ := by
        have h1 : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) = ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ s₀ := by
          rw [← Real.rpow_mul h2Npos.le, hs0_eq]; congr 1; norm_num
        rw [h1]; exact Real.rpow_le_rpow (by positivity) hz_ge (by rw [hs0_eq]; norm_num)
      have hq_ge : (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) ≤ (z : ℝ) ^ s₀ / (p₁ : ℝ) := by
        have hsub : (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) * (p₁ : ℝ) ≤ (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
          calc _ ≤ (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by gcongr
            _ = (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by rw [← Real.rpow_add h2Npos]; congr 1; norm_num
        exact (le_div_iff₀ hp1_pos).mpr (hsub.trans hz_s0)
      have hdiff : (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) - (2 * (N : ℝ)) ^ (1 / 7 : ℝ) ≥ 1 := by
        have hx17 : (5 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 7 : ℝ) :=
          (by norm_num : (5 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
        have hx416 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (416 / 21000 : ℝ) :=
          h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
        have hmul : (2 * (N : ℝ)) ^ (1 / 7 : ℝ) * (2 * (N : ℝ)) ^ (416 / 21000 : ℝ) =
            (2 * (N : ℝ)) ^ (488 / 3000 : ℝ) := by rw [← Real.rpow_add h2Npos]; congr 1; norm_num
        nlinarith
      have hfl : (z : ℝ) ^ s₀ / (p₁ : ℝ) - 1 < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) := by
        have h1 : (z : ℝ) ^ s₀ / (p₁ : ℝ) < (ChenBridge.Dp_a2 (2 * N) p₁ : ℝ) + 1 := by
          dsimp only [ChenBridge.Dp_a2, s₀]; rw [task_z_eq_z_chen]; exact Nat.lt_floor_add_one _
        linarith
      linarith
    linarith [Real.log_le_log hz_pos (hz_17.trans hDp17)]
  have hcoeff_nn : 0 ≤ 1 / ((p₁ : ℝ) - 1) := by
    have hp2R : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_pr.two_le
    exact div_nonneg zero_le_one (by linarith)
  rw [mul_assoc (1 / ((p₁ : ℝ) - 1))]
  refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
  have hVnn := (sieveProductPrimeFactors_totient_pos_local (lo := P₁) (hi := z) hP1).le
  have hcut_y : ∀ q ∈ (ChenBridge.totientSieve P₁ (A2_y_blk N j) hP1).prodPrimes.primeFactors,
      q < A2_y_blk N j := fun q hq => (mem_primeFactors_prodPrimesIco.mp hq).2.2
  by_cases hcase : 3 / 2 ≤ ChenBridge.sp_a2 (2 * N) p_hi
  · exact chen_A2_blk_p1_then_aux N D₀ K hK hgen j p₁ h16 h2N1 hP1 hz_pos (by omega) hlogz_pos hDp_hi_pos hDp_hi_le hDp_p1_ge hDp_p1_D0 hsp_p1_le3 hcase
  · exact chen_A2_blk_p1_else_aux N D₀ K hK_nn hK hgen j p₁ hN100k hY5 h2pow h16 hlog2N_ge hP1 hz_pos hlogz_pos hlogz_le hDp_hi_pos hDp_hi_le hDp_p1_D0 hp1_pos hhi_pos hhi_le_ratio hDp_p1_ge hDp_hi_ge hsp_ge1 hP1_le_y hy_le_z hcase

private lemma chen_A2_tail_mertens_lb (N : ℕ) (CM : ℝ) (hCM_pos : 0 < CM)
    (hCM : ∀ n : ℕ, 2 ≤ n →
      |GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum n -
        (Real.log (Real.log (n : ℝ)) + GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant)| ≤
          CM / Real.log (n : ℝ))
    (h2pow : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hN100k : 100000 ≤ N)
    (hlog2N_ge : 200000000 * (Real.log 2 + 1) + 1000000 * CM + 1000 ≤ Real.log (2 * (N : ℝ))) :
    (1459 / 1000000 : ℝ) ≤
      ∑ p ∈ (Finset.Ioc (ChenBridge.P_cut_chen N) (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime,
        (1 / ((p : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p : ℝ) / Real.log (z_chen N : ℝ))) := by
  let η : ℝ := 1 / 10000
  let K : ℝ := 0
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  let z := z_chen N
  let r_root := Taske724d7d203de1af512de02c5_root (2 * N)
  let r_cut := ChenBridge.P_cut_chen N
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hz_le : (z : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
    have h1 : (z : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz_ge
  have hlogz_pos : 0 < Real.log (z : ℝ) := by
    have h1 : (2 : ℝ) ≤ (z : ℝ) := (h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))).trans hz_ge
    exact Real.log_pos (by linarith)
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (2 * (N : ℝ)) / 8 + Real.log 2 := by
    have h1 := Real.log_le_log hz_pos hz_le
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2Npos _).ne', Real.log_rpow h2Npos] at h1
    linarith
  have hlogz_ge : Real.log (2 * (N : ℝ)) / 8 ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hz_ge
    rwa [Real.log_rpow h2Npos, one_div, inv_mul_eq_div] at h1
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hr_root_le : (r_root : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [← hcast2N]; dsimp only [r_root, Taske724d7d203de1af512de02c5_root]; exact Nat.floor_le (by positivity)
  let s₀ : ℝ := ChenBridge.chen_s0
  have hs0_eq : s₀ = 496 / 125 := rfl
  have hpow_rcut_ge16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
    h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 100000 : ℝ) ≤ 33268 / 100000))
  have hrcut_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ (r_cut : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) < (r_cut : ℝ) + 1 := by
      dsimp only [r_cut, ChenBridge.P_cut_chen]
      exact Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))
    linarith [h1, hpow_rcut_ge16]
  have hrcut_ge8 : (8 : ℝ) ≤ (r_cut : ℝ) := by linarith
  have hrcut_le_pow : (r_cut : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
    dsimp only [r_cut, ChenBridge.P_cut_chen]; exact Nat.floor_le (by positivity)
  have hlog_rcut_pos : 0 < Real.log (r_cut : ℝ) := Real.log_pos (by linarith)
  have hlog_rcut_le : Real.log (r_cut : ℝ) ≤ (33268 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) := by
    have h1 := Real.log_le_log (by linarith) hrcut_le_pow
    rwa [Real.log_rpow h2Npos] at h1
  have hlog_rcut_ge : (33267 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log (r_cut : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hrcut_ge
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2Npos _).ne', Real.log_rpow h2Npos] at h1
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ (1 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have : 0 ≤ 1000000 * CM + 1000 := by positivity
      linarith
    linarith
  have hroot_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (r_root : ℝ) := by
    have h1 : ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) < (r_root : ℝ) + 1 := by
      dsimp only [r_root, Taske724d7d203de1af512de02c5_root]
      exact Nat.lt_floor_add_one (((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ))
    rw [hcast2N] at h1
    have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
      h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    linarith [h1, h2]
  have hlog_root_ge : (33332 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log (r_root : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hroot_ge
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h2Npos _).ne', Real.log_rpow h2Npos] at h1
    have hl2 : Real.log 2 ≤ (1 / 1000000 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have : 0 ≤ 1000000 * CM + 1000 := by positivity
      linarith [hlog2N_ge, this]
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith [h1, h2, hl2]
  have hterm_lb : ∀ p ∈ (Finset.Ioc r_cut r_root).filter Nat.Prime,
      (1 / (1308 / 1000 : ℝ)) * (1 / (p : ℝ)) ≤
        (1 / ((p : ℝ) - 1)) * (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ))) := fun p hp => by
    have hpp := (Finset.mem_filter.mp hp).2
    have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hp_inv : (1 / (p : ℝ)) ≤ (1 / ((p : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hden_pos : 0 < s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) := by
      have h1 : Real.log (p : ℝ) ≤ Real.log (2 * (N : ℝ)) / 3 := by
        have h := Real.log_le_log hp_pos ((Nat.cast_le.mpr hmem.2).trans hr_root_le)
        rw [Real.log_rpow h2Npos] at h; linarith
      have h2 : Real.log (p : ℝ) / Real.log (z : ℝ) ≤ 8 / 3 := by rw [div_le_iff₀ hlogz_pos]; linarith [h1, hlogz_ge]
      rw [hs0_eq]; linarith
    have hden_ub : s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) ≤ 1308 / 1000 := by
      have h1 : Real.log (r_cut : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith [hrcut_ge8]) (by exact_mod_cast hmem.1.le)
      have h2 : Real.log (z : ℝ) ≤ (1 / 8 + 1 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) := by
        have hl2 : Real.log 2 ≤ (1 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) := by
          have : 0 ≤ 1000000 * CM + 1000 := by positivity
          linarith
        linarith [hlogz_le]
      have h3 : (2660 / 1000 : ℝ) * Real.log (z : ℝ) ≤ Real.log (p : ℝ) := by
        have : (2660 / 1000 : ℝ) * (1 / 8 + 1 / 100000 : ℝ) ≤ 33267 / 100000 := by norm_num
        calc (2660 / 1000 : ℝ) * Real.log (z : ℝ)
            ≤ (2660 / 1000 : ℝ) * ((1 / 8 + 1 / 100000 : ℝ) * Real.log (2 * (N : ℝ))) := by gcongr
          _ = ((2660 / 1000 : ℝ) * (1 / 8 + 1 / 100000 : ℝ)) * Real.log (2 * (N : ℝ)) := by ring
          _ ≤ (33267 / 100000 : ℝ) * Real.log (2 * (N : ℝ)) := by gcongr
          _ ≤ Real.log (r_cut : ℝ) := hlog_rcut_ge
          _ ≤ Real.log (p : ℝ) := h1
      have h4 : (2660 / 1000 : ℝ) ≤ Real.log (p : ℝ) / Real.log (z : ℝ) :=
        (le_div_iff₀ hlogz_pos).mpr h3
      rw [hs0_eq]; linarith
    have hinv_den : 1 / (1308 / 1000 : ℝ) ≤ 1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ)) :=
      one_div_le_one_div_of_le hden_pos hden_ub
    have hp_inv_nn : 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    rw [mul_comm (1 / (1308 / 1000 : ℝ))]
    exact mul_le_mul hp_inv hinv_den (by positivity) hp_inv_nn
  have hrcut_le_root : r_cut ≤ r_root := by
    have hgap : (2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
      have h2_gap : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 - 33268 / 100000 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      calc (2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 3 - 33268 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add h2Npos]; congr 1; ring
    have hrc_lt : (r_cut : ℝ) ≤ (r_root : ℝ) := by linarith [hrcut_le_pow, hroot_ge, hgap]
    exact_mod_cast hrc_lt
  have hM_root := hCM r_root (by
    have h4_r : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
      (by norm_num : (4 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
    have hr2 : (2 : ℝ) ≤ (r_root : ℝ) := by linarith [hroot_ge, h4_r]
    exact_mod_cast hr2)
  have hM_cut := hCM r_cut (by exact_mod_cast (by linarith [hrcut_ge8] : (2 : ℝ) ≤ (r_cut : ℝ)))
  have hM_diff : Real.log (Real.log (r_root : ℝ)) - Real.log (Real.log (r_cut : ℝ)) -
        CM / Real.log (r_root : ℝ) - CM / Real.log (r_cut : ℝ) ≤
      ∑ p ∈ (Finset.Ioc r_cut r_root).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hprs_eq : GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum r_root -
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum r_cut =
        ∑ p ∈ (Finset.Ioc r_cut r_root).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      simp only [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum,
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo]
      have huni : (Finset.range (r_root + 1)).filter Nat.Prime =
          (Finset.range (r_cut + 1)).filter Nat.Prime ∪ (Finset.Ioc r_cut r_root).filter Nat.Prime := by
        rw [← Finset.filter_union]; congr 1
        ext p; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
        have := hrcut_le_root; omega
      have hdj : Disjoint ((Finset.range (r_cut + 1)).filter Nat.Prime) ((Finset.Ioc r_cut r_root).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
          have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
      rw [huni, Finset.sum_union hdj]; ring
    rw [← hprs_eq]
    have h1 := (abs_le.mp hM_root).1
    have h2 := (abs_le.mp hM_cut).2
    linarith
  have hlog_ratio : (1919 / 1000000 : ℝ) ≤
      Real.log (Real.log (r_root : ℝ)) - Real.log (Real.log (r_cut : ℝ)) := by
    rw [← Real.log_div (by linarith) hlog_rcut_pos.ne']
    have hdiv_ge : (33332 / 33268 : ℝ) ≤ Real.log (r_root : ℝ) / Real.log (r_cut : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hlog_rcut_pos]
      nlinarith [hlog_rcut_le, hlog_root_ge]
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : 0 < Real.log (r_root : ℝ)) hlog_rcut_pos)
    have hinv : (Real.log (r_root : ℝ) / Real.log (r_cut : ℝ))⁻¹ ≤ (33332 / 33268 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num : (0 : ℝ) < 33332 / 33268) hdiv_ge
    have hinv_val : (33332 / 33268 : ℝ)⁻¹ = 33268 / 33332 := by norm_num
    have h3 : (1919 / 1000000 : ℝ) ≤ 1 - (33268 / 33332 : ℝ) := by norm_num
    linarith
  have hCM_small : CM / Real.log (r_root : ℝ) + CM / Real.log (r_cut : ℝ) ≤ 1 / 100000 := by
    have h3log : Real.log (2 * (N : ℝ)) / 4 ≤ Real.log (r_cut : ℝ) := by linarith [hlog_rcut_ge, hlog2N_pos]
    have h4log : Real.log (2 * (N : ℝ)) / 4 ≤ Real.log (r_root : ℝ) := by linarith [hlog_root_ge, hlog2N_pos]
    have hcm_r : CM ≤ (1 / 1000000 : ℝ) * Real.log (2 * (N : ℝ)) := by
      have h1 : 0 ≤ Real.log 2 + 1 := add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one
      linarith [hlog2N_ge, h1]
    have h1 : CM / Real.log (r_cut : ℝ) ≤ 4 / 1000000 := by
      calc CM / Real.log (r_cut : ℝ) ≤ CM / (Real.log (2 * (N : ℝ)) / 4) :=
            div_le_div_of_nonneg_left hCM_pos.le (by positivity) h3log
        _ = 4 * CM / Real.log (2 * (N : ℝ)) := by ring
        _ ≤ 4 * ((1 / 1000000 : ℝ) * Real.log (2 * (N : ℝ))) / Real.log (2 * (N : ℝ)) := by gcongr
        _ = 4 / 1000000 := by field_simp [hlog2N_pos.ne']
    have h2 : CM / Real.log (r_root : ℝ) ≤ 4 / 1000000 := by
      calc CM / Real.log (r_root : ℝ) ≤ CM / (Real.log (2 * (N : ℝ)) / 4) :=
            div_le_div_of_nonneg_left hCM_pos.le (by positivity) h4log
        _ = 4 * CM / Real.log (2 * (N : ℝ)) := by ring
        _ ≤ 4 * ((1 / 1000000 : ℝ) * Real.log (2 * (N : ℝ))) / Real.log (2 * (N : ℝ)) := by gcongr
        _ = 4 / 1000000 := by field_simp [hlog2N_pos.ne']
    linarith
  calc (1459 / 1000000 : ℝ) ≤ (1 / (1308 / 1000 : ℝ)) * (1919 / 1000000 - 1 / 100000) := by norm_num
    _ ≤ (1 / (1308 / 1000 : ℝ)) * ∑ p ∈ (Finset.Ioc r_cut r_root).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        gcongr; linarith
    _ = ∑ p ∈ (Finset.Ioc r_cut r_root).filter Nat.Prime, (1 / (1308 / 1000 : ℝ)) * (1 / (p : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum hterm_lb

private lemma chen_A2_step2_aux (N : ℕ)
    (hN100k : 100000 ≤ N)
    (h2pow : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hlog2N_ge : 20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) ≤ Real.log (2 * (N : ℝ))) :
    (∑ p₁ ∈ (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
      (1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
        (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20)) ≤
      (1 + (1 / 10000 : ℝ) / 2) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (∑ p₁ ∈ (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
          (1 / ((p₁ : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p₁ : ℝ) / Real.log (z_chen N : ℝ)))) := by
  let η : ℝ := 1 / 10000
  have hη_pos : (0 : ℝ) < η := by norm_num
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * N))
  let z := z_chen N
  let r_root := Taske724d7d203de1af512de02c5_root (2 * N)
  let r_cut := ChenBridge.P_cut_chen N
  have hz_eq_task : z = Taske724d7d203de1af512de02c5_z (2 * N) := (task_z_eq_z_chen N).symm
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz_ge
  have hlogz_pos : 0 < Real.log (z : ℝ) := by
    have h1 : (2 : ℝ) ≤ (z : ℝ) := (h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))).trans hz_ge
    exact Real.log_pos (by linarith)
  have hlogz_ge : Real.log (2 * (N : ℝ)) / 8 ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos h2Npos _) hz_ge
    rwa [Real.log_rpow h2Npos, show (1 / 8 : ℝ) * Real.log (2 * (N : ℝ)) = Real.log (2 * (N : ℝ)) / 8 by ring] at h1
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hrcut_le_root : r_cut ≤ r_root := by
    have h1 : (r_cut : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
      rw [hcast2N]; exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    exact Nat.le_floor (h1.trans h2)
  have hr_root_le : (r_root : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [← hcast2N]; exact Nat.floor_le (by positivity)
  let s₀ : ℝ := ChenBridge.chen_s0
  have hs0_eq : s₀ = 496 / 125 := rfl
  have hsp_approx : ∀ p ∈ (Finset.Icc z r_cut).filter Nat.Prime,
      (1 - η / 100) * (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ)) ≤ ChenBridge.sp_a2 (2 * N) p := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    have hzp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpr := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hpr_le : (p : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
      (Nat.cast_le.mpr (hpr.trans hrcut_le_root)).trans hr_root_le
    have hDp_lo : ((z : ℝ) ^ s₀ / (p : ℝ)) / 2 ≤ (ChenBridge.Dp_a2 (2 * N) p : ℝ) := by
      have hzs0 : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) ≤ (z : ℝ) ^ s₀ := by
        have h1 : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) = ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ s₀ := by
          rw [← Real.rpow_mul h2Npos.le, hs0_eq]; congr 1; norm_num
        rw [h1]; exact Real.rpow_le_rpow (by positivity) hz_ge (by rw [hs0_eq]; norm_num)
      have hq_2 : (2 : ℝ) ≤ (z : ℝ) ^ s₀ / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        have h1 : 2 * (p : ℝ) ≤ (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := by
          calc 2 * (p : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by gcongr
            _ = (2 * (N : ℝ)) ^ (1 / 1000 + 1 / 3 : ℝ) := (Real.rpow_add h2Npos _ _).symm
            _ ≤ (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        exact h1.trans hzs0
      have hfl : (z : ℝ) ^ s₀ / (p : ℝ) - 1 < (ChenBridge.Dp_a2 (2 * N) p : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((z : ℝ) ^ s₀ / (p : ℝ))
        dsimp only [ChenBridge.Dp_a2, s₀]; rw [task_z_eq_z_chen]; linarith
      linarith
    have hlog_Dp : Real.log ((z : ℝ) ^ s₀ / (p : ℝ)) - Real.log 2 ≤ Real.log (ChenBridge.Dp_a2 (2 * N) p : ℝ) := by
      rw [← Real.log_div (div_pos (Real.rpow_pos_of_pos hz_pos _) hp_pos).ne' two_ne_zero]
      exact Real.log_le_log (div_pos (div_pos (Real.rpow_pos_of_pos hz_pos _) hp_pos) two_pos) hDp_lo
    have hlog_eq : Real.log ((z : ℝ) ^ s₀ / (p : ℝ)) = s₀ * Real.log (z : ℝ) - Real.log (p : ℝ) := by
      rw [Real.log_div (Real.rpow_pos_of_pos hz_pos _).ne' hp_pos.ne', Real.log_rpow hz_pos]
    have hrem : Real.log 2 / Real.log (z : ℝ) ≤ (η / 100) * (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ)) := by
      have hdiff_ge : (1 : ℝ) ≤ s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) := by
        have h1 : Real.log (p : ℝ) ≤ Real.log (2 * (N : ℝ)) / 3 := by
          have h := Real.log_le_log hp_pos hpr_le; rw [Real.log_rpow h2Npos] at h; linarith
        have h2 : Real.log (p : ℝ) / Real.log (z : ℝ) ≤ 8 / 3 := by rw [div_le_iff₀ hlogz_pos]; linarith
        rw [hs0_eq]; linarith
      have hl2 : Real.log 2 / Real.log (z : ℝ) ≤ η / 100 := by
        rw [div_le_iff₀ hlogz_pos]
        have h1 : 20000 * Real.log 2 ≤ η * Real.log (2 * (N : ℝ)) := by
          have : 20000 * Real.log 2 / η ≤ Real.log (2 * (N : ℝ)) := by
            have : (0 : ℝ) ≤ 20000 / η := by positivity
            dsimp [η] at this ⊢; linarith
          linarith [(div_le_iff₀ hη_pos).mp this]
        nlinarith [hlogz_ge]
      nlinarith [hdiff_ge, hl2]
    dsimp only [ChenBridge.sp_a2]; rw [task_z_eq_z_chen]
    have hdiv_ge : s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) - Real.log 2 / Real.log (z : ℝ) ≤
        Real.log (ChenBridge.Dp_a2 (2 * N) p : ℝ) / Real.log (z : ℝ) := by
      have : (Real.log ((z : ℝ) ^ s₀ / (p : ℝ)) - Real.log 2) / Real.log (z : ℝ) =
          s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) - Real.log 2 / Real.log (z : ℝ) := by
        rw [hlog_eq]; field_simp [hlogz_pos.ne']
      rw [← this]; exact div_le_div_of_nonneg_right hlog_Dp hlogz_pos.le
    linarith
  have hsum_step2 : (∑ p₁ ∈ (Finset.Icc z r_cut).filter Nat.Prime,
      (1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
        η * (2 * Real.exp Real.eulerMascheroniConstant) / 20)) ≤
      (1 + η / 2) * (2 * Real.exp Real.eulerMascheroniConstant) *
        (∑ p₁ ∈ (Finset.Icc z r_cut).filter Nat.Prime,
          (1 / ((p₁ : ℝ) - 1)) * (1 / (s₀ - Real.log (p₁ : ℝ) / Real.log (z : ℝ)))) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hden_pos : 0 < s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) := by
      have hpr := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have h1 : Real.log (p : ℝ) ≤ Real.log (2 * (N : ℝ)) / 3 := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < p) ((Nat.cast_le.mpr (hpr.trans hrcut_le_root)).trans hr_root_le)
        rw [Real.log_rpow h2Npos] at h; linarith
      have h2 : Real.log (p : ℝ) / Real.log (z : ℝ) ≤ 8 / 3 := by rw [div_le_iff₀ hlogz_pos]; linarith
      rw [hs0_eq]; linarith
    have h_inv_sp : 1 / ChenBridge.sp_a2 (2 * N) p ≤ (1 + η / 50) * (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ))) := by
      have h1 := one_div_le_one_div_of_le (mul_pos (by dsimp [η]; norm_num) hden_pos) (hsp_approx p hp)
      have h2 : 1 / (1 - η / 100) ≤ 1 + η / 50 := by rw [div_le_iff₀ (by dsimp [η]; norm_num)]; dsimp [η]; norm_num
      calc _ ≤ 1 / ((1 - η / 100) * (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ))) := h1
        _ = (1 / (1 - η / 100)) * (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ))) := (one_div_mul_one_div _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h_const : (1 / 4 : ℝ) ≤ 1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ)) := by
      have hs04 : s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) ≤ 4 := by
        have : 0 ≤ Real.log (p : ℝ) / Real.log (z : ℝ) := div_nonneg (Real.log_nonneg (by linarith)) hlogz_pos.le
        rw [hs0_eq]; linarith
      have := one_div_le_one_div_of_le hden_pos hs04; linarith
    have hcoef : 2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p +
        η * (2 * Real.exp Real.eulerMascheroniConstant) / 20 ≤
        (1 + η / 2) * (2 * Real.exp Real.eulerMascheroniConstant) *
          (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ))) := by
      have hexp := (Real.exp_pos Real.eulerMascheroniConstant).le
      have hinv_nn : 0 ≤ 1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ)) := by positivity
      have h_inv_sp' : 1 / ChenBridge.sp_a2 (2 * N) p ≤
          (1 + 1 / 500000 : ℝ) * (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ))) := by
        dsimp [η] at h_inv_sp; linarith
      dsimp [η] at h_inv_sp' h_const ⊢
      have h_mul : 2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p ≤
          (1 + 1 / 500000) * (2 * Real.exp Real.eulerMascheroniConstant) *
            (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ))) := by
        calc 2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p
            = 2 * Real.exp Real.eulerMascheroniConstant * (1 / ChenBridge.sp_a2 (2 * N) p) := by ring
          _ ≤ 2 * Real.exp Real.eulerMascheroniConstant * ((1 + 1 / 500000) * (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ)))) :=
              mul_le_mul_of_nonneg_left h_inv_sp' (by positivity)
          _ = _ := by ring
      nlinarith
    have hpc : 0 ≤ 1 / ((p : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    calc _ ≤ (1 / ((p : ℝ) - 1)) * ((1 + η / 2) * (2 * Real.exp Real.eulerMascheroniConstant) *
            (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ)))) := mul_le_mul_of_nonneg_left hcoef hpc
      _ = _ := by ring
  exact hsum_step2

private lemma chen_A2_full_bd_aux (N : ℕ)
    (ha2b_N : ∀ D : ℝ, ((2 * N : ℕ) : ℝ) ^ (9 / 20 : ℝ) ≤ D → D ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) →
      (∑ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z (2 * N))
          (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime,
          (1 : ℝ) / ((p - 1) * Real.log (D / (p : ℝ)))) ≤
        (1 + (1 / 10000 : ℝ)) * (1 / Real.log D) *
          Real.log (Real.log (Taske724d7d203de1af512de02c5_root (2 * N)) *
            (Real.log D - Real.log (Taske724d7d203de1af512de02c5_z (2 * N))) /
            (Real.log (Taske724d7d203de1af512de02c5_z (2 * N)) *
              (Real.log D - Real.log (Taske724d7d203de1af512de02c5_root (2 * N))))))
    (hN100k : 100000 ≤ N)
    (h2pow : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) :
    (∑ p₁ ∈ (Finset.Icc (z_chen N) (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime,
      (1 / ((p₁ : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p₁ : ℝ) / Real.log (z_chen N : ℝ)))) ≤
      (1 + (1 / 10000 : ℝ)) * ChenBridge.chen_a2 / (2 * Real.exp Real.eulerMascheroniConstant) := by
  let η : ℝ := 1 / 10000
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  let z := z_chen N
  let r_root := Taske724d7d203de1af512de02c5_root (2 * N)
  have hz_eq_task : z = Taske724d7d203de1af512de02c5_z (2 * N) := (task_z_eq_z_chen N).symm
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hz_le : (z : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
    have hfl : (z : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz_ge
  have hz1000 : 1000 ≤ z := by
    have ha : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) ≥ 16 ^ (3 : ℕ) := by gcongr
    have hb : ((2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) ^ (3 : ℕ) = (2 * (N : ℝ)) ^ (3 / 100000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2Npos.le]; congr 1; norm_num
    rw [hb] at ha
    have hc : (2 * (N : ℝ)) ^ (3 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    exact_mod_cast (by linarith : (1000 : ℝ) ≤ (z : ℝ))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz_ge : Real.log (2 * (N : ℝ)) / 8 ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos h2Npos _) hz_ge
    rwa [Real.log_rpow h2Npos, show (1 / 8 : ℝ) * Real.log (2 * (N : ℝ)) = Real.log (2 * (N : ℝ)) / 8 by ring] at h1
  have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hr_root_le : (r_root : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [← hcast2N]; exact Nat.floor_le (by positivity)
  let s₀ : ℝ := ChenBridge.chen_s0
  have hs0_eq : s₀ = 496 / 125 := rfl
  let D_ab : ℝ := (z : ℝ) ^ s₀
  have hD_ab_pos : 0 < D_ab := Real.rpow_pos_of_pos hz_pos _
  have hD_ab_lo : ((2 * N : ℕ) : ℝ) ^ (9 / 20 : ℝ) ≤ D_ab := by
    rw [hcast2N]
    have h1 : (2 * (N : ℝ)) ^ (9 / 20 : ℝ) ≤ (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have h2 : (2 * (N : ℝ)) ^ (496 / 1000 : ℝ) = ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ s₀ := by
      rw [← Real.rpow_mul h2Npos.le, hs0_eq]; congr 1; norm_num
    have h3 : ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ s₀ ≤ D_ab :=
      Real.rpow_le_rpow (by positivity) hz_ge (by rw [hs0_eq]; norm_num)
    exact h1.trans (h2 ▸ h3)
  have hD_ab_hi : D_ab ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hcast2N]
    have h2 : (z : ℝ) ^ s₀ ≤ (2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ s₀ :=
      Real.rpow_le_rpow hz_pos.le hz_le (by rw [hs0_eq]; norm_num)
    have h3 : (2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ s₀ ≤ ((2 * (N : ℝ)) ^ (1 / 1000 + 1 / 8 : ℝ)) ^ s₀ := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by rw [hs0_eq]; norm_num)
      calc (2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 / 1000 + 1 / 8 : ℝ) := (Real.rpow_add h2Npos _ _).symm
    have h4 : ((2 * (N : ℝ)) ^ (1 / 1000 + 1 / 8 : ℝ)) ^ s₀ = (2 * (N : ℝ)) ^ ((1 / 1000 + 1 / 8) * s₀) :=
      (Real.rpow_mul h2Npos.le _ _).symm
    have h5 : (2 * (N : ℝ)) ^ ((1 / 1000 + 1 / 8) * s₀) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by rw [hs0_eq]; norm_num)
    exact h2.trans (h3.trans (h4 ▸ h5))
  have hS_full := ha2b_N D_ab hD_ab_lo hD_ab_hi
  have hfull_bd : (∑ p₁ ∈ (Finset.Icc z r_root).filter Nat.Prime,
      (1 / ((p₁ : ℝ) - 1)) * (1 / (s₀ - Real.log (p₁ : ℝ) / Real.log (z : ℝ)))) ≤
      (1 + η) * ChenBridge.chen_a2 / (2 * Real.exp Real.eulerMascheroniConstant) := by
    have hDlog : Real.log D_ab = s₀ * Real.log (z : ℝ) := Real.log_rpow hz_pos s₀
    have hrew : (∑ p ∈ (Finset.Icc z r_root).filter Nat.Prime,
        (1 / ((p : ℝ) - 1)) * (1 / (s₀ - Real.log (p : ℝ) / Real.log (z : ℝ)))) =
        Real.log (z : ℝ) * (∑ p ∈ (Finset.Icc z r_root).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * Real.log (D_ab / (p : ℝ)))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp => ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have hzp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpr := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hp1n : (p : ℝ) - 1 ≠ 0 := by
        have h1000p : (1000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hz1000.trans hzp
        exact ne_of_gt (by linarith [h1000p])
      have hDp_log : s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) = Real.log (D_ab / (p : ℝ)) / Real.log (z : ℝ) := by
        rw [Real.log_div hD_ab_pos.ne' hp_pos.ne', hDlog]; field_simp [hlogz_pos.ne']
      have hlogDp_ne : Real.log (D_ab / (p : ℝ)) ≠ 0 := by
        have h1 : 0 < s₀ - Real.log (p : ℝ) / Real.log (z : ℝ) := by
          have h2 := Real.log_le_log hp_pos ((Nat.cast_le.mpr hpr).trans hr_root_le)
          rw [Real.log_rpow h2Npos] at h2
          have h3 : Real.log (p : ℝ) / Real.log (z : ℝ) ≤ 8 / 3 := by rw [div_le_iff₀ hlogz_pos]; linarith
          rw [hs0_eq]; linarith
        rw [hDp_log] at h1; intro hz0; rw [hz0, zero_div] at h1; linarith
      rw [hDp_log]; field_simp [hp1n, hlogDp_ne, hlogz_pos.ne']
    have hr_pos : (0 : ℝ) < (r_root : ℝ) := by
      have hfl : ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) < (r_root : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hcast2N] at hfl
      have : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
        (by norm_num : (4 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      linarith
    have hlogr_pos : 0 < Real.log (r_root : ℝ) := by
      have hfl : ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) < (r_root : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hcast2N] at hfl
      have : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
        (by norm_num : (4 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      exact Real.log_pos (by linarith)
    have hRdiv : Real.log (r_root : ℝ) / Real.log (z : ℝ) ≤ 8 / 3 := by
      have h1 : Real.log (r_root : ℝ) ≤ Real.log (2 * (N : ℝ)) / 3 := by
        have h := Real.log_le_log hr_pos hr_root_le; rw [Real.log_rpow h2Npos] at h; linarith
      rw [div_le_iff₀ hlogz_pos]; linarith
    have hratio : Real.log (r_root : ℝ) * (Real.log D_ab - Real.log (z : ℝ)) /
        (Real.log (z : ℝ) * (Real.log D_ab - Real.log (r_root : ℝ))) =
        (Real.log (r_root : ℝ) / Real.log (z : ℝ) * (s₀ - 1)) /
          (s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ)) := by
      have hsR : s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ) ≠ 0 := by rw [hs0_eq]; linarith
      have hsR2 : Real.log D_ab - Real.log (r_root : ℝ) ≠ 0 := by
        rw [hDlog]
        have : s₀ * Real.log (z : ℝ) - Real.log (r_root : ℝ) =
            (s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ)) * Real.log (z : ℝ) := by field_simp [hlogz_pos.ne']
        rw [this]; exact mul_ne_zero hsR hlogz_pos.ne'
      rw [hDlog]; field_simp [hlogz_pos.ne', hsR, hsR2]
    have hmono : (Real.log (r_root : ℝ) / Real.log (z : ℝ) * (s₀ - 1)) /
        (s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ)) ≤
        (8 / 3 : ℝ) * (s₀ - 1) / (s₀ - 8 / 3) := by
      have h1 : 0 < s₀ - 1 := by rw [hs0_eq]; norm_num
      have h2 : 0 < s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ) := by rw [hs0_eq]; linarith
      have h3 : 0 < s₀ - 8 / 3 := by rw [hs0_eq]; norm_num
      rw [div_le_div_iff₀ h2 h3]
      have key : Real.log (r_root : ℝ) / Real.log (z : ℝ) * (s₀ - 1) * (s₀ - 8 / 3) -
          (8 / 3 : ℝ) * (s₀ - 1) * (s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ)) =
          (s₀ - 1) * s₀ * (Real.log (r_root : ℝ) / Real.log (z : ℝ) - 8 / 3) := by ring
      have : (s₀ - 1) * s₀ * (Real.log (r_root : ℝ) / Real.log (z : ℝ) - 8 / 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1.le (by rw [hs0_eq]; norm_num)) (by linarith)
      linarith
    have hq : Real.log (z : ℝ) / Real.log D_ab = 1 / s₀ := by rw [hDlog]; field_simp [hlogz_pos.ne']
    have hlogm : Real.log ((Real.log (r_root : ℝ) / Real.log (z : ℝ) * (s₀ - 1)) /
        (s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ))) ≤
        Real.log ((8 / 3 : ℝ) * (s₀ - 1) / (s₀ - 8 / 3)) := by
      refine Real.log_le_log ?_ hmono
      have h1 : 0 < s₀ - 1 := by rw [hs0_eq]; norm_num
      have h2 : 0 < s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ) := by rw [hs0_eq]; linarith
      exact div_pos (mul_pos (div_pos hlogr_pos hlogz_pos) h1) h2
    have hS_full' : (∑ p ∈ (Finset.Icc z r_root).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * Real.log (D_ab / (p : ℝ)))) ≤
        (1 + η) * (1 / Real.log D_ab) *
          Real.log (Real.log (r_root : ℝ) * (Real.log D_ab - Real.log (z : ℝ)) /
            (Real.log (z : ℝ) * (Real.log D_ab - Real.log (r_root : ℝ)))) := by
      rw [hz_eq_task]; exact hS_full
    rw [hrew]
    calc _ ≤ Real.log (z : ℝ) * ((1 + η) * (1 / Real.log D_ab) *
            Real.log (Real.log (r_root : ℝ) * (Real.log D_ab - Real.log (z : ℝ)) /
              (Real.log (z : ℝ) * (Real.log D_ab - Real.log (r_root : ℝ))))) :=
          mul_le_mul_of_nonneg_left hS_full' hlogz_pos.le
      _ = (1 + η) * (Real.log (z : ℝ) / Real.log D_ab) *
            Real.log (Real.log (r_root : ℝ) * (Real.log D_ab - Real.log (z : ℝ)) /
              (Real.log (z : ℝ) * (Real.log D_ab - Real.log (r_root : ℝ)))) := by ring
      _ = (1 + η) * (1 / s₀) *
            Real.log ((Real.log (r_root : ℝ) / Real.log (z : ℝ) * (s₀ - 1)) /
              (s₀ - Real.log (r_root : ℝ) / Real.log (z : ℝ))) := by rw [hq, hratio]
      _ ≤ (1 + η) * (1 / s₀) * Real.log ((8 / 3 : ℝ) * (s₀ - 1) / (s₀ - 8 / 3)) :=
          mul_le_mul_of_nonneg_left hlogm (by positivity)
      _ = (1 + η) * ChenBridge.chen_a2 / (2 * Real.exp Real.eulerMascheroniConstant) := by
          unfold ChenBridge.chen_a2; dsimp [s₀]; unfold ChenBridge.chen_s0; field_simp [Real.exp_ne_zero _]
  exact hfull_bd

private lemma chen_A2_comb_final_aux :
    (1 + (1 / 10000 : ℝ) / 2) * (2 * Real.exp Real.eulerMascheroniConstant) *
      ((1 + (1 / 10000 : ℝ)) * ChenBridge.chen_a2 / (2 * Real.exp Real.eulerMascheroniConstant) - 1459 / 1000000) ≤
      ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ) := by
  let η : ℝ := 1 / 10000
  have ha2_le : ChenBridge.chen_a2 ≤ 2 * Real.exp Real.eulerMascheroniConstant * (1 / 2 : ℝ) := by
    unfold ChenBridge.chen_a2 ChenBridge.chen_s0
    have hlog_le : Real.log ((8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3)) ≤ 185 / 100 := by
      have hval : (8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3) = 2 ^ 3 / (488 / 371) := by norm_num
      rw [hval, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      have hlow_l : 1 - (488 / 371 : ℝ)⁻¹ ≤ Real.log (488 / 371 : ℝ) :=
        Real.one_sub_inv_le_log_of_pos (by norm_num)
      linarith [Real.log_two_lt_d9, hlow_l]
    have hdiv_le : Real.log ((8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3)) / (496 / 125 : ℝ) ≤ 1 / 2 := by
      linarith
    have hexp : 0 ≤ Real.exp Real.eulerMascheroniConstant := (Real.exp_pos _).le
    calc 2 * Real.exp Real.eulerMascheroniConstant *
          Real.log ((8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3)) / (496 / 125 : ℝ)
        = (2 * Real.exp Real.eulerMascheroniConstant) *
            (Real.log ((8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3)) / (496 / 125 : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have ha2_nn : 0 ≤ ChenBridge.chen_a2 := by
    unfold ChenBridge.chen_a2 ChenBridge.chen_s0
    have : 0 < Real.log ((8 / 3 : ℝ) * (496 / 125 - 1) / (496 / 125 - 8 / 3)) := Real.log_pos (by norm_num)
    positivity
  have heq : (1 + η / 2) * (2 * Real.exp Real.eulerMascheroniConstant) *
        ((1 + η) * ChenBridge.chen_a2 / (2 * Real.exp Real.eulerMascheroniConstant) - 1459 / 1000000) =
      (1 + η / 2) * (1 + η) * ChenBridge.chen_a2 -
        (1 + η / 2) * (2 * Real.exp Real.eulerMascheroniConstant) * (1459 / 1000000) := by
    field_simp [Real.exp_ne_zero _]
  rw [heq]
  have hexp_nn : 0 ≤ Real.exp Real.eulerMascheroniConstant := (Real.exp_pos _).le
  dsimp [η] at ha2_le ⊢
  have hdiff_a2 : ((1 + (1 / 10000 : ℝ) / 2) * (1 + 1 / 10000) - 1) * ChenBridge.chen_a2 ≤
      2 * Real.exp Real.eulerMascheroniConstant * (1 / 10000 : ℝ) := by
    have h1 : ((1 + (1 / 10000 : ℝ) / 2) * (1 + 1 / 10000) - 1 : ℝ) ≤ 2 / 10000 := by norm_num
    nlinarith
  have hrem_e : 2 * Real.exp Real.eulerMascheroniConstant * (1459 / 1000000 : ℝ) -
      2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ) =
      2 * Real.exp Real.eulerMascheroniConstant * (109 / 1000000 : ℝ) := by ring
  nlinarith

private lemma chen_A2_cut_sum_aux (N D₀ : ℕ) (K : ℝ) (hK_nn : 0 ≤ K)
    (hK : ∀ lo hi : ℕ, (hlo : 5 ≤ lo) →
      HasDimensionOneLocalProductBound (ChenBridge.totientSieve lo hi hlo) K)
    (hgen : ∀ (D : ℕ), D₀ ≤ D →
      ∀ (S : BoundingSieve) (_hK : HasDimensionOneLocalProductBound S K) (s : ℝ),
      (3 / 2 : ℝ) ≤ s → s ≤ 3 →
      ∀ {z : ℕ}, (2 : ℝ) ≤ (z : ℝ) →
      (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
      (Nat.ceil ((D : ℝ) ^ (1 / s)) : ℕ) = z →
      @BoundingSieve.mainSum S (upperRosserWeight S.prodPrimes D) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / s +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100) *
          suzukiVProduct S (z : ℝ))
    (hN100k : 100000 ≤ N)
    (hY5 : 5 ≤ Y_mid N) (hYz : Y_mid N ≤ z_chen N)
    (h2pow : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hpow_N : max (D₀ : ℝ) 1000 ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (hlog2N_ge : 20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) + 10000 * K / (1 / 10000 : ℝ) +
      1000 ≤ Real.log (2 * (N : ℝ))) :
    R_A2_cut N ≤
      (∑ p₁ ∈ (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20)) *
        sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) := by
  have hblk_p1 := chen_A2_blk_p1_bound N D₀ K hK_nn hK hgen hN100k hY5 hYz h2pow h16 hpow_N hlog2N_ge
  have hpart := A2_P1_set_partition N (by omega)
  have hsum_blk_le : R_A2_cut N ≤
      ∑ j ∈ Finset.range (A2_J N), ∑ p₁ ∈ A2_P1_set N j,
        ((1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20)) *
          sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p₁ hp₁ => hblk_p1 j (Finset.mem_range.mp hj) p₁ hp₁
  have hbi_eq : ∑ j ∈ Finset.range (A2_J N), ∑ p₁ ∈ A2_P1_set N j,
        (1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20) =
      ∑ p₁ ∈ (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20) := by
    rw [← Finset.sum_biUnion hpart.2, hpart.1, chen10_z_eq_z_chen]
  have hfactor : (∑ j ∈ Finset.range (A2_J N), ∑ p₁ ∈ A2_P1_set N j,
        ((1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20)) *
          sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _))) =
      (∑ j ∈ Finset.range (A2_J N), ∑ p₁ ∈ A2_P1_set N j,
        (1 / ((p₁ : ℝ) - 1)) * (2 * Real.exp Real.eulerMascheroniConstant / ChenBridge.sp_a2 (2 * N) p₁ +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 20)) *
        sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  calc R_A2_cut N ≤ _ := hsum_blk_le
    _ = _ := hfactor
    _ = _ := by rw [hbi_eq]

private lemma chen_A2_S_cut_aux (N : ℕ) (CM : ℝ)
    (hCM_pos : 0 < CM)
    (hCM : ∀ n : ℕ, 2 ≤ n →
      |∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, 1 / (p : ℝ) -
        (Real.log (Real.log (n : ℝ)) + GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant)| ≤ CM / Real.log (n : ℝ))
    (ha2b_N : ∀ D : ℝ,
      ((2 * N : ℕ) : ℝ) ^ (9 / 20 : ℝ) ≤ D → D ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) →
      (∑ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z (2 * N))
          (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime,
          (1 : ℝ) / ((p - 1) * Real.log (D / (p : ℝ)))) ≤
        (1 + (1 / 10000 : ℝ)) * (1 / Real.log D) *
          Real.log (Real.log (Taske724d7d203de1af512de02c5_root (2 * N)) *
            (Real.log D - Real.log (Taske724d7d203de1af512de02c5_z (2 * N))) /
            (Real.log (Taske724d7d203de1af512de02c5_z (2 * N)) *
              (Real.log D - Real.log (Taske724d7d203de1af512de02c5_root (2 * N))))))
    (h2pow : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ))
    (h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hN100k : 100000 ≤ N)
    (hlog2N_ge : 20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) + 1000000 * CM + 1000 ≤ Real.log (2 * (N : ℝ))) :
    (∑ p₁ ∈ (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
      (1 / ((p₁ : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p₁ : ℝ) / Real.log (z_chen N : ℝ)))) ≤
      (1 + (1 / 10000 : ℝ)) * ChenBridge.chen_a2 / (2 * Real.exp Real.eulerMascheroniConstant) - 1459 / 1000000 := by
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hz_le_rcut : z_chen N ≤ ChenBridge.P_cut_chen N := by
    have h3 : (3 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 - 1 / 8 : ℝ) :=
      (by norm_num : (3 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 100000 : ℝ) ≤ 33268 / 100000 - 1 / 8)))
    have hz_le : (z_chen N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      have hfl : (z_chen N : ℝ) < (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith [hfl, hr1]
    have hb : 3 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
      calc 3 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (33268 / 100000 - 1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by rw [← Real.rpow_add h2Npos]; congr 1; ring
    have h1 : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith [hz_le, hr1, hb]
    dsimp only [ChenBridge.P_cut_chen]
    exact Nat.le_floor h1
  have hrcut_le_root : ChenBridge.P_cut_chen N ≤ Taske724d7d203de1af512de02c5_root (2 * N) := by
    have hcast2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    have hrc_le : (ChenBridge.P_cut_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
      dsimp only [ChenBridge.P_cut_chen]; exact Nat.floor_le (by positivity)
    have hgap : (2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
      have h2g : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 - 33268 / 100000 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 16).trans (h16.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      calc (2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 3 - 33268 / 100000 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add h2Npos]; congr 1; ring
    have hroot_gt : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) < (Taske724d7d203de1af512de02c5_root (2 * N) : ℝ) + 1 := by
      rw [← hcast2N]; dsimp only [Taske724d7d203de1af512de02c5_root]
      exact Nat.lt_floor_add_one (((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ))
    have hpow2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
      h2pow.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    exact_mod_cast (by linarith : (ChenBridge.P_cut_chen N : ℝ) ≤ (Taske724d7d203de1af512de02c5_root (2 * N) : ℝ))
  have hpart_split : (Finset.Icc (z_chen N) (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime =
      (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime ∪
      (Finset.Ioc (ChenBridge.P_cut_chen N) (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime := by
    rw [← Finset.filter_union]; congr 1
    ext p; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    have := hz_le_rcut; have := hrcut_le_root; omega
  have hdisj : Disjoint ((Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime)
      ((Finset.Ioc (ChenBridge.P_cut_chen N) (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hfull_bd := chen_A2_full_bd_aux N ha2b_N hN100k h2pow h16
  have htail_lb := chen_A2_tail_mertens_lb N CM hCM_pos hCM h2pow h16 hN100k (by linarith [hlog2N_ge])
  have hsplit_sum : (∑ p₁ ∈ (Finset.Icc (z_chen N) (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p₁ : ℝ) / Real.log (z_chen N : ℝ)))) =
      (∑ p₁ ∈ (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p₁ : ℝ) / Real.log (z_chen N : ℝ)))) +
      (∑ p₁ ∈ (Finset.Ioc (ChenBridge.P_cut_chen N) (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p₁ : ℝ) / Real.log (z_chen N : ℝ)))) := by
    rw [hpart_split, Finset.sum_union hdisj]
  linarith [hfull_bd, htail_lb, hsplit_sum]

private lemma chen_A2_cut_step2_ev_aux :
    ∀ᶠ N : ℕ in atTop,
      R_A2_cut N ≤
        ((1 + (1 / 10000 : ℝ) / 2) * (2 * Real.exp Real.eulerMascheroniConstant) *
          (∑ p₁ ∈ (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
            (1 / ((p₁ : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p₁ : ℝ) / Real.log (z_chen N : ℝ))))) *
          sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) := by
  obtain ⟨K, hK2, hK⟩ := totientSieve_hasDimOne_local
  have hε_pos : 0 < (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100 := by positivity
  obtain ⟨D₀, hgen⟩ := Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Upper.upper_general hK2 hε_pos
  have hgen' : ∀ (D : ℕ), D₀ ≤ D → ∀ (S : BoundingSieve), HasDimensionOneLocalProductBound S K →
      ∀ (s : ℝ), 3 / 2 ≤ s → s ≤ 3 → ∀ {z : ℕ}, (2 : ℝ) ≤ (z : ℝ) →
      (∀ p ∈ S.prodPrimes.primeFactors, p < z) → Nat.ceil ((D : ℝ) ^ (1 / s)) = z →
      @BoundingSieve.mainSum S (upperRosserWeight S.prodPrimes D) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / s +
          (1 / 10000 : ℝ) * (2 * Real.exp Real.eulerMascheroniConstant) / 100) *
          suzukiVProduct S (z : ℝ) := fun D hD S hSK s hs1 hs2 {z} hz hpf hzeq => by
    subst hzeq; exact hgen D hD S hSK s hs1 hs2 (by exact_mod_cast hz) hpf
  have hK_nn : 0 ≤ K := by linarith [hK2]
  have hlog20 := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) + 10000 * K / (1 / 10000 : ℝ) + 1000))
  have hrpow_x := rpow_ev_ge_2c (max (D₀ : ℝ) 1000) (by norm_num : (0 : ℝ) < 1 / 1000)
  filter_upwards [hlog20, hrpow_x, Y_mid_ge_five_and_le_z,
      rpow_ev_ge_2c (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000),
      rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 100000),
      eventually_ge_atTop 100000] with N hlog_N hpow_N ⟨hY5, hYz, _⟩ h2pow h16 hN100k
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2N_ge : 20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) + 10000 * K / (1 / 10000 : ℝ) + 1000 ≤ Real.log (2 * (N : ℝ)) :=
    hlog_N.trans (Real.log_le_log hNpos (by linarith [hNpos]))
  have hcut_sum := chen_A2_cut_sum_aux N D₀ K hK_nn hK hgen' hN100k hY5 (Nat.le_of_succ_le hYz) h2pow h16 hpow_N hlog2N_ge
  have hsum_step2 := chen_A2_step2_aux N hN100k h2pow h16 (by
    have : 0 ≤ 10000 * K / (1 / 10000 : ℝ) + 1000 := by positivity
    linarith [hlog2N_ge, this])
  have hVnn := (sieveProductPrimeFactors_totient_pos_local (lo := max 5 (Y_mid N)) (hi := z_chen N) (le_max_left _ _)).le
  exact hcut_sum.trans (mul_le_mul_of_nonneg_right hsum_step2 hVnn)

private lemma chen_A2_ha2b_ev_aux :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℝ,
      ((2 * N : ℕ) : ℝ) ^ (9 / 20 : ℝ) ≤ D → D ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) →
      (∑ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.z (2 * N))
          (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.root (2 * N))).filter Nat.Prime,
          (1 : ℝ) / ((p - 1) * Real.log (D / (p : ℝ)))) ≤
        (1 + (1 / 10000 : ℝ)) * (1 / Real.log D) *
          Real.log (Real.log (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.root (2 * N)) *
            (Real.log D - Real.log (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.z (2 * N))) /
            (Real.log (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.z (2 * N)) *
              (Real.log D - Real.log (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.root (2 * N))))) :=
  by
  have ha2b := Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.a2b (1 / 10000 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at ha2b ⊢
  rcases ha2b with ⟨X₀, hX₀⟩
  exact ⟨X₀, fun N hN => hX₀ (2 * N) (by omega)⟩

private lemma chen_A2_S_cut_ev_aux :
    ∀ᶠ N : ℕ in atTop,
      (∑ p₁ ∈ (Finset.Icc (z_chen N) (ChenBridge.P_cut_chen N)).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) * (1 / (ChenBridge.chen_s0 - Real.log (p₁ : ℝ) / Real.log (z_chen N : ℝ)))) ≤
        (1 + (1 / 10000 : ℝ)) * ChenBridge.chen_a2 / (2 * Real.exp Real.eulerMascheroniConstant) - 1459 / 1000000 := by
  obtain ⟨CM, hCM_pos, hCM⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  have hlog20 := ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) + 1000000 * CM + 1000))
  filter_upwards [chen_A2_ha2b_ev_aux, hlog20,
      rpow_ev_ge_2c (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000),
      rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 100000),
      eventually_ge_atTop 100000] with N ha2b_N hlog_N h2pow h16 hN100k
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2N_ge : 20000 * (Real.log 2 + 1) / (1 / 10000 : ℝ) + 1000000 * CM + 1000 ≤ Real.log (2 * (N : ℝ)) :=
    hlog_N.trans (Real.log_le_log hNpos (by linarith [hNpos]))
  have ha2b_N' : ∀ D : ℝ,
      ((2 * N : ℕ) : ℝ) ^ (9 / 20 : ℝ) ≤ D → D ≤ ((2 * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) →
      (∑ p ∈ (Finset.Icc (Taske724d7d203de1af512de02c5_z (2 * N))
          (Taske724d7d203de1af512de02c5_root (2 * N))).filter Nat.Prime,
          (1 : ℝ) / ((p - 1) * Real.log (D / (p : ℝ)))) ≤
        (1 + (1 / 10000 : ℝ)) * (1 / Real.log D) *
          Real.log (Real.log (Taske724d7d203de1af512de02c5_root (2 * N)) *
            (Real.log D - Real.log (Taske724d7d203de1af512de02c5_z (2 * N))) /
            (Real.log (Taske724d7d203de1af512de02c5_z (2 * N)) *
              (Real.log D - Real.log (Taske724d7d203de1af512de02c5_root (2 * N))))) := by
    have hz_eq : Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.z (2 * N) =
        Taske724d7d203de1af512de02c5_z (2 * N) := rfl
    have hroot_eq : Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2B.root (2 * N) =
        Taske724d7d203de1af512de02c5_root (2 * N) := rfl
    intro D h1 h2
    have h := ha2b_N D h1 h2
    rwa [hz_eq, hroot_eq] at h
  exact chen_A2_S_cut_aux N CM hCM_pos hCM ha2b_N' h2pow h16 hN100k hlog2N_ge

lemma chen_A2_cut_upper :
    ∀ᶠ N : ℕ in atTop,
      R_A2_cut N ≤
        (ChenBridge.chen_a2 - 2 * Real.exp Real.eulerMascheroniConstant * (135 / 100000 : ℝ)) *
          sieveProductPrimeFactors (ChenBridge.totientSieve (max 5 (Y_mid N)) (z_chen N) (le_max_left _ _)) := by
  filter_upwards [chen_A2_cut_step2_ev_aux, chen_A2_S_cut_ev_aux] with N hs1 hS_cut
  have hVnn := (sieveProductPrimeFactors_totient_pos_local (lo := max 5 (Y_mid N)) (hi := z_chen N) (le_max_left _ _)).le
  have hc1 : (0 : ℝ) ≤ (1 + (1 / 10000 : ℝ) / 2) * (2 * Real.exp Real.eulerMascheroniConstant) := by positivity
  exact hs1.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hS_cut hc1).trans chen_A2_comb_final_aux) hVnn)

end Stage2CA2Bounds

/-! ## Stage 2C Part 3: `tailSplit_sieved` and `M₃_sieved` Fourier Bounds -/

section Stage2CTailM3Defs

noncomputable def R_M3_main (N : ℕ) : ℝ :=
  @BoundingSieve.mainSum (ChenBridge.totientSieve (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _))
    (upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N))

noncomputable def R_M3_adm_set (N : ℕ) : Finset (Finset ℕ) :=
  (((Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime).powerset).filter fun s =>
    let ps := s.sort (fun x1 x2 => x1 ≥ x2)
    s.prod id < D_M3' N ∧
      ∀ i < ps.length, (!i.bodd) = true →
        (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < D_M3' N

noncomputable def R_M3_sum (N q : ℕ) : ℝ :=
  ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
    if d ∣ q then upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d else 0

noncomputable def tail_m_set (N : ℕ) : Finset ℕ :=
  (Finset.Ioc (ChenBridge.P_cut_chen N) (ChenBridge.chen10_root (2 * N))).filter Nat.Prime

noncomputable def tail_p2_set (N : ℕ) : Finset ℕ :=
  (Finset.Ico (z_chen N) (Nat.sqrt (2 * N + 2) + 1)).filter Nat.Prime

noncomputable def w_tail_sm (N c p : ℕ) : ℝ :=
  ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
    if p₂ < (p + 2) / (sOf c * (m * p₂)) then
      1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
    else 0

noncomputable def M3_p3_lo (N k : ℕ) : ℕ :=
  max (ChenBridge.chen10_root (2 * N)) (ChenBridge.chen10_e3_V (ChenBridge.chen10_root (2 * N)) k)

noncomputable def w_M3_sm (N c p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
    ∑ m ∈ Finset.Ioc 0 (2 * N),
      if ChenBridge.chen10_e3_a (2 * N) k m = 1 ∧ M3_p3_lo N k < (p + 2) / (sOf c * m) then
        1 / ((m : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ)))
      else 0

noncomputable def Surr_tail (N c p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] then
    Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N * w_tail_sm N c p *
      B_U N p * (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2))
  else 0

noncomputable def Surr_M3 (N c p : ℕ) : ℝ :=
  if p ∈ hiI N ∧ p ≡ c [MOD 18] then
    Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N * w_M3_sm N c p *
      B_U N p * (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2))
  else 0

lemma R_M3_sum_eq_powerset (N q : ℕ) (hD1 : 1 < D_M3' N) (hq : 0 < q) :
    R_M3_sum N q =
      ∑ s ∈ R_M3_adm_set N,
        if s.prod id ∣ q then (if Even s.card then (1 : ℝ) else -1) else 0 := by
  classical
  let P₁ := max 5 (Y_mid N)
  let y := w_M3' N
  let D := D_M3' N
  let P_prime := (Finset.Ico P₁ y).filter Nat.Prime
  let P := ChenBridge.prodPrimesIco P₁ y
  have hP0 : P ≠ 0 := prodPrimesIco_ne_zero P₁ y
  have hP_prime : ∀ p ∈ P_prime, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have himg : P.divisors = P_prime.powerset.image (fun s => s.prod id) :=
    divisors_prodPrimesIco_eq_image P₁ y
  have hinj : Set.InjOn (fun s : Finset ℕ => s.prod id) (P_prime.powerset : Set (Finset ℕ)) :=
    powerset_prod_injOn P_prime hP_prime
  unfold R_M3_sum
  change ∑ d ∈ P.divisors, (if d ∣ q then upperRosserWeight P D d else 0) = _
  rw [himg, Finset.sum_image (fun s₁ hs₁ s₂ hs₂ he => hinj hs₁ hs₂ he)]
  rw [R_M3_adm_set, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_sub : s ⊆ P_prime := Finset.mem_powerset.mp hs
  have hs_prod_pos : 0 < s.prod id :=
    Finset.prod_pos fun p hp => (hP_prime p (hs_sub hp)).pos
  have hs_prod_dvd : s.prod id ∣ P := by
    have hmem : s.prod id ∈ P.divisors := himg ▸ Finset.mem_image_of_mem _ hs
    exact (Nat.mem_divisors.mp hmem).1
  have hs_mem : s.prod id ∈ P.divisors := Nat.mem_divisors.mpr ⟨hs_prod_dvd, hP0⟩
  have hsq : Squarefree (s.prod id) := squarefree_prod_primes s (fun p hp => hP_prime p (hs_sub hp))
  have hpf_set : (s.prod id).primeFactors = s := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hs_prod_pos.ne']
    constructor
    · rintro ⟨hp_pr, hpd⟩
      rcases hdvd_finset_prod_prime hp_pr hpd with ⟨r, hr, hpr⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hP_prime r (hs_sub hr))).mp hpr]
    · intro hps
      exact ⟨hP_prime p (hs_sub hps), Finset.dvd_prod_of_mem id hps⟩
  have hadm : (s.prod id < D ∧ UpperRosserAdmissible D (s.prod id)) ↔
      (s.prod id < D ∧
        ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
          ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
            (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < D) := by
    let ps := s.sort (fun x1 x2 => x1 ≥ x2)
    have hnd_ps : ps.Nodup := s.sort_nodup _
    have hpw_ge : List.Pairwise (fun x1 x2 => x1 ≥ x2) ps := s.pairwise_sort (fun x1 x2 => x1 ≥ x2)
    have hgt : ∀ {a b : ℕ} (hab : a < b) (hb : b < ps.length),
        ps[b]'hb < ps[a]'(hab.trans hb) := by
      intro a b hab hb
      have ha : a < ps.length := hab.trans hb
      have hge := List.pairwise_iff_getElem.mp hpw_ge a b ha hb hab
      have hne : ps[a] ≠ ps[b] := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd_ps).mp h
        omega
      omega
    have h_filt : ∀ i (hi : i < ps.length),
        s.filter (fun q => ps[i] ≤ q) = (ps.take (i + 1)).toFinset := by
      intro i hi
      ext r
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hrs, hle⟩
        have hrps : r ∈ ps := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mpr hrs
        obtain ⟨k, hk, hrk⟩ := List.getElem_of_mem hrps
        have hki : k ≤ i := by
          by_contra hlt
          have := hgt (by omega : i < k) hk
          rw [hrk] at this
          omega
        exact List.mem_take_iff_getElem.mpr ⟨k, by omega, hrk⟩
      · intro hrt
        obtain ⟨k, hk, hrk⟩ := List.mem_take_iff_getElem.mp hrt
        have hk_len : k < ps.length := (Nat.lt_min.mp hk).2
        have hrs : r ∈ s := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mp (hrk ▸ List.getElem_mem hk_len)
        have hle : ps[i] ≤ r := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.lt_min.mp hk).1) with hki | rfl
          · exact le_of_lt (hrk ▸ hgt hki hi)
          · exact le_of_eq hrk
        exact ⟨hrs, hle⟩
    have h_card : ∀ i (hi : i < ps.length), (s.filter (fun q => ps[i] ≤ q)).card = i + 1 := fun i hi => by
      have hnd_t : (ps.take (i + 1)).Nodup := hnd_ps.sublist (List.take_sublist _ _)
      rw [h_filt i hi, List.toFinset_card_of_nodup hnd_t, List.length_take_of_le (by omega)]
    have h_prod : ∀ i (hi : i < ps.length), (s.filter (fun q => ps[i] ≤ q)).prod id = (ps.take (i + 1)).prod :=
      fun i hi => by
        have hnd_t : (ps.take (i + 1)).Nodup := hnd_ps.sublist (List.take_sublist _ _)
        rw [h_filt i hi, List.prod_toFinset id hnd_t, List.map_id]
    have h_bodd : ∀ i : ℕ, (!i.bodd) = true ↔ ¬Even (i + 1) := fun i => by
      rw [Nat.even_add_one, not_not]
      constructor
      · intro h
        have hf : i.bodd = false := by simpa using h
        by_contra ho
        have := (bodd_true_iff_not_even i).mpr ho
        simp_all
      · intro h
        have hf : i.bodd = false := by
          by_contra ht
          have htrue : i.bodd = true := by cases hb : i.bodd <;> simp_all
          exact (bodd_true_iff_not_even i).mp htrue h
        simp [hf]
    rw [UpperRosserAdmissible, hpf_set, UpperRosserAdmissibleSet]
    refine and_congr_right fun _ => ⟨fun h i hi hb => ?_, fun h p hp hodd => ?_⟩
    · have hmem : ps[i] ∈ s := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mp (List.getElem_mem hi)
      have hodd : ¬Even (s.filter (fun q => ps[i] ≤ q)).card := by
        rw [h_card i hi]; exact (h_bodd i).mp hb
      have hres := h ps[i] hmem hodd
      rw [h_prod i hi] at hres
      have hget : ps.getD i 0 = ps[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      simpa only [ps, hget] using hres
    · have hp_ps : p ∈ ps := (Finset.mem_sort (r := fun x1 x2 => x1 ≥ x2)).mpr hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_ps
      have hb : (!i.bodd) = true := (h_bodd i).mpr (by rwa [← h_card i hi])
      have hres := h i hi hb
      have hget : ps.getD i 0 = ps[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [h_prod i hi]
      simpa only [ps, hget] using hres
  rw [upperRosserWeight]
  by_cases hcond : s.prod id < D ∧
      ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
        ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
          (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < D
  · have hcond_adm := hadm.mpr hcond
    have hpos_cond : s.prod id ∈ P.divisors ∧ s.prod id < D ∧ UpperRosserAdmissible D (s.prod id) :=
      ⟨hs_mem, hcond_adm.1, hcond_adm.2⟩
    by_cases hdq : s.prod id ∣ q
    · rw [if_pos hdq, if_pos hpos_cond, if_pos hcond, hpf_set, if_pos hdq]
    · rw [if_neg hdq, if_pos hcond, if_neg hdq]
  · have hneg_cond : ¬ (s.prod id ∈ P.divisors ∧ s.prod id < D ∧ UpperRosserAdmissible D (s.prod id)) := by
      intro ⟨_, hlt, ha⟩; exact hcond (hadm.mp ⟨hlt, ha⟩)
    by_cases hdq : s.prod id ∣ q
    · rw [if_pos hdq, if_neg hneg_cond, if_neg hcond]
    · rw [if_neg hdq, if_neg hcond]

lemma Y_mid_le_wM3_ev :
    ∀ᶠ N : ℕ in atTop, max 5 (Y_mid N) ≤ w_M3' N := by
  filter_upwards [Y_mid_ge_five_and_le_z, rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10),
      eventually_ge_atTop 100] with N ⟨hY5, hYz, _⟩ h4 hN100
  rw [max_eq_right hY5]
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hz_ub : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity) |>.le
  have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
    have h4_8 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := h4.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
    have hmul : 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
      gcongr; linarith
    have hadd : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) = (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    linarith
  have hD_lb : (2 * (N : ℝ)) ^ (3 / 8 : ℝ) ≤ (D_M3' N : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))
    have hfl : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) - 1 < (D_M3' N : ℝ) := by
      dsimp only [D_M3']
      linarith only [hlt]
    have hgap : (2 * (N : ℝ)) ^ (3 / 8 : ℝ) + 1 ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
      have hm : 2 * (2 * (N : ℝ)) ^ (3 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (3 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith only [h4]) (by positivity)
      have ha : (2 * (N : ℝ)) ^ (3 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have h13 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (3 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    linarith
  have hw_lb : (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (w_M3' N : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity) hD_lb (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (by positivity), show (3 / 8 : ℝ) * (2 / 3 : ℝ) = 1 / 4 by norm_num] at hp
    exact hp.trans (Nat.le_ceil _)
  have hY_le_z : (Y_mid N : ℝ) ≤ (z_chen N : ℝ) := by exact_mod_cast (by omega : Y_mid N ≤ z_chen N)
  exact_mod_cast (by linarith : (Y_mid N : ℝ) ≤ (w_M3' N : ℝ))

lemma R_M3_main_pos_and_bound :
    ∃ C_r : ℝ, 0 < C_r ∧ ∀ᶠ N : ℕ in atTop,
      R_M3_main N =
        ∑ s ∈ R_M3_adm_set N, (if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ) ∧
      0 ≤ R_M3_main N ∧
      R_M3_main N ≤ C_r * (Real.log (2 * (N : ℝ)) + 1) := by
  obtain ⟨C_t, hC_t_pos, hsum_t⟩ := sum_inv_totient_powerset_Ico_le
  refine ⟨C_t + 1, by positivity, ?_⟩
  filter_upwards [Y_mid_ge_five_and_le_z, DM3_wM3_bounds_ev, Y_mid_le_wM3_ev, hiI_bounds_ev,
      eventually_ge_atTop 10] with N ⟨hY5, _, _⟩ hDM hY_le_w ⟨_, hNcut2N, _⟩ hN10
  rcases hDM with ⟨hD1, hw_lt_D, _hY_le, hw_le_Ncut, _⟩
  have hw_lt : ∀ q ∈ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime, q < D_M3' N :=
    fun q hq => Nat.lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2 hw_lt_D.le
  have hmain_eq : R_M3_main N =
      ∑ s ∈ R_M3_adm_set N, (if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ) := by
    rw [R_M3_main, mainSum_upperRosser_eq_powerset (max 5 (Y_mid N)) (w_M3' N) (D_M3' N) (le_max_left _ _) hD1,
      R_M3_adm_set, Finset.sum_filter]
  have hnn : 0 ≤ R_M3_main N :=
    upperRosserWeight_mainSum_nonneg (max 5 (Y_mid N)) (w_M3' N) (D_M3' N) (le_max_left _ _) hD1 hw_lt
  have hle : R_M3_main N ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
    rw [hmain_eq]
    have hsum_le : ∑ s ∈ R_M3_adm_set N, (if Even s.card then (1 : ℝ) else -1) / ((s.prod id).totient : ℝ) ≤
        ∑ s ∈ ((Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime).powerset,
          (1 : ℝ) / (((s.prod id).totient : ℕ) : ℝ) := by
      rw [R_M3_adm_set, Finset.sum_filter]
      refine Finset.sum_le_sum fun s _ => ?_
      split_ifs
      · exact le_rfl
      · have : (0 : ℝ) ≤ (((s.prod id).totient : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith [show (-1 : ℝ) / ((s.prod id).totient : ℝ) ≤ 1 / ((s.prod id).totient : ℝ) by
          exact div_le_div_of_nonneg_right (by norm_num) this]
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hw_2N : w_M3' N ≤ 2 * N := hw_le_Ncut.trans hNcut2N
    have hinv := hsum_t (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _) hY_le_w
    have hlog_w : Real.log (w_M3' N : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < w_M3' N)) (by exact_mod_cast hw_2N)
    have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
    calc _ ≤ C_t * (Real.log (w_M3' N : ℝ) + 1) := hsum_le.trans hinv
      _ ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) := by gcongr
      _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by gcongr; linarith
  exact ⟨hmain_eq, hnn, hle⟩

lemma w_tail_sm_props :
    ∃ C_tv : ℝ, 0 < C_tv ∧ ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18,
      (∀ p ∈ Finset.Icc (N_cut N) (2 * N),
        0 ≤ w_tail_sm N c p ∧ w_tail_sm N c p ≤ C_tv * (Real.log (2 * (N : ℝ)) + 1)) ∧
      |w_tail_sm N c (2 * N)| +
        ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |w_tail_sm N c (k + 1) - w_tail_sm N c k| ≤
          C_tv * (Real.log (2 * (N : ℝ)) + 1) := by
  refine ⟨100, by norm_num, ?_⟩
  filter_upwards [Y_mid_ge_five_and_le_z, hiI_bounds_ev, eventually_ge_atTop 100] with
      N ⟨_, _, hz16⟩ ⟨_, hNcut2N, _⟩ hN100 c _hcR18
  have hs_props : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with h0; split_ifs <;> simp
  have hs_pos : 0 < sOf c := by rcases hs_props with h | h <;> omega
  have h2N_gt1 : (1 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 < 2 * N)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos h2N_gt1
  have hlog2N_ge1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
    have he : Real.exp 1 ≤ 2 * (N : ℝ) := by
      have : (200 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 200 ≤ 2 * N)
      linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
  have hlogz_lb : (1 / 8 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log (z_chen N : ℝ) := by
    have hz_r : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
    have hl := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hz_r
    rwa [Real.log_rpow (by positivity)] at hl
  have hm_sum_le : ∑ m ∈ tail_m_set N, (1 : ℝ) / (m : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hsub : tail_m_set N ⊆ Finset.Icc 1 (2 * N) := fun m hm => by
      have hm' := Finset.mem_filter.mp hm
      have hi := Finset.mem_Ioc.mp hm'.1
      have hy_2N : ChenBridge.chen10_root (2 * N) ≤ 2 * N := by
        dsimp [ChenBridge.chen10_root]
        have h1 : ((2 * N : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ ((2 * N : ℕ) : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)).trans_eq (Real.rpow_one _)
        exact Nat.floor_le_of_le h1
      exact Finset.mem_Icc.mpr ⟨by omega, hi.2.trans hy_2N⟩
    have hs_inv := sum_inv_Icc_le (2 * N)
    have hmax : max (1 : ℝ) ↑(2 * N) = 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ ↑(2 * N) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
      rw [max_eq_right this]; push_cast; ring
    rw [hmax] at hs_inv
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hs_inv
  have hp2_sum_le : ∑ p₂ ∈ tail_p2_set N, (1 : ℝ) / (p₂ : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hsub : tail_p2_set N ⊆ Finset.Icc 1 (2 * N) := fun p₂ hp₂ => by
      have hp' := Finset.mem_filter.mp hp₂
      have hi := Finset.mem_Ico.mp hp'.1
      have hsq : Nat.sqrt (2 * N + 2) + 1 ≤ 2 * N := by
        have hs : Nat.sqrt (2 * N + 2) ≤ 2 * N - 2 := by
          by_contra hc; push Not at hc
          have hle : 2 * N - 1 ≤ Nat.sqrt (2 * N + 2) := by omega
          have hm := Nat.mul_le_mul hle hle
          have hsq' := Nat.sqrt_le' (2 * N + 2); rw [sq] at hsq'
          have hsub : 2 * N - 1 + 1 = 2 * N := by omega
          nlinarith [hm, hsq', hsub]
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, hi.2.le.trans hsq⟩
    have hs_inv := sum_inv_Icc_le (2 * N)
    have hmax : max (1 : ℝ) ↑(2 * N) = 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ ↑(2 * N) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
      rw [max_eq_right this]; push_cast; ring
    rw [hmax] at hs_inv
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hs_inv
  have hterm_props : ∀ m ∈ tail_m_set N, ∀ p₂ ∈ tail_p2_set N,
      let g : ℕ → ℝ := fun p =>
        if p₂ < (p + 2) / (sOf c * (m * p₂)) then
          1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
        else 0
      (∀ p : ℕ, 0 ≤ g p ∧ g p ≤ 8 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ)))) ∧
      |g (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |g (k + 1) - g k| ≤
        24 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))) := by
    intro m hm p₂ hp₂ g
    have hm_pr := (Finset.mem_filter.mp hm).2
    have hp2_mem := Finset.mem_filter.mp hp₂
    have hp2_z : z_chen N ≤ p₂ := (Finset.mem_Ico.mp hp2_mem.1).1
    have hm_pos : 0 < m := hm_pr.pos
    have hp2_pos : 0 < p₂ := hp2_mem.2.pos
    have hz_pos_r : (0 : ℝ) < (z_chen N : ℝ) := by exact_mod_cast (by omega : 0 < z_chen N)
    have hlogz_pos : 0 < Real.log (z_chen N : ℝ) := by linarith
    have hanti_pos : ∀ {a b : ℕ}, a ≤ b → 0 < g a → 0 < g b ∧ g b ≤ g a := by
      intro a b hab hga
      have hcond_a : p₂ < (a + 2) / (sOf c * (m * p₂)) := by
        by_contra hc; simp [g, hc] at hga
      have hdiv_le : (a + 2) / (sOf c * (m * p₂)) ≤ (b + 2) / (sOf c * (m * p₂)) :=
        Nat.div_le_div_right (by omega)
      have hcond_b : p₂ < (b + 2) / (sOf c * (m * p₂)) := lt_of_lt_of_le hcond_a hdiv_le
      dsimp [g]; rw [if_pos hcond_a, if_pos hcond_b]
      have hz_a : (z_chen N : ℝ) ≤ (a + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ) := by
        have h1 : (z_chen N : ℝ) ≤ ((a + 2) / (sOf c * (m * p₂)) : ℕ) :=
          by exact_mod_cast (hp2_z.trans hcond_a.le)
        exact h1.trans (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
          (Nat.cast_div_le : (((a + 2) / (sOf c * (m * p₂)) : ℕ) : ℝ) ≤ _))
      have hle_arg : (a + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ) ≤ (b + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ) := by
        gcongr
      have hlog_pos_a : 0 < Real.log ((a + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) :=
        lt_of_lt_of_le hlogz_pos (Real.log_le_log hz_pos_r hz_a)
      have hlog_pos_b : 0 < Real.log ((b + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) :=
        lt_of_lt_of_le hlog_pos_a (Real.log_le_log (by positivity) hle_arg)
      refine ⟨div_pos one_pos (mul_pos (by positivity) hlog_pos_b), ?_⟩
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hle_arg) (Nat.cast_nonneg _))
    have hpt : ∀ p, 0 ≤ g p ∧ g p ≤ 8 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))) := by
      intro p
      dsimp [g]
      by_cases hcond : p₂ < (p + 2) / (sOf c * (m * p₂))
      · rw [if_pos hcond]
        have hz_p : (z_chen N : ℝ) ≤ (p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ) := by
          have h1 : (z_chen N : ℝ) ≤ ((p + 2) / (sOf c * (m * p₂)) : ℕ) :=
            by exact_mod_cast (hp2_z.trans hcond.le)
          exact h1.trans (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
            (Nat.cast_div_le : (((p + 2) / (sOf c * (m * p₂)) : ℕ) : ℝ) ≤ _))
        have hlog_ge : (1 / 8 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) :=
          hlogz_lb.trans (Real.log_le_log hz_pos_r hz_p)
        have hlog_pos_p : 0 < Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) := by linarith
        have hmpr : ((m * p₂ : ℕ) : ℝ) = (m : ℝ) * (p₂ : ℝ) := by push_cast; ring
        rw [hmpr]
        refine ⟨div_nonneg zero_le_one (mul_nonneg (by positivity) hlog_pos_p.le), ?_⟩
        rw [one_div, inv_le_iff_one_le_mul₀ (mul_pos (by positivity) hlog_pos_p)]
        have hdiv : 1 ≤ ((m : ℝ) * (p₂ : ℝ) * ((1 / 8 : ℝ) * Real.log (2 * (N : ℝ)))) *
            (8 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ)))) := by
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          have hp0 : (p₂ : ℝ) ≠ 0 := by positivity
          have hl0 : Real.log (2 * (N : ℝ)) ≠ 0 := hlog2N_pos.ne'
          field_simp; exact le_rfl
        calc (1 : ℝ) ≤ (m : ℝ) * (p₂ : ℝ) * ((1 / 8 : ℝ) * Real.log (2 * (N : ℝ))) *
              (8 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ)))) := hdiv
          _ ≤ 8 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))) *
              ((m : ℝ) * (p₂ : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ))) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_ge (by positivity)) (by positivity)).trans_eq (mul_comm _ _)
      · rw [if_neg hcond]
        exact ⟨le_rfl, by positivity⟩
    refine ⟨hpt, ?_⟩
    have htv_bnd : |g (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |g (k + 1) - g k| ≤
        16 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))) :=
      (tv_zero_then_antitone (N_cut N) (2 * N) hNcut2N g
        (8 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))))
        (by positivity) (fun p _ => hpt p) (fun _ _ _ h12 _ hpos => hanti_pos h12 hpos)).trans_eq (by ring)
    exact htv_bnd.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hsum_rec : ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
        1 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))) ≤
      4 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hfac : (∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
          1 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ)))) =
        (∑ m ∈ tail_m_set N, (1 : ℝ) / (m : ℝ)) * (∑ p₂ ∈ tail_p2_set N, (1 : ℝ) / (p₂ : ℝ)) /
          Real.log (2 * (N : ℝ)) := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p₂ _ => by ring
    rw [hfac]
    have hmul := mul_le_mul hm_sum_le hp2_sum_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hsq_div : (Real.log (2 * (N : ℝ)) + 1) ^ 2 / Real.log (2 * (N : ℝ)) ≤
        4 * (Real.log (2 * (N : ℝ)) + 1) := by
      rw [div_le_iff₀ hlog2N_pos]
      have hl : Real.log (2 * (N : ℝ)) + 1 ≤ 2 * Real.log (2 * (N : ℝ)) := by linarith
      calc (Real.log (2 * (N : ℝ)) + 1) ^ 2
          = (Real.log (2 * (N : ℝ)) + 1) * (Real.log (2 * (N : ℝ)) + 1) := by ring
        _ ≤ (2 * Real.log (2 * (N : ℝ))) * (Real.log (2 * (N : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_right hl (by positivity)
        _ ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) * Real.log (2 * (N : ℝ)) := by nlinarith
    exact (div_le_div_of_nonneg_right (hmul.trans_eq (sq _).symm) hlog2N_pos.le).trans hsq_div
  have hpt_all : ∀ p : ℕ, 0 ≤ w_tail_sm N c p ∧ w_tail_sm N c p ≤ 100 * (Real.log (2 * (N : ℝ)) + 1) := by
    intro p
    refine ⟨Finset.sum_nonneg fun m hm => Finset.sum_nonneg fun p₂ hp₂ =>
      ((hterm_props m hm p₂ hp₂).1 p).1, ?_⟩
    calc w_tail_sm N c p
        ≤ ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
            8 * (1 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ)))) := by
          refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun p₂ hp₂ => ?_
          exact ((hterm_props m hm p₂ hp₂).1 p).2.trans_eq (by ring)
      _ = 8 * ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
            1 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 8 * (4 * (Real.log (2 * (N : ℝ)) + 1)) := mul_le_mul_of_nonneg_left hsum_rec (by norm_num)
      _ ≤ 100 * (Real.log (2 * (N : ℝ)) + 1) := by linarith
  refine ⟨fun p _ => hpt_all p, ?_⟩
  let F_t : ℕ → ℕ → ℕ → ℝ := fun m p₂ p =>
    if p₂ < (p + 2) / (sOf c * (m * p₂)) then
      1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
    else 0
  have hwt_eq : ∀ p, w_tail_sm N c p = ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, F_t m p₂ p :=
    fun _ => rfl
  have hswap : ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |w_tail_sm N c (k + 1) - w_tail_sm N c k| ≤
      ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
        ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |F_t m p₂ (k + 1) - F_t m p₂ k| := by
    have hpt_diff : ∀ k ∈ Finset.Ico (N_cut N) (2 * N),
        |w_tail_sm N c (k + 1) - w_tail_sm N c k| ≤
          ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, |F_t m p₂ (k + 1) - F_t m p₂ k| := by
      intro k _
      rw [hwt_eq (k + 1), hwt_eq k]
      simp_rw [← Finset.sum_sub_distrib]
      calc |∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, (F_t m p₂ (k + 1) - F_t m p₂ k)|
          = ‖∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, (F_t m p₂ (k + 1) - F_t m p₂ k)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑ m ∈ tail_m_set N, ‖∑ p₂ ∈ tail_p2_set N, (F_t m p₂ (k + 1) - F_t m p₂ k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, |F_t m p₂ (k + 1) - F_t m p₂ k| :=
            Finset.sum_le_sum fun m _ =>
              (Real.norm_eq_abs _).symm.trans_le ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => Real.norm_eq_abs _))
    refine (Finset.sum_le_sum hpt_diff).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
  have h2N_abs : |w_tail_sm N c (2 * N)| ≤
      ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, |F_t m p₂ (2 * N)| := by
    rw [hwt_eq (2 * N)]
    calc |∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, F_t m p₂ (2 * N)|
        = ‖∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, F_t m p₂ (2 * N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑ m ∈ tail_m_set N, ‖∑ p₂ ∈ tail_p2_set N, F_t m p₂ (2 * N)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, |F_t m p₂ (2 * N)| :=
          Finset.sum_le_sum fun m _ =>
            (Real.norm_eq_abs _).symm.trans_le ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => Real.norm_eq_abs _))
  calc |w_tail_sm N c (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |w_tail_sm N c (k + 1) - w_tail_sm N c k|
      ≤ ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
          (|F_t m p₂ (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |F_t m p₂ (k + 1) - F_t m p₂ k|) := by
        have hadd := add_le_add h2N_abs hswap
        simp_rw [Finset.sum_add_distrib]
        exact hadd
    _ ≤ ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
          24 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))) := by
        refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun p₂ hp₂ => ?_
        exact (hterm_props m hm p₂ hp₂).2
    _ = 24 * ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
          1 / ((m : ℝ) * (p₂ : ℝ) * Real.log (2 * (N : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => by ring
    _ ≤ 24 * (4 * (Real.log (2 * (N : ℝ)) + 1)) := mul_le_mul_of_nonneg_left hsum_rec (by norm_num)
    _ ≤ 100 * (Real.log (2 * (N : ℝ)) + 1) := by linarith

lemma w_M3_sm_props :
    ∃ C_tv : ℝ, 0 < C_tv ∧ ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18,
      (∀ p ∈ Finset.Icc (N_cut N) (2 * N),
        0 ≤ w_M3_sm N c p ∧ w_M3_sm N c p ≤ C_tv * (Real.log (2 * (N : ℝ)) + 1)) ∧
      |w_M3_sm N c (2 * N)| +
        ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |w_M3_sm N c (k + 1) - w_M3_sm N c k| ≤
          C_tv * (Real.log (2 * (N : ℝ)) + 1) := by
  refine ⟨100000, by norm_num, ?_⟩
  filter_upwards [DM3_wM3_bounds_ev, hiI_bounds_ev, eventually_ge_atTop 2048] with
      N _hDM ⟨_, hNcut2N, _⟩ hN2048 c _hcR18
  have hs_props : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with h0; split_ifs <;> simp
  have hs_pos : 0 < sOf c := by rcases hs_props with h | h <;> omega
  have h2N_gt1 : (1 : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 < 2 * N)
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos h2N_gt1
  have hlog2N_ge1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
    have he : Real.exp 1 ≤ 2 * (N : ℝ) := by
      have : (4096 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 4096 ≤ 2 * N)
      linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
  have hlogy_lb : (1 / 4 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log (ChenBridge.chen10_root (2 * N) : ℝ) := by
    have h1 : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) < (ChenBridge.chen10_root (2 * N) : ℝ) + 1 := by
      dsimp [ChenBridge.chen10_root]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (1 / 3 : ℝ))
    have h4096 : (4096 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 4096 ≤ 2 * N)
    have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 12 : ℝ) := by
      have hp : (2 : ℝ) ^ 12 ≤ (2 * (N : ℝ)) := by norm_num; linarith
      have hp' := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by positivity)] at hp'
      norm_num at hp'
      exact hp'
    have h2N14 : (2 * (N : ℝ)) ^ (1 / 4 : ℝ) + (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
      calc (2 * (N : ℝ)) ^ (1 / 4 : ℝ) + (2 * (N : ℝ)) ^ (1 / 4 : ℝ)
          = 2 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by ring
        _ ≤ (2 * (N : ℝ)) ^ (1 / 12 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    have h14_ge1 : 1 ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := Real.one_le_rpow h2N_gt1.le (by norm_num)
    have hpow_le : (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (ChenBridge.chen10_root (2 * N) : ℝ) := by linarith
    have hl := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hpow_le
    rwa [Real.log_rpow (by positivity)] at hl
  have hlog_y_pos : 0 < Real.log (ChenBridge.chen10_root (2 * N) : ℝ) := by linarith
  have hy_pos_r : (0 : ℝ) < (ChenBridge.chen10_root (2 * N) : ℝ) := by
    by_contra hle; push Not at hle
    have : Real.log (ChenBridge.chen10_root (2 * N) : ℝ) ≤ 0 := by
      have h0 : (ChenBridge.chen10_root (2 * N) : ℝ) = 0 :=
        le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, Real.log_zero]
    linarith
  have hm_sum_le : ∑ m ∈ Finset.Ioc 0 (2 * N), (1 : ℝ) / (m : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hsub : Finset.Ioc 0 (2 * N) ⊆ Finset.Icc 1 (2 * N) := fun m hm =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hm).1, (Finset.mem_Ioc.mp hm).2⟩
    have hs_inv := sum_inv_Icc_le (2 * N)
    have hmax : max (1 : ℝ) ↑(2 * N) = 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ ↑(2 * N) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
      rw [max_eq_right this]; push_cast; ring
    rw [hmax] at hs_inv
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hs_inv
  have hK_le : (ChenBridge.chen10_e3_K (2 * N) : ℝ) ≤ 1000 * (Real.log (2 * (N : ℝ)) + 1) := by
    dsimp [ChenBridge.chen10_e3_K]
    have hlog201 : (1 / 300 : ℝ) ≤ Real.log (201 / 200 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 201 / 200)
      norm_num at h; linarith
    have hc : (Nat.ceil (Real.log (((2 * N : ℕ) : ℝ) + 2) / Real.log (201 / 200 : ℝ)) : ℝ) <
        Real.log (2 * (N : ℝ) + 2) / Real.log (201 / 200 : ℝ) + 1 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N + 2))) (by linarith))
    have hlog22 : Real.log (2 * (N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have h2_le : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
      have hle : 2 * (N : ℝ) + 2 ≤ 2 * (N : ℝ) * 2 := by linarith
      exact (Real.log_le_log (by positivity) hle).trans
        (by rw [Real.log_mul (by positivity) (by norm_num)]; linarith [Real.log_two_lt_d9])
    have hdiv : Real.log (2 * (N : ℝ) + 2) / Real.log (201 / 200 : ℝ) ≤
        300 * (Real.log (2 * (N : ℝ)) + 1) := by
      rw [div_le_iff₀ (by linarith)]
      calc Real.log (2 * (N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) + 1 := hlog22
        _ = (300 * (Real.log (2 * (N : ℝ)) + 1)) * (1 / 300 : ℝ) := by ring
        _ ≤ (300 * (Real.log (2 * (N : ℝ)) + 1)) * Real.log (201 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog201 (by positivity)
    have hc2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    have hcast : ((Nat.ceil (Real.log (((2 * N : ℕ) : ℝ) + 2) / Real.log (201 / 200 : ℝ)) + 1 : ℕ) : ℝ) =
        (Nat.ceil (Real.log (((2 * N : ℕ) : ℝ) + 2) / Real.log (201 / 200 : ℝ)) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [hc, hdiv]
  have hterm_props : ∀ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)), ∀ m ∈ Finset.Ioc 0 (2 * N),
      let g : ℕ → ℝ := fun p =>
        if ChenBridge.chen10_e3_a (2 * N) k m = 1 ∧ M3_p3_lo N k < (p + 2) / (sOf c * m) then
          1 / ((m : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ)))
        else 0
      (∀ p : ℕ, 0 ≤ g p ∧ g p ≤ 4 / ((m : ℝ) * Real.log (2 * (N : ℝ)))) ∧
      |g (2 * N)| + ∑ q ∈ Finset.Ico (N_cut N) (2 * N), |g (q + 1) - g q| ≤
        12 / ((m : ℝ) * Real.log (2 * (N : ℝ))) := by
    intro k _ m hm g
    have hm_pos : 0 < m := (Finset.mem_Ioc.mp hm).1
    have hM3_ge_y : ChenBridge.chen10_root (2 * N) ≤ M3_p3_lo N k := le_max_left _ _
    have hanti_pos : ∀ {a b : ℕ}, a ≤ b → 0 < g a → 0 < g b ∧ g b ≤ g a := by
      intro a b hab hga
      have hcond_a : ChenBridge.chen10_e3_a (2 * N) k m = 1 ∧ M3_p3_lo N k < (a + 2) / (sOf c * m) := by
        by_contra hc; simp [g, hc] at hga
      have hdiv_le : (a + 2) / (sOf c * m) ≤ (b + 2) / (sOf c * m) := Nat.div_le_div_right (by omega)
      have hcond_b : ChenBridge.chen10_e3_a (2 * N) k m = 1 ∧ M3_p3_lo N k < (b + 2) / (sOf c * m) :=
        ⟨hcond_a.1, lt_of_lt_of_le hcond_a.2 hdiv_le⟩
      dsimp [g]; rw [if_pos hcond_a, if_pos hcond_b]
      have hy_a : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ (a + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ) := by
        have h1 : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ ((a + 2) / (sOf c * m) : ℕ) :=
          by exact_mod_cast (hM3_ge_y.trans hcond_a.2.le)
        exact h1.trans (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
          (Nat.cast_div_le : (((a + 2) / (sOf c * m) : ℕ) : ℝ) ≤ _))
      have hle_arg : (a + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ) ≤ (b + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ) := by
        gcongr
      have hlog_pos_a : 0 < Real.log ((a + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ)) :=
        lt_of_lt_of_le hlog_y_pos (Real.log_le_log hy_pos_r hy_a)
      have hlog_pos_b : 0 < Real.log ((b + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ)) :=
        lt_of_lt_of_le hlog_pos_a (Real.log_le_log (by positivity) hle_arg)
      refine ⟨div_pos one_pos (mul_pos (by positivity) hlog_pos_b), ?_⟩
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hle_arg) (Nat.cast_nonneg _))
    have hpt : ∀ p, 0 ≤ g p ∧ g p ≤ 4 / ((m : ℝ) * Real.log (2 * (N : ℝ))) := by
      intro p
      dsimp [g]
      by_cases hcond : ChenBridge.chen10_e3_a (2 * N) k m = 1 ∧ M3_p3_lo N k < (p + 2) / (sOf c * m)
      · rw [if_pos hcond]
        have hy_p : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ (p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ) := by
          have h1 : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ ((p + 2) / (sOf c * m) : ℕ) :=
            by exact_mod_cast (hM3_ge_y.trans hcond.2.le)
          exact h1.trans (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
            (Nat.cast_div_le : (((p + 2) / (sOf c * m) : ℕ) : ℝ) ≤ _))
        have hlog_ge : (1 / 4 : ℝ) * Real.log (2 * (N : ℝ)) ≤ Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ)) :=
          hlogy_lb.trans (Real.log_le_log hy_pos_r hy_p)
        have hlog_pos_p : 0 < Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ)) := by linarith
        refine ⟨div_nonneg zero_le_one (mul_nonneg (by positivity) hlog_pos_p.le), ?_⟩
        rw [one_div, inv_le_iff_one_le_mul₀ (mul_pos (by positivity) hlog_pos_p)]
        have hdiv : 1 ≤ ((m : ℝ) * ((1 / 4 : ℝ) * Real.log (2 * (N : ℝ)))) *
            (4 / ((m : ℝ) * Real.log (2 * (N : ℝ)))) := by
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          have hl0 : Real.log (2 * (N : ℝ)) ≠ 0 := hlog2N_pos.ne'
          field_simp; exact le_rfl
        calc (1 : ℝ) ≤ (m : ℝ) * ((1 / 4 : ℝ) * Real.log (2 * (N : ℝ))) *
              (4 / ((m : ℝ) * Real.log (2 * (N : ℝ)))) := hdiv
          _ ≤ 4 / ((m : ℝ) * Real.log (2 * (N : ℝ))) *
              ((m : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ))) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)) (by positivity)).trans_eq (mul_comm _ _)
      · rw [if_neg hcond]; exact ⟨le_rfl, by positivity⟩
    refine ⟨hpt, ?_⟩
    have htv_bnd : |g (2 * N)| + ∑ q ∈ Finset.Ico (N_cut N) (2 * N), |g (q + 1) - g q| ≤
        8 / ((m : ℝ) * Real.log (2 * (N : ℝ))) :=
      (tv_zero_then_antitone (N_cut N) (2 * N) hNcut2N g
        (4 / ((m : ℝ) * Real.log (2 * (N : ℝ)))) (by positivity) (fun p _ => hpt p)
        (fun _ _ _ h12 _ hpos => hanti_pos h12 hpos)).trans_eq (by ring)
    exact htv_bnd.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hsum_rec : ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
        ∑ m ∈ Finset.Ioc 0 (2 * N), 1 / ((m : ℝ) * Real.log (2 * (N : ℝ))) ≤
      8000 * (Real.log (2 * (N : ℝ)) + 1) := by
    have hfac : ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
          ∑ m ∈ Finset.Ioc 0 (2 * N), 1 / ((m : ℝ) * Real.log (2 * (N : ℝ))) =
        (ChenBridge.chen10_e3_K (2 * N) : ℝ) * (∑ m ∈ Finset.Ioc 0 (2 * N), (1 : ℝ) / (m : ℝ)) /
          Real.log (2 * (N : ℝ)) := by
      calc ∑ _k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
              ∑ m ∈ Finset.Ioc 0 (2 * N), 1 / ((m : ℝ) * Real.log (2 * (N : ℝ)))
          = ∑ _k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
              (∑ m ∈ Finset.Ioc 0 (2 * N), (1 : ℝ) / (m : ℝ)) / Real.log (2 * (N : ℝ)) := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = (ChenBridge.chen10_e3_K (2 * N) : ℝ) *
              ((∑ m ∈ Finset.Ioc 0 (2 * N), (1 : ℝ) / (m : ℝ)) / Real.log (2 * (N : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = _ := by ring
    rw [hfac]
    have hmul := mul_le_mul hK_le hm_sum_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hsq_div : (Real.log (2 * (N : ℝ)) + 1) ^ 2 / Real.log (2 * (N : ℝ)) ≤
        4 * (Real.log (2 * (N : ℝ)) + 1) := by
      rw [div_le_iff₀ hlog2N_pos]
      have hl : Real.log (2 * (N : ℝ)) + 1 ≤ 2 * Real.log (2 * (N : ℝ)) := by linarith
      calc (Real.log (2 * (N : ℝ)) + 1) ^ 2
          = (Real.log (2 * (N : ℝ)) + 1) * (Real.log (2 * (N : ℝ)) + 1) := by ring
        _ ≤ (2 * Real.log (2 * (N : ℝ))) * (Real.log (2 * (N : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_right hl (by positivity)
        _ ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) * Real.log (2 * (N : ℝ)) := by nlinarith
    have hdiv1 := div_le_div_of_nonneg_right hmul hlog2N_pos.le
    calc (ChenBridge.chen10_e3_K (2 * N) : ℝ) * (∑ m ∈ Finset.Ioc 0 (2 * N), (1 : ℝ) / (m : ℝ)) /
          Real.log (2 * (N : ℝ))
        ≤ 1000 * (Real.log (2 * (N : ℝ)) + 1) * (Real.log (2 * (N : ℝ)) + 1) / Real.log (2 * (N : ℝ)) := hdiv1
      _ = 1000 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 / Real.log (2 * (N : ℝ))) := by ring
      _ ≤ 1000 * (4 * (Real.log (2 * (N : ℝ)) + 1)) := mul_le_mul_of_nonneg_left hsq_div (by norm_num)
      _ ≤ 8000 * (Real.log (2 * (N : ℝ)) + 1) := by linarith
  have hpt_all : ∀ p : ℕ, 0 ≤ w_M3_sm N c p ∧ w_M3_sm N c p ≤ 100000 * (Real.log (2 * (N : ℝ)) + 1) := by
    intro p
    refine ⟨Finset.sum_nonneg fun k hk => Finset.sum_nonneg fun m hm =>
      ((hterm_props k hk m hm).1 p).1, ?_⟩
    calc w_M3_sm N c p
        ≤ ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
            ∑ m ∈ Finset.Ioc 0 (2 * N), 4 * (1 / ((m : ℝ) * Real.log (2 * (N : ℝ)))) := by
          refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => ?_
          exact ((hterm_props k hk m hm).1 p).2.trans_eq (by ring)
      _ = 4 * ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
            ∑ m ∈ Finset.Ioc 0 (2 * N), 1 / ((m : ℝ) * Real.log (2 * (N : ℝ))) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 4 * (8000 * (Real.log (2 * (N : ℝ)) + 1)) := mul_le_mul_of_nonneg_left hsum_rec (by norm_num)
      _ ≤ 100000 * (Real.log (2 * (N : ℝ)) + 1) := by linarith
  refine ⟨fun p _ => hpt_all p, ?_⟩
  let F_m3 : ℕ → ℕ → ℕ → ℝ := fun k m p =>
    if ChenBridge.chen10_e3_a (2 * N) k m = 1 ∧ M3_p3_lo N k < (p + 2) / (sOf c * m) then
      1 / ((m : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * m : ℕ) : ℝ)))
    else 0
  have hwm_eq : ∀ p, w_M3_sm N c p =
      ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)), ∑ m ∈ Finset.Ioc 0 (2 * N), F_m3 k m p :=
    fun _ => rfl
  have hswap : ∑ q ∈ Finset.Ico (N_cut N) (2 * N), |w_M3_sm N c (q + 1) - w_M3_sm N c q| ≤
      ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
        ∑ m ∈ Finset.Ioc 0 (2 * N),
          ∑ q ∈ Finset.Ico (N_cut N) (2 * N), |F_m3 k m (q + 1) - F_m3 k m q| := by
    have hpt_diff : ∀ q ∈ Finset.Ico (N_cut N) (2 * N),
        |w_M3_sm N c (q + 1) - w_M3_sm N c q| ≤
          ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
            ∑ m ∈ Finset.Ioc 0 (2 * N), |F_m3 k m (q + 1) - F_m3 k m q| := by
      intro q _
      rw [hwm_eq (q + 1), hwm_eq q]
      simp_rw [← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
              ∑ m ∈ Finset.Ioc 0 (2 * N), (F_m3 k m (q + 1) - F_m3 k m q)|
          = ‖∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
              ∑ m ∈ Finset.Ioc 0 (2 * N), (F_m3 k m (q + 1) - F_m3 k m q)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
              ‖∑ m ∈ Finset.Ioc 0 (2 * N), (F_m3 k m (q + 1) - F_m3 k m q)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
              ∑ m ∈ Finset.Ioc 0 (2 * N), |F_m3 k m (q + 1) - F_m3 k m q| :=
            Finset.sum_le_sum fun k _ =>
              (Real.norm_eq_abs _).symm.trans_le ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => Real.norm_eq_abs _))
    refine (Finset.sum_le_sum hpt_diff).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have h2N_abs : |w_M3_sm N c (2 * N)| ≤
      ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
        ∑ m ∈ Finset.Ioc 0 (2 * N), |F_m3 k m (2 * N)| := by
    rw [hwm_eq (2 * N)]
    calc |∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)), ∑ m ∈ Finset.Ioc 0 (2 * N), F_m3 k m (2 * N)|
        = ‖∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
            ∑ m ∈ Finset.Ioc 0 (2 * N), F_m3 k m (2 * N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
            ‖∑ m ∈ Finset.Ioc 0 (2 * N), F_m3 k m (2 * N)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
            ∑ m ∈ Finset.Ioc 0 (2 * N), |F_m3 k m (2 * N)| :=
          Finset.sum_le_sum fun k _ =>
            (Real.norm_eq_abs _).symm.trans_le ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => Real.norm_eq_abs _))
  calc |w_M3_sm N c (2 * N)| + ∑ q ∈ Finset.Ico (N_cut N) (2 * N), |w_M3_sm N c (q + 1) - w_M3_sm N c q|
      ≤ ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
          ∑ m ∈ Finset.Ioc 0 (2 * N),
            (|F_m3 k m (2 * N)| + ∑ q ∈ Finset.Ico (N_cut N) (2 * N), |F_m3 k m (q + 1) - F_m3 k m q|) := by
        have hadd := add_le_add h2N_abs hswap
        simp_rw [Finset.sum_add_distrib]
        exact hadd
    _ ≤ ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
          ∑ m ∈ Finset.Ioc 0 (2 * N), 12 / ((m : ℝ) * Real.log (2 * (N : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m hm => ?_
        exact (hterm_props k hk m hm).2
    _ = 12 * ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
          ∑ m ∈ Finset.Ioc 0 (2 * N), 1 / ((m : ℝ) * Real.log (2 * (N : ℝ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 12 * (8000 * (Real.log (2 * (N : ℝ)) + 1)) := mul_le_mul_of_nonneg_left hsum_rec (by norm_num)
    _ ≤ 100000 * (Real.log (2 * (N : ℝ)) + 1) := by linarith

end Stage2CTailM3Defs

section Stage2CTailM3Minor

private lemma prod_tv_Icc_le (L U : ℕ) (hLU : L ≤ U) (f g : ℕ → ℝ) (A B : ℝ)
    (hf : (∀ k ∈ Finset.Icc L U, |f k| ≤ A) ∧
      |f U| + ∑ k ∈ Finset.Ico L U, |f (k + 1) - f k| ≤ A)
    (hg : (∀ k ∈ Finset.Icc L U, |g k| ≤ B) ∧
      |g U| + ∑ k ∈ Finset.Ico L U, |g (k + 1) - g k| ≤ B) :
    |(fun k => f k * g k) U| +
      ∑ k ∈ Finset.Ico L U, |f (k + 1) * g (k + 1) - f k * g k| ≤ 2 * (A * B) := by
  have hA_nn : 0 ≤ A := (abs_nonneg _).trans (hf.1 U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hg.1 U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩))
  have hpt : ∀ k ∈ Finset.Ico L U,
      |f (k + 1) * g (k + 1) - f k * g k| ≤
        A * |g (k + 1) - g k| + B * |f (k + 1) - f k| := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hfk1 : |f (k + 1)| ≤ A := hf.1 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩)
    have hgk : |g k| ≤ B := hg.1 k (Finset.mem_Icc.mpr ⟨hk'.1, hk'.2.le⟩)
    calc |f (k + 1) * g (k + 1) - f k * g k|
        = |f (k + 1) * (g (k + 1) - g k) + (f (k + 1) - f k) * g k| := by congr 1; ring
      _ ≤ |f (k + 1) * (g (k + 1) - g k)| + |(f (k + 1) - f k) * g k| := abs_add_le _ _
      _ = |f (k + 1)| * |g (k + 1) - g k| + |g k| * |f (k + 1) - f k| := by
          rw [abs_mul, abs_mul, mul_comm |f (k + 1) - f k|]
      _ ≤ A * |g (k + 1) - g k| + B * |f (k + 1) - f k| := add_le_add
            (mul_le_mul_of_nonneg_right hfk1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hgk (abs_nonneg _))
  have hsum := (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hU_le : |f U * g U| ≤ A * |g U| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hf.1 U (Finset.mem_Icc.mpr ⟨hLU, le_rfl⟩)) (abs_nonneg _)
  have hf_sum : ∑ k ∈ Finset.Ico L U, |f (k + 1) - f k| ≤ A := by
    linarith [hf.2, abs_nonneg (f U)]
  calc |(fun k => f k * g k) U| + ∑ k ∈ Finset.Ico L U, |f (k + 1) * g (k + 1) - f k * g k|
      ≤ A * |g U| + (A * ∑ k ∈ Finset.Ico L U, |g (k + 1) - g k| +
          B * ∑ k ∈ Finset.Ico L U, |f (k + 1) - f k|) := add_le_add hU_le hsum
    _ = A * (|g U| + ∑ k ∈ Finset.Ico L U, |g (k + 1) - g k|) +
          B * ∑ k ∈ Finset.Ico L U, |f (k + 1) - f k| := by ring
    _ ≤ A * B + B * A := add_le_add (mul_le_mul_of_nonneg_left hg.2 hA_nn) (mul_le_mul_of_nonneg_left hf_sum hB_nn)
    _ = 2 * (A * B) := by ring

lemma tailSplit_sieved_minor_bound (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ¬ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (tailSplit_sieved N c) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  obtain ⟨K₀, Cfin, hK0, hCfin, hts⟩ := exps.minor_tailSplit19
  obtain ⟨Cm, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  have hlog2 := log_le_rpow_ev (4 * Cm + 4) 2 (1 / 1000000 : ℝ) (by norm_num)
  have hC_ev := rpow_ev_ge_2c (max ((bpS 0).Cfin / Cfin) 1) (by norm_num : (0 : ℝ) < 55 / 1000000)
  filter_upwards [hts, Y_mid_ge_five_and_le_z, DM3_wM3_bounds_ev, Y_mid_le_wM3_ev, hiI_bounds_ev, hiI_subset_winI,
      Db_bounds_ev, bpS_Cfin_le_Db, hlog2, eventually_ge_atTop 100] with
      N hts_N ⟨hY5, _hYz1, _⟩ hDM hY_le_wM3 ⟨hLcut, hNcut2N, _⟩ hsub ⟨_hDb_pos, _hDb_ub⟩ hDb_bpS hlog2N hN100
      c hc θ hmin
  rcases hDM with ⟨hD1, hw_lt_D, _hY_le, hw_le_Ncut, _⟩
  have hrp49 : ((2 * N : ℕ) : ℝ) ^ (490 / 1000 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (496 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)
  have hD_le_c : D_M3' N ≤ ChenBridge.chen10_D (2 * N) := by
    dsimp [D_M3', ChenBridge.chen10_D]
    exact Nat.floor_mono (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hrp49)
  have hwM3_w : w_M3' N ≤ ChenBridge.chen10_wM3 (2 * N) := by
    dsimp [w_M3', ChenBridge.chen10_wM3]
    exact Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hD_le_c) (by positivity))
  have hchoices : ∀ f ∈ ErdosStraus.BrunHooley.choices (bpS N).P (fun j => 2 * (bpS N).r j + 1),
      ErdosStraus.BrunHooley.selectedProduct f ≤ D_b N := by
    intro f hf
    have hexp : (bpS N).exp_bd = 29 := rfl
    have h1 : (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤
        (bpS N).Cfin * ((max 5 (Y_mid N) : ℕ) : ℝ) ^ 29 := hexp ▸ (bpS N).hprod_le f hf
    have hDb' : (bpS N).Cfin * ((max 5 (Y_mid N) : ℕ) : ℝ) ^ 29 ≤ (D_b N : ℝ) := by
      simpa only [Nat.cast_max, Nat.cast_ofNat] using hDb_bpS
    exact_mod_cast h1.trans hDb'
  have hts_app := hts_N (max 5 (Y_mid N)) (D_M3' N) (D_b N) (w_M3' N) (bpS N).ι (bpS N).P (bpS N).r
    rfl hY_le_wM3 hwM3_w (by omega) hD_le_c rfl
    (fun j p hp => let h := (bpS N).hprime j p hp; ⟨h.1, h.2.2.2, h.2.2.1, h.2.2.2⟩) (bpS N).hdisj hchoices (N_cut N) (2 * N) c θ hmin hc hLcut hNcut2N le_rfl
  have hfourier_eq : realFourier (winI N) (tailSplit_sieved N c) θ =
      ((Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) : ℝ) : ℂ) *
        ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), if p ≡ c [MOD 18] then
          (∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
            if m * n = p + 2 then
              (ChenBridge.chen10_S2_tail_a N m : ℂ) *
              ((if sOf c ∣ n ∧ ∃ p₂ p₃, Nat.Prime p₂ ∧ Nat.Prime p₃ ∧
                  ChenBridge.chen10_z (2 * N) ≤ p₂ ∧ p₂ < p₃ ∧ n / sOf c = p₂ * p₃ then (1 : ℝ) else 0) : ℂ) *
              ((ChenBridge.brunUpper (bpS N).P (fun q => if q ∣ p then 1 else 0) (bpS N).r *
                ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
                  if d ∣ p then upperRosserWeight
                    (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d else 0 : ℝ) : ℂ)
            else 0) * Ex (θ * (p : ℝ))
        else 0 := by
    rw [realFourier, ← Finset.sum_subset hsub (fun p _ hpni => by
      rw [tailSplit_sieved, if_neg (fun h => hpni h.1), Complex.ofReal_zero, zero_mul])]
    rw [Finset.mul_sum, hiI]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [tailSplit_sieved]
    by_cases h18 : p ≡ c [MOD 18]
    · rw [if_pos ⟨hp, h18⟩, if_pos h18, tailSplit_core]
      have hb_eq : B_U N p = ChenBridge.brunUpper (bpS N).P (fun q => if q ∣ p then 1 else 0) (bpS N).r := rfl
      conv_lhs => arg 1; rw [Complex.ofReal_mul]
      rw [mul_assoc _ _ (Ex (θ * (p : ℝ)))]
      refine congr_arg ((↑(Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) : ℂ) * ·)
        (congr_arg (· * Ex (θ * (p : ℝ))) ?_)
      conv_lhs => rw [Complex.ofReal_mul]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp [hb_eq]
    · simp [hiI, h18]
  rw [hfourier_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  rw [abs_of_nonneg (mul_nonneg hlog2N_nn hmn_nn)]
  have hmn_le : modelNorm5 (z_chen N - 1) ≤ Cm * (Real.log (2 * (N : ℝ)) + 1) := by
    have hz2 : 2 ≤ z_chen N - 1 := by omega
    have hzl : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hz_le : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity) |>.le
      have hp1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)).trans_eq (Real.rpow_one _)
      have hcast : ((z_chen N - 1 : ℕ) : ℝ) = (z_chen N : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp
      linarith
    have hm1 := (hCm (z_chen N - 1) hz2).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hzl) hCm_pos.le)
    linarith [mul_nonneg hCm_pos.le zero_le_one]
  have hpref_le : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    have h1 : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
    have h2 : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) ≤
        (4 * Cm + 4) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      calc Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
          ≤ (Real.log (2 * (N : ℝ)) + 1) * (Cm * (Real.log (2 * (N : ℝ)) + 1)) :=
            mul_le_mul h1 hmn_le hmn_nn (by linarith)
        _ = Cm * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
        _ ≤ (4 * Cm + 4) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
            gcongr; linarith
    exact h2.trans hlog2N
  have hN_2N : (N : ℝ) ^ (1 - 56 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 56 / 1000000 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]) (by norm_num)
  calc (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) * ‖∑ p ∈ Finset.Ioc (N_cut N) (2 * N), _‖
      ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 56 / 1000000 : ℝ) :=
        mul_le_mul hpref_le (hts_app.trans hN_2N) (norm_nonneg _) (by positivity)
    _ = (2 * (N : ℝ)) ^ (1 / 1000000 + (1 - 56 / 1000000) : ℝ) := by
        rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < 2 * N))]
    _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)

lemma M3_sieved_minor_bound (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ¬ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (M3_sieved N c) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  obtain ⟨K₀, Cfin, hK0, hCfin, hm3⟩ := exps.minor_S3_19
  obtain ⟨Cm, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  have hlog2 := log_le_rpow_ev (4 * Cm + 4) 2 (1 / 1000000 : ℝ) (by norm_num)
  have hC_ev := rpow_ev_ge_2c (max ((bpS 0).Cfin / Cfin) 1) (by norm_num : (0 : ℝ) < 55 / 1000000)
  filter_upwards [hm3, Y_mid_ge_five_and_le_z, DM3_wM3_bounds_ev, Y_mid_le_wM3_ev, hiI_bounds_ev, hiI_subset_winI,
      bpS_Cfin_le_Db, hlog2, eventually_ge_atTop 100] with
      N hm3_N ⟨hY5, _hYz1, _⟩ hDM hY_le_wM3 ⟨hLcut, hNcut2N, _⟩ hsub hDb_bpS hlog2N hN100
      c hc θ hmin
  rcases hDM with ⟨hD1, hw_lt_D, _hY_le, hw_le_Ncut, _⟩
  have hrp49 : ((2 * N : ℕ) : ℝ) ^ (490 / 1000 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (496 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)
  have hD_le_c : D_M3' N ≤ ChenBridge.chen10_D (2 * N) := by
    dsimp [D_M3', ChenBridge.chen10_D]
    exact Nat.floor_mono (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hrp49)
  have hwM3_w : w_M3' N ≤ ChenBridge.chen10_wM3 (2 * N) := by
    dsimp [w_M3', ChenBridge.chen10_wM3]
    exact Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hD_le_c) (by positivity))
  have hchoices : ∀ f ∈ ErdosStraus.BrunHooley.choices (bpS N).P (fun j => 2 * (bpS N).r j + 1),
      ErdosStraus.BrunHooley.selectedProduct f ≤ D_b N := by
    intro f hf
    have hexp : (bpS N).exp_bd = 29 := rfl
    have h1 : (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤
        (bpS N).Cfin * ((max 5 (Y_mid N) : ℕ) : ℝ) ^ 29 := hexp ▸ (bpS N).hprod_le f hf
    have hDb' : (bpS N).Cfin * ((max 5 (Y_mid N) : ℕ) : ℝ) ^ 29 ≤ (D_b N : ℝ) := by
      simpa only [Nat.cast_max, Nat.cast_ofNat] using hDb_bpS
    exact_mod_cast h1.trans hDb'
  have hm3_app := hm3_N (max 5 (Y_mid N)) (D_M3' N) (D_b N) (w_M3' N) (bpS N).ι (bpS N).P (bpS N).r
    rfl hY_le_wM3 hwM3_w (by omega) hD_le_c rfl
    (fun j p hp => let h := (bpS N).hprime j p hp; ⟨h.1, h.2.2.2, h.2.2.1, h.2.2.2⟩) (bpS N).hdisj hchoices (N_cut N) (2 * N) c θ hmin hc hLcut hNcut2N le_rfl
  have hfourier_eq : realFourier (winI N) (M3_sieved N c) θ =
      ((Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
          ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), if p ≡ c [MOD 18] then
            (∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
              if m * n = p + 2 then
                (ChenBridge.chen10_e3_a (2 * N) k m : ℂ) * (ChenBridge.chen10_e3_b (2 * N) c k n : ℂ) *
                ((ChenBridge.brunUpper (bpS N).P (fun q => if q ∣ p then 1 else 0) (bpS N).r *
                  ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
                    if d ∣ p then upperRosserWeight
                      (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d else 0 : ℝ) : ℂ)
              else 0) * Ex (θ * (p : ℝ))
          else 0 := by
    rw [realFourier, ← Finset.sum_subset hsub (fun p _ hpni => by
      rw [M3_sieved, if_neg (fun h => hpni h.1), Complex.ofReal_zero, zero_mul])]
    rw [Finset.mul_sum, hiI]
    let innerM : ℕ → ℕ → ℂ := fun k p =>
      ∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
        if m * n = p + 2 then
          (ChenBridge.chen10_e3_a (2 * N) k m : ℂ) * (ChenBridge.chen10_e3_b (2 * N) c k n : ℂ) *
          ((ChenBridge.brunUpper (bpS N).P (fun q => if q ∣ p then 1 else 0) (bpS N).r *
            ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
              if d ∣ p then upperRosserWeight
                (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d else 0 : ℝ) : ℂ)
        else 0
    have hpt_sum : ∑ p ∈ Finset.Ioc (N_cut N) (2 * N), (M3_sieved N c p : ℂ) * Ex (θ * (p : ℝ)) =
        ∑ p ∈ Finset.Ioc (N_cut N) (2 * N),
          ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
            if p ≡ c [MOD 18] then
              ((Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) : ℝ) : ℂ) * (innerM k p * Ex (θ * (p : ℝ)))
            else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [M3_sieved]
      by_cases h18 : p ≡ c [MOD 18]
      · rw [if_pos ⟨hp, h18⟩, M3_core]
        conv_lhs => arg 1; rw [Complex.ofReal_mul]
        have hsum_k : ((∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)),
              (∑ m ∈ Finset.Ioc 0 (2 * N), ∑ n ∈ Finset.Ioc 0 (2 * N),
                if m * n = p + 2 then ChenBridge.chen10_e3_a (2 * N) k m * ChenBridge.chen10_e3_b (2 * N) c k n else 0) *
              (B_U N p * ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
                if d ∣ p then upperRosserWeight
                  (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d else 0) : ℝ) : ℂ) =
            ∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)), innerM k p := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hb_eq : B_U N p = ChenBridge.brunUpper (bpS N).P (fun q => if q ∣ p then 1 else 0) (bpS N).r := rfl
          dsimp only [innerM]
          conv_lhs => rw [Complex.ofReal_mul]
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> simp [hb_eq]
        rw [hsum_k, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_pos h18, mul_assoc]
      · rw [if_neg (fun h => h18 h.2), Complex.ofReal_zero, zero_mul]
        exact (Finset.sum_eq_zero fun _ _ => if_neg h18).symm
    rw [hpt_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp [innerM]
  rw [hfourier_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  rw [abs_of_nonneg (mul_nonneg hlog2N_nn hmn_nn)]
  have hmn_le : modelNorm5 (z_chen N - 1) ≤ Cm * (Real.log (2 * (N : ℝ)) + 1) := by
    have hz2 : 2 ≤ z_chen N - 1 := by omega
    have hzl : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hz_le : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity) |>.le
      have hp1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)).trans_eq (Real.rpow_one _)
      have hcast : ((z_chen N - 1 : ℕ) : ℝ) = (z_chen N : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp
      linarith
    have hm1 := (hCm (z_chen N - 1) hz2).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hzl) hCm_pos.le)
    linarith [mul_nonneg hCm_pos.le zero_le_one]
  have hpref_le : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    have h1 : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
    have h2 : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) ≤
        (4 * Cm + 4) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      calc Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)
          ≤ (Real.log (2 * (N : ℝ)) + 1) * (Cm * (Real.log (2 * (N : ℝ)) + 1)) :=
            mul_le_mul h1 hmn_le hmn_nn (by linarith)
        _ = Cm * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
        _ ≤ (4 * Cm + 4) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by gcongr; linarith
    exact h2.trans hlog2N
  have hN_2N : (N : ℝ) ^ (1 - 56 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 56 / 1000000 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]) (by norm_num)
  calc (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) * ‖∑ k ∈ Finset.range (ChenBridge.chen10_e3_K (2 * N)), _‖
      ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 56 / 1000000 : ℝ) :=
        mul_le_mul hpref_le (hm3_app.trans hN_2N) (norm_nonneg _) (by positivity)
    _ = (2 * (N : ℝ)) ^ (1 / 1000000 + (1 - 56 / 1000000) : ℝ) := by
        rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < 2 * N))]
    _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * N)) (by norm_num)

private lemma ind_lt_Ptwo_iff_primes5 (N p : ℕ) (hP5 : 5 ≤ P_two N) :
    ind_lt 5 (P_two N) p = 1 ↔ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p := by
  have hiff : (∀ q ∈ (Finset.Ico 5 (P_two N)).filter Nat.Prime, ¬q ∣ p) ↔
      ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p := by
    simp only [primes5, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, and_imp]
    exact ⟨fun h r h5 hle hr => h r h5 (by omega) hr, fun h r h5 hlt hr => h r h5 (by omega) hr⟩
  unfold ind_lt
  split_ifs with hcond
  · exact ⟨fun _ => hiff.mp hcond, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by norm_num), fun h => absurd (hiff.mpr h) hcond⟩

private lemma B_U_cramer5_shift_P1 (N c k : ℕ) (θ : ℝ)
    (hN100 : 100 ≤ N) (hc : c ∈ R18) (hLk : N_cut N < k) (hk2N : k ≤ 2 * N)
    (hmin : ¬ChenBridge.IsMajorArc N θ)
    (hLcut : ChenBridge.L_cut N ≤ N_cut N)
    (hP5 : 5 ≤ P_two N) (hP_hi : (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ))
    (hY5 : 5 ≤ Y_mid N) (hDb_pos : 0 < D_b N) (hDb_ub : (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 10000 : ℝ))
    (hB_cond : ∀ d_b ∈ B_set N, 1 ≤ d_b ∧ d_b ≤ D_b N ∧
      ∀ r : ℕ, r ∣ d_b → Nat.Prime r → 5 ≤ r ∧ r < max 5 (Y_mid N))
    (hw_U_bnd : ∀ d_b ∈ B_set N, |w_U N d_b| ≤ 1)
    (hBU_eq : ∀ q : ℕ, 0 < q → B_U N q = ∑ d ∈ B_set N, if d ∣ q then w_U N d else 0)
    (hmin_p : ∀ (Db P₁ L U c s : ℕ) (B : Finset ℕ) (w : ℕ → ℝ) (θ : ℝ),
      ¬ChenBridge.IsMajorArc N θ → c ∈ R18 → s = 1 ∨ s = 3 →
      ChenBridge.L_cut N / 4 ≤ L → L ≤ U → s * U ≤ 2 * N + 2 →
      0 < Db → 5 ≤ P₁ → (Db : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) →
      (∀ d ∈ B, 1 ≤ d ∧ d ≤ Db ∧ ∀ q : ℕ, q ∣ d → Nat.Prime q → 5 ≤ q ∧ q < P₁) →
      (∀ d ∈ B, |w d| ≤ 1) →
      ‖∑ q ∈ Finset.Ioc L U, if Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18] then
        ((∑ d ∈ B, if d ∣ (s * q - 2) then w d else 0 : ℝ) : ℂ) * Ex (θ * ((s * q - 2 : ℕ) : ℝ)) else 0‖ ≤
        (N : ℝ) ^ (1 - 52 / 1000000 : ℝ)) :
    ‖∑ p ∈ Finset.Ioc (N_cut N) k,
        if p ≡ c [MOD 18] ∧ Nat.Prime ((p + 2) / sOf c) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
          ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
        else 0‖ ≤ (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) := by
  let s := sOf c
  have hs_cases : s = 1 ∨ s = 3 := by dsimp [s, sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hs_pos : 0 < s := by rcases hs_cases with h | h <;> omega
  have hs3 : s ≤ 3 := by rcases hs_cases with h | h <;> omega
  let L_q := (N_cut N + 2) / s
  let U_q := (k + 2) / s
  have hL_q_lo : ChenBridge.L_cut N / 4 ≤ L_q := by dsimp [L_q]; rcases hs_cases with h | h <;> rw [h] <;> omega
  have hLU_q : L_q ≤ U_q := Nat.div_le_div_right (by omega)
  have hsU_q : s * U_q ≤ 2 * N + 2 := (Nat.mul_div_le (k + 2) s).trans (by omega)
  have hP_le_Lq : P_two N ≤ L_q := by
    have hL_10 : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) / 2 ≤ (N_cut N : ℝ) := by
      have h1 : (2 * (N : ℝ)) ^ (99 / 100 : ℝ) - 1 < (ChenBridge.L_cut N : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (99 / 100 : ℝ))
        dsimp [ChenBridge.L_cut]
        linarith only [hlt]
      have h2 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) := by
        have : (200 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 200 ≤ 2 * N)
        have hle : (4 : ℝ) ^ (100 / 99 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h16 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
        have hp := Real.rpow_le_rpow (by positivity) (by linarith : (4 : ℝ) ^ (100 / 99 : ℝ) ≤ 2 * (N : ℝ)) (by norm_num : (0 : ℝ) ≤ 99 / 100)
        rwa [← Real.rpow_mul (by positivity), show (100 / 99 : ℝ) * (99 / 100 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
      have hL_r : (ChenBridge.L_cut N : ℝ) ≤ (N_cut N : ℝ) := by exact_mod_cast hLcut
      linarith
    have h4P_le : 4 * (P_two N : ℝ) ≤ (N_cut N : ℝ) := by
      have h1 : 8 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (99 / 100 : ℝ) / 2 := by
        have hgap : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (974 / 1000 : ℝ) := by
          have h200 : (200 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 200 ≤ 2 * N)
          have hsp : (16 : ℝ) ^ (1000 / 974 : ℝ) ≤ (16 : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have h54 : (16 : ℝ) ^ (5 / 4 : ℝ) = 32 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num
          have hp := Real.rpow_le_rpow (by positivity) (by linarith : (16 : ℝ) ^ (1000 / 974 : ℝ) ≤ 2 * (N : ℝ)) (by norm_num : (0 : ℝ) ≤ 974 / 1000)
          rwa [← Real.rpow_mul (by positivity), show (1000 / 974 : ℝ) * (974 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
        calc 8 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) = ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * 16) / 2 := by ring
          _ ≤ ((2 * (N : ℝ)) ^ (16 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (974 / 1000 : ℝ)) / 2 := by gcongr
          _ = (2 * (N : ℝ)) ^ (99 / 100 : ℝ) / 2 := by rw [← Real.rpow_add (by positivity)]; congr 2; norm_num
      linarith [hP_hi, hL_10]
    have h4Pn : 4 * P_two N ≤ N_cut N := by
      exact_mod_cast (show ((4 * P_two N : ℕ) : ℝ) ≤ (N_cut N : ℝ) by push_cast; exact h4P_le)
    dsimp [L_q]; rcases hs_cases with h | h <;> rw [h] <;> omega
  let S_p := (Finset.Ioc (N_cut N) k).filter (fun p =>
    p ≡ c [MOD 18] ∧ Nat.Prime ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2)
  let S_q := (Finset.Ioc L_q U_q).filter (fun q => Nat.Prime q ∧ (s * q - 2) ≡ c [MOD 18])
  rw [← Finset.sum_filter]
  have hbij : ∑ p ∈ S_p, ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) =
      ∑ q ∈ S_q, ((∑ d_b ∈ B_set N, if d_b ∣ (s * q - 2) then w_U N d_b else 0 : ℝ) : ℂ) *
        Ex (θ * ((s * q - 2 : ℕ) : ℝ)) := by
    refine Finset.sum_nbij' (fun p => (p + 2) / s) (fun q => s * q - 2) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hc18, hpr, _⟩
      have hpI' := Finset.mem_Ioc.mp hpI
      have hd_s : s * ((p + 2) / s) = p + 2 := (sOf_c_props c hc p hc18).1.symm
      have hq_lo : L_q < (p + 2) / s := by
        dsimp [L_q]; by_contra hle; push Not at hle
        have hm1 : s * ((p + 2) / s) ≤ s * ((N_cut N + 2) / s) := Nat.mul_le_mul_left s hle
        have hm2 := Nat.mul_div_le (N_cut N + 2) s
        omega
      have hback : s * ((p + 2) / s) - 2 = p := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_lo, Nat.div_le_div_right (by omega)⟩, hpr, hback.symm ▸ hc18⟩
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hpr, hc18⟩
      have hqI' := Finset.mem_Ioc.mp hqI
      have hq_gt_P : P_two N ≤ q := hP_le_Lq.trans hqI'.1.le
      have hsq_gt : N_cut N + 2 < s * q := by
        have h1 : N_cut N + 2 < s * (L_q + 1) := by dsimp [L_q]; rcases hs_cases with h | h <;> rw [h] <;> omega
        have h2 : s * (L_q + 1) ≤ s * q := Nat.mul_le_mul_left s hqI'.1; omega
      have hsq_le : s * q ≤ k + 2 := (Nat.mul_le_mul_left s hqI'.2).trans (Nat.mul_div_le (k + 2) s)
      have hpI : s * q - 2 ∈ Finset.Ioc (N_cut N) k := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hadd2 : (s * q - 2) + 2 = s * q := by omega
      have hdiv : ((s * q - 2) + 2) / s = q := by rw [hadd2, Nat.mul_div_cancel_left q hs_pos]
      have hrough : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ (s * q - 2) + 2 := by
        intro r hr hrd; have hrf := primes5_prime hr; rw [hadd2] at hrd
        rcases hrf.1.dvd_mul.mp hrd with hrs | hrq
        · have : r ≤ 3 := (Nat.le_of_dvd hs_pos hrs).trans hs3; omega
        · have := (Nat.prime_dvd_prime_iff_eq hrf.1 hpr).mp hrq; omega
      exact Finset.mem_filter.mpr ⟨hpI, hc18, hdiv.symm ▸ hpr, hrough⟩
    · intro p hp
      have hd_s : s * ((p + 2) / s) = p + 2 := (sOf_c_props c hc p (Finset.mem_filter.mp hp).2.1).1.symm
      omega
    · intro q hq
      have hqI' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      have hsq2 : 2 ≤ s * q := by have : P_two N ≤ q := hP_le_Lq.trans hqI'.1.le; nlinarith
      rw [Nat.sub_add_cancel hsq2, Nat.mul_div_cancel_left q hs_pos]
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hc18, _, hrough⟩
      have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hpI).1; omega
      have hd_s : s * ((p + 2) / s) = p + 2 := (sOf_c_props c hc p hc18).1.symm
      have hback : s * ((p + 2) / s) - 2 = p := by omega
      rw [(ind_lt_Ptwo_iff_primes5 N (p + 2) hP5).mpr hrough, mul_one, hBU_eq p hp_pos, hback]
  rw [show (Finset.Ioc (N_cut N) k).filter (fun p => p ≡ c [MOD 18] ∧ Nat.Prime ((p + 2) / s) ∧
      ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2) = S_p from rfl, hbij, Finset.sum_filter]
  exact hmin_p (D_b N) (max 5 (Y_mid N)) L_q U_q c s (B_set N) (w_U N) θ
    hmin hc hs_cases hL_q_lo hLU_q hsU_q hDb_pos (le_max_left _ _) hDb_ub hB_cond hw_U_bnd

private lemma B_U_cramer5_shift_P3_P4 (N c k : ℕ) (θ : ℝ)
    (hN100 : 100 ≤ N) (hc : c ∈ R18) (hLk : N_cut N < k) (hk2N : k ≤ 2 * N)
    (hP5 : 5 ≤ P_two N) (hY5 : 5 ≤ Y_mid N)
    (hBU_eq : ∀ q : ℕ, 0 < q → B_U N q = ∑ d ∈ B_set N, if d ∣ q then w_U N d else 0) :
    ‖∑ p ∈ Finset.Ioc (N_cut N) k,
        if p ≡ c [MOD 18] ∧ ¬Squarefree ((p + 2) / sOf c) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
          ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0‖ ≤
      (D_b N : ℝ) * (3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) ∧
    ‖∑ p ∈ Finset.Ioc (N_cut N) k,
        if 2 * N - 2 < p ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime ((p + 2) / sOf c) ∧
            Squarefree ((p + 2) / sOf c) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
          ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0‖ ≤
      2 * (D_b N : ℝ) := by
  let s := sOf c
  have hs_cases : s = 1 ∨ s = 3 := by dsimp [s, sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hBU_abs : ∀ q : ℕ, 0 < q → |B_U N q| ≤ (D_b N : ℝ) := fun q hq => abs_B_U_le N q (hBU_eq q hq) hY5
  constructor
  · let L_q3 := (N_cut N + 2) / s - 1
    let U_q3 := (k + 2) / s
    let badQ := (Finset.Ioc L_q3 U_q3).filter (fun n =>
      ¬Squarefree n ∧ Nat.Coprime n 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)
    have hU_le : U_q3 ≤ 2 * N + 2 := by dsimp [U_q3]; rcases hs_cases with h | h <;> rw [h] <;> omega
    have hbad_card : (badQ.card : ℝ) ≤ 3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) := by
      by_cases hLU : L_q3 ≤ U_q3
      · have hns_le := nonSquarefree_rough_card_le (P_two N) L_q3 U_q3 hP5 hLU
        have hsub_q : badQ ⊆ (Finset.Ioc L_q3 U_q3).filter (fun n =>
            ¬Squarefree n ∧ Nat.Coprime n 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n) := fun x hx => by
          simp only [badQ, Finset.mem_filter] at hx ⊢; exact hx
        have hc_b : (badQ.card : ℝ) ≤ ((U_q3 : ℝ) - (L_q3 : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (U_q3 : ℝ) :=
          (Nat.cast_le.mpr (Finset.card_le_card hsub_q)).trans hns_le
        have hq_le : (U_q3 : ℝ) ≤ 2 * (2 * (N : ℝ)) := by exact_mod_cast (hU_le.trans (by omega))
        have h1 : ((U_q3 : ℝ) - (L_q3 : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) ≤
            2 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ)) := by
          have hd : ((U_q3 : ℝ) - (L_q3 : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) ≤
              (2 * (2 * (N : ℝ))) / ((P_two N - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) L_q3]) (Nat.cast_nonneg _)
          linarith only [hd, show (2 * (2 * (N : ℝ))) / ((P_two N - 1 : ℕ) : ℝ) =
            2 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ)) by ring]
        have hsq : Real.sqrt (U_q3 : ℝ) ≤ 2 * Real.sqrt (2 * (N : ℝ)) := by
          have h4 := Real.sqrt_le_sqrt (hq_le.trans (by linarith [show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity] :
            2 * (2 * (N : ℝ)) ≤ 4 * (2 * (N : ℝ))))
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h4
          exact h4
        have hpos_rhs : 0 ≤ 2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)) := by positivity
        linarith only [hc_b, h1, hsq, hpos_rhs]
      · have he : badQ = ∅ := by dsimp [badQ]; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]
        rw [he, Finset.card_empty, Nat.cast_zero]; positivity
    let S_p3 := (Finset.Ioc (N_cut N) k).filter (fun p =>
      p ≡ c [MOD 18] ∧ ¬Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2)
    have hcard_p3 : S_p3.card ≤ badQ.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p + 2) / s) ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpI, hc18, hnsq, hrough⟩
        have hpI' := Finset.mem_Ioc.mp hpI
        have hsp := sOf_c_props c hc p hc18
        have hq_lo : L_q3 < (p + 2) / s := by
          have h1 : 1 ≤ (p + 2) / s := by rcases hs_cases with h | h <;> rw [h] <;> omega
          have h2 : (N_cut N + 2) / s ≤ (p + 2) / s := Nat.div_le_div_right (by omega)
          dsimp [L_q3]; omega
        have hrough_q : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ (p + 2) / s := fun r hr hrd =>
          hrough r hr (hrd.trans (Nat.div_dvd_of_dvd (by rcases hsp with ⟨he, _⟩; exact ⟨_, he⟩)))
        simp only [badQ, Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_Ioc.mpr ⟨hq_lo, Nat.div_le_div_right (by omega)⟩,
          hnsq, (coprime6_of_R18_strip hc hc18).1, hrough_q⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hd1 : s * ((p₁ + 2) / s) = p₁ + 2 := (sOf_c_props c hc p₁ (Finset.mem_filter.mp hp₁).2.1).1.symm
        have hd2 : s * ((p₂ + 2) / s) = p₂ + 2 := (sOf_c_props c hc p₂ (Finset.mem_filter.mp hp₂).2.1).1.symm
        dsimp only at heq
        have hsum : p₁ + 2 = p₂ + 2 := by
          calc p₁ + 2 = s * ((p₁ + 2) / s) := hd1.symm
            _ = s * ((p₂ + 2) / s) := by rw [heq]
            _ = p₂ + 2 := hd2
        omega
    rw [← Finset.sum_filter]
    refine (norm_sum_le _ _).trans ?_
    have hpt_le : ∀ p ∈ S_p3, ‖((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ))‖ ≤ (D_b N : ℝ) := by
      intro p hp
      have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one, abs_mul]
      have hBU := hBU_abs p (by omega)
      have hind_le : |ind_lt 5 (P_two N) (p + 2)| ≤ 1 := by unfold ind_lt; split_ifs <;> norm_num
      exact (mul_le_mul hBU hind_le (abs_nonneg _) (Nat.cast_nonneg _)).trans (by linarith)
    calc ∑ p ∈ S_p3, ‖_‖ ≤ ∑ _p ∈ S_p3, (D_b N : ℝ) := Finset.sum_le_sum hpt_le
      _ = (S_p3.card : ℝ) * (D_b N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (badQ.card : ℝ) * (D_b N : ℝ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_p3) (Nat.cast_nonneg _)
      _ = (D_b N : ℝ) * (badQ.card : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hbad_card (Nat.cast_nonneg _)
  · let S_p4 := (Finset.Ioc (N_cut N) k).filter (fun p => 2 * N - 2 < p)
    have hcard_p4 : S_p4.card ≤ 2 := by
      have hsub : S_p4 ⊆ Finset.Ioc (2 * N - 2) (2 * N) := fun p hp =>
        Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans hk2N⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
    refine (norm_sum_le _ _).trans ?_
    have hpt4 : ∀ p ∈ Finset.Ioc (N_cut N) k,
        ‖if 2 * N - 2 < p ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime ((p + 2) / s) ∧
            Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
          ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0‖ ≤
          if p ∈ S_p4 then (D_b N : ℝ) else 0 := by
      intro p hp
      have hpI := Finset.mem_Ioc.mp hp
      by_cases hgt : 2 * N - 2 < p
      · rw [if_pos (Finset.mem_filter.mpr ⟨hp, hgt⟩)]
        split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one, abs_mul]
          have hBU := hBU_abs p (by omega)
          have hind : |ind_lt 5 (P_two N) (p + 2)| ≤ 1 := by unfold ind_lt; split_ifs <;> norm_num
          exact (mul_le_mul hBU hind (abs_nonneg _) (Nat.cast_nonneg _)).trans (by linarith)
        · rw [norm_zero]; positivity
      · rw [if_neg (fun h => hgt (Finset.mem_filter.mp h).2), if_neg (fun h => hgt h.1), norm_zero]
    have hflt : (Finset.Ioc (N_cut N) k).filter (fun p => p ∈ S_p4) = S_p4 := by ext x; simp [S_p4]
    calc ∑ p ∈ Finset.Ioc (N_cut N) k, ‖_‖
        ≤ ∑ p ∈ Finset.Ioc (N_cut N) k, (if p ∈ S_p4 then (D_b N : ℝ) else 0) := Finset.sum_le_sum hpt4
      _ = ∑ _p ∈ S_p4, (D_b N : ℝ) := by rw [← Finset.sum_filter, hflt]
      _ = (S_p4.card : ℝ) * (D_b N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (D_b N : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_p4) (Nat.cast_nonneg _)

private lemma P_two_sq_bounds (N : ℕ) (hN100 : 100 ≤ N)
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N)
    (hPm1_low : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ ((P_two N - 1 : ℕ) : ℝ))
    (hP_hi : (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ))
    (hDb_ub : (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ))
    (hlog_pp' : 100 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ)) :
    (1 ≤ P_two N - 1 ∧ P_two N - 1 ≤ 2 * N / (P_two N - 1) ∧ 2 * N / (P_two N - 1) ≤ 2 * N) ∧
    (512 * (2 : ℝ) ^ 2 * (D_b N : ℝ) ^ 2 * ((((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2 ≤ 2 * (N : ℝ)) ∧
    (64 * (2 : ℝ) * (D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
      (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (N : ℝ)) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hA_lo' : 1 ≤ P_two N - 1 ∧ P_two N - 1 ≤ 2 * N / (P_two N - 1) ∧ 2 * N / (P_two N - 1) ≤ 2 * N := by
    have hP2_r : (P_two N : ℝ) * (P_two N : ℝ) ≤ 4 * (2 * (N : ℝ)) ^ (32 / 1000 : ℝ) := by
      have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hP_hi (by norm_num : (0 : ℝ) ≤ 2)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
        show (16 / 1000 : ℝ) * 2 = 32 / 1000 by norm_num, Real.rpow_two,
        show (2 : ℝ) ^ (2 : ℝ) = 4 by rw [Real.rpow_two]; norm_num] at hp
      exact hp.trans_eq' (sq (P_two N : ℝ))
    have h2N_r : 4 * (2 * (N : ℝ)) ^ (32 / 1000 : ℝ) ≤ 2 * (N : ℝ) := by
      have h4_le : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
        have : (16 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 16 ≤ 2 * N)
        have hp := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h16_4 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast (4 : ℝ) 2,
            ← Real.rpow_mul (by positivity)]; norm_num
        linarith
      calc 4 * (2 * (N : ℝ)) ^ (32 / 1000 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (32 / 1000 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 / 2 + 32 / 1000 : ℝ) := by rw [← Real.rpow_add (by positivity)]
        _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        _ = 2 * (N : ℝ) := Real.rpow_one _
    have hlt : P_two N * P_two N ≤ 2 * N := by
      exact_mod_cast (show ((P_two N * P_two N : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) by
        push_cast; linarith only [hP2_r, h2N_r])
    have h1 : (P_two N - 1) * (P_two N - 1) ≤ 2 * N := by nlinarith [Nat.sub_le (P_two N) 1]
    refine ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr h1, Nat.div_le_self _ _⟩
  have hDb2 : (D_b N : ℝ) ^ 2 ≤ (2 * (N : ℝ)) ^ (38 / 10000 : ℝ) := by
    have := Real.rpow_le_rpow (Nat.cast_nonneg _) hDb_ub (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul (by positivity), show (19 / 10000 : ℝ) * 2 = 38 / 10000 by norm_num, Real.rpow_two] at this
    exact this
  have h100 : (100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
    have hln1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith [Real.log_nonneg h2N1]
    have := one_le_pow₀ (n := 4) hln1
    linarith [hlog_pp']
  have hc4N : ((4 * N : ℕ) : ℝ) = 2 * (2 * (N : ℝ)) := by push_cast; ring
  have h512 : 512 * (2 : ℝ) ^ 2 * (D_b N : ℝ) ^ 2 * ((((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2 ≤ 2 * (N : ℝ) := by
    have h4pow : ((((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4) ^ 2 = ((4 * N : ℕ) : ℝ) ^ (112 / 100000 : ℝ) := by
      rw [← Real.rpow_natCast (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) 4, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
    rw [h4pow, hc4N, Real.mul_rpow (by norm_num) (by positivity)]
    have h2r : (2 : ℝ) ^ (112 / 100000 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (112 / 100000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have hgap : (4096 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
      have hp := Real.rpow_le_rpow (by positivity) h100 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (by positivity), Real.rpow_two] at hp
      have hle : (2 * (N : ℝ)) ^ (1 / 100000 * 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    have h4096 : 512 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (112 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by linarith
    calc _ = (512 * (2 : ℝ) ^ 2 * (2 : ℝ) ^ (112 / 100000 : ℝ)) * ((D_b N : ℝ) ^ 2 * (2 * (N : ℝ)) ^ (112 / 100000 : ℝ)) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) * ((2 * (N : ℝ)) ^ (38 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (112 / 100000 : ℝ)) := by gcongr
      _ = (2 * (N : ℝ)) ^ (1 / 100 + (38 / 10000 + 112 / 100000) : ℝ) := by rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      _ = 2 * (N : ℝ) := Real.rpow_one _
  have h64 : 64 * (2 : ℝ) * (D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
      (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 ≤ 2 * (N : ℝ) := by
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
    have h4pow : (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 4 = ((4 * N : ℕ) : ℝ) ^ (56 / 100000 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
    rw [h4pow, hc4N, Real.mul_rpow (by norm_num) (by positivity)]
    have h2r : (2 : ℝ) ^ (56 / 100000 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (56 / 100000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    have h256 : 64 * (2 : ℝ) * (2 : ℝ) ^ (56 / 100000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) := by
      have hp2 := Real.rpow_le_rpow (by positivity) h100 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← Real.rpow_mul (by positivity), Real.rpow_two] at hp2
      have hle : (2 * (N : ℝ)) ^ (1 / 100000 * 2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      linarith
    calc _ = (64 * (2 : ℝ) * (2 : ℝ) ^ (56 / 100000 : ℝ)) *
            ((D_b N : ℝ) ^ 2 * min ((2 * N / (P_two N - 1) : ℕ) : ℝ) ((2 * N / (P_two N - 1) : ℕ) : ℝ) *
              (2 * (N : ℝ)) ^ (56 / 100000 : ℝ)) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 100 : ℝ) * ((2 * (N : ℝ)) ^ (38 / 10000 : ℝ) *
            (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (56 / 100000 : ℝ)) := by gcongr
      _ = (2 * (N : ℝ)) ^ (1 / 100 + (38 / 10000 + 984 / 1000 + 56 / 100000) : ℝ) := by
          rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      _ ≤ (2 * (N : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      _ = 2 * (N : ℝ) := Real.rpow_one _
  exact ⟨hA_lo', h512, h64⟩

private def isRoughSqf (N q₀ : ℕ) : Prop :=
  1 < q₀ ∧ Nat.Coprime q₀ 6 ∧ Squarefree q₀ ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ q₀

private noncomputable def aBilS (N s m₀ : ℕ) : ℂ :=
  haveI : DecidablePred (isRoughSqf N) := fun _ => Classical.propDecidable _
  if s ∣ m₀ ∧ isRoughSqf N (m₀ / s) then
    ((1 / (((m₀ / s).primeFactors.card : ℝ) + 1) : ℝ) : ℂ)
  else 0

private noncomputable def pairCoeffS (N s p : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
    ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      if m * n = p + 2 then aBilS N s m * (if Nat.Prime n then 1 else 0) else 0

private lemma pairCoeffS_zero_of_bad (N c p : ℕ)
    (hc : c ∈ R18) (hc18 : p ≡ c [MOD 18]) (hP5 : 5 ≤ P_two N)
    (hfail : ¬Nat.Prime ((p + 2) / sOf c) → (∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2) → False) :
    pairCoeffS N (sOf c) p = 0 := by
  let s := sOf c
  have hs_cases : s = 1 ∨ s = 3 := by dsimp [s, sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hs_pos : 0 < s := by rcases hs_cases with h | h <;> omega
  have hs3 : s ≤ 3 := by rcases hs_cases with h | h <;> omega
  have hsq : s * ((p + 2) / s) = p + 2 := (sOf_c_props c hc p hc18).1.symm
  dsimp only [pairCoeffS]
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
  by_cases hmn : m * n = p + 2
  · rw [if_pos hmn]
    by_cases ha0 : aBilS N s m = 0
    · have ha0' : aBilS N (sOf c) m = 0 := ha0
      rw [ha0', zero_mul]
    · by_cases hnpr : Nat.Prime n
      · have ha_cond : s ∣ m ∧ isRoughSqf N (m / s) := by
          by_contra hc'; dsimp [aBilS] at ha0; rw [if_neg hc'] at ha0; exact ha0 rfl
        have hn_ge : P_two N ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hmul_q : (m / s) * n = (p + 2) / s := by
          have h1 : s * ((m / s) * n) = s * ((p + 2) / s) := by
            calc s * ((m / s) * n) = (s * (m / s)) * n := by ring
              _ = m * n := by rw [Nat.mul_div_cancel' ha_cond.1]
              _ = p + 2 := hmn
              _ = s * ((p + 2) / s) := hsq.symm
          exact Nat.eq_of_mul_eq_mul_left hs_pos h1
        have hnot_pr : ¬Nat.Prime ((p + 2) / s) := by
          rw [← hmul_q]; exact Nat.not_prime_mul ha_cond.2.1.ne' (by omega)
        have hrough_p : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 := by
          intro r hr hrd; have hrf := primes5_prime hr; rw [← hsq] at hrd
          have hr_q : r ∣ (p + 2) / s := by
            rcases hrf.1.dvd_mul.mp hrd with hrs | hrq
            · have : r ≤ 3 := (Nat.le_of_dvd hs_pos hrs).trans hs3; omega
            · exact hrq
          rw [← hmul_q] at hr_q
          rcases hrf.1.dvd_mul.mp hr_q with hrm | hrn
          · exact ha_cond.2.2.2.2 r hr hrm
          · have := (Nat.prime_dvd_prime_iff_eq hrf.1 hnpr).mp hrn; omega
        exact False.elim (hfail hnot_pr hrough_p)
      · rw [if_neg hnpr, mul_zero]
  · rw [if_neg hmn]

private lemma pairCoeffS_eq_one_of_sqf (N c p : ℕ)
    (hc : c ∈ R18) (hc18 : p ≡ c [MOD 18]) (hP5 : 5 ≤ P_two N)
    (hq_gt1 : 1 < (p + 2) / sOf c) (hp2_le2N : p + 2 ≤ 2 * N)
    (hpr : ¬Nat.Prime ((p + 2) / sOf c))
    (hsqf : Squarefree ((p + 2) / sOf c))
    (hrough : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2) :
    pairCoeffS N (sOf c) p = 1 := by
  let s := sOf c
  let q := (p + 2) / s
  have hs_cases : s = 1 ∨ s = 3 := by dsimp [s, sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hs_pos : 0 < s := by rcases hs_cases with h | h <;> omega
  have hs3 : s ≤ 3 := by rcases hs_cases with h | h <;> omega
  have hsq : s * ((p + 2) / s) = p + 2 := (sOf_c_props c hc p hc18).1.symm
  have hq_cop6 : Nat.Coprime q 6 := (coprime6_of_R18_strip hc hc18).1
  have hrough_q : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ q := fun r hr hrd =>
    hrough r hr (by rw [← hsq]; exact dvd_mul_of_dvd_right hrd s)
  have hq_pos : 0 < q := by dsimp [q] at *; rcases hs_cases with h | h <;> rw [h] at hsq ⊢ <;> omega
  have hpf_ne : q.primeFactors.Nonempty :=
    ⟨q.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hq_gt1.ne', Nat.minFac_dvd q, hq_pos.ne'⟩⟩
  have hpf_card_pos : 0 < q.primeFactors.card := Finset.Nonempty.card_pos hpf_ne
  have hinner : ∀ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      (∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        if m * n = p + 2 then aBilS N s m * (if Nat.Prime n then 1 else 0) else 0) =
      if n ∈ q.primeFactors then ((1 / (q.primeFactors.card : ℝ) : ℝ) : ℂ) else 0 := by
    intro n hn
    have hnI := Finset.mem_Ioc.mp hn
    by_cases hnq : n ∈ q.primeFactors
    · have hnpr := (Nat.mem_primeFactors.mp hnq).1
      have hndvd := (Nat.mem_primeFactors.mp hnq).2.1
      have hqn_gt1 : 1 < q / n := by
        by_contra hle
        have hpos_qn : 0 < q / n := Nat.div_pos (Nat.le_of_dvd hq_pos hndvd) hnpr.pos
        have hq1 : q / n = 1 := by omega
        have hqnp : ¬Nat.Prime q := hpr
        exact absurd (by rw [← Nat.mul_div_cancel' hndvd, hq1, mul_one]; exact hnpr) hqnp
      have hqn_rough : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ q / n := fun r hr hrd =>
        hrough_q r hr (hrd.trans (Nat.div_dvd_of_dvd hndvd))
      have hqn_cop6 : Nat.Coprime (q / n) 6 := hq_cop6.coprime_dvd_left (Nat.div_dvd_of_dvd hndvd)
      have hqn_geP : P_two N ≤ q / n := by
        obtain ⟨r, hr⟩ := Nat.exists_prime_and_dvd (by omega : q / n ≠ 1)
        have hr5 : 5 ≤ r := by
          by_contra hlt
          have hr23 : r = 2 ∨ r = 3 ∨ r = 4 := by have := hr.1.two_le; omega
          rcases hr23 with rfl | rfl | rfl
          · have h2d := Nat.dvd_gcd hr.2 (by decide : 2 ∣ 6); rw [hqn_cop6.gcd_eq_one] at h2d; norm_num at h2d
          · have h3d := Nat.dvd_gcd hr.2 (by decide : 3 ∣ 6); rw [hqn_cop6.gcd_eq_one] at h3d; norm_num at h3d
          · exact absurd hr.1 (by decide)
        have hr_geP : P_two N ≤ r := by
          by_contra hrlt; exact hqn_rough r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr5, by omega⟩, hr.1⟩) hr.2
        exact hr_geP.trans (Nat.le_of_dvd (by omega) hr.2)
      let m₀ := s * (q / n)
      have hm_n : m₀ * n = p + 2 := by dsimp [m₀]; rw [mul_assoc, Nat.div_mul_cancel hndvd, hsq]
      have hm₀_mem : m₀ ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)) := by
        refine Finset.mem_Ioc.mpr ⟨Nat.lt_of_lt_of_le (by omega : P_two N - 1 < P_two N)
          (hqn_geP.trans (Nat.le_mul_of_pos_left (q / n) hs_pos)), ?_⟩
        rw [Nat.le_div_iff_mul_le (by omega : 0 < P_two N - 1)]
        have hnm : m₀ * (P_two N - 1) ≤ m₀ * n := Nat.mul_le_mul_left m₀ (by omega)
        omega
      rw [if_pos hnq, Finset.sum_eq_single m₀]
      · rw [if_pos hm_n, if_pos hnpr, mul_one]
        have hdiv_s : m₀ / s = q / n := Nat.mul_div_cancel_left _ hs_pos
        have hsqf_qn : Squarefree (q / n) := hsqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hndvd)
        have har : isRoughSqf N (m₀ / s) := by rw [hdiv_s]; exact ⟨hqn_gt1, hqn_cop6, hsqf_qn, hqn_rough⟩
        have ha_val : aBilS N s m₀ = ((1 / (((q / n).primeFactors.card : ℝ) + 1) : ℝ) : ℂ) := by
          dsimp [aBilS]; rw [if_pos ⟨dvd_mul_right s _, har⟩, hdiv_s]
        have hcard_eq : (q / n).primeFactors.card + 1 = q.primeFactors.card := by
          have hnot_dvd_qn : ¬n ∣ q / n := fun h2 => by
            obtain ⟨t, ht⟩ := h2
            have hnsq : n * n ∣ q := ⟨t, by calc q = n * (q / n) := (Nat.mul_div_cancel' hndvd).symm
              _ = n * (n * t) := by rw [ht]
              _ = n * n * t := by ring⟩
            exact hnpr.not_isUnit (hsqf n hnsq)
          have hpf_qn : q.primeFactors = insert n (q / n).primeFactors := by
            ext r; simp only [Nat.mem_primeFactors, Finset.mem_insert]
            constructor
            · rintro ⟨hrpr, hrd, _⟩
              by_cases hrn : r = n
              · exact Or.inl hrn
              · right; refine ⟨hrpr, ?_, by omega⟩
                have hrd2 : r ∣ n * (q / n) := by rwa [Nat.mul_div_cancel' hndvd]
                rcases hrpr.dvd_mul.mp hrd2 with hrn' | hrqn
                · exact absurd ((Nat.prime_dvd_prime_iff_eq hrpr hnpr).mp hrn') hrn
                · exact hrqn
            · rintro (rfl | ⟨hrpr, hrd, _⟩)
              · exact ⟨hnpr, hndvd, hq_pos.ne'⟩
              · exact ⟨hrpr, hrd.trans (Nat.div_dvd_of_dvd hndvd), hq_pos.ne'⟩
          rw [hpf_qn, Finset.card_insert_of_notMem (fun hn2 => hnot_dvd_qn (Nat.mem_primeFactors.mp hn2).2.1)]
        rw [ha_val, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, hcard_eq]
      · intro m' _ hmne
        rw [if_neg (fun h => hmne (Nat.eq_of_mul_eq_mul_right hnpr.pos (h.trans hm_n.symm)))]
      · intro hno; exact absurd hm₀_mem hno
    · rw [if_neg hnq]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmn : m * n = p + 2
      · rw [if_pos hmn]
        by_cases hnp : Nat.Prime n
        · have hndvd_p2 : n ∣ s * q := by rw [hsq, ← hmn]; exact dvd_mul_left n m
          have hndvd_q : n ∣ q := by
            rcases hnp.dvd_mul.mp hndvd_p2 with hns | hnq'
            · have : n ≤ 3 := (Nat.le_of_dvd hs_pos hns).trans hs3; omega
            · exact hnq'
          exact absurd (Nat.mem_primeFactors.mpr ⟨hnp, hndvd_q, hq_pos.ne'⟩) hnq
        · rw [if_neg hnp, mul_zero]
      · rw [if_neg hmn]
  dsimp only [pairCoeffS]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun n hn => hinner n hn]
  have hsub_pf : q.primeFactors ⊆ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)) := by
    intro n hn
    have hnpr := (Nat.mem_primeFactors.mp hn).1
    have hndvd := (Nat.mem_primeFactors.mp hn).2.1
    have hn5 : 5 ≤ n := by
      by_contra hlt
      have : n = 2 ∨ n = 3 ∨ n = 4 := by have := hnpr.two_le; omega
      rcases this with rfl | rfl | rfl
      · have h2d := Nat.dvd_gcd hndvd (by decide : 2 ∣ 6); rw [hq_cop6.gcd_eq_one] at h2d; norm_num at h2d
      · have h3d := Nat.dvd_gcd hndvd (by decide : 3 ∣ 6); rw [hq_cop6.gcd_eq_one] at h3d; norm_num at h3d
      · exact absurd hnpr (by decide)
    have hn_geP : P_two N ≤ n := by
      by_contra hlt; exact hrough_q n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn5, by omega⟩, hnpr⟩) hndvd
    have hqn_gt1 : 1 < q / n := by
      by_contra hle
      have hpos_qn : 0 < q / n := Nat.div_pos (Nat.le_of_dvd hq_pos hndvd) hnpr.pos
      have hq1 : q / n = 1 := by omega
      have hqnp : ¬Nat.Prime q := hpr
      exact absurd (by rw [← Nat.mul_div_cancel' hndvd, hq1, mul_one]; exact hnpr) hqnp
    have hqn_geP : P_two N ≤ q / n := by
      obtain ⟨r, hr⟩ := Nat.exists_prime_and_dvd (by omega : q / n ≠ 1)
      have hrd : r ∣ q := hr.2.trans (Nat.div_dvd_of_dvd hndvd)
      have hr5 : 5 ≤ r := by
        by_contra hlt
        have : r = 2 ∨ r = 3 ∨ r = 4 := by have := hr.1.two_le; omega
        rcases this with rfl | rfl | rfl
        · have h2d := Nat.dvd_gcd hrd (by decide : 2 ∣ 6); rw [hq_cop6.gcd_eq_one] at h2d; norm_num at h2d
        · have h3d := Nat.dvd_gcd hrd (by decide : 3 ∣ 6); rw [hq_cop6.gcd_eq_one] at h3d; norm_num at h3d
        · exact absurd hr.1 (by decide)
      have hr_geP : P_two N ≤ r := by
        by_contra hrlt; exact hrough_q r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr5, by omega⟩, hr.1⟩) hrd
      exact hr_geP.trans (Nat.le_of_dvd (by omega) hr.2)
    refine Finset.mem_Ioc.mpr ⟨by omega, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega : 0 < P_two N - 1)]
    have hn_qn : n * (P_two N - 1) ≤ n * (q / n) := Nat.mul_le_mul_left n (by omega)
    have hmul_le : n * (q / n) ≤ 2 * N := by
      rw [Nat.mul_div_cancel' hndvd]
      calc q ≤ s * q := Nat.le_mul_of_pos_left q hs_pos
        _ = p + 2 := hsq
        _ ≤ 2 * N := hp2_le2N
    omega
  rw [← Finset.sum_filter, show (Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1))).filter
      (fun n => n ∈ q.primeFactors) = q.primeFactors by
        ext n; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub_pf h]
  rw [Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  have hc0 : (q.primeFactors.card : ℝ) ≠ 0 := by exact_mod_cast hpf_card_pos.ne'
  rw [show (q.primeFactors.card : ℝ) * (1 / (q.primeFactors.card : ℝ)) = 1 by field_simp, Complex.ofReal_one]

private lemma pairCoeffS_norm_le (N c p : ℕ)
    (hc : c ∈ R18) (hc18 : p ≡ c [MOD 18]) (hP5 : 5 ≤ P_two N) (hp2_le2N : p + 2 ≤ 2 * N) :
    ‖pairCoeffS N (sOf c) p‖ ≤ (Nat.log 2 (2 * N) : ℝ) + 1 := by
  let s := sOf c
  let q := (p + 2) / s
  have hs_cases : s = 1 ∨ s = 3 := by dsimp [s, sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hs_pos : 0 < s := by rcases hs_cases with h | h <;> omega
  have hs3 : s ≤ 3 := by rcases hs_cases with h | h <;> omega
  have hsq : s * ((p + 2) / s) = p + 2 := (sOf_c_props c hc p hc18).1.symm
  have hq_pos : 0 < q := by dsimp [q]; rcases hs_cases with h | h <;> rw [h] at hsq ⊢ <;> omega
  have hq_le2N : q ≤ 2 * N := (Nat.div_le_self _ _).trans hp2_le2N
  have hinner_le : ∀ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      ‖∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        if m * n = p + 2 then aBilS N s m * (if Nat.Prime n then 1 else 0) else 0‖ ≤
      if n ∈ q.primeFactors then (1 : ℝ) else 0 := by
    intro n hn
    have hnI := Finset.mem_Ioc.mp hn
    by_cases hnq : n ∈ q.primeFactors
    · rw [if_pos hnq]
      by_cases hex : ∃ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)), m * n = p + 2
      · obtain ⟨m, hm, hmn⟩ := hex
        rw [Finset.sum_eq_single m]
        · rw [if_pos hmn, norm_mul]
          have ha1 : ‖aBilS N s m‖ ≤ 1 := by
            by_cases hcond : s ∣ m ∧ isRoughSqf N (m / s)
            · simp only [aBilS, if_pos hcond, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by positivity : 0 ≤ 1 / (((m / s).primeFactors.card : ℝ) + 1))]
              exact div_le_one_of_le₀ (by linarith only [show (0 : ℝ) ≤ ((m / s).primeFactors.card : ℝ) from Nat.cast_nonneg _]) (by positivity)
            · simp [aBilS, hcond]
          have hb1 : ‖(if Nat.Prime n then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
          exact (mul_le_mul ha1 hb1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · intro m' _ hmne
          rw [if_neg (fun h => hmne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) (h.trans hmn.symm)))]
        · intro hno; exact absurd hm hno
      · push Not at hex
        rw [Finset.sum_eq_zero (fun m hm => if_neg (hex m hm)), norm_zero]
        exact zero_le_one
    · rw [if_neg hnq, Finset.sum_eq_zero]
      · simp
      · intro m _
        by_cases hmn : m * n = p + 2
        · rw [if_pos hmn]
          by_cases hnp : Nat.Prime n
          · have hndvd_p2 : n ∣ s * q := by rw [hsq, ← hmn]; exact dvd_mul_left n m
            have hndvd_q : n ∣ q := by
              rcases hnp.dvd_mul.mp hndvd_p2 with hns | hnq'
              · have : n ≤ 3 := (Nat.le_of_dvd hs_pos hns).trans hs3; omega
              · exact hnq'
            exact absurd (Nat.mem_primeFactors.mpr ⟨hnp, hndvd_q, hq_pos.ne'⟩) hnq
          · rw [if_neg hnp, mul_zero]
        · rw [if_neg hmn]
  have hcard_log : q.primeFactors.card ≤ Nat.log 2 (2 * N) := by
    have hpow2 : 2 ^ q.primeFactors.card ≤ 2 * N := by
      have h1 : 2 ^ q.primeFactors.card ≤ q.primeFactors.prod id := by
        simpa [Finset.prod_const] using
          Finset.prod_le_prod' (s := q.primeFactors) (fun r hr => (Nat.mem_primeFactors.mp hr).1.two_le)
      exact h1.trans ((Nat.le_of_dvd hq_pos (Nat.prod_primeFactors_dvd q)).trans hq_le2N)
    have hlt2 := hpow2.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * N))
    exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2)
  dsimp only [pairCoeffS]
  rw [Finset.sum_comm]
  calc ‖∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)), _‖
      ≤ ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          ‖∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
            if m * n = p + 2 then aBilS N s m * (if Nat.Prime n then 1 else 0) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          if n ∈ q.primeFactors then (1 : ℝ) else 0 := Finset.sum_le_sum hinner_le
    _ = (((Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1))).filter
          (fun n => n ∈ q.primeFactors)).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (q.primeFactors.card : ℝ) := by
          have hsub_pf2 : (Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1))).filter
              (fun n => n ∈ q.primeFactors) ⊆ q.primeFactors := fun x hx => (Finset.mem_filter.mp hx).2
          exact_mod_cast Finset.card_le_card hsub_pf2
    _ ≤ (Nat.log 2 (2 * N) : ℝ) + 1 := by
          have : (q.primeFactors.card : ℝ) ≤ (Nat.log 2 (2 * N) : ℝ) := by exact_mod_cast hcard_log
          linarith

private lemma B_U_cramer5_shift_P2_bil (N c k : ℕ) (θ : ℝ)
    (hN100 : 100 ≤ N) (hc : c ∈ R18) (hLk : N_cut N < k) (hk2N : k ≤ 2 * N)
    (hmin : ¬ChenBridge.IsMajorArc N θ)
    (hP5 : 5 ≤ P_two N) (hP16 : 16 ≤ P_two N)
    (hPm1_low : (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) ≤ ((P_two N - 1 : ℕ) : ℝ))
    (hP_hi : (P_two N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ))
    (hA_lo_bnd : 32 * (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ))
    (hY5 : 5 ≤ Y_mid N) (hDb_pos : 0 < D_b N) (hDb_ub : (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ))
    (hB_cond : ∀ d_b ∈ B_set N, 1 ≤ d_b ∧ d_b ≤ D_b N ∧
      ∀ r : ℕ, r ∣ d_b → Nat.Prime r → 5 ≤ r ∧ r < max 5 (Y_mid N))
    (hw_U_bnd : ∀ d_b ∈ B_set N, |w_U N d_b| ≤ 1)
    (hBU_eq : ∀ q : ℕ, 0 < q → B_U N q = ∑ d ∈ B_set N, if d ∣ q then w_U N d else 0)
    (hlog_pp' : 100 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ))
    (hbil : ∀ (D_ros D_b P₁ L_low U_hi A_lo A_hi B_lo B_hi c : ℕ)
      (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
      (P1_set B_set P_prime_set : Finset ℕ) (w_b sign_ros : ℕ → ℝ) (α A_max B_max : ℝ),
      ¬ChenBridge.IsMajorArc N α → c ∈ R18 →
      1 ≤ A_lo → A_lo ≤ A_hi → A_hi ≤ 2 * N →
      1 ≤ B_lo → B_lo ≤ B_hi → B_hi ≤ 2 * N →
      U_hi ≤ 2 * N →
      32 * (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ (A_lo : ℝ) →
      32 * (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ (B_lo : ℝ) →
      0 < D_ros → 0 < D_b → 5 ≤ P₁ →
      D_ros ≤ 2 * N → D_ros * D_b ≤ 2 * N →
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
      (∀ p ∈ P_prime_set, Nat.Prime p ∧ P₁ ≤ p ∧
        (if use_p1 = true then ∀ p₁ ∈ P1_set, p < p₁ else True)) →
      (∀ s ∈ P_prime_set.powerset, ∀ p₁ ∈ P1_set, s.prod id < cap p₁ →
        (let ps := s.sort (fun x1 x2 => x1 ≥ x2)
         ∀ i < ps.length, activeStep i = true → (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 < cap p₁) →
        s.card ≤ 0 ∧ ChenBridge.capacity id (cap p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2))) →
      ∀ (a b : ℕ → ℂ),
        (∀ m ∈ Finset.Ioc A_lo A_hi, ‖a m‖ ≤ A_max) →
        (∀ n ∈ Finset.Ioc B_lo B_hi, ‖b n‖ ≤ B_max) →
        ‖∑ m ∈ Finset.Ioc A_lo A_hi, ∑ n ∈ Finset.Ioc B_lo B_hi,
          if L_low < m * n ∧ m * n ≤ U_hi ∧ Nat.ModEq 18 (m * n - 2) c then
            a m * b n *
              (ChenBridge.rosserSieveVal use_p1 activeStep cap P1_set B_set P_prime_set w_b sign_ros (m * n - 2) : ℂ) *
              Ex (α * ((m * n - 2 : ℕ) : ℝ))
          else 0‖ ≤
          324 * A_max * B_max * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ)) :
    ‖∑ p ∈ Finset.Ioc (N_cut N) (min k (2 * N - 2)),
        if p ≡ c [MOD 18] then
          pairCoeffS N (sOf c) p * (B_U N p : ℂ) * Ex (θ * (p : ℝ))
        else 0‖ ≤ 324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  obtain ⟨hA_lo', h512, h64⟩ := P_two_sq_bounds N hN100 hP5 hP16 hPm1_low hP_hi hDb_ub hlog_pp'
  let k' := min k (2 * N - 2)
  let s := sOf c
  let S_bil := ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
    ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      if N_cut N + 2 < m * n ∧ m * n ≤ k' + 2 ∧ Nat.ModEq 18 (m * n - 2) c then
        aBilS N s m * (if Nat.Prime n then (1 : ℂ) else 0) *
          (ChenBridge.rosserSieveVal false (fun _ => false) (fun _ => 2) {1} (B_set N) ∅
            (w_U N) (fun t => if Even t then 1 else -1) (m * n - 2) : ℂ) *
          Ex (θ * ((m * n - 2 : ℕ) : ℝ))
      else 0
  have hDb_le_N : D_b N ≤ N := by
    have hr_le : (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) ≤ (N : ℝ) := by
      have h100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      have h2N_half : (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have hsq : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
        nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * (N : ℝ)) (1 / 2 : ℝ),
          show ((2 * (N : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = 2 * (N : ℝ) by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num]
      exact h2N_half.trans hsq
    exact_mod_cast hDb_ub.trans hr_le
  have hbil_raw := hbil 2 (D_b N) (max 5 (Y_mid N)) (N_cut N + 2) (k' + 2)
    (P_two N - 1) (2 * N / (P_two N - 1)) (P_two N - 1) (2 * N / (P_two N - 1)) c
    false (fun _ => false) (fun _ => 2) {1} (B_set N) ∅ (w_U N) (fun t => if Even t then 1 else -1)
    θ 1 1 hmin hc hA_lo'.1 hA_lo'.2.1 hA_lo'.2.2 hA_lo'.1 hA_lo'.2.1 hA_lo'.2.2 (by omega)
    hA_lo_bnd hA_lo_bnd (by omega) hDb_pos (le_max_left _ _) (by omega) (by omega) h512 h64
    zero_le_one zero_le_one rfl hB_cond hw_U_bnd
    (fun _ => by split_ifs <;> norm_num)
    (fun p1 hp1 => by rw [Finset.mem_singleton] at hp1; subst hp1; simp)
    (fun _ hp => by simp at hp)
    (fun s0 hs0 p1 hp1 _ _ => by
      rw [Finset.powerset_empty, Finset.mem_singleton] at hs0; subst hs0
      rw [Finset.mem_singleton] at hp1; subst hp1
      simp [ChenBridge.capacity])
    (aBilS N s) (fun n => if Nat.Prime n then 1 else 0)
    (fun m _ => by
      by_cases hcond : s ∣ m ∧ isRoughSqf N (m / s)
      · simp only [aBilS, if_pos hcond, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ 1 / (((m / s).primeFactors.card : ℝ) + 1))]
        exact div_le_one_of_le₀ (by linarith only [show (0 : ℝ) ≤ ((m / s).primeFactors.card : ℝ) from Nat.cast_nonneg _]) (by positivity)
      · simp [aBilS, hcond])
    (fun n _ => by split_ifs <;> simp)
  have hbil_app : ‖S_bil‖ ≤ 324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) := by
    simpa only [mul_one, S_bil] using hbil_raw
  have hros_eq : ∀ p : ℕ, 0 < p →
      ChenBridge.rosserSieveVal false (fun _ => false) (fun _ => 2) {1} (B_set N) ∅
        (w_U N) (fun t => if Even t then 1 else -1) p = B_U N p := fun p hp => by
    rw [hBU_eq p hp, ChenBridge.rosserSieveVal]
    simp [Finset.powerset_empty]
  have hS1 : S_bil = ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
        ∑ p ∈ Finset.Ioc (N_cut N) k',
          if m * n = p + 2 ∧ p ≡ c [MOD 18] then
            aBilS N s m * (if Nat.Prime n then (1 : ℂ) else 0) * (B_U N p : ℂ) * Ex (θ * (p : ℝ))
          else 0 := by
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    have hm1 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hn1 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hmn4 : 4 ≤ m * n := by nlinarith
    by_cases hcond : N_cut N + 2 < m * n ∧ m * n ≤ k' + 2 ∧ Nat.ModEq 18 (m * n - 2) c
    · have hp_mem : m * n - 2 ∈ Finset.Ioc (N_cut N) k' := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      rw [if_pos hcond, Finset.sum_eq_single (m * n - 2)]
      · rw [if_pos (show m * n = (m * n - 2) + 2 ∧ (m * n - 2) ≡ c [MOD 18] from ⟨by omega, hcond.2.2⟩),
          hros_eq _ (by omega)]
      · intro p _ hne
        rw [if_neg (show ¬(m * n = p + 2 ∧ p ≡ c [MOD 18]) from fun h => hne (by omega))]
      · intro hnot; exact absurd hp_mem hnot
    · rw [if_neg hcond]; symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpI := Finset.mem_Ioc.mp hp
      rw [if_neg (show ¬(m * n = p + 2 ∧ p ≡ c [MOD 18]) from fun h =>
        hcond ⟨by omega, by omega, by have hmnc : m * n - 2 = p := (by omega); rw [hmnc]; exact h.2⟩)]
  have hS2 : S_bil = ∑ m ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
      ∑ p ∈ Finset.Ioc (N_cut N) k',
        ∑ n ∈ Finset.Ioc (P_two N - 1) (2 * N / (P_two N - 1)),
          if m * n = p + 2 ∧ p ≡ c [MOD 18] then
            aBilS N s m * (if Nat.Prime n then (1 : ℂ) else 0) * (B_U N p : ℂ) * Ex (θ * (p : ℝ))
          else 0 := by rw [hS1]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hSbil_rew : S_bil = ∑ p ∈ Finset.Ioc (N_cut N) k',
      if p ≡ c [MOD 18] then pairCoeffS N s p * (B_U N p : ℂ) * Ex (θ * (p : ℝ)) else 0 := by
    rw [hS2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [pairCoeffS]
    by_cases hc18 : p ≡ c [MOD 18]
    · rw [if_pos hc18, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hmn : m * n = p + 2
      · rw [if_pos hmn, if_pos ⟨hmn, hc18⟩]
      · rw [if_neg hmn, if_neg (fun h => hmn h.1)]; ring
    · rw [if_neg hc18]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
      rw [if_neg (fun h => hc18 h.2)]
  rwa [← hSbil_rew]

private lemma B_U_cramer5_shift_P2_diff (N c k : ℕ) (θ : ℝ)
    (hN100 : 100 ≤ N) (hc : c ∈ R18) (hLk : N_cut N < k) (hk2N : k ≤ 2 * N)
    (hP5 : 5 ≤ P_two N) (hPNcut : P_two N ≤ N_cut N) (hY5 : 5 ≤ Y_mid N)
    (hBU_eq : ∀ q : ℕ, 0 < q → B_U N q = ∑ d ∈ B_set N, if d ∣ q then w_U N d else 0) :
    ‖(∑ p ∈ Finset.Ioc (N_cut N) k,
        if p ≤ 2 * N - 2 ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime ((p + 2) / sOf c) ∧
            Squarefree ((p + 2) / sOf c) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
          ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
      (∑ p ∈ Finset.Ioc (N_cut N) (min k (2 * N - 2)),
        if p ≡ c [MOD 18] then pairCoeffS N (sOf c) p * (B_U N p : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
      (D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1) *
        (3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) := by
  let k' := min k (2 * N - 2)
  let s := sOf c
  have hs_cases : s = 1 ∨ s = 3 := by dsimp [s, sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hBU_abs : ∀ q : ℕ, 0 < q → |B_U N q| ≤ (D_b N : ℝ) := fun q hq => abs_B_U_le N q (hBU_eq q hq) hY5
  have hk'_le : k' ≤ k := min_le_left _ _
  have hP2_cut : ∑ p ∈ Finset.Ioc (N_cut N) k,
        (if p ≤ 2 * N - 2 ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime ((p + 2) / s) ∧
            Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
          ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
      ∑ p ∈ Finset.Ioc (N_cut N) k',
        (if p ≤ 2 * N - 2 ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime ((p + 2) / s) ∧
            Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
          ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
    symm
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right hk'_le) fun p hp hnot => ?_
    have hpI := Finset.mem_Ioc.mp hp
    have hgt : 2 * N - 2 < p := by
      by_contra hle; apply hnot; exact Finset.mem_Ioc.mpr ⟨hpI.1, le_min hpI.2 (by omega)⟩
    rw [if_neg (fun h => by omega)]
  rw [hP2_cut, ← Finset.sum_sub_distrib]
  let L_q3 := (N_cut N + 2) / s - 1
  let U_q3 := (k' + 2) / s
  let badQ := (Finset.Ioc L_q3 U_q3).filter (fun n =>
    ¬Squarefree n ∧ Nat.Coprime n 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n)
  let S_badp := (Finset.Ioc (N_cut N) k').filter (fun p =>
    p ≡ c [MOD 18] ∧ ¬Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2)
  have hterm_bnd : ∀ p ∈ Finset.Ioc (N_cut N) k',
      ‖(if p ≤ 2 * N - 2 ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime ((p + 2) / s) ∧
            Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
          ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
        (if p ≡ c [MOD 18] then pairCoeffS N s p * (B_U N p : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
      if p ∈ S_badp then (D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1) else 0 := by
    intro p hp
    have hpI := Finset.mem_Ioc.mp hp
    have hk'2n : k' ≤ 2 * N - 2 := min_le_right _ _
    have hp2_2N : p + 2 ≤ 2 * N := by omega
    by_cases hc18 : p ≡ c [MOD 18]
    · have hsq : s * ((p + 2) / s) = p + 2 := (sOf_c_props c hc p hc18).1.symm
      have hq_gt1 : 1 < (p + 2) / s := by
        rcases hs_cases with hs1 | hs3
        · rw [hs1] at hsq ⊢; omega
        · rw [hs3] at hsq ⊢; omega
      by_cases hpr : Nat.Prime ((p + 2) / s)
      · have hpc0 : pairCoeffS N s p = 0 := pairCoeffS_zero_of_bad N c p hc hc18 hP5 (fun hnp _ => hnp hpr)
        rw [if_neg (fun h => h.2.2.1 hpr), if_pos hc18, hpc0, zero_mul, zero_mul, sub_zero, norm_zero]
        split_ifs <;> positivity
      · by_cases hrough : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2
        · by_cases hsqf : Squarefree ((p + 2) / s)
          · have hpc1 : pairCoeffS N s p = 1 :=
              pairCoeffS_eq_one_of_sqf N c p hc hc18 hP5 hq_gt1 hp2_2N hpr hsqf hrough
            have hind1 : ind_lt 5 (P_two N) (p + 2) = 1 := (ind_lt_Ptwo_iff_primes5 N (p + 2) hP5).mpr hrough
            rw [if_pos ⟨by omega, hc18, hpr, hsqf, hrough⟩, if_pos hc18, hind1, mul_one, hpc1, one_mul, sub_self, norm_zero]
            split_ifs <;> positivity
          · rw [if_pos (Finset.mem_filter.mpr ⟨hp, hc18, hsqf, hrough⟩),
              if_neg (fun h => hsqf h.2.2.2.1), if_pos hc18, zero_sub, norm_neg,
              norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]
            calc ‖pairCoeffS N s p‖ * |B_U N p|
                ≤ ((Nat.log 2 (2 * N) : ℝ) + 1) * (D_b N : ℝ) :=
                  mul_le_mul (pairCoeffS_norm_le N c p hc hc18 hP5 hp2_2N) (hBU_abs p (by omega)) (abs_nonneg _) (by positivity)
              _ = (D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1) := mul_comm _ _
        · have hpc0 : pairCoeffS N s p = 0 := pairCoeffS_zero_of_bad N c p hc hc18 hP5 (fun _ hr => hrough hr)
          rw [if_neg (fun h => hrough h.2.2.2.2), if_pos hc18, hpc0, zero_mul, zero_mul, sub_zero, norm_zero]
          split_ifs <;> positivity
    · rw [if_neg (fun h => hc18 h.2.1), if_neg hc18, sub_zero, norm_zero]
      split_ifs <;> positivity
  have hcard_bad : S_badp.card ≤ badQ.card := by
    refine Finset.card_le_card_of_injOn (fun p => (p + 2) / s) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hc18, hnsq, hrough⟩
      have hpI' := Finset.mem_Ioc.mp hpI
      have hsp := sOf_c_props c hc p hc18
      have hq_lo : L_q3 < (p + 2) / s := by
        have h1 : 1 ≤ (p + 2) / s := by rcases hs_cases with h | h <;> rw [h] <;> omega
        have h2 : (N_cut N + 2) / s ≤ (p + 2) / s := Nat.div_le_div_right (by omega)
        dsimp [L_q3]; omega
      have hrough_q : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ (p + 2) / s := fun r hr hrd =>
        hrough r hr (hrd.trans (Nat.div_dvd_of_dvd (by rcases hsp with ⟨he, _⟩; exact ⟨_, he⟩)))
      simp only [badQ, Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_Ioc.mpr ⟨hq_lo, Nat.div_le_div_right (by omega)⟩,
        hnsq, (coprime6_of_R18_strip hc hc18).1, hrough_q⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hd1 : s * ((p₁ + 2) / s) = p₁ + 2 := (sOf_c_props c hc p₁ (Finset.mem_filter.mp hp₁).2.1).1.symm
      have hd2 : s * ((p₂ + 2) / s) = p₂ + 2 := (sOf_c_props c hc p₂ (Finset.mem_filter.mp hp₂).2.1).1.symm
      dsimp only at heq
      have hsum : p₁ + 2 = p₂ + 2 := by
        calc p₁ + 2 = s * ((p₁ + 2) / s) := hd1.symm
          _ = s * ((p₂ + 2) / s) := by rw [heq]
          _ = p₂ + 2 := hd2
      omega
  have hbad_card : (badQ.card : ℝ) ≤ 3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) := by
    by_cases hLU : L_q3 ≤ U_q3
    · have hns_le := nonSquarefree_rough_card_le (P_two N) L_q3 U_q3 hP5 hLU
      have hsub_q : badQ ⊆ (Finset.Ioc L_q3 U_q3).filter (fun n =>
          ¬Squarefree n ∧ Nat.Coprime n 6 ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ n) := fun x hx => by
        simp only [badQ, Finset.mem_filter] at hx ⊢; exact hx
      have hc_b : (badQ.card : ℝ) ≤ ((U_q3 : ℝ) - (L_q3 : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (U_q3 : ℝ) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_q)).trans hns_le
      have hU_le : U_q3 ≤ 2 * N := by
        have : k' ≤ 2 * N - 2 := min_le_right _ _
        have : U_q3 ≤ k' + 2 := Nat.div_le_self _ _; omega
      have hq_le : (U_q3 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hU_le
      have hdiv : ((U_q3 : ℝ) - (L_q3 : ℝ)) / ((P_two N - 1 : ℕ) : ℝ) ≤
          2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) L_q3]) (Nat.cast_nonneg _)
      have hsq : Real.sqrt (U_q3 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hq_le
      linarith
    · have he : badQ = ∅ := by dsimp [badQ]; rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty]
      rw [he, Finset.card_empty, Nat.cast_zero]; positivity
  have hflt_bad : (Finset.Ioc (N_cut N) k').filter (fun p => p ∈ S_badp) = S_badp := by
    ext p; simp only [S_badp, Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => h.1
  calc ‖∑ p ∈ Finset.Ioc (N_cut N) k', _‖ ≤ ∑ p ∈ Finset.Ioc (N_cut N) k', ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.Ioc (N_cut N) k',
          if p ∈ S_badp then (D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1) else 0 := Finset.sum_le_sum hterm_bnd
    _ = (S_badp.card : ℝ) * ((D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1)) := by
          rw [← Finset.sum_filter, hflt_bad, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (badQ.card : ℝ) * ((D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_bad) (by positivity)
    _ = (D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1) * (badQ.card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbad_card (by positivity)

private lemma B_U_cramer5_shift_minor_sum (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ (c k : ℕ) (θ : ℝ),
      c ∈ R18 → N_cut N < k → k ≤ 2 * N → ¬ChenBridge.IsMajorArc N θ →
      ‖∑ p ∈ Finset.Ioc (N_cut N) k,
          if p ≡ c [MOD 18] then
            ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0‖ ≤
        (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ) := by
  have hlog_pp := log_le_rpow_ev 100 4 (1 / 100000 : ℝ) (by norm_num)
  have hgap2_ev := rpow_ev_ge_2c 10000 (by norm_num : (0 : ℝ) < 2 / 10000000)
  filter_upwards [exps.minor_sieved_prime19_minusTwo, exps.minor_bilinear_mod18_caseA_minusTwo 0,
      B_U_eq_Bset exps, P_two_bounds_ev, Y_mid_ge_five_and_le_z, hiI_bounds_ev, Db_bounds_ev, Db_bounds_ev16,
      hlog_pp, hgap2_ev, eventually_ge_atTop 100] with
      N hmin_p hbil hBU_eq hP ⟨hY5, _hYz, _⟩ ⟨hLcut, hNcut2N, _⟩ ⟨hDb_pos, hDb_ub⟩ ⟨_, hDb_ub16⟩ hlog_pp' hgap2 hN100
      c k θ hc hLk hk2N hmin
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hP5 := hP.1; have hP16 := hP.2.1; have hPNcut := hP.2.2.2.2.2.1
  have hPm1_low := hP.2.2.2.2.2.2.2.1; have hP_hi := hP.2.2.2.2.2.2.2.2.1
  have hA_lo_bnd : 32 * (((4 * N : ℕ) : ℝ) ^ (14 / 100000 : ℝ)) ^ 12 ≤ ((P_two N - 1 : ℕ) : ℝ) := by
    push_cast; linarith only [hP.2.2.2.2.2.2.2.2.2]
  have hB_cond : ∀ d_b ∈ B_set N, 1 ≤ d_b ∧ d_b ≤ D_b N ∧
      ∀ r : ℕ, r ∣ d_b → Nat.Prime r → 5 ≤ r ∧ r < max 5 (Y_mid N) := fun d_b hd_b => by
    have hm := Finset.mem_filter.mp hd_b
    have hdpos : 0 < d_b := (Finset.mem_Icc.mp hm.1).1
    exact ⟨hdpos, (Finset.mem_Icc.mp hm.1).2, fun r hrd hr =>
      (mem_primeFactors_prodPrimesIco.mp
        (Nat.primeFactors_mono hm.2 (prodPrimesIco_ne_zero _ _) (Nat.mem_primeFactors.mpr ⟨hr, hrd, hdpos.ne'⟩))).2⟩
  have hw_U_bnd : ∀ d_b ∈ B_set N, |w_U N d_b| ≤ 1 := fun d_b _ => abs_w_U_le_one N d_b
  let s := sOf c
  let P1 : ℕ → ℂ := fun p =>
    if p ≡ c [MOD 18] ∧ Nat.Prime ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
      ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0
  let P2 : ℕ → ℂ := fun p =>
    if p ≤ 2 * N - 2 ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime ((p + 2) / s) ∧
        Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
      ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0
  let P3 : ℕ → ℂ := fun p =>
    if p ≡ c [MOD 18] ∧ ¬Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
      ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0
  let P4 : ℕ → ℂ := fun p =>
    if 2 * N - 2 < p ∧ p ≡ c [MOD 18] ∧ ¬Nat.Prime ((p + 2) / s) ∧
        Squarefree ((p + 2) / s) ∧ ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2 then
      ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0
  have hsplit : ∑ p ∈ Finset.Ioc (N_cut N) k,
        (if p ≡ c [MOD 18] then ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
      (∑ p ∈ Finset.Ioc (N_cut N) k, P1 p) + (∑ p ∈ Finset.Ioc (N_cut N) k, P2 p) +
      (∑ p ∈ Finset.Ioc (N_cut N) k, P3 p) + (∑ p ∈ Finset.Ioc (N_cut N) k, P4 p) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc18 : p ≡ c [MOD 18]
    · by_cases hrough : ∀ r ∈ primes5 (P_two N - 1), ¬r ∣ p + 2
      · have hind1 : ind_lt 5 (P_two N) (p + 2) = 1 := (ind_lt_Ptwo_iff_primes5 N (p + 2) hP5).mpr hrough
        have hLHS : (if p ≡ c [MOD 18] then ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
            (B_U N p : ℂ) * Ex (θ * (p : ℝ)) := by rw [if_pos hc18, hind1, mul_one]
        rw [hLHS]
        by_cases hpr : Nat.Prime ((p + 2) / s)
        · have hsq := hpr.squarefree
          have hP1 : P1 p = (B_U N p : ℂ) * Ex (θ * (p : ℝ)) := by
            dsimp [P1]; rw [if_pos ⟨hc18, hpr, hrough⟩, hind1, mul_one]
          have hP2 : P2 p = 0 := by dsimp [P2]; rw [if_neg (fun h => h.2.2.1 hpr)]
          have hP3 : P3 p = 0 := by dsimp [P3]; rw [if_neg (fun h => h.2.1 hsq)]
          have hP4 : P4 p = 0 := by dsimp [P4]; rw [if_neg (fun h => h.2.2.1 hpr)]
          rw [hP1, hP2, hP3, hP4]; ring
        · by_cases hsq : Squarefree ((p + 2) / s)
          · have hP1 : P1 p = 0 := by dsimp [P1]; rw [if_neg (fun h => hpr h.2.1)]
            have hP3 : P3 p = 0 := by dsimp [P3]; rw [if_neg (fun h => h.2.1 hsq)]
            rcases Nat.lt_or_ge (2 * N - 2) p with h2ngt | h2nle
            · have hP2 : P2 p = 0 := by dsimp [P2]; rw [if_neg (fun h => by omega)]
              have hP4 : P4 p = (B_U N p : ℂ) * Ex (θ * (p : ℝ)) := by
                dsimp [P4]; rw [if_pos ⟨h2ngt, hc18, hpr, hsq, hrough⟩, hind1, mul_one]
              rw [hP1, hP2, hP3, hP4]; ring
            · have hP2 : P2 p = (B_U N p : ℂ) * Ex (θ * (p : ℝ)) := by
                dsimp [P2]; rw [if_pos ⟨h2nle, hc18, hpr, hsq, hrough⟩, hind1, mul_one]
              have hP4 : P4 p = 0 := by dsimp [P4]; rw [if_neg (fun h => by omega)]
              rw [hP1, hP2, hP3, hP4]; ring
          · have hP1 : P1 p = 0 := by dsimp [P1]; rw [if_neg (fun h => hpr h.2.1)]
            have hP2 : P2 p = 0 := by dsimp [P2]; rw [if_neg (fun h => hsq h.2.2.2.1)]
            have hP3 : P3 p = (B_U N p : ℂ) * Ex (θ * (p : ℝ)) := by
              dsimp [P3]; rw [if_pos ⟨hc18, hsq, hrough⟩, hind1, mul_one]
            have hP4 : P4 p = 0 := by dsimp [P4]; rw [if_neg (fun h => hsq h.2.2.2.1)]
            rw [hP1, hP2, hP3, hP4]; ring
      · have hind0 : ind_lt 5 (P_two N) (p + 2) = 0 := by
          unfold ind_lt; rw [if_neg]; intro h; apply hrough; intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrI, hrpr⟩
          rcases Finset.mem_Icc.mp hrI with ⟨h5, hle⟩
          exact h r (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h5, by omega⟩, hrpr⟩)
        have hLHS : (if p ≡ c [MOD 18] then ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) = 0 := by
          rw [if_pos hc18, hind0, mul_zero, Complex.ofReal_zero, zero_mul]
        have hP1 : P1 p = 0 := by dsimp [P1]; rw [if_neg (fun h => hrough h.2.2)]
        have hP2 : P2 p = 0 := by dsimp [P2]; rw [if_neg (fun h => hrough h.2.2.2.2)]
        have hP3 : P3 p = 0 := by dsimp [P3]; rw [if_neg (fun h => hrough h.2.2)]
        have hP4 : P4 p = 0 := by dsimp [P4]; rw [if_neg (fun h => hrough h.2.2.2.2)]
        rw [hLHS, hP1, hP2, hP3, hP4]; ring
    · have hLHS : (if p ≡ c [MOD 18] then ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) = 0 :=
        if_neg hc18
      have hP1 : P1 p = 0 := by dsimp [P1]; rw [if_neg (fun h => hc18 h.1)]
      have hP2 : P2 p = 0 := by dsimp [P2]; rw [if_neg (fun h => hc18 h.2.1)]
      have hP3 : P3 p = 0 := by dsimp [P3]; rw [if_neg (fun h => hc18 h.1)]
      have hP4 : P4 p = 0 := by dsimp [P4]; rw [if_neg (fun h => hc18 h.2.1)]
      rw [hLHS, hP1, hP2, hP3, hP4]; ring
  have hP1 := B_U_cramer5_shift_P1 N c k θ hN100 hc hLk hk2N hmin hLcut hP5 hP_hi hY5 hDb_pos hDb_ub16
    hB_cond hw_U_bnd (fun q hq => hBU_eq hq) hmin_p
  obtain ⟨hP3, hP4⟩ := B_U_cramer5_shift_P3_P4 N c k θ hN100 hc hLk hk2N hP5 hY5 (fun q hq => hBU_eq hq)
  have hP2_bil := B_U_cramer5_shift_P2_bil N c k θ hN100 hc hLk hk2N hmin hP5 hP16 hPm1_low hP_hi
    hA_lo_bnd hY5 hDb_pos hDb_ub hB_cond hw_U_bnd (fun q hq => hBU_eq hq) hlog_pp' hbil
  have hP2_diff := B_U_cramer5_shift_P2_diff N c k θ hN100 hc hLk hk2N hP5 hPNcut hY5 (fun q hq => hBU_eq hq)
  have hP2 : ‖∑ p ∈ Finset.Ioc (N_cut N) k, P2 p‖ ≤ 324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
      (D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1) *
        (3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) := by
    calc ‖∑ p ∈ Finset.Ioc (N_cut N) k, P2 p‖
        = ‖(∑ p ∈ Finset.Ioc (N_cut N) (min k (2 * N - 2)), _) +
            ((∑ p ∈ Finset.Ioc (N_cut N) k, P2 p) - (∑ p ∈ Finset.Ioc (N_cut N) (min k (2 * N - 2)), _))‖ := by
              rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hP2_bil hP2_diff)
  have hsum_tri : ‖∑ p ∈ Finset.Ioc (N_cut N) k,
        if p ≡ c [MOD 18] then ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0‖ ≤
      (N : ℝ) ^ (1 - 52 / 1000000 : ℝ) +
        (324 * (N : ℝ) ^ (1 - 60 / 1000000 : ℝ) +
          (D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1) *
            (3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))))) +
        (D_b N : ℝ) * (3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) +
        2 * (D_b N : ℝ) := by
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hP1 hP2)) hP3)) hP4))
  have hN_le_2N : (N : ℝ) ≤ 2 * (N : ℝ) := by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hP1_r := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_2N (by norm_num : (0 : ℝ) ≤ 1 - 52 / 1000000)
  have hP2a_r := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_2N (by norm_num : (0 : ℝ) ≤ 1 - 60 / 1000000)
  have hdiv_ub : 2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
    have hm : (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 1000 : ℝ) = 2 * (N : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < P_two N - 1))]
    exact hm.symm.trans_le (mul_le_mul_of_nonneg_left hPm1_low (by positivity))
  have hsqrt_le : Real.sqrt (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ (984 / 1000 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hlog2_le : ((Nat.log 2 (2 * N) : ℝ) + 1) ≤ (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) := by
    have hlog2_r : (Nat.log 2 (2 * N) : ℝ) + 1 ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
      have := nat_log2_le_real_log (2 * N) (by omega); rw [Nat.cast_mul, Nat.cast_ofNat] at this
      have hcast : ((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ) = (Nat.log 2 (2 * N) : ℝ) + 1 := by push_cast; ring
      linarith
    have hln4 : 2 * (Real.log (2 * (N : ℝ)) + 1) ≤ 100 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 := by
      have h1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith [Real.log_nonneg h2N1]
      have hpow : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := le_self_pow₀ h1 (by decide)
      linarith
    exact hlog2_r.trans (hln4.trans hlog_pp')
  have herr_d : (D_b N : ℝ) * ((Nat.log 2 (2 * N) : ℝ) + 1) *
        (3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) ≤
      6 * (2 * (N : ℝ)) ^ (1 - 14090 / 1000000 : ℝ) := by
    calc _ ≤ (2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) *
            (3 * (2 * (2 * (N : ℝ)) ^ (984 / 1000 : ℝ))) := by gcongr; linarith only [hsqrt_le, hdiv_ub]
      _ = 6 * ((2 * (N : ℝ)) ^ (19 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 100000 : ℝ) *
            (2 * (N : ℝ)) ^ (984 / 1000 : ℝ)) := by ring
      _ = 6 * (2 * (N : ℝ)) ^ (1 - 14090 / 1000000 : ℝ) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 2; norm_num
  have hsplit_pow : (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) =
      (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ) := by
    rw [← Real.rpow_add (by positivity),
      show (1 - 52 / 1000000 : ℝ) + 2 / 10000000 = 1 - 518 / 10000000 by norm_num]
  have h52_le : (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) ≤ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ) := by
    have h1 : (10000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) ≤
        (2 * (N : ℝ)) ^ (2 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) :=
      mul_le_mul_of_nonneg_right hgap2 (by positivity)
    rw [mul_comm ((2 * (N : ℝ)) ^ (2 / 10000000 : ℝ)), hsplit_pow] at h1
    linarith only [h1]
  have h60_le : (2 * (N : ℝ)) ^ (1 - 60 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have h1409_le : (2 * (N : ℝ)) ^ (1 - 14090 / 1000000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have herr3 : (D_b N : ℝ) * (3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ)))) ≤
      6 * (2 * (N : ℝ)) ^ (1 - 14090 / 1000000 : ℝ) := by
    have hlog1 : (1 : ℝ) ≤ (Nat.log 2 (2 * N) : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (Nat.log 2 (2 * N) : ℝ) from Nat.cast_nonneg _]
    have h3nn : 0 ≤ 3 * (2 * (N : ℝ) / ((P_two N - 1 : ℕ) : ℝ) + Real.sqrt (2 * (N : ℝ))) := by positivity
    have hle := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h3nn hlog1)
      (by positivity : 0 ≤ (D_b N : ℝ))
    exact (by linarith only [hle] : _ ≤ _).trans herr_d
  have hDb_le_pow : 2 * (D_b N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) :=
    mul_le_mul_of_nonneg_left (hDb_ub.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))) (by norm_num)
  have hrp_nn : 0 ≤ (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ) := by positivity
  calc ‖∑ p ∈ Finset.Ioc (N_cut N) k, _‖
      ≤ (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) + 324 * (2 * (N : ℝ)) ^ (1 - 60 / 1000000 : ℝ) +
          6 * (2 * (N : ℝ)) ^ (1 - 14090 / 1000000 : ℝ) + 6 * (2 * (N : ℝ)) ^ (1 - 14090 / 1000000 : ℝ) +
          2 * (2 * (N : ℝ)) ^ (1 - 52 / 1000000 : ℝ) := by linarith only [hsum_tri, hP1_r, hP2a_r, herr_d, herr3, hDb_le_pow]
    _ ≤ 339 * ((1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ)) := by
          nlinarith only [h52_le, h60_le, h1409_le, hrp_nn]
    _ ≤ (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ) := by nlinarith only [hrp_nn]

private lemma prod_wN_sm_minor_bound (exps : Step4ExtraInputs.{0, 0}) (inps : ChenGrhInputs.{0, 0})
    (g_sm : ℕ → ℕ → ℕ → ℝ)
    (hg_props : ∃ C_tv : ℝ, 0 < C_tv ∧ ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18,
      (∀ p ∈ Finset.Icc (N_cut N) (2 * N),
        0 ≤ g_sm N c p ∧ g_sm N c p ≤ C_tv * (Real.log (2 * (N : ℝ)) + 1)) ∧
      |g_sm N c (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |g_sm N c (k + 1) - g_sm N c k| ≤
        C_tv * (Real.log (2 * (N : ℝ)) + 1)) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ¬ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (fun p =>
        if p ∈ hiI N ∧ p ≡ c [MOD 18] then
          Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N * g_sm N c p *
            B_U N p * (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2))
        else 0) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  obtain ⟨C_tv, hCtv_pos, hg_ev⟩ := hg_props
  obtain ⟨Cm, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  obtain ⟨C_r, hCr_pos, hRM_ev⟩ := R_M3_main_pos_and_bound
  have hlog7 := log_le_rpow_ev (144 * C_tv * (C_r + 1) * (Cm + 1) ^ 3 + 1) 7 (3 / 10000000 : ℝ) (by norm_num)
  filter_upwards [B_U_cramer5_shift_minor_sum exps, w_N_bounds_ev4 inps, hg_ev, hRM_ev,
      N_cut4_bounds_ev, P_two_bounds_ev, Y_mid_ge_five_and_le_z, hiI_bounds_ev, hiI_subset_winI,
      hlog7, eventually_ge_atTop 100] with
      N hBU_min ⟨hw4_pt, hw4_tv, _⟩ hg_N hRM ⟨hN4_P, _, hN4_2N, _⟩ hP ⟨_, _, hz16⟩
      ⟨hLcut, hNcut2N, _⟩ hsub hlog7N hN100 c hc θ hmin
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1_pos : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hs_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with h0; split_ifs <;> simp
  let qIdx : ℕ → ℕ := fun p => min (2 * N) ((p + 2) / sOf c)
  have hqIdx_mono : Monotone qIdx := fun a b hab => min_le_min le_rfl (Nat.div_le_div_right (by omega))
  have hqIdx_mem : ∀ p ∈ Finset.Icc (N_cut N) (2 * N), qIdx p ∈ Finset.Icc (N_cut4 N) (2 * N) := by
    intro p hp
    have hp' := Finset.mem_Icc.mp hp
    have hlo : N_cut4 N ≤ (p + 2) / sOf c := by
      rw [N_cut4]; rcases hs_cases with h | h <;> rw [h] <;> omega
    exact Finset.mem_Icc.mpr ⟨le_min hN4_2N hlo, min_le_left _ _⟩
  have htv_w : |w_N N (qIdx (2 * N))| +
      ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |w_N N (qIdx (k + 1)) - w_N N (qIdx k)| ≤
      24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1) :=
    hw4_tv qIdx hqIdx_mono (N_cut N) (2 * N) hNcut2N hqIdx_mem
  have hpt_w : ∀ p ∈ Finset.Icc (N_cut N) (2 * N), |w_N N (qIdx p)| ≤ 2 := fun p hp => by
    have hp4 := hw4_pt (qIdx p) (hqIdx_mem p hp)
    rw [abs_of_nonneg (by linarith only [hp4.1])]; linarith only [hp4.2.1]
  have hP5 : 5 ≤ P_two N := hP.1
  have hmnP_ge1 : 1 ≤ modelNorm5 (P_two N - 1) := modelNorm5_ge_one (P_two N - 1)
  have hpt_w' : ∀ p ∈ Finset.Icc (N_cut N) (2 * N),
      |w_N N (qIdx p)| ≤ 24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1) := fun p hp =>
    (hpt_w p hp).trans (by nlinarith only [hmnP_ge1, hlog1_pos])
  have hpt_g' : ∀ p ∈ Finset.Icc (N_cut N) (2 * N),
      |g_sm N c p| ≤ C_tv * (Real.log (2 * (N : ℝ)) + 1) := fun p hp => by
    have hg := (hg_N c hc).1 p hp
    rw [abs_of_nonneg hg.1]; exact hg.2
  have htv_prod : |(fun p => g_sm N c p * w_N N (qIdx p)) (2 * N)| +
      ∑ k ∈ Finset.Ico (N_cut N) (2 * N),
        |g_sm N c (k + 1) * w_N N (qIdx (k + 1)) - g_sm N c k * w_N N (qIdx k)| ≤
      2 * ((C_tv * (Real.log (2 * (N : ℝ)) + 1)) *
        (24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1))) :=
    prod_tv_Icc_le (N_cut N) (2 * N) hNcut2N (g_sm N c) (fun p => w_N N (qIdx p))
      (C_tv * (Real.log (2 * (N : ℝ)) + 1))
      (24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1))
      ⟨hpt_g', (hg_N c hc).2⟩ ⟨hpt_w', htv_w⟩
  let C₀ : ℝ := Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N *
    (3 * modelNorm5 (P_two N - 1))
  have hC0_nn : 0 ≤ C₀ := by
    have := modelNorm5_pos (z_chen N - 1); have := modelNorm5_pos (P_two N - 1)
    dsimp [C₀]; have := hRM.2.1; positivity
  have hcram_eq : ∀ p : ℕ, cramer5 (P_two N - 1) (p + 2) =
      modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) (p + 2) := fun p => cramer5_Ptwo_eq_ind_lt N (p + 2)
  have hfourier_rw : realFourier (winI N) (fun p =>
        if p ∈ hiI N ∧ p ≡ c [MOD 18] then
          Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N * g_sm N c p *
            B_U N p * (w_N N (qIdx p) * 3 * cramer5 (P_two N - 1) (p + 2))
        else 0) θ =
      (C₀ : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) (2 * N),
        ((g_sm N c p * w_N N (qIdx p) : ℝ) : ℂ) *
          (if p ≡ c [MOD 18] then ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
    rw [realFourier, ← Finset.sum_subset hsub (fun p _ hpni => by
      rw [if_neg (fun h => hpni h.1), Complex.ofReal_zero, zero_mul])]
    rw [hiI, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases h18 : p ≡ c [MOD 18]
    · simp only [hp, h18, and_self, ↓reduceIte, hcram_eq, C₀]; push_cast; ring
    · simp [h18]
  rw [hfourier_rw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0_nn]
  have hB_nn : 0 ≤ (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ) := by positivity
  have habel := abel_real_Ioc_bound (N_cut N) (2 * N) hNcut2N
    (fun p => g_sm N c p * w_N N (qIdx p))
    (fun p => if p ≡ c [MOD 18] then ((B_U N p * ind_lt 5 (P_two N) (p + 2) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)
    ((2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ)) hB_nn
    (fun k hk => hBU_min c k θ hc (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2 hmin)
  have hlog1_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hmn_z : modelNorm5 (z_chen N - 1) ≤ (Cm + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
    have hz_le : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity) |>.le
    have hp1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
    have hzl : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith
    have hm1 := (hCm (z_chen N - 1) (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hzl) hCm_pos.le)
    linarith [mul_nonneg hlog1_nn hCm_pos.le, hlog_nn]
  have hmn_P : modelNorm5 (P_two N - 1) ≤ (Cm + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
    have hPl : ((P_two N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : P_two N - 1 ≤ z_chen N - 1 := by have := hP.2.2.1; omega
      have hzl : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have hz_le : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity) |>.le
        have hp1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
        rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith
      exact (Nat.cast_le.mpr this).trans hzl
    have hm1 := (hCm (P_two N - 1) (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < P_two N - 1)) hPl) hCm_pos.le)
    linarith [mul_nonneg hlog1_nn hCm_pos.le, hlog_nn]
  have hpref_bnd : C₀ * (2 * ((C_tv * (Real.log (2 * (N : ℝ)) + 1)) *
        (24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1)))) ≤
      (2 * (N : ℝ)) ^ (3 / 10000000 : ℝ) := by
    have hc0_le : C₀ ≤ 3 * (C_r + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) := by
      have hCr_le : R_M3_main N ≤ (C_r + 1) * (Real.log (2 * (N : ℝ)) + 1) :=
        hRM.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hlog1_nn)
      have hlog_le1 : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
      have hm12 := mul_le_mul hlog_le1 hmn_z (modelNorm5_pos _).le hlog1_nn
      have hm123 := mul_le_mul hm12 hCr_le hRM.2.1 (by positivity)
      have h3nn : 0 ≤ 3 * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) := by positivity
      calc C₀ = (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N) *
            (3 * modelNorm5 (P_two N - 1)) := rfl
        _ ≤ ((Real.log (2 * (N : ℝ)) + 1) * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) *
            ((C_r + 1) * (Real.log (2 * (N : ℝ)) + 1))) *
            (3 * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1))) :=
              mul_le_mul hm123 (mul_le_mul_of_nonneg_left hmn_P (by norm_num)) (by positivity) (by positivity)
        _ = _ := by ring
    have htv_le : 2 * ((C_tv * (Real.log (2 * (N : ℝ)) + 1)) *
          (24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1))) ≤
        48 * C_tv * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      calc 2 * ((C_tv * (Real.log (2 * (N : ℝ)) + 1)) *
            (24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1)))
          = (48 * C_tv * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * modelNorm5 (P_two N - 1) := by ring
        _ ≤ (48 * C_tv * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) :=
            mul_le_mul_of_nonneg_left hmn_P (by positivity)
        _ = 48 * C_tv * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
    have hmul_c := mul_le_mul hc0_le htv_le (by positivity) (by positivity)
    have hpow3 : 3 * (C_r + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) *
        (48 * C_tv * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) =
        144 * C_tv * (C_r + 1) * (Cm + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 7 := by ring
    have hle1 : 144 * C_tv * (C_r + 1) * (Cm + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 7 ≤
        (144 * C_tv * (C_r + 1) * (Cm + 1) ^ 3 + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 7 := by gcongr; linarith
    exact hmul_c.trans (hpow3.symm ▸ (hle1.trans hlog7N))
  calc C₀ * ‖_‖
      ≤ C₀ * ((|g_sm N c (2 * N) * w_N N (qIdx (2 * N))| +
          ∑ k ∈ Finset.Ico (N_cut N) (2 * N),
            |g_sm N c (k + 1) * w_N N (qIdx (k + 1)) - g_sm N c k * w_N N (qIdx k)|) *
          (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ)) := mul_le_mul_of_nonneg_left habel hC0_nn
    _ ≤ C₀ * ((2 * ((C_tv * (Real.log (2 * (N : ℝ)) + 1)) *
          (24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1)))) *
          (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ)) := by gcongr
    _ = (C₀ * (2 * ((C_tv * (Real.log (2 * (N : ℝ)) + 1)) *
          (24 * modelNorm5 (P_two N - 1) * (Real.log (2 * (N : ℝ)) + 1))))) *
          (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ) := by ring
    _ ≤ (2 * (N : ℝ)) ^ (3 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 518 / 10000000 : ℝ) :=
        mul_le_mul_of_nonneg_right hpref_bnd hB_nn
    _ = (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
        rw [← Real.rpow_add (by positivity),
          show (3 / 10000000 : ℝ) + (1 - 518 / 10000000) = 1 - 515 / 10000000 by norm_num]

lemma Surr_tail_minor_bound (exps : Step4ExtraInputs.{0, 0}) (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ¬ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (Surr_tail N c) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
  (prod_wN_sm_minor_bound exps inps w_tail_sm w_tail_sm_props).mono fun N h c hc θ hmin => by
    have heq : Surr_tail N c = fun p =>
        if p ∈ hiI N ∧ p ≡ c [MOD 18] then
          Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N * w_tail_sm N c p *
            B_U N p * (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2))
        else 0 := by funext p; simp [Surr_tail, mul_assoc]
    rw [heq]; exact h c hc θ hmin

lemma Surr_M3_minor_bound (exps : Step4ExtraInputs.{0, 0}) (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ¬ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (Surr_M3 N c) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) :=
  (prod_wN_sm_minor_bound exps inps w_M3_sm w_M3_sm_props).mono fun N h c hc θ hmin => by
    have heq : Surr_M3 N c = fun p =>
        if p ∈ hiI N ∧ p ≡ c [MOD 18] then
          Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * R_M3_main N * w_M3_sm N c p *
            B_U N p * (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2))
        else 0 := by funext p; simp [Surr_M3, mul_assoc]
    rw [heq]; exact h c hc θ hmin

end Stage2CTailM3Minor

end CompactCramer
