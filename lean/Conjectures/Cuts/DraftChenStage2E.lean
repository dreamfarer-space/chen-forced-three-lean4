import Conjectures.Cuts.DraftChenStage2D

noncomputable section

namespace CompactCramer

open scoped BigOperators Classical ArithmeticFunction
open Finset Filter
open Conjectures.Goldbach.AnalyticLargeSieve_aux
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve AnalyticNumberTheory.Sieve

/-! ## Stage 2E: Major-arc and all-frequency Fourier bounds for `tailSplit_sieved` and `M3_sieved` -/

section Stage2ECommon

private def R_M3_sign (s : Finset ℕ) : ℝ := if Even s.card then 1 else -1

private lemma abs_R_M3_sign (s : Finset ℕ) : |R_M3_sign s| = 1 := by
  dsimp [R_M3_sign]; split_ifs <;> norm_num

private lemma R_M3_sum_eq_adm_sign (N p : ℕ) (hD1 : 1 < D_M3' N) (hp : 0 < p) :
    R_M3_sum N p = ∑ s ∈ R_M3_adm_set N, R_M3_sign s * if s.prod id ∣ p then (1 : ℝ) else 0 := by
  rw [R_M3_sum_eq_powerset N p hD1 hp]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hd : s.prod id ∣ p <;> by_cases hev : Even s.card <;> simp [R_M3_sign, hd, hev]

private lemma R_M3_main_eq_adm_sign (N : ℕ) (hY5 : 5 ≤ Y_mid N) (hD1 : 1 < D_M3' N) :
    R_M3_main N = ∑ s ∈ R_M3_adm_set N, R_M3_sign s / ((s.prod id).totient : ℝ) := by
  unfold R_M3_main BoundingSieve.mainSum ChenBridge.totientSieve ChenBridge.totientNu
  dsimp only
  have hP0 : ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N) ≠ 0 := prodPrimesIco_ne_zero _ _
  have hP_prime : ∀ q ∈ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime, Nat.Prime q :=
    fun _ hq => (Finset.mem_filter.mp hq).2
  have hbij := divisors_prodPrimesIco_eq_image (max 5 (Y_mid N)) (w_M3' N)
  have hinj := powerset_prod_injOn _ hP_prime
  change ∑ d ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors,
      upperRosserWeight (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)) (D_M3' N) d *
        (if d = 0 then 0 else 1 / (d.totient : ℝ)) = _
  rw [hbij, Finset.sum_image (fun s₁ hs₁ s₂ hs₂ he => hinj hs₁ hs₂ he)]
  rw [R_M3_adm_set, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : ∀ q ∈ s, Nat.Prime q := fun q hq => hP_prime q (Finset.mem_powerset.mp hs hq)
  have hpos1 : 0 < s.prod id := Finset.prod_pos fun r hr => (h1 r hr).pos
  have hpf1 : (s.prod id).primeFactors = s := by
    ext q; rw [Nat.mem_primeFactors]
    refine ⟨fun ⟨hq, hqd, _⟩ => ?_, fun hq => ⟨h1 q hq, Finset.dvd_prod_of_mem id hq, hpos1.ne'⟩⟩
    obtain ⟨r, hr, hqr⟩ := hdvd_finset_prod_prime hq hqd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (h1 r hr)).mp hqr]
  have hmem_div : s.prod id ∈ (ChenBridge.prodPrimesIco (max 5 (Y_mid N)) (w_M3' N)).divisors := by
    rw [hbij]; exact Finset.mem_image_of_mem _ hs
  have hbodd_iff : ∀ i : ℕ, (!i.bodd) = true ↔ Even i := fun i => by
    rw [Nat.even_iff, Nat.mod_two_of_bodd]; cases i.bodd <;> decide
  have hstep_eq : ∀ (ps : List ℕ) (i : ℕ) (hi : i < ps.length),
      (ps.take (i + 1)).prod * ps.getD i 0 ^ 2 = (ps.take i).prod * ps[i] ^ 3 := fun ps i hi => by
    rw [List.take_succ_eq_append_getElem hi, List.prod_append, List.prod_singleton,
      List.getD_eq_getElem _ _ hi]
    ring
  have hadm : UpperRosserAdmissible (D_M3' N) (s.prod id) ↔
      ∀ i < (s.sort (fun x1 x2 => x1 ≥ x2)).length, (!i.bodd) = true →
        ((s.sort (fun x1 x2 => x1 ≥ x2)).take (i + 1)).prod *
          (s.sort (fun x1 x2 => x1 ≥ x2)).getD i 0 ^ 2 < D_M3' N := by
    unfold UpperRosserAdmissible
    rw [hpf1, upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt]
    constructor
    · intro h i hi hb; rw [hstep_eq _ i hi]; exact h i hi ((hbodd_iff i).mp hb)
    · intro h i hi hev; rw [← hstep_eq _ i hi]; exact h i hi ((hbodd_iff i).mpr hev)
  rw [upperRosserWeight]
  simp only [hmem_div, true_and, hpf1, hadm, hpos1.ne', ↓reduceIte]
  dsimp only [R_M3_sign]
  split_ifs <;> ring

private abbrev M0_lcm (q₀ d_b : ℕ) (s : Finset ℕ) : ℕ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀

private abbrev has_crt_cop (c q₀ d_b : ℕ) (s : Finset ℕ) (r₀ : ℕ) : Prop :=
  let M₀ := M0_lcm q₀ d_b s
  ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
    Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c)

private abbrev crt_cop_set (c q₀ d_b : ℕ) (s : Finset ℕ) (r₀ : ℕ) : Finset ℕ :=
  let M₀ := M0_lcm q₀ d_b s
  (Finset.range M₀).filter fun u =>
    u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧ Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c)

private abbrev blk_ok (N : ℕ) {ι : Type} (I : Finset ι) (A_lo A_hi P3_lo : ι → ℕ) (α : ι → ℕ → ℝ) : Prop :=
  ∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧
    (A_hi b : ℝ) ≤ (1 + (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)) * (A_lo b : ℝ) ∧
    (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
    (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
    z_chen N - 1 ≤ P3_lo b ∧
    (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
    (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q)

private abbrev box_err_bound_prop (N : ℕ) : Prop :=
  ∀ c ∈ R18, ∀ (q₀ r₀ : ℕ), 1 ≤ q₀ → q₀ ≤ ChenBridge.Q_arc N → r₀ < q₀ →
    ∀ (M L₁ U₁ : ℕ) (α : ℕ → ℝ),
      1 ≤ M → 3 ≤ L₁ → L₁ < U₁ → M * U₁ ≤ 2 * N + 2 →
      (M : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) →
      (U₁ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) →
      z_chen N - 1 ≤ L₁ →
      (∀ m, |α m| ≤ 2) →
      (∀ m, α m ≠ 0 → 1 ≤ m ∧ m ≤ M ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q) →
      ‖∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        (let M₀ := M0_lcm q₀ d_b s
         let M' := M₀ / sOf c
         ∑ u ∈ crt_cop_set c q₀ d_b s r₀,
           (((∑ y ∈ Finset.Icc 1 (M * U₁),
               if y ≡ (u + 2) / sOf c [MOD M'] then
                 Taske724d7d203de1af512de02c5_convSeq α
                   (Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁) M U₁ y
               else 0) -
             ((sOf c : ℝ) / (M₀.totient : ℝ)) *
               (∑ m ∈ Finset.Icc 1 M, α m) *
               (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))‖ ≤
        (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ)

private lemma sOf_basic (c : ℕ) :
    (sOf c = 1 ∨ sOf c = 3) ∧ 0 < sOf c ∧ sOf c ∣ 18 ∧ (sOf c : ℝ) ≤ 3 ∧ sOf c ∣ c + 2 := by
  have hc : sOf c = 1 ∨ sOf c = 3 := by dsimp [sOf]; split_ifs <;> simp
  refine ⟨hc, by rcases hc with h | h <;> omega, by rcases hc with h | h <;> rw [h] <;> decide,
    by rcases hc with h | h <;> rw [h] <;> norm_num, ?_⟩
  dsimp [sOf]; split_ifs
  · omega
  · exact one_dvd _

private lemma mem_B_set_props (N d_b : ℕ) (hd : d_b ∈ B_set N) :
    1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
      (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
      Nat.Coprime 18 d_b := by
  rw [B_set, Finset.mem_filter, Finset.mem_Icc] at hd
  have hsfP := (ChenBridge.totientSieve 5 (max 5 (Y_mid N)) le_rfl).prodPrimes_squarefree
  have hpf : ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N) := fun p hpd hp =>
    (mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono hd.2 (prodPrimesIco_ne_zero _ _)
      (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))).2
  refine ⟨hd.1.1, hd.1.2, hsfP.squarefree_of_dvd hd.2, hpf, Nat.coprime_of_dvd fun p hp hp18 hpd => ?_⟩
  have hp5 := (hpf p hpd hp).1
  rcases hp.dvd_mul.mp (show p ∣ 2 * (3 * 3) from hp18) with hp2 | hp9
  · have := Nat.le_of_dvd (by decide) hp2; omega
  · have hp3 : p ∣ 3 := by rcases hp.dvd_mul.mp hp9 with h | h <;> exact h
    have := Nat.le_of_dvd (by decide) hp3; omega

private lemma adm_prod_pos (N : ℕ) {s : Finset ℕ} (hs : s ∈ R_M3_adm_set N) : 0 < s.prod id :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hp)).2.pos

private lemma coprime_B_set_adm (N d_b : ℕ) {s : Finset ℕ} (hd : d_b ∈ B_set N) (hs : s ∈ R_M3_adm_set N) :
    Nat.Coprime d_b (s.prod id) := by
  have hdb := mem_B_set_props N d_b hd
  have hs_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
  obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hp.prime hps
  have hr' := Finset.mem_filter.mp (hs_sub hr)
  rw [(Nat.prime_dvd_prime_iff_eq hp hr'.2).mp hqr] at hpd
  have := (hdb.2.2.2.1 r hpd hr'.2).2; have := (Finset.mem_Ico.mp hr'.1).1; omega

private lemma sum_inv_totient_B_set_le (N : ℕ) (C_t : ℝ) (hN : 10 ≤ N) (hCt_pos : 0 < C_t)
    (hYz : Y_mid N ≤ z_chen N)
    (hCt : ∀ a b, 5 ≤ a → a ≤ b →
      ∑ s ∈ ((Finset.Ico a b).filter Nat.Prime).powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) ≤
        C_t * (Real.log (b : ℝ) + 1)) :
    ∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
  let P_B := (Finset.Ico 5 (max 5 (Y_mid N))).filter Nat.Prime
  have hsub : B_set N ⊆ P_B.powerset.image (fun s => s.prod (id : ℕ → ℕ)) := fun d hd =>
    dvd_finset_prod_primes_mem_image P_B (fun p hp => (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hd).2
  have hY_2N : ((max 5 (Y_mid N) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have := z_chen_le_two_mul hN; exact_mod_cast (by omega : max 5 (Y_mid N) ≤ 2 * N)
  have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < max 5 (Y_mid N))) hY_2N
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  calc _ ≤ ∑ d ∈ P_B.powerset.image (fun s => s.prod id), (1 : ℝ) / (d.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ s ∈ P_B.powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) :=
        Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    _ ≤ C_t * (Real.log ((max 5 (Y_mid N) : ℕ) : ℝ) + 1) := hCt 5 (max 5 (Y_mid N)) le_rfl (le_max_left _ _)
    _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by nlinarith only [hCt_pos, hlog_le, hlog_nn]

private lemma sum_inv_totient_adm_le (N : ℕ) (C_t : ℝ) (hN : 10 ≤ N) (hCt_pos : 0 < C_t)
    (hY_wM3 : max 5 (Y_mid N) ≤ w_M3' N) (hw_2N : w_M3' N ≤ 2 * N)
    (hCt : ∀ a b, 5 ≤ a → a ≤ b →
      ∑ s ∈ ((Finset.Ico a b).filter Nat.Prime).powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) ≤
        C_t * (Real.log (b : ℝ) + 1)) :
    ∑ s ∈ R_M3_adm_set N, (1 : ℝ) / ((s.prod id).totient : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
  have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < w_M3' N))
    (by exact_mod_cast hw_2N : (w_M3' N : ℝ) ≤ 2 * (N : ℝ))
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  calc _ ≤ ∑ s ∈ ((Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime).powerset,
          (1 : ℝ) / ((s.prod id).totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ C_t * (Real.log (w_M3' N : ℝ) + 1) := hCt (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _) hY_wM3
    _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by nlinarith only [hCt_pos, hlog_le, hlog_nn]

private lemma q0_beta_bound (N q₀ : ℕ) (β : ℝ) (hN : 100 ≤ N) (hq0_pos : 1 ≤ q₀)
    (hq0_le : q₀ ≤ ChenBridge.Q_arc N)
    (hθ_bd : |β| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ))) :
    (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * (2 * (N : ℝ))) ≤ 60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h1r : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
  have hN_rp : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [h2N1]) (by norm_num)
  have hq_le : (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
    have h1 : (q₀ : ℝ) ≤ (ChenBridge.Q_arc N : ℝ) := by exact_mod_cast hq0_le
    have h2 : (ChenBridge.Q_arc N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1, h2, hN_rp, h1r]
  have hQw_le : (ChenBridge.Q_width N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
    have h2 : (ChenBridge.Q_width N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h2, hN_rp, h1r]
  have hqβ : (q₀ : ℝ) * |β| * (2 * (N : ℝ)) ≤ 2 * (ChenBridge.Q_width N : ℝ) := by
    have h1 := (le_div_iff₀ (mul_pos (by exact_mod_cast hq0_pos : (0 : ℝ) < (q₀ : ℝ))
      (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < (N : ℝ)))).mp hθ_bd
    rw [show (q₀ : ℝ) * |β| * (2 * (N : ℝ)) = 2 * (|β| * ((q₀ : ℝ) * (N : ℝ))) by ring]
    linarith only [h1]
  have h1 : 2 * Real.pi * ((q₀ : ℝ) * |β| * (2 * (N : ℝ))) ≤ 2 * 4 * (2 * (ChenBridge.Q_width N : ℝ)) :=
    mul_le_mul (by linarith only [Real.pi_lt_four]) hqβ (by positivity) (by norm_num)
  rw [show (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * (2 * (N : ℝ))) =
    (q₀ : ℝ) + 2 * Real.pi * ((q₀ : ℝ) * |β| * (2 * (N : ℝ))) by ring]
  linarith only [hq_le, hQw_le, h1, h1r]

private lemma sum_Ioc_mod_bij_sOf (c L U M₀ u₀ : ℕ) (h18_M0 : 18 ∣ M₀) (hu0_18 : u₀ ≡ c [MOD 18])
    (f : ℕ → ℝ) :
    (∑ p ∈ Finset.Ioc L U, if p ≡ u₀ [MOD M₀] then f ((p + 2) / sOf c) else 0) =
    ∑ y ∈ Finset.Ioc ((L + 2) / sOf c) ((U + 2) / sOf c),
      if y ≡ (u₀ + 2) / sOf c [MOD M₀ / sOf c] then f y else 0 := by
  obtain ⟨_, hsOf_pos, hsOf_18, _, hsOf_c2⟩ := sOf_basic c
  have hsOf_M0 : sOf c ∣ M₀ := hsOf_18.trans h18_M0
  have hsOf_u2 : sOf c ∣ u₀ + 2 := (Nat.ModEq.dvd_iff ((hu0_18.of_dvd hsOf_18).add_right 2) dvd_rfl).mpr hsOf_c2
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => (p + 2) / sOf c) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have h1 := Finset.mem_filter.mp hp; have h2 := Finset.mem_Ioc.mp h1.1
    have hdp2 : sOf c ∣ p + 2 := (Nat.ModEq.dvd_iff ((h1.2.of_dvd hsOf_M0).add_right 2) dvd_rfl).mpr hsOf_u2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (by omega)⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hsOf_pos, mul_comm, Nat.mul_div_cancel' hdp2]; omega
    · refine Nat.ModEq.mul_left_cancel' hsOf_pos.ne' ?_
      rw [Nat.mul_div_cancel' hdp2, Nat.mul_div_cancel' hsOf_u2, Nat.mul_div_cancel' hsOf_M0]
      exact h1.2.add_right 2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hd1 : sOf c ∣ p₁ + 2 := (Nat.ModEq.dvd_iff (((Finset.mem_filter.mp hp₁).2.of_dvd hsOf_M0).add_right 2) dvd_rfl).mpr hsOf_u2
    have hd2 : sOf c ∣ p₂ + 2 := (Nat.ModEq.dvd_iff (((Finset.mem_filter.mp hp₂).2.of_dvd hsOf_M0).add_right 2) dvd_rfl).mpr hsOf_u2
    have := congrArg (sOf c * ·) heq; rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2] at this; omega
  · intro y hy
    have h1 := Finset.mem_filter.mp hy; have h2 := Finset.mem_Ioc.mp h1.1
    have hsy_gt : L + 2 < sOf c * y := by have := (Nat.div_lt_iff_lt_mul hsOf_pos).mp h2.1; rwa [mul_comm] at this
    have hsy_le : sOf c * y ≤ U + 2 := by have := (Nat.le_div_iff_mul_le hsOf_pos).mp h2.2; rwa [mul_comm] at this
    refine ⟨sOf c * y - 2, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩,
      by rw [Nat.sub_add_cancel (by omega), Nat.mul_div_cancel_left _ hsOf_pos]⟩
    have hm : sOf c * y ≡ sOf c * ((u₀ + 2) / sOf c) [MOD sOf c * (M₀ / sOf c)] := Nat.ModEq.mul_left' (sOf c) h1.2
    rw [Nat.mul_div_cancel' hsOf_u2, Nat.mul_div_cancel' hsOf_M0] at hm
    exact Nat.ModEq.add_right_cancel' 2 (by rwa [Nat.sub_add_cancel (by omega)])

/-- Complex Abel summation for `Ex (β * p)` on `Ioc L U`. -/
private lemma abel_Ex_Ioc {L U : ℕ} (f : ℕ → ℂ) (β B : ℝ) (hLU : L ≤ U) (hB : 0 ≤ B)
    (hpart : ∀ k ∈ Finset.Ioc L U, ‖∑ p ∈ Finset.Ioc L k, f p‖ ≤ B) :
    ‖∑ p ∈ Finset.Ioc L U, f p * Ex (β * (p : ℝ))‖ ≤
      (1 + 2 * Real.pi * |β| * ((U - L : ℕ) : ℝ)) * B := by
  by_cases hlt : L < U
  · let S : ℕ → ℂ := fun k => ∑ p ∈ Finset.Ioc L k, f p
    have hdiff : ∀ p ∈ Finset.Ioc L U, f p = S p - S (p - 1) := fun p hp => by
      have hLp : L < p := (Finset.mem_Ioc.mp hp).1
      have hsp : Finset.Ioc L p = insert p (Finset.Ioc L (p - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : p ∉ Finset.Ioc L (p - 1) := by simp only [Finset.mem_Ioc]; omega
      dsimp [S]; rw [hsp, Finset.sum_insert hnot]; ring
    have htel : ∀ M : ℕ, L + 1 ≤ M →
        ∑ p ∈ Finset.Ioc L M, (S p - S (p - 1)) * Ex (β * (p : ℝ)) =
          S M * Ex (β * (M : ℝ)) +
            ∑ k ∈ Finset.Ico (L + 1) M, S k * (Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ))) := by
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
        rw [hI, Finset.sum_insert hnot, ihm, Finset.sum_Ico_succ_top hm, Nat.add_sub_cancel]; ring
    rw [Finset.sum_congr rfl fun p hp => by rw [hdiff p hp], htel U hlt]
    have hstep_Ex : ∀ k : ℕ, ‖Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ))‖ ≤ 2 * Real.pi * |β| := fun k => by
      have heq : Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ)) =
          Ex (β * (k : ℝ)) * (1 - Ex β) := by
        rw [mul_sub, mul_one, ← Ex_add]; congr 2; push_cast; ring
      rw [heq, norm_mul, norm_Ex, one_mul, norm_sub_rev]
      exact norm_Ex_sub_one_le_two_pi β
    calc _ ≤ ‖S U * Ex (β * (U : ℝ))‖ +
            ∑ k ∈ Finset.Ico (L + 1) U, ‖S k * (Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ)))‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ B + ∑ _k ∈ Finset.Ico (L + 1) U, B * (2 * Real.pi * |β|) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
          · rw [norm_mul, norm_Ex, mul_one]; exact hpart U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)
          · rw [norm_mul]
            exact mul_le_mul (hpart k (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
              (Finset.mem_Ico.mp hk).2.le⟩)) (hstep_Ex k) (norm_nonneg _) hB
      _ = B + ((Finset.Ico (L + 1) U).card : ℝ) * (B * (2 * Real.pi * |β|)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + 2 * Real.pi * |β| * ((U - L : ℕ) : ℝ)) * B := by
          have hcard : ((Finset.Ico (L + 1) U).card : ℝ) ≤ ((U - L : ℕ) : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast (by omega : U - (L + 1) ≤ U - L)
          have hnn : 0 ≤ B * (2 * Real.pi * |β|) := by positivity
          have h1 := mul_le_mul_of_nonneg_right hcard hnn
          linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) hB

/-- Dirichlet character orthogonality bound for AP deviation. -/
private lemma char_ortho_ap_diff (M' u' X_max : ℕ) (hM' : 1 ≤ M') (hcop : Nat.Coprime u' M')
    (f : ℕ → ℝ) :
    |(∑ n ∈ Finset.Icc 1 X_max, if n ≡ u' [MOD M'] then f n else 0) -
      (1 / (M'.totient : ℝ)) * (∑ n ∈ Finset.Icc 1 X_max, if Nat.Coprime n M' then f n else 0)| ≤
    (1 / (M'.totient : ℝ)) *
      ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M',
        ‖∑ n ∈ Finset.Icc 1 X_max, (f n : ℂ) * χ (n : ZMod M')‖ := by
  haveI : NeZero M' := ⟨by omega⟩
  have hphi_pos : (0 : ℝ) < (M'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi_ne : (M'.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  let u_unit : (ZMod M')ˣ := ZMod.unitOfCoprime u' hcop
  have hu_val : (u_unit : ZMod M') = (u' : ZMod M') := ZMod.coe_unitOfCoprime u' hcop
  have hortho : ∀ n : ℕ,
      (if n ≡ u' [MOD M'] then (1 : ℂ) else 0) =
      (1 / (M'.totient : ℂ)) *
        ((if Nat.Coprime n M' then (1 : ℂ) else 0) +
          ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M', (χ u_unit⁻¹) * χ (n : ZMod M')) := by
    intro n
    have hsum_all : ∑ χ : DirichletCharacter ℂ M', (χ u_unit⁻¹) * χ (n : ZMod M') =
        if (n : ZMod M') = (u' : ZMod M') then (M'.totient : ℂ) else 0 := by
      have hu_isU : IsUnit (u' : ZMod M') := hu_val ▸ u_unit.isUnit
      have h1 : ∀ χ : DirichletCharacter ℂ M', (χ u_unit⁻¹) * χ (n : ZMod M') =
          χ ((u' : ZMod M')⁻¹) * χ (n : ZMod M') := fun χ => by
        rw [hu_val]
      simp_rw [h1]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu_isU (n : ZMod M')]
      by_cases heq : (n : ZMod M') = (u' : ZMod M')
      · rw [if_pos heq.symm, if_pos heq]
      · rw [if_neg (mt Eq.symm heq), if_neg heq]
    have h1_mem : (1 : DirichletCharacter ℂ M') ∈ (Finset.univ : Finset (DirichletCharacter ℂ M')) := Finset.mem_univ _
    have hsplit : ∑ χ : DirichletCharacter ℂ M', (χ u_unit⁻¹) * χ (n : ZMod M') =
        ((1 : DirichletCharacter ℂ M') u_unit⁻¹) * (1 : DirichletCharacter ℂ M') (n : ZMod M') +
          ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M', (χ u_unit⁻¹) * χ (n : ZMod M') := by
      unfold Taske724d7d203de1af512de02c5_nonprincipal
      rw [← Finset.add_sum_erase _ _ h1_mem]
    have htriv : ((1 : DirichletCharacter ℂ M') u_unit⁻¹) * (1 : DirichletCharacter ℂ M') (n : ZMod M') =
        if Nat.Coprime n M' then (1 : ℂ) else 0 := by
      have hu1 : (1 : DirichletCharacter ℂ M') u_unit⁻¹ = 1 := MulChar.one_apply u_unit⁻¹.isUnit
      rw [hu1, one_mul]
      by_cases hcn : Nat.Coprime n M'
      · rw [if_pos hcn]; exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n M').mpr hcn)
      · rw [if_neg hcn]; exact (1 : DirichletCharacter ℂ M').map_nonunit (by
          rwa [ZMod.isUnit_iff_coprime])
    have hmod_iff : n ≡ u' [MOD M'] ↔ (n : ZMod M') = (u' : ZMod M') :=
      (ZMod.natCast_eq_natCast_iff n u' M').symm
    simp only [hmod_iff]
    rw [← htriv, ← hsplit, hsum_all]
    split_ifs
    · field_simp [hphi_ne]
    · simp
  have hcomplex :
      (((∑ n ∈ Finset.Icc 1 X_max, if n ≡ u' [MOD M'] then f n else 0) -
        (1 / (M'.totient : ℝ)) * (∑ n ∈ Finset.Icc 1 X_max, if Nat.Coprime n M' then f n else 0) : ℝ) : ℂ) =
      (1 / (M'.totient : ℂ)) *
        ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M',
          (χ u_unit⁻¹) * ∑ n ∈ Finset.Icc 1 X_max, (f n : ℂ) * χ (n : ZMod M') := by
    have hLHS : ((∑ n ∈ Finset.Icc 1 X_max, if n ≡ u' [MOD M'] then f n else 0 : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 X_max, (f n : ℂ) * (if n ≡ u' [MOD M'] then (1 : ℂ) else 0) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    have hCop : ((∑ n ∈ Finset.Icc 1 X_max, if Nat.Coprime n M' then f n else 0 : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 X_max, (f n : ℂ) * (if Nat.Coprime n M' then (1 : ℂ) else 0) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    push_cast [hLHS, hCop]
    have hrew : ∑ n ∈ Finset.Icc 1 X_max, (f n : ℂ) * (if n ≡ u' [MOD M'] then (1 : ℂ) else 0) =
        (1 / (M'.totient : ℂ)) * (∑ n ∈ Finset.Icc 1 X_max, (f n : ℂ) * (if Nat.Coprime n M' then (1 : ℂ) else 0)) +
        (1 / (M'.totient : ℂ)) * ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M',
          (χ u_unit⁻¹) * ∑ n ∈ Finset.Icc 1 X_max, (f n : ℂ) * χ (n : ZMod M') := by
      have h1 : ∀ n ∈ Finset.Icc 1 X_max,
          (f n : ℂ) * (if n ≡ u' [MOD M'] then (1 : ℂ) else 0) =
          (1 / (M'.totient : ℂ)) * ((f n : ℂ) * (if Nat.Coprime n M' then (1 : ℂ) else 0)) +
          (1 / (M'.totient : ℂ)) * ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M',
            (χ u_unit⁻¹) * ((f n : ℂ) * χ (n : ZMod M')) := fun n _ => by
        rw [hortho n]
        simp_rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun χ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 2; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]; ring
  have hnorm := congrArg norm hcomplex
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  rw [hnorm, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _))
    (by simp)

set_option maxHeartbeats 1200000 in
/-- Shared `B_sum - C_sum` bound (splitting `R_M3_adm_set` into coprime vs non-coprime to `q₀`). -/
lemma stage2E_B_sub_C_bound (w_sm : ℕ → ℕ → ℕ → ℝ)
    (hw_props : ∃ C_tv : ℝ, 0 < C_tv ∧ ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18,
      (∀ p ∈ Finset.Icc (N_cut N) (2 * N), 0 ≤ w_sm N c p ∧ w_sm N c p ≤ C_tv * (Real.log (2 * (N : ℝ)) + 1)) ∧
      |w_sm N c (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |w_sm N c (k + 1) - w_sm N c k| ≤
        C_tv * (Real.log (2 * (N : ℝ)) + 1)) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ (q₀ : ℕ) (a : ℤ) (β : ℝ),
      1 ≤ q₀ → q₀ ≤ ChenBridge.Q_arc N →
      ‖(∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
            (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
             if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
                 Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
               ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, (w_sm N c p : ℂ) * Ex (β * (p : ℝ))
             else 0)) -
        ((R_M3_main N : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
            (let M_db := Nat.lcm (18 * d_b) q₀
             if ∃ u₀ < M_db, u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀] ∧
                 Nat.Coprime ((u₀ + 2) / sOf c) (M_db / sOf c) then
               ((1 / (M_db.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, (w_sm N c p : ℂ) * Ex (β * (p : ℝ))
             else 0))‖ ≤
        (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) := by
  obtain ⟨C_tv, hCtv_pos, hw_ev⟩ := hw_props
  obtain ⟨C_t, hCt_pos, hCt⟩ := sum_inv_totient_powerset_Ico_le
  have hlog_ev := log_le_rpow_ev (1000 * C_tv * (C_t + 1) ^ 3) 5 (1 / 1000000 : ℝ) (by norm_num)
  have hQ_lt_2N := rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hw_ev, Y_mid_ge_five_and_le_z, Y_mid_le_wM3_ev, DM3_wM3_bounds_ev,
      Db_bounds_ev, hiI_bounds_ev, hlog_ev, hQ_lt_2N, eventually_ge_atTop 100] with
      N hwN ⟨hY5, hYz1, _⟩ hY_wM3 hDM3 hDb hhi hlog5 hQ2N hN100 c hc q₀ a β hq0_pos hq0_le
  let X : ℝ := 2 * (N : ℝ)
  let L : ℝ := Real.log X + 1
  have h2N1 : (1 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < X := by positivity
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ L := by dsimp [L]; linarith only [hlog_nn]
  have hwM3_2N : w_M3' N ≤ 2 * N := hDM3.2.2.2.1.trans hhi.2.1
  have hY_ge : X ^ (55 / 1000000 : ℝ) ≤ (Y_mid N : ℝ) := Nat.le_ceil _
  have hq0_2N : (q₀ : ℝ) ≤ X := by
    have h1 : (q₀ : ℝ) ≤ (ChenBridge.Q_arc N : ℝ) := by exact_mod_cast hq0_le
    have h2 : (ChenBridge.Q_arc N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h3 : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
    dsimp [X]; linarith only [h1, h2, h3, hN1]
  let W : ℂ := ∑ p ∈ hiI N, (w_sm N c p : ℂ) * Ex (β * (p : ℝ))
  let S_M0 : Finset ℕ → ℂ := fun s => ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
    ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
      (if has_crt_cop c q₀ d_b s r₀ then ((1 / ((M0_lcm q₀ d_b s).totient : ℝ) : ℝ) : ℂ) * W else 0)
  let S_db : ℂ := ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
    ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
      (let M_db := Nat.lcm (18 * d_b) q₀
       if ∃ u₀ < M_db, u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀] ∧
           Nat.Coprime ((u₀ + 2) / sOf c) (M_db / sOf c) then
         ((1 / (M_db.totient : ℝ) : ℝ) : ℂ) * W
       else 0)
  change ‖(∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * S_M0 s) - (R_M3_main N : ℂ) * S_db‖ ≤ X ^ (1 - 54 / 1000000 : ℝ)
  rw [R_M3_main_eq_adm_sign N hY5 hDM3.1, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hs_ge5 : ∀ s ∈ R_M3_adm_set N, ∀ q : ℕ, q ∣ s.prod id → Nat.Prime q → 5 ≤ q := fun s hs q hqd hqp => by
    obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hqp.prime hqd
    have hr' := Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 hr)
    rw [(Nat.prime_dvd_prime_iff_eq hqp hr'.2).mp hqr]
    exact (le_max_left 5 (Y_mid N)).trans (Finset.mem_Ico.mp hr'.1).1
  have hcop18_adm : ∀ s ∈ R_M3_adm_set N, Nat.Coprime 18 (s.prod id) := fun s hs => by
    refine Nat.coprime_of_dvd fun p hp hp18 hps => ?_
    have hp5 := hs_ge5 s hs p hps hp; have hp_le : p ≤ 18 := Nat.le_of_dvd (by decide) hp18
    interval_cases p <;> simp_all (config := { decide := true })
  have hcanc : ∀ s ∈ R_M3_adm_set N, Nat.Coprime (s.prod id) q₀ →
      (R_M3_sign s : ℂ) * S_M0 s - ((R_M3_sign s / ((s.prod id).totient : ℝ) : ℝ) : ℂ) * S_db = 0 := by
    intro s hs hcop_sq
    have hs_pos := adm_prod_pos N hs; have hcop18_s := hcop18_adm s hs
    rw [sub_eq_zero, Complex.ofReal_div, div_eq_mul_inv, mul_assoc]; congr 1
    dsimp only [S_M0, S_db]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d_b hd_b => ?_
    have hdb := mem_B_set_props N d_b hd_b; have hcop_dbs := coprime_B_set_adm N d_b hd_b hs
    have hlp := lcm_adm_props hc hq0_pos hdb.1 hdb.2.2.2.2 hs_pos hcop18_s hcop_dbs hcop_sq
    rw [mul_left_comm]; congr 1; conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₀ _ => ?_
    rw [mul_left_comm]; congr 1
    have hcrt := crt_Mdb_to_M0 c q₀ d_b (s.prod id) r₀ hc hq0_pos hdb.1 hdb.2.2.2.2 hs_pos hcop18_s hcop_dbs hcop_sq (hs_ge5 s hs)
    have hiff : has_crt_cop c q₀ d_b s r₀ ↔
        ∃ u₀ < Nat.lcm (18 * d_b) q₀, u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀] ∧
          Nat.Coprime ((u₀ + 2) / sOf c) (Nat.lcm (18 * d_b) q₀ / sOf c) := by
      constructor
      · rintro ⟨u, hu_lt, h1, h2, h3, h4⟩
        have hu_mem : u ∈ (Finset.range (M0_lcm q₀ d_b s)).filter
            (fun u => u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀]) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, h1, h2, h3⟩
        obtain ⟨u₀, hu₀⟩ := hcrt.2.1.mp ⟨u, hu_mem⟩; have hu₀' := Finset.mem_filter.mp hu₀
        exact ⟨u₀, Finset.mem_range.mp hu₀'.1, hu₀'.2.1, hu₀'.2.2.1, hu₀'.2.2.2, (hcrt.2.2 u hu_mem u₀ hu₀).2.mp h4⟩
      · rintro ⟨u₀, hu₀_lt, h1, h2, h3, h4⟩
        have hu₀_mem : u₀ ∈ (Finset.range (Nat.lcm (18 * d_b) q₀)).filter
            (fun u₀ => u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀]) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu₀_lt, h1, h2, h3⟩
        obtain ⟨u, hu⟩ := hcrt.2.1.mpr ⟨u₀, hu₀_mem⟩; have hu' := Finset.mem_filter.mp hu
        exact ⟨u, Finset.mem_range.mp hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2, (hcrt.2.2 u hu u₀ hu₀_mem).2.mpr h4⟩
    by_cases hex : ∃ u₀ < Nat.lcm (18 * d_b) q₀, u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀] ∧
        Nat.Coprime ((u₀ + 2) / sOf c) (Nat.lcm (18 * d_b) q₀ / sOf c)
    · rw [if_pos (hiff.mpr hex), if_pos hex, hlp.2.2.1]; push_cast; ring
    · rw [if_neg (fun h => hex (hiff.mp h)), if_neg hex, mul_zero]
  have hfilt_eq :
      (∑ s ∈ R_M3_adm_set N, ((R_M3_sign s : ℂ) * S_M0 s - ((R_M3_sign s / ((s.prod id).totient : ℝ) : ℝ) : ℂ) * S_db)) =
      ∑ s ∈ (R_M3_adm_set N).filter (fun s => ¬ Nat.Coprime (s.prod id) q₀),
        ((R_M3_sign s : ℂ) * S_M0 s - ((R_M3_sign s / ((s.prod id).totient : ℝ) : ℝ) : ℂ) * S_db) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot =>
      hcanc s hs (by by_contra hnc; exact hnot (Finset.mem_filter.mpr ⟨hs, hnc⟩))).symm
  have hw_sum : ‖W‖ ≤ C_tv * L * X := by
    calc _ ≤ ∑ p ∈ hiI N, ‖(w_sm N c p : ℂ) * Ex (β * (p : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ hiI N, (C_tv * L) := Finset.sum_le_sum fun p hp => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]
          have hbd := (hwN c hc).1 p (Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hp).1.le, (Finset.mem_Ioc.mp hp).2⟩)
          rw [abs_of_nonneg hbd.1]; exact hbd.2
      _ = ((hiI N).card : ℝ) * (C_tv * L) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X * (C_tv * L) := by gcongr; dsimp [hiI, X]; rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le (2 * N) (N_cut N)
      _ = _ := by ring
  have hB_tot : ∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ) ≤ (C_t + 1) * L :=
    sum_inv_totient_B_set_le N C_t (by omega) hCt_pos (by omega : Y_mid N ≤ z_chen N) hCt
  have hphi_lcm : ∀ a b : ℕ, 0 < a → 0 < b →
      (Nat.lcm a b).totient * (Nat.gcd a b).totient = a.totient * b.totient := by
    intro a b ha hb
    have hlcm_pos := Nat.lcm_pos ha hb; have hgcd_pos := Nat.gcd_pos_of_pos_left b ha
    have hlcm_pf : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_union, hlcm_pos.ne', ha.ne', hb.ne', ne_eq, not_false_eq_true, and_true]
      exact ⟨fun ⟨hp, hd⟩ => (hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul a b))).imp (⟨hp, ·⟩) (⟨hp, ·⟩),
        fun h => h.elim (fun ⟨hp, h1⟩ => ⟨hp, h1.trans (Nat.dvd_lcm_left a b)⟩) (fun ⟨hp, h2⟩ => ⟨hp, h2.trans (Nat.dvd_lcm_right a b)⟩)⟩
    have hgcd_pf : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
      ext p; simp only [Nat.mem_primeFactors, Finset.mem_inter, hgcd_pos.ne', ha.ne', hb.ne', ne_eq, not_false_eq_true, and_true]
      exact ⟨fun ⟨hp, hd⟩ => ⟨⟨hp, hd.trans (Nat.gcd_dvd_left a b)⟩, ⟨hp, hd.trans (Nat.gcd_dvd_right a b)⟩⟩,
        fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨hp, Nat.dvd_gcd h1 h2⟩⟩
    have hmul_ab : ((Nat.lcm a b : ℕ) : ℚ) * ((Nat.gcd a b : ℕ) : ℚ) = (a : ℚ) * (b : ℚ) := by
      exact_mod_cast (mul_comm (Nat.lcm a b) (Nat.gcd a b)).trans (Nat.gcd_mul_lcm a b)
    have hrat : (((Nat.lcm a b).totient * (Nat.gcd a b).totient : ℕ) : ℚ) = ((a.totient * b.totient : ℕ) : ℚ) := by
      push_cast
      rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors,
        Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, hlcm_pf, hgcd_pf]
      have hprod := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)
        (f := fun p : ℕ => (1 : ℚ) - (p : ℚ)⁻¹)
      calc _ = (((Nat.lcm a b : ℕ) : ℚ) * ((Nat.gcd a b : ℕ) : ℚ)) *
              ((∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℚ)⁻¹)) *
                (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℚ)⁻¹))) := by ring
        _ = ((a : ℚ) * (b : ℚ)) * ((∏ p ∈ a.primeFactors, (1 - (p : ℚ)⁻¹)) * (∏ p ∈ b.primeFactors, (1 - (p : ℚ)⁻¹))) := by
              rw [hmul_ab, hprod]
        _ = _ := by ring
    exact_mod_cast hrat
  have hq0_over_phi : (q₀ : ℝ) / (q₀.totient : ℝ) ≤ 6 * (C_t + 1) * L := by
    have hprod_eq : (q₀ : ℝ) / (q₀.totient : ℝ) = ∏ p ∈ q₀.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
      have hq : (q₀.totient : ℝ) = (q₀ : ℝ) * ∏ p ∈ q₀.primeFactors, (1 - ((p : ℝ))⁻¹) := by
        have h2 : ((q₀.totient : ℕ) : ℝ) = ((q₀ : ℚ) * ∏ p ∈ q₀.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) := by
          exact_mod_cast Nat.totient_eq_mul_prod_factors q₀
        simpa using h2
      rw [hq, div_mul_eq_div_div, div_self (by exact_mod_cast (by omega : q₀ ≠ 0)), one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith only [hp2], show (p : ℝ) - 1 ≠ 0 by linarith only [hp2]]; ring
    rw [hprod_eq]
    have hsplit_pf : q₀.primeFactors = q₀.primeFactors.filter (· < 5) ∪ q₀.primeFactors.filter (5 ≤ ·) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left, iff_self_and]; intro _; exact lt_or_ge p 5
    have hdisj_pf : Disjoint (q₀.primeFactors.filter (· < 5)) (q₀.primeFactors.filter (5 ≤ ·)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hsplit_pf, Finset.prod_union hdisj_pf]
    have hone_le_prod : ∀ (t : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ t, 1 ≤ f x) → 1 ≤ ∏ x ∈ t, f x := fun t f hf => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.prod_insert has]
        exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hsmall : ∏ p ∈ q₀.primeFactors.filter (· < 5), (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤ 3 := by
      have hsub : q₀.primeFactors.filter (· < 5) ⊆ ({2, 3} : Finset ℕ) := fun p hp => by
        have h1 := Finset.mem_filter.mp hp; have hpr := Nat.prime_of_mem_primeFactors h1.1
        have := hpr.two_le; have := h1.2
        rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
        · simp
        · simp
        · exfalso; rcases Nat.Prime.eq_two_or_odd hpr with h | h <;> omega
      calc _ ≤ ∏ p ∈ ({2, 3} : Finset ℕ), (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
            rw [← Finset.prod_sdiff hsub]
            refine le_mul_of_one_le_left (Finset.prod_nonneg fun p hp => by
              have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
              have : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.mpr h1p; positivity)
              (hone_le_prod _ _ fun p hp => by
                have h1 := (Finset.mem_sdiff.mp hp).1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                rcases h1 with rfl | rfl <;> norm_num)
        _ = 3 := by norm_num
    have hbig : ∏ p ∈ q₀.primeFactors.filter (5 ≤ ·), (1 + (1 : ℝ) / ((p : ℝ) - 1)) ≤ 2 * (C_t + 1) * L := by
      have hsub5 : q₀.primeFactors.filter (5 ≤ ·) ⊆ (Finset.Ico 5 (2 * N + 1)).filter Nat.Prime := fun p hp => by
        have h1 := Finset.mem_filter.mp hp; have hpr := Nat.prime_of_mem_primeFactors h1.1
        have hle : p ≤ q₀ := Nat.le_of_dvd hq0_pos (Nat.dvd_of_mem_primeFactors h1.1)
        have hq_nat : q₀ ≤ 2 * N := by dsimp [X] at hq0_2N; exact_mod_cast hq0_2N
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1.2, by omega⟩, hpr⟩
      have hprod_sum : ∏ p ∈ (Finset.Ico 5 (2 * N + 1)).filter Nat.Prime, (1 + (1 : ℝ) / ((p : ℝ) - 1)) =
          ∑ s ∈ ((Finset.Ico 5 (2 * N + 1)).filter Nat.Prime).powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) := by
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2
        have htot_gen : ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) →
            ((t.prod id).totient : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := fun t ht => by
          induction t using Finset.induction_on with
          | empty => simp
          | @insert p t' hpt ih =>
            have hp := ht p (Finset.mem_insert_self p t')
            have ht' : ∀ q ∈ t', Nat.Prime q := fun q hq => ht q (Finset.mem_insert_of_mem hq)
            have hcop : Nat.Coprime p (t'.prod id) := Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp (ht' q hq)).mpr fun h => hpt (h ▸ hq)
            rw [Finset.prod_insert hpt, Finset.prod_insert hpt, id_eq, Nat.totient_mul hcop,
              Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, ih ht']
        rw [htot_gen s hs_pr, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun p _ => one_div ((p : ℝ) - 1)
      have hlog_add : Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ L := by
        have hle : ((2 * N + 1 : ℕ) : ℝ) ≤ 2 * X := by
          dsimp [X]; push_cast; linarith only [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
        have h1 := (Real.log_le_log (by positivity) hle).trans_eq (Real.log_mul (by norm_num) h2N_pos.ne')
        dsimp [L]; linarith only [h1, Real.log_two_lt_d9]
      calc _ ≤ ∏ p ∈ (Finset.Ico 5 (2 * N + 1)).filter Nat.Prime, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
            rw [← Finset.prod_sdiff hsub5]
            refine le_mul_of_one_le_left (Finset.prod_nonneg fun p hp => by
              have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 1 ≤ p)
              have : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.mpr h1p; positivity)
              (hone_le_prod _ _ fun p hp => by
                have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
                have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith only [hp5]
                have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
                linarith only [this])
        _ = _ := hprod_sum
        _ ≤ C_t * (Real.log ((2 * N + 1 : ℕ) : ℝ) + 1) := hCt 5 (2 * N + 1) le_rfl (by omega)
        _ ≤ 2 * (C_t + 1) * L := by nlinarith only [hlog_add, hlog1, hCt_pos]
    have hbig_nn : 0 ≤ ∏ p ∈ q₀.primeFactors.filter (5 ≤ ·), (1 + (1 : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => by
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        have : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith only [hp5]
        positivity
    exact (mul_le_mul hsmall hbig hbig_nn (by norm_num)).trans_eq (by ring)
  have hr0_bound : ∀ A : ℕ, 0 < A → Nat.Coprime 18 A →
      ∀ P : ℕ → Prop, (∀ r₀, P r₀ → ∃ u, A ∣ u ∧ u ≡ r₀ [MOD q₀]) →
      (∑ r₀ ∈ Finset.range q₀, if P r₀ then (1 : ℝ) / ((Nat.lcm (18 * A) q₀).totient : ℝ) else 0) ≤
        3 * ((q₀ : ℝ) / (q₀.totient : ℝ)) / (A.totient : ℝ) := by
    intro A hA hcop18A P hP
    let g := Nat.gcd A q₀
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₀ hA
    have hg_q0 : g ∣ q₀ := Nat.gcd_dvd_right A q₀
    have hcard_r0 : ((Finset.range q₀).filter P).card ≤ q₀ / g := by
      have hsub : (Finset.range q₀).filter P ⊆ (Finset.range (q₀ / g)).image (fun t => g * t) := fun r₀ hr₀ => by
        have h1 := Finset.mem_filter.mp hr₀
        obtain ⟨u, hAu, hu_mod⟩ := hP r₀ h1.2
        obtain ⟨t, rfl⟩ := (Nat.ModEq.dvd_iff (hu_mod.of_dvd hg_q0) dvd_rfl).mp ((Nat.gcd_dvd_left A q₀).trans hAu)
        exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ((Nat.lt_div_iff_mul_lt' hg_q0 t).mpr (Finset.mem_range.mp h1.1)), rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hphi_id := hphi_lcm (18 * A) q₀ (by positivity) hq0_pos
    rw [Nat.totient_mul hcop18A, show Nat.totient 18 = 6 by decide] at hphi_id
    have hgcd_le : Nat.gcd (18 * A) q₀ ≤ 18 * g := by
      refine Nat.le_of_dvd (by positivity) ?_
      rw [show 18 * g = Nat.gcd (18 * A) (18 * q₀) from (Nat.gcd_mul_left 18 A q₀).symm]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left q₀ 18))
    have hphi_lcm_pos : (0 : ℝ) < ((Nat.lcm (18 * A) q₀).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.lcm_pos (by positivity) hq0_pos)
    have hphi_A_pos : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
    have hphi_q0_pos : (0 : ℝ) < (q₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0_pos
    have hg_r_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hcard_r : (((Finset.range q₀).filter P).card : ℝ) ≤ (q₀ : ℝ) / (g : ℝ) :=
      (by exact_mod_cast hcard_r0 : _ ≤ ((q₀ / g : ℕ) : ℝ)).trans Nat.cast_div_le
    have hphi_id_r : ((Nat.lcm (18 * A) q₀).totient : ℝ) * ((Nat.gcd (18 * A) q₀).totient : ℝ) =
        6 * (A.totient : ℝ) * (q₀.totient : ℝ) := by exact_mod_cast hphi_id
    have hphi_g_r : ((Nat.gcd (18 * A) q₀).totient : ℝ) ≤ 18 * (g : ℝ) := by
      exact_mod_cast (Nat.totient_le _).trans hgcd_le
    have hinv_lcm : (1 : ℝ) / ((Nat.lcm (18 * A) q₀).totient : ℝ) ≤
        (3 * (g : ℝ)) / ((A.totient : ℝ) * (q₀.totient : ℝ)) := by
      rw [div_le_div_iff₀ hphi_lcm_pos (mul_pos hphi_A_pos hphi_q0_pos)]
      have := mul_le_mul_of_nonneg_left hphi_g_r hphi_lcm_pos.le
      rw [hphi_id_r] at this; linarith only [this]
    calc _ = (((Finset.range q₀).filter P).card : ℝ) * (1 / ((Nat.lcm (18 * A) q₀).totient : ℝ)) := by ring
      _ ≤ ((q₀ : ℝ) / (g : ℝ)) * ((3 * (g : ℝ)) / ((A.totient : ℝ) * (q₀.totient : ℝ))) :=
          mul_le_mul hcard_r hinv_lcm (by positivity) (by positivity)
      _ = 3 * ((q₀ : ℝ) / (q₀.totient : ℝ)) / (A.totient : ℝ) := by
          field_simp [hg_r_pos.ne', hphi_A_pos.ne', hphi_q0_pos.ne']
  have hS_norm : ∀ (m_fac : ℕ) (hm_pos : 0 < m_fac) (hcop18m : Nat.Coprime 18 m_fac)
      (hcop_bm : ∀ d_b ∈ B_set N, Nat.Coprime d_b m_fac)
      (P : ℕ → ℕ → Prop) (hP : ∀ d_b r₀, P d_b r₀ → ∃ u, d_b * m_fac ∣ u ∧ u ≡ r₀ [MOD q₀]),
      ‖∑ d_b ∈ B_set N, (w_U N d_b : ℂ) * ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          (if P d_b r₀ then ((1 / ((Nat.lcm (18 * (d_b * m_fac)) q₀).totient : ℝ) : ℝ) : ℂ) * W else 0)‖ ≤
        (1 / (m_fac.totient : ℝ)) * (18 * (C_t + 1) ^ 2 * C_tv * L ^ 3 * X) := by
    intro m_fac hm_pos hcop18m hcop_bm P hP
    calc _ ≤ ∑ d_b ∈ B_set N, (3 * ((q₀ : ℝ) / (q₀.totient : ℝ)) / ((d_b * m_fac).totient : ℝ)) * ‖W‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_b hd_b => ?_)
          have hdb := mem_B_set_props N d_b hd_b
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine (mul_le_of_le_one_left (norm_nonneg _) (abs_w_U_le_one N d_b)).trans ?_
          calc _ ≤ ∑ r₀ ∈ Finset.range q₀,
                  (if P d_b r₀ then (1 : ℝ) / ((Nat.lcm (18 * (d_b * m_fac)) q₀).totient : ℝ) else 0) * ‖W‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₀ _ => by
                  rw [norm_mul, norm_Ex, one_mul]; split_ifs
                  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                  · simp)
            _ = (∑ r₀ ∈ Finset.range q₀, if P d_b r₀ then (1 : ℝ) / ((Nat.lcm (18 * (d_b * m_fac)) q₀).totient : ℝ) else 0) * ‖W‖ := by
                rw [← Finset.sum_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (hr0_bound (d_b * m_fac) (Nat.mul_pos hdb.1 hm_pos) (hdb.2.2.2.2.mul_right hcop18m) (P d_b) (hP d_b))
                (norm_nonneg _)
      _ = (1 / (m_fac.totient : ℝ)) * (3 * ((q₀ : ℝ) / (q₀.totient : ℝ)) *
            (∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ)) * ‖W‖) := by
          rw [show ∀ x y z w : ℝ, x * (y * z * w) = (x * y * w) * z by intros; ring, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d_b hd_b => ?_
          rw [Nat.totient_mul (hcop_bm d_b hd_b), Nat.cast_mul]; ring
      _ ≤ (1 / (m_fac.totient : ℝ)) * (3 * (6 * (C_t + 1) * L) * ((C_t + 1) * L) * (C_tv * L * X)) := by gcongr
      _ = _ := by ring
  have hnoncop_term : ∀ s ∈ (R_M3_adm_set N).filter (fun s => ¬ Nat.Coprime (s.prod id) q₀),
      ‖(R_M3_sign s : ℂ) * S_M0 s - ((R_M3_sign s / ((s.prod id).totient : ℝ) : ℝ) : ℂ) * S_db‖ ≤
        (1 / ((s.prod id).totient : ℝ)) * (36 * (C_t + 1) ^ 2 * C_tv * L ^ 3 * X) := by
    intro s hs
    have hs_mem := (Finset.mem_filter.mp hs).1
    have hcop18_s := hcop18_adm s hs_mem
    have h1 : ‖(R_M3_sign s : ℂ) * S_M0 s‖ ≤
        (1 / ((s.prod id).totient : ℝ)) * (18 * (C_t + 1) ^ 2 * C_tv * L ^ 3 * X) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_R_M3_sign, one_mul]
      have hrew : S_M0 s = ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) * ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          (if has_crt_cop c q₀ d_b s r₀ then ((1 / ((Nat.lcm (18 * (d_b * s.prod id)) q₀).totient : ℝ) : ℝ) : ℂ) * W else 0) :=
        Finset.sum_congr rfl fun d_b hd_b => congrArg _ <| Finset.sum_congr rfl fun r₀ _ => congrArg _ <| by
          have hlcm : M0_lcm q₀ d_b s = Nat.lcm (18 * (d_b * s.prod id)) q₀ := by
            dsimp [M0_lcm]; rw [((mem_B_set_props N d_b hd_b).2.2.2.2.mul_right hcop18_s).lcm_eq_mul]
          split_ifs <;> simp [hlcm]
      rw [hrew]
      convert hS_norm (s.prod id) (adm_prod_pos N hs_mem) hcop18_s (fun d_b hd_b => coprime_B_set_adm N d_b hd_b hs_mem)
        (fun d_b r₀ => has_crt_cop c q₀ d_b s r₀) (fun _ _ ⟨u, _, _, h2, h3, _⟩ => ⟨u, h2, h3⟩)
    have h2 : ‖((R_M3_sign s / ((s.prod id).totient : ℝ) : ℝ) : ℂ) * S_db‖ ≤
        (1 / ((s.prod id).totient : ℝ)) * (18 * (C_t + 1) ^ 2 * C_tv * L ^ 3 * X) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_R_M3_sign, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let P_db : ℕ → ℕ → Prop := fun d_b r₀ =>
        ∃ u₀ < Nat.lcm (18 * d_b) q₀, u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀] ∧
          Nat.Coprime ((u₀ + 2) / sOf c) (Nat.lcm (18 * d_b) q₀ / sOf c)
      have hrew : S_db = ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) * ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          (@ite ℂ (P_db d_b r₀) (Classical.propDecidable _)
            (((1 / ((Nat.lcm (18 * (d_b * 1)) q₀).totient : ℝ) : ℝ) : ℂ) * W) 0) :=
        Finset.sum_congr rfl fun d_b _ => congrArg _ <| Finset.sum_congr rfl fun r₀ _ => congrArg _ <| by
          dsimp only
          by_cases h : ∃ u₀ < Nat.lcm (18 * d_b) q₀, u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀] ∧
              Nat.Coprime ((u₀ + 2) / sOf c) (Nat.lcm (18 * d_b) q₀ / sOf c)
          · rw [if_pos h, if_pos (show P_db d_b r₀ from h), mul_one]
          · rw [if_neg h, if_neg (show ¬ P_db d_b r₀ from h)]
      rw [hrew]
      exact (hS_norm 1 one_pos (Nat.coprime_one_right 18) (fun d_b _ => Nat.coprime_one_right d_b)
        P_db (fun _ _ ⟨u₀, _, _, h2, h3, _⟩ => ⟨u₀, by simpa using h2, h3⟩)).trans_eq (by
          rw [Nat.totient_one, Nat.cast_one, div_one, one_mul])
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  rw [hfilt_eq]
  have hnc_sum := noncoprime_adm_q0_sum_le N q₀ C_t hN100 hCt_pos hY5 hY_ge hq0_pos hq0_2N hY_wM3 hwM3_2N hCt
  calc _ ≤ ∑ s ∈ (R_M3_adm_set N).filter (fun s => ¬ Nat.Coprime (s.prod id) q₀),
          (1 / ((s.prod id).totient : ℝ)) * (36 * (C_t + 1) ^ 2 * C_tv * L ^ 3 * X) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hnoncop_term)
    _ = (∑ s ∈ (R_M3_adm_set N).filter (fun s => ¬ Nat.Coprime (s.prod id) q₀), (1 : ℝ) / ((s.prod id).totient : ℝ)) *
          (36 * (C_t + 1) ^ 2 * C_tv * L ^ 3 * X) := by rw [← Finset.sum_mul]
    _ ≤ ((4 * (C_t + 1) * L ^ 2) * X ^ (-55 / 1000000 : ℝ)) * (36 * (C_t + 1) ^ 2 * C_tv * L ^ 3 * X) :=
        mul_le_mul_of_nonneg_right hnc_sum (by positivity)
    _ = (144 * C_tv * (C_t + 1) ^ 3 * L ^ 5) * (X ^ (-55 / 1000000 : ℝ) * X) := by ring
    _ ≤ X ^ (1 / 1000000 : ℝ) * (X ^ (-55 / 1000000 : ℝ) * X) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hle : 144 * C_tv * (C_t + 1) ^ 3 ≤ 1000 * C_tv * (C_t + 1) ^ 3 := by
          have : (0 : ℝ) ≤ C_tv * (C_t + 1) ^ 3 := by positivity
          linarith only [this]
        exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hlog5
    _ = X ^ (1 - 54 / 1000000 : ℝ) := by
        rw [show X ^ (1 / 1000000 : ℝ) * (X ^ (-55 / 1000000 : ℝ) * X) =
          (X ^ (1 / 1000000 : ℝ) * X ^ (-55 / 1000000 : ℝ)) * X ^ (1 : ℝ) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]; congr 1; norm_num

/-- Complex Abel summation for `f p * ((w p : ℂ) * Ex (β * p))` on `Ioc L U`. -/
private lemma abel_weighted_Ex_Ioc {L U : ℕ} (f : ℕ → ℂ) (w : ℕ → ℝ) (β B : ℝ)
    (hLU : L ≤ U) (hB : 0 ≤ B)
    (hpart : ∀ k ∈ Finset.Ioc L U, ‖∑ p ∈ Finset.Ioc L k, f p‖ ≤ B) :
    ‖∑ p ∈ Finset.Ioc L U, f p * ((w p : ℂ) * Ex (β * (p : ℝ)))‖ ≤
      (|w U| + ∑ k ∈ Finset.Ico (L + 1) U, |w (k + 1) - w k| +
        2 * Real.pi * |β| * ∑ k ∈ Finset.Ico (L + 1) U, |w k|) * B := by
  by_cases hlt : L < U
  · let S : ℕ → ℂ := fun k => ∑ p ∈ Finset.Ioc L k, f p
    let W : ℕ → ℂ := fun p => (w p : ℂ) * Ex (β * (p : ℝ))
    have hdiff : ∀ p ∈ Finset.Ioc L U, f p = S p - S (p - 1) := fun p hp => by
      have hLp : L < p := (Finset.mem_Ioc.mp hp).1
      have hsp : Finset.Ioc L p = insert p (Finset.Ioc L (p - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : p ∉ Finset.Ioc L (p - 1) := by simp only [Finset.mem_Ioc]; omega
      dsimp [S]; rw [hsp, Finset.sum_insert hnot]; ring
    have htel : ∀ M : ℕ, L + 1 ≤ M →
        ∑ p ∈ Finset.Ioc L M, (S p - S (p - 1)) * W p =
          S M * W M + ∑ k ∈ Finset.Ico (L + 1) M, S k * (W k - W (k + 1)) := by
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
        rw [hI, Finset.sum_insert hnot, ihm, Finset.sum_Ico_succ_top hm, Nat.add_sub_cancel]; ring
    have hW_diff : ∀ k : ℕ, ‖W k - W (k + 1)‖ ≤ |w (k + 1) - w k| + 2 * Real.pi * |β| * |w k| := fun k => by
      have heq : W k - W (k + 1) =
          -(((w (k + 1) - w k : ℝ) : ℂ) * Ex (β * ((k + 1 : ℕ) : ℝ))) +
            (w k : ℂ) * (Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ))) := by
        dsimp [W]; push_cast; ring
      have hEx_step : ‖Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ))‖ ≤ 2 * Real.pi * |β| := by
        have h1 : Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ)) = Ex (β * (k : ℝ)) * (1 - Ex β) := by
          rw [mul_sub, mul_one, ← Ex_add]; congr 2; push_cast; ring
        rw [h1, norm_mul, norm_Ex, one_mul, norm_sub_rev]
        exact norm_Ex_sub_one_le_two_pi β
      rw [heq]
      calc _ ≤ ‖-(((w (k + 1) - w k : ℝ) : ℂ) * Ex (β * ((k + 1 : ℕ) : ℝ)))‖ +
              ‖(w k : ℂ) * (Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ)))‖ := norm_add_le _ _
        _ = |w (k + 1) - w k| + |w k| * ‖Ex (β * (k : ℝ)) - Ex (β * ((k + 1 : ℕ) : ℝ))‖ := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one,
              norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |w (k + 1) - w k| + |w k| * (2 * Real.pi * |β|) := by gcongr
        _ = _ := by ring
    change ‖∑ p ∈ Finset.Ioc L U, f p * W p‖ ≤ _
    rw [Finset.sum_congr rfl fun p hp => by rw [hdiff p hp], htel U hlt]
    calc _ ≤ ‖S U * W U‖ + ∑ k ∈ Finset.Ico (L + 1) U, ‖S k * (W k - W (k + 1))‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ B * |w U| + ∑ k ∈ Finset.Ico (L + 1) U, B * (|w (k + 1) - w k| + 2 * Real.pi * |β| * |w k|) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
          · rw [norm_mul, show ‖W U‖ = |w U| by dsimp [W]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_Ex, mul_one]]
            exact mul_le_mul_of_nonneg_right (hpart U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩)) (abs_nonneg _)
          · rw [norm_mul]
            exact mul_le_mul (hpart k (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
              (Finset.mem_Ico.mp hk).2.le⟩)) (hW_diff k) (norm_nonneg _) hB
      _ = (|w U| + ∑ k ∈ Finset.Ico (L + 1) U, |w (k + 1) - w k| +
            2 * Real.pi * |β| * ∑ k ∈ Finset.Ico (L + 1) U, |w k|) * B := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    exact mul_nonneg (by positivity) hB

set_option maxHeartbeats 2400000 in
/-- Shared `C_sum - D_sum` bound via `stage2_major_G2w_ap_approx_at` + Abel summation. -/
lemma stage2E_C_sub_D_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0})
    (w_sm : ℕ → ℕ → ℕ → ℝ)
    (hw_props : ∃ C_tv : ℝ, 0 < C_tv ∧ ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18,
      (∀ p ∈ Finset.Icc (N_cut N) (2 * N), 0 ≤ w_sm N c p ∧ w_sm N c p ≤ C_tv * (Real.log (2 * (N : ℝ)) + 1)) ∧
      |w_sm N c (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N) (2 * N), |w_sm N c (k + 1) - w_sm N c k| ≤
        C_tv * (Real.log (2 * (N : ℝ)) + 1)) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ (q₀ : ℕ) (a : ℤ) (θ : ℝ),
      1 ≤ q₀ → q₀ ≤ ChenBridge.Q_arc N →
      |θ - (a : ℝ) / (q₀ : ℝ)| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ)) →
      let β := θ - (a : ℝ) / (q₀ : ℝ)
      ‖((R_M3_main N : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
            (let M_db := Nat.lcm (18 * d_b) q₀
             if ∃ u₀ < M_db, u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀] ∧
                 Nat.Coprime ((u₀ + 2) / sOf c) (M_db / sOf c) then
               ((1 / (M_db.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, (w_sm N c p : ℂ) * Ex (β * (p : ℝ))
             else 0)) -
        ((R_M3_main N : ℂ) * ∑ p ∈ hiI N,
          if p ≡ c [MOD 18] then
            ((w_sm N c p * B_U N p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ))
          else 0)‖ ≤
        (2 * (N : ℝ)) ^ (1 - 10 / 10000 : ℝ) := by
  obtain ⟨C_tv, hCtv_pos, hw_ev⟩ := hw_props
  obtain ⟨_, _, hRM3_ev⟩ := R_M3_main_pos_and_bound
  obtain ⟨C_m, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  obtain ⟨C_t, hCt_pos, hCt⟩ := sum_inv_totient_powerset_Ico_le
  have hlog_ev := log_le_rpow_ev (100000 * C_tv * (C_t + 1) * (C_m + 1)) 4 (1 / 10000 : ℝ) (by norm_num)
  have hrp17 := rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 17 / 10000)
  have hrp44 := rpow_ev_ge_2c (1000 * (C_m + 1)) (by norm_num : (0 : ℝ) < 1 - 44 / 10000)
  have hlog_sub := log_le_rpow_ev (1000 * (C_m + 1)) 2 (1 - 44 / 10000 : ℝ) (by norm_num)
  filter_upwards [hw_ev, hRM3_ev, B_U_eq_Bset exps,
      stage2_major_G2w_ap_approx_at inps, w_N_bounds_ev4 inps, N_cut4_bounds_ev,
      P_two_bounds_ev, Y_mid_ge_five_and_le_z, Db_bounds_ev, hiI_bounds_ev,
      hlog_ev, hrp17, hrp44, hlog_sub, eventually_ge_atTop 100] with
      N hwN hRM3 hBU_eq hG2w_ap hwN4 hNc4 hP2 ⟨hY5, _, _⟩ hDb hhi hlog4 h17 h44 hlog_s hN100
      c hc q₀ a θ hq0_pos hq0_le hθ_bd
  intro β
  let X : ℝ := 2 * (N : ℝ)
  let L : ℝ := Real.log X + 1
  have h2N1 : (1 : ℝ) ≤ X := by dsimp [X]; exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < X := by positivity
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ L := by dsimp [L]; linarith only [hlog_nn]
  obtain ⟨hsOf_cases, hsOf_pos, hsOf_18, hs3, hsOf_c2⟩ := sOf_basic c
  let cond_db : ℕ → ℕ → Prop := fun d_b r₀ =>
    let M_db := Nat.lcm (18 * d_b) q₀
    ∃ u₀ < M_db, u₀ ≡ c [MOD 18] ∧ d_b ∣ u₀ ∧ u₀ ≡ r₀ [MOD q₀] ∧
      Nat.Coprime ((u₀ + 2) / sOf c) (M_db / sOf c)
  have hD_rew :
      (∑ p ∈ hiI N, if p ≡ c [MOD 18] then
          ((w_sm N c p * B_U N p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
      ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          (if cond_db d_b r₀ then
             ∑ p ∈ hiI N,
               (if p ≡ c [MOD 18] ∧ d_b ∣ p ∧ p ≡ r₀ [MOD q₀] then (G_tw N c p : ℂ) else 0) *
                 ((w_sm N c p : ℂ) * Ex (β * (p : ℝ)))
           else 0) := by
    have h1 : (∑ p ∈ hiI N, if p ≡ c [MOD 18] then
          ((w_sm N c p * B_U N p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
        ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          ∑ p ∈ hiI N, if p ≡ c [MOD 18] ∧ d_b ∣ p then
            ((w_sm N c p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0 := by
      have hterm : ∀ p ∈ hiI N,
          (if p ≡ c [MOD 18] then ((w_sm N c p * B_U N p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
          ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
            if p ≡ c [MOD 18] ∧ d_b ∣ p then ((w_sm N c p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0 := fun p hp => by
        have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp).1; omega
        by_cases hpc : p ≡ c [MOD 18]
        · rw [if_pos hpc, hBU_eq hp_pos]
          simp only [hpc, true_and, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun d_b _ => by split_ifs <;> (try simp) <;> ring
        · rw [if_neg hpc]; exact (Finset.sum_eq_zero fun _ _ => by simp [hpc]).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [h1]; refine Finset.sum_congr rfl fun d_b hd_b => congrArg _ ?_
    have hdb := mem_B_set_props N d_b hd_b
    have hpart_r0 : (∑ p ∈ hiI N, if p ≡ c [MOD 18] ∧ d_b ∣ p then
          ((w_sm N c p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
        ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          ∑ p ∈ hiI N,
            (if p ≡ c [MOD 18] ∧ d_b ∣ p ∧ p ≡ r₀ [MOD q₀] then (G_tw N c p : ℂ) else 0) *
              ((w_sm N c p : ℂ) * Ex (β * (p : ℝ))) := by
      have hinner : ∀ p ∈ hiI N,
          (if p ≡ c [MOD 18] ∧ d_b ∣ p then ((w_sm N c p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) =
          ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
            ((if p ≡ c [MOD 18] ∧ d_b ∣ p ∧ p ≡ r₀ [MOD q₀] then (G_tw N c p : ℂ) else 0) *
              ((w_sm N c p : ℂ) * Ex (β * (p : ℝ)))) := fun p _ => by
        rw [Finset.sum_eq_single (p % q₀)]
        · by_cases hcond : p ≡ c [MOD 18] ∧ d_b ∣ p
          · rw [if_pos hcond, if_pos ⟨hcond.1, hcond.2, (Nat.mod_modEq p q₀).symm⟩]
            have hEx_split : Ex (θ * (p : ℝ)) = Ex (((a : ℝ) * ((p % q₀ : ℕ) : ℝ)) / (q₀ : ℝ)) * Ex (β * (p : ℝ)) := by
              have hdiv_mod : (p : ℝ) = (q₀ : ℝ) * ((p / q₀ : ℕ) : ℝ) + ((p % q₀ : ℕ) : ℝ) := by
                exact_mod_cast (Nat.div_add_mod p q₀).symm
              have hq0_ne : (q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
              have harg : θ * (p : ℝ) = ((a * ((p / q₀ : ℕ) : ℤ) : ℤ) : ℝ) +
                  (((a : ℝ) * ((p % q₀ : ℕ) : ℝ)) / (q₀ : ℝ) + β * (p : ℝ)) := by
                rw [Int.cast_mul, Int.cast_natCast]; dsimp [β]; rw [hdiv_mod]; field_simp [hq0_ne]; ring
              rw [harg, Ex_add, Ex_int, one_mul, Ex_add]
            rw [hEx_split, Complex.ofReal_mul]; ring
          · rw [if_neg hcond, if_neg (fun h => hcond ⟨h.1, h.2.1⟩)]; simp
        · intro r₀ hr₀ hne
          have hnot : ¬ (p ≡ r₀ [MOD q₀]) := fun h => hne (by
            change p % q₀ = r₀ % q₀ at h; rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr₀)] at h; exact h.symm)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.mod_lt p hq0_pos)) h
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hpart_r0]; refine Finset.sum_congr rfl fun r₀ _ => congrArg _ ?_
    let M_db := Nat.lcm (18 * d_b) q₀
    by_cases hex : cond_db d_b r₀
    · rw [if_pos hex]
    · rw [if_neg hex]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases hcond : p ≡ c [MOD 18] ∧ d_b ∣ p ∧ p ≡ r₀ [MOD q₀]
      · have hcrt := crt_R18_db_s_q0_iff c q₀ d_b 1 r₀ hq0_pos hdb.1 one_pos
        rw [show Nat.lcm 18 (d_b * 1) = 18 * d_b by rw [mul_one, hdb.2.2.2.2.lcm_eq_mul]] at hcrt
        obtain ⟨u₀, hu₀_mem, hpu0⟩ := (hcrt.2 p).mp ⟨hcond.1, by simpa using hcond.2.1, hcond.2.2⟩
        have hu₀_f := Finset.mem_filter.mp hu₀_mem
        have hnot_cop : ¬ Nat.Coprime ((u₀ + 2) / sOf c) (M_db / sOf c) :=
          fun hcop => hex ⟨u₀, Finset.mem_range.mp hu₀_f.1, hu₀_f.2.1, by simpa using hu₀_f.2.2.1, hu₀_f.2.2.2, hcop⟩
        obtain ⟨q, hq_pr, hq_gcd⟩ := Nat.exists_prime_and_dvd hnot_cop
        have hq_u := hq_gcd.trans (Nat.gcd_dvd_left _ _)
        have hq_M := hq_gcd.trans (Nat.gcd_dvd_right _ _)
        have hcop6 := coprime_sOf_div_six hc hu₀_f.2.1
        have hq_ge5 : 5 ≤ q := by
          have hq2 : q ≠ 2 := fun h => by
            have := Nat.dvd_gcd (h ▸ hq_u) (by decide : 2 ∣ 6); rw [hcop6.2.gcd_eq_one] at this; omega
          have hq3 : q ≠ 3 := fun h => by
            have := Nat.dvd_gcd (h ▸ hq_u) (by decide : 3 ∣ 6); rw [hcop6.2.gcd_eq_one] at this; omega
          have := hq_pr.two_le; have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq_pr) (by decide); omega
        have hsOf_u2 : sOf c ∣ u₀ + 2 :=
          (Nat.ModEq.dvd_iff ((hu₀_f.2.1.of_dvd hsOf_18).add_right 2) dvd_rfl).mpr hsOf_c2
        have h18_Mdb : 18 ∣ M_db := (dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _)
        have hq_u2 : q ∣ u₀ + 2 := by have := hq_u.trans (dvd_mul_left _ (sOf c)); rwa [Nat.mul_div_cancel' hsOf_u2] at this
        have hq_Mdb : q ∣ M_db := by have := hq_M.trans (dvd_mul_left _ (sOf c)); rwa [Nat.mul_div_cancel' (hsOf_18.trans h18_Mdb)] at this
        have hq_q0 : q ∣ q₀ := by
          rcases hq_pr.dvd_mul.mp (hq_Mdb.trans (Nat.lcm_dvd_mul _ _)) with h18d | hq0
          · rcases hq_pr.dvd_mul.mp h18d with h18 | hdb'
            · exfalso; have := Nat.le_of_dvd (by decide) h18
              interval_cases q <;> first | exact absurd hq_pr (by decide) | exact absurd h18 (by decide)
            · exfalso
              have hq2 : q ∣ 2 := (Nat.dvd_add_right (hdb'.trans (by simpa using hu₀_f.2.2.1))).mp hq_u2
              have := Nat.le_of_dvd (by decide) hq2; omega
          · exact hq0
        have hq_lt_P2 : q < P_two N := lt_of_le_of_lt ((Nat.le_of_dvd hq0_pos hq_q0).trans hq0_le) hP2.2.2.2.1
        have hq_p2 : q ∣ p + 2 := (Nat.ModEq.dvd_iff ((hpu0.of_dvd hq_Mdb).add_right 2) dvd_rfl).mpr hq_u2
        have hc5 : cramer5 (P_two N - 1) (p + 2) = 0 := by
          unfold cramer5; rw [if_neg]; push Not
          exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_ge5, by have := hP2.1; omega⟩, hq_pr⟩, hq_p2⟩
        have hG0 : G_tw N c p = 0 := by unfold G_tw; rw [hc5]; ring
        simp [hcond, hG0]
      · simp [hcond]
  rw [hD_rew, ← mul_sub, ← Finset.sum_sub_distrib]
  let G_y : ℕ → ℝ := fun y => w_N N (min (2 * N) y) * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) y
  have hmn_bd : modelNorm5 (P_two N - 1) ≤ C_m * L := by
    have hP_le : ((P_two N - 1 : ℕ) : ℝ) ≤ X := by
      have := hP2.2.2.2.2.2.1; have := hhi.2.1; dsimp [X]; exact_mod_cast (by omega : P_two N - 1 ≤ 2 * N)
    have h1 := hCm (P_two N - 1) (by have := hP2.1; omega)
    have hlog_le := Real.log_le_log (by exact_mod_cast (by have := hP2.1; omega : 0 < P_two N - 1)) hP_le
    exact h1.trans (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith only [hlog_le]) hCm_pos.le)
  have htail_le : 100 * (C_m + 1) * L ^ 2 + 10 ≤ X ^ (1 - 44 / 10000 : ℝ) := by
    have h1_prod : (1 : ℝ) ≤ (C_m + 1) * L ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith only [hCm_pos]) (one_le_pow₀ hlog1)
    have h200 : 200 * (C_m + 1) * L ^ 2 ≤ 1000 * (C_m + 1) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hCm_pos]) (sq_nonneg _)
    linarith only [h1_prod, h200, hlog_s]
  have hterm_ap : ∀ d_b ∈ B_set N, ∀ r₀ ∈ Finset.range q₀,
      let M_db := Nat.lcm (18 * d_b) q₀
      ‖(if cond_db d_b r₀ then
          ((1 / (M_db.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, (w_sm N c p : ℂ) * Ex (β * (p : ℝ))
        else 0) -
       (if cond_db d_b r₀ then
          ∑ p ∈ hiI N,
            (if p ≡ c [MOD 18] ∧ d_b ∣ p ∧ p ≡ r₀ [MOD q₀] then (G_tw N c p : ℂ) else 0) *
              ((w_sm N c p : ℂ) * Ex (β * (p : ℝ)))
        else 0)‖ ≤
      (C_tv * L * (1 + 2 * Real.pi * |β| * X)) * (3 * X ^ (1 - 44 / 10000 : ℝ)) := by
    intro d_b hd_b r₀ _ M_db
    by_cases hex : cond_db d_b r₀
    · rw [if_pos hex, if_pos hex]
      rcases hex with ⟨u₀, hu₀_lt, hu₀_18, hu₀_db, hu₀_q0, hu₀_cop⟩
      have hdb := mem_B_set_props N d_b hd_b
      have hMdb_pos : 0 < M_db := Nat.lcm_pos (Nat.mul_pos (by decide) hdb.1) hq0_pos
      have h18_Mdb : 18 ∣ M_db := (dvd_mul_right 18 d_b).trans (Nat.dvd_lcm_left _ _)
      have hsOf_Mdb : sOf c ∣ M_db := hsOf_18.trans h18_Mdb
      have hsOf_u2 : sOf c ∣ u₀ + 2 := (Nat.ModEq.dvd_iff ((hu₀_18.of_dvd hsOf_18).add_right 2) dvd_rfl).mpr hsOf_c2
      have hcrt := crt_R18_db_s_q0_iff c q₀ d_b 1 r₀ hq0_pos hdb.1 one_pos
      rw [show Nat.lcm 18 (d_b * 1) = 18 * d_b by rw [mul_one, hdb.2.2.2.2.lcm_eq_mul]] at hcrt
      have hu₀_mem : u₀ ∈ (Finset.range M_db).filter (fun u => u ≡ c [MOD 18] ∧ d_b * 1 ∣ u ∧ u ≡ r₀ [MOD q₀]) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu₀_lt, hu₀_18, by simpa using hu₀_db, hu₀_q0⟩
      have hcong_iff : ∀ p : ℕ, (p ≡ c [MOD 18] ∧ d_b ∣ p ∧ p ≡ r₀ [MOD q₀]) ↔ p ≡ u₀ [MOD M_db] := fun p =>
        ⟨fun h => let ⟨u₁, hu₁, hpu₁⟩ := (hcrt.2 p).mp ⟨h.1, by simpa using h.2.1, h.2.2⟩
          (Finset.card_le_one.mp hcrt.1 u₁ hu₁ u₀ hu₀_mem) ▸ hpu₁,
         fun h => let h1 := (hcrt.2 p).mpr ⟨u₀, hu₀_mem, h⟩; ⟨h1.1, by simpa using h1.2.1, h1.2.2⟩⟩
      have hrew_diff :
          ((1 / (M_db.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, (w_sm N c p : ℂ) * Ex (β * (p : ℝ)) -
          ∑ p ∈ hiI N, (if p ≡ c [MOD 18] ∧ d_b ∣ p ∧ p ≡ r₀ [MOD q₀] then (G_tw N c p : ℂ) else 0) *
            ((w_sm N c p : ℂ) * Ex (β * (p : ℝ))) =
          ∑ p ∈ hiI N, (((1 / (M_db.totient : ℝ)) - if p ≡ u₀ [MOD M_db] then G_tw N c p else 0 : ℝ) : ℂ) *
            ((w_sm N c p : ℂ) * Ex (β * (p : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by simp only [hcong_iff p, Complex.ofReal_sub]; split_ifs <;> simp <;> ring
      rw [hrew_diff]
      let M' := M_db / sOf c; let u' := (u₀ + 2) / sOf c
      have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hMdb_pos hsOf_Mdb) hsOf_pos
      have hM'_le : M' ≤ (2 * N) ^ 2 := by
        have hMdb_le : M_db ≤ 18 * D_b N * ChenBridge.Q_arc N :=
          (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) hdb.1) hq0_pos)
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans
            (Nat.mul_le_mul (Nat.mul_le_mul_left 18 hdb.2.1) hq0_le)
        have hDb_le : (D_b N : ℝ) ≤ X ^ (16 / 10000 : ℝ) := Nat.floor_le (by positivity)
        have hQa_le : (ChenBridge.Q_arc N : ℝ) ≤ 2 * X ^ (17 / 10000 : ℝ) := by
          have h1 : (ChenBridge.Q_arc N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ X ^ (17 / 10000 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by dsimp [X]; linarith only [h2N1]) (by norm_num)
          have h3 : (1 : ℝ) ≤ X ^ (17 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
          linarith only [h1, h2, h3]
        have hprod_le : ((18 * D_b N * ChenBridge.Q_arc N : ℕ) : ℝ) ≤ X ^ 2 := by
          push_cast
          calc 18 * (D_b N : ℝ) * (ChenBridge.Q_arc N : ℝ)
              ≤ 18 * X ^ (16 / 10000 : ℝ) * (2 * X ^ (17 / 10000 : ℝ)) := by gcongr
            _ = 36 * (X ^ (16 / 10000 : ℝ) * X ^ (17 / 10000 : ℝ)) := by ring
            _ = 36 * X ^ (33 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
            _ ≤ X * X := mul_le_mul (by dsimp [X]; exact_mod_cast (by omega : 36 ≤ 2 * N))
                  ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
                  (by positivity) (by positivity)
            _ = X ^ 2 := by ring
        exact (Nat.div_le_self M_db (sOf c)).trans (hMdb_le.trans (by dsimp [X] at hprod_le; exact_mod_cast hprod_le))
      have hu'_cop6 : ∀ y : ℕ, y ≡ u' [MOD M'] → Nat.Coprime y 6 := fun y hy => by
        have h6_M' : 6 ∣ M' := by
          obtain ⟨k, hk⟩ := h18_Mdb
          have h18_div : 6 ∣ 18 / sOf c := by rcases hsOf_cases with h | h <;> rw [h] <;> decide
          have : M' = (18 / sOf c) * k := by dsimp [M']; rw [hk, mul_comm 18 k, Nat.mul_div_assoc k hsOf_18, mul_comm]
          rw [this]; exact h18_div.trans (dvd_mul_right _ _)
        rw [Nat.Coprime, (hy.of_dvd h6_M').gcd_eq]; exact (coprime_sOf_div_six hc hu₀_18).2
      have htot_eq : M_db.totient = sOf c * M'.totient := totient_sOf_mul_div hc h18_Mdb hMdb_pos
      have hshort_G : ∀ A B : ℕ, N_cut4 N ≤ A → B - A ≤ 2 →
          |∑ y ∈ Finset.Ioc A B, if y ≡ u' [MOD M'] then G_y y else 0| ≤ 100 * (C_m + 1) * L ^ 2 := fun A B hA hBA => by
        calc _ ≤ ∑ y ∈ Finset.Ioc A B, (10 * (C_m + 1) * L) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
              split_ifs
              · have hmin_mem : min (2 * N) y ∈ Finset.Icc (N_cut4 N) (2 * N) := Finset.mem_Icc.mpr
                  ⟨le_min (by have := hNc4.2.1; omega) (hA.trans (Finset.mem_Ioc.mp hy).1.le), min_le_left _ _⟩
                have hw_bd := hwN4.1 (min (2 * N) y) hmin_mem
                have hw_abs : |w_N N (min (2 * N) y)| ≤ 2 := abs_le.mpr ⟨by linarith only [hw_bd.1], by linarith only [hw_bd.2]⟩
                have hind_abs : |ind_lt 5 (P_two N) y| ≤ 1 := by unfold ind_lt; split_ifs <;> norm_num
                dsimp only [G_y]
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (modelNorm5_pos _).le]
                calc |w_N N (min (2 * N) y)| * 3 * modelNorm5 (P_two N - 1) * |ind_lt 5 (P_two N) y|
                    ≤ 2 * 3 * (C_m * L) * 1 := by
                      gcongr <;> first | exact hw_abs | exact hmn_bd | exact hind_abs | exact (modelNorm5_pos _).le | positivity
                  _ ≤ 10 * (C_m + 1) * L := by nlinarith only [hCm_pos, hlog1]
              · rw [abs_zero]; positivity
          _ = ((B - A : ℕ) : ℝ) * (10 * (C_m + 1) * L) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
          _ ≤ 2 * (10 * (C_m + 1) * L) := by gcongr; exact_mod_cast hBA
          _ ≤ 100 * (C_m + 1) * L ^ 2 := by
              have hsq : L ≤ L ^ 2 := le_self_pow₀ hlog1 (by decide)
              nlinarith only [hsq, hCm_pos, hlog1]
      have hpart : ∀ k ∈ hiI N,
          ‖∑ p ∈ Finset.Ioc (N_cut N) k,
            (((1 / (M_db.totient : ℝ)) - if p ≡ u₀ [MOD M_db] then G_tw N c p else 0 : ℝ) : ℂ)‖ ≤
          3 * X ^ (1 - 44 / 10000 : ℝ) := by
        intro k hk
        rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, mul_one_div, abs_sub_comm]
        let L_y := (N_cut N + 2) / sOf c; let U_y := (k + 2) / sOf c; let U_y' := min (2 * N) U_y
        have hk_le : k ≤ 2 * N := (Finset.mem_Ioc.mp hk).2
        have hk_gt : N_cut N < k := (Finset.mem_Ioc.mp hk).1
        have hLy_ge : N_cut4 N ≤ L_y := by dsimp [L_y, N_cut4]; rcases hsOf_cases with h | h <;> rw [h] <;> omega
        have hUy_diff : U_y - U_y' ≤ 2 := by dsimp [U_y', U_y]; rcases hsOf_cases with h | h <;> rw [h] <;> omega
        have hG_eq : (∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u₀ [MOD M_db] then G_tw N c p else 0) =
            ∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u₀ [MOD M_db] then G_y ((p + 2) / sOf c) else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p ≡ u₀ [MOD M_db]
          · rw [if_pos hp, if_pos hp]
            have hd1 : sOf c ∣ p + 2 := (Nat.ModEq.dvd_iff ((hp.of_dvd hsOf_Mdb).add_right 2) dvd_rfl).mpr hsOf_u2
            have hP2_pos : 5 ≤ P_two N := hP2.1
            have hc5_iff : (∀ q ∈ primes5 (P_two N - 1), ¬ q ∣ p + 2) ↔
                (∀ q ∈ (Finset.Ico 5 (P_two N)).filter Nat.Prime, ¬ q ∣ (p + 2) / sOf c) := by
              conv_lhs => rw [(Nat.mul_div_cancel' hd1).symm]
              simp only [primes5, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, and_imp]
              exact ⟨fun h q hq5 hqlt hq_pr hqdvd => h q hq5 (by omega) hq_pr (hqdvd.trans (dvd_mul_left _ _)),
                fun h q hq5 hqle hq_pr hqdvd => (hq_pr.dvd_mul.mp hqdvd).elim
                  (fun hqs => by have : q ≤ 3 := (Nat.le_of_dvd hsOf_pos hqs).trans (by rcases hsOf_cases with hs | hs <;> omega); omega)
                  (fun hqy => h q hq5 (by omega) hq_pr hqy)⟩
            dsimp only [G_tw, G_y, cramer5, ind_lt]
            by_cases hL : ∀ q ∈ primes5 (P_two N - 1), ¬ q ∣ p + 2
            · rw [if_pos hL, if_pos (hc5_iff.mp hL)]; ring
            · rw [if_neg hL, if_neg (fun h => hL (hc5_iff.mpr h))]; ring
          · rw [if_neg hp, if_neg hp]
        rw [hG_eq, sum_Ioc_mod_bij_sOf c (N_cut N) k M_db u₀ h18_Mdb hu₀_18 G_y]
        change |∑ y ∈ Finset.Ioc L_y U_y, (if y ≡ u' [MOD M'] then G_y y else 0) - _| ≤ _
        by_cases hLy_le : L_y ≤ 2 * N
        · have hLy_le_Uy' : L_y ≤ U_y' := le_min hLy_le (Nat.div_le_div_right (by omega))
          have huni_y : Finset.Ioc L_y U_y = Finset.Ioc L_y U_y' ∪ Finset.Ioc U_y' U_y := by
            ext y; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
          have hdisj_y : Disjoint (Finset.Ioc L_y U_y') (Finset.Ioc U_y' U_y) :=
            Finset.disjoint_left.mpr fun y h1 h2 => by rw [Finset.mem_Ioc] at h1 h2; omega
          rw [huni_y, Finset.sum_union hdisj_y]
          have hmain_y : |∑ y ∈ Finset.Ioc L_y U_y', (if y ≡ u' [MOD M'] then G_y y else 0) -
              ((U_y' - L_y : ℕ) : ℝ) / (M'.totient : ℝ)| ≤ 2 * X ^ (1 - 44 / 10000 : ℝ) := by
            have hrew_min : ∑ y ∈ Finset.Ioc L_y U_y', (if y ≡ u' [MOD M'] then G_y y else 0) =
                ∑ y ∈ Finset.Ioc L_y U_y', if y ≡ u' [MOD M'] then
                  w_N N y * 3 * modelNorm5 (P_two N - 1) * ind_lt 5 (P_two N) y else 0 :=
              Finset.sum_congr rfl fun y hy => by
                dsimp only [G_y]; rw [min_eq_right ((Finset.mem_Ioc.mp hy).2.trans (min_le_left _ _))]
            rw [hrew_min]
            by_cases hlt_y : L_y < U_y'
            · exact hG2w_ap L_y hLy_ge hLy_le M' u' hM'_pos hM'_le hu₀_cop hu'_cop6 U_y' (Finset.mem_Ioc.mpr ⟨hlt_y, min_le_left _ _⟩)
            · have heq_y : U_y' = L_y := by omega
              rw [heq_y, Finset.Ioc_self, Finset.sum_empty, Nat.sub_self, Nat.cast_zero, zero_div, sub_zero, abs_zero]; positivity
          have htail_y := hshort_G U_y' U_y (hLy_ge.trans hLy_le_Uy') hUy_diff
          have hround : |((U_y' - L_y : ℕ) : ℝ) / (M'.totient : ℝ) - ((k - N_cut N : ℕ) : ℝ) / (M_db.totient : ℝ)| ≤ 10 := by
            have hphi'_pos : (0 : ℝ) < (M'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hM'_pos
            have hs_r_pos : (0 : ℝ) < (sOf c : ℝ) := by exact_mod_cast hsOf_pos
            rw [show ((U_y' - L_y : ℕ) : ℝ) / (M'.totient : ℝ) - ((k - N_cut N : ℕ) : ℝ) / (M_db.totient : ℝ) =
              ((sOf c : ℝ) * ((U_y' - L_y : ℕ) : ℝ) - ((k - N_cut N : ℕ) : ℝ)) / ((sOf c : ℝ) * (M'.totient : ℝ)) by
                rw [htot_eq, Nat.cast_mul]; field_simp [hphi'_pos.ne', hs_r_pos.ne'],
              abs_div, abs_of_pos (mul_pos hs_r_pos hphi'_pos)]
            have hnum : |(sOf c : ℝ) * ((U_y' - L_y : ℕ) : ℝ) - ((k - N_cut N : ℕ) : ℝ)| ≤ 10 := by
              have h1r : (sOf c : ℝ) * (U_y : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast Nat.mul_div_le (k + 2) (sOf c)
              have h2r : (k : ℝ) + 2 ≤ (sOf c : ℝ) * (U_y : ℝ) + (sOf c : ℝ) := by
                have := Nat.lt_mul_div_succ (k + 2) hsOf_pos; rw [Nat.mul_succ] at this; exact_mod_cast this.le
              have h3r : (sOf c : ℝ) * (L_y : ℝ) ≤ (N_cut N : ℝ) + 2 := by exact_mod_cast Nat.mul_div_le (N_cut N + 2) (sOf c)
              have h4r : (N_cut N : ℝ) + 2 ≤ (sOf c : ℝ) * (L_y : ℝ) + (sOf c : ℝ) := by
                have := Nat.lt_mul_div_succ (N_cut N + 2) hsOf_pos; rw [Nat.mul_succ] at this; exact_mod_cast this.le
              have hu_lo : (sOf c : ℝ) * (U_y : ℝ) - 6 ≤ (sOf c : ℝ) * (U_y' : ℝ) := by
                have hcast_u : (U_y : ℝ) ≤ (U_y' : ℝ) + 2 := by exact_mod_cast (by omega : U_y ≤ U_y' + 2)
                nlinarith only [hcast_u, hs3, hs_r_pos]
              have hu_hi : (sOf c : ℝ) * (U_y' : ℝ) ≤ (sOf c : ℝ) * (U_y : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right (2 * N) U_y) hs_r_pos.le
              rw [Nat.cast_sub hLy_le_Uy', Nat.cast_sub hk_gt.le, mul_sub, abs_le]
              have hs1 : (1 : ℝ) ≤ (sOf c : ℝ) := by exact_mod_cast hsOf_pos
              constructor <;> linarith only [hu_lo, hu_hi, h1r, h2r, h3r, h4r, hs3, hs1]
            have hden : (1 : ℝ) ≤ (sOf c : ℝ) * (M'.totient : ℝ) :=
              one_le_mul_of_one_le_of_one_le (by exact_mod_cast hsOf_pos) (by exact_mod_cast Nat.totient_pos.mpr hM'_pos)
            exact (div_le_self (by positivity) hden).trans hnum
          set S1 := ∑ y ∈ Finset.Ioc L_y U_y', if y ≡ u' [MOD M'] then G_y y else 0
          set S2 := ∑ y ∈ Finset.Ioc U_y' U_y, if y ≡ u' [MOD M'] then G_y y else 0
          have hsp : (S1 + S2) - ((k - N_cut N : ℕ) : ℝ) / (M_db.totient : ℝ) =
              (S1 - ((U_y' - L_y : ℕ) : ℝ) / (M'.totient : ℝ)) + S2 +
              (((U_y' - L_y : ℕ) : ℝ) / (M'.totient : ℝ) - ((k - N_cut N : ℕ) : ℝ) / (M_db.totient : ℝ)) := by ring
          rw [hsp]
          have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmain_y htail_y)) hround)
          linarith only [htri, htail_le]
        · have hLy_ub : L_y ≤ N_cut N + 2 := Nat.div_le_self _ _
          have hUy_ub : U_y ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
          have hsum_bd := hshort_G L_y U_y hLy_ge (by omega)
          have hdiv_bd : |((k - N_cut N : ℕ) : ℝ) / (M_db.totient : ℝ)| ≤ 10 := by
            rw [abs_of_nonneg (by positivity)]
            exact (div_le_self (by positivity) (by exact_mod_cast Nat.totient_pos.mpr hMdb_pos)).trans
              (by exact_mod_cast (by omega : k - N_cut N ≤ 10))
          have hrp_nn : 0 ≤ X ^ (1 - 44 / 10000 : ℝ) := by positivity
          exact (abs_sub_le _ 0 _).trans (by rw [sub_zero, zero_sub, abs_neg]; linarith only [hsum_bd, hdiv_bd, htail_le, hrp_nn])
      refine (abel_weighted_Ex_Ioc (L := N_cut N) (U := 2 * N)
        (fun p => (((1 / (M_db.totient : ℝ)) - if p ≡ u₀ [MOD M_db] then G_tw N c p else 0 : ℝ) : ℂ))
        (w_sm N c) β (3 * X ^ (1 - 44 / 10000 : ℝ)) hhi.2.1 (by positivity) hpart).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have htv : |w_sm N c (2 * N)| + ∑ k ∈ Finset.Ico (N_cut N + 1) (2 * N), |w_sm N c (k + 1) - w_sm N c k| ≤ C_tv * L :=
        (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (Nat.le_succ _))
          (fun _ _ _ => abs_nonneg _))).trans (hwN c hc).2
      have hsum_w : ∑ k ∈ Finset.Ico (N_cut N + 1) (2 * N), |w_sm N c k| ≤ X * (C_tv * L) := by
        calc _ ≤ ∑ _k ∈ Finset.Ico (N_cut N + 1) (2 * N), (C_tv * L) := Finset.sum_le_sum fun k hk => by
              have hbd := (hwN c hc).1 k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega, (Finset.mem_Ico.mp hk).2.le⟩)
              rw [abs_of_nonneg hbd.1]; exact hbd.2
          _ = ((Finset.Ico (N_cut N + 1) (2 * N)).card : ℝ) * (C_tv * L) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ X * (C_tv * L) := by gcongr; dsimp [X]; rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le (2 * N) (N_cut N + 1)
      have hmul_b := mul_le_mul_of_nonneg_left hsum_w (by positivity : 0 ≤ 2 * Real.pi * |β|)
      linarith only [htv, hmul_b]
    · rw [if_neg hex, if_neg hex, sub_self, norm_zero]; positivity
  have hq0_beta := q0_beta_bound N q₀ β hN100 hq0_pos hq0_le hθ_bd
  have hB_card : ((B_set N).card : ℝ) ≤ X ^ (16 / 10000 : ℝ) := by
    have h1 : (B_set N).card ≤ D_b N := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
    exact (by exact_mod_cast h1 : _ ≤ (D_b N : ℝ)).trans (Nat.floor_le (by positivity))
  have hRM3_abs : ‖(R_M3_main N : ℂ)‖ ≤ (C_t + 1) * L := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRM3.2.1, hRM3.1]
    have hD_le : (D_M3' N : ℝ) ≤ X :=
      (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
    have hw_le_2N : w_M3' N ≤ 2 * N := Nat.ceil_le.mpr <|
      ((Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le (by norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))).trans_eq (by dsimp [X]; push_cast; ring)
    have hsub : R_M3_adm_set N ⊆ ((Finset.Ico 5 (2 * N)).filter Nat.Prime).powerset :=
      (Finset.filter_subset _ _).trans
        (Finset.powerset_mono.mpr (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico (le_max_left _ _) hw_le_2N)))
    have hCt2N : ∑ s ∈ ((Finset.Ico 5 (2 * N)).filter Nat.Prime).powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) ≤ C_t * L := by
      simpa [X, L] using hCt 5 (2 * N) le_rfl (by omega)
    calc _ ≤ ∑ s ∈ R_M3_adm_set N, (1 : ℝ) / ((s.prod id).totient : ℝ) :=
          Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (Nat.cast_nonneg _)
      _ ≤ ∑ s ∈ ((Finset.Ico 5 (2 * N)).filter Nat.Prime).powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ C_t * L := hCt2N
      _ ≤ (C_t + 1) * L := mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
  rw [norm_mul]
  calc ‖(R_M3_main N : ℂ)‖ * ‖∑ d_b ∈ B_set N, _‖
      ≤ ((C_t + 1) * L) *
          ∑ d_b ∈ B_set N, ‖(w_U N d_b : ℂ)‖ *
            ∑ _r₀ ∈ Finset.range q₀, (C_tv * L * (1 + 2 * Real.pi * |β| * X)) * (3 * X ^ (1 - 44 / 10000 : ℝ)) := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_b hd_b => ?_)
        rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r₀ hr₀ => ?_)) (norm_nonneg _)
        rw [← mul_sub, norm_mul, norm_Ex, one_mul]; exact hterm_ap d_b hd_b r₀ hr₀
    _ ≤ ((C_t + 1) * L) * (((B_set N).card : ℝ) * ((q₀ : ℝ) *
          ((C_tv * L * (1 + 2 * Real.pi * |β| * X)) * (3 * X ^ (1 - 44 / 10000 : ℝ))))) := by
        gcongr
        calc _ ≤ ∑ _d_b ∈ B_set N, 1 * ((q₀ : ℝ) * _) := Finset.sum_le_sum fun d_b _ => by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_w_U_le_one N d_b) (by positivity)
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((C_t + 1) * L) * (X ^ (16 / 10000 : ℝ) *
          (C_tv * L * (60 * X ^ (17 / 10000 : ℝ)) * (3 * X ^ (1 - 44 / 10000 : ℝ)))) := by
        rw [show (q₀ : ℝ) * ((C_tv * L * (1 + 2 * Real.pi * |β| * X)) * (3 * X ^ (1 - 44 / 10000 : ℝ))) =
          C_tv * L * ((q₀ : ℝ) * (1 + 2 * Real.pi * |β| * X)) * (3 * X ^ (1 - 44 / 10000 : ℝ)) by ring]; gcongr
    _ = (180 * C_tv * (C_t + 1) * L ^ 2) * (X ^ (16 / 10000 : ℝ) * X ^ (17 / 10000 : ℝ) * X ^ (1 - 44 / 10000 : ℝ)) := by ring
    _ ≤ X ^ (1 / 10000 : ℝ) * (X ^ (16 / 10000 : ℝ) * X ^ (17 / 10000 : ℝ) * X ^ (1 - 44 / 10000 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hpow : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hlog1 (by norm_num)
        have hcoef : 180 * C_tv * (C_t + 1) ≤ 100000 * C_tv * (C_t + 1) * (C_m + 1) := by
          have : 0 < C_tv * (C_t + 1) := mul_pos hCtv_pos (by linarith only [hCt_pos])
          nlinarith only [this, hCm_pos]
        exact (mul_le_mul hcoef hpow (by positivity) (by positivity)).trans hlog4
    _ = X ^ (1 - 10 / 10000 : ℝ) := by
        rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]; congr 1; norm_num

/-- Real Abel summation with an antitone nonnegative weight on `Ioc L U`. -/
private lemma abel_antitone_real_Ioc {L U : ℕ} (f w : ℕ → ℝ) (B : ℝ) (hLU : L ≤ U) (hB : 0 ≤ B)
    (hw_nn : ∀ n ∈ Finset.Ioc L U, 0 ≤ w n)
    (hw_anti : ∀ k ∈ Finset.Ico (L + 1) U, w (k + 1) ≤ w k)
    (hpart : ∀ k ∈ Finset.Ioc L U, |∑ n ∈ Finset.Ioc L k, f n| ≤ B) :
    |∑ n ∈ Finset.Ioc L U, f n * w n| ≤ (if L < U then w (L + 1) else 0) * B := by
  by_cases hlt : L < U
  · rw [if_pos hlt]
    let S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ioc L k, f n
    have hdiff : ∀ n ∈ Finset.Ioc L U, f n = S n - S (n - 1) := fun n hn => by
      have hLn : L < n := (Finset.mem_Ioc.mp hn).1
      have hsp : Finset.Ioc L n = insert n (Finset.Ioc L (n - 1)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Ioc L (n - 1) := by simp only [Finset.mem_Ioc]; omega
      dsimp [S]; rw [hsp, Finset.sum_insert hnot]; ring
    have htel : ∀ M : ℕ, L + 1 ≤ M →
        ∑ n ∈ Finset.Ioc L M, (S n - S (n - 1)) * w n =
          S M * w M + ∑ k ∈ Finset.Ico (L + 1) M, S k * (w k - w (k + 1)) := by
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
        rw [hI, Finset.sum_insert hnot, ihm, Finset.sum_Ico_succ_top hm, Nat.add_sub_cancel]; ring
    have htel_w : ∀ M : ℕ, L + 1 ≤ M → w M + ∑ k ∈ Finset.Ico (L + 1) M, (w k - w (k + 1)) = w (L + 1) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ihm => rw [Finset.sum_Ico_succ_top hm]; linarith
    rw [Finset.sum_congr rfl fun n hn => by rw [hdiff n hn], htel U hlt]
    calc _ ≤ |S U * w U| + ∑ k ∈ Finset.Ico (L + 1) U, |S k * (w k - w (k + 1))| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ B * w U + ∑ k ∈ Finset.Ico (L + 1) U, B * (w k - w (k + 1)) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun k hk => ?_)
          · rw [abs_mul, abs_of_nonneg (hw_nn U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩))]
            exact mul_le_mul_of_nonneg_right (hpart U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩))
              (hw_nn U (Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩))
          · have hsub_nn : 0 ≤ w k - w (k + 1) := sub_nonneg.mpr (hw_anti k hk)
            rw [abs_mul, abs_of_nonneg hsub_nn]
            exact mul_le_mul_of_nonneg_right
              (hpart k (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
                (Finset.mem_Ico.mp hk).2.le⟩)) hsub_nn
      _ = (w U + ∑ k ∈ Finset.Ico (L + 1) U, (w k - w (k + 1))) * B := by
          rw [← Finset.mul_sum]; ring
      _ = w (L + 1) * B := by rw [htel_w U hlt]
  · rw [if_neg hlt, zero_mul, Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]

/-- GRH prime count vs `∑ 1 / log n` on `Ioc L₁ U₁` via `grh_prime_count_Ioc_le` + Abel summation. -/
private lemma prime_count_vs_inv_log_Ioc (inps : ChenGrhInputs.{0, 0}) (N L₁ U₁ : ℕ)
    (hN : 100 ≤ N) (hL3 : 3 ≤ L₁) (hLU : L₁ ≤ U₁) (hU : U₁ ≤ 2 * N) :
    |(∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) -
      ∑ n ∈ Finset.Ioc L₁ U₁, (1 : ℝ) / Real.log (n : ℝ)| ≤
    (6 * inps.grh_C + 4) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
  by_cases hlt : L₁ < U₁
  · have hrew : (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) -
        ∑ n ∈ Finset.Ioc L₁ U₁, (1 : ℝ) / Real.log (n : ℝ) =
        ∑ n ∈ Finset.Ioc L₁ U₁,
          ((if Nat.Prime n then Real.log (n : ℝ) else 0) - 1) * ((1 : ℝ) / Real.log (n : ℝ)) := by
      rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn4 : 4 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      by_cases hpr : Nat.Prime n
      · rw [if_pos hpr, if_pos hpr]; field_simp [hlog_pos.ne']
      · rw [if_neg hpr, if_neg hpr]; ring
    rw [hrew]
    have hB_nn : 0 ≤ (6 * inps.grh_C + 4) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      have := inps.grh_C_pos; positivity
    have hpart : ∀ k ∈ Finset.Ioc L₁ U₁,
        |∑ n ∈ Finset.Ioc L₁ k, ((if Nat.Prime n then Real.log (n : ℝ) else 0) - 1)| ≤
          (6 * inps.grh_C + 4) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
      intro k hk
      have hk1 := Finset.mem_Ioc.mp hk
      have hgrh := grh_prime_count_Ioc_le inps N (L₁ + 1) k hN (by omega) hk1.1 (hk1.2.trans hU)
      rw [Nat.add_sub_cancel, Finset.sum_filter] at hgrh
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      have hsq : Real.sqrt (k : ℝ) ≤ Real.sqrt (U₁ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk1.2)
      have hC := inps.grh_C_pos.le
      exact hgrh.trans (by gcongr)
    have habel := abel_antitone_real_Ioc (L := L₁) (U := U₁)
      (fun n => (if Nat.Prime n then Real.log (n : ℝ) else 0) - 1)
      (fun n => (1 : ℝ) / Real.log (n : ℝ))
      ((6 * inps.grh_C + 4) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2)
      hLU hB_nn
      (fun n hn => by
        have : 4 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
      (fun k hk => by
        have hk4 : 4 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
        exact one_div_le_one_div_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)))
      hpart
    rw [if_pos hlt] at habel
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((L₁ + 1 : ℕ) : ℝ) := by
      have he : Real.exp 1 ≤ ((L₁ + 1 : ℕ) : ℝ) := by
        have : (4 : ℝ) ≤ ((L₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ L₁ + 1)
        linarith [Real.exp_one_lt_d9]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
    have hinv_le1 : (1 : ℝ) / Real.log ((L₁ + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hlog_ge1 (by linarith)
    exact habel.trans ((mul_le_mul_of_nonneg_right hinv_le1 hB_nn).trans_eq (one_mul _))
  · rw [Finset.Ioc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, Finset.sum_empty,
      sub_self, abs_zero]
    have := inps.grh_C_pos; positivity

/-- Elementary comparison of `∑_{n ∈ Ioc L₁ U₁} 1 / log n` with the corresponding `p`-sum. -/
private lemma inv_log_vs_p_sum_Ioc (s a L₁ U₁ : ℕ) (hs : 1 ≤ s) (ha : 1 ≤ a) (hL3 : 3 ≤ L₁) (hLU : L₁ ≤ U₁) :
    |(∑ n ∈ Finset.Ioc L₁ U₁, (1 : ℝ) / Real.log (n : ℝ)) -
      (1 / (s : ℝ)) * ∑ p ∈ Finset.Ioc (s * a * (L₁ + 1) - 3) (s * a * (U₁ + 1) - 3),
        (1 : ℝ) / ((a : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)))| ≤
    2 * (Real.log (U₁ : ℝ) + 1) := by
  have hsa_pos : 0 < s * a := Nat.mul_pos hs ha
  have hsa_ge : 3 ≤ s * a * (L₁ + 1) := by
    calc 3 ≤ 1 * 4 := by norm_num
      _ ≤ (s * a) * (L₁ + 1) := Nat.mul_le_mul hsa_pos (by omega)
  -- Partition `Ioc (s * a * (L₁ + 1) - 3) (s * a * (U₁ + 1) - 3)` into blocks `B n` of size `s * a` for `n ∈ Ioc L₁ U₁`!
  let B : ℕ → Finset ℕ := fun n => Finset.Ioc (s * a * n - 3) (s * a * (n + 1) - 3)
  have hpart : Finset.Ioc (s * a * (L₁ + 1) - 3) (s * a * (U₁ + 1) - 3) =
      (Finset.Ioc L₁ U₁).biUnion B := by
    ext p; simp only [Finset.mem_Ioc, Finset.mem_biUnion, B]
    constructor
    · intro ⟨hlo, hhi⟩
      have hge3 : 3 ≤ p + 2 := by omega
      let n := (p + 2) / (s * a)
      have hn_lo : L₁ < n := by
        have hmul_L : (L₁ + 1) * (s * a) = s * a * (L₁ + 1) := by ring
        have h1 : (L₁ + 1) * (s * a) ≤ p + 2 := by omega
        have h2 : L₁ + 1 ≤ n := (Nat.le_div_iff_mul_le hsa_pos).mpr h1
        omega
      have hn_hi : n ≤ U₁ := by
        have hmul_U : (U₁ + 1) * (s * a) = s * a * (U₁ + 1) := by ring
        have h1 : p + 2 < (U₁ + 1) * (s * a) := by omega
        have h2 : n < U₁ + 1 := (Nat.div_lt_iff_lt_mul hsa_pos).mpr h1
        omega
      refine ⟨n, ⟨hn_lo, hn_hi⟩, ?_, ?_⟩
      · have h1 : s * a * n ≤ p + 2 := Nat.mul_div_le (p + 2) (s * a)
        have h2 : 3 ≤ s * a * n := by
          calc 3 ≤ 1 * 4 := by norm_num
            _ ≤ (s * a) * n := Nat.mul_le_mul hsa_pos (by omega)
        omega
      · have h1 : p + 2 < s * a * (n + 1) := Nat.lt_mul_div_succ (p + 2) hsa_pos
        have h2 : 3 ≤ s * a * (n + 1) := by
          calc 3 ≤ 1 * 4 := by norm_num
            _ ≤ (s * a) * (n + 1) := Nat.mul_le_mul hsa_pos (by omega)
        omega
    · rintro ⟨n, ⟨hn1, hn2⟩, hp1, hp2⟩
      have h1 : s * a * (L₁ + 1) ≤ s * a * n := Nat.mul_le_mul_left (s * a) (by omega)
      have h2 : s * a * (n + 1) ≤ s * a * (U₁ + 1) := Nat.mul_le_mul_left (s * a) (by omega)
      omega
  have hdisj : ((Finset.Ioc L₁ U₁ : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro n₁ hn₁ n₂ hn₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ioc.mp hp1; have h2 := Finset.mem_Ioc.mp hp2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : s * a * (n₁ + 1) ≤ s * a * n₂ := Nat.mul_le_mul_left (s * a) (by omega)
      omega
    · have : s * a * (n₂ + 1) ≤ s * a * n₁ := Nat.mul_le_mul_left (s * a) (by omega)
      omega
  rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hper_n : ∀ n ∈ Finset.Ioc L₁ U₁,
      |(1 : ℝ) / Real.log (n : ℝ) -
        (1 / (s : ℝ)) * ∑ p ∈ B n, (1 : ℝ) / ((a : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)))| ≤
      1 / (n : ℝ) := by
    intro n hn
    have hn4 : 4 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hcard_B : (B n).card = s * a := by
      dsimp [B]; rw [Nat.card_Ioc]
      have h3 : 3 ≤ s * a * n := by
        calc 3 ≤ 1 * 4 := by norm_num
          _ ≤ (s * a) * n := Nat.mul_le_mul hsa_pos (by omega)
      have hm : s * a * (n + 1) = s * a * n + s * a := Nat.mul_succ _ _
      omega
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith [Real.exp_one_lt_d9]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
    have hrew1 : (1 : ℝ) / Real.log (n : ℝ) =
        (1 / (s : ℝ)) * ∑ _p ∈ B n, (1 : ℝ) / ((a : ℝ) * Real.log (n : ℝ)) := by
      rw [Finset.sum_const, hcard_B, nsmul_eq_mul, Nat.cast_mul]
      have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      field_simp [hs_ne, ha_ne, (by linarith : Real.log (n : ℝ) ≠ 0)]
    rw [hrew1, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (s : ℝ))]
    calc (1 / (s : ℝ)) * |∑ p ∈ B n, ((1 : ℝ) / ((a : ℝ) * Real.log (n : ℝ)) -
            (1 : ℝ) / ((a : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ))))|
        ≤ (1 / (s : ℝ)) * ∑ p ∈ B n, (1 / ((a : ℝ) * (n : ℝ))) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hp_I := Finset.mem_Ioc.mp hp
          have h3 : 3 ≤ s * a * n := by
            calc 3 ≤ 1 * 4 := by norm_num
              _ ≤ (s * a) * n := Nat.mul_le_mul hsa_pos (by omega)
          have hlo : s * a * n ≤ p + 2 := by omega
          have hhi : p + 2 ≤ s * a * (n + 1) := by omega
          have ht_lo : (n : ℝ) ≤ ((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast (by rw [mul_comm]; exact hlo : n * (s * a) ≤ p + 2)
          have ht_hi : ((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
            rw [div_le_iff₀ (by positivity)]
            exact_mod_cast (by rw [mul_comm]; exact hhi : p + 2 ≤ (n + 1) * (s * a))
          have hlog_lo : Real.log (n : ℝ) ≤ Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)) :=
            Real.log_le_log (by positivity) ht_lo
          have hlog_hi : Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)) ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by
            have h1 : Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)) ≤ Real.log ((n : ℝ) + 1) :=
              Real.log_le_log (by positivity) ht_hi
            have h2 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
              rw [← Real.log_div (by positivity) (by positivity)]
              congr 1; field_simp
            have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (n : ℝ))
            linarith
          have hlog_t_pos : 0 < Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)) := by linarith
          have hdiff_nn : 0 ≤ (1 : ℝ) / ((a : ℝ) * Real.log (n : ℝ)) -
              (1 : ℝ) / ((a : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ))) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_lo (by positivity)))
          rw [abs_of_nonneg hdiff_nn]
          have hsub_eq : (1 : ℝ) / ((a : ℝ) * Real.log (n : ℝ)) -
              (1 : ℝ) / ((a : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ))) =
              (Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)) - Real.log (n : ℝ)) /
                ((a : ℝ) * Real.log (n : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ))) := by
            field_simp [(by positivity : (a : ℝ) ≠ 0), (by linarith : Real.log (n : ℝ) ≠ 0), hlog_t_pos.ne']
          rw [hsub_eq]
          have hden_ge : (a : ℝ) ≤ (a : ℝ) * Real.log (n : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)) := by
            have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((s * a : ℕ) : ℝ)) :=
              one_le_mul_of_one_le_of_one_le hlog_ge1 (by linarith)
            nlinarith [show (0 : ℝ) < (a : ℝ) by positivity]
          calc _ ≤ (1 / (n : ℝ)) / (a : ℝ) :=
                div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
            _ = 1 / ((a : ℝ) * (n : ℝ)) := by rw [div_div]; ring
      _ = 1 / (n : ℝ) := by
          rw [Finset.sum_const, hcard_B, nsmul_eq_mul, Nat.cast_mul]
          have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
          have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp [hs_ne, ha_ne, hn_ne]
  calc _ ≤ ∑ n ∈ Finset.Ioc L₁ U₁, (1 : ℝ) / (n : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper_n)
    _ ≤ ∑ n ∈ Finset.Icc 1 U₁, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩) (fun _ _ _ => by positivity)
    _ ≤ Real.log (max 1 (U₁ : ℝ)) + 1 := sum_inv_Icc_le U₁
    _ = Real.log (U₁ : ℝ) + 1 := by rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ U₁))]
    _ ≤ 2 * (Real.log (U₁ : ℝ) + 1) := by
        have : 0 ≤ Real.log (U₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U₁))
        linarith

set_option maxHeartbeats 2400000 in
/-- Box AP error bound summed over `(s, d_b) ∈ R_M3_adm_set N × B_set N` via `grh_box_conv_ap_sum`. -/
private lemma box_ap_err_sum (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ (q₀ r₀ : ℕ), 1 ≤ q₀ → q₀ ≤ ChenBridge.Q_arc N → r₀ < q₀ →
      ∀ (M L₁ U₁ : ℕ) (α : ℕ → ℝ),
        1 ≤ M → 3 ≤ L₁ → L₁ < U₁ → M * U₁ ≤ 2 * N + 2 →
        (M : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) →
        (U₁ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) →
        z_chen N - 1 ≤ L₁ →
        (∀ m, |α m| ≤ 2) →
        (∀ m, α m ≠ 0 → 1 ≤ m ∧ m ≤ M ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q) →
        ‖∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           let M' := M₀ / sOf c
           ∑ u ∈ (Finset.range M₀).filter (fun u =>
               u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) M'),
             (((∑ y ∈ Finset.Icc 1 (M * U₁),
                 if y ≡ (u + 2) / sOf c [MOD M'] then
                   Taske724d7d203de1af512de02c5_convSeq α
                     (Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁) M U₁ y
                 else 0) -
               ((sOf c : ℝ) / (M₀.totient : ℝ)) *
                 (∑ m ∈ Finset.Icc 1 M, α m) *
                 (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))‖ ≤
          (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by
  obtain ⟨C_div, hCdiv_pos, hdiv_bd⟩ := Task73ba2e7b574_proof.divisor_card_le_rpow (1 / 10000 : ℝ) (by norm_num)
  obtain ⟨C_t, hCt_pos, hCt⟩ := sum_inv_totient_powerset_Ico_le
  have hlog_grh := log_le_rpow_ev (1000000 * C_div * (inps.grh_C + 2) * (C_t + 1) ^ 2) 10 (1 / 10000 : ℝ) (by norm_num)
  have hPcut_big := rpow_ev_ge_2c (1000 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)
  have hR0_big := rpow_ev_ge_2c (16 : ℝ) (by norm_num : (0 : ℝ) < 1 / 20)
  have hQ_gap := rpow_ev_ge_2c (2000 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000)
  filter_upwards [Y_mid_ge_five_and_le_z, Y_mid_le_wM3_ev, DM3_wM3_bounds_ev, Db_bounds_ev,
      hlog_grh, hPcut_big, hR0_big, hQ_gap, eventually_ge_atTop 1000] with
      N ⟨hY5, hYz, _⟩ hY_wM3 hDM3 hDb hlog10 hPcut10 hR016 hQgap hN1000
      c hc q₀ r₀ hq0_pos hq0_le hr0_lt M L₁ U₁ α hM1 hL3 hLU hMU hM_ub hU1_ub hz_L hα_bd hα_supp
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hsOf_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hsOf_pos : 0 < sOf c := by rcases hsOf_cases with h | h <;> omega
  have hsOf_18 : sOf c ∣ 18 := by rcases hsOf_cases with h | h <;> rw [h] <;> decide
  have hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b := fun d_b hd => by
    rw [B_set, Finset.mem_filter, Finset.mem_Icc] at hd
    have hsfP := (ChenBridge.totientSieve 5 (max 5 (Y_mid N)) le_rfl).prodPrimes_squarefree
    have hpf : ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N) := fun p hpd hp =>
      (mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono hd.2 (prodPrimesIco_ne_zero _ _)
        (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))).2
    refine ⟨hd.1.1, hd.1.2, hsfP.squarefree_of_dvd hd.2, hpf, Nat.coprime_of_dvd fun p hp hp18 hpd => ?_⟩
    have hp5 := (hpf p hpd hp).1
    rcases hp.dvd_mul.mp (show p ∣ 2 * (3 * 3) from hp18) with hp2 | hp9
    · have := Nat.le_of_dvd (by decide) hp2; omega
    · have hp3 : p ∣ 3 := by rcases hp.dvd_mul.mp hp9 with h | h <;> exact h
      have := Nat.le_of_dvd (by decide) hp3; omega
  -- Define `Q := 18 * q₀ * D_b N * D_M3' N` and `R₀ := Nat.floor ((2 * N)^(1/20))`.
  let Q : ℕ := 18 * q₀ * D_b N * D_M3' N
  let R₀ : ℕ := Nat.floor ((2 * (N : ℝ)) ^ (1 / 20 : ℝ))
  have hQ_pos : 1 ≤ Q := by
    have hDb1 := hDb.1; have hDM1 := hDM3.1
    calc 1 ≤ 18 * 1 * 1 * 1 := by norm_num
      _ ≤ 18 * q₀ * D_b N * D_M3' N := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18 hq0_pos) hDb1) (by omega)
  have hQ_ub : (Q : ℝ) ≤ 36 * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ) := by
    have hq_le : (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
      have h1 : (q₀ : ℝ) ≤ (ChenBridge.Q_arc N : ℝ) := by exact_mod_cast hq0_le
      have h2 : (ChenBridge.Q_arc N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h4 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      linarith
    have hDb_le : (D_b N : ℝ) ≤ (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) := Nat.floor_le (by positivity)
    have hDM_le : (D_M3' N : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := Nat.floor_le (by positivity)
    dsimp [Q]; push_cast
    calc 18 * (q₀ : ℝ) * (D_b N : ℝ) * (D_M3' N : ℝ)
        ≤ 18 * (2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) * (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) *
            (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) := by gcongr
      _ = 36 * ((2 * (N : ℝ)) ^ (17 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (16 / 10000 : ℝ) *
            (2 * (N : ℝ)) ^ (490 / 1000 : ℝ)) := by ring
      _ = 36 * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]; congr 2; norm_num
  have hQ_lt_half : (Q : ℝ) < (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have h1 : (36 : ℝ) < (2 * (N : ℝ)) ^ (67 / 10000 : ℝ) := by
      have := hQgap.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 1000 : ℝ) ≤ 67 / 10000))
      linarith
    calc (Q : ℝ) ≤ 36 * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ) := hQ_ub
      _ < (2 * (N : ℝ)) ^ (67 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hR0_pos : 1 ≤ R₀ := Nat.floor_pos.mpr (by linarith)
  have hR0_le_Q : R₀ ≤ Q := by
    have hR0_r : (R₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
    have hDM_lb : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2 ≤ (D_M3' N : ℝ) := by
      have := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (490 / 1000 : ℝ))
      have h16 : (16 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) :=
        hR016.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
      dsimp [D_M3']; linarith
    have hQ_ge_DM : (D_M3' N : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (show D_M3' N ≤ Q by
        dsimp [Q]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) hq0_pos) hDb.1))
    have hcmp : (2 * (N : ℝ)) ^ (1 / 20 : ℝ) ≤ (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (440 / 1000 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 16).trans (hR016.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      have heq : (2 * (N : ℝ)) ^ (490 / 1000 : ℝ) = (2 * (N : ℝ)) ^ (440 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) := by
        rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      nlinarith [show 0 ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) by positivity]
    exact_mod_cast hR0_r.trans (hcmp.trans (hDM_lb.trans hQ_ge_DM))
  let f_box := Taske724d7d203de1af512de02c5_convSeq α
    (Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁) M U₁
  -- Full sum of `f_box` equals `(∑ α) * (∑ primeInd)`!
  have hf_total : ∑ y ∈ Finset.Icc 1 (M * U₁), f_box y =
      (∑ m ∈ Finset.Icc 1 M, α m) * (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) := by
    have h1 : ∑ y ∈ Finset.Icc 1 (M * U₁), f_box y =
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁,
          α m * Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k := by
      dsimp only [f_box, Taske724d7d203de1af512de02c5_convSeq]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk => ?_
      have hmk_mem : m * k ∈ Finset.Icc 1 (M * U₁) := Finset.mem_Icc.mpr
        ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
         Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
      simp [hmk_mem]
    rw [h1, ← Finset.sum_mul_sum]
    congr 1
    rw [Finset.sum_filter]
    have hsub : Finset.Ioc L₁ U₁ ⊆ Finset.Icc 1 U₁ := fun k hk =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hk).1; omega, (Finset.mem_Ioc.mp hk).2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 := Finset.mem_Ioc.mp hk
      dsimp [Taske724d7d203de1af512de02c5_primeInd]
      by_cases hpr : Nat.Prime k
      · rw [if_pos ⟨by omega, hk1.2, hpr⟩, if_pos hpr]
      · rw [if_neg (fun h => hpr h.2.2), if_neg hpr]
    · intro k hk hnot
      dsimp [Taske724d7d203de1af512de02c5_primeInd]
      rw [if_neg]; rintro ⟨h1, h2, _⟩
      exact hnot (Finset.mem_Ioc.mpr ⟨by omega, h2⟩)
  -- Non-coprime drop bound for any `1 ≤ M' ≤ Q`:
  have hnoncop_drop : ∀ M' : ℕ, 1 ≤ M' → M' ≤ Q →
      |∑ y ∈ Finset.Icc 1 (M * U₁), (if ¬ Nat.Coprime y M' then f_box y else 0)| ≤
        64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
    intro M' hM'1 hM'Q
    let Q_big := M'.primeFactors.filter (fun q => z_chen N ≤ q)
    have hz_lb : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
    have hQbig_card : Q_big.card ≤ 3 := by
      by_contra hgt; push Not at hgt
      have h4 : 4 ≤ Q_big.card := hgt
      have hprod_dvd : Q_big.prod id ∣ M' := by
        have hsub : Q_big ⊆ M'.primeFactors := Finset.filter_subset _ _
        exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd M')
      have hprod_ge : (z_chen N) ^ 4 ≤ Q_big.prod id := by
        have hz1 : 1 ≤ z_chen N := by
          have : (1 : ℝ) ≤ (z_chen N : ℝ) := (Real.one_le_rpow h2N1 (by norm_num)).trans hz_lb
          exact_mod_cast this
        calc (z_chen N) ^ 4 ≤ (z_chen N) ^ Q_big.card := Nat.pow_le_pow_right hz1 h4
          _ = ∏ _q ∈ Q_big, z_chen N := by simp
          _ ≤ ∏ q ∈ Q_big, id q := Finset.prod_le_prod' fun q hq =>
              (Finset.mem_filter.mp hq).2
      have hQ_ge : ((z_chen N : ℝ)) ^ 4 ≤ (Q : ℝ) := by
        exact_mod_cast (hprod_ge.trans (Nat.le_of_dvd hM'1 hprod_dvd)).trans hM'Q
      have hz4 : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ ((z_chen N : ℝ)) ^ 4 := by
        calc (2 * (N : ℝ)) ^ (1 / 2 : ℝ) = ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ 4 := by
              rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul h2N_pos.le]; norm_num
          _ ≤ ((z_chen N : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hz_lb 4
      linarith
    -- Now bound `|∑ y ∈ Icc 1 (M*U₁), if ¬ Coprime y M' then f_box y else 0|` by summing over `q ∈ Q_big`!
    have hstep1 : |∑ y ∈ Finset.Icc 1 (M * U₁), if ¬ Nat.Coprime y M' then f_box y else 0| ≤
        ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁,
          if ¬ Nat.Coprime (m * k) M' then |α m * Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k| else 0 := by
      have hrew : ∑ y ∈ Finset.Icc 1 (M * U₁), (if ¬ Nat.Coprime y M' then f_box y else 0) =
          ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁,
            if ¬ Nat.Coprime (m * k) M' then α m * Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k else 0 := by
        dsimp only [f_box, Taske724d7d203de1af512de02c5_convSeq]
        have h1 : ∀ y, (if ¬ Nat.Coprime y M' then ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁,
            if m * k = y then α m * Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k else 0 else 0) =
            ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁,
              if m * k = y ∧ ¬ Nat.Coprime (m * k) M' then
                α m * Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k else 0 := fun y => by
          by_cases hc : ¬ Nat.Coprime y M'
          · rw [if_pos hc]; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
            by_cases heq : m * k = y <;> simp [heq, hc]
          · rw [if_neg hc]; symm; refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
            rw [if_neg]; rintro ⟨rfl, hnc⟩; exact hc hnc
        rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk => ?_
        have hmk_mem : m * k ∈ Finset.Icc 1 (M * U₁) := Finset.mem_Icc.mpr
          ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
           Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
        by_cases hnc : ¬ Nat.Coprime (m * k) M' <;> simp [hmk_mem, hnc]
      rw [hrew]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by split_ifs <;> simp))
    have hstep2 : ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁,
          (if ¬ Nat.Coprime (m * k) M' then |α m * Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k| else 0) ≤
        ∑ q ∈ Q_big, (2 * ((M / q : ℕ) : ℝ) * (U₁ : ℝ) + 2 * (M : ℝ)) := by
      calc _ ≤ ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁,
              ∑ q ∈ Q_big, ((if q ∣ m then (2 : ℝ) else 0) + (if k = q then (2 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k hk => ?_
            by_cases hnz : ¬ Nat.Coprime (m * k) M' ∧ α m ≠ 0 ∧ Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k ≠ 0
            · rcases hnz with ⟨hnc, hα0, hpi0⟩
              have hk_pr : L₁ + 1 ≤ k ∧ k ≤ U₁ ∧ Nat.Prime k := by
                dsimp [Taske724d7d203de1af512de02c5_primeInd] at hpi0
                by_contra hc; exact hpi0 (if_neg hc)
              obtain ⟨q, hq_pr, hq_gcd⟩ := Nat.exists_prime_and_dvd hnc
              have hq_mk : q ∣ m * k := hq_gcd.trans (Nat.gcd_dvd_left _ _)
              have hq_M' : q ∣ M' := hq_gcd.trans (Nat.gcd_dvd_right _ _)
              have hq_big : z_chen N ≤ q := by
                rcases hq_pr.dvd_mul.mp hq_mk with hqm | hqk
                · exact (hα_supp m hα0).2.2 q hqm hq_pr
                · rw [(Nat.prime_dvd_prime_iff_eq hq_pr hk_pr.2.2).mp hqk]; omega
              have hq_mem : q ∈ Q_big := Finset.mem_filter.mpr
                ⟨Nat.mem_primeFactors.mpr ⟨hq_pr, hq_M', by omega⟩, hq_big⟩
              have hval_le : |α m * Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k| ≤ 2 := by
                rw [abs_mul]; have h1 := hα_bd m
                have h2 : |Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k| ≤ 1 := by
                  dsimp [Taske724d7d203de1af512de02c5_primeInd]; split_ifs <;> norm_num
                nlinarith [abs_nonneg (α m)]
              rw [if_pos hnc]
              refine hval_le.trans ?_
              refine le_trans ?_ (Finset.single_le_sum (fun r _ => by positivity) hq_mem)
              rcases hq_pr.dvd_mul.mp hq_mk with hqm | hqk
              · rw [if_pos hqm]; linarith [show (0 : ℝ) ≤ if k = q then 2 else 0 by positivity]
              · have heqk : k = q := ((Nat.prime_dvd_prime_iff_eq hq_pr hk_pr.2.2).mp hqk).symm
                rw [if_pos heqk]; linarith [show (0 : ℝ) ≤ if q ∣ m then 2 else 0 by positivity]
            · have hzero : (if ¬ Nat.Coprime (m * k) M' then
                  |α m * Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k| else 0) = 0 := by
                by_cases hnc : ¬ Nat.Coprime (m * k) M'
                · rw [if_pos hnc]
                  by_cases hα0 : α m = 0
                  · simp [hα0]
                  · have hpi0 : Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁ k = 0 := by
                      by_contra hc; exact hnz ⟨hnc, hα0, hc⟩
                    simp [hpi0]
                · rw [if_neg hnc]
              rw [hzero]
              exact Finset.sum_nonneg fun _ _ => by positivity
        _ = ∑ q ∈ Q_big, ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁,
              ((if q ∣ m then (2 : ℝ) else 0) + (if k = q then (2 : ℝ) else 0)) := by
            refine (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm
        _ ≤ ∑ q ∈ Q_big, (2 * ((M / q : ℕ) : ℝ) * (U₁ : ℝ) + 2 * (M : ℝ)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq_pos : 0 < q := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
            simp_rw [Finset.sum_add_distrib]
            refine add_le_add ?_ ?_
            · have hsum_m : (∑ m ∈ Finset.Icc 1 M, ∑ _k ∈ Finset.Icc 1 U₁, if q ∣ m then (2 : ℝ) else 0) =
                  (((Finset.Icc 1 M).filter (fun m => q ∣ m)).card : ℝ) * (2 * (U₁ : ℝ)) := by
                simp_rw [Finset.sum_const, Nat.card_Icc, show U₁ + 1 - 1 = U₁ by omega, nsmul_eq_mul]
                rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
              rw [hsum_m]
              have hcard_m : ((Finset.Icc 1 M).filter (fun m => q ∣ m)).card ≤ M / q := by
                have hsub : (Finset.Icc 1 M).filter (fun m => q ∣ m) ⊆ (Finset.Icc 1 (M / q)).image (fun t => q * t) := by
                  intro m hm
                  have h1 := Finset.mem_filter.mp hm; have h2 := Finset.mem_Icc.mp h1.1
                  obtain ⟨t, rfl⟩ := h1.2
                  refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
                  · exact Nat.pos_of_ne_zero fun ht => by simp [ht] at h2
                  · exact (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm]; exact h2.2)
                calc _ ≤ ((Finset.Icc 1 (M / q)).image (fun t => q * t)).card := Finset.card_le_card hsub
                  _ ≤ (Finset.Icc 1 (M / q)).card := Finset.card_image_le
                  _ = M / q := by rw [Nat.card_Icc, Nat.add_sub_cancel]
              have hcm : (((Finset.Icc 1 M).filter (fun m => q ∣ m)).card : ℝ) ≤ ((M / q : ℕ) : ℝ) := by exact_mod_cast hcard_m
              nlinarith [show (0 : ℝ) ≤ (U₁ : ℝ) by positivity]
            · have hsum_k : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 U₁, (if k = q then (2 : ℝ) else 0) ≤ 2 := fun _ => by
                by_cases hmem : q ∈ Finset.Icc 1 U₁
                · rw [Finset.sum_ite_eq' _ q]; simp [hmem]
                · rw [Finset.sum_ite_eq' _ q]; simp [hmem]
              calc ∑ m ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 U₁, (if k = q then (2 : ℝ) else 0)
                  ≤ ∑ _m ∈ Finset.Icc 1 M, (2 : ℝ) := Finset.sum_le_sum fun m _ => hsum_k m
                _ = 2 * (M : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show M + 1 - 1 = M by omega]; ring
    have hstep3 : ∑ q ∈ Q_big, (2 * ((M / q : ℕ) : ℝ) * (U₁ : ℝ) + 2 * (M : ℝ)) ≤
        64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
      have hterm_q : ∀ q ∈ Q_big, 2 * ((M / q : ℕ) : ℝ) * (U₁ : ℝ) + 2 * (M : ℝ) ≤
          16 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := fun q hq => by
        have hq_lb : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (q : ℝ) :=
          hz_lb.trans (by exact_mod_cast (Finset.mem_filter.mp hq).2)
        have hMU_r : (M : ℝ) * (U₁ : ℝ) ≤ 2 * (2 * (N : ℝ)) := by
          have hN1000_r : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
          have : ((M * U₁ : ℕ) : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by exact_mod_cast hMU
          push_cast at this; linarith
        have h1 : 2 * ((M / q : ℕ) : ℝ) * (U₁ : ℝ) ≤ 8 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
          have hdiv : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := Nat.cast_div_le
          have hpow_div : (2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 8 : ℝ) = (2 * (N : ℝ)) ^ (7 / 8 : ℝ) := by
            rw [div_eq_iff (by positivity), ← Real.rpow_add h2N_pos]; norm_num
          calc 2 * ((M / q : ℕ) : ℝ) * (U₁ : ℝ)
              ≤ 2 * ((M : ℝ) / (q : ℝ)) * (U₁ : ℝ) := by gcongr
            _ = 2 * ((M : ℝ) * (U₁ : ℝ)) / (q : ℝ) := by ring
            _ ≤ 2 * (2 * (2 * (N : ℝ))) / (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
                div_le_div₀ (by positivity) (by linarith) (by positivity) hq_lb
            _ = 4 * ((2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 8 : ℝ)) := by ring
            _ = 4 * (2 * (N : ℝ)) ^ (7 / 8 : ℝ) := by rw [hpow_div]
            _ ≤ 8 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
                have hrp : (2 * (N : ℝ)) ^ (7 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (9 / 10 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
                linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (9 / 10 : ℝ) by positivity]
        have h2 : 2 * (M : ℝ) ≤ 8 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
          have hrp : (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (2 * (N : ℝ)) ^ (9 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
          linarith
        linarith
      calc _ ≤ ∑ _q ∈ Q_big, (16 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ)) := Finset.sum_le_sum hterm_q
        _ = (Q_big.card : ℝ) * (16 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (16 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ)) := by gcongr; exact_mod_cast hQbig_card
        _ ≤ 64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
            linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (9 / 10 : ℝ) by positivity]
    exact hstep1.trans (hstep2.trans hstep3)
  -- Split each `(s, d_b)` term via `char_ortho_ap_diff` + `hnoncop_drop`!
  -- First pull the double sum `(s, d_b)` into a product sum over `B_set N ×ˢ R_M3_adm_set N`.
  have hterm_split : ∀ ds ∈ B_set N ×ˢ R_M3_adm_set N,
      let M₀ := Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀
      let M' := M₀ / sOf c
      ‖(R_M3_sign ds.2 : ℂ) * ((w_U N ds.1 : ℂ) *
        ∑ u ∈ (Finset.range M₀).filter (fun u =>
            u ≡ c [MOD 18] ∧ ds.1 * ds.2.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
            Nat.Coprime ((u + 2) / sOf c) M'),
          (((∑ y ∈ Finset.Icc 1 (M * U₁),
              if y ≡ (u + 2) / sOf c [MOD M'] then f_box y else 0) -
            ((sOf c : ℝ) / (M₀.totient : ℝ)) *
              (∑ m ∈ Finset.Icc 1 M, α m) *
              (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))‖ ≤
      (1 / (M'.totient : ℝ)) *
        ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M',
          ‖∑ y ∈ Finset.Icc 1 (M * U₁), (f_box y : ℂ) * χ (y : ZMod M')‖ +
      (1 / ((ds.1.totient : ℝ) * ((ds.2.prod id).totient : ℝ))) * (64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ)) := by
    intro ds hds M₀ M'
    have hds' := Finset.mem_product.mp hds
    have hdb := hB_prop ds.1 hds'.1
    have hs_sub : ds.2 ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hds'.2).1
    have hs_pos : 0 < ds.2.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2.pos
    have h18_M0 : 18 ∣ M₀ := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
    have hM0_pos : 0 < M₀ := Nat.lcm_pos (Nat.lcm_pos (by decide) (Nat.mul_pos hdb.1 hs_pos)) hq0_pos
    have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM0_pos (hsOf_18.trans h18_M0)) hsOf_pos
    have htot_eq : M₀.totient = sOf c * M'.totient := totient_sOf_mul_div hc h18_M0 hM0_pos
    have hM'_le_Q : M' ≤ Q := by
      have hs_le : ds.2.prod id ≤ D_M3' N := (Finset.mem_filter.mp hds'.2).2.1.le
      have hM0_le : M₀ ≤ 18 * q₀ * D_b N * D_M3' N := by
        have h1 : M₀ ≤ Nat.lcm 18 (ds.1 * ds.2.prod id) * q₀ :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos (by decide) (Nat.mul_pos hdb.1 hs_pos)) hq0_pos)
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        have h2 : Nat.lcm 18 (ds.1 * ds.2.prod id) ≤ 18 * (ds.1 * ds.2.prod id) :=
          Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.mul_pos hdb.1 hs_pos))
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        calc M₀ ≤ (18 * (ds.1 * ds.2.prod id)) * q₀ := h1.trans (Nat.mul_le_mul_right q₀ h2)
          _ = 18 * q₀ * ds.1 * ds.2.prod id := by ring
          _ ≤ 18 * q₀ * D_b N * D_M3' N := Nat.mul_le_mul (Nat.mul_le_mul_left _ hdb.2.1) hs_le
      exact (Nat.div_le_self M₀ (sOf c)).trans hM0_le
    have hphi_ge : ds.1.totient * (ds.2.prod id).totient ≤ M'.totient := by
      have hcop_dbs : Nat.Coprime ds.1 (ds.2.prod id) := by
        refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
        obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hp.prime hps
        have hr' := Finset.mem_filter.mp (hs_sub hr)
        rw [(Nat.prime_dvd_prime_iff_eq hp hr'.2).mp hqr] at hpd
        have := (hdb.2.2.2.1 r hpd hr'.2).2; have := (Finset.mem_Ico.mp hr'.1).1; omega
      have hcop_sOf : Nat.Coprime (ds.1 * ds.2.prod id) (sOf c) := by
        refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
        have hp3 : p ≤ 3 := (Nat.le_of_dvd hsOf_pos hps).trans (by rcases hsOf_cases with h | h <;> omega)
        rcases hp.dvd_mul.mp hpd with hpd1 | hps1
        · have := (hdb.2.2.2.1 p hpd1 hp).1; omega
        · obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hp.prime hps1
          have hr' := Finset.mem_filter.mp (hs_sub hr)
          rw [(Nat.prime_dvd_prime_iff_eq hp hr'.2).mp hqr] at hp3
          have := (Finset.mem_Ico.mp hr'.1).1; omega
      have hdvd_M0 : ds.1 * ds.2.prod id ∣ sOf c * M' := by
        rw [Nat.mul_div_cancel' (hsOf_18.trans h18_M0)]
        exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
      have hdvd_M' : ds.1 * ds.2.prod id ∣ M' := hcop_sOf.dvd_of_dvd_mul_left hdvd_M0
      rw [← Nat.totient_mul hcop_dbs]
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hM'_pos) (Nat.totient_dvd_of_dvd hdvd_M')
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_R_M3_sign, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hw1 : |w_U N ds.1| ≤ 1 := abs_w_U_le_one N ds.1
    refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ?_
    let S_u := (Finset.range M₀).filter (fun u =>
      u ≡ c [MOD 18] ∧ ds.1 * ds.2.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
      Nat.Coprime ((u + 2) / sOf c) M')
    have hcard_Su : S_u.card ≤ 1 := by
      have hsub : S_u ⊆ (Finset.range M₀).filter (fun u => u ≡ c [MOD 18] ∧ ds.1 * ds.2.prod id ∣ u ∧ u ≡ r₀ [MOD q₀]) :=
        fun u hu => by
          have h1 := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
      exact (Finset.card_le_card hsub).trans (crt_R18_db_s_q0_iff c q₀ ds.1 (ds.2.prod id) r₀ hq0_pos hdb.1 hs_pos).1
    have hSu_def : (Finset.range M₀).filter (fun u =>
        u ≡ c [MOD 18] ∧ ds.1 * ds.2.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
        Nat.Coprime ((u + 2) / sOf c) M') = S_u := rfl
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard_Su with ⟨u0, hsub_u0⟩
    by_cases hu0_mem : u0 ∈ S_u
    · have hSu_eq : S_u = {u0} := Finset.Subset.antisymm hsub_u0 (Finset.singleton_subset_iff.mpr hu0_mem)
      rw [hSu_def, hSu_eq, Finset.sum_singleton, Complex.norm_real, Real.norm_eq_abs]
      have hcop_u0 : Nat.Coprime ((u0 + 2) / sOf c) M' := (Finset.mem_filter.mp hu0_mem).2.2.2.2
      have hphi_rew : (sOf c : ℝ) / (M₀.totient : ℝ) = 1 / (M'.totient : ℝ) := by
        rw [htot_eq, Nat.cast_mul]
        have hs_ne : (sOf c : ℝ) ≠ 0 := by exact_mod_cast hsOf_pos.ne'
        have hm_ne : (M'.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hM'_pos).ne'
        field_simp [hs_ne, hm_ne]
      rw [hphi_rew, mul_assoc, ← hf_total]
      have hcop_split : (∑ y ∈ Finset.Icc 1 (M * U₁), f_box y) =
          (∑ y ∈ Finset.Icc 1 (M * U₁), if Nat.Coprime y M' then f_box y else 0) +
          (∑ y ∈ Finset.Icc 1 (M * U₁), if ¬ Nat.Coprime y M' then f_box y else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by by_cases h : Nat.Coprime y M' <;> simp [h]
      rw [hcop_split, mul_add]
      have hsub_rew : (∑ y ∈ Finset.Icc 1 (M * U₁), if y ≡ (u0 + 2) / sOf c [MOD M'] then f_box y else 0) -
          (1 / (M'.totient : ℝ) * (∑ y ∈ Finset.Icc 1 (M * U₁), if Nat.Coprime y M' then f_box y else 0) +
           1 / (M'.totient : ℝ) * (∑ y ∈ Finset.Icc 1 (M * U₁), if ¬ Nat.Coprime y M' then f_box y else 0)) =
          ((∑ y ∈ Finset.Icc 1 (M * U₁), if y ≡ (u0 + 2) / sOf c [MOD M'] then f_box y else 0) -
           1 / (M'.totient : ℝ) * (∑ y ∈ Finset.Icc 1 (M * U₁), if Nat.Coprime y M' then f_box y else 0)) -
          1 / (M'.totient : ℝ) * (∑ y ∈ Finset.Icc 1 (M * U₁), if ¬ Nat.Coprime y M' then f_box y else 0) := by ring
      rw [hsub_rew]
      refine (abs_sub _ _).trans (add_le_add (char_ortho_ap_diff M' ((u0 + 2) / sOf c) (M * U₁) hM'_pos hcop_u0 f_box) ?_)
      rw [abs_mul, abs_of_pos (by exact_mod_cast (Nat.totient_pos.mpr hM'_pos) : (0 : ℝ) < (M'.totient : ℝ)) |> fun _ => abs_of_pos (div_pos one_pos (by exact_mod_cast Nat.totient_pos.mpr hM'_pos))]
      have hinv_le : (1 : ℝ) / (M'.totient : ℝ) ≤ 1 / ((ds.1.totient : ℝ) * ((ds.2.prod id).totient : ℝ)) := by
        refine one_div_le_one_div_of_le (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hdb.1) (by exact_mod_cast Nat.totient_pos.mpr hs_pos)) ?_
        exact_mod_cast hphi_ge
      exact mul_le_mul hinv_le (hnoncop_drop M' hM'_pos hM'_le_Q) (abs_nonneg _) (by positivity)
    · have hSu_emp : S_u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
        have := Finset.mem_singleton.mp (hsub_u0 hu); exact hu0_mem (this ▸ hu)
      rw [hSu_def, hSu_emp, Finset.sum_empty, norm_zero]
      positivity
  -- Sum `hterm_split` over `B_set N ×ˢ R_M3_adm_set N`!
  have hprod_eq :
      (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
         let M' := M₀ / sOf c
         ∑ u ∈ (Finset.range M₀).filter (fun u =>
             u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
             Nat.Coprime ((u + 2) / sOf c) M'),
           (((∑ y ∈ Finset.Icc 1 (M * U₁),
               if y ≡ (u + 2) / sOf c [MOD M'] then f_box y else 0) -
             ((sOf c : ℝ) / (M₀.totient : ℝ)) *
               (∑ m ∈ Finset.Icc 1 M, α m) *
               (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))) =
      ∑ ds ∈ B_set N ×ˢ R_M3_adm_set N,
        (R_M3_sign ds.2 : ℂ) * ((w_U N ds.1 : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀
           let M' := M₀ / sOf c
           ∑ u ∈ (Finset.range M₀).filter (fun u =>
               u ≡ c [MOD 18] ∧ ds.1 * ds.2.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) M'),
             (((∑ y ∈ Finset.Icc 1 (M * U₁),
                 if y ≡ (u + 2) / sOf c [MOD M'] then f_box y else 0) -
               ((sOf c : ℝ) / (M₀.totient : ℝ)) *
                 (∑ m ∈ Finset.Icc 1 M, α m) *
                 (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
  rw [hprod_eq]
  -- Bound Part 1 (character sum grouped by `M' ∈ Icc 1 Q`) and Part 2 (non-coprime drop)
  have hpart1 :
      (∑ ds ∈ B_set N ×ˢ R_M3_adm_set N,
        let M' := Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ / sOf c
        (1 / (M'.totient : ℝ)) *
          ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M',
            ‖∑ y ∈ Finset.Icc 1 (M * U₁), (f_box y : ℂ) * χ (y : ZMod M')‖) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by
    -- Group by `M' ∈ Finset.Icc 1 Q` using `Finset.sum_fiberwise_of_maps_to`!
    let φ_map : ℕ × Finset ℕ → ℕ := fun ds => Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ / sOf c
    have hmaps : ∀ ds ∈ B_set N ×ˢ R_M3_adm_set N, φ_map ds ∈ Finset.Icc 1 Q := fun ds hds => by
      have hds' := Finset.mem_product.mp hds
      have hdb := hB_prop ds.1 hds'.1
      have hs_sub : ds.2 ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hds'.2).1
      have hs_pos : 0 < ds.2.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2.pos
      have hs_le : ds.2.prod id ≤ D_M3' N := (Finset.mem_filter.mp hds'.2).2.1.le
      have h18_M0 : 18 ∣ Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
      have hM0_pos : 0 < Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ :=
        Nat.lcm_pos (Nat.lcm_pos (by decide) (Nat.mul_pos hdb.1 hs_pos)) hq0_pos
      have hM'_pos : 1 ≤ φ_map ds := Nat.div_pos (Nat.le_of_dvd hM0_pos (hsOf_18.trans h18_M0)) hsOf_pos
      have hM0_le : Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ ≤ Q := by
        have h1 : Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ ≤ Nat.lcm 18 (ds.1 * ds.2.prod id) * q₀ :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos (by decide) (Nat.mul_pos hdb.1 hs_pos)) hq0_pos)
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        have h2 : Nat.lcm 18 (ds.1 * ds.2.prod id) ≤ 18 * (ds.1 * ds.2.prod id) :=
          Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.mul_pos hdb.1 hs_pos))
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        calc _ ≤ (18 * (ds.1 * ds.2.prod id)) * q₀ := h1.trans (Nat.mul_le_mul_right q₀ h2)
          _ = 18 * q₀ * ds.1 * ds.2.prod id := by ring
          _ ≤ 18 * q₀ * D_b N * D_M3' N := Nat.mul_le_mul (Nat.mul_le_mul_left _ hdb.2.1) hs_le
      exact Finset.mem_Icc.mpr ⟨hM'_pos, (Nat.div_le_self _ _).trans hM0_le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_le : ∀ M' ∈ Finset.Icc 1 Q,
        (((B_set N ×ˢ R_M3_adm_set N).filter (fun ds => φ_map ds = M')).card : ℝ) ≤
          C_div * (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := fun M' hM' => by
      have hM'1 := (Finset.mem_Icc.mp hM').1
      have hM'Q := (Finset.mem_Icc.mp hM').2
      have hc1 := card_fiber_lcm_le N q₀ M' hY5 hq0_pos hM'1 c hc hB_prop
      have hc2 := hdiv_bd M' hM'1
      have hM'_r : (M' : ℝ) ≤ 2 * (N : ℝ) := by
        have h1 : (M' : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hM'Q
        have h2 : (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
        linarith
      calc (((B_set N ×ˢ R_M3_adm_set N).filter (fun ds => φ_map ds = M')).card : ℝ)
          ≤ (M'.divisors.card : ℝ) := by exact_mod_cast hc1
        _ ≤ C_div * (M' : ℝ) ^ (1 / 10000 : ℝ) := hc2
        _ ≤ C_div * (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) := by gcongr
    have hgroup_le :
        (∑ M' ∈ Finset.Icc 1 Q, ∑ ds ∈ (B_set N ×ˢ R_M3_adm_set N).filter (fun ds => φ_map ds = M'),
          (1 / ((φ_map ds).totient : ℝ)) *
            ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal (φ_map ds),
              ‖∑ y ∈ Finset.Icc 1 (M * U₁), (f_box y : ℂ) * χ (y : ZMod (φ_map ds))‖) ≤
        (C_div * (2 * (N : ℝ)) ^ (1 / 10000 : ℝ)) *
          ∑ M' ∈ Finset.Icc 1 Q, (1 / (M'.totient : ℝ)) *
            ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M',
              ‖∑ y ∈ Finset.Icc 1 (M * U₁), (f_box y : ℂ) * χ (y : ZMod M')‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun M' hM' => ?_
      have heq_f : (∑ ds ∈ (B_set N ×ˢ R_M3_adm_set N).filter (fun ds => φ_map ds = M'),
            (1 / ((φ_map ds).totient : ℝ)) *
              ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal (φ_map ds),
                ‖∑ y ∈ Finset.Icc 1 (M * U₁), (f_box y : ℂ) * χ (y : ZMod (φ_map ds))‖) =
          (((B_set N ×ˢ R_M3_adm_set N).filter (fun ds => φ_map ds = M')).card : ℝ) *
            ((1 / (M'.totient : ℝ)) *
              ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal M',
                ‖∑ y ∈ Finset.Icc 1 (M * U₁), (f_box y : ℂ) * χ (y : ZMod M')‖) := by
        rw [Finset.sum_congr rfl fun ds hds => by rw [(Finset.mem_filter.mp hds).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [heq_f]
      exact mul_le_mul_of_nonneg_right (hfib_le M' hM') (by positivity)
    -- Apply `grh_box_conv_ap_sum` and bound each factor cleanly!
    have hgrh := grh_box_conv_ap_sum inps M (L₁ + 1) U₁ Q R₀ hM1 (by omega) hLU hQ_pos hR0_pos hR0_le_Q α hα_bd
    have hgrh_num :
        2 * ((1 + Real.log (Q : ℝ)) ^ 2 * ((Nat.log 2 Q : ℝ) + 1) *
          (Real.sqrt (2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ)) *
              (2 * (R₀ : ℝ) *
                (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                    4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
                  Real.log ((L₁ + 1 - 1 : ℕ) : ℝ)) +
                (Nat.log 2 Q : ℝ) + 2) +
            Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
                4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
                16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) *
              Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - (L₁ + 1) + 1 : ℕ) : ℝ))) ≤
        100000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
      have hQ_le_2N : (Q : ℝ) ≤ 2 * (N : ℝ) :=
        hQ_lt_half.le.trans ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
      have hN1000_r : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
      have hU1_le : (U₁ : ℝ) ≤ 2 * (2 * (N : ℝ)) := by
        have h1 : U₁ ≤ M * U₁ := Nat.le_mul_of_pos_left U₁ hM1
        have h2 : (U₁ : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by exact_mod_cast h1.trans hMU
        push_cast at h2; linarith
      have hMU_r : (M : ℝ) * (U₁ : ℝ) ≤ 2 * (2 * (N : ℝ)) := by
        have h1 : ((M * U₁ : ℕ) : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by exact_mod_cast hMU
        push_cast at h1; linarith
      have hlogQ : 1 + Real.log (Q : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
        linarith [Real.log_le_log (by positivity) hQ_le_2N]
      have hnatlog_le : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 4 * (N : ℝ) → (Nat.log 2 n : ℝ) + 1 ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) := by
        intro n hn1 hn4
        have hpow_nat : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ 4 * (N : ℝ) := by
          have : (2 : ℝ) ^ Nat.log 2 n = ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by push_cast; rfl
          rw [this]; exact (by exact_mod_cast hpow_nat : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ)).trans hn4
        have hl := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, show 4 * (N : ℝ) = 2 * (2 * (N : ℝ)) by ring, Real.log_mul (by norm_num) h2N_pos.ne'] at hl
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        nlinarith [Real.log_two_lt_d9, show (0 : ℝ) ≤ (Nat.log 2 n : ℝ) by positivity]
      have hlog2Q : (Nat.log 2 Q : ℝ) + 1 ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) := hnatlog_le Q hQ_pos (by linarith)
      have hlog2U : (Nat.log 2 U₁ : ℝ) + 1 ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) := hnatlog_le U₁ (by omega) (by linarith)
      have hharm_le : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (4 * (2 * (N : ℝ))) ^ 2 →
          (harmonic k : ℝ) ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) := by
        intro k hk1 hk_ub
        have h1 : (harmonic k : ℝ) = ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) := by
          rw [harmonic_eq_sum_Icc]; simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
        rw [h1]
        have h2 := sum_inv_Icc_le k
        rw [max_eq_right (by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ))] at h2
        have hl := Real.log_le_log (by positivity) hk_ub
        rw [Real.log_pow, Real.log_mul (by norm_num) h2N_pos.ne'] at hl
        have hlog4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) := by
          have h3_le : (3 : ℝ) ≤ 2 * (N : ℝ) := by
            by_contra hlt
            have h2N_lt3 : 2 * (N : ℝ) < 3 := not_le.mp hlt
            have hle1 : (2 * (N : ℝ)) ^ (1 / 20 : ℝ) ≤ 2 * (N : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
            linarith [hR016]
          have h_exp : Real.exp 1 ≤ 2 * (N : ℝ) := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h3_le
          have := Real.log_le_log (Real.exp_pos 1) h_exp
          rwa [Real.log_exp] at this
        push_cast at hl; linarith only [h2, hl, hlog4, hlog_ge1]
      have hR0_r_ub : (R₀ : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
      have hR0_r_lb : (2 * (N : ℝ)) ^ (1 / 20 : ℝ) / 2 ≤ (R₀ : ℝ) := by
        have := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (1 / 20 : ℝ)); dsimp [R₀]; linarith
      have hharmR : (harmonic ((2 * R₀) ^ 2) : ℝ) ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) := by
        refine hharm_le _ (by nlinarith) ?_
        have h1 : ((2 * R₀ : ℕ) : ℝ) ≤ 4 * (2 * (N : ℝ)) := by
          push_cast; have : (R₀ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hR0_le_Q
          linarith
        exact_mod_cast (pow_le_pow_left₀ (by positivity) h1 2)
      have hharmQ : (harmonic ((2 * Q) ^ 2) : ℝ) ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) := by
        refine hharm_le _ (by nlinarith) ?_
        have h1 : ((2 * Q : ℕ) : ℝ) ≤ 4 * (2 * (N : ℝ)) := by push_cast; linarith
        exact_mod_cast (pow_le_pow_left₀ (by positivity) h1 2)
      -- Bound Term A (small conductor term) and Term B (large sieve term):
      have hTermA :
          Real.sqrt (2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ)) *
            (2 * (R₀ : ℝ) *
              (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                  4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
                Real.log ((L₁ + 1 - 1 : ℕ) : ℝ)) +
              (Nat.log 2 Q : ℝ) + 2) ≤
          3000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
        have hM_plus : (M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ) ≤
            20 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
          have hR2 : (2 * (R₀ : ℝ)) ^ 2 ≤ 4 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
            calc (2 * (R₀ : ℝ)) ^ 2 = 4 * (R₀ : ℝ) ^ 2 := by ring
              _ ≤ 4 * ((2 * (N : ℝ)) ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
              _ = 4 * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
                  rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 / 20 : ℝ)) 2, ← Real.rpow_mul h2N_pos.le]; norm_num
              _ ≤ 4 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
          have h1 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
          have hp_harm : (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ) ≤
              (4 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ)) * (4 * (Real.log (2 * (N : ℝ)) + 1)) :=
            mul_le_mul hR2 hharmR
              (by rw [harmonic_eq_sum_Icc]; push_cast; exact Finset.sum_nonneg fun _ _ => by positivity)
              (by positivity)
          have hM1 : (M : ℝ) + 1 ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
            have h3 : 3 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ 3 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hlog1]) (by positivity)
            linarith only [hM_ub, h1, h3]
          linarith only [hp_harm, hM1]
        have hsq1 : Real.sqrt (2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ)) ≤
            10 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt (M : ℝ) := by
          have hle : 2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ) ≤
              (10 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt (M : ℝ)) ^ 2 := by
            have hsq_r : ((2 * (N : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 = (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul h2N_pos.le]; norm_num
            have hsq_M : (Real.sqrt (M : ℝ)) ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
            calc _ ≤ 2 * (20 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ)) * (M : ℝ) := by gcongr
              _ ≤ 100 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) * (M : ℝ) := by
                  have hlp : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := le_self_pow₀ hlog1 (by decide)
                  have h1 : 2 * (20 * (Real.log (2 * (N : ℝ)) + 1)) ≤ 100 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
                    linarith only [hlp, hlog1]
                  have h2 := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ)))
                    (Nat.cast_nonneg M)
                  linarith only [h2]
              _ = (10 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt (M : ℝ)) ^ 2 := by
                  rw [mul_pow, mul_pow, mul_pow, hsq_r, hsq_M]; ring
          exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
        have hlogL : (1 : ℝ) ≤ Real.log ((L₁ + 1 - 1 : ℕ) : ℝ) := by
          rw [Nat.add_sub_cancel]
          have he : Real.exp 1 ≤ (L₁ : ℝ) := by
            have : (3 : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hL3
            linarith [Real.exp_one_lt_d9]
          exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
        have hU1_pos_r : (0 : ℝ) < (U₁ : ℝ) := by exact_mod_cast (by omega : 0 < U₁)
        have hR0_pos_r : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR0_pos
        have hlogU : Real.log (U₁ : ℝ) ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
          have hl := Real.log_le_log hU1_pos_r hU1_le
          rw [Real.log_mul (by norm_num) h2N_pos.ne'] at hl
          linarith only [hl, Real.log_two_lt_d9, hlog1]
        have hlog4RU : Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ)) ≤ 4 * (Real.log (2 * (N : ℝ)) + 1) := by
          have hle : 4 * (R₀ : ℝ) * (U₁ : ℝ) ≤ (4 * (2 * (N : ℝ))) ^ 2 := by
            have hR_le : (R₀ : ℝ) ≤ 2 * (N : ℝ) := (by exact_mod_cast hR0_le_Q : (R₀ : ℝ) ≤ (Q : ℝ)).trans hQ_le_2N
            calc 4 * (R₀ : ℝ) * (U₁ : ℝ) ≤ 4 * (2 * (N : ℝ)) * (2 * (2 * (N : ℝ))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hU1_le hU1_pos_r.le (by positivity)
              _ = 8 * (2 * (N : ℝ)) ^ 2 := by ring
              _ ≤ 16 * (2 * (N : ℝ)) ^ 2 := by gcongr; norm_num
              _ = (4 * (2 * (N : ℝ))) ^ 2 := by ring
          have hl := Real.log_le_log (mul_pos (mul_pos (by norm_num) hR0_pos_r) hU1_pos_r) hle
          rw [Real.log_pow, Real.log_mul (by norm_num) h2N_pos.ne'] at hl
          have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [hlog4] at hl
          push_cast at hl
          linarith only [hl, Real.log_two_lt_d9, hlog1]
        have hnsqU : (Nat.sqrt U₁ : ℝ) ≤ Real.sqrt (U₁ : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]; exact_mod_cast Nat.sqrt_le U₁
        have hfrac : ((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
              4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
              Real.log ((L₁ + 1 - 1 : ℕ) : ℝ) ≤
            64 * (inps.grh_C + 2) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
          have hnum : (Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
              4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2 ≤
              64 * (inps.grh_C + 2) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
            have h1 : (Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) ≤
                Real.sqrt (U₁ : ℝ) * (4 * (Real.log (2 * (N : ℝ)) + 1)) * (2 * (Real.log (2 * (N : ℝ)) + 1)) := by
              have hlogU_nn : 0 ≤ Real.log (U₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U₁))
              gcongr
            have h2 : 4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2 ≤
                4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (4 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 := by
              have hC := inps.grh_C_pos.le
              have hl_nn : 0 ≤ Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ)) := by
                have hR1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR0_pos
                have hU1 : (1 : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ U₁)
                exact Real.log_nonneg (by calc (1 : ℝ) ≤ 4 * 1 * 1 := by norm_num
                  _ ≤ 4 * (R₀ : ℝ) * (U₁ : ℝ) := by gcongr)
              gcongr
            have hC := inps.grh_C_pos.le
            have hsqU_nn : 0 ≤ Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by positivity
            calc _ ≤ Real.sqrt (U₁ : ℝ) * (4 * (Real.log (2 * (N : ℝ)) + 1)) * (2 * (Real.log (2 * (N : ℝ)) + 1)) +
                  4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (4 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 := add_le_add h1 h2
              _ = (8 + 64 * inps.grh_C) * (Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by ring
              _ ≤ (64 * (inps.grh_C + 2)) * (Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hC]) hsqU_nn
              _ = _ := by ring
          exact (div_le_self (by have := inps.grh_C_pos; positivity) hlogL).trans hnum
        have hfac2 : 2 * (R₀ : ℝ) *
            (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
              Real.log ((L₁ + 1 - 1 : ℕ) : ℝ)) + (Nat.log 2 Q : ℝ) + 2 ≤
            140 * (inps.grh_C + 2) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
          have hsqU1 : (1 : ℝ) ≤ Real.sqrt (U₁ : ℝ) := by
            rw [Real.le_sqrt zero_le_one (by positivity)]; norm_num; exact_mod_cast (by omega : 1 ≤ U₁)
          have hR20 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 20 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
          have hC := inps.grh_C_pos.le
          have h2R : 2 * (R₀ : ℝ) * (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
              Real.log ((L₁ + 1 - 1 : ℕ) : ℝ)) ≤
              128 * (inps.grh_C + 2) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
            calc _ ≤ 2 * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) *
                  (64 * (inps.grh_C + 2) * Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by gcongr
              _ = _ := by ring
          have htail : (Nat.log 2 Q : ℝ) + 2 ≤ 12 * (inps.grh_C + 2) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) *
              Real.sqrt (U₁ : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
            have h1 : (Nat.log 2 Q : ℝ) + 2 ≤ 6 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
              have hsq : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := le_self_pow₀ hlog1 (by decide)
              linarith only [hlog2Q, hlog1, hsq]
            have h2 : (1 : ℝ) ≤ (inps.grh_C + 2) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * Real.sqrt (U₁ : ℝ) :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hC]) hR20) hsqU1
            calc (Nat.log 2 Q : ℝ) + 2 ≤ 6 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := h1
              _ ≤ (12 * ((inps.grh_C + 2) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * Real.sqrt (U₁ : ℝ))) *
                    (Real.log (2 * (N : ℝ)) + 1) ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith only [h2]) (sq_nonneg _)
              _ = _ := by ring
          linarith only [h2R, htail]
        have hsqMU : Real.sqrt (M : ℝ) * Real.sqrt (U₁ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow]
          calc ((M : ℝ) * (U₁ : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (2 * (N : ℝ))) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hMU_r (by norm_num)
            _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) h2N_pos.le
            _ ≤ 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)).trans_eq (Real.rpow_one 2))
                  (by positivity)
        have hexpA : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) ≤
            (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]
          exact Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        calc _ ≤ (10 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * Real.sqrt (M : ℝ)) *
                (140 * (inps.grh_C + 2) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * Real.sqrt (U₁ : ℝ) *
                  (Real.log (2 * (N : ℝ)) + 1) ^ 2) :=
              mul_le_mul hsq1 hfac2 (by have := inps.grh_C_pos; positivity) (by positivity)
          _ = 1400 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 *
                ((2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) *
                  (Real.sqrt (M : ℝ) * Real.sqrt (U₁ : ℝ))) := by ring
          _ ≤ 1400 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 *
                ((2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * (2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ))) := by
              have hC := inps.grh_C_pos.le
              have hp34 : (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
                pow_le_pow_right₀ hlog1 (by norm_num)
              gcongr
          _ = 2800 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 *
                ((2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 20 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) := by ring
          _ ≤ 2800 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
              have hC := inps.grh_C_pos.le; gcongr
          _ ≤ 3000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
              have hC := inps.grh_C_pos.le; gcongr; norm_num
      have hTermB :
          Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
              4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
              16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) *
            Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - (L₁ + 1) + 1 : ℕ) : ℝ) ≤
          2000 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
        have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by push_cast; linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1]
        have hU1_le' : ((U₁ + 1 : ℕ) : ℝ) ≤ 2 * (U₁ : ℝ) := by push_cast; linarith [show (1 : ℝ) ≤ (U₁ : ℝ) by exact_mod_cast (by omega : 1 ≤ U₁)]
        have hb1 : (((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 ≤ 32 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
          have hnum : ((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ) ≤ 8 * (2 * (N : ℝ)) := by
            calc _ ≤ (2 * (M : ℝ)) * (2 * (U₁ : ℝ)) := mul_le_mul hM1_le hU1_le' (by positivity) (by positivity)
              _ = 4 * ((M : ℝ) * (U₁ : ℝ)) := by ring
              _ ≤ 8 * (2 * (N : ℝ)) := by linarith
          have hden : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) / 4 ≤ (R₀ : ℝ) ^ 2 := by
            calc (2 * (N : ℝ)) ^ (1 / 10 : ℝ) / 4
                = ((2 * (N : ℝ)) ^ (1 / 20 : ℝ) / 2) ^ 2 := by
                    rw [div_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (1 / 20 : ℝ)) 2, ← Real.rpow_mul h2N_pos.le]; norm_num
              _ ≤ (R₀ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hR0_r_lb 2
          calc _ ≤ (8 * (2 * (N : ℝ))) / ((2 * (N : ℝ)) ^ (1 / 10 : ℝ) / 4) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
            _ = 32 * ((2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) := by ring
            _ = 32 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
                rw [show 32 * ((2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) =
                    32 * ((2 * (N : ℝ)) ^ (1 : ℝ) / (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) by rw [Real.rpow_one],
                  ← Real.rpow_sub h2N_pos]; congr 2; norm_num
            _ ≤ 32 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
        have hharm_nn : (0 : ℝ) ≤ (harmonic ((2 * Q) ^ 2) : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; exact Finset.sum_nonneg fun _ _ => by positivity
        have hb2 : 4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) ≤
            128 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
          have hM_r9 : (M : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) :=
            hM_ub.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) zero_le_two)
          have hMU_sum : ((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ) ≤ 8 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
            linarith [hM1_le, hU1_le', hM_r9, hU1_ub]
          have h9_le : (2 * (N : ℝ)) ^ (9 / 10 : ℝ) ≤ (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
          calc 4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ)
              ≤ 4 * (8 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ)) * (4 * (Real.log (2 * (N : ℝ)) + 1)) := by gcongr
            _ = 128 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by ring
            _ ≤ 128 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
                have hlp : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := le_self_pow₀ hlog1 (by decide)
                gcongr
        have hb3 : 16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2 ≤
            340000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
          have hQ2 : (Q : ℝ) ^ 2 ≤ 1296 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
            calc (Q : ℝ) ^ 2 ≤ (36 * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hQ_ub 2
              _ = 1296 * ((2 * (N : ℝ)) ^ (4933 / 10000 : ℝ)) ^ 2 := by ring
              _ = 1296 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
                  rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (4933 / 10000 : ℝ)) 2, ← Real.rpow_mul h2N_pos.le]; congr 2; norm_num
          have hh2 : (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2 ≤ 16 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
            calc (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2 ≤ (4 * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 :=
                  pow_le_pow_left₀ hharm_nn hharmQ 2
              _ = 16 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
          calc 16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2
              ≤ 16 * (1296 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ)) * (16 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) := by gcongr
            _ = 331776 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by ring
            _ ≤ 340000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by gcongr; norm_num
        have hsq_rad : Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
              4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
              16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) ≤
            600 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ) := by
          have hsum_rad : (((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
              4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
              16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2 ≤
              (600 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ)) ^ 2 := by
            have hsq49 : ((2 * (N : ℝ)) ^ (4933 / 10000 : ℝ)) ^ 2 = (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
              rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ (4933 / 10000 : ℝ)) 2, ← Real.rpow_mul h2N_pos.le]; norm_num
            have h1_le : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := one_le_pow₀ hlog1
            have h32 : 32 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) ≤
                32 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
              calc 32 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ)
                  = 1 * (32 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ)) := by ring
                _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (32 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ)) :=
                    mul_le_mul_of_nonneg_right h1_le (by positivity)
                _ = 32 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by ring
            calc _ ≤ (32 + 128 + 340000) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by
                  linarith only [hb1, h32, hb2, hb3]
              _ ≤ 360000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (9866 / 10000 : ℝ) := by gcongr; norm_num
              _ = (600 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ)) ^ 2 := by
                  rw [mul_pow, mul_pow, hsq49]; ring
          exact (Real.sqrt_le_sqrt hsum_rad).trans_eq (Real.sqrt_sq (by positivity))
        have hsqMU' : Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - (L₁ + 1) + 1 : ℕ) : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by
          have hle_u : ((U₁ - (L₁ + 1) + 1 : ℕ) : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast (by omega : U₁ - (L₁ + 1) + 1 ≤ U₁)
          calc Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - (L₁ + 1) + 1 : ℕ) : ℝ)
              ≤ Real.sqrt (M : ℝ) * Real.sqrt (U₁ : ℝ) := by gcongr
            _ = Real.sqrt ((M : ℝ) * (U₁ : ℝ)) := (Real.sqrt_mul (by positivity) _).symm
            _ ≤ Real.sqrt (2 * (2 * (N : ℝ))) := Real.sqrt_le_sqrt hMU_r
            _ = (2 * (2 * (N : ℝ))) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
            _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) h2N_pos.le
            _ ≤ 2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)).trans_eq (Real.rpow_one 2))
                  (by positivity)
        calc _ = Real.sqrt _ * (Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - (L₁ + 1) + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (600 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (4933 / 10000 : ℝ)) *
                (2 * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) :=
              mul_le_mul hsq_rad hsqMU' (by positivity) (by positivity)
          _ = 1200 * (Real.log (2 * (N : ℝ)) + 1) * ((2 * (N : ℝ)) ^ (4933 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ)) := by ring
          _ = 1200 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
              rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
          _ ≤ 2000 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by gcongr; norm_num
      have hC := inps.grh_C_pos.le
      have hpow14 : Real.log (2 * (N : ℝ)) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := by
        calc _ = (Real.log (2 * (N : ℝ)) + 1) ^ 1 := (pow_one _).symm
          _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := pow_le_pow_right₀ hlog1 (by norm_num)
      have hsumAB :
          (Real.sqrt (2 * ((M : ℝ) + 1 + (2 * (R₀ : ℝ)) ^ 2 * (harmonic ((2 * R₀) ^ 2) : ℝ)) * (M : ℝ)) *
              (2 * (R₀ : ℝ) *
                (((Nat.sqrt U₁ : ℝ) * ((Nat.log 2 U₁ : ℝ) + 1) * Real.log (U₁ : ℝ) +
                    4 * inps.grh_C * Real.sqrt (U₁ : ℝ) * (Real.log (4 * (R₀ : ℝ) * (U₁ : ℝ))) ^ 2) /
                  Real.log ((L₁ + 1 - 1 : ℕ) : ℝ)) +
                (Nat.log 2 Q : ℝ) + 2) +
            Real.sqrt ((((M + 1 : ℕ) : ℝ) * ((U₁ + 1 : ℕ) : ℝ)) / (R₀ : ℝ) ^ 2 +
                4 * (((M + 1 : ℕ) : ℝ) + ((U₁ + 1 : ℕ) : ℝ)) * (harmonic ((2 * Q) ^ 2) : ℝ) +
                16 * (Q : ℝ) ^ 2 * (harmonic ((2 * Q) ^ 2) : ℝ) ^ 2) *
              Real.sqrt (M : ℝ) * Real.sqrt ((U₁ - (L₁ + 1) + 1 : ℕ) : ℝ)) ≤
          5000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
        have hB' : 2000 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) ≤
            2000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
          have : (1 : ℝ) ≤ inps.grh_C + 2 := by linarith only [hC]
          have h1 := mul_le_mul this hpow14 (by positivity) (by positivity)
          have hnn : 0 ≤ 2000 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by positivity
          calc 2000 * (Real.log (2 * (N : ℝ)) + 1) * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ)
              = (2000 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ)) * (1 * (Real.log (2 * (N : ℝ)) + 1)) := by ring
            _ ≤ (2000 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ)) * ((inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4) :=
                mul_le_mul_of_nonneg_left h1 hnn
            _ = _ := by ring
        linarith
      calc _ ≤ 2 * ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (4 * (Real.log (2 * (N : ℝ)) + 1)) *
              (5000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ))) := by
            have h1 : 0 ≤ 1 + Real.log (Q : ℝ) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ_pos)]
            gcongr
        _ = 40000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 7 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by ring
        _ ≤ 100000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by
            have hp78 : (Real.log (2 * (N : ℝ)) + 1) ^ 7 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 8 :=
              pow_le_pow_right₀ hlog1 (by norm_num)
            have hc_nn : 0 ≤ inps.grh_C + 2 := by positivity
            have hrp_nn : 0 ≤ (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ) := by positivity
            have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp78 hc_nn) hrp_nn
            gcongr; norm_num
    calc _ ≤ (C_div * (2 * (N : ℝ)) ^ (1 / 10000 : ℝ)) *
            (100000 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ)) :=
          hgroup_le.trans (mul_le_mul_of_nonneg_left (hgrh.trans hgrh_num) (by positivity))
      _ = (100000 * C_div * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) *
            ((2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 10000 : ℝ)) *
            ((2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (9933 / 10000 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 100000 * C_div * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 ≤
              (1 / 2 : ℝ) * (1000000 * C_div * (inps.grh_C + 2) * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 10) := by
            have hC : 0 ≤ inps.grh_C + 2 := by linarith [inps.grh_C_pos]
            have hCt1 : (1 : ℝ) ≤ (C_t + 1) ^ 2 := one_le_pow₀ (by linarith only [hCt_pos])
            have hp810 : (Real.log (2 * (N : ℝ)) + 1) ^ 8 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 10 :=
              pow_le_pow_right₀ hlog1 (by norm_num)
            calc 100000 * C_div * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8
                = (100000 * C_div * (inps.grh_C + 2)) * (1 * (Real.log (2 * (N : ℝ)) + 1) ^ 8) := by ring
              _ ≤ (100000 * C_div * (inps.grh_C + 2)) * ((C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 10) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hCt1 hp810 (by positivity) (by positivity)) (by positivity)
              _ ≤ (500000 : ℝ) * (C_div * (inps.grh_C + 2) * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 10) := by
                  have hnn : 0 ≤ C_div * (inps.grh_C + 2) * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 10 := by positivity
                  linarith only [hnn]
              _ = (1 / 2 : ℝ) * (1000000 * C_div * (inps.grh_C + 2) * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 10) := by ring
          have h2 : (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 10000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
          linarith only [h1, hlog10, h2]
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]; congr 2; norm_num
  have hpart2 :
      (∑ ds ∈ B_set N ×ˢ R_M3_adm_set N,
        (1 / ((ds.1.totient : ℝ) * ((ds.2.prod id).totient : ℝ))) * (64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ))) ≤
      (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by
    have hB_tot : ∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
      let P_B := (Finset.Ico 5 (max 5 (Y_mid N))).filter Nat.Prime
      have hsub_img : B_set N ⊆ P_B.powerset.image (fun s => s.prod (id : ℕ → ℕ)) := fun d hd =>
        dvd_finset_prod_primes_mem_image P_B (fun p hp => (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hd).2
      have hY_2N : ((max 5 (Y_mid N) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have := z_chen_le_two_mul (by omega : 10 ≤ N); exact_mod_cast (by omega : max 5 (Y_mid N) ≤ 2 * N)
      calc _ ≤ ∑ d ∈ P_B.powerset.image (fun s => s.prod id), (1 : ℝ) / (d.totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
        _ ≤ ∑ s ∈ P_B.powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ ≤ C_t * (Real.log ((max 5 (Y_mid N) : ℕ) : ℝ) + 1) := hCt 5 (max 5 (Y_mid N)) le_rfl (le_max_left _ _)
        _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
            have hle := Real.log_le_log (by exact_mod_cast (by omega : 0 < max 5 (Y_mid N))) hY_2N
            calc C_t * (Real.log ((max 5 (Y_mid N) : ℕ) : ℝ) + 1)
                ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_left (by linarith) hCt_pos.le
              _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hS_tot : ∑ s ∈ R_M3_adm_set N, (1 : ℝ) / ((s.prod id).totient : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
      have hsub : R_M3_adm_set N ⊆ ((Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime).powerset :=
        Finset.filter_subset _ _
      have hNcut_le : N_cut N ≤ 2 * N := by
        have hlog1' : 1 ≤ Real.log (2 * (N : ℝ)) := by
          have he : Real.exp 1 ≤ 2 * (N : ℝ) := by
            have : (2000 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2000 ≤ 2 * N)
            linarith [Real.exp_one_lt_d9]
          exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
        exact Nat.floor_le_of_le (by
          calc (2 * (N : ℝ)) / (Real.log (2 * (N : ℝ))) ^ 10 ≤ 2 * (N : ℝ) :=
                div_le_self (by positivity) (one_le_pow₀ hlog1')
            _ = ((2 * N : ℕ) : ℝ) := by push_cast; rfl)
      have hw_2N : (w_M3' N : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hDM3.2.2.2.1.trans hNcut_le
      calc _ ≤ ∑ s ∈ ((Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime).powerset,
              (1 : ℝ) / ((s.prod id).totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ C_t * (Real.log (w_M3' N : ℝ) + 1) :=
            hCt (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _) (by omega)
        _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
            have hle := Real.log_le_log (by exact_mod_cast (by omega : 0 < w_M3' N)) hw_2N
            calc C_t * (Real.log (w_M3' N : ℝ) + 1)
                ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_left (by linarith) hCt_pos.le
              _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hfac_eq :
        (∑ ds ∈ B_set N ×ˢ R_M3_adm_set N,
          (1 / ((ds.1.totient : ℝ) * ((ds.2.prod id).totient : ℝ))) * (64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ))) =
        (∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ)) *
        (∑ s ∈ R_M3_adm_set N, (1 : ℝ) / ((s.prod id).totient : ℝ)) * (64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ)) := by
      rw [← Finset.sum_mul, Finset.sum_product, Finset.sum_mul_sum]
      congr 1; refine Finset.sum_congr rfl fun d_b _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hfac_eq]
    calc _ ≤ ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) *
            (64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ)) := by gcongr
      _ = (64 * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by ring
      _ ≤ ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (936 / 10000 : ℝ)) * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 64 * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
              (1 / 2 : ℝ) * (1000000 * C_div * (inps.grh_C + 2) * (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 10) := by
            have hpow : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 10 :=
              pow_le_pow_right₀ hlog1 (by norm_num)
            have hCdiv_ge : (1 : ℝ) ≤ C_div := by
              have := hdiv_bd 1 le_rfl; simp at this; exact this
            have hC : (2 : ℝ) ≤ inps.grh_C + 2 := by linarith [inps.grh_C_pos]
            have hcoef : (64 : ℝ) ≤ (1 / 2 : ℝ) * (1000000 * C_div * (inps.grh_C + 2)) := by nlinarith
            nlinarith [mul_le_mul hcoef hpow (by positivity) (by positivity), sq_nonneg (C_t + 1)]
          have h2 : (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (936 / 10000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
          linarith only [h1, hlog10, h2]
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add h2N_pos]; congr 2; norm_num
  calc _ ≤ ∑ ds ∈ B_set N ×ˢ R_M3_adm_set N,
          ((1 / ((Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ / sOf c).totient : ℝ)) *
            ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal (Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ / sOf c),
              ‖∑ y ∈ Finset.Icc 1 (M * U₁), (f_box y : ℂ) * χ (y : ZMod (Nat.lcm (Nat.lcm 18 (ds.1 * ds.2.prod id)) q₀ / sOf c))‖ +
            (1 / ((ds.1.totient : ℝ) * ((ds.2.prod id).totient : ℝ))) * (64 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ))) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_split)
    _ = _ + _ := Finset.sum_add_distrib
    _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) + (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := add_le_add
          hpart1 hpart2
    _ = (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by ring

set_option maxHeartbeats 1200000 in
private lemma stage2E_block_Tbdry_bound (inps : ChenGrhInputs.{0, 0})
    (N c q₀ r₀ k : ℕ) (ι : Type) [DecidableEq ι] (I : Finset ι)
    (A_lo A_hi P3_lo : ι → ℕ) (α : ι → ℕ → ℝ) (C_div C_t : ℝ)
    (hN1000 : 1000 ≤ N) (hNcut3 : 3 ≤ N_cut N) (hNcut_le : N_cut N ≤ 2 * N) (hk_le : k ≤ 2 * N)
    (hCdiv_pos : 0 < C_div) (hCt_pos : 0 < C_t)
    (hdiv_bd : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ (1 / 40000 : ℝ))
    (hlog8 : 1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 ≤
      (2 * (N : ℝ)) ^ (1 / 40000 : ℝ))
    (hblk : ∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧
      (A_hi b : ℝ) ≤ (1 + (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)) * (A_lo b : ℝ) ∧
      (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
      z_chen N - 1 ≤ P3_lo b ∧
      (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
      (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q))
    (hdiv_sum : ∀ y, 1 ≤ y → y ≤ 2 * N + 2 → ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
      (if m ∣ y then α b m else 0) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (y.divisors.card : ℝ))
    (hBR_pt : ∀ p ∈ hiI N, |B_U N p * R_M3_sum N p| ≤ C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ)) :
    let Y_lo := (N_cut N + 2) / sOf c
    let Y_hi := (k + 2) / sOf c
    let L1 : ι → ℕ := fun b => max (P3_lo b) (Y_lo / A_lo b)
    let U1 : ι → ℕ := fun b => Y_hi / A_hi b
    let T_bdry : ℕ → ℝ := fun p =>
      ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
        if ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ ¬ (L1 b < p₃ ∧ p₃ ≤ U1 b) ∧ m * p₃ = (p + 2) / sOf c
        then α b m else 0
    ‖∑ p ∈ Finset.Ioc (N_cut N) k,
      if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_bdry p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0‖ ≤
      (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
  intro Y_lo Y_hi L1 U1 T_bdry
  let η : ℝ := (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hsOf_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hsOf_pos : 0 < sOf c := by rcases hsOf_cases with h | h <;> omega
  let S_bdry := (Finset.Ioc (N_cut N) k).filter (fun p =>
    p ≡ c [MOD 18] ∧
    ((((p + 2) / sOf c : ℕ) : ℝ) ≤ (1 + η) * (Y_lo : ℝ) ∨ (Y_hi : ℝ) / (1 + η) ≤ (((p + 2) / sOf c : ℕ) : ℝ)))
  have hTbdry_zero : ∀ p ∈ Finset.Ioc (N_cut N) k, p ≡ c [MOD 18] → p ∉ S_bdry → T_bdry p = 0 := by
    intro p hp hpc hnot
    have h1 : ¬ ((((p + 2) / sOf c : ℕ) : ℝ) ≤ (1 + η) * (Y_lo : ℝ) ∨ (Y_hi : ℝ) / (1 + η) ≤ (((p + 2) / sOf c : ℕ) : ℝ)) :=
      fun hor => hnot (Finset.mem_filter.mpr ⟨hp, hpc, hor⟩)
    push Not at h1
    dsimp only [T_bdry]
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]; rintro ⟨p₃, _, hlo3, hnotin, heq3⟩
    have hbi := hblk b hb
    have hm1 := Finset.mem_Ioc.mp hm
    have hA_lo_pos : (0 : ℝ) < (A_lo b : ℝ) := by exact_mod_cast hbi.1
    have hA_hi_pos : (0 : ℝ) < (A_hi b : ℝ) := by exact_mod_cast (hbi.1.trans hbi.2.1)
    have h1η_pos : 0 < 1 + η := by linarith
    have hmp3_r : (((p + 2) / sOf c : ℕ) : ℝ) = (m : ℝ) * (p₃ : ℝ) := by exact_mod_cast heq3.symm
    by_cases hgt : L1 b < p₃
    · have hgt_U : U1 b < p₃ := by omega
      have hYhi_lt : Y_hi < A_hi b * p₃ := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < A_hi b)).mp hgt_U
        rwa [mul_comm] at this
      have hYhi_r : (Y_hi : ℝ) < (A_hi b : ℝ) * (p₃ : ℝ) := by exact_mod_cast hYhi_lt
      have hm_ge : (A_lo b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1.1.le
      have hdiv_le : (Y_hi : ℝ) / (1 + η) ≤ (((p + 2) / sOf c : ℕ) : ℝ) := by
        rw [div_le_iff₀ h1η_pos, hmp3_r]
        calc (Y_hi : ℝ) ≤ (A_hi b : ℝ) * (p₃ : ℝ) := hYhi_r.le
          _ ≤ ((1 + η) * (A_lo b : ℝ)) * (p₃ : ℝ) := by gcongr; exact hbi.2.2.1
          _ = ((A_lo b : ℝ) * (p₃ : ℝ)) * (1 + η) := by ring
          _ ≤ ((m : ℝ) * (p₃ : ℝ)) * (1 + η) := by gcongr
      linarith [h1.2]
    · have hle_L : p₃ ≤ L1 b := by omega
      have hle_div : p₃ ≤ Y_lo / A_lo b := by
        dsimp [L1] at hle_L; rcases max_cases (P3_lo b) (Y_lo / A_lo b) with ⟨heq, _⟩ | ⟨heq, _⟩
        · omega
        · omega
      have hp3_r : (p₃ : ℝ) ≤ (Y_lo : ℝ) / (A_lo b : ℝ) :=
        (by exact_mod_cast hle_div : (p₃ : ℝ) ≤ ((Y_lo / A_lo b : ℕ) : ℝ)).trans Nat.cast_div_le
      have hm_le : (m : ℝ) ≤ (A_hi b : ℝ) := by exact_mod_cast hm1.2
      have hy_le : (((p + 2) / sOf c : ℕ) : ℝ) ≤ (1 + η) * (Y_lo : ℝ) := by
        rw [hmp3_r]
        calc (m : ℝ) * (p₃ : ℝ) ≤ (A_hi b : ℝ) * ((Y_lo : ℝ) / (A_lo b : ℝ)) := by gcongr
          _ ≤ ((1 + η) * (A_lo b : ℝ)) * ((Y_lo : ℝ) / (A_lo b : ℝ)) := by gcongr; exact hbi.2.2.1
          _ = (1 + η) * (Y_lo : ℝ) := by field_simp [hA_lo_pos.ne']
      linarith [h1.1]
  have hSbdry_card : (S_bdry.card : ℝ) ≤ 12 * η * (2 * (N : ℝ)) + 20 := by
    let S1 : Finset ℕ := (Finset.Ioc (N_cut N) k).filter (fun p => (((p + 2) / sOf c : ℕ) : ℝ) ≤ (1 + η) * (Y_lo : ℝ))
    let S2 : Finset ℕ := (Finset.Ioc (N_cut N) k).filter (fun p => (Y_hi : ℝ) / (1 + η) ≤ (((p + 2) / sOf c : ℕ) : ℝ))
    have hsub : S_bdry ⊆ S1 ∪ S2 := fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      rw [Finset.mem_union]
      rcases h1.2.2 with ha | hb
      · exact Or.inl (Finset.mem_filter.mpr ⟨h1.1, ha⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨h1.1, hb⟩)
    have hS1_le : (S1.card : ℝ) ≤ 6 * η * (2 * (N : ℝ)) + 10 := by
      let U_s1 := Nat.floor ((sOf c : ℝ) * ((1 + η) * (Y_lo : ℝ)) + 4)
      have hsub1 : S1 ⊆ Finset.Ioc (N_cut N) U_s1 := fun p hp => by
        have h1 := Finset.mem_filter.mp hp; have h2 := Finset.mem_Ioc.mp h1.1
        refine Finset.mem_Ioc.mpr ⟨h2.1, Nat.le_floor ?_⟩
        have hdiv : p + 2 < sOf c * ((p + 2) / sOf c) + sOf c := by
          have := Nat.lt_mul_div_succ (p + 2) hsOf_pos; rw [Nat.mul_succ] at this; exact this
        have hdiv_r : (p : ℝ) + 2 ≤ (sOf c : ℝ) * (((p + 2) / sOf c : ℕ) : ℝ) + (sOf c : ℝ) := by exact_mod_cast hdiv.le
        have hs3 : (sOf c : ℝ) ≤ 3 := by rcases hsOf_cases with h | h <;> rw [h] <;> norm_num
        have hmul : (sOf c : ℝ) * (((p + 2) / sOf c : ℕ) : ℝ) ≤ (sOf c : ℝ) * ((1 + η) * (Y_lo : ℝ)) :=
          mul_le_mul_of_nonneg_left h1.2 (by positivity)
        linarith
      have hc1 : (S1.card : ℝ) ≤ ((U_s1 - N_cut N : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub1).trans (by rw [Nat.card_Ioc])
      have hYlo_le : (sOf c : ℝ) * (Y_lo : ℝ) ≤ (N_cut N : ℝ) + 2 := by exact_mod_cast Nat.mul_div_le (N_cut N + 2) (sOf c)
      have hNcut_le_r : (N_cut N : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hNcut_le
      have h2le2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
      have hUs1_le : (U_s1 : ℝ) ≤ (N_cut N : ℝ) + 2 * η * (2 * (N : ℝ)) + 6 := by
        have hfl := Nat.floor_le (by positivity : 0 ≤ (sOf c : ℝ) * ((1 + η) * (Y_lo : ℝ)) + 4)
        have : (sOf c : ℝ) * ((1 + η) * (Y_lo : ℝ)) = (1 + η) * ((sOf c : ℝ) * (Y_lo : ℝ)) := by ring
        nlinarith
      by_cases hle : N_cut N ≤ U_s1
      · rw [Nat.cast_sub hle] at hc1; nlinarith [show 0 ≤ η * (2 * (N : ℝ)) by positivity]
      · have : U_s1 - N_cut N = 0 := by omega
        rw [this, Nat.cast_zero] at hc1; linarith [show 0 ≤ η * (2 * (N : ℝ)) by positivity]
    have hS2_le : (S2.card : ℝ) ≤ 6 * η * (2 * (N : ℝ)) + 10 := by
      let L_s2 := Nat.floor ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η))) - 4
      have hsub2 : S2 ⊆ Finset.Ioc L_s2 k := fun p hp => by
        have h1 := Finset.mem_filter.mp hp; have h2 := Finset.mem_Ioc.mp h1.1
        refine Finset.mem_Ioc.mpr ⟨?_, h2.2⟩
        have hdiv : sOf c * ((p + 2) / sOf c) ≤ p + 2 := Nat.mul_div_le (p + 2) (sOf c)
        have hdiv_r : (sOf c : ℝ) * (((p + 2) / sOf c : ℕ) : ℝ) ≤ (p : ℝ) + 2 := by exact_mod_cast hdiv
        have hmul : (sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η)) ≤ (p : ℝ) + 2 :=
          (mul_le_mul_of_nonneg_left h1.2 (by positivity)).trans hdiv_r
        have hfl : (Nat.floor ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η))) : ℝ) ≤ (p : ℝ) + 2 :=
          (Nat.floor_le (by positivity)).trans hmul
        have hfl_n : Nat.floor ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η))) ≤ p + 2 := by exact_mod_cast hfl
        have hp_ge3 : 3 ≤ p := by omega
        dsimp [L_s2]; omega
      have hc2 : (S2.card : ℝ) ≤ ((k - L_s2 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub2).trans (by rw [Nat.card_Ioc])
      have hYhi_ge : (k : ℝ) - 1 ≤ (sOf c : ℝ) * (Y_hi : ℝ) := by
        have hlt := Nat.lt_mul_div_succ (k + 2) hsOf_pos; rw [Nat.mul_succ] at hlt
        have hlt_r : (k : ℝ) + 2 ≤ (sOf c : ℝ) * (Y_hi : ℝ) + (sOf c : ℝ) := by exact_mod_cast hlt.le
        have hs3 : (sOf c : ℝ) ≤ 3 := by rcases hsOf_cases with h | h <;> rw [h] <;> norm_num
        linarith
      have h1η_pos : 0 < 1 + η := by linarith
      have hk_r : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk_le
      have hLs2_ge : (k : ℝ) - η * (2 * (N : ℝ)) - 8 ≤ (L_s2 : ℝ) := by
        have hfl : (sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η)) - 1 ≤ (Nat.floor ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η))) : ℝ) := by
          linarith [Nat.lt_floor_add_one ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η)))]
        have hdiv_ge : (k : ℝ) - 1 - η * (k : ℝ) ≤ (sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η)) := by
          rw [mul_div_assoc', le_div_iff₀ h1η_pos]
          nlinarith [hYhi_ge, hη_pos, show (0 : ℝ) ≤ η ^ 2 * (k : ℝ) by positivity]
        have hsub_ge : (Nat.floor ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η))) : ℝ) - 4 ≤ (L_s2 : ℝ) := by
          dsimp [L_s2]
          by_cases h4 : 4 ≤ Nat.floor ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η)))
          · rw [Nat.cast_sub h4]; norm_num
          · have : (Nat.floor ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η))) : ℝ) ≤ 4 := by exact_mod_cast (by omega : _ ≤ 4)
            linarith [show (0 : ℝ) ≤ (Nat.floor ((sOf c : ℝ) * ((Y_hi : ℝ) / (1 + η))) - 4 : ℕ) by positivity]
        nlinarith
      by_cases hle : L_s2 ≤ k
      · rw [Nat.cast_sub hle] at hc2; nlinarith [show 0 ≤ η * (2 * (N : ℝ)) by positivity]
      · have : k - L_s2 = 0 := by omega
        rw [this, Nat.cast_zero] at hc2; linarith [show 0 ≤ η * (2 * (N : ℝ)) by positivity]
    calc (S_bdry.card : ℝ) ≤ ((S1 ∪ S2).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast Finset.card_union_le S1 S2
      _ ≤ (6 * η * (2 * (N : ℝ)) + 10) + (6 * η * (2 * (N : ℝ)) + 10) := add_le_add hS1_le hS2_le
      _ = 12 * η * (2 * (N : ℝ)) + 20 := by ring
  have hTbdry_pt : ∀ p ∈ S_bdry, |T_bdry p| ≤
      C_div * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (4 * (N : ℝ)) ^ (1 / 40000 : ℝ) := fun p hp => by
    have hp_I := (Finset.mem_filter.mp hp).1
    have hp_le : p ≤ 2 * N := (Finset.mem_Ioc.mp hp_I).2.trans hk_le
    have hy_le : (p + 2) / sOf c ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
    have hy_pos : 0 < (p + 2) / sOf c := Nat.div_pos (by have := (Finset.mem_Ioc.mp hp_I).1; omega) hsOf_pos
    have hT_nn : 0 ≤ T_bdry p := Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun m _ => by
      split_ifs; exact (hblk b hb).2.2.2.2.2.2.1 m |>.1; exact le_rfl
    rw [abs_of_nonneg hT_nn]
    calc T_bdry p ≤ ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), if m ∣ (p + 2) / sOf c then α b m else 0 := by
          refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun m _ => ?_
          by_cases hex : ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ ¬ (L1 b < p₃ ∧ p₃ ≤ U1 b) ∧ m * p₃ = (p + 2) / sOf c
          · rcases hex with ⟨p₃, _, _, _, heq⟩
            rw [if_pos ⟨p₃, ‹_›, ‹_›, ‹_›, heq⟩, if_pos ⟨p₃, heq.symm⟩]
          · rw [if_neg hex]; split_ifs; exact (hblk b hb).2.2.2.2.2.2.1 m |>.1; exact le_rfl
      _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (((p + 2) / sOf c).divisors.card : ℝ) := hdiv_sum _ hy_pos hy_le
      _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (C_div * (4 * (N : ℝ)) ^ (1 / 40000 : ℝ)) := by
          gcongr
          refine (hdiv_bd _ hy_pos).trans (mul_le_mul_of_nonneg_left ?_ hCdiv_pos.le)
          exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hy_le.trans (by omega : 2 * N + 2 ≤ 4 * N))) (by norm_num)
      _ = C_div * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (4 * (N : ℝ)) ^ (1 / 40000 : ℝ) := by ring
  have h4_r : (4 * (N : ℝ)) ^ (1 / 40000 : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ) := by
    rw [show 4 * (N : ℝ) = 2 * (2 * (N : ℝ)) by ring, Real.mul_rpow (by norm_num) h2N_pos.le]
    gcongr; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
  have hsub_S : S_bdry ⊆ Finset.Ioc (N_cut N) k := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub_S (fun p hp hnot => by
    by_cases hpc : p ≡ c [MOD 18]
    · rw [hTbdry_zero p hp hpc hnot]; simp
    · simp [hpc])]
  calc _ ≤ ∑ p ∈ S_bdry, (2 * C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (3 / 40000 : ℝ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hp_hi : p ∈ hiI N := Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (hsub_S hp)).1, (Finset.mem_Ioc.mp (hsub_S hp)).2.trans hk_le⟩
          calc |T_bdry p| * |B_U N p * R_M3_sum N p|
              ≤ (C_div * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ))) *
                  (C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ)) :=
                mul_le_mul ((hTbdry_pt p hp).trans (by gcongr)) (hBR_pt p hp_hi) (abs_nonneg _) (by positivity)
            _ = 2 * C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
                  ((2 * (N : ℝ)) ^ (1 / 40000 : ℝ) * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ)) := by ring
            _ = 2 * C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (3 / 40000 : ℝ) := by
                rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
        · rw [norm_zero]; positivity
    _ = (S_bdry.card : ℝ) * (2 * C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (3 / 40000 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (32 * η * (2 * (N : ℝ))) * (2 * C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (3 / 40000 : ℝ)) := by
        have hη2N : η * (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
          dsimp [η]
          conv_lhs => arg 2; rw [← Real.rpow_one (2 * (N : ℝ))]
          rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
        have h20 : (20 : ℝ) ≤ 20 * η * (2 * (N : ℝ)) := by
          have h1 : (1 : ℝ) ≤ η * (2 * (N : ℝ)) := hη2N ▸ Real.one_le_rpow h2N1 (by norm_num)
          linarith
        gcongr; linarith
    _ = (64 * C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          (η * (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (3 / 40000 : ℝ)) := by ring
    _ ≤ ((1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ)) *
          ((2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (3 / 40000 : ℝ)) := by
        have hη2N : η * (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
          dsimp [η]
          conv_lhs => arg 2; rw [← Real.rpow_one (2 * (N : ℝ))]
          rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
        rw [hη2N]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : 64 * C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
            (1 / 8 : ℝ) * (1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) := by
          have hC := inps.grh_C_pos.le
          have hp28 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 8 :=
            pow_le_pow_right₀ hlog1 (by norm_num)
          have hc3 : C_div ^ 3 ≤ (C_div + 1) ^ 3 := pow_le_pow_left₀ hCdiv_pos.le (by linarith) 3
          have hct2 : (1 : ℝ) ≤ (C_t + 1) ^ 2 := by nlinarith
          have hcg : (2 : ℝ) ≤ inps.grh_C + 2 := by linarith
          have hprod : C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
              (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by
            calc C_div ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 2
                ≤ (C_div + 1) ^ 3 * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := mul_le_mul hc3 hp28 (by positivity) (by positivity)
              _ = (C_div + 1) ^ 3 * 1 * 1 * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by ring
              _ ≤ (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by gcongr; linarith
          have hprod_nn : 0 ≤ (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by positivity
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hlog8 (by norm_num : (0 : ℝ) ≤ 1 / 8))
    _ = (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]; congr 2; norm_num
    _ ≤ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)

set_option maxHeartbeats 1200000 in
private lemma stage2E_block_D1_bound
    (N c q₀ r₀ k : ℕ) (ι : Type) [DecidableEq ι] (I : Finset ι)
    (A_lo A_hi P3_lo : ι → ℕ) (α : ι → ℕ → ℝ)
    (hc : c ∈ R18) (hq0_pos : 1 ≤ q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N) (hr0_lt : r₀ < q₀)
    (hk_le : k ≤ 2 * N) (hN1000 : 1000 ≤ N) (hD1 : 1 < D_M3' N) (hz16 : 16 ≤ z_chen N)
    (hQ_lt_z : ChenBridge.Q_arc N < z_chen N) (hgap : 1000 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hBU_eq : ∀ p : ℕ, 0 < p → B_U N p = ∑ d_b ∈ B_set N, if d_b ∣ p then w_U N d_b else 0)
    (hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b)
    (hI_card : (I.card : ℝ) ≤ (2 * (N : ℝ)) ^ (43 / 10000 : ℝ))
    (hblk : ∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧
      (A_hi b : ℝ) ≤ (1 + (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)) * (A_lo b : ℝ) ∧
      (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
      z_chen N - 1 ≤ P3_lo b ∧
      (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
      (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q))
    (hbox : ∀ c ∈ R18, ∀ (q₀ r₀ : ℕ), 1 ≤ q₀ → q₀ ≤ ChenBridge.Q_arc N → r₀ < q₀ →
      ∀ (M L₁ U₁ : ℕ) (α_seq : ℕ → ℝ),
        1 ≤ M → 3 ≤ L₁ → L₁ < U₁ → M * U₁ ≤ 2 * N + 2 →
        (M : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) →
        (U₁ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) →
        z_chen N - 1 ≤ L₁ →
        (∀ m, |α_seq m| ≤ 2) →
        (∀ m, α_seq m ≠ 0 → 1 ≤ m ∧ m ≤ M ∧ ∀ p, p ∣ m → Nat.Prime p → z_chen N ≤ p) →
        ‖∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           let M' := M₀ / sOf c
           ∑ u ∈ (Finset.range M₀).filter (fun u =>
               u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) M'),
             (((∑ y ∈ Finset.Icc 1 (M * U₁),
                 if y ≡ (u + 2) / sOf c [MOD M'] then
                   Taske724d7d203de1af512de02c5_convSeq α_seq
                     (Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁) M U₁ y
                 else 0) -
               ((sOf c : ℝ) / (M₀.totient : ℝ)) *
                 (∑ m ∈ Finset.Icc 1 M, α_seq m) *
                 (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))‖ ≤
          (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ)) :
    let Y_lo := (N_cut N + 2) / sOf c
    let Y_hi := (k + 2) / sOf c
    let L1 : ι → ℕ := fun b => max (P3_lo b) (Y_lo / A_lo b)
    let U1 : ι → ℕ := fun b => Y_hi / A_hi b
    let T_int : ℕ → ℝ := fun p =>
      ∑ b ∈ I, if L1 b < U1 b then
        Taske724d7d203de1af512de02c5_convSeq (α b)
          (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b) ((p + 2) / sOf c)
      else 0
    let M_prime : ℝ := ∑ b ∈ I, if L1 b < U1 b then
      (∑ m ∈ Finset.Icc 1 (A_hi b), α b m) * (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) else 0
    ‖(∑ p ∈ Finset.Ioc (N_cut N) k,
        if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_int p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) -
      (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
         if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
             Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
           (((sOf c : ℝ) / (M₀.totient : ℝ) : ℝ) : ℂ) * (M_prime : ℂ)
         else 0))‖ ≤ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
  intro Y_lo Y_hi L1 U1 T_int M_prime
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hsOf_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hsOf_pos : 0 < sOf c := by rcases hsOf_cases with h | h <;> omega
  have hsOf_18 : sOf c ∣ 18 := by rcases hsOf_cases with h | h <;> rw [h] <;> decide
  have hsOf_c2 : sOf c ∣ c + 2 := by
    dsimp [sOf]; split_ifs with h1; omega; exact one_dvd _
  have hLHS_exp :
      (∑ p ∈ Finset.Ioc (N_cut N) k,
        if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_int p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) =
      ∑ b ∈ I, if L1 b < U1 b then
        ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           let M' := M₀ / sOf c
           ∑ u ∈ (Finset.range M₀).filter (fun u =>
               u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) M'),
             ((∑ y ∈ Finset.Icc 1 (A_hi b * U1 b),
                 if y ≡ (u + 2) / sOf c [MOD M'] then
                   Taske724d7d203de1af512de02c5_convSeq (α b)
                     (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b) y
                 else 0 : ℝ) : ℂ))
      else 0 := by
    have hswap_b :
        (∑ p ∈ Finset.Ioc (N_cut N) k,
          if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_int p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) =
        ∑ b ∈ I, if L1 b < U1 b then
          ∑ p ∈ Finset.Ioc (N_cut N) k,
            if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then
              ((Taske724d7d203de1af512de02c5_convSeq (α b)
                  (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b) ((p + 2) / sOf c) *
                (B_U N p * R_M3_sum N p) : ℝ) : ℂ)
            else 0
        else 0 := by
      have h1 : ∀ p ∈ Finset.Ioc (N_cut N) k,
          (if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_int p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) =
          ∑ b ∈ I, if L1 b < U1 b then
            if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then
              ((Taske724d7d203de1af512de02c5_convSeq (α b)
                  (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b) ((p + 2) / sOf c) *
                (B_U N p * R_M3_sum N p) : ℝ) : ℂ)
            else 0
          else 0 := fun p _ => by
        by_cases hcond : p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀]
        · rw [if_pos hcond]; dsimp only [T_int]
          rw [Finset.sum_mul, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp [hcond]
        · rw [if_neg hcond]; symm
          exact Finset.sum_eq_zero fun b _ => by split_ifs <;> simp [hcond]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => by split_ifs; rfl; simp
    rw [hswap_b]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hLU : L1 b < U1 b
    · rw [if_pos hLU, if_pos hLU]
      have hbi := hblk b hb
      let f_b := Taske724d7d203de1af512de02c5_convSeq (α b)
        (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b)
      have hBR_exp : ∀ p ∈ Finset.Ioc (N_cut N) k,
          (if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((f_b ((p + 2) / sOf c) * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) =
          ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
            if p ≡ c [MOD 18] ∧ d_b * s.prod id ∣ p ∧ p ≡ r₀ [MOD q₀] then (f_b ((p + 2) / sOf c) : ℂ) else 0 := fun p hp => by
        have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp).1; omega
        by_cases hcond : p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀]
        · rw [if_pos hcond, hBU_eq p hp_pos, R_M3_sum_eq_adm_sign N p hD1 hp_pos]
          have hr : f_b ((p + 2) / sOf c) *
              ((∑ d_b ∈ B_set N, if d_b ∣ p then w_U N d_b else 0) *
               (∑ s ∈ R_M3_adm_set N, R_M3_sign s * if s.prod id ∣ p then (1 : ℝ) else 0)) =
              ∑ s ∈ R_M3_adm_set N, R_M3_sign s * ∑ d_b ∈ B_set N, w_U N d_b *
                if d_b * s.prod id ∣ p then f_b ((p + 2) / sOf c) else 0 := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s hs => ?_
            refine Finset.sum_congr rfl fun d_b hd_b => ?_
            have hdb := hB_prop d_b hd_b
            have hs_sub : s ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
              Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
            have hcop_dbs : Nat.Coprime d_b (s.prod id) := by
              refine Nat.coprime_of_dvd fun q hq hqd hqs => ?_
              obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hq.prime hqs
              have hr' := Finset.mem_filter.mp (hs_sub hr)
              rw [(Nat.prime_dvd_prime_iff_eq hq hr'.2).mp hqr] at hqd
              have := (hdb.2.2.2.1 r hqd hr'.2).2; have := (Finset.mem_Ico.mp hr'.1).1; omega
            have hdvd_iff : d_b * s.prod id ∣ p ↔ d_b ∣ p ∧ s.prod id ∣ p :=
              ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
               fun ⟨h1, h2⟩ => hcop_dbs.mul_dvd_of_dvd_of_dvd h1 h2⟩
            by_cases h1 : d_b ∣ p <;> by_cases h2 : s.prod id ∣ p
            · rw [if_pos h1, if_pos h2, if_pos (hdvd_iff.mpr ⟨h1, h2⟩)]; ring
            · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hdvd_iff.mp h).2)]; ring
            · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hdvd_iff.mp h).1)]; ring
            · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hdvd_iff.mp h).1)]; ring
          rw [hr, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Complex.ofReal_mul, Complex.ofReal_sum]
          congr 1; refine Finset.sum_congr rfl fun d_b _ => ?_
          rw [Complex.ofReal_mul]; congr 1
          by_cases hd : d_b * s.prod id ∣ p
          · rw [if_pos hd, if_pos ⟨hcond.1, hd, hcond.2⟩]
          · rw [if_neg hd, if_neg (fun h => hd h.2.1), Complex.ofReal_zero]
        · rw [if_neg hcond]; symm
          exact Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d_b _ =>
            mul_eq_zero_of_right _ (by rw [if_neg]; rintro ⟨h1, _, h3⟩; exact hcond ⟨h1, h3⟩))
      rw [Finset.sum_congr rfl hBR_exp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d_b hd_b => ?_
      rw [← Finset.mul_sum]; congr 1
      have hdb := hB_prop d_b hd_b
      have hs_sub : s ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hs_pos : 0 < s.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2.pos
      let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
      let M' := M₀ / sOf c
      have h18_M0 : 18 ∣ M₀ := (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)
      have hM0_pos : 0 < M₀ := Nat.lcm_pos (Nat.lcm_pos (by decide) (Nat.mul_pos hdb.1 hs_pos)) hq0_pos
      have hsOf_M0 : sOf c ∣ M₀ := hsOf_18.trans h18_M0
      have hcrt := crt_R18_db_s_q0_iff c q₀ d_b (s.prod id) r₀ hq0_pos hdb.1 hs_pos
      let S_all := (Finset.range M₀).filter (fun u => u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀])
      let S_cop := (Finset.range M₀).filter (fun u =>
        u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧ Nat.Coprime ((u + 2) / sOf c) M')
      have hfb_supp : ∀ y : ℕ, f_b y ≠ 0 →
          Y_lo < y ∧ y ≤ Y_hi ∧ ∀ q : ℕ, q ∣ y → Nat.Prime q → z_chen N ≤ q := by
        intro y hy
        dsimp only [f_b, Taske724d7d203de1af512de02c5_convSeq] at hy
        obtain ⟨m, hm, hm_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        obtain ⟨p₃, hp₃, hp3_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_nz
        have heq_y : m * p₃ = y := by by_contra hne; exact hp3_nz (if_neg hne)
        rw [if_pos heq_y] at hp3_nz
        have hα_nz : α b m ≠ 0 := left_ne_zero_of_mul hp3_nz
        have hpi_nz : Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b) p₃ ≠ 0 := right_ne_zero_of_mul hp3_nz
        have hm_info := hbi.2.2.2.2.2.2.2 m hα_nz
        have hp3_info : L1 b + 1 ≤ p₃ ∧ p₃ ≤ U1 b ∧ Nat.Prime p₃ := by
          dsimp [Taske724d7d203de1af512de02c5_primeInd] at hpi_nz
          by_contra hnc; exact hpi_nz (if_neg hnc)
        refine ⟨?_, ?_, ?_⟩
        · have h1 : Y_lo < A_lo b * (Y_lo / A_lo b + 1) := Nat.lt_mul_div_succ Y_lo hbi.1
          have h2 : Y_lo / A_lo b + 1 ≤ p₃ := by
            have hmax : Y_lo / A_lo b ≤ L1 b := le_max_right (P3_lo b) (Y_lo / A_lo b)
            omega
          calc Y_lo < A_lo b * (Y_lo / A_lo b + 1) := h1
            _ ≤ m * p₃ := Nat.mul_le_mul hm_info.1.le h2
            _ = y := heq_y
        · calc y = m * p₃ := heq_y.symm
            _ ≤ A_hi b * (Y_hi / A_hi b) := Nat.mul_le_mul hm_info.2.1 hp3_info.2.1
            _ ≤ Y_hi := Nat.mul_div_le Y_hi (A_hi b)
        · intro q hqy hqpr
          rw [← heq_y] at hqy
          rcases hqpr.dvd_mul.mp hqy with hqm | hqp3
          · exact hm_info.2.2 q hqm hqpr
          · rw [(Nat.prime_dvd_prime_iff_eq hqpr hp3_info.2.2).mp hqp3]
            have hmax : P3_lo b ≤ L1 b := le_max_left (P3_lo b) (Y_lo / A_lo b)
            have := hbi.2.2.2.2.2.1; omega
      rcases Finset.card_le_one_iff_subset_singleton.mp hcrt.1 with ⟨u0, hsub_u0⟩
      by_cases hu0_all : u0 ∈ S_all
      · have hSall_eq : S_all = {u0} := Finset.Subset.antisymm hsub_u0 (Finset.singleton_subset_iff.mpr hu0_all)
        have hu0_f := Finset.mem_filter.mp hu0_all
        have hsOf_u2 : sOf c ∣ u0 + 2 :=
          (Nat.ModEq.dvd_iff ((hu0_f.2.1.of_dvd hsOf_18).add_right 2) dvd_rfl).mpr hsOf_c2
        by_cases hu0_cop : Nat.Coprime ((u0 + 2) / sOf c) M'
        · have hScop_eq : S_cop = {u0} := by
            ext u; simp only [S_cop, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨h1, h2, h3, h4, _⟩
              exact Finset.mem_singleton.mp (hSall_eq ▸ Finset.mem_filter.mpr ⟨h1, h2, h3, h4⟩)
            · rintro rfl; exact ⟨hu0_f.1, hu0_f.2.1, hu0_f.2.2.1, hu0_f.2.2.2, hu0_cop⟩
          dsimp only [S_cop, M₀, M'] at hScop_eq
          dsimp only
          have hcast_lhs : (∑ p ∈ Finset.Ioc (N_cut N) k,
              if p ≡ c [MOD 18] ∧ d_b * s.prod id ∣ p ∧ p ≡ r₀ [MOD q₀] then (f_b ((p + 2) / sOf c) : ℂ) else 0) =
              ((∑ p ∈ Finset.Ioc (N_cut N) k,
                if p ≡ c [MOD 18] ∧ d_b * s.prod id ∣ p ∧ p ≡ r₀ [MOD q₀] then f_b ((p + 2) / sOf c) else 0 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
          rw [hScop_eq, Finset.sum_singleton, hcast_lhs]
          congr 1
          have hcong : ∀ p, (p ≡ c [MOD 18] ∧ d_b * s.prod id ∣ p ∧ p ≡ r₀ [MOD q₀]) ↔ p ≡ u0 [MOD M₀] := fun p => by
            have h1 := hcrt.2 p
            dsimp only [S_all, M₀] at hSall_eq
            rw [h1, hSall_eq]; simp [M₀]
          simp_rw [hcong]
          have hbij1 : (∑ p ∈ Finset.Ioc (N_cut N) k, if p ≡ u0 [MOD M₀] then f_b ((p + 2) / sOf c) else 0) =
              ∑ y ∈ Finset.Ioc Y_lo Y_hi, if y ≡ (u0 + 2) / sOf c [MOD M'] then f_b y else 0 := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_bij (fun p _ => (p + 2) / sOf c) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro p hp
              have h1 := Finset.mem_filter.mp hp; have h2 := Finset.mem_Ioc.mp h1.1
              have hdp2 : sOf c ∣ p + 2 := (Nat.ModEq.dvd_iff ((h1.2.of_dvd hsOf_M0).add_right 2) dvd_rfl).mpr hsOf_u2
              have hlo : Y_lo < (p + 2) / sOf c := by
                dsimp [Y_lo]; rw [Nat.div_lt_iff_lt_mul hsOf_pos, mul_comm, Nat.mul_div_cancel' hdp2]; omega
              have hhi' : (p + 2) / sOf c ≤ Y_hi := Nat.div_le_div_right (by omega)
              have hmod : (p + 2) / sOf c ≡ (u0 + 2) / sOf c [MOD M'] := by
                have hm : sOf c * ((p + 2) / sOf c) ≡ sOf c * ((u0 + 2) / sOf c) [MOD sOf c * M'] := by
                  rw [Nat.mul_div_cancel' hdp2, Nat.mul_div_cancel' hsOf_u2, Nat.mul_div_cancel' hsOf_M0]
                  exact h1.2.add_right 2
                exact Nat.ModEq.mul_left_cancel' hsOf_pos.ne' hm
              exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi'⟩, hmod⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
              have hd1 : sOf c ∣ p₁ + 2 := (Nat.ModEq.dvd_iff ((h1.of_dvd hsOf_M0).add_right 2) dvd_rfl).mpr hsOf_u2
              have hd2 : sOf c ∣ p₂ + 2 := (Nat.ModEq.dvd_iff ((h2.of_dvd hsOf_M0).add_right 2) dvd_rfl).mpr hsOf_u2
              have := congrArg (sOf c * ·) heq
              rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2] at this; omega
            · intro y hy
              have h1 := Finset.mem_filter.mp hy; have h2 := Finset.mem_Ioc.mp h1.1
              have hsy_gt : N_cut N + 2 < sOf c * y := by
                have := (Nat.div_lt_iff_lt_mul hsOf_pos).mp h2.1; rw [mul_comm] at this; exact this
              have hsy_le : sOf c * y ≤ k + 2 := by
                have := (Nat.le_div_iff_mul_le hsOf_pos).mp h2.2; rw [mul_comm] at this; exact this
              refine ⟨sOf c * y - 2, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
              · have hm : sOf c * y ≡ sOf c * ((u0 + 2) / sOf c) [MOD sOf c * M'] := by
                  simpa [Nat.ModEq, Nat.mul_mod_mul_left] using congrArg (sOf c * ·) h1.2
                rw [Nat.mul_div_cancel' hsOf_u2, Nat.mul_div_cancel' hsOf_M0] at hm
                have : (sOf c * y - 2) + 2 ≡ u0 + 2 [MOD M₀] := by rwa [Nat.sub_add_cancel (by omega)]
                exact Nat.ModEq.add_right_cancel' 2 this
              · rw [Nat.sub_add_cancel (by omega), Nat.mul_div_cancel_left _ hsOf_pos]
          rw [hbij1]
          have hsupp_eq : ∀ (S₁ S₂ : Finset ℕ), (∀ y, f_b y ≠ 0 → y ∈ S₁ ∧ y ∈ S₂) →
              (∑ y ∈ S₁, if y ≡ (u0 + 2) / sOf c [MOD M'] then f_b y else 0) =
              (∑ y ∈ S₂, if y ≡ (u0 + 2) / sOf c [MOD M'] then f_b y else 0) := by
            intro S₁ S₂ hS
            calc (∑ y ∈ S₁, if y ≡ (u0 + 2) / sOf c [MOD M'] then f_b y else 0)
                = ∑ y ∈ S₁ ∪ S₂, if y ≡ (u0 + 2) / sOf c [MOD M'] then f_b y else 0 :=
                  Finset.sum_subset Finset.subset_union_left fun y _ hnot => by
                    split_ifs
                    · by_contra hne; exact hnot (hS y hne).1
                    · rfl
              _ = ∑ y ∈ S₂, if y ≡ (u0 + 2) / sOf c [MOD M'] then f_b y else 0 :=
                  (Finset.sum_subset Finset.subset_union_right fun y _ hnot => by
                    split_ifs
                    · by_contra hne; exact hnot (hS y hne).2
                    · rfl).symm
          refine hsupp_eq _ _ fun y hy => ?_
          have hys := hfb_supp y hy
          refine ⟨Finset.mem_Ioc.mpr ⟨hys.1, hys.2.1⟩, Finset.mem_Icc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hys.1, ?_⟩⟩
          dsimp only [f_b, Taske724d7d203de1af512de02c5_convSeq] at hy
          obtain ⟨m, hm, hm_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
          obtain ⟨p₃, hp₃, hp3_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_nz
          have heq_y : m * p₃ = y := by by_contra hne; exact hp3_nz (if_neg hne)
          rw [← heq_y]
          exact Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hp₃).2
        · have hScop_emp : S_cop = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
            have hu' := Finset.mem_filter.mp hu
            have heq : u = u0 := Finset.mem_singleton.mp (hSall_eq ▸ Finset.mem_filter.mpr ⟨hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2.1⟩)
            exact hu0_cop (heq ▸ hu'.2.2.2.2)
          dsimp only [S_cop, M₀, M'] at hScop_emp
          dsimp only
          rw [hScop_emp, Finset.sum_empty]
          refine Finset.sum_eq_zero fun p hp => ?_
          by_cases hcond : p ≡ c [MOD 18] ∧ d_b * s.prod id ∣ p ∧ p ≡ r₀ [MOD q₀]
          · rw [if_pos hcond]
            obtain ⟨u₁, hu₁, hpu₁⟩ := (hcrt.2 p).mp hcond
            have heq_u : u₁ = u0 := Finset.mem_singleton.mp (hSall_eq ▸ hu₁)
            rw [heq_u] at hpu₁
            obtain ⟨q, hq_pr, hq_gcd⟩ := Nat.exists_prime_and_dvd hu0_cop
            have hq_u : q ∣ (u0 + 2) / sOf c := hq_gcd.trans (Nat.gcd_dvd_left _ _)
            have hq_M : q ∣ M' := hq_gcd.trans (Nat.gcd_dvd_right _ _)
            have hcop6 := coprime_sOf_div_six hc hu0_f.2.1
            have hq_ge5 : 5 ≤ q := by
              have hq2 : q ≠ 2 := fun h => by
                have := Nat.dvd_gcd (h ▸ hq_u) (by decide : 2 ∣ 6); rw [hcop6.2.gcd_eq_one] at this; omega
              have hq3 : q ≠ 3 := fun h => by
                have := Nat.dvd_gcd (h ▸ hq_u) (by decide : 3 ∣ 6); rw [hcop6.2.gcd_eq_one] at this; omega
              have := hq_pr.two_le
              have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq_pr) (by decide)
              omega
            have hq_u2 : q ∣ u0 + 2 := by
              have := hq_u.trans (dvd_mul_left ((u0 + 2) / sOf c) (sOf c))
              rwa [Nat.mul_div_cancel' hsOf_u2] at this
            have hq_M0 : q ∣ M₀ := by
              have := hq_M.trans (dvd_mul_left M' (sOf c))
              rwa [Nat.mul_div_cancel' hsOf_M0] at this
            have hq_q0 : q ∣ q₀ := by
              have hq_mul : q ∣ 18 * (d_b * s.prod id) * q₀ :=
                hq_M0.trans ((Nat.lcm_dvd_mul _ _).trans (Nat.mul_dvd_mul_right (Nat.lcm_dvd_mul _ _) q₀))
              rcases hq_pr.dvd_mul.mp hq_mul with h18ds | hq0'
              · rcases hq_pr.dvd_mul.mp h18ds with h18 | hds
                · exfalso
                  rcases hq_pr.dvd_mul.mp (show q ∣ 2 * (3 * 3) from h18) with hq2 | hq9
                  · have := Nat.le_of_dvd (by decide) hq2; omega
                  · have hq3 : q ∣ 3 := by rcases hq_pr.dvd_mul.mp hq9 with h | h <;> exact h
                    have := Nat.le_of_dvd (by decide) hq3; omega
                · exfalso
                  have hqu0 : q ∣ u0 := hds.trans hu0_f.2.2.1
                  have hq2 : q ∣ 2 := (Nat.dvd_add_right hqu0).mp hq_u2
                  have := Nat.le_of_dvd (by decide) hq2; omega
              · exact hq0'
            have hq_lt_z : q < z_chen N :=
              lt_of_le_of_lt ((Nat.le_of_dvd hq0_pos hq_q0).trans hq0_le) hQ_lt_z
            have hdp2 : sOf c ∣ p + 2 := (Nat.ModEq.dvd_iff ((hpu₁.of_dvd hsOf_M0).add_right 2) dvd_rfl).mpr hsOf_u2
            have hq_p2 : q ∣ p + 2 := (Nat.ModEq.dvd_iff ((hpu₁.of_dvd hq_M0).add_right 2) dvd_rfl).mpr hq_u2
            have hq_y : q ∣ (p + 2) / sOf c := by
              have hcop_qs : Nat.Coprime q (sOf c) := by
                refine Nat.coprime_of_dvd fun r hr hrq hrs => ?_
                have : r ≤ 3 := (Nat.le_of_dvd hsOf_pos hrs).trans (by rcases hsOf_cases with h | h <;> omega)
                rw [(Nat.prime_dvd_prime_iff_eq hr hq_pr).mp hrq] at this; omega
              exact hcop_qs.dvd_of_dvd_mul_left ((Nat.mul_div_cancel' hdp2).symm ▸ hq_p2)
            have hfb0 : f_b ((p + 2) / sOf c) = 0 := by
              by_contra hne
              have := (hfb_supp _ hne).2.2 q hq_y hq_pr; omega
            simp [hfb0]
          · rw [if_neg hcond]
      · have hSall_emp : S_all = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
          exact hu0_all (Finset.mem_singleton.mp (hsub_u0 hu) ▸ hu)
        have hScop_emp : S_cop = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
          have hu' := Finset.mem_filter.mp hu
          have : u ∈ S_all := Finset.mem_filter.mpr ⟨hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2.1⟩
          rw [hSall_emp] at this; exact Finset.notMem_empty u this
        dsimp only [S_cop, M₀, M'] at hScop_emp
        dsimp only
        rw [hScop_emp, Finset.sum_empty]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg]; intro hcond
        obtain ⟨u, hu, _⟩ := (hcrt.2 p).mp hcond
        dsimp only [S_all, M₀] at hSall_emp
        rw [hSall_emp] at hu; exact Finset.notMem_empty u hu
    · rw [if_neg hLU, if_neg hLU]
  have hRHS_exp :
      (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
         if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
             Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
           (((sOf c : ℝ) / (M₀.totient : ℝ) : ℝ) : ℂ) * (M_prime : ℂ)
         else 0)) =
      ∑ b ∈ I, if L1 b < U1 b then
        ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           let M' := M₀ / sOf c
           ∑ _u ∈ (Finset.range M₀).filter (fun u =>
               u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) M'),
             ((((sOf c : ℝ) / (M₀.totient : ℝ)) *
               (∑ m ∈ Finset.Icc 1 (A_hi b), α b m) *
               (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))
      else 0 := by
    have hstep1 : ∀ s ∈ R_M3_adm_set N, ∀ d_b ∈ B_set N,
        (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
         if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
             Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
           (((sOf c : ℝ) / (M₀.totient : ℝ) : ℝ) : ℂ) * (M_prime : ℂ)
         else 0) =
        ∑ b ∈ I, if L1 b < U1 b then
          let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
          let M' := M₀ / sOf c
          ∑ _u ∈ (Finset.range M₀).filter (fun u =>
              u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
              Nat.Coprime ((u + 2) / sOf c) M'),
            ((((sOf c : ℝ) / (M₀.totient : ℝ)) *
              (∑ m ∈ Finset.Icc 1 (A_hi b), α b m) *
              (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ)
        else 0 := fun s hs d_b hd_b => by
      have hdb := hB_prop d_b hd_b
      have hs_sub : s ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hs_pos : 0 < s.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2.pos
      let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
      let M' := M₀ / sOf c
      let S_cop := (Finset.range M₀).filter (fun u =>
        u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧ Nat.Coprime ((u + 2) / sOf c) M')
      have hcard : S_cop.card ≤ 1 := by
        have hsub : S_cop ⊆ (Finset.range M₀).filter (fun u => u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀]) :=
          fun u hu => by have h1 := Finset.mem_filter.mp hu; exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
        exact (Finset.card_le_card hsub).trans (crt_R18_db_s_q0_iff c q₀ d_b (s.prod id) r₀ hq0_pos hdb.1 hs_pos).1
      by_cases hex : ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
          Nat.Coprime ((u + 2) / sOf c) M'
      · rcases hex with ⟨u0, hu0_lt, h1, h2, h3, h4⟩
        have hu0_mem : u0 ∈ S_cop := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu0_lt, h1, h2, h3, h4⟩
        have hScop_eq : S_cop = {u0} := Finset.card_le_one_iff_subset_singleton.mp hcard |> fun ⟨v, hv⟩ =>
          Finset.Subset.antisymm (Finset.mem_singleton.mp (hv hu0_mem) ▸ hv) (Finset.singleton_subset_iff.mpr hu0_mem)
        rw [if_pos ⟨u0, hu0_lt, h1, h2, h3, h4⟩]
        dsimp only [M_prime]; rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hLU : L1 b < U1 b
        · dsimp only [S_cop, M₀, M'] at hScop_eq
          rw [if_pos hLU, if_pos hLU]
          rw [hScop_eq, Finset.sum_singleton]
          push_cast; ring
        · rw [if_neg hLU, if_neg hLU, Complex.ofReal_zero, mul_zero]
      · have hScop_emp : S_cop = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
          have h1 := Finset.mem_filter.mp hu
          exact hex ⟨u, Finset.mem_range.mp h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
        dsimp only [S_cop, M₀, M'] at hScop_emp
        dsimp only
        rw [if_neg hex]; symm
        exact Finset.sum_eq_zero fun b _ => by
          split_ifs
          · exact Finset.sum_eq_zero fun u hu => absurd (hScop_emp ▸ hu) (Finset.notMem_empty u)
          · rfl
    have hstep2 :
        (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
             (((sOf c : ℝ) / (M₀.totient : ℝ) : ℝ) : ℂ) * (M_prime : ℂ)
           else 0)) =
        ∑ s ∈ R_M3_adm_set N, ∑ d_b ∈ B_set N, ∑ b ∈ I,
          if L1 b < U1 b then
            (R_M3_sign s : ℂ) * ((w_U N d_b : ℂ) *
              (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
               let M' := M₀ / sOf c
               ∑ _u ∈ (Finset.range M₀).filter (fun u =>
                   u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
                   Nat.Coprime ((u + 2) / sOf c) M'),
                 ((((sOf c : ℝ) / (M₀.totient : ℝ)) *
                   (∑ m ∈ Finset.Icc 1 (A_hi b), α b m) *
                   (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ)))
          else 0 := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d_b hd_b => ?_
      rw [hstep1 s hs d_b hd_b, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
    rw [hstep2]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hLU : L1 b < U1 b
    · rw [if_pos hLU]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d_b _ => by rw [if_pos hLU]
    · rw [if_neg hLU]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun d_b _ => by rw [if_neg hLU]
  rw [hLHS_exp, hRHS_exp, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ b ∈ I, (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        by_cases hLU : L1 b < U1 b
        · rw [if_pos hLU, if_pos hLU]
          have hbi := hblk b hb
          have hAhi1 : 1 ≤ A_hi b := hbi.1.trans hbi.2.1
          have hL1_ge3 : 3 ≤ L1 b := by
            have hmax : P3_lo b ≤ L1 b := le_max_left (P3_lo b) (Y_lo / A_lo b)
            have := hbi.2.2.2.2.2.1; omega
          have hMU_le : A_hi b * U1 b ≤ 2 * N + 2 :=
            (Nat.mul_div_le Y_hi (A_hi b)).trans ((Nat.div_le_self _ _).trans (by omega))
          have hU1_ub : (U1 b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
            have h1 : (U1 b : ℝ) ≤ (Y_hi : ℝ) / (A_hi b : ℝ) := Nat.cast_div_le
            have hY_le : (Y_hi : ℝ) ≤ 2 * (2 * (N : ℝ)) := by
              have : Y_hi ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
              have h2le : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
              have : (Y_hi : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at this; linarith
            have hA_ge : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_hi b : ℝ) :=
              hbi.2.2.2.2.1.trans (by exact_mod_cast hbi.2.1)
            calc (U1 b : ℝ) ≤ (Y_hi : ℝ) / (A_hi b : ℝ) := h1
              _ ≤ (2 * (2 * (N : ℝ))) / (2 * (N : ℝ)) ^ (1 / 10 : ℝ) :=
                  div_le_div₀ (by positivity) hY_le (by positivity) hA_ge
              _ = 2 * ((2 * (N : ℝ)) / (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) := by ring
              _ = 2 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) := by
                  conv_lhs => arg 2; arg 1; rw [← Real.rpow_one (2 * (N : ℝ))]
                  rw [← Real.rpow_sub h2N_pos]; congr 2; norm_num
          have hrew_sub :
              (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
                (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
                 let M' := M₀ / sOf c
                 ∑ u ∈ (Finset.range M₀).filter (fun u =>
                     u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
                     Nat.Coprime ((u + 2) / sOf c) M'),
                   ((∑ y ∈ Finset.Icc 1 (A_hi b * U1 b),
                       if y ≡ (u + 2) / sOf c [MOD M'] then
                         Taske724d7d203de1af512de02c5_convSeq (α b)
                           (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b) y
                       else 0 : ℝ) : ℂ))) -
              (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
                (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
                 let M' := M₀ / sOf c
                 ∑ _u ∈ (Finset.range M₀).filter (fun u =>
                     u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
                     Nat.Coprime ((u + 2) / sOf c) M'),
                   ((((sOf c : ℝ) / (M₀.totient : ℝ)) *
                     (∑ m ∈ Finset.Icc 1 (A_hi b), α b m) *
                     (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))) =
              ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
                (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
                 let M' := M₀ / sOf c
                 ∑ u ∈ (Finset.range M₀).filter (fun u =>
                     u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
                     Nat.Coprime ((u + 2) / sOf c) M'),
                   (((∑ y ∈ Finset.Icc 1 (A_hi b * U1 b),
                       if y ≡ (u + 2) / sOf c [MOD M'] then
                         Taske724d7d203de1af512de02c5_convSeq (α b)
                           (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b) y
                       else 0) -
                     ((sOf c : ℝ) / (M₀.totient : ℝ)) *
                       (∑ m ∈ Finset.Icc 1 (A_hi b), α b m) *
                       (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
            rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun d_b _ => ?_
            rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun u _ => by push_cast; rfl
          rw [hrew_sub]
          exact hbox c hc q₀ r₀ hq0_pos hq0_le hr0_lt (A_hi b) (L1 b) (U1 b) (α b)
            hAhi1 hL1_ge3 hLU hMU_le hbi.2.2.2.1 hU1_ub
            (hbi.2.2.2.2.2.1.trans (le_max_left _ _))
            (fun m => by rw [abs_of_nonneg (hbi.2.2.2.2.2.2.1 m).1]; exact (hbi.2.2.2.2.2.2.1 m).2)
            (fun m hm => let h := hbi.2.2.2.2.2.2.2 m hm; ⟨by omega, h.2.1, h.2.2⟩)
        · rw [if_neg hLU, if_neg hLU, sub_self, norm_zero]; positivity
    _ = (I.card : ℝ) * (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (N : ℝ)) ^ (43 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ) := by gcongr
    _ = (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
    _ ≤ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
        have h8 : (8 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 10000 : ℝ) :=
          (by norm_num : (8 : ℝ) ≤ 1000).trans (hgap.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
        have heq : (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) =
            (2 * (N : ℝ)) ^ (2 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
        rw [heq]; nlinarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) by positivity]

set_option maxHeartbeats 1200000 in
private lemma stage2E_block_D2_diff (inps : ChenGrhInputs.{0, 0})
    (N c k : ℕ) (ι : Type) [DecidableEq ι] (I : Finset ι)
    (A_lo A_hi P3_lo : ι → ℕ) (α : ι → ℕ → ℝ)
    (hN1000 : 1000 ≤ N) (hk_le : k ≤ 2 * N) (hz16 : 16 ≤ z_chen N)
    (h17 : 100 ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))
    (hblk : ∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧
      (A_hi b : ℝ) ≤ (1 + (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)) * (A_lo b : ℝ) ∧
      (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
      z_chen N - 1 ≤ P3_lo b ∧
      (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
      (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q))
    (hsum_inv : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ)) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4)
    (hsum_tot : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m) ≤ (2 * (N : ℝ)) ^ (67 / 100 : ℝ)) :
    let Y_lo := (N_cut N + 2) / sOf c
    let Y_hi := (k + 2) / sOf c
    let L1 : ι → ℕ := fun b => max (P3_lo b) (Y_lo / A_lo b)
    let U1 : ι → ℕ := fun b => Y_hi / A_hi b
    let M_prime : ℝ := ∑ b ∈ I, if L1 b < U1 b then
      (∑ m ∈ Finset.Icc 1 (A_hi b), α b m) * (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) else 0
    let M_pbox : ℝ := ∑ b ∈ I, if L1 b < U1 b then
      ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m *
        ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
          (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))) else 0
    |(sOf c : ℝ) * M_prime - M_pbox| ≤
      60 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (84 / 100 : ℝ) := by
  intro Y_lo Y_hi L1 U1 M_prime M_pbox
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hsOf_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hsOf_pos : 0 < sOf c := by rcases hsOf_cases with h | h <;> omega
  have hrew_M : (sOf c : ℝ) * M_prime - M_pbox =
      ∑ b ∈ I, if L1 b < U1 b then
        ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m *
          ((sOf c : ℝ) * (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) -
            ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
              (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))))
      else 0 := by
    dsimp only [M_prime, M_pbox]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases hLU : L1 b < U1 b
    · rw [if_pos hLU, if_pos hLU, if_pos hLU]
      have hbi := hblk b hb
      have hsub_m : Finset.Ioc (A_lo b) (A_hi b) ⊆ Finset.Icc 1 (A_hi b) := fun m hm =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2⟩
      have hα_eq : ∑ m ∈ Finset.Icc 1 (A_hi b), α b m = ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m := by
        symm; refine Finset.sum_subset hsub_m fun m _ hnot => ?_
        by_contra hne; have := hbi.2.2.2.2.2.2.2 m hne
        exact hnot (Finset.mem_Ioc.mpr ⟨this.1, this.2.1⟩)
      rw [hα_eq, Finset.sum_mul]
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    · rw [if_neg hLU, if_neg hLU, if_neg hLU]; simp
  rw [hrew_M]
  have hper_bm : ∀ b ∈ I, L1 b < U1 b → ∀ m ∈ Finset.Ioc (A_lo b) (A_hi b),
      |(sOf c : ℝ) * (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) -
        ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
          (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))| ≤
      45 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
    intro b hb hLU m hm
    have hbi := hblk b hb
    have hm1 := Finset.mem_Ioc.mp hm
    have hL1_ge3 : 3 ≤ L1 b := by
      have hmax : P3_lo b ≤ L1 b := le_max_left (P3_lo b) (Y_lo / A_lo b)
      have := hbi.2.2.2.2.2.1; omega
    have hU1_le : U1 b ≤ 2 * N := by
      have h1 : A_hi b * U1 b ≤ Y_hi := Nat.mul_div_le Y_hi (A_hi b)
      have h2 : Y_hi ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
      have h3 : 2 ≤ A_hi b := by
        have : (2 : ℝ) ≤ (A_hi b : ℝ) := (by norm_num : (2 : ℝ) ≤ 100).trans
          ((h17.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))).trans
            (hbi.2.2.2.2.1.trans (by exact_mod_cast hbi.2.1)))
        exact_mod_cast this
      nlinarith
    have hp1 := prime_count_vs_inv_log_Ioc inps N (L1 b) (U1 b) (by omega) hL1_ge3 hLU.le hU1_le
    have hp2 := inv_log_vs_p_sum_Ioc (sOf c) m (L1 b) (U1 b) hsOf_pos (by omega) hL1_ge3 hLU.le
    have hs_ne : (sOf c : ℝ) ≠ 0 := by exact_mod_cast hsOf_pos.ne'
    have hs3 : (sOf c : ℝ) ≤ 3 := by rcases hsOf_cases with h | h <;> rw [h] <;> norm_num
    have hsplit_s : (sOf c : ℝ) * (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) -
          ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
            (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))) =
        (sOf c : ℝ) * (((∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) -
            ∑ n ∈ Finset.Ioc (L1 b) (U1 b), (1 : ℝ) / Real.log (n : ℝ)) +
          ((∑ n ∈ Finset.Ioc (L1 b) (U1 b), (1 : ℝ) / Real.log (n : ℝ)) -
            (1 / (sOf c : ℝ)) * ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
              (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))))) := by
      field_simp [hs_ne]; ring
    rw [hsplit_s, abs_mul, abs_of_pos (by exact_mod_cast hsOf_pos : (0 : ℝ) < (sOf c : ℝ))]
    have hsqU_le : Real.sqrt (U1 b : ℝ) ≤ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
      have h1 : (U1 b : ℝ) ≤ (2 * (2 * (N : ℝ))) / (m : ℝ) := by
        have hA_ge_m : (m : ℝ) ≤ (A_hi b : ℝ) := by exact_mod_cast hm1.2
        have hY_le : (Y_hi : ℝ) ≤ 2 * (2 * (N : ℝ)) := by
          have : Y_hi ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
          have h2le : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
          have : (Y_hi : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this; linarith
        have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact (Nat.cast_div_le : (U1 b : ℝ) ≤ (Y_hi : ℝ) / (A_hi b : ℝ)).trans
          (div_le_div₀ (by positivity) hY_le hm_rpos hA_ge_m)
      calc Real.sqrt (U1 b : ℝ) ≤ Real.sqrt ((2 * (2 * (N : ℝ))) / (m : ℝ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]; ring
        _ ≤ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
            gcongr; rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))), one_mul]
      refine Real.sqrt_le_sqrt ?_
      have hm_le : (m : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) :=
        (by exact_mod_cast hm1.2 : (m : ℝ) ≤ (A_hi b : ℝ)).trans hbi.2.2.2.1
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 100).trans (h17.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      calc (m : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := hm_le
        _ ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (1 : ℝ) := by rw [← Real.rpow_add h2N_pos]; norm_num
        _ = 2 * (N : ℝ) := Real.rpow_one _
    have hlogU : Real.log (U1 b : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have hU1_posR : (0 : ℝ) < (U1 b : ℝ) := by exact_mod_cast (by omega : 0 < U1 b)
      have hU1_leR : (U1 b : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hU1_le
      linarith [Real.log_le_log hU1_posR hU1_leR]
    have hC := inps.grh_C_pos.le
    have hsum_err : (6 * inps.grh_C + 4) * Real.sqrt (U1 b : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 +
        2 * (Real.log (U1 b : ℝ) + 1) ≤
        15 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
      have hA : (6 * inps.grh_C + 4) * Real.sqrt (U1 b : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
          (12 * inps.grh_C + 8) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
        calc _ ≤ (6 * inps.grh_C + 4) * (2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ))) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by gcongr
          _ = _ := by ring
      have hB : 2 * (Real.log (U1 b : ℝ) + 1) ≤
          2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by
        have h1 : Real.log (U1 b : ℝ) + 1 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by nlinarith [hlogU, hlog1]
        nlinarith [h1_le_sq, sq_nonneg (Real.log (2 * (N : ℝ)) + 1)]
      have hfac_nn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ)) := by positivity
      nlinarith
    calc (sOf c : ℝ) * |((∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) -
            ∑ n ∈ Finset.Ioc (L1 b) (U1 b), (1 : ℝ) / Real.log (n : ℝ)) +
          ((∑ n ∈ Finset.Ioc (L1 b) (U1 b), (1 : ℝ) / Real.log (n : ℝ)) -
            (1 / (sOf c : ℝ)) * ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
              (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))))|
        ≤ 3 * (((6 * inps.grh_C + 4) * Real.sqrt (U1 b : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2) +
            2 * (Real.log (U1 b : ℝ) + 1)) := by
          refine mul_le_mul hs3 ((abs_add_le _ _).trans (add_le_add hp1 hp2)) (abs_nonneg _) (by norm_num)
      _ ≤ 3 * (15 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ))) := by
          gcongr
      _ = _ := by ring
  have hcs : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / Real.sqrt (m : ℝ)) ≤
      (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (335 / 1000 : ℝ) := by
    have hsq : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / Real.sqrt (m : ℝ)) ^ 2 ≤
        ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (335 / 1000 : ℝ)) ^ 2 := by
      let S_bm := I.sigma (fun b => Finset.Ioc (A_lo b) (A_hi b))
      have hrew_s : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / Real.sqrt (m : ℝ)) =
          ∑ x ∈ S_bm, Real.sqrt (α x.1 x.2) * Real.sqrt (α x.1 x.2 / (x.2 : ℝ)) := by
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun m hm => ?_
        have hα0 : 0 ≤ α b m := (hblk b hb).2.2.2.2.2.2.1 m |>.1
        rw [Real.sqrt_div hα0, ← mul_div_assoc, Real.mul_self_sqrt hα0]
      rw [hrew_s]
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq S_bm
        (fun x => Real.sqrt (α x.1 x.2)) (fun x => Real.sqrt (α x.1 x.2 / (x.2 : ℝ)))
      have h1 : (∑ x ∈ S_bm, (Real.sqrt (α x.1 x.2)) ^ 2) =
          ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m := by
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun m _ =>
          Real.sq_sqrt ((hblk b hb).2.2.2.2.2.2.1 m).1
      have h2 : (∑ x ∈ S_bm, (Real.sqrt (α x.1 x.2 / (x.2 : ℝ))) ^ 2) =
          ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ) := by
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun m _ =>
          Real.sq_sqrt (div_nonneg ((hblk b hb).2.2.2.2.2.2.1 m).1 (Nat.cast_nonneg _))
      rw [h1, h2] at hcs0
      calc _ ≤ (2 * (N : ℝ)) ^ (67 / 100 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
            hcs0.trans (mul_le_mul hsum_tot hsum_inv (Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun m _ =>
              div_nonneg ((hblk b hb).2.2.2.2.2.2.1 m).1 (Nat.cast_nonneg _)) (by positivity))
        _ = ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (335 / 1000 : ℝ)) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ (335 / 1000 : ℝ)) 2,
              ← Real.rpow_mul h2N_pos.le]; norm_num; ring
    have hnn : 0 ≤ ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / Real.sqrt (m : ℝ) :=
      Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun m _ =>
        div_nonneg ((hblk b hb).2.2.2.2.2.2.1 m).1 (Real.sqrt_nonneg _)
    have hR_nn : 0 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (335 / 1000 : ℝ) := by positivity
    nlinarith [sq_nonneg ((∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / Real.sqrt (m : ℝ)) -
      (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (335 / 1000 : ℝ))]
  calc _ ≤ ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
          α b m * (45 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (Real.sqrt (2 * (N : ℝ)) / Real.sqrt (m : ℝ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        by_cases hLU : L1 b < U1 b
        · rw [if_pos hLU]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          rw [abs_mul, abs_of_nonneg ((hblk b hb).2.2.2.2.2.2.1 m).1]
          exact mul_le_mul_of_nonneg_left (hper_bm b hb hLU m hm) ((hblk b hb).2.2.2.2.2.2.1 m).1
        · rw [if_neg hLU, abs_zero]
          exact Finset.sum_nonneg fun m _ => mul_nonneg ((hblk b hb).2.2.2.2.2.2.1 m).1 (by have := inps.grh_C_pos; positivity)
    _ = (45 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * Real.sqrt (2 * (N : ℝ))) *
          (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / Real.sqrt (m : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (45 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * Real.sqrt (2 * (N : ℝ))) *
          ((Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (N : ℝ)) ^ (335 / 1000 : ℝ)) := by
        have := inps.grh_C_pos; gcongr
    _ = 45 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (835 / 1000 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc _ = 45 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 *
              ((2 * (N : ℝ)) ^ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (335 / 1000 : ℝ)) := by ring
          _ = _ := by rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
    _ ≤ 60 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (84 / 100 : ℝ) := by
        have hrp : (2 * (N : ℝ)) ^ (835 / 1000 : ℝ) ≤ (2 * (N : ℝ)) ^ (84 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        have := inps.grh_C_pos; gcongr; norm_num

set_option maxHeartbeats 1200000 in
private lemma stage2E_block_E_diff
    (N c k : ℕ) (ι : Type) [DecidableEq ι] (I : Finset ι)
    (A_lo A_hi P3_lo : ι → ℕ) (α : ι → ℕ → ℝ) (w_sm w_rem : ℕ → ℝ)
    (hN1000 : 1000 ≤ N) (hNcut_le : N_cut N ≤ 2 * N) (hk_le : k ≤ 2 * N) (hz16 : 16 ≤ z_chen N)
    (hblk : ∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧
      (A_hi b : ℝ) ≤ (1 + (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)) * (A_lo b : ℝ) ∧
      (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
      z_chen N - 1 ≤ P3_lo b ∧
      (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
      (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q))
    (hw_eq : ∀ p ∈ hiI N,
      w_sm p = (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
        if P3_lo b < (p + 2) / (sOf c * m) then
          α b m / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
        else 0) + w_rem p)
    (hsum_inv : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ)) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4)
    (hsum_tot : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m) ≤ (2 * (N : ℝ)) ^ (67 / 100 : ℝ)) :
    let η : ℝ := (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)
    let Y_lo := (N_cut N + 2) / sOf c
    let Y_hi := (k + 2) / sOf c
    let L1 : ι → ℕ := fun b => max (P3_lo b) (Y_lo / A_lo b)
    let U1 : ι → ℕ := fun b => Y_hi / A_hi b
    let M_pbox : ℝ := ∑ b ∈ I, if L1 b < U1 b then
      ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m *
        ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
          (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))) else 0
    |(∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p)) - M_pbox| ≤
      (10 * η * (2 * (N : ℝ)) + 20) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 + 24 * (2 * (N : ℝ)) ^ (67 / 100 : ℝ) := by
  intro η Y_lo Y_hi L1 U1 M_pbox
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hsOf_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hsOf_pos : 0 < sOf c := by rcases hsOf_cases with h | h <;> omega
  have hw_swap : ∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p) =
      ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m *
        ∑ p ∈ (Finset.Ioc (N_cut N) k).filter (fun p => P3_lo b < (p + 2) / (sOf c * m)),
          (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))) := by
    have h1 : ∀ p ∈ Finset.Ioc (N_cut N) k,
        w_sm p - w_rem p = ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
          if P3_lo b < (p + 2) / (sOf c * m) then
            α b m * ((1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))))
          else 0 := fun p hp => by
      have hp_hi : p ∈ hiI N := Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp).1, (Finset.mem_Ioc.mp hp).2.trans hk_le⟩
      rw [hw_eq p hp_hi, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hw_swap]
  dsimp only [M_pbox]
  rw [← Finset.sum_sub_distrib]
  have hper_bm_E : ∀ b ∈ I, ∀ m ∈ Finset.Ioc (A_lo b) (A_hi b),
      |(∑ p ∈ (Finset.Ioc (N_cut N) k).filter (fun p => P3_lo b < (p + 2) / (sOf c * m)),
          (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))) -
       (if L1 b < U1 b then
          ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
            (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
        else 0)| ≤
      (10 * η * (2 * (N : ℝ)) + 20) / (m : ℝ) + 24 := by
    intro b hb m hm
    have hbi := hblk b hb
    have hm1 := Finset.mem_Ioc.mp hm
    have hm_pos : 0 < m := by omega
    let S_act := (Finset.Ioc (N_cut N) k).filter (fun p => P3_lo b < (p + 2) / (sOf c * m))
    let S_box := if L1 b < U1 b then Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3) else ∅
    let g : ℕ → ℝ := fun p => (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
    have hrew_sb : (if L1 b < U1 b then ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3), g p else 0) =
        ∑ p ∈ S_box, g p := by dsimp [S_box]; split_ifs <;> simp
    change |∑ p ∈ S_act, g p - _| ≤ _
    rw [hrew_sb]
    have hsym : ∑ p ∈ S_act, g p - ∑ p ∈ S_box, g p =
        (∑ p ∈ S_act \ S_box, g p) - (∑ p ∈ S_box \ S_act, g p) := by
      have hs1 : S_act \ (S_act ∩ S_box) = S_act \ S_box := by ext x; simp
      have hs2 : S_box \ (S_box ∩ S_act) = S_box \ S_act := by ext x; simp
      have h1 := Finset.sum_sdiff (s₁ := S_act ∩ S_box) (s₂ := S_act) (f := g) Finset.inter_subset_left
      have h2 := Finset.sum_sdiff (s₁ := S_box ∩ S_act) (s₂ := S_box) (f := g) Finset.inter_subset_left
      rw [hs1] at h1; rw [hs2, Finset.inter_comm] at h2; linarith
    rw [hsym]
    have hL1_geP : P3_lo b ≤ L1 b := le_max_left (P3_lo b) (Y_lo / A_lo b)
    have hL1_geY : Y_lo / A_lo b ≤ L1 b := le_max_right (P3_lo b) (Y_lo / A_lo b)
    have hg_bd : ∀ p, (p ∈ S_act ∨ p ∈ S_box) → |g p| ≤ 1 / (m : ℝ) := by
      intro p hp
      have hge4 : (4 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ) := by
        have hsm_pos : 0 < sOf c * m := Nat.mul_pos hsOf_pos hm_pos
        have hdiv4 : 4 ≤ (p + 2) / (sOf c * m) := by
          rcases hp with ha | hb'
          · have := (Finset.mem_filter.mp ha).2; have := hbi.2.2.2.2.2.1; omega
          · dsimp [S_box] at hb'
            by_cases hLU : L1 b < U1 b
            · rw [if_pos hLU, Finset.mem_Ioc] at hb'
              have hL3 : 3 ≤ L1 b := by have := hbi.2.2.2.2.2.1; omega
              have h3 : 3 ≤ sOf c * m * (L1 b + 1) := by
                calc 3 ≤ 1 * 4 := by norm_num
                  _ ≤ (sOf c * m) * (L1 b + 1) := Nat.mul_le_mul hsm_pos (by omega)
              have hge : sOf c * m * (L1 b + 1) ≤ p + 2 := by omega
              have hdiv : L1 b + 1 ≤ (p + 2) / (sOf c * m) :=
                (Nat.le_div_iff_mul_le hsm_pos).mpr (by rw [mul_comm]; exact hge)
              have := hbi.2.2.2.2.2.1; omega
            · rw [if_neg hLU] at hb'; exact absurd hb' (Finset.notMem_empty _)
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast (Nat.mul_le_mul_right (sOf c * m) hdiv4).trans
          (by rw [mul_comm]; exact Nat.mul_div_le (p + 2) (sOf c * m))
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)) := by
        have he : Real.exp 1 ≤ ((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
        exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
      dsimp [g]
      rw [abs_of_pos (div_pos one_pos (mul_pos (by positivity) (by linarith)))]
      exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hlog_ge1)
    have hs3 : (sOf c : ℝ) ≤ 3 := by rcases hsOf_cases with h | h <;> rw [h] <;> norm_num
    have h1η_pos : 0 < 1 + η := by linarith
    have hYlo_le : (sOf c : ℝ) * (Y_lo : ℝ) ≤ (N_cut N : ℝ) + 2 := by exact_mod_cast Nat.mul_div_le (N_cut N + 2) (sOf c)
    have hYlo_ge : (N_cut N : ℝ) - 1 ≤ (sOf c : ℝ) * (Y_lo : ℝ) := by
      have := Nat.lt_mul_div_succ (N_cut N + 2) hsOf_pos; rw [Nat.mul_succ] at this
      have hr : (N_cut N : ℝ) + 2 ≤ (sOf c : ℝ) * (Y_lo : ℝ) + (sOf c : ℝ) := by exact_mod_cast this.le
      linarith
    have hYhi_le : (sOf c : ℝ) * (Y_hi : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast Nat.mul_div_le (k + 2) (sOf c)
    have hYhi_ge : (k : ℝ) - 1 ≤ (sOf c : ℝ) * (Y_hi : ℝ) := by
      have := Nat.lt_mul_div_succ (k + 2) hsOf_pos; rw [Nat.mul_succ] at this
      have hr : (k : ℝ) + 2 ≤ (sOf c : ℝ) * (Y_hi : ℝ) + (sOf c : ℝ) := by exact_mod_cast this.le
      linarith
    have hA_lo_pos : (0 : ℝ) < (A_lo b : ℝ) := by exact_mod_cast hbi.1
    have hcard_act_sub : ((S_act \ S_box).card : ℝ) ≤ 10 * η * (2 * (N : ℝ)) + 12 + 12 * (m : ℝ) := by
      let U_low := Nat.floor ((N_cut N : ℝ) + 2 * η * (2 * (N : ℝ)) + 3 * (m : ℝ) + 4)
      let L_high := Nat.floor ((k : ℝ) - 2 * η * (2 * (N : ℝ)) - 4)
      have hsub : S_act \ S_box ⊆ Finset.Ioc (N_cut N) U_low ∪ Finset.Ioc L_high k := by
        intro p hp
        have h1 := Finset.mem_sdiff.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_Ioc.mp h2.1
        rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
        have hsm_pos : 0 < sOf c * m := Nat.mul_pos hsOf_pos hm_pos
        by_cases hleL : (p + 2) / (sOf c * m) ≤ L1 b
        · left; refine ⟨h3.1, Nat.le_floor ?_⟩
          have hle_div : (p + 2) / (sOf c * m) ≤ Y_lo / A_lo b := by
            dsimp [L1] at hleL; rcases max_cases (P3_lo b) (Y_lo / A_lo b) with _ | _ <;> omega
          have hp2_lt : p + 2 < sOf c * m * ((p + 2) / (sOf c * m) + 1) := Nat.lt_mul_div_succ (p + 2) hsm_pos
          have hp2_r : (p : ℝ) + 2 ≤ (sOf c : ℝ) * (m : ℝ) * (((Y_lo / A_lo b : ℕ) : ℝ) + 1) := by
            have hnat : p + 2 ≤ sOf c * m * (Y_lo / A_lo b + 1) := hp2_lt.le.trans (Nat.mul_le_mul_left _ (by omega))
            exact_mod_cast hnat
          have hdiv_r : ((Y_lo / A_lo b : ℕ) : ℝ) ≤ (Y_lo : ℝ) / (A_lo b : ℝ) := Nat.cast_div_le
          have hm_le_A : (m : ℝ) ≤ (1 + η) * (A_lo b : ℝ) := (by exact_mod_cast hm1.2 : (m : ℝ) ≤ (A_hi b : ℝ)).trans hbi.2.2.1
          have hprod_le : (sOf c : ℝ) * (m : ℝ) * ((Y_lo : ℝ) / (A_lo b : ℝ)) ≤ (1 + η) * ((N_cut N : ℝ) + 2) := by
            calc (sOf c : ℝ) * (m : ℝ) * ((Y_lo : ℝ) / (A_lo b : ℝ))
                ≤ (sOf c : ℝ) * ((1 + η) * (A_lo b : ℝ)) * ((Y_lo : ℝ) / (A_lo b : ℝ)) := by gcongr
              _ = (1 + η) * ((sOf c : ℝ) * (Y_lo : ℝ)) := by field_simp [hA_lo_pos.ne']
              _ ≤ (1 + η) * ((N_cut N : ℝ) + 2) := by gcongr
          have hNcut_le_r : (N_cut N : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hNcut_le
          have h2le2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * N)
          nlinarith [hprod_le, hp2_r, hdiv_r, hs3, h2le2N, show (0 : ℝ) ≤ (sOf c : ℝ) * (m : ℝ) by positivity]
        · right; refine ⟨?_, h3.2⟩
          have hgtU : U1 b < (p + 2) / (sOf c * m) := by
            by_contra hleU; push Not at hleU
            have hLU : L1 b < U1 b := by omega
            have hin : p ∈ S_box := by
              dsimp [S_box]; rw [if_pos hLU, Finset.mem_Ioc]
              have hdiv1 : sOf c * m * (L1 b + 1) ≤ p + 2 := by
                have := (Nat.le_div_iff_mul_le hsm_pos).mp (by omega : L1 b + 1 ≤ (p + 2) / (sOf c * m))
                rwa [mul_comm] at this
              have hdiv2 : p + 2 < sOf c * m * (U1 b + 1) :=
                (Nat.lt_mul_div_succ (p + 2) hsm_pos).trans_le (Nat.mul_le_mul_left _ (by omega))
              have hL3 : 3 ≤ L1 b := by have := hbi.2.2.2.2.2.1; omega
              have h3_lo : 3 ≤ sOf c * m * (L1 b + 1) := by
                calc 3 ≤ 1 * 4 := by norm_num
                  _ ≤ (sOf c * m) * (L1 b + 1) := Nat.mul_le_mul hsm_pos (by omega)
              have h3_hi : 3 ≤ sOf c * m * (U1 b + 1) := h3_lo.trans (Nat.mul_le_mul_left _ (by omega))
              omega
            exact h1.2 hin
          have hp2_ge : sOf c * m * (U1 b + 1) ≤ p + 2 := by
            have := (Nat.le_div_iff_mul_le hsm_pos).mp (by omega : U1 b + 1 ≤ (p + 2) / (sOf c * m))
            rwa [mul_comm] at this
          have hU1_gt : Y_hi < A_hi b * (U1 b + 1) := Nat.lt_mul_div_succ Y_hi (by omega)
          have hm_ge : (A_lo b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1.1.le
          have hp2_r : (Y_hi : ℝ) * (sOf c : ℝ) / (1 + η) ≤ (p : ℝ) + 2 := by
            rw [div_le_iff₀ h1η_pos]
            have h1r : (Y_hi : ℝ) ≤ (A_hi b : ℝ) * ((U1 b + 1 : ℕ) : ℝ) := by exact_mod_cast hU1_gt.le
            have h2r : (sOf c : ℝ) * (m : ℝ) * ((U1 b + 1 : ℕ) : ℝ) ≤ (p : ℝ) + 2 := by exact_mod_cast hp2_ge
            calc (Y_hi : ℝ) * (sOf c : ℝ) ≤ ((A_hi b : ℝ) * ((U1 b + 1 : ℕ) : ℝ)) * (sOf c : ℝ) := by gcongr
              _ ≤ (((1 + η) * (A_lo b : ℝ)) * ((U1 b + 1 : ℕ) : ℝ)) * (sOf c : ℝ) := by gcongr; exact hbi.2.2.1
              _ = ((sOf c : ℝ) * (A_lo b : ℝ) * ((U1 b + 1 : ℕ) : ℝ)) * (1 + η) := by ring
              _ ≤ ((sOf c : ℝ) * (m : ℝ) * ((U1 b + 1 : ℕ) : ℝ)) * (1 + η) := by gcongr
              _ ≤ ((p : ℝ) + 2) * (1 + η) := by gcongr
          have hk_r : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk_le
          have hlow_lt : (k : ℝ) - 2 * η * (2 * (N : ℝ)) - 4 < (p : ℝ) := by
            have hdiv_ge : (k : ℝ) - 1 - η * (k : ℝ) ≤ (Y_hi : ℝ) * (sOf c : ℝ) / (1 + η) := by
              rw [le_div_iff₀ h1η_pos]
              nlinarith [hYhi_ge, hη_pos, show (0 : ℝ) ≤ η ^ 2 * (k : ℝ) by positivity]
            nlinarith
          by_cases hneg : (k : ℝ) - 2 * η * (2 * (N : ℝ)) - 4 < 0
          · have hL0 : L_high = 0 := Nat.floor_eq_zero.mpr (by linarith)
            rw [hL0]; omega
          · push Not at hneg
            have hfl_le : (L_high : ℝ) ≤ (k : ℝ) - 2 * η * (2 * (N : ℝ)) - 4 := Nat.floor_le hneg
            exact_mod_cast (lt_of_le_of_lt hfl_le hlow_lt)
      have hc1 : ((Finset.Ioc (N_cut N) U_low).card : ℝ) ≤ 2 * η * (2 * (N : ℝ)) + 3 * (m : ℝ) + 5 := by
        rw [Nat.card_Ioc]
        have hfl : (U_low : ℝ) ≤ (N_cut N : ℝ) + 2 * η * (2 * (N : ℝ)) + 3 * (m : ℝ) + 4 := Nat.floor_le (by positivity)
        by_cases hle : N_cut N ≤ U_low
        · rw [Nat.cast_sub hle]; linarith
        · have : U_low - N_cut N = 0 := by omega
          rw [this, Nat.cast_zero]; positivity
      have hc2 : ((Finset.Ioc L_high k).card : ℝ) ≤ 2 * η * (2 * (N : ℝ)) + 6 := by
        rw [Nat.card_Ioc]
        by_cases hneg : (k : ℝ) - 2 * η * (2 * (N : ℝ)) - 4 < 0
        · have hk_small : (k : ℝ) ≤ 2 * η * (2 * (N : ℝ)) + 4 := by linarith
          have hle : ((k - L_high : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k L_high
          linarith
        · push Not at hneg
          have hfl : (k : ℝ) - 2 * η * (2 * (N : ℝ)) - 5 ≤ (L_high : ℝ) := by
            linarith [Nat.lt_floor_add_one ((k : ℝ) - 2 * η * (2 * (N : ℝ)) - 4)]
          by_cases hle : L_high ≤ k
          · rw [Nat.cast_sub hle]; linarith
          · have : k - L_high = 0 := by omega
            rw [this, Nat.cast_zero]; positivity
      calc ((S_act \ S_box).card : ℝ) ≤ ((Finset.Ioc (N_cut N) U_low ∪ Finset.Ioc L_high k).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((Finset.Ioc (N_cut N) U_low).card : ℝ) + ((Finset.Ioc L_high k).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
        _ ≤ (2 * η * (2 * (N : ℝ)) + 3 * (m : ℝ) + 5) + (2 * η * (2 * (N : ℝ)) + 6) := add_le_add hc1 hc2
        _ ≤ 10 * η * (2 * (N : ℝ)) + 12 + 12 * (m : ℝ) := by
            linarith [show (0 : ℝ) ≤ η * (2 * (N : ℝ)) by positivity, show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hcard_box_sub : ((S_box \ S_act).card : ℝ) ≤ 8 + 12 * (m : ℝ) := by
      by_cases hLU : L1 b < U1 b
      · have hsub : S_box \ S_act ⊆ Finset.Ioc (N_cut N - 4) (N_cut N) ∪ Finset.Ioc k (k + 3 * m + 4) := by
          intro p hp
          have h1 := Finset.mem_sdiff.mp hp
          dsimp [S_box] at h1; rw [if_pos hLU, Finset.mem_Ioc] at h1
          have hsm_pos : 0 < sOf c * m := Nat.mul_pos hsOf_pos hm_pos
          have hL3 : 3 ≤ L1 b := by have := hbi.2.2.2.2.2.1; omega
          have h3_lo : 3 ≤ sOf c * m * (L1 b + 1) := by
            calc 3 ≤ 1 * 4 := by norm_num
              _ ≤ (sOf c * m) * (L1 b + 1) := Nat.mul_le_mul hsm_pos (by omega)
          have h3_hi : 3 ≤ sOf c * m * (U1 b + 1) := h3_lo.trans (Nat.mul_le_mul_left _ (by omega))
          have hp_ge_L : sOf c * m * (L1 b + 1) ≤ p + 2 := by omega
          have hp_le_U : p + 2 < sOf c * m * (U1 b + 1) := by omega
          have hp3_gt : P3_lo b < (p + 2) / (sOf c * m) := by
            have hdiv : L1 b + 1 ≤ (p + 2) / (sOf c * m) :=
              (Nat.le_div_iff_mul_le hsm_pos).mpr (by rw [mul_comm]; exact hp_ge_L)
            omega
          have hnot_I : ¬ (N_cut N < p ∧ p ≤ k) := fun hI =>
            h1.2 (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hI, hp3_gt⟩)
          rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ioc]
          have hp_lo_Ncut : N_cut N - 4 < p := by
            have hY_lt : Y_lo < A_lo b * (L1 b + 1) :=
              (Nat.lt_mul_div_succ Y_lo hbi.1).trans_le (Nat.mul_le_mul_left _ (by omega))
            have hle_m : sOf c * (A_lo b * (L1 b + 1)) ≤ sOf c * m * (L1 b + 1) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul_left (sOf c) (Nat.mul_le_mul_right _ hm1.1.le)
            have h1' : sOf c * Y_lo < p + 2 :=
              (Nat.mul_lt_mul_of_pos_left hY_lt hsOf_pos).trans_le (hle_m.trans hp_ge_L)
            have h2' : N_cut N + 2 < sOf c * Y_lo + sOf c := by
              have := Nat.lt_mul_div_succ (N_cut N + 2) hsOf_pos; rwa [Nat.mul_succ] at this
            have hs3_n : sOf c ≤ 3 := by rcases hsOf_cases with h | h <;> omega
            omega
          have hp_hi_k : p ≤ k + 3 * m + 4 := by
            have h1' : sOf c * m * U1 b ≤ sOf c * Y_hi := by
              have := Nat.mul_le_mul_right (U1 b) hm1.2
              calc sOf c * m * U1 b = sOf c * (m * U1 b) := by ring
                _ ≤ sOf c * (A_hi b * U1 b) := Nat.mul_le_mul_left _ this
                _ ≤ sOf c * Y_hi := Nat.mul_le_mul_left _ (Nat.mul_div_le Y_hi (A_hi b))
            have h2' : sOf c * Y_hi ≤ k + 2 := Nat.mul_div_le (k + 2) (sOf c)
            have hs3_n : sOf c ≤ 3 := by rcases hsOf_cases with h | h <;> omega
            have hmul : sOf c * m * (U1 b + 1) = sOf c * m * U1 b + sOf c * m := Nat.mul_succ _ _
            nlinarith
          by_cases hle : p ≤ N_cut N
          · exact Or.inl ⟨hp_lo_Ncut, hle⟩
          · exact Or.inr ⟨by omega, hp_hi_k⟩
        calc ((S_box \ S_act).card : ℝ) ≤ ((Finset.Ioc (N_cut N - 4) (N_cut N) ∪ Finset.Ioc k (k + 3 * m + 4)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ ((Finset.Ioc (N_cut N - 4) (N_cut N)).card : ℝ) + ((Finset.Ioc k (k + 3 * m + 4)).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
          _ ≤ 4 + (3 * (m : ℝ) + 4) := by
              rw [Nat.card_Ioc, Nat.card_Ioc]
              have h1 : (N_cut N - (N_cut N - 4) : ℕ) ≤ 4 := by omega
              have h2 : (k + 3 * m + 4 - k : ℕ) = 3 * m + 4 := by omega
              have h1r : ((N_cut N - (N_cut N - 4) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h1
              have h2r : ((k + 3 * m + 4 - k : ℕ) : ℝ) = 3 * (m : ℝ) + 4 := by rw [h2]; push_cast; ring
              linarith
          _ ≤ 8 + 12 * (m : ℝ) := by linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
      · have : S_box = ∅ := by dsimp [S_box]; rw [if_neg hLU]
        rw [this, Finset.empty_sdiff, Finset.card_empty, Nat.cast_zero]; positivity
    calc |∑ p ∈ S_act \ S_box, g p - ∑ p ∈ S_box \ S_act, g p|
        ≤ |∑ p ∈ S_act \ S_box, g p| + |∑ p ∈ S_box \ S_act, g p| := abs_sub _ _
      _ ≤ ((S_act \ S_box).card : ℝ) * (1 / (m : ℝ)) + ((S_box \ S_act).card : ℝ) * (1 / (m : ℝ)) := by
          refine add_le_add ?_ ?_
          · calc _ ≤ ∑ p ∈ S_act \ S_box, (1 / (m : ℝ)) :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => hg_bd p (Or.inl (Finset.mem_sdiff.mp hp).1))
              _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
          · calc _ ≤ ∑ p ∈ S_box \ S_act, (1 / (m : ℝ)) :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => hg_bd p (Or.inr (Finset.mem_sdiff.mp hp).1))
              _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (((S_act \ S_box).card : ℝ) + ((S_box \ S_act).card : ℝ)) / (m : ℝ) := by ring
      _ ≤ ((10 * η * (2 * (N : ℝ)) + 12 + 12 * (m : ℝ)) + (8 + 12 * (m : ℝ))) / (m : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add hcard_act_sub hcard_box_sub) (by positivity)
      _ = (10 * η * (2 * (N : ℝ)) + 20) / (m : ℝ) + 24 := by
          have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
          field_simp [hm_ne]; ring
  calc _ ≤ ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
          α b m * ((10 * η * (2 * (N : ℝ)) + 20) / (m : ℝ) + 24) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        have hrew_b : (∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m *
              ∑ p ∈ (Finset.Ioc (N_cut N) k).filter (fun p => P3_lo b < (p + 2) / (sOf c * m)),
                (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))) -
            (if L1 b < U1 b then ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m *
              ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
                (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))) else 0) =
            ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m *
              ((∑ p ∈ (Finset.Ioc (N_cut N) k).filter (fun p => P3_lo b < (p + 2) / (sOf c * m)),
                  (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))) -
               (if L1 b < U1 b then
                  ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
                    (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
                else 0)) := by
          by_cases hLU : L1 b < U1 b
          · rw [if_pos hLU, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => by rw [if_pos hLU]; ring
          · rw [if_neg hLU, sub_zero]
            refine Finset.sum_congr rfl fun m _ => by rw [if_neg hLU]; ring
        rw [hrew_b]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
        rw [abs_mul, abs_of_nonneg ((hblk b hb).2.2.2.2.2.2.1 m).1]
        exact mul_le_mul_of_nonneg_left (hper_bm_E b hb m hm) ((hblk b hb).2.2.2.2.2.2.1 m).1
    _ = (10 * η * (2 * (N : ℝ)) + 20) * (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ)) +
        24 * (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m) := by
        have h1 : ∀ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
            α b m * ((10 * η * (2 * (N : ℝ)) + 20) / (m : ℝ) + 24) =
            (10 * η * (2 * (N : ℝ)) + 20) * (∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ)) +
            24 * (∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m) := fun b _ => by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (10 * η * (2 * (N : ℝ)) + 20) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 + 24 * (2 * (N : ℝ)) ^ (67 / 100 : ℝ) := by
        gcongr

private lemma sum_rearrange_4 {α β γ δ : Type*}
    (S₁ : Finset α) (S₂ : Finset β) (S₃ : Finset γ) (S₄ : Finset δ)
    (f₁ : α → ℂ) (f₂ : β → ℂ) (f₃ : γ → ℂ) (g₄ f₄ : δ → ℂ) (K : α → β → γ → ℂ) :
    (∑ s ∈ S₁, f₁ s * ∑ d ∈ S₂, f₂ d * ∑ r ∈ S₃, f₃ r * (K s d r * ∑ p ∈ S₄, g₄ p * f₄ p)) =
    ∑ r ∈ S₃, f₃ r * ∑ p ∈ S₄, (∑ s ∈ S₁, f₁ s * ∑ d ∈ S₂, f₂ d * (K s d r * g₄ p)) * f₄ p := by
  have h1 : ∀ s ∈ S₁,
      f₁ s * ∑ d ∈ S₂, f₂ d * ∑ r ∈ S₃, f₃ r * (K s d r * ∑ p ∈ S₄, g₄ p * f₄ p) =
      ∑ r ∈ S₃, f₃ r * (f₁ s * ∑ d ∈ S₂, f₂ d * (K s d r * ∑ p ∈ S₄, g₄ p * f₄ p)) := fun s _ => by
    rw [Finset.mul_sum]; conv_lhs => arg 2; ext d; rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum]; congr 1
  have h2 : ∀ s ∈ S₁,
      f₁ s * ∑ d ∈ S₂, f₂ d * (K s d r * ∑ p ∈ S₄, g₄ p * f₄ p) =
      ∑ p ∈ S₄, (f₁ s * ∑ d ∈ S₂, f₂ d * (K s d r * g₄ p)) * f₄ p := fun s _ => by
    have h3 : ∀ d ∈ S₂,
        f₂ d * (K s d r * ∑ p ∈ S₄, g₄ p * f₄ p) =
        ∑ p ∈ S₄, (f₂ d * (K s d r * g₄ p)) * f₄ p := fun d _ => by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [Finset.sum_congr rfl h3, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm

private lemma ite_mul_zero_c {P : Prop} [Decidable P] (a b : ℂ) :
    (if P then a * b else 0) = (if P then a else 0) * b := by
  split_ifs <;> simp

private lemma sum_diff_rew_abstract {α β : Type*}
    (P_set : Finset ℕ) (S_set : Finset α) (D_set : Finset β)
    (c q₀ : ℕ) (a : ℤ) (θ : ℝ) (hq0_pos : 1 ≤ q₀)
    (A : ℕ → ℂ) (f₁ : α → ℂ) (f₂ : β → ℂ) (g₄ : ℕ → ℂ) (K : α → β → ℕ → ℂ) :
    let β_off := θ - (a : ℝ) / (q₀ : ℝ)
    ((∑ p ∈ P_set, if p ≡ c [MOD 18] then A p * Ex (θ * (p : ℝ)) else 0) -
      (∑ s ∈ S_set, f₁ s * ∑ d ∈ D_set, f₂ d *
        ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          (K s d r₀ * ∑ p ∈ P_set, g₄ p * Ex (β_off * (p : ℝ))))) =
    ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
      ∑ p ∈ P_set,
        ((if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then A p else 0) -
          (∑ s ∈ S_set, f₁ s * ∑ d ∈ D_set, f₂ d * (K s d r₀ * g₄ p))) *
          Ex (β_off * (p : ℝ)) := by
  intro β_off
  have hA_rew : (∑ p ∈ P_set, if p ≡ c [MOD 18] then A p * Ex (θ * (p : ℝ)) else 0) =
      ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
        ∑ p ∈ P_set, (if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then A p else 0) * Ex (β_off * (p : ℝ)) := by
    have hinner : ∀ p ∈ P_set,
        (if p ≡ c [MOD 18] then A p * Ex (θ * (p : ℝ)) else 0) =
        ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          ((if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then A p else 0) * Ex (β_off * (p : ℝ))) := fun p _ => by
      have hmem_mod : p % q₀ ∈ Finset.range q₀ := Finset.mem_range.mpr (Nat.mod_lt p hq0_pos)
      rw [Finset.sum_eq_single (p % q₀)]
      · have hmod_self : p ≡ p % q₀ [MOD q₀] := (Nat.mod_modEq p q₀).symm
        by_cases hpc : p ≡ c [MOD 18]
        · rw [if_pos hpc, if_pos ⟨hpc, hmod_self⟩]
          have hEx_split : Ex (θ * (p : ℝ)) = Ex (((a : ℝ) * ((p % q₀ : ℕ) : ℝ)) / (q₀ : ℝ)) * Ex (β_off * (p : ℝ)) := by
            let q_div : ℕ := p / q₀
            have hdiv_mod : (p : ℝ) = (q₀ : ℝ) * (q_div : ℝ) + ((p % q₀ : ℕ) : ℝ) := by
              exact_mod_cast (Nat.div_add_mod p q₀).symm
            have hq0_ne : (q₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : q₀ ≠ 0)
            have harg : θ * (p : ℝ) = ((a * (q_div : ℤ) : ℤ) : ℝ) + (((a : ℝ) * ((p % q₀ : ℕ) : ℝ)) / (q₀ : ℝ) + β_off * (p : ℝ)) := by
              dsimp [β_off]; rw [Int.cast_mul, Int.cast_natCast, hdiv_mod]; field_simp [hq0_ne]; ring
            rw [harg, Ex_add, Ex_int, one_mul, Ex_add]
          rw [hEx_split]; ring
        · rw [if_neg hpc, if_neg (fun h => hpc h.1)]; simp
      · intro r₀ hr₀ hne
        have hnot : ¬ (p ≡ r₀ [MOD q₀]) := fun h => hne (by
          change p % q₀ = r₀ % q₀ at h; rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr₀)] at h; exact h.symm)
        simp [hnot]
      · intro h; exact absurd hmem_mod h
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₀ _ => (Finset.mul_sum _ _ _).symm
  have hB_rew := sum_rearrange_4 S_set D_set (Finset.range q₀) P_set f₁ f₂
    (fun r₀ => Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ))) g₄ (fun p => Ex (β_off * (p : ℝ))) K
  rw [hA_rew, hB_rew, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r₀ _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun p _ => (sub_mul _ _ _).symm

private lemma stage2E_block_diff_rew
    (N c q₀ : ℕ) (a : ℤ) (θ : ℝ) (T_core w_sm : ℕ → ℝ) (hq0_pos : 1 ≤ q₀) :
    let β := θ - (a : ℝ) / (q₀ : ℝ)
    ((∑ p ∈ hiI N, if p ≡ c [MOD 18] then
        ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
      (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
             ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, (w_sm p : ℂ) * Ex (β * (p : ℝ))
           else 0))) =
    ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
      ∑ p ∈ hiI N,
        ((if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) -
          (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
            (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
             if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
                 Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
               ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * (w_sm p : ℂ)
             else 0))) * Ex (β * (p : ℝ)) := by
  intro β
  let K : Finset ℕ → ℕ → ℕ → ℂ := fun s d_b r₀ =>
    let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
    if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
        Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
      ((1 / (M₀.totient : ℝ) : ℝ) : ℂ)
    else 0
  have hL : (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
             ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, (w_sm p : ℂ) * Ex (β * (p : ℝ))
           else 0)) =
      ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
          (K s d_b r₀ * ∑ p ∈ hiI N, (w_sm p : ℂ) * Ex (β * (p : ℝ))) :=
    Finset.sum_congr rfl fun s _ => congrArg _ (Finset.sum_congr rfl fun d_b _ =>
      congrArg _ (Finset.sum_congr rfl fun r₀ _ => congrArg _ (ite_mul_zero_c _ _)))
  have hR : (∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
        ∑ p ∈ hiI N,
          ((if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) -
            (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
              (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
               if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
                   Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
                 ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * (w_sm p : ℂ)
               else 0))) * Ex (β * (p : ℝ))) =
      ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
        ∑ p ∈ hiI N,
          ((if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) -
            (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
              (K s d_b r₀ * (w_sm p : ℂ)))) * Ex (β * (p : ℝ)) :=
    Finset.sum_congr rfl fun r₀ _ => congrArg _ (Finset.sum_congr rfl fun p _ =>
      congrArg (· * _) (congrArg (_ - ·) (Finset.sum_congr rfl fun s _ => congrArg _ (Finset.sum_congr rfl fun d_b _ =>
        congrArg _ (ite_mul_zero_c _ _)))))
  rw [hL, hR]
  exact sum_diff_rew_abstract (hiI N) (R_M3_adm_set N) (B_set N) c q₀ a θ hq0_pos
    (fun p => ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ))
    (fun s => (R_M3_sign s : ℂ)) (fun d_b => (w_U N d_b : ℂ)) (fun p => (w_sm p : ℂ)) K

set_option maxHeartbeats 1200000 in
private lemma stage2E_block_part_r0 (inps : ChenGrhInputs.{0, 0})
    (N c q₀ r₀ k : ℕ) (ι : Type) [DecidableEq ι] (I : Finset ι)
    (A_lo A_hi P3_lo : ι → ℕ) (α : ι → ℕ → ℝ) (T_core w_sm T_rem w_rem : ℕ → ℝ)
    (C_div C_t : ℝ)
    (hc : c ∈ R18) (hq0_pos : 1 ≤ q₀) (hq0_le : q₀ ≤ ChenBridge.Q_arc N) (hr0_lt : r₀ < q₀)
    (hN1000 : 1000 ≤ N) (hNcut3 : 3 ≤ N_cut N) (hNcut_le : N_cut N ≤ 2 * N)
    (hk : k ∈ hiI N) (hD1 : 1 < D_M3' N) (hz16 : 16 ≤ z_chen N)
    (hQ_lt_z : ChenBridge.Q_arc N < z_chen N)
    (hCdiv_pos : 0 < C_div) (hCt_pos : 0 < C_t)
    (hdiv_bd : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ (1 / 40000 : ℝ))
    (hlog8 : 1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 ≤
      (2 * (N : ℝ)) ^ (1 / 40000 : ℝ))
    (h17 : 100 ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))
    (hgap : 1000 ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ))
    (hBU_eq : ∀ p : ℕ, 0 < p → B_U N p = ∑ d_b ∈ B_set N, if d_b ∣ p then w_U N d_b else 0)
    (hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b)
    (hBR_pt : ∀ p ∈ hiI N, |B_U N p * R_M3_sum N p| ≤ C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ))
    (hsum_inv_M0 : ∑ s ∈ R_M3_adm_set N, ∑ d_b ∈ B_set N,
      (1 : ℝ) / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ) ≤
      (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2)
    (hI_card : (I.card : ℝ) ≤ (2 * (N : ℝ)) ^ (43 / 10000 : ℝ))
    (hblk : ∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧
      (A_hi b : ℝ) ≤ (1 + (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)) * (A_lo b : ℝ) ∧
      (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
      z_chen N - 1 ≤ P3_lo b ∧
      (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
      (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q))
    (hT_eq : ∀ p ∈ hiI N, p ≡ c [MOD 18] →
      T_core p = (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
        if ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ m * p₃ = (p + 2) / sOf c then α b m else 0) + T_rem p)
    (hw_eq : ∀ p ∈ hiI N,
      w_sm p = (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
        if P3_lo b < (p + 2) / (sOf c * m) then
          α b m / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
        else 0) + w_rem p)
    (hsum_inv : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ)) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4)
    (hsum_tot : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m) ≤ (2 * (N : ℝ)) ^ (67 / 100 : ℝ))
    (hdiv_sum : ∀ y, 1 ≤ y → y ≤ 2 * N + 2 → ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
      (if m ∣ y then α b m else 0) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (y.divisors.card : ℝ))
    (hTrem : (∑ p ∈ hiI N, |T_rem p|) ≤ (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ))
    (hwrem : (∑ p ∈ hiI N, |w_rem p|) ≤ (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ))
    (hbox : ∀ c ∈ R18, ∀ (q₀ r₀ : ℕ), 1 ≤ q₀ → q₀ ≤ ChenBridge.Q_arc N → r₀ < q₀ →
      ∀ (M L₁ U₁ : ℕ) (α_seq : ℕ → ℝ),
        1 ≤ M → 3 ≤ L₁ → L₁ < U₁ → M * U₁ ≤ 2 * N + 2 →
        (M : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) →
        (U₁ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (9 / 10 : ℝ) →
        z_chen N - 1 ≤ L₁ →
        (∀ m, |α_seq m| ≤ 2) →
        (∀ m, α_seq m ≠ 0 → 1 ≤ m ∧ m ≤ M ∧ ∀ p, p ∣ m → Nat.Prime p → z_chen N ≤ p) →
        ‖∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           let M' := M₀ / sOf c
           ∑ u ∈ (Finset.range M₀).filter (fun u =>
               u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) M'),
             (((∑ y ∈ Finset.Icc 1 (M * U₁),
                 if y ≡ (u + 2) / sOf c [MOD M'] then
                   Taske724d7d203de1af512de02c5_convSeq α_seq
                     (Taske724d7d203de1af512de02c5_primeInd (L₁ + 1) U₁) M U₁ y
                 else 0) -
               ((sOf c : ℝ) / (M₀.totient : ℝ)) *
                 (∑ m ∈ Finset.Icc 1 M, α_seq m) *
                 (∑ p₃ ∈ (Finset.Ioc L₁ U₁).filter Nat.Prime, (1 : ℝ)) : ℝ) : ℂ))‖ ≤
          (2 * (N : ℝ)) ^ (9936 / 10000 : ℝ)) :
    ‖∑ p ∈ Finset.Ioc (N_cut N) k,
      ((if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) -
        (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
             ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * (w_sm p : ℂ)
           else 0)))‖ ≤ (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  let η : ℝ := (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)
  have hsOf_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hsOf_pos : 0 < sOf c := by rcases hsOf_cases with h | h <;> omega
  have hk_le : k ≤ 2 * N := (Finset.mem_Ioc.mp hk).2
  let Y_lo := (N_cut N + 2) / sOf c
  let Y_hi := (k + 2) / sOf c
  let L1 : ι → ℕ := fun b => max (P3_lo b) (Y_lo / A_lo b)
  let U1 : ι → ℕ := fun b => Y_hi / A_hi b
  let T_int : ℕ → ℝ := fun p =>
    ∑ b ∈ I, if L1 b < U1 b then
      Taske724d7d203de1af512de02c5_convSeq (α b)
        (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b) ((p + 2) / sOf c)
    else 0
  let T_bdry : ℕ → ℝ := fun p =>
    ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
      if ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ ¬ (L1 b < p₃ ∧ p₃ ≤ U1 b) ∧ m * p₃ = (p + 2) / sOf c
      then α b m else 0
  have hT_split : ∀ p ∈ Finset.Ioc (N_cut N) k, p ≡ c [MOD 18] →
      T_core p = T_int p + T_bdry p + T_rem p := fun p hp hpc => by
    have hp_hi : p ∈ hiI N := Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp).1, (Finset.mem_Ioc.mp hp).2.trans hk_le⟩
    rw [hT_eq p hp_hi hpc]; congr 1
    dsimp only [T_int, T_bdry]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbi := hblk b hb
    have hconv_eq : (if L1 b < U1 b then
          Taske724d7d203de1af512de02c5_convSeq (α b)
            (Taske724d7d203de1af512de02c5_primeInd (L1 b + 1) (U1 b)) (A_hi b) (U1 b) ((p + 2) / sOf c)
        else 0) =
        ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
          if ∃ p₃, Nat.Prime p₃ ∧ L1 b < p₃ ∧ p₃ ≤ U1 b ∧ m * p₃ = (p + 2) / sOf c then α b m else 0 := by
      by_cases hLU : L1 b < U1 b
      · rw [if_pos hLU]; dsimp only [Taske724d7d203de1af512de02c5_convSeq]
        have hsub_m : Finset.Ioc (A_lo b) (A_hi b) ⊆ Finset.Icc 1 (A_hi b) := fun m hm =>
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2⟩
        rw [← Finset.sum_subset hsub_m]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
          by_cases hex : ∃ p₃, Nat.Prime p₃ ∧ L1 b < p₃ ∧ p₃ ≤ U1 b ∧ m * p₃ = (p + 2) / sOf c
          · rw [if_pos hex]
            rcases hex with ⟨p₃, hp₃, hlo3, hhi3, heq3⟩
            have hp3_mem : p₃ ∈ Finset.Icc 1 (U1 b) := Finset.mem_Icc.mpr ⟨hp₃.pos, hhi3⟩
            rw [Finset.sum_eq_single p₃]
            · rw [if_pos heq3]; dsimp [Taske724d7d203de1af512de02c5_primeInd]
              rw [if_pos ⟨by omega, hhi3, hp₃⟩, mul_one]
            · intro x _ hne; rw [if_neg]; intro h; exact hne (Nat.eq_of_mul_eq_mul_left hm_pos (h.trans heq3.symm))
            · intro h; exact absurd hp3_mem h
          · rw [if_neg hex]
            refine Finset.sum_eq_zero fun x hx => ?_
            by_cases heq : m * x = (p + 2) / sOf c
            · rw [if_pos heq]; dsimp [Taske724d7d203de1af512de02c5_primeInd]
              rw [if_neg (fun h => hex ⟨x, h.2.2, by omega, h.2.1, heq⟩), mul_zero]
            · rw [if_neg heq]
        · intro m hm hnot
          have hα0 : α b m = 0 := by
            by_contra hne; have := hbi.2.2.2.2.2.2.2 m hne
            exact hnot (Finset.mem_Ioc.mpr ⟨this.1, this.2.1⟩)
          exact Finset.sum_eq_zero fun x _ => by split_ifs <;> simp [hα0]
      · rw [if_neg hLU]; symm
        exact Finset.sum_eq_zero fun m _ => by rw [if_neg]; rintro ⟨p₃, _, h1, h2, _⟩; omega
    rw [hconv_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hP3_le_L1 : P3_lo b ≤ L1 b := le_max_left _ _
    by_cases hex : ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ m * p₃ = (p + 2) / sOf c
    · rcases hex with ⟨p₃, hp₃, hlo3, heq3⟩
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; have := hbi.1; omega
      by_cases hin : L1 b < p₃ ∧ p₃ ≤ U1 b
      · rw [if_pos ⟨p₃, hp₃, hlo3, heq3⟩, if_pos ⟨p₃, hp₃, hin.1, hin.2, heq3⟩, if_neg, add_zero]
        rintro ⟨q₃, _, _, hnot, hqeq⟩
        exact hnot ((Nat.eq_of_mul_eq_mul_left hm_pos (hqeq.trans heq3.symm)) ▸ hin)
      · rw [if_pos ⟨p₃, hp₃, hlo3, heq3⟩, if_neg, if_pos ⟨p₃, hp₃, hlo3, hin, heq3⟩, zero_add]
        rintro ⟨q₃, _, hq1, hq2, hqeq⟩
        exact hin ((Nat.eq_of_mul_eq_mul_left hm_pos (hqeq.trans heq3.symm)) ▸ ⟨hq1, hq2⟩)
    · rw [if_neg hex, if_neg (fun ⟨p₃, hp₃, h1, _, h3⟩ => hex ⟨p₃, hp₃, lt_of_le_of_lt hP3_le_L1 h1, h3⟩),
        if_neg (fun ⟨p₃, hp₃, h1, _, h3⟩ => hex ⟨p₃, hp₃, h1, h3⟩), add_zero]
  have hT_bdry_bnd : ‖∑ p ∈ Finset.Ioc (N_cut N) k,
      if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_bdry p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0‖ ≤
      (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) :=
    stage2E_block_Tbdry_bound inps N c q₀ r₀ k ι I A_lo A_hi P3_lo α C_div C_t
      hN1000 hNcut3 hNcut_le hk_le hCdiv_pos hCt_pos hdiv_bd hlog8 hblk hdiv_sum hBR_pt
  have hTrem_bnd : ‖∑ p ∈ Finset.Ioc (N_cut N) k,
      if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_rem p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0‖ ≤
      (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
    calc _ ≤ ∑ p ∈ Finset.Ioc (N_cut N) k, |T_rem p| * (C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hp_hi : p ∈ hiI N := Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp).1, (Finset.mem_Ioc.mp hp).2.trans hk_le⟩
            exact mul_le_mul_of_nonneg_left (hBR_pt p hp_hi) (abs_nonneg _)
          · rw [norm_zero]; positivity
      _ = (∑ p ∈ Finset.Ioc (N_cut N) k, |T_rem p|) * (C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑ p ∈ hiI N, |T_rem p|) * (C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hk_le) (fun p _ _ => abs_nonneg (T_rem p)))
            (by positivity)
      _ ≤ (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) * (C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ)) := by gcongr
      _ = C_div ^ 2 * ((2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ)) := by ring
      _ ≤ ((1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ)) * (2 * (N : ℝ)) ^ (1 - 195 / 100000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]
          have hexp : (1 - 20 / 10000 : ℝ) + 2 / 40000 = 1 - 195 / 100000 := by norm_num
          rw [hexp]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : C_div ^ 2 ≤ (1 / 8 : ℝ) * (1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) := by
            have hC := inps.grh_C_pos.le
            have hc23 : C_div ^ 2 ≤ (C_div + 1) ^ 3 := by nlinarith [sq_nonneg C_div, hCdiv_pos]
            have hct2 : (1 : ℝ) ≤ (C_t + 1) ^ 2 := by nlinarith
            have hcg : (2 : ℝ) ≤ inps.grh_C + 2 := by linarith
            have hl8 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 8 := one_le_pow₀ hlog1
            nlinarith [mul_le_mul hc23 (mul_le_mul hct2 (mul_le_mul hcg hl8 (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)]
          exact h1.trans (mul_le_mul_of_nonneg_left hlog8 (by norm_num))
      _ = (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 1925 / 1000000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add h2N_pos]; congr 2; norm_num
      _ ≤ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  have hwrem_bnd : ‖∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
      (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
       if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
           Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
         ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) k, (w_rem p : ℂ)
       else 0)‖ ≤ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
    have hwsum : ‖∑ p ∈ Finset.Ioc (N_cut N) k, (w_rem p : ℂ)‖ ≤ (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by
      calc _ ≤ ∑ p ∈ Finset.Ioc (N_cut N) k, |w_rem p| :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [Complex.norm_real, Real.norm_eq_abs])
        _ ≤ ∑ p ∈ hiI N, |w_rem p| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hk_le) (fun _ _ _ => abs_nonneg _)
        _ ≤ _ := hwrem
    calc _ ≤ ∑ s ∈ R_M3_adm_set N, ∑ d_b ∈ B_set N,
            (1 / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ)) * (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_R_M3_sign, one_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_b _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine (mul_le_of_le_one_left (norm_nonneg _) (abs_w_U_le_one N d_b)).trans ?_
          dsimp only; split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hwsum (by positivity)
          · rw [norm_zero]; positivity
      _ = (∑ s ∈ R_M3_adm_set N, ∑ d_b ∈ B_set N,
            (1 / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ))) * (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ ((C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_inv_M0 (by positivity)
      _ ≤ ((1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ)) * (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
              (1 / 8 : ℝ) * (1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) := by
            have hC := inps.grh_C_pos.le
            have hc3 : (1 : ℝ) ≤ (C_div + 1) ^ 3 := one_le_pow₀ (by linarith)
            have hcg : (2 : ℝ) ≤ inps.grh_C + 2 := by linarith
            have hp28 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 8 :=
              pow_le_pow_right₀ hlog1 (by norm_num)
            have hbase : (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤
                (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by
              calc (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2
                  = 1 * (C_t + 1) ^ 2 * 1 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
                _ ≤ (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by gcongr; linarith
            have hpos : 0 ≤ (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by positivity
            have heq : (1 / 8 : ℝ) * (1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) =
                125000 * ((C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) := by ring
            rw [heq]; linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hlog8 (by norm_num))
      _ = (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 1975 / 1000000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add h2N_pos]; congr 2; norm_num
      _ ≤ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  let M_prime : ℝ := ∑ b ∈ I, if L1 b < U1 b then
    (∑ m ∈ Finset.Icc 1 (A_hi b), α b m) * (∑ p₃ ∈ (Finset.Ioc (L1 b) (U1 b)).filter Nat.Prime, (1 : ℝ)) else 0
  let M_pbox : ℝ := ∑ b ∈ I, if L1 b < U1 b then
    ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m *
      ∑ p ∈ Finset.Ioc (sOf c * m * (L1 b + 1) - 3) (sOf c * m * (U1 b + 1) - 3),
        (1 : ℝ) / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ))) else 0
  have hD1_bnd :
      ‖(∑ p ∈ Finset.Ioc (N_cut N) k,
          if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_int p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) -
        (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
             (((sOf c : ℝ) / (M₀.totient : ℝ) : ℝ) : ℂ) * (M_prime : ℂ)
           else 0))‖ ≤ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) :=
    stage2E_block_D1_bound N c q₀ r₀ k ι I A_lo A_hi P3_lo α
      hc hq0_pos hq0_le hr0_lt hk_le hN1000 hD1 hz16 hQ_lt_z hgap hBU_eq hB_prop hI_card hblk hbox
  have hD2_diff : |(sOf c : ℝ) * M_prime - M_pbox| ≤
      60 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (84 / 100 : ℝ) :=
    stage2E_block_D2_diff inps N c k ι I A_lo A_hi P3_lo α hN1000 hk_le hz16 h17 hblk hsum_inv hsum_tot
  have hE_diff : |(∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p)) - M_pbox| ≤
      (10 * η * (2 * (N : ℝ)) + 20) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 + 24 * (2 * (N : ℝ)) ^ (67 / 100 : ℝ) :=
    stage2E_block_E_diff N c k ι I A_lo A_hi P3_lo α w_sm w_rem hN1000 hNcut_le hk_le hz16 hblk hw_eq hsum_inv hsum_tot
  have hD2E_bnd :
      ‖(∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
             (((sOf c : ℝ) / (M₀.totient : ℝ) : ℝ) : ℂ) * (M_prime : ℂ)
           else 0)) -
        (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
             ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) k, ((w_sm p - w_rem p : ℝ) : ℂ)
           else 0))‖ ≤ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
    have hdiff_sM : |(sOf c : ℝ) * M_prime - ∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p)| ≤
        100 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
      have htri : |(sOf c : ℝ) * M_prime - ∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p)| ≤
          |(sOf c : ℝ) * M_prime - M_pbox| + |(∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p)) - M_pbox| := by
        have heq : (sOf c : ℝ) * M_prime - ∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p) =
            ((sOf c : ℝ) * M_prime - M_pbox) - ((∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p)) - M_pbox) := by ring
        rw [heq]; exact abs_sub _ _
      have hη2N : η * (2 * (N : ℝ)) = (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
        dsimp [η]
        conv_lhs => arg 2; rw [← Real.rpow_one (2 * (N : ℝ))]
        rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      have hr84 : (2 * (N : ℝ)) ^ (84 / 100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have hr67 : (2 * (N : ℝ)) ^ (67 / 100 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      have h1_le : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
      have hC := inps.grh_C_pos.le
      have hL4 : (1 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := one_le_pow₀ hlog1
      calc _ ≤ 60 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (84 / 100 : ℝ) +
            ((10 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) + 20) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 +
             24 * (2 * (N : ℝ)) ^ (67 / 100 : ℝ)) := by
              rw [← hη2N, ← mul_assoc (10 : ℝ)]; exact htri.trans (add_le_add hD2_diff hE_diff)
        _ ≤ 60 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) +
            (30 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) +
             24 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ)) := by
              have hA : 60 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (84 / 100 : ℝ) ≤
                  60 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by gcongr
              have hB : (10 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) + 20) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 ≤
                  30 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
                have h10 : 10 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) + 20 ≤ 30 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by linarith
                calc (10 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) + 20) * (Real.log (2 * (N : ℝ)) + 1) ^ 4
                    ≤ (30 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 :=
                      mul_le_mul_of_nonneg_right h10 (by positivity)
                  _ = 30 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by ring
              have hC' : 24 * (2 * (N : ℝ)) ^ (67 / 100 : ℝ) ≤
                  24 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
                have h1 : 1 * (2 * (N : ℝ)) ^ (67 / 100 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) :=
                  mul_le_mul hL4 hr67 (by positivity) (by positivity)
                calc 24 * (2 * (N : ℝ)) ^ (67 / 100 : ℝ)
                    = 24 * (1 * (2 * (N : ℝ)) ^ (67 / 100 : ℝ)) := by ring
                  _ ≤ 24 * ((Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ)) :=
                      mul_le_mul_of_nonneg_left h1 (by norm_num)
                  _ = 24 * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by ring
              linarith
        _ ≤ 100 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
              have hcoeff : 60 * (inps.grh_C + 2) + 30 + 24 ≤ 100 * (inps.grh_C + 2) := by linarith
              calc _ = (60 * (inps.grh_C + 2) + 30 + 24) * ((Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ)) := by ring
                _ ≤ (100 * (inps.grh_C + 2)) * ((Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ)) :=
                    mul_le_mul_of_nonneg_right hcoeff (by positivity)
                _ = _ := by ring
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ s ∈ R_M3_adm_set N, ∑ d_b ∈ B_set N,
            (1 / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ)) *
              (100 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_R_M3_sign, one_mul, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d_b _ => ?_)
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine (mul_le_of_le_one_left (norm_nonneg _) (abs_w_U_le_one N d_b)).trans ?_
          dsimp only; split_ifs
          · rw [← Complex.ofReal_sum]
            have hrew_c : (((sOf c : ℝ) / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ) : ℝ) : ℂ) * (M_prime : ℂ) -
                ((1 / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ) : ℝ) : ℂ) *
                  ((∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p) : ℝ) : ℂ) =
                (((1 / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ)) *
                  ((sOf c : ℝ) * M_prime - ∑ p ∈ Finset.Ioc (N_cut N) k, (w_sm p - w_rem p)) : ℝ) : ℂ) := by
              push_cast; ring
            rw [hrew_c, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hdiff_sM (by positivity)
          · rw [sub_self, norm_zero]; have := inps.grh_C_pos; positivity
      _ = (∑ s ∈ R_M3_adm_set N, ∑ d_b ∈ B_set N,
            (1 / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ))) *
            (100 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ)) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ ((C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
            (100 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 4 * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_inv_M0 (by have := inps.grh_C_pos; positivity)
      _ = (100 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 6) *
            (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by ring
      _ ≤ ((1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ)) * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 100 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 6 ≤
              (1 / 4 : ℝ) * (1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) := by
            have hC := inps.grh_C_pos.le
            have hc3 : (1 : ℝ) ≤ (C_div + 1) ^ 3 := one_le_pow₀ (by linarith)
            have hp68 : (Real.log (2 * (N : ℝ)) + 1) ^ 6 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 8 :=
              pow_le_pow_right₀ hlog1 (by norm_num)
            have hbase : (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 6 ≤
                (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by
              calc _ = 1 * ((C_t + 1) ^ 2 * (inps.grh_C + 2)) * (Real.log (2 * (N : ℝ)) + 1) ^ 6 := by ring
                _ ≤ (C_div + 1) ^ 3 * ((C_t + 1) ^ 2 * (inps.grh_C + 2)) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by gcongr
                _ = _ := by ring
            have hpos : 0 ≤ (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8 := by positivity
            have heqL : 100 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 6 =
                100 * ((C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 6) := by ring
            have heqR : (1 / 4 : ℝ) * (1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) =
                250000 * ((C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 8) := by ring
            rw [heqL, heqR]; linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hlog8 (by norm_num))
      _ = (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 - 2075 / 1000000 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add h2N_pos]; congr 2; norm_num
      _ ≤ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
  set S_int : ℂ := ∑ p ∈ Finset.Ioc (N_cut N) k,
    if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_int p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0
  set S_bdry : ℂ := ∑ p ∈ Finset.Ioc (N_cut N) k,
    if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_bdry p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0
  set S_Trem : ℂ := ∑ p ∈ Finset.Ioc (N_cut N) k,
    if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_rem p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0
  set S_M : ℂ := ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
    (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
     if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
         Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
       (((sOf c : ℝ) / (M₀.totient : ℝ) : ℝ) : ℂ) * (M_prime : ℂ)
     else 0)
  set S_wdiff : ℂ := ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
    (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
     if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
         Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
       ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) k, ((w_sm p - w_rem p : ℝ) : ℂ)
     else 0)
  set S_wrem : ℂ := ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
    (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
     if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
         Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
       ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ Finset.Ioc (N_cut N) k, (w_rem p : ℂ)
     else 0)
  have hA_sp : (∑ p ∈ Finset.Ioc (N_cut N) k,
      if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) =
      S_int + S_bdry + S_Trem := by
    dsimp only [S_int, S_bdry, S_Trem]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hcond : p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀]
    · rw [if_pos hcond, if_pos hcond, if_pos hcond, if_pos hcond, hT_split p hp hcond.1]; push_cast; ring
    · simp [hcond]
  have hB_sp : (∑ p ∈ Finset.Ioc (N_cut N) k,
      ∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
        (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
         if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
             Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
           ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * (w_sm p : ℂ)
         else 0)) = S_wdiff + S_wrem := by
    dsimp only [S_wdiff, S_wrem]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, ← mul_add]; congr 1
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d_b _ => ?_
    rw [← Finset.mul_sum, ← mul_add]; congr 1
    split_ifs
    · rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ => by push_cast; ring
    · simp
  have hsplit : (∑ p ∈ Finset.Ioc (N_cut N) k,
      ((if p ≡ c [MOD 18] ∧ p ≡ r₀ [MOD q₀] then ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) else 0) -
        (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
          (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
           if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
               Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
             ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * (w_sm p : ℂ)
           else 0)))) = S_bdry + S_Trem + (S_int - S_M) + (S_M - S_wdiff) - S_wrem := by
    rw [Finset.sum_sub_distrib, hA_sp, hB_sp]; ring
  rw [hsplit]
  have htri5 : ∀ z₁ z₂ z₃ z₄ z₅ : ℂ, ‖z₁ + z₂ + z₃ + z₄ - z₅‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ := fun z₁ z₂ z₃ z₄ z₅ =>
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  exact (htri5 _ _ _ _ _).trans (by
    linarith [hT_bdry_bnd, hTrem_bnd, hD1_bnd, hD2E_bnd, hwrem_bnd,
      show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) by positivity])

set_option maxHeartbeats 1200000 in
/-- Master geometric-block `A_sum - B_sum` bound, shared between `Tail` and `M3`. -/
lemma stage2E_block_A_sub_B_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ (q₀ : ℕ) (a : ℤ) (θ : ℝ),
      1 ≤ q₀ → q₀ ≤ ChenBridge.Q_arc N →
      |θ - (a : ℝ) / (q₀ : ℝ)| ≤ (ChenBridge.Q_width N : ℝ) / ((q₀ : ℝ) * (N : ℝ)) →
      let β := θ - (a : ℝ) / (q₀ : ℝ)
      let η : ℝ := (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)
      ∀ (ι : Type) [DecidableEq ι] (I : Finset ι)
        (A_lo A_hi P3_lo : ι → ℕ) (α : ι → ℕ → ℝ)
        (T_core w_sm T_rem w_rem : ℕ → ℝ),
        (I.card : ℝ) ≤ (2 * (N : ℝ)) ^ (43 / 10000 : ℝ) →
        (∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧ (A_hi b : ℝ) ≤ (1 + η) * (A_lo b : ℝ) ∧
          (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
          (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
          z_chen N - 1 ≤ P3_lo b ∧
          (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
          (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q)) →
        (∀ p ∈ hiI N, p ≡ c [MOD 18] →
          T_core p = (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
            if ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ m * p₃ = (p + 2) / sOf c then α b m else 0) + T_rem p) →
        (∀ p ∈ hiI N,
          w_sm p = (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
            if P3_lo b < (p + 2) / (sOf c * m) then
              α b m / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
            else 0) + w_rem p) →
        (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ)) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 →
        (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m) ≤ (2 * (N : ℝ)) ^ (67 / 100 : ℝ) →
        (∀ y, 1 ≤ y → y ≤ 2 * N + 2 → ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
          (if m ∣ y then α b m else 0) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (y.divisors.card : ℝ)) →
        (∑ p ∈ hiI N, |T_rem p|) ≤ (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) →
        (∑ p ∈ hiI N, |w_rem p|) ≤ (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) →
        ‖(∑ p ∈ hiI N, if p ≡ c [MOD 18] then
            ((T_core p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
          (∑ s ∈ R_M3_adm_set N, (R_M3_sign s : ℂ) * ∑ d_b ∈ B_set N, (w_U N d_b : ℂ) *
            ∑ r₀ ∈ Finset.range q₀, Ex (((a : ℝ) * (r₀ : ℝ)) / (q₀ : ℝ)) *
              (let M₀ := Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀
               if ∃ u < M₀, u ≡ c [MOD 18] ∧ d_b * s.prod id ∣ u ∧ u ≡ r₀ [MOD q₀] ∧
                   Nat.Coprime ((u + 2) / sOf c) (M₀ / sOf c) then
                 ((1 / (M₀.totient : ℝ) : ℝ) : ℂ) * ∑ p ∈ hiI N, (w_sm p : ℂ) * Ex (β * (p : ℝ))
               else 0))‖ ≤
          (2 * (N : ℝ)) ^ (1 - 1 / 10000 : ℝ) := by
  obtain ⟨C_div, hCdiv_pos, hdiv_bd⟩ := Task73ba2e7b574_proof.divisor_card_le_rpow (1 / 40000 : ℝ) (by norm_num)
  obtain ⟨C_t, hCt_pos, hCt⟩ := sum_inv_totient_powerset_Ico_le
  have hlog_ev := log_le_rpow_ev (1000000 * (C_div + 1) ^ 3 * (C_t + 1) ^ 2 * (inps.grh_C + 2)) 8
    (1 / 40000 : ℝ) (by norm_num)
  have h17_ev := rpow_ev_ge_2c (100 : ℝ) (by norm_num : (0 : ℝ) < 17 / 10000)
  have hgap_ev := rpow_ev_ge_2c (1000 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10000)
  filter_upwards [box_ap_err_sum inps, B_U_eq_Bset exps, Y_mid_ge_five_and_le_z,
      Y_mid_le_wM3_ev, DM3_wM3_bounds_ev, Db_bounds_ev, hiI_bounds_ev, P_two_bounds_ev,
      hlog_ev, h17_ev, hgap_ev, eventually_ge_atTop 1000] with
      N hbox hBU_eq ⟨hY5, hYz, hz16⟩ hY_wM3 hDM3 hDb hhi hP2 hlog8 h17 hgap hN1000
      c hc q₀ a θ hq0_pos hq0_le hθ_bd β η ι _ I A_lo A_hi P3_lo α T_core w_sm T_rem w_rem
      hI_card hblk hT_eq hw_eq hsum_inv hsum_tot hdiv_sum hTrem hwrem
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hB_prop : ∀ d_b ∈ B_set N,
      1 ≤ d_b ∧ d_b ≤ D_b N ∧ Squarefree d_b ∧
        (∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N)) ∧
        Nat.Coprime 18 d_b := fun d_b hd => by
    rw [B_set, Finset.mem_filter, Finset.mem_Icc] at hd
    have hsfP := (ChenBridge.totientSieve 5 (max 5 (Y_mid N)) le_rfl).prodPrimes_squarefree
    have hpf : ∀ p : ℕ, p ∣ d_b → Nat.Prime p → 5 ≤ p ∧ p < max 5 (Y_mid N) := fun p hpd hp =>
      (mem_primeFactors_prodPrimesIco.mp (Nat.primeFactors_mono hd.2 (prodPrimesIco_ne_zero _ _)
        (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))).2
    refine ⟨hd.1.1, hd.1.2, hsfP.squarefree_of_dvd hd.2, hpf, Nat.coprime_of_dvd fun p hp hp18 hpd => ?_⟩
    have hp5 := (hpf p hpd hp).1
    rcases hp.dvd_mul.mp (show p ∣ 2 * (3 * 3) from hp18) with hp2 | hp9
    · have := Nat.le_of_dvd (by decide) hp2; omega
    · have hp3 : p ∣ 3 := by rcases hp.dvd_mul.mp hp9 with h | h <;> exact h
      have := Nat.le_of_dvd (by decide) hp3; omega
  have hBR_pt : ∀ p ∈ hiI N, |B_U N p * R_M3_sum N p| ≤ C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ) := fun p hp => by
    have hp_pos : 0 < p := by have := (Finset.mem_Ioc.mp hp).1; omega
    have hp_le : p ≤ 2 * N := (Finset.mem_Ioc.mp hp).2
    have hBU_le : |B_U N p| ≤ (p.divisors.card : ℝ) := by
      rw [hBU_eq hp_pos]
      calc _ ≤ ∑ d_b ∈ B_set N, if d_b ∣ p then (1 : ℝ) else 0 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => by
              split_ifs; exact abs_w_U_le_one N d; simp)
        _ = ((B_set N).filter (· ∣ p)).card := by rw [Finset.sum_boole]
        _ ≤ (p.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun d hd => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hp_pos.ne'⟩
    have hRM_le : |R_M3_sum N p| ≤ (p.divisors.card : ℝ) := by
      rw [R_M3_sum_eq_adm_sign N p hDM3.1 hp_pos]
      have hinj : Set.InjOn (fun s : Finset ℕ => s.prod id) (R_M3_adm_set N : Set (Finset ℕ)) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have h1 : ∀ q ∈ s₁, Nat.Prime q := fun q hq =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1 hq)).2
        have h2 : ∀ q ∈ s₂, Nat.Prime q := fun q hq =>
          (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1 hq)).2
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
        dsimp only at heq
        rw [← hpf1, ← hpf2, heq]
      calc _ ≤ ∑ s ∈ R_M3_adm_set N, if s.prod id ∣ p then (1 : ℝ) else 0 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => by
              rw [abs_mul, abs_R_M3_sign, one_mul]; split_ifs <;> norm_num)
        _ = ((R_M3_adm_set N).filter (fun s => s.prod id ∣ p)).card := by rw [Finset.sum_boole]
        _ ≤ (p.divisors.card : ℝ) := by
            exact_mod_cast Finset.card_le_card_of_injOn (fun s : Finset ℕ => s.prod id)
              (fun s hs => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hs).2, hp_pos.ne'⟩)
              (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    have hdiv_p : (p.divisors.card : ℝ) ≤ C_div * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ) :=
      (hdiv_bd p hp_pos).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_le) (by norm_num)) hCdiv_pos.le)
    rw [abs_mul]
    calc |B_U N p| * |R_M3_sum N p| ≤ (C_div * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ)) * (C_div * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ)) :=
          mul_le_mul (hBU_le.trans hdiv_p) (hRM_le.trans hdiv_p) (abs_nonneg _) (by positivity)
      _ = C_div ^ 2 * ((2 * (N : ℝ)) ^ (1 / 40000 : ℝ) * (2 * (N : ℝ)) ^ (1 / 40000 : ℝ)) := by ring
      _ = C_div ^ 2 * (2 * (N : ℝ)) ^ (2 / 40000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
  have hsum_inv_M0 : ∑ s ∈ R_M3_adm_set N, ∑ d_b ∈ B_set N,
      (1 : ℝ) / ((Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient : ℝ) ≤
      (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    have hB_tot : ∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
      let P_B := (Finset.Ico 5 (max 5 (Y_mid N))).filter Nat.Prime
      have hsub_img : B_set N ⊆ P_B.powerset.image (fun s => s.prod (id : ℕ → ℕ)) := fun d hd =>
        dvd_finset_prod_primes_mem_image P_B (fun p hp => (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hd).2
      have hY_2N : ((max 5 (Y_mid N) : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have := z_chen_le_two_mul (by omega : 10 ≤ N); exact_mod_cast (by omega : max 5 (Y_mid N) ≤ 2 * N)
      calc _ ≤ ∑ d ∈ P_B.powerset.image (fun s => s.prod id), (1 : ℝ) / (d.totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
        _ ≤ ∑ s ∈ P_B.powerset, (1 : ℝ) / ((s.prod id).totient : ℝ) :=
            Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ ≤ C_t * (Real.log ((max 5 (Y_mid N) : ℕ) : ℝ) + 1) := hCt 5 (max 5 (Y_mid N)) le_rfl (le_max_left _ _)
        _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
            have hle := Real.log_le_log (by exact_mod_cast (by omega : 0 < max 5 (Y_mid N))) hY_2N
            calc C_t * (Real.log ((max 5 (Y_mid N) : ℕ) : ℝ) + 1)
                ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_left (by linarith) hCt_pos.le
              _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hS_tot : ∑ s ∈ R_M3_adm_set N, (1 : ℝ) / ((s.prod id).totient : ℝ) ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
      have hsub : R_M3_adm_set N ⊆ ((Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime).powerset :=
        Finset.filter_subset _ _
      have hw_2N : (w_M3' N : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hDM3.2.2.2.1.trans hhi.2.1
      calc _ ≤ ∑ s ∈ ((Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime).powerset,
              (1 : ℝ) / ((s.prod id).totient : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ C_t * (Real.log (w_M3' N : ℝ) + 1) :=
            hCt (max 5 (Y_mid N)) (w_M3' N) (le_max_left _ _) (by omega)
        _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
            have hle := Real.log_le_log (by exact_mod_cast (by omega : 0 < w_M3' N)) hw_2N
            calc C_t * (Real.log (w_M3' N : ℝ) + 1)
                ≤ C_t * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_left (by linarith) hCt_pos.le
              _ ≤ (C_t + 1) * (Real.log (2 * (N : ℝ)) + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc _ ≤ ∑ s ∈ R_M3_adm_set N, ∑ d_b ∈ B_set N, (1 : ℝ) / ((d_b.totient : ℝ) * ((s.prod id).totient : ℝ)) := by
          refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun d_b hd_b => ?_
          have hdb := hB_prop d_b hd_b
          have hs_sub : s ⊆ (Finset.Ico (max 5 (Y_mid N)) (w_M3' N)).filter Nat.Prime :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
          have hs_pos : 0 < s.prod id := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hs_sub hp)).2.pos
          have hcop_dbs : Nat.Coprime d_b (s.prod id) := by
            refine Nat.coprime_of_dvd fun p hp hpd hps => ?_
            obtain ⟨r, hr, hqr⟩ := Prime.exists_mem_finset_dvd hp.prime hps
            have hr' := Finset.mem_filter.mp (hs_sub hr)
            rw [(Nat.prime_dvd_prime_iff_eq hp hr'.2).mp hqr] at hpd
            have := (hdb.2.2.2.1 r hpd hr'.2).2; have := (Finset.mem_Ico.mp hr'.1).1; omega
          have hdvd : d_b * s.prod id ∣ Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀ :=
            (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
          have hM0_pos : 0 < Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀ :=
            Nat.lcm_pos (Nat.lcm_pos (by decide) (Nat.mul_pos hdb.1 hs_pos)) hq0_pos
          have hphi_le : d_b.totient * (s.prod id).totient ≤ (Nat.lcm (Nat.lcm 18 (d_b * s.prod id)) q₀).totient := by
            rw [← Nat.totient_mul hcop_dbs]
            exact Nat.le_of_dvd (Nat.totient_pos.mpr hM0_pos) (Nat.totient_dvd_of_dvd hdvd)
          refine one_div_le_one_div_of_le
            (mul_pos (by exact_mod_cast Nat.totient_pos.mpr hdb.1) (by exact_mod_cast Nat.totient_pos.mpr hs_pos)) ?_
          exact_mod_cast hphi_le
      _ = (∑ s ∈ R_M3_adm_set N, (1 : ℝ) / ((s.prod id).totient : ℝ)) *
          (∑ d_b ∈ B_set N, (1 : ℝ) / (d_b.totient : ℝ)) := by
          rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d_b _ => by ring
      _ ≤ ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) * ((C_t + 1) * (Real.log (2 * (N : ℝ)) + 1)) := by gcongr
      _ = (C_t + 1) ^ 2 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
  rw [stage2E_block_diff_rew N c q₀ a θ T_core w_sm hq0_pos]
  have hq0_beta : (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * (2 * (N : ℝ))) ≤ 60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
    have hq_le : (q₀ : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
      have h1 : (q₀ : ℝ) ≤ (ChenBridge.Q_arc N : ℝ) := by exact_mod_cast hq0_le
      have h2 : (ChenBridge.Q_arc N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      linarith
    have hQw_le : (ChenBridge.Q_width N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by
      have h2 : (ChenBridge.Q_width N : ℝ) < (N : ℝ) ^ (17 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (N : ℝ) ^ (17 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      linarith
    have hqβ : (q₀ : ℝ) * |β| * (2 * (N : ℝ)) ≤ 2 * (ChenBridge.Q_width N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hq0_rpos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq0_pos
      have h1 : (q₀ : ℝ) * (N : ℝ) * |β| ≤ (ChenBridge.Q_width N : ℝ) := by
        have := (le_div_iff₀ (mul_pos hq0_rpos hN_pos)).mp hθ_bd; linarith
      linarith
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    calc (q₀ : ℝ) * (1 + 2 * Real.pi * |β| * (2 * (N : ℝ)))
        = (q₀ : ℝ) + 2 * Real.pi * ((q₀ : ℝ) * |β| * (2 * (N : ℝ))) := by ring
      _ ≤ 2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) + 2 * 4 * (2 * (2 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ))) := by
          have h1 : 2 * Real.pi * ((q₀ : ℝ) * |β| * (2 * (N : ℝ))) ≤ 2 * 4 * (2 * (ChenBridge.Q_width N : ℝ)) :=
            mul_le_mul (by linarith) hqβ (by positivity) (by norm_num)
          linarith
      _ ≤ 60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) := by linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (17 / 10000 : ℝ) by positivity]
  calc _ ≤ ∑ r₀ ∈ Finset.range q₀, (1 + 2 * Real.pi * |β| * (2 * (N : ℝ))) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₀ hr₀ => ?_)
        rw [norm_mul, norm_Ex, one_mul]
        have hab := abel_Ex_Ioc _ β ((2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ)) hhi.2.1 (by positivity)
          (fun k hk => stage2E_block_part_r0 inps N c q₀ r₀ k ι I A_lo A_hi P3_lo α T_core w_sm T_rem w_rem
            C_div C_t hc hq0_pos hq0_le (Finset.mem_range.mp hr₀) hN1000 (by have := hhi.2.2; omega) hhi.2.1 hk hDM3.1 hz16
            (lt_of_lt_of_le hP2.2.2.2.1 hP2.2.2.1) hCdiv_pos hCt_pos hdiv_bd hlog8 h17 hgap (fun _ hp => hBU_eq hp) hB_prop
            hBR_pt hsum_inv_M0 hI_card hblk hT_eq hw_eq hsum_inv hsum_tot hdiv_sum hTrem hwrem hbox)
        refine hab.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have hlen : ((2 * N - N_cut N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast Nat.sub_le (2 * N) (N_cut N)
        gcongr
    _ = ((q₀ : ℝ) * (1 + 2 * Real.pi * |β| * (2 * (N : ℝ)))) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (60 * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by gcongr
    _ ≤ ((2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (17 / 10000 : ℝ)) * (2 * (N : ℝ)) ^ (1 - 19 / 10000 : ℝ) := by
        gcongr; linarith
    _ = (2 * (N : ℝ)) ^ (1 - 1 / 10000 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add h2N_pos, ← Real.rpow_add h2N_pos]; congr 1; norm_num

end Stage2ECommon

section Stage2EFinal

private noncomputable def geo_pt (L U : ℕ) (η : ℝ) (j : ℕ) : ℕ :=
  min U (Nat.floor ((L : ℝ) * (1 + η / 2) ^ j))

private noncomputable def geo_J (L U : ℕ) (η : ℝ) : ℕ :=
  Nat.ceil (Real.log ((U : ℝ) / (L : ℝ) + 1) / Real.log (1 + η / 2)) + 2

private lemma geo_partition_Ioc (L U : ℕ) (η : ℝ)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hη : 0 < η) (hη1 : η ≤ 1)
    (hL_η : 4 / η ≤ (L : ℝ)) :
    geo_pt L U η 0 = L ∧
    geo_pt L U η (geo_J L U η) = U ∧
    Monotone (geo_pt L U η) ∧
    (∀ j, L ≤ geo_pt L U η j ∧ geo_pt L U η j ≤ U ∧
      (geo_pt L U η (j + 1) : ℝ) ≤ (1 + η) * (geo_pt L U η j : ℝ)) ∧
    ((geo_J L U η : ℝ) ≤ (4 / η) * (Real.log (U : ℝ) + 1) + 4) ∧
    (Finset.Ioc L U = (Finset.range (geo_J L U η)).biUnion (fun j => Finset.Ioc (geo_pt L U η j) (geo_pt L U η (j + 1)))) ∧
    ((Finset.range (geo_J L U η) : Set ℕ).PairwiseDisjoint (fun j => Finset.Ioc (geo_pt L U η j) (geo_pt L U η (j + 1)))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (hL.trans hLU)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h1η2_gt1 : (1 : ℝ) < 1 + η / 2 := by linarith
  have hlog_pos : 0 < Real.log (1 + η / 2) := Real.log_pos h1η2_gt1
  have hlog_lb : η / 4 ≤ Real.log (1 + η / 2) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + η / 2)
    have h2 : η / 4 ≤ 1 - (1 + η / 2)⁻¹ := by
      have hne : (1 + η / 2 : ℝ) ≠ 0 := by linarith
      rw [← one_div, one_sub_div hne, add_sub_cancel_left, div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact h2.trans h1
  have h0 : geo_pt L U η 0 = L := by
    simp [geo_pt, Nat.floor_natCast, hLU]
  have hmono : Monotone (geo_pt L U η) := fun a b hab =>
    min_le_min le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1η2_gt1.le hab) hL_pos.le))
  have hEnd : geo_pt L U η (geo_J L U η) = U := by
    dsimp [geo_pt]
    apply min_eq_left
    have h1 : Real.log ((U : ℝ) / (L : ℝ) + 1) / Real.log (1 + η / 2) < (geo_J L U η : ℝ) := by
      dsimp [geo_J]; push_cast
      linarith [Nat.le_ceil (Real.log ((U : ℝ) / (L : ℝ) + 1) / Real.log (1 + η / 2))]
    have h2 : Real.log ((U : ℝ) / (L : ℝ) + 1) < (geo_J L U η : ℝ) * Real.log (1 + η / 2) :=
      (div_lt_iff₀ hlog_pos).mp h1
    have h3 : (U : ℝ) / (L : ℝ) + 1 < (1 + η / 2) ^ (geo_J L U η) := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow]; exact h2
    have h4 : (U : ℝ) ≤ (L : ℝ) * (1 + η / 2) ^ (geo_J L U η) := by
      have := mul_lt_mul_of_pos_left h3 hL_pos
      have heq : (L : ℝ) * ((U : ℝ) / (L : ℝ) + 1) = (U : ℝ) + (L : ℝ) := by field_simp [hL_pos.ne']
      linarith
    exact Nat.le_floor h4
  have hbounds : ∀ j, L ≤ geo_pt L U η j ∧ geo_pt L U η j ≤ U ∧
      (geo_pt L U η (j + 1) : ℝ) ≤ (1 + η) * (geo_pt L U η j : ℝ) := by
    intro j
    have hgeL : L ≤ geo_pt L U η j := by
      calc L = geo_pt L U η 0 := h0.symm
        _ ≤ geo_pt L U η j := hmono (Nat.zero_le j)
    have hleU : geo_pt L U η j ≤ U := min_le_left _ _
    refine ⟨hgeL, hleU, ?_⟩
    by_cases hU : geo_pt L U η j = U
    · rw [hU]
      have hle : (geo_pt L U η (j + 1) : ℝ) ≤ (U : ℝ) := by exact_mod_cast min_le_left U _
      nlinarith [hU_pos]
    · have hfl_eq : geo_pt L U η j = Nat.floor ((L : ℝ) * (1 + η / 2) ^ j) := by
        dsimp [geo_pt] at hU ⊢; exact min_eq_right (by omega)
      have hx_lt : (L : ℝ) * (1 + η / 2) ^ j < (geo_pt L U η j : ℝ) + 1 := by
        rw [hfl_eq]; exact Nat.lt_floor_add_one _
      have hnext_le : (geo_pt L U η (j + 1) : ℝ) ≤ (L : ℝ) * (1 + η / 2) ^ (j + 1) := by
        calc (geo_pt L U η (j + 1) : ℝ) ≤ (Nat.floor ((L : ℝ) * (1 + η / 2) ^ (j + 1)) : ℝ) := by
              exact_mod_cast min_le_right U _
          _ ≤ (L : ℝ) * (1 + η / 2) ^ (j + 1) := Nat.floor_le (by positivity)
      have hA_η : 2 ≤ (η / 2) * (geo_pt L U η j : ℝ) := by
        have h1 : 4 / η ≤ (geo_pt L U η j : ℝ) := hL_η.trans (by exact_mod_cast hgeL)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ η / 2)
        have heq : (η / 2) * (4 / η) = 2 := by field_simp [hη.ne']; ring
        linarith
      calc (geo_pt L U η (j + 1) : ℝ) ≤ (L : ℝ) * (1 + η / 2) ^ (j + 1) := hnext_le
        _ = (1 + η / 2) * ((L : ℝ) * (1 + η / 2) ^ j) := by rw [pow_succ]; ring
        _ ≤ (1 + η / 2) * ((geo_pt L U η j : ℝ) + 1) := by gcongr
        _ = (1 + η / 2) * (geo_pt L U η j : ℝ) + (1 + η / 2) := by ring
        _ ≤ (1 + η / 2) * (geo_pt L U η j : ℝ) + (η / 2) * (geo_pt L U η j : ℝ) := by linarith
        _ = (1 + η) * (geo_pt L U η j : ℝ) := by ring
  have hJ_le : (geo_J L U η : ℝ) ≤ (4 / η) * (Real.log (U : ℝ) + 1) + 4 := by
    have hUL_le : (U : ℝ) / (L : ℝ) + 1 ≤ 2 * (U : ℝ) := by
      have h1 : (U : ℝ) / (L : ℝ) ≤ (U : ℝ) := div_le_self hU_pos.le hL1
      have hU1 : (1 : ℝ) ≤ (U : ℝ) := hL1.trans (by exact_mod_cast hLU)
      linarith
    have hlog_UL : Real.log ((U : ℝ) / (L : ℝ) + 1) ≤ Real.log (U : ℝ) + 1 := by
      have h1 := Real.log_le_log (by positivity) hUL_le
      rw [Real.log_mul (by norm_num) hU_pos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    have hlog_nn : 0 ≤ Real.log ((U : ℝ) / (L : ℝ) + 1) :=
      Real.log_nonneg (by linarith [div_nonneg hU_pos.le hL_pos.le])
    have hdiv_le : Real.log ((U : ℝ) / (L : ℝ) + 1) / Real.log (1 + η / 2) ≤ (4 / η) * (Real.log (U : ℝ) + 1) := by
      calc Real.log ((U : ℝ) / (L : ℝ) + 1) / Real.log (1 + η / 2)
          ≤ Real.log ((U : ℝ) / (L : ℝ) + 1) / (η / 4) :=
            div_le_div_of_nonneg_left hlog_nn (by positivity) hlog_lb
        _ = (4 / η) * Real.log ((U : ℝ) / (L : ℝ) + 1) := by ring
        _ ≤ (4 / η) * (Real.log (U : ℝ) + 1) := by gcongr
    dsimp [geo_J]; push_cast
    have hc := (Nat.ceil_lt_add_one (div_nonneg hlog_nn hlog_pos.le)).le
    linarith
  have hcov : Finset.Ioc L U =
      (Finset.range (geo_J L U η)).biUnion (fun j => Finset.Ioc (geo_pt L U η j) (geo_pt L U η (j + 1))) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨hxL, hxU⟩
      let S := (Finset.range (geo_J L U η)).filter (fun j => x ≤ geo_pt L U η (j + 1))
      have hJpos : 0 < geo_J L U η := by dsimp [geo_J]; omega
      have hSne : S.Nonempty := by
        refine ⟨geo_J L U η - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        rw [Nat.sub_add_cancel hJpos, hEnd]; exact hxU
      let j := S.min' hSne
      have hj_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
      refine ⟨j, Finset.mem_range.mp hj_mem.1, ?_, hj_mem.2⟩
      match hj_eq : j with
      | 0 => rw [h0]; exact hxL
      | k + 1 =>
        by_contra hle; push Not at hle
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj_mem.1; omega), hle⟩
        have := Finset.min'_le S k hkS
        omega
    · rintro ⟨j, _, hx1, hx2⟩
      exact ⟨lt_of_le_of_lt (hbounds j).1 hx1, hx2.trans (hbounds (j + 1)).2.1⟩
  have hdisj : (Finset.range (geo_J L U η) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Ioc (geo_pt L U η j) (geo_pt L U η (j + 1))) := by
    intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := Finset.mem_Ioc.mp hx1
    have h2 := Finset.mem_Ioc.mp hx2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hmono (show j₁ + 1 ≤ j₂ by omega); omega
    · have := hmono (show j₂ + 1 ≤ j₁ by omega); omega
  exact ⟨h0, hEnd, hmono, hbounds, hJ_le, hcov, hdisj⟩

set_option maxHeartbeats 1200000 in
private lemma M3_sieved_major_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (fun p => M3_sieved N c p - Surr_M3 N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  have hlog2 := log_le_rpow_ev (10000 * (Cm + 1)) 2 (1 / 1000000 : ℝ) (by norm_num)
  have hlog3 := log_le_rpow_ev (10000 : ℝ) 3 (1 / 10000 : ℝ) (by norm_num)
  have hrp1 := rpow_ev_ge_2c (100 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000)
  have hrp2 := rpow_ev_ge_2c (100 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000000)
  filter_upwards [stage2E_block_A_sub_B_bound inps exps,
      stage2E_B_sub_C_bound w_M3_sm w_M3_sm_props,
      stage2E_C_sub_D_bound inps exps w_M3_sm w_M3_sm_props,
      hiI_bounds_ev, hiI_subset_winI, Y_mid_ge_five_and_le_z,
      hlog2, hlog3, hrp1, hrp2, eventually_ge_atTop 1000] with
      N hAB hBC hCD hhi hsub ⟨hY5, hYz, hz16⟩ hlog2N hlog3N hrp1N hrp2N hN1000 c hc θ hmaj
  rcases hmaj with ⟨q₀, a, hq0_pos, hq0_le, _, hθ_bd⟩
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have hsOf_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hsOf_pos : 0 < sOf c := by rcases hsOf_cases with h | h <;> omega
  let η : ℝ := (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le1 : η ≤ 1 := by dsimp [η]; exact Real.rpow_le_one_of_one_le_of_nonpos h2N1 (by norm_num)
  let R := ChenBridge.chen10_root (2 * N)
  let K := ChenBridge.chen10_e3_K (2 * N)
  have h2N_cast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hR_le : (R : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
    dsimp [R, ChenBridge.chen10_root]; rw [h2N_cast]; exact Nat.floor_le (by positivity)
  have hR_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (R : ℝ) := by
    dsimp [R, ChenBridge.chen10_root]; rw [h2N_cast]
    have h1 := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (1 / 3 : ℝ))
    have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
    linarith
  have hR_pos : 2 ≤ R := by
    have : (2 : ℝ) ≤ (R : ℝ) := by
      have h2 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
        (by norm_num : (4 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      linarith
    exact_mod_cast this
  have hK_le : (K : ℝ) ≤ 250 * (Real.log (2 * (N : ℝ)) + 1) + 4 := by
    dsimp [K, ChenBridge.chen10_e3_K]; rw [h2N_cast]
    have hlog201 : (1 / 250 : ℝ) ≤ Real.log (201 / 200 : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 201 / 200)
      have h2 : (1 / 250 : ℝ) ≤ 1 - (201 / 200 : ℝ)⁻¹ := by norm_num
      exact h2.trans h1
    have hlog_num : Real.log (2 * (N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have hN_r : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
      have h1 : 2 * (N : ℝ) + 2 ≤ 2 * (2 * (N : ℝ)) := by linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) h2N_pos.ne'] at h2
      have hlog2 : Real.log 2 ≤ 1 := by rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    have hdiv : Real.log (2 * (N : ℝ) + 2) / Real.log (201 / 200 : ℝ) ≤ 250 * (Real.log (2 * (N : ℝ)) + 1) := by
      have hnn : 0 ≤ Real.log (2 * (N : ℝ) + 2) := Real.log_nonneg (by linarith)
      calc Real.log (2 * (N : ℝ) + 2) / Real.log (201 / 200 : ℝ)
          ≤ Real.log (2 * (N : ℝ) + 2) / (1 / 250) := div_le_div_of_nonneg_left hnn (by norm_num) hlog201
        _ = 250 * Real.log (2 * (N : ℝ) + 2) := by ring
        _ ≤ 250 * (Real.log (2 * (N : ℝ)) + 1) := by gcongr
    push_cast
    have hc := (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (N : ℝ) + 2))
      (Real.log_pos (by norm_num : (1 : ℝ) < 201 / 200)).le)).le
    linarith
  -- Every `m` contributing to `M3` lies in `Ioc L_m U_m` where `L_m = ⌊(2N)^{1/10}⌋₊` and `U_m = ⌊2 * (2N)^{2/3}⌋₊`
  let L_m := Nat.ceil ((2 * (N : ℝ)) ^ (1 / 10 : ℝ))
  let U_m := Nat.floor (2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ))
  have hLm_ge : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (L_m : ℝ) := Nat.le_ceil _
  have hLm_le : (L_m : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ))).le
    have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    linarith
  have hUm_le : (U_m : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hUm_ge : (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (U_m : ℝ) := by
    have h1 := Nat.lt_floor_add_one (2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ))
    have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
    linarith
  have hLm_pos : 1 ≤ L_m := Nat.ceil_pos.mpr (by positivity)
  have hLm_le_Um : L_m ≤ U_m := by
    have h1 : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * 2 ≤ (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      calc (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * 2 ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (6 / 10 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
        _ ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        _ ≤ (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) by positivity]
    exact_mod_cast (show (L_m : ℝ) ≤ (U_m : ℝ) by linarith)
  have hLm_η : 4 / η ≤ (L_m : ℝ) := by
    have heq : 4 / η = 4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) := by
      dsimp [η]; rw [div_eq_mul_inv, ← Real.rpow_neg h2N_pos.le]; congr 2; norm_num
    rw [heq]
    have h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by linarith [hrp1N]
    calc 4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)
        ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (31 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      _ ≤ (L_m : ℝ) := hLm_ge
  have hgeo := geo_partition_Ioc L_m U_m η hLm_pos hLm_le_Um hη_pos hη_le1 hLm_η
  let J_m := geo_J L_m U_m η
  let I : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range J_m
  let A_lo : ℕ × ℕ → ℕ := fun b => geo_pt L_m U_m η b.2
  let A_hi : ℕ × ℕ → ℕ := fun b => geo_pt L_m U_m η (b.2 + 1)
  let P3_lo : ℕ × ℕ → ℕ := fun b => M3_p3_lo N b.1
  let α : ℕ × ℕ → ℕ → ℝ := fun b m =>
    if A_lo b < m ∧ m ≤ A_hi b then ChenBridge.chen10_e3_a (2 * N) b.1 m else 0
  -- Key uniqueness: for each `m`, at most ONE `k < K` has `chen10_e3_a (2 * N) k m ≠ 0`
  have ha_uniq : ∀ m k₁ k₂, ChenBridge.chen10_e3_a (2 * N) k₁ m ≠ 0 →
      ChenBridge.chen10_e3_a (2 * N) k₂ m ≠ 0 → k₁ = k₂ := by
    intro m k₁ k₂ h1 h2
    dsimp [ChenBridge.chen10_e3_a] at h1 h2
    split_ifs at h1 with he1; swap; · exact absurd rfl h1
    split_ifs at h2 with he2; swap; · exact absurd rfl h2
    rcases he1 with ⟨p₁, p₂, hp₁, hp₂, _, hp1R, hV1, hV1', rfl⟩
    rcases he2 with ⟨q₁, q₂, hq₁, hq₂, _, hq1R, hV2, hV2', heq⟩
    have hR_le_V : ∀ k, R ≤ ChenBridge.chen10_e3_V R k := fun k => by
      dsimp [ChenBridge.chen10_e3_V]
      exact Nat.le_floor (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have hp2_gt : R < p₂ := lt_of_le_of_lt (hR_le_V k₁) hV1
    have hq2_gt : R < q₂ := lt_of_le_of_lt (hR_le_V k₂) hV2
    have hp2_dvd : p₂ ∣ q₁ * q₂ := ⟨p₁, by linarith [mul_comm p₁ p₂]⟩
    have hp2_eq : p₂ = q₂ := by
      rcases hp₂.dvd_mul.mp hp2_dvd with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp₂ hq₁).mp h; omega
      · exact (Nat.prime_dvd_prime_iff_eq hp₂ hq₂).mp h
    subst hp2_eq
    have hV_mono : Monotone (ChenBridge.chen10_e3_V R) := fun a b hab =>
      Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hab) (by positivity))
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hV12 : ChenBridge.chen10_e3_V (ChenBridge.chen10_root (2 * N)) (k₁ + 1) ≤
          ChenBridge.chen10_e3_V (ChenBridge.chen10_root (2 * N)) k₂ := hV_mono (by omega)
      omega
    · have hV21 : ChenBridge.chen10_e3_V (ChenBridge.chen10_root (2 * N)) (k₂ + 1) ≤
          ChenBridge.chen10_e3_V (ChenBridge.chen10_root (2 * N)) k₁ := hV_mono (by omega)
      omega
  -- Key range: every `m` with `chen10_e3_a (2N) k m = 1` and `m * M3_p3_lo N k < 2N + 2` lies in `Ioc L_m U_m`
  have hm_in_Ioc : ∀ k m, ChenBridge.chen10_e3_a (2 * N) k m = 1 → m * M3_p3_lo N k < 2 * N + 2 →
      m ∈ Finset.Ioc L_m U_m := by
    intro k m ha hmul
    dsimp [ChenBridge.chen10_e3_a] at ha
    split_ifs at ha with he; swap; · norm_num at ha
    rcases he with ⟨p₁, p₂, _, _, hp1z, _, hV, _, rfl⟩
    have hR_le_V : R ≤ ChenBridge.chen10_e3_V R k := by
      dsimp [ChenBridge.chen10_e3_V]
      exact Nat.le_floor (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have hp1_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (p₁ : ℝ) := by
      rw [← z_chen_eq_chen10_z] at hp1z
      have hz_r : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := by dsimp [z_chen]; exact Nat.le_ceil _
      exact hz_r.trans (by exact_mod_cast hp1z)
    have hp2_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (p₂ : ℝ) :=
      hR_ge.trans (by exact_mod_cast (hR_le_V.trans hV.le))
    have hlo : L_m < p₁ * p₂ := by
      have h1 : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * 2 < (p₁ : ℝ) * (p₂ : ℝ) := by
        have h4 : (4 : ℝ) < (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
          have := hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)); linarith
        calc (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * 2
            < (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) := by nlinarith
          _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 10 : ℝ) := by
              rw [show (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) =
                (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) by ring,
                ← Real.rpow_add h2N_pos]; congr 2; norm_num
          _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (11 / 24 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
          _ = (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) := by
              rw [show (2 * (N : ℝ)) ^ (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) =
                (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 8 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) by ring,
                ← Real.rpow_add h2N_pos]; congr 2; norm_num
          _ ≤ (p₁ : ℝ) * (p₂ : ℝ) := by gcongr
      exact_mod_cast (show (L_m : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) by push_cast; linarith)
    have hhi_m : p₁ * p₂ ≤ U_m := by
      have hR_le_P3 : R ≤ M3_p3_lo N k := le_max_left _ _
      have h1 : (p₁ * p₂ : ℝ) * (R : ℝ) ≤ 2 * (N : ℝ) + 2 := by
        have : p₁ * p₂ * R ≤ 2 * N + 2 := (Nat.mul_le_mul_left _ hR_le_P3).trans hmul.le
        exact_mod_cast this
      have hR_ge34 : (3 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) ≤ (R : ℝ) := by
        dsimp [R, ChenBridge.chen10_root]; rw [h2N_cast]
        have h1 := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (1 / 3 : ℝ))
        have h2 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
          (by norm_num : (4 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
        linarith
      have h2 : (p₁ * p₂ : ℝ) ≤ (2 * (N : ℝ) + 2) / ((3 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left hR_ge34 (by positivity)).trans h1
      have h3 : (2 * (N : ℝ) + 2) / ((3 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) ≤
          (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hmul_rp : (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) * ((3 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) =
            (9 / 8 : ℝ) * (2 * (N : ℝ)) := by
          rw [show (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) * ((3 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) =
            (9 / 8 : ℝ) * ((2 * (N : ℝ)) ^ (2 / 3 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ)) by ring,
            ← Real.rpow_add h2N_pos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
        rw [hmul_rp]
        have : (16 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 16 ≤ 2 * N)
        linarith
      exact_mod_cast (show ((p₁ * p₂ : ℕ) : ℝ) ≤ (U_m : ℝ) by push_cast; linarith)
    exact Finset.mem_Ioc.mpr ⟨hlo, hhi_m⟩
  -- Verify all hypotheses of `stage2E_block_A_sub_B_bound` for `M3`!
  have hI_card : (I.card : ℝ) ≤ (2 * (N : ℝ)) ^ (43 / 10000 : ℝ) := by
    have hJm_le : (J_m : ℝ) ≤ 10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
      have hU_le_2N : (U_m : ℝ) ≤ 2 * (N : ℝ) := by
        have h1 : 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ 2 * (N : ℝ) := by
          have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
            (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
          calc 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = 2 * (N : ℝ) := by rw [← Real.rpow_add h2N_pos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
        exact hUm_le.trans h1
      have hlogU : Real.log (U_m : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (hLm_pos.trans hLm_le_Um)) hU_le_2N
      have h4η : 4 / η = 4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) := by
        dsimp [η]; rw [div_eq_mul_inv, ← Real.rpow_neg h2N_pos.le]; congr 2; norm_num
      have h1_le : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2N1 (by norm_num)) hlog1
      calc (J_m : ℝ) ≤ (4 / η) * (Real.log (U_m : ℝ) + 1) + 4 := hgeo.2.2.2.2.1
        _ ≤ (4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) + 4 := by rw [h4η]; gcongr
        _ ≤ 10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by linarith
    have hK_le' : (K : ℝ) ≤ 300 * (Real.log (2 * (N : ℝ)) + 1) := by linarith
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
    calc (K : ℝ) * (J_m : ℝ)
        ≤ (300 * (Real.log (2 * (N : ℝ)) + 1)) * (10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) := by gcongr
      _ = (3000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) := by ring
      _ ≤ (10000 * (Real.log (2 * (N : ℝ)) + 1) ^ 3) * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) := by
          have h1 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 3 := pow_le_pow_right₀ hlog1 (by norm_num)
          have h2 : 3000 * (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ 10000 * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
            linarith [show (0 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 by positivity]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (22 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (43 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
  have hblk : ∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧ (A_hi b : ℝ) ≤ (1 + η) * (A_lo b : ℝ) ∧
      (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
      z_chen N - 1 ≤ P3_lo b ∧
      (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
      (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q) := by
    intro b _
    have hgb := hgeo.2.2.2.1 b.2
    have hgb1 := hgeo.2.2.2.1 (b.2 + 1)
    have hRz : z_chen N - 1 ≤ P3_lo b := by
      have hz_le_R : z_chen N ≤ R := by
        have hz : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
          have h2 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (5 / 24 : ℝ) :=
            (by norm_num : (4 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
          have h3 : 4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
            calc 4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (5 / 24 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by gcongr
              _ = (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
          have h4 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
          linarith
        exact_mod_cast (hz.trans (h1.trans hR_ge))
      exact (Nat.sub_le _ _).trans (hz_le_R.trans (le_max_left _ _))
    refine ⟨hLm_pos.trans hgb.1, hgeo.2.2.1 (Nat.le_succ _), hgb.2.2,
      (by exact_mod_cast hgb1.2.1 : (A_hi b : ℝ) ≤ (U_m : ℝ)).trans hUm_le,
      hLm_ge.trans (by exact_mod_cast hgb.1), hRz, ?_, ?_⟩
    · intro m; dsimp [α, ChenBridge.chen10_e3_a]; split_ifs <;> norm_num
    · intro m hne; dsimp [α] at hne
      split_ifs at hne with hm; swap; · exact absurd rfl hne
      refine ⟨hm.1, hm.2, fun q hqm hqp => ?_⟩
      dsimp [ChenBridge.chen10_e3_a] at hne
      split_ifs at hne with he; swap; · exact absurd rfl hne
      rcases he with ⟨p₁, p₂, hp₁, hp₂, hp1z, _, hV, _, rfl⟩
      rw [← z_chen_eq_chen10_z] at hp1z
      have hR_le_V : R ≤ ChenBridge.chen10_e3_V R b.1 := by
        dsimp [ChenBridge.chen10_e3_V]
        exact Nat.le_floor (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
      have hz_le_R : z_chen N ≤ R := by
        have hz : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
          have h2 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (5 / 24 : ℝ) :=
            (by norm_num : (4 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
          have h3 : 4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
            calc 4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (2 * (N : ℝ)) ^ (5 / 24 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by gcongr
              _ = (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
          have h4 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
          linarith
        exact_mod_cast (hz.trans (h1.trans hR_ge))
      have hz_le_p2 : z_chen N ≤ p₂ := hz_le_R.trans (hR_le_V.trans hV.le)
      rcases hqp.dvd_mul.mp hqm with hq1 | hq2
      · rwa [(Nat.prime_dvd_prime_iff_eq hqp hp₁).mp hq1]
      · rwa [(Nat.prime_dvd_prime_iff_eq hqp hp₂).mp hq2]
  have hU2N : U_m ≤ 2 * N := by
    have h1 : 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ 2 * (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      calc 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by gcongr
        _ = 2 * (N : ℝ) := by rw [← Real.rpow_add h2N_pos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
    exact_mod_cast (hUm_le.trans h1)
  have hsub_m : Finset.Ioc L_m U_m ⊆ Finset.Ioc 0 (2 * N) := fun m hm =>
    Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2.trans hU2N⟩
  have hT_eq : ∀ p ∈ hiI N, p ≡ c [MOD 18] →
      T_M3 N c p = (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
        if ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ m * p₃ = (p + 2) / sOf c then α b m else 0) + 0 := by
    intro p hp hpc
    rw [add_zero]
    have hp_le : p ≤ 2 * N := (Finset.mem_Ioc.mp hp).2
    have hsp := (sOf_c_props c hc p hpc).1
    dsimp only [T_M3, I]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hRHS_eq : (∑ j ∈ Finset.range J_m, ∑ m ∈ Finset.Ioc (A_lo (k, j)) (A_hi (k, j)),
          if ∃ p₃, Nat.Prime p₃ ∧ P3_lo (k, j) < p₃ ∧ m * p₃ = (p + 2) / sOf c then α (k, j) m else 0) =
        ∑ m ∈ Finset.Ioc L_m U_m,
          if ∃ p₃, Nat.Prime p₃ ∧ M3_p3_lo N k < p₃ ∧ m * p₃ = (p + 2) / sOf c then
            ChenBridge.chen10_e3_a (2 * N) k m
          else 0 := by
      have h1 : ∀ j ∈ Finset.range J_m,
          (∑ m ∈ Finset.Ioc (A_lo (k, j)) (A_hi (k, j)),
            if ∃ p₃, Nat.Prime p₃ ∧ P3_lo (k, j) < p₃ ∧ m * p₃ = (p + 2) / sOf c then α (k, j) m else 0) =
          ∑ m ∈ Finset.Ioc (geo_pt L_m U_m η j) (geo_pt L_m U_m η (j + 1)),
            if ∃ p₃, Nat.Prime p₃ ∧ M3_p3_lo N k < p₃ ∧ m * p₃ = (p + 2) / sOf c then
              ChenBridge.chen10_e3_a (2 * N) k m
            else 0 := fun j _ => Finset.sum_congr rfl fun m hm => by
        dsimp [α, A_lo, A_hi, P3_lo]; rw [if_pos (Finset.mem_Ioc.mp hm)]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion hgeo.2.2.2.2.2.2, ← hgeo.2.2.2.2.2.1]
    rw [hRHS_eq, ← Finset.sum_subset hsub_m]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 := Finset.mem_Ioc.mp hm
      have hm_ge2 : 2 ≤ m := by
        have h2 : (2 : ℝ) ≤ (L_m : ℝ) := (by norm_num : (2 : ℝ) ≤ 100).trans
          ((hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))).trans hLm_ge)
        have : 2 ≤ L_m := by exact_mod_cast h2
        omega
      by_cases hex : ∃ p₃, Nat.Prime p₃ ∧ M3_p3_lo N k < p₃ ∧ m * p₃ = (p + 2) / sOf c
      · rcases hex with ⟨p₃, hp₃, hlo3, heq3⟩
        rw [if_pos ⟨p₃, hp₃, hlo3, heq3⟩]
        let n₀ := sOf c * p₃
        have hmn0 : m * n₀ = p + 2 := by
          dsimp [n₀]; rw [← mul_assoc, mul_comm m (sOf c), mul_assoc, heq3]; exact hsp.symm
        have hn0_mem : n₀ ∈ Finset.Ioc 0 (2 * N) := by
          refine Finset.mem_Ioc.mpr ⟨Nat.mul_pos hsOf_pos hp₃.pos, ?_⟩
          have : 2 * n₀ ≤ p + 2 := (Nat.mul_le_mul_right n₀ hm_ge2).trans hmn0.le
          omega
        rw [Finset.sum_eq_single n₀]
        · rw [if_pos hmn0]
          have hb1 : ChenBridge.chen10_e3_b (2 * N) c k n₀ = 1 := by
            dsimp [ChenBridge.chen10_e3_b, n₀]
            rw [if_pos ⟨dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left _ hsOf_pos],
              by rwa [Nat.mul_div_cancel_left _ hsOf_pos]⟩]
          rw [hb1, mul_one]
        · intro n _ hne; rw [if_neg]; intro h; exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (h.trans hmn0.symm))
        · intro hnot; exact absurd hn0_mem hnot
      · rw [if_neg hex]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hmn : m * n = p + 2
        · rw [if_pos hmn]
          have hb0 : ChenBridge.chen10_e3_b (2 * N) c k n = 0 := by
            dsimp [ChenBridge.chen10_e3_b]; rw [if_neg]
            rintro ⟨hsdn, hprn, hlon⟩
            apply hex; refine ⟨n / sOf c, hprn, hlon, ?_⟩
            have h1 : sOf c * (m * (n / sOf c)) = sOf c * ((p + 2) / sOf c) := by
              rw [mul_left_comm, Nat.mul_div_cancel' hsdn, hmn]; exact hsp
            exact Nat.eq_of_mul_eq_mul_left hsOf_pos h1
          rw [hb0, mul_zero]
        · rw [if_neg hmn]
    · intro m hm hnot
      refine Finset.sum_eq_zero fun n hn => ?_
      by_cases hmn : m * n = p + 2
      · rw [if_pos hmn]
        by_cases ha : ChenBridge.chen10_e3_a (2 * N) k m = 1
        · by_cases hb : ChenBridge.chen10_e3_b (2 * N) c k n = 1
          · exfalso; apply hnot
            dsimp [ChenBridge.chen10_e3_b] at hb
            split_ifs at hb with hbc; swap; · norm_num at hb
            have hmul_lt : m * M3_p3_lo N k < 2 * N + 2 := by
              have h1 : m * M3_p3_lo N k < m * (n / sOf c) :=
                Nat.mul_lt_mul_of_pos_left hbc.2.2 (Finset.mem_Ioc.mp hm).1
              have h2 : m * (n / sOf c) ≤ m * n := Nat.mul_le_mul_left m (Nat.div_le_self _ _)
              omega
            exact hm_in_Ioc k m ha hmul_lt
          · have hb0 : ChenBridge.chen10_e3_b (2 * N) c k n = 0 := by
              dsimp [ChenBridge.chen10_e3_b] at hb ⊢; split_ifs at hb ⊢ <;> [exact absurd rfl hb; rfl]
            rw [hb0, mul_zero]
        · have ha0 : ChenBridge.chen10_e3_a (2 * N) k m = 0 := by
            dsimp [ChenBridge.chen10_e3_a] at ha ⊢; split_ifs at ha ⊢ <;> [exact absurd rfl ha; rfl]
          rw [ha0, zero_mul]
      · rw [if_neg hmn]
  have hw_eq : ∀ p ∈ hiI N,
      w_M3_sm N c p = (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
        if P3_lo b < (p + 2) / (sOf c * m) then
          α b m / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
        else 0) + 0 := by
    intro p hp
    rw [add_zero]
    have hp_le : p ≤ 2 * N := (Finset.mem_Ioc.mp hp).2
    dsimp only [w_M3_sm, I]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hRHS_eq : (∑ j ∈ Finset.range J_m, ∑ m ∈ Finset.Ioc (A_lo (k, j)) (A_hi (k, j)),
          if P3_lo (k, j) < (p + 2) / (sOf c * m) then
            α (k, j) m / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
          else 0) =
        ∑ m ∈ Finset.Ioc L_m U_m,
          if M3_p3_lo N k < (p + 2) / (sOf c * m) then
            ChenBridge.chen10_e3_a (2 * N) k m / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
          else 0 := by
      have h1 : ∀ j ∈ Finset.range J_m,
          (∑ m ∈ Finset.Ioc (A_lo (k, j)) (A_hi (k, j)),
            if P3_lo (k, j) < (p + 2) / (sOf c * m) then
              α (k, j) m / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
            else 0) =
          ∑ m ∈ Finset.Ioc (geo_pt L_m U_m η j) (geo_pt L_m U_m η (j + 1)),
            if M3_p3_lo N k < (p + 2) / (sOf c * m) then
              ChenBridge.chen10_e3_a (2 * N) k m / ((m : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * m : ℕ) : ℝ)))
            else 0 := fun j _ => Finset.sum_congr rfl fun m hm => by
        dsimp [α, A_lo, A_hi, P3_lo]; rw [if_pos (Finset.mem_Ioc.mp hm)]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion hgeo.2.2.2.2.2.2, ← hgeo.2.2.2.2.2.1]
    rw [hRHS_eq, ← Finset.sum_subset hsub_m]
    · refine Finset.sum_congr rfl fun m _ => ?_
      by_cases ha : ChenBridge.chen10_e3_a (2 * N) k m = 1
      · by_cases hlt : M3_p3_lo N k < (p + 2) / (sOf c * m)
        · rw [if_pos ⟨ha, hlt⟩, if_pos hlt, ha]; push_cast; rfl
        · rw [if_neg (fun h => hlt h.2), if_neg hlt]
      · have ha0 : ChenBridge.chen10_e3_a (2 * N) k m = 0 := by
          dsimp [ChenBridge.chen10_e3_a] at ha ⊢; split_ifs at ha ⊢ <;> [exact absurd rfl ha; rfl]
        rw [if_neg (fun h => ha h.1), ha0]; split_ifs <;> simp
    · intro m hm hnot
      rw [if_neg]; rintro ⟨ha, hlt⟩; apply hnot
      have hm_pos : 0 < m := (Finset.mem_Ioc.mp hm).1
      have hmul_lt : m * M3_p3_lo N k < 2 * N + 2 := by
        have h1 : (sOf c * m) * M3_p3_lo N k < p + 2 := by
          have hle := (Nat.mul_le_mul_left (sOf c * m) hlt).trans (Nat.mul_div_le (p + 2) (sOf c * m))
          have hpos : 0 < sOf c * m := Nat.mul_pos hsOf_pos hm_pos
          nlinarith
        have h2 : m * M3_p3_lo N k ≤ (sOf c * m) * M3_p3_lo N k :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left m hsOf_pos)
        omega
      exact hm_in_Ioc k m ha hmul_lt
  -- Sum over `b ∈ I` reduces to a single sum over `m ∈ Ioc L_m U_m` with weight `≤ 1` by `ha_uniq`!
  have hsum_k_le1 : ∀ m : ℕ, ∑ k ∈ Finset.range K, ChenBridge.chen10_e3_a (2 * N) k m ≤ 1 := fun m => by
    by_cases hex : ∃ k ∈ Finset.range K, ChenBridge.chen10_e3_a (2 * N) k m ≠ 0
    · rcases hex with ⟨k₀, hk₀, hne⟩
      rw [Finset.sum_eq_single k₀]
      · dsimp [ChenBridge.chen10_e3_a]; split_ifs <;> norm_num
      · intro k _ hkne; by_contra h0; exact hkne (ha_uniq m k k₀ h0 hne)
      · intro hnot; exact absurd hk₀ hnot
    · push Not at hex; rw [Finset.sum_eq_zero hex]; norm_num
  have hsum_I_le : ∀ f : ℕ → ℝ, (∀ m, 0 ≤ f m) →
      ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m * f m ≤ ∑ m ∈ Finset.Ioc L_m U_m, f m := by
    intro f hf
    dsimp only [I]; rw [Finset.sum_product]
    have h1 : ∀ k ∈ Finset.range K,
        (∑ j ∈ Finset.range J_m, ∑ m ∈ Finset.Ioc (A_lo (k, j)) (A_hi (k, j)), α (k, j) m * f m) =
        ∑ m ∈ Finset.Ioc L_m U_m, ChenBridge.chen10_e3_a (2 * N) k m * f m := fun k _ => by
      have h2 : ∀ j ∈ Finset.range J_m,
          (∑ m ∈ Finset.Ioc (A_lo (k, j)) (A_hi (k, j)), α (k, j) m * f m) =
          ∑ m ∈ Finset.Ioc (geo_pt L_m U_m η j) (geo_pt L_m U_m η (j + 1)),
            ChenBridge.chen10_e3_a (2 * N) k m * f m := fun j _ => Finset.sum_congr rfl fun m hm => by
        dsimp [α, A_lo, A_hi]; rw [if_pos (Finset.mem_Ioc.mp hm)]
      rw [Finset.sum_congr rfl h2, ← Finset.sum_biUnion hgeo.2.2.2.2.2.2, ← hgeo.2.2.2.2.2.1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (hsum_k_le1 m) (hf m)).trans_eq (one_mul _)
  have hsum_inv : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ)) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := by
    have h1 := hsum_I_le (fun m => 1 / (m : ℝ)) (fun m => by positivity)
    have heq : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m / (m : ℝ)) =
        ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m * (1 / (m : ℝ)) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
    rw [heq]
    calc _ ≤ ∑ m ∈ Finset.Ioc L_m U_m, (1 : ℝ) / (m : ℝ) := h1
      _ ≤ ∑ m ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm).1; omega, (Finset.mem_Ioc.mp hm).2.trans hU2N⟩) (fun _ _ _ => by positivity)
      _ ≤ Real.log (2 * (N : ℝ)) + 1 := by
          have h1 := sum_inv_Icc_le (2 * N)
          rw [h2N_cast, max_eq_right h2N1] at h1; exact h1
      _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := le_self_pow₀ hlog1 (by decide)
  have hsum_tot : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m) ≤ (2 * (N : ℝ)) ^ (67 / 100 : ℝ) := by
    have h1 := hsum_I_le (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    simp only [mul_one] at h1
    calc _ ≤ ∑ _m ∈ Finset.Ioc L_m U_m, (1 : ℝ) := h1
      _ ≤ (U_m : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          exact_mod_cast Nat.sub_le U_m L_m
      _ ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := hUm_le
      _ ≤ (2 * (N : ℝ)) ^ (1 / 300 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
          gcongr
          exact (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      _ = (2 * (N : ℝ)) ^ (67 / 100 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hdiv_sum : ∀ y, 1 ≤ y → y ≤ 2 * N + 2 → ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b),
      (if m ∣ y then α b m else 0) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (y.divisors.card : ℝ) := by
    intro y hy1 _
    have h1 := hsum_I_le (fun m => if m ∣ y then (1 : ℝ) else 0) (fun m => by split_ifs <;> norm_num)
    have heq : (∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), if m ∣ y then α b m else 0) =
        ∑ b ∈ I, ∑ m ∈ Finset.Ioc (A_lo b) (A_hi b), α b m * (if m ∣ y then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [heq]
    calc _ ≤ ∑ m ∈ Finset.Ioc L_m U_m, (if m ∣ y then (1 : ℝ) else 0) := h1
      _ = (((Finset.Ioc L_m U_m).filter (· ∣ y)).card : ℝ) := by rw [Finset.sum_boole]
      _ ≤ (y.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun m hm => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2, by omega⟩
      _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (y.divisors.card : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hlog1)
  have hAB_app := hAB c hc q₀ a θ hq0_pos hq0_le hθ_bd (ℕ × ℕ) I A_lo A_hi P3_lo α
    (T_M3 N c) (w_M3_sm N c) (fun _ => 0) (fun _ => 0)
    hI_card hblk hT_eq hw_eq hsum_inv hsum_tot hdiv_sum
    (by simp; positivity) (by simp; positivity)
  have hBC_app := hBC c hc q₀ a (θ - (a : ℝ) / (q₀ : ℝ)) hq0_pos hq0_le
  have hCD_app := hCD c hc q₀ a θ hq0_pos hq0_le hθ_bd
  -- Combine `A - B`, `B - C`, `C - D` via `M3_win_eq_aux` and `M3_core_eq`!
  rw [M3_win_eq_aux N c θ hsub]
  have hdiff_eq :
      (∑ p ∈ hiI N,
        if p ≡ c [MOD 18] then
          ((M3_core N c p -
            R_M3_main N * w_M3_sm N c p * B_U N p *
              (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)) : ℝ) : ℂ) *
            Ex (θ * (p : ℝ))
        else 0) =
      (∑ p ∈ hiI N, if p ≡ c [MOD 18] then ((T_M3 N c p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
      ((R_M3_main N : ℂ) * ∑ p ∈ hiI N,
        if p ≡ c [MOD 18] then ((w_M3_sm N c p * B_U N p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpc : p ≡ c [MOD 18]
    · simp only [hpc, ↓reduceIte, M3_core_eq, G_tw]; push_cast; ring
    · simp [hpc]
  rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  rw [abs_of_nonneg (mul_nonneg hlog_nn hmn_nn)]
  have hinner_le : ‖(∑ p ∈ hiI N, if p ≡ c [MOD 18] then ((T_M3 N c p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
        ((R_M3_main N : ℂ) * ∑ p ∈ hiI N,
          if p ≡ c [MOD 18] then ((w_M3_sm N c p * B_U N p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
      3 * (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) := by
    have htri : ∀ x y z w : ℂ, ‖x - w‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - w‖ := fun x y z w => by
      calc ‖x - w‖ = ‖(x - y) + (y - z) + (z - w)‖ := by ring_nf
        _ ≤ ‖(x - y) + (y - z)‖ + ‖z - w‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - w‖ := add_le_add (norm_add_le _ _) le_rfl
    have hr1 : (2 * (N : ℝ)) ^ (1 - 1 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hr2 : (2 * (N : ℝ)) ^ (1 - 10 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have htri' := (htri _ _ _ _).trans (add_le_add (add_le_add hAB_app hBC_app) hCD_app)
    linarith [htri', hr1, hr2]
  have hmn_le : modelNorm5 (z_chen N - 1) ≤ (Cm + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
    have hz_le : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hz : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hp1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
      rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith
    have hm1 := (hCm (z_chen N - 1) (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hz_le) hCm_pos.le)
    nlinarith [hm1, hCm_pos.le, hlog_nn]
  have hpref : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * 3 ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    calc Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * 3
        ≤ (Real.log (2 * (N : ℝ)) + 1) * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) * 3 := by gcongr; linarith
      _ = 3 * (Cm + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      _ ≤ 10000 * (Cm + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by gcongr; linarith [hCm_pos]
      _ ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := hlog2N
  calc (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) * ‖_‖
      ≤ (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) * (3 * (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ)) := by gcongr
    _ = (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * 3) * (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) := by ring
    _ ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) := by gcongr
    _ = (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
    _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)

lemma stage2_M3_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => M3_sieved N c p - Surr_M3 N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ) := by
  have hrp2 := rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10000000)
  filter_upwards [M3_sieved_major_bound inps exps, M3_sieved_minor_bound exps,
      Surr_M3_minor_bound exps inps, hrp2, eventually_ge_atTop 10] with
      N hmaj hmin1 hmin2 h4 hN10 c hc θ
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  by_cases hM : ChenBridge.IsMajorArc N θ
  · exact (hmaj c hc θ hM).trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  · have hsub : realFourier (winI N) (fun p => M3_sieved N c p - Surr_M3 N c p) θ =
        realFourier (winI N) (M3_sieved N c) θ - realFourier (winI N) (Surr_M3 N c) θ := by
      simp only [realFourier, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by push_cast; ring
    rw [hsub]
    calc ‖realFourier (winI N) (M3_sieved N c) θ - realFourier (winI N) (Surr_M3 N c) θ‖
        ≤ ‖realFourier (winI N) (M3_sieved N c) θ‖ + ‖realFourier (winI N) (Surr_M3 N c) θ‖ := norm_sub_le _ _
      _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) + (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := add_le_add
            (hmin1 c hc θ hM) (hmin2 c hc θ hM)
      _ = 2 * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by gcongr; linarith
      _ = (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 1; ring

set_option maxHeartbeats 2400000 in
private lemma tail_sieved_major_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ, ChenBridge.IsMajorArc N θ →
      ‖realFourier (winI N) (fun p => tailSplit_sieved N c p - Surr_tail N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := modelNorm5_le_of_mertens
  have hlog2 := log_le_rpow_ev (10000 * (Cm + 1)) 2 (1 / 1000000 : ℝ) (by norm_num)
  have hlog3 := log_le_rpow_ev (10000 : ℝ) 3 (1 / 10000 : ℝ) (by norm_num)
  have hrp1 := rpow_ev_ge_2c (100 : ℝ) (by norm_num : (0 : ℝ) < 1 / 1000)
  filter_upwards [stage2E_block_A_sub_B_bound inps exps,
      stage2E_B_sub_C_bound w_tail_sm w_tail_sm_props,
      stage2E_C_sub_D_bound inps exps w_tail_sm w_tail_sm_props,
      hiI_bounds_ev, hiI_subset_winI, Y_mid_ge_five_and_le_z,
      hlog2, hlog3, hrp1, eventually_ge_atTop 1000] with
      N hAB hBC hCD hhi hsub ⟨hY5, hYz, hz16⟩ hlog2N hlog3N hrp1N hN1000 c hc θ hmaj
  rcases hmaj with ⟨q₀, a, hq0_pos, hq0_le, _, hθ_bd⟩
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg h2N1
  have hlog1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by linarith
  have h2N_cast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hsOf_cases : sOf c = 1 ∨ sOf c = 3 := by
    dsimp [sOf]; rcases Nat.mod_lt c (by decide : 0 < 3) with _; split_ifs <;> simp
  have hsOf_pos : 0 < sOf c := by rcases hsOf_cases with h | h <;> omega
  let η : ℝ := (2 * (N : ℝ)) ^ (-21 / 10000 : ℝ)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le1 : η ≤ 1 := by dsimp [η]; exact Real.rpow_le_one_of_one_le_of_nonpos h2N1 (by norm_num)
  have h4η : 4 / η = 4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) := by
    dsimp [η]; rw [div_eq_mul_inv, ← Real.rpow_neg h2N_pos.le]; congr 2; norm_num
  -- 1. Geometric partition for `p₂ ∈ Ioc (z_chen N - 1) (Nat.sqrt (2 * N + 2))`
  let L_p2 := z_chen N - 1
  let U_p2 := Nat.sqrt (2 * N + 2)
  have hz_ge : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (z_chen N : ℝ) := Nat.le_ceil _
  have hLp2_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (L_p2 : ℝ) := by
    dsimp [L_p2]; rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp
    have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
    linarith
  have hLp2_pos : 1 ≤ L_p2 := by dsimp [L_p2]; omega
  have hLp2_le_Up2 : L_p2 ≤ U_p2 := by
    have h1 : (z_chen N : ℝ) ^ 2 ≤ 2 * (N : ℝ) + 2 := by
      have hz_ub : (z_chen N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
        have h1 : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := by
          dsimp [z_chen]; exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ))).le
        have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
        linarith
      calc (z_chen N : ℝ) ^ 2 ≤ (2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)) ^ 2 := by gcongr
        _ = 4 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le]; norm_num
        _ ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := by
            gcongr; exact (by norm_num : (4 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
        _ = (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
        _ ≤ 2 * (N : ℝ) := (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
        _ ≤ 2 * (N : ℝ) + 2 := by linarith
    have h2 : L_p2 * L_p2 ≤ 2 * N + 2 := by
      have : (L_p2 : ℝ) ^ 2 ≤ 2 * (N : ℝ) + 2 := (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le (z_chen N) 1) 2).trans h1
      exact_mod_cast (by simpa [sq] using this : ((L_p2 * L_p2 : ℕ) : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ))
    exact Nat.le_sqrt.mpr h2
  have hLp2_η : 4 / η ≤ (L_p2 : ℝ) := by
    rw [h4η]
    have h8 : (8 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by linarith [hrp1N]
    calc 4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)
        = (1 / 2 : ℝ) * (8 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (31 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
      _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
      _ ≤ (L_p2 : ℝ) := hLp2_ge
  have hgeo_p2 := geo_partition_Ioc L_p2 U_p2 η hLp2_pos hLp2_le_Up2 hη_pos hη_le1 hLp2_η
  -- 2. Geometric partition for `a = m * p₂ ∈ Ioc L_a U_a`
  let L_a := Nat.ceil ((2 * (N : ℝ)) ^ (1 / 10 : ℝ))
  let U_a := Nat.floor (2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ))
  have hLa_ge : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (L_a : ℝ) := Nat.le_ceil _
  have hLa_le : (L_a : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ))).le
    have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
    linarith
  have hUa_le : (U_a : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hUa_ge : (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (U_a : ℝ) := by
    have h1 := Nat.lt_floor_add_one (2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ))
    have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
    linarith
  have hLa_pos : 1 ≤ L_a := Nat.ceil_pos.mpr (by positivity)
  have hLa_le_Ua : L_a ≤ U_a := by
    have h1 : (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * 2 ≤ (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 2 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      calc (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * 2 ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
        _ = (2 * (N : ℝ)) ^ (6 / 10 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
        _ ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
        _ ≤ (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by linarith [show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) by positivity]
    exact_mod_cast (show (L_a : ℝ) ≤ (U_a : ℝ) by linarith)
  have hLa_η : 4 / η ≤ (L_a : ℝ) := by
    rw [h4η]
    have h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) := by linarith [hrp1N]
    calc 4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)
        ≤ (2 * (N : ℝ)) ^ (1 / 1000 : ℝ) * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (31 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
      _ ≤ (L_a : ℝ) := hLa_ge
  have hgeo_a := geo_partition_Ioc L_a U_a η hLa_pos hLa_le_Ua hη_pos hη_le1 hLa_η
  let J_p2 := geo_J L_p2 U_p2 η
  let J_a := geo_J L_a U_a η
  let I : Finset (ℕ × ℕ) := Finset.range J_p2 ×ˢ Finset.range J_a
  let P2_lo : ℕ → ℕ := geo_pt L_p2 U_p2 η
  let P2_hi : ℕ → ℕ := fun i => geo_pt L_p2 U_p2 η (i + 1)
  let A_lo : ℕ × ℕ → ℕ := fun b => geo_pt L_a U_a η b.2
  let A_hi : ℕ × ℕ → ℕ := fun b => geo_pt L_a U_a η (b.2 + 1)
  let P3_lo : ℕ × ℕ → ℕ := fun b => P2_hi b.1
  let α : ℕ × ℕ → ℕ → ℝ := fun b a' =>
    if A_lo b < a' ∧ a' ≤ A_hi b then
      ∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo b.1 < p₂ ∧ p₂ ≤ P2_hi b.1),
        if m * p₂ = a' then (1 : ℝ) else 0
    else 0
  let T_rem : ℕ → ℝ := fun p =>
    ∑ i ∈ Finset.range J_p2, ∑ m ∈ tail_m_set N,
      ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
        if ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ p₃ ≤ P2_hi i ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0
  let w_rem : ℕ → ℝ := fun p =>
    ∑ i ∈ Finset.range J_p2, ∑ m ∈ tail_m_set N,
      ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
        if p₂ < (p + 2) / (sOf c * (m * p₂)) ∧ (p + 2) / (sOf c * (m * p₂)) ≤ P2_hi i then
          1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
        else 0
  have hUa_2N : U_a ≤ 2 * N := by
    have h1 : 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ 2 * (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      calc 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by gcongr
        _ = 2 * (N : ℝ) := by rw [← Real.rpow_add h2N_pos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
    exact_mod_cast (hUa_le.trans h1)
  -- Key range: every `(m, p₂)` in `tail_m_set × tail_p2_set` with `m * p₂ * p₂ < 2N + 2` has `m * p₂ ∈ Ioc L_a U_a`
  have hmp2_in_Ioc : ∀ m ∈ tail_m_set N, ∀ p₂ ∈ tail_p2_set N, m * p₂ ^ 2 < 2 * N + 2 →
      m * p₂ ∈ Finset.Ioc L_a U_a := by
    intro m hm p₂ hp₂ hsq_lt
    have hm1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
    have hp2_1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp₂).1
    have hPcut_ge : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ (ChenBridge.P_cut_chen N : ℝ) := by
      dsimp [ChenBridge.P_cut_chen]; try rw [h2N_cast]
      have h1 := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))
      have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      linarith
    have hlo : L_a < m * p₂ := by
      have hm_r : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ (m : ℝ) :=
        hPcut_ge.trans (by exact_mod_cast hm1.1.le)
      have hp2_r : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (p₂ : ℝ) := hz_ge.trans (by exact_mod_cast hp2_1.1)
      have h1 : 2 * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) < (m : ℝ) * (p₂ : ℝ) := by
        have h4 : (4 : ℝ) < (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by
          have := hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)); linarith
        calc 2 * (2 * (N : ℝ)) ^ (1 / 10 : ℝ)
            < ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) := by nlinarith
          _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 10 : ℝ) := by
              rw [show ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ) =
                (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 10 : ℝ)) by ring,
                ← Real.rpow_add h2N_pos]; congr 2; norm_num
          _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 + 1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
          _ = ((1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ)) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
              rw [Real.rpow_add h2N_pos]; ring
          _ ≤ (m : ℝ) * (p₂ : ℝ) := by gcongr
      exact_mod_cast (show (L_a : ℝ) < ((m * p₂ : ℕ) : ℝ) by push_cast; linarith)
    have hhi_a : m * p₂ ≤ U_a := by
      have hm_le : (m : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
        have h1 : (m : ℝ) ≤ (ChenBridge.chen10_root (2 * N) : ℝ) := by exact_mod_cast hm1.2
        have h2 : (ChenBridge.chen10_root (2 * N) : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) := by
          dsimp [ChenBridge.chen10_root]; rw [h2N_cast]; exact Nat.floor_le (by positivity)
        exact h1.trans h2
      have hsq_r : ((m * p₂ : ℕ) : ℝ) ^ 2 ≤ (9 / 4 : ℝ) * ((2 * (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 2 := by
        have h1 : (m : ℝ) * (p₂ : ℝ) ^ 2 ≤ 2 * (N : ℝ) + 2 := by exact_mod_cast hsq_lt.le
        have h2N2 : 2 * (N : ℝ) + 2 ≤ (9 / 4 : ℝ) * (2 * (N : ℝ)) := by
          have : (16 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 16 ≤ 2 * N)
          linarith
        have hrp_sq : ((2 * (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 2 = (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) := by
          calc ((2 * (N : ℝ)) ^ (2 / 3 : ℝ)) ^ 2
              = (2 * (N : ℝ)) ^ ((2 / 3 : ℝ) * 2) := by
                  rw [← Real.rpow_natCast ((2 * (N : ℝ)) ^ _), ← Real.rpow_mul h2N_pos.le]; norm_num
            _ = (2 * (N : ℝ)) ^ (1 / 3 + 1 : ℝ) := by norm_num
            _ = (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ)) := by rw [Real.rpow_add h2N_pos, Real.rpow_one]
        rw [hrp_sq]
        calc ((m * p₂ : ℕ) : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) * (p₂ : ℝ) ^ 2) := by push_cast; ring
          _ ≤ (2 * (N : ℝ)) ^ (1 / 3 : ℝ) * ((9 / 4 : ℝ) * (2 * (N : ℝ))) :=
              mul_le_mul hm_le (h1.trans h2N2) (by positivity) (by positivity)
          _ = (9 / 4 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 3 : ℝ) * (2 * (N : ℝ))) := by ring
      have hmp2_le : ((m * p₂ : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ ((m * p₂ : ℕ) : ℝ) by positivity,
          show (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (2 / 3 : ℝ) by positivity]
      exact_mod_cast (hmp2_le.trans hUa_ge)
    exact Finset.mem_Ioc.mpr ⟨hlo, hhi_a⟩
  -- Key prime-pair multiplicity: for any `a'`, at most 2 pairs `(m, p₂)` of primes satisfy `m * p₂ = a'`
  have hpair_le2 : ∀ a' : ℕ,
      (∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, if m * p₂ = a' then (1 : ℝ) else 0) ≤ 2 := by
    intro a'
    by_cases hex : ∃ m₀ ∈ tail_m_set N, ∃ p₀ ∈ tail_p2_set N, m₀ * p₀ = a'
    · rcases hex with ⟨m₀, hm₀, p₀, hp₀, heq0⟩
      have hm0_pr : Nat.Prime m₀ := (Finset.mem_filter.mp hm₀).2
      have hp0_pr : Nat.Prime p₀ := (Finset.mem_filter.mp hp₀).2
      have hsub2 : ∀ m ∈ tail_m_set N, (∑ p₂ ∈ tail_p2_set N, if m * p₂ = a' then (1 : ℝ) else 0) ≤
          if m = m₀ ∨ m = p₀ then (1 : ℝ) else 0 := by
        intro m hm
        have hm_pr : Nat.Prime m := (Finset.mem_filter.mp hm).2
        by_cases hmp : ∃ p₂ ∈ tail_p2_set N, m * p₂ = a'
        · rcases hmp with ⟨p₂, hp₂, heq⟩
          have hm_dvd : m ∣ m₀ * p₀ := ⟨p₂, by linarith⟩
          have hor : m = m₀ ∨ m = p₀ := by
            rcases hm_pr.dvd_mul.mp hm_dvd with h | h
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hm_pr hm0_pr).mp h)
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hm_pr hp0_pr).mp h)
          rw [if_pos hor, Finset.sum_eq_single p₂]
          · rw [if_pos heq]
          · intro q _ hne; rw [if_neg]; intro h; exact hne (Nat.eq_of_mul_eq_mul_left hm_pr.pos (h.trans heq.symm))
          · intro hnot; exact absurd hp₂ hnot
        · push Not at hmp
          rw [Finset.sum_eq_zero (fun p₂ hp₂ => if_neg (hmp p₂ hp₂))]; split_ifs <;> norm_num
      calc _ ≤ ∑ m ∈ tail_m_set N, (if m = m₀ ∨ m = p₀ then (1 : ℝ) else 0) := Finset.sum_le_sum hsub2
        _ = (((tail_m_set N).filter (fun m => m = m₀ ∨ m = p₀)).card : ℝ) := by rw [Finset.sum_boole]
        _ ≤ (({m₀, p₀} : Finset ℕ).card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun m hm => by
              simp only [Finset.mem_insert, Finset.mem_singleton]; exact (Finset.mem_filter.mp hm).2
        _ ≤ 2 := by exact_mod_cast Finset.card_le_two
    · push Not at hex
      rw [Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun p₂ hp₂ => if_neg (hex m hm p₂ hp₂)]
      norm_num
  -- Every `p₂ ∈ tail_p2_set N` lies in `Ioc L_p2 U_p2`, so the `i`-blocks partition `tail_p2_set N`!
  have hp2_part : ∀ (f : ℕ → ℝ),
      (∑ i ∈ Finset.range J_p2, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i), f p₂) =
      ∑ p₂ ∈ tail_p2_set N, f p₂ := by
    intro f
    have hfilt : ∀ i ∈ Finset.range J_p2,
        (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i) =
        (Finset.Ioc (P2_lo i) (P2_hi i)).filter (fun p₂ => p₂ ∈ tail_p2_set N) := fun i _ => by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ioc]; tauto
    have hdisj : (Finset.range J_p2 : Set ℕ).PairwiseDisjoint
        (fun i => (Finset.Ioc (P2_lo i) (P2_hi i)).filter (fun p₂ => p₂ ∈ tail_p2_set N)) := by
      intro i₁ hi₁ i₂ hi₂ hne; dsimp only [Function.onFun]
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hgeo_p2.2.2.2.2.2.2 hi₁ hi₂ hne)
    have hcov : tail_p2_set N = (Finset.range J_p2).biUnion
        (fun i => (Finset.Ioc (P2_lo i) (P2_hi i)).filter (fun p₂ => p₂ ∈ tail_p2_set N)) := by
      rw [← Finset.filter_biUnion, ← hgeo_p2.2.2.2.2.2.1]
      ext x; simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨fun hx => ⟨by have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1; dsimp [L_p2, U_p2]; omega, hx⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl fun i hi => by rw [hfilt i hi], ← Finset.sum_biUnion hdisj, ← hcov]
  -- Card of `I`
  have hI_card : (I.card : ℝ) ≤ (2 * (N : ℝ)) ^ (43 / 10000 : ℝ) := by
    have hJp2_le : (J_p2 : ℝ) ≤ 10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
      have hUp2_le : (U_p2 : ℝ) ≤ 2 * (N : ℝ) := by
        have : U_p2 ≤ 2 * N := by
          have := Nat.sqrt_le_self (2 * N + 2)
          have hsq : Nat.sqrt (2 * N + 2) * Nat.sqrt (2 * N + 2) ≤ 2 * N + 2 := Nat.sqrt_le _
          nlinarith
        exact_mod_cast this
      have hlogU : Real.log (U_p2 : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (hLp2_pos.trans hLp2_le_Up2)) hUp2_le
      have h1_le : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2N1 (by norm_num)) hlog1
      calc (J_p2 : ℝ) ≤ (4 / η) * (Real.log (U_p2 : ℝ) + 1) + 4 := hgeo_p2.2.2.2.2.1
        _ ≤ (4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) + 4 := by rw [h4η]; gcongr
        _ ≤ 10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by linarith
    have hJa_le : (J_a : ℝ) ≤ 10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
      have hlogU : Real.log (U_a : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (hLa_pos.trans hLa_le_Ua)) (by exact_mod_cast hUa_2N)
      have h1_le : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2N1 (by norm_num)) hlog1
      calc (J_a : ℝ) ≤ (4 / η) * (Real.log (U_a : ℝ) + 1) + 4 := hgeo_a.2.2.2.2.1
        _ ≤ (4 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) + 4 := by rw [h4η]; gcongr
        _ ≤ 10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by linarith
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.cast_mul]
    calc (J_p2 : ℝ) * (J_a : ℝ)
        ≤ (10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) *
          (10 * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) := by gcongr
      _ = (100 * (Real.log (2 * (N : ℝ)) + 1) ^ 2) *
          ((2 * (N : ℝ)) ^ (21 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (21 / 10000 : ℝ)) := by ring
      _ ≤ (10000 * (Real.log (2 * (N : ℝ)) + 1) ^ 3) * (2 * (N : ℝ)) ^ (42 / 10000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos, show (21 / 10000 : ℝ) + 21 / 10000 = 42 / 10000 by norm_num]
          have h1 : (Real.log (2 * (N : ℝ)) + 1) ^ 2 ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 3 := pow_le_pow_right₀ hlog1 (by norm_num)
          exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 by positivity]) (by positivity)
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (42 / 10000 : ℝ) := by gcongr
      _ = (2 * (N : ℝ)) ^ (43 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hblk : ∀ b ∈ I, 1 ≤ A_lo b ∧ A_lo b ≤ A_hi b ∧ (A_hi b : ℝ) ≤ (1 + η) * (A_lo b : ℝ) ∧
      (A_hi b : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) ∧
      (2 * (N : ℝ)) ^ (1 / 10 : ℝ) ≤ (A_lo b : ℝ) ∧
      z_chen N - 1 ≤ P3_lo b ∧
      (∀ m, 0 ≤ α b m ∧ α b m ≤ 2) ∧
      (∀ m, α b m ≠ 0 → A_lo b < m ∧ m ≤ A_hi b ∧ ∀ q, q ∣ m → Nat.Prime q → z_chen N ≤ q) := by
    intro b _
    have hga := hgeo_a.2.2.2.1 b.2
    have hga1 := hgeo_a.2.2.2.1 (b.2 + 1)
    have hgp := hgeo_p2.2.2.2.1 (b.1 + 1)
    refine ⟨hLa_pos.trans hga.1, hgeo_a.2.2.1 (Nat.le_succ _), hga.2.2,
      (by exact_mod_cast hga1.2.1 : (A_hi b : ℝ) ≤ (U_a : ℝ)).trans hUa_le,
      hLa_ge.trans (by exact_mod_cast hga.1), hgp.1, ?_, ?_⟩
    · intro a'; dsimp [α]; split_ifs
      · refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_⟩
        refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by split_ifs <;> norm_num)).trans (hpair_le2 a')
      · norm_num
    · intro a' hne; dsimp [α] at hne
      split_ifs at hne with ha'; swap; · exact absurd rfl hne
      refine ⟨ha'.1, ha'.2, fun q hqa hqp => ?_⟩
      have hex : ∃ m ∈ tail_m_set N, ∃ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo b.1 < p₂ ∧ p₂ ≤ P2_hi b.1),
          m * p₂ = a' := by
        by_contra hno; push Not at hno
        exact hne (Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun p₂ hp₂ => if_neg (hno m hm p₂ hp₂))
      rcases hex with ⟨m, hm, p₂, hp₂, rfl⟩
      have hm_pr := (Finset.mem_filter.mp hm).2
      have hp2_mem := (Finset.mem_filter.mp hp₂).1
      have hp2_pr := (Finset.mem_filter.mp hp2_mem).2
      have hm_z : z_chen N ≤ m := by
        have hPcut_gt_z : z_chen N ≤ ChenBridge.P_cut_chen N := by
          have hz_ub : (z_chen N : ℝ) ≤ 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := by
            dsimp [z_chen]
            have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ))).le
            have h2 : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) := Real.one_le_rpow h2N1 (by norm_num)
            linarith
          have hP_lb : (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) ≤ (ChenBridge.P_cut_chen N : ℝ) := by
            dsimp [ChenBridge.P_cut_chen]; try rw [h2N_cast]
            have h1 := Nat.lt_floor_add_one ((2 * (N : ℝ)) ^ (33268 / 100000 : ℝ))
            have h2 : (2 : ℝ) ≤ (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
              (by norm_num : (2 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
            linarith
          have hgap : 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) := by
            have h4 : (4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 10 : ℝ) :=
              (by norm_num : (4 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
            calc 2 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ) = (1 / 2 : ℝ) * (4 * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)) := by ring
              _ ≤ (1 / 2 : ℝ) * ((2 * (N : ℝ)) ^ (1 / 10 : ℝ) * (2 * (N : ℝ)) ^ (1 / 8 : ℝ)) := by gcongr
              _ = (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (9 / 40 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 2; norm_num
              _ ≤ (1 / 2 : ℝ) * (2 * (N : ℝ)) ^ (33268 / 100000 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)) (by norm_num)
          exact_mod_cast (hz_ub.trans (hgap.trans hP_lb))
        exact hPcut_gt_z.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1.le
      have hp2_z : z_chen N ≤ p₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2_mem).1).1
      rcases hqp.dvd_mul.mp hqa with h1 | h2
      · rwa [(Nat.prime_dvd_prime_iff_eq hqp hm_pr).mp h1]
      · rwa [(Nat.prime_dvd_prime_iff_eq hqp hp2_pr).mp h2]
  -- Helper: collapse `∑ b ∈ I, ∑ a' ∈ Ioc (A_lo b) (A_hi b), α b a' * F b.1 a'` into `(i, m, p₂)`!
  have hcollapse : ∀ F : ℕ → ℕ → ℝ,
      (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b), α b a' * F b.1 a') =
      ∑ i ∈ Finset.range J_p2, ∑ m ∈ tail_m_set N,
        ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
          if L_a < m * p₂ ∧ m * p₂ ≤ U_a then F i (m * p₂) else 0 := by
    intro F
    dsimp only [I]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ j ∈ Finset.range J_a,
        (∑ a' ∈ Finset.Ioc (A_lo (i, j)) (A_hi (i, j)), α (i, j) a' * F i a') =
        ∑ a' ∈ Finset.Ioc (geo_pt L_a U_a η j) (geo_pt L_a U_a η (j + 1)),
          (∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            if m * p₂ = a' then (1 : ℝ) else 0) * F i a' := fun j _ =>
      Finset.sum_congr rfl fun a' ha' => by dsimp [α, A_lo, A_hi]; rw [if_pos (Finset.mem_Ioc.mp ha')]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion hgeo_a.2.2.2.2.2.2, ← hgeo_a.2.2.2.2.2.1]
    have h2 : ∀ a' ∈ Finset.Ioc L_a U_a,
        (∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
          if m * p₂ = a' then (1 : ℝ) else 0) * F i a' =
        ∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
          if m * p₂ = a' then F i a' else 0 := fun a' _ => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₂ _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    by_cases hin : L_a < m * p₂ ∧ m * p₂ ≤ U_a
    · rw [if_pos hin, Finset.sum_eq_single (m * p₂)]
      · rw [if_pos rfl]
      · intro a' _ hne; rw [if_neg hne.symm]
      · intro hnot; exact absurd (Finset.mem_Ioc.mpr hin) hnot
    · rw [if_neg hin]; exact Finset.sum_eq_zero fun a' ha' => by rw [if_neg]; intro h; exact hin (h ▸ Finset.mem_Ioc.mp ha')
  have hT_eq : ∀ p ∈ hiI N, p ≡ c [MOD 18] →
      T_tail N c p = (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
        if ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ a' * p₃ = (p + 2) / sOf c then α b a' else 0) + T_rem p := by
    intro p hp hpc
    have hp_le : p ≤ 2 * N := (Finset.mem_Ioc.mp hp).2
    have hsp := (sOf_c_props c hc p hpc).1
    have hmain_rew : (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
          if ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ a' * p₃ = (p + 2) / sOf c then α b a' else 0) =
        ∑ i ∈ Finset.range J_p2, ∑ m ∈ tail_m_set N,
          ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            if ∃ p₃, Nat.Prime p₃ ∧ P2_hi i < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0 := by
      have h0 : (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
            if ∃ p₃, Nat.Prime p₃ ∧ P3_lo b < p₃ ∧ a' * p₃ = (p + 2) / sOf c then α b a' else 0) =
          ∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
            α b a' * (if ∃ p₃, Nat.Prime p₃ ∧ P2_hi b.1 < p₃ ∧ a' * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => by dsimp [P3_lo]; split_ifs <;> ring
      rw [h0, hcollapse (fun i a' => if ∃ p₃, Nat.Prime p₃ ∧ P2_hi i < p₃ ∧ a' * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun p₂ hp₂ => ?_
      have hp2_mem := (Finset.mem_filter.mp hp₂).1
      have hp2_le : p₂ ≤ P2_hi i := (Finset.mem_filter.mp hp₂).2.2
      by_cases hex : ∃ p₃, Nat.Prime p₃ ∧ P2_hi i < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c
      · rcases hex with ⟨p₃, hp₃, hlo3, heq3⟩
        have hsq_lt : m * p₂ ^ 2 < 2 * N + 2 := by
          have h1 : m * p₂ * p₂ < m * p₂ * p₃ := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hp2_le hlo3)
            (Nat.mul_pos (Finset.mem_filter.mp hm).2.pos (Finset.mem_filter.mp hp2_mem).2.pos)
          have h2 : (p + 2) / sOf c ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
          have : m * p₂ ^ 2 = m * p₂ * p₂ := by ring
          omega
        rw [if_pos (Finset.mem_Ioc.mp (hmp2_in_Ioc m hm p₂ hp2_mem hsq_lt)), if_pos ⟨p₃, hp₃, hlo3, heq3⟩]
      · rw [if_neg hex]; split_ifs <;> rfl
    rw [hmain_rew]
    have hadd : (∑ i ∈ Finset.range J_p2, ∑ m ∈ tail_m_set N,
          ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            if ∃ p₃, Nat.Prime p₃ ∧ P2_hi i < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0) + T_rem p =
        ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
          if ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0 := by
      dsimp only [T_rem]
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ i ∈ Finset.range J_p2,
          (∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            if ∃ p₃, Nat.Prime p₃ ∧ P2_hi i < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0) +
          (∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            if ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ p₃ ≤ P2_hi i ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0) =
          ∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            if ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0 := fun i _ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        have hp2_mem := (Finset.mem_filter.mp hp₂).1
        have hp2_le : p₂ ≤ P2_hi i := (Finset.mem_filter.mp hp₂).2.2
        have hmp_pos : 0 < m * p₂ := Nat.mul_pos (Finset.mem_filter.mp hm).2.pos (Finset.mem_filter.mp hp2_mem).2.pos
        by_cases hex : ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c
        · rcases hex with ⟨p₃, hp₃, h23, heq3⟩
          rw [(if_pos (⟨p₃, hp₃, h23, heq3⟩ : ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c) :
            (if ∃ q₃, Nat.Prime q₃ ∧ p₂ < q₃ ∧ (m * p₂) * q₃ = (p + 2) / sOf c then (1 : ℝ) else 0) = 1)]
          by_cases hhi3 : P2_hi i < p₃
          · rw [(if_pos ⟨p₃, hp₃, hhi3, heq3⟩ :
                (if ∃ q₃, Nat.Prime q₃ ∧ P2_hi i < q₃ ∧ (m * p₂) * q₃ = (p + 2) / sOf c then (1 : ℝ) else 0) = 1),
              if_neg, add_zero]
            rintro ⟨q₃, _, _, hqle, hqeq⟩
            have : q₃ = p₃ := Nat.eq_of_mul_eq_mul_left hmp_pos (hqeq.trans heq3.symm); omega
          · rw [if_neg,
              (if_pos ⟨p₃, hp₃, h23, by omega, heq3⟩ :
                (if ∃ q₃, Nat.Prime q₃ ∧ p₂ < q₃ ∧ q₃ ≤ P2_hi i ∧ (m * p₂) * q₃ = (p + 2) / sOf c then (1 : ℝ) else 0) = 1),
              zero_add]
            rintro ⟨q₃, _, hqgt, hqeq⟩
            have : q₃ = p₃ := Nat.eq_of_mul_eq_mul_left hmp_pos (hqeq.trans heq3.symm); omega
        · rw [if_neg hex, if_neg (fun ⟨p₃, hp₃, h1, h2⟩ => hex ⟨p₃, hp₃, lt_of_le_of_lt hp2_le h1, h2⟩),
            if_neg (fun ⟨p₃, hp₃, h1, _, h3⟩ => hex ⟨p₃, hp₃, h1, h3⟩), add_zero]
      rw [Finset.sum_congr rfl hcomb, Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => hp2_part _
    rw [hadd]
    -- Now show `T_tail N c p = ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, if ∃ p₃, ... then 1 else 0`!
    dsimp only [T_tail]
    have hsub_tm : tail_m_set N ⊆ Finset.Ioc 0 (2 * N) := fun m hm => by
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
      have h2 : ChenBridge.chen10_root (2 * N) ≤ 2 * N := by
        dsimp [ChenBridge.chen10_root]; rw [h2N_cast]
        exact_mod_cast (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hm).2.pos, h1.2.trans h2⟩
    rw [← Finset.sum_subset hsub_tm]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm_pr := (Finset.mem_filter.mp hm).2
      have hm_a : ChenBridge.chen10_S2_tail_a N m = 1 := by
        dsimp [ChenBridge.chen10_S2_tail_a]
        have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
        rw [if_pos ⟨hm_pr, h1.1, h1.2⟩]
      by_cases hex : ∃ p₂ ∈ tail_p2_set N, ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c
      · rcases hex with ⟨p₂, hp₂, p₃, hp₃, h23, heq3⟩
        have hp2_pr := (Finset.mem_filter.mp hp₂).2
        have hp2_z : ChenBridge.chen10_z (2 * N) ≤ p₂ := by
          rw [← z_chen_eq_chen10_z]; exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hp₂).1).1
        let n₀ := sOf c * (p₂ * p₃)
        have hmn0 : m * n₀ = p + 2 := by
          dsimp [n₀]; rw [show m * (sOf c * (p₂ * p₃)) = sOf c * ((m * p₂) * p₃) by ring, heq3]; exact hsp.symm
        have hn0_mem : n₀ ∈ Finset.Ioc 0 (2 * N) := by
          refine Finset.mem_Ioc.mpr ⟨Nat.mul_pos hsOf_pos (Nat.mul_pos hp2_pr.pos hp₃.pos), ?_⟩
          have : 2 * n₀ ≤ p + 2 := (Nat.mul_le_mul_right n₀ hm_pr.two_le).trans hmn0.le
          omega
        rw [Finset.sum_eq_single n₀]
        · rw [if_pos hmn0, hm_a, one_mul, if_pos ⟨dvd_mul_right _ _, p₂, p₃, hp2_pr, hp₃, hp2_z, h23,
            Nat.mul_div_cancel_left _ hsOf_pos⟩]
          symm
          rw [Finset.sum_eq_single p₂]
          · rw [if_pos ⟨p₃, hp₃, h23, heq3⟩]
          · intro q₂ hq₂ hne; rw [if_neg]; rintro ⟨q₃, hq₃, hq23, hqeq⟩
            have hq2_pr := (Finset.mem_filter.mp hq₂).2
            have heq_prod : q₂ * q₃ = p₂ * p₃ :=
              Nat.eq_of_mul_eq_mul_left hm_pr.pos (by rw [← mul_assoc, hqeq, ← heq3, mul_assoc])
            have hq2_dvd : q₂ ∣ p₂ * p₃ := ⟨q₃, heq_prod.symm⟩
            rcases hq2_pr.dvd_mul.mp hq2_dvd with h | h
            · exact hne ((Nat.prime_dvd_prime_iff_eq hq2_pr hp2_pr).mp h)
            · have hq2_eq : q₂ = p₃ := (Nat.prime_dvd_prime_iff_eq hq2_pr hp₃).mp h
              have hq3_eq : q₃ = p₂ := Nat.eq_of_mul_eq_mul_left hp₃.pos (by rw [hq2_eq] at heq_prod; linarith)
              omega
          · intro hnot; exact absurd hp₂ hnot
        · intro n _ hne; rw [if_neg]; intro h; exact hne (Nat.eq_of_mul_eq_mul_left hm_pr.pos (h.trans hmn0.symm))
        · intro hnot; exact absurd hn0_mem hnot
      · push Not at hex
        have hRHS0 : (∑ p₂ ∈ tail_p2_set N, if ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun p₂ hp₂ => if_neg (fun ⟨p₃, hp₃, h23, heq3⟩ => hex p₂ hp₂ p₃ hp₃ h23 heq3)
        rw [hRHS0]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hmn : m * n = p + 2
        · rw [if_pos hmn, hm_a, one_mul, if_neg]
          rintro ⟨hsdn, p₂, p₃, hp₂, hp₃, hp2z, h23, hndiv⟩
          rw [← z_chen_eq_chen10_z] at hp2z
          have hmp23 : (m * p₂) * p₃ = (p + 2) / sOf c := by
            have h1 : sOf c * ((m * p₂) * p₃) = sOf c * ((p + 2) / sOf c) := by
              rw [show sOf c * ((m * p₂) * p₃) = m * (sOf c * (p₂ * p₃)) by ring,
                ← hndiv, Nat.mul_div_cancel' hsdn, hmn]; exact hsp
            exact Nat.eq_of_mul_eq_mul_left hsOf_pos h1
          have hp2_sq : p₂ ≤ Nat.sqrt (2 * N + 2) := by
            apply Nat.le_sqrt.mpr
            have h1 : p₂ * p₂ ≤ (m * p₂) * p₃ := by
              calc p₂ * p₂ ≤ m * p₂ * p₂ := Nat.mul_le_mul_right p₂ (Nat.le_mul_of_pos_left p₂ hm_pr.pos)
                _ ≤ (m * p₂) * p₃ := Nat.mul_le_mul_left (m * p₂) h23.le
            have h2 : (p + 2) / sOf c ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by omega)
            omega
          exact hex p₂ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp2z, by omega⟩, hp₂⟩) p₃ hp₃ h23 hmp23
        · rw [if_neg hmn]
    · intro m _ hnot
      have ha0 : ChenBridge.chen10_S2_tail_a N m = 0 := by
        dsimp [ChenBridge.chen10_S2_tail_a]; rw [if_neg]
        rintro ⟨hpr, h1, h2⟩; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hpr⟩)
      exact Finset.sum_eq_zero fun n _ => by split_ifs <;> simp [ha0]
  have hw_eq : ∀ p ∈ hiI N,
      w_tail_sm N c p = (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
        if P3_lo b < (p + 2) / (sOf c * a') then
          α b a' / ((a' : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * a' : ℕ) : ℝ)))
        else 0) + w_rem p := by
    intro p hp
    have hp_le : p ≤ 2 * N := (Finset.mem_Ioc.mp hp).2
    have hmain_rew : (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
          if P3_lo b < (p + 2) / (sOf c * a') then
            α b a' / ((a' : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * a' : ℕ) : ℝ)))
          else 0) =
        ∑ i ∈ Finset.range J_p2, ∑ m ∈ tail_m_set N,
          ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            if P2_hi i < (p + 2) / (sOf c * (m * p₂)) then
              1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
            else 0 := by
      have h0 : (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
            if P3_lo b < (p + 2) / (sOf c * a') then
              α b a' / ((a' : ℝ) * Real.log (((p + 2 : ℕ) : ℝ) / ((sOf c * a' : ℕ) : ℝ)))
            else 0) =
          ∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
            α b a' * (if P2_hi b.1 < (p + 2) / (sOf c * a') then
              1 / ((a' : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * a' : ℕ) : ℝ)))
            else 0) := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => by
        dsimp [P3_lo]; push_cast; split_ifs <;> ring
      rw [h0, hcollapse (fun i a' => if P2_hi i < (p + 2) / (sOf c * a') then
        1 / ((a' : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * a' : ℕ) : ℝ))) else 0)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun p₂ hp₂ => ?_
      have hp2_mem := (Finset.mem_filter.mp hp₂).1
      have hp2_le : p₂ ≤ P2_hi i := (Finset.mem_filter.mp hp₂).2.2
      by_cases hlt : P2_hi i < (p + 2) / (sOf c * (m * p₂))
      · have hmp_pos : 0 < m * p₂ := Nat.mul_pos (Finset.mem_filter.mp hm).2.pos (Finset.mem_filter.mp hp2_mem).2.pos
        have hsq_lt : m * p₂ ^ 2 < 2 * N + 2 := by
          have h1 : (sOf c * (m * p₂)) * P2_hi i < p + 2 := by
            have hle := (Nat.mul_le_mul_left (sOf c * (m * p₂)) hlt).trans (Nat.mul_div_le (p + 2) (sOf c * (m * p₂)))
            have hpos : 0 < sOf c * (m * p₂) := Nat.mul_pos hsOf_pos hmp_pos
            nlinarith
          have h2 : m * p₂ ^ 2 ≤ (sOf c * (m * p₂)) * P2_hi i := by
            have : m * p₂ * p₂ ≤ (sOf c * (m * p₂)) * P2_hi i :=
              Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hsOf_pos) hp2_le
            have : m * p₂ ^ 2 = m * p₂ * p₂ := by ring
            omega
          omega
        rw [if_pos (Finset.mem_Ioc.mp (hmp2_in_Ioc m hm p₂ hp2_mem hsq_lt)), if_pos hlt]
      · rw [if_neg hlt]; split_ifs <;> rfl
    rw [hmain_rew]
    dsimp only [w_rem, w_tail_sm]
    rw [← Finset.sum_add_distrib]
    have hcomb : ∀ i ∈ Finset.range J_p2,
        (∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
          if P2_hi i < (p + 2) / (sOf c * (m * p₂)) then
            1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
          else 0) +
        (∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
          if p₂ < (p + 2) / (sOf c * (m * p₂)) ∧ (p + 2) / (sOf c * (m * p₂)) ≤ P2_hi i then
            1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
          else 0) =
        ∑ m ∈ tail_m_set N, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
          if p₂ < (p + 2) / (sOf c * (m * p₂)) then
            1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
          else 0 := fun i _ => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
      have hp2_le : p₂ ≤ P2_hi i := (Finset.mem_filter.mp hp₂).2.2
      by_cases h1 : P2_hi i < (p + 2) / (sOf c * (m * p₂))
      · rw [if_pos h1, if_neg (by omega), if_pos (by omega), add_zero]
      · by_cases h2 : p₂ < (p + 2) / (sOf c * (m * p₂))
        · rw [if_neg h1, if_pos ⟨h2, by omega⟩, if_pos h2, zero_add]
        · rw [if_neg h1, if_neg (fun h => h2 h.1), if_neg h2, add_zero]
    conv_rhs => rw [Finset.sum_congr rfl hcomb, Finset.sum_comm]
    exact (Finset.sum_congr rfl fun m _ => hp2_part _).symm
  -- Global bounds `hsum_inv`, `hsum_tot`, `hdiv_sum` via `hcollapse` + `hpair_le2`!
  have hsum_I_le2 : ∀ f : ℕ → ℝ, (∀ a', 0 ≤ f a') →
      ∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b), α b a' * f a' ≤ 2 * ∑ a' ∈ Finset.Ioc L_a U_a, f a' := by
    intro f hf
    rw [hcollapse (fun _ a' => f a'), Finset.sum_comm]
    have h1 : ∀ m ∈ tail_m_set N,
        (∑ i ∈ Finset.range J_p2, ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
          if L_a < m * p₂ ∧ m * p₂ ≤ U_a then f (m * p₂) else 0) =
        ∑ p₂ ∈ tail_p2_set N, if L_a < m * p₂ ∧ m * p₂ ≤ U_a then f (m * p₂) else 0 := fun m _ => hp2_part _
    rw [Finset.sum_congr rfl h1]
    have hrew : (∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, if L_a < m * p₂ ∧ m * p₂ ≤ U_a then f (m * p₂) else 0) =
        ∑ a' ∈ Finset.Ioc L_a U_a, (∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, if m * p₂ = a' then (1 : ℝ) else 0) * f a' := by
      have h2 : ∀ a' ∈ Finset.Ioc L_a U_a,
          (∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, if m * p₂ = a' then (1 : ℝ) else 0) * f a' =
          ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N, if m * p₂ = a' then f a' else 0 := fun a' _ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₂ _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h2]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      by_cases hin : L_a < m * p₂ ∧ m * p₂ ≤ U_a
      · rw [if_pos hin, Finset.sum_eq_single (m * p₂)]
        · rw [if_pos rfl]
        · intro a' _ hne; rw [if_neg hne.symm]
        · intro hnot; exact absurd (Finset.mem_Ioc.mpr hin) hnot
      · rw [if_neg hin]; exact (Finset.sum_eq_zero fun a' ha' => by rw [if_neg]; intro h; exact hin (h ▸ Finset.mem_Ioc.mp ha')).symm
    rw [hrew, Finset.mul_sum]
    exact Finset.sum_le_sum fun a' _ => mul_le_mul_of_nonneg_right (hpair_le2 a') (hf a')
  have hsum_inv : (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b), α b a' / (a' : ℝ)) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := by
    have heq : (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b), α b a' / (a' : ℝ)) =
        ∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b), α b a' * (1 / (a' : ℝ)) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => by ring
    rw [heq]
    have h1 := hsum_I_le2 (fun a' => 1 / (a' : ℝ)) (fun _ => by positivity)
    have hlog_ge2 : 2 ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have : (Real.exp 1 : ℝ) ≤ 2 * (N : ℝ) := by
        have h3 : (Real.exp 1 : ℝ) ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have h2N3 : (3 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2 * N)
        linarith
      have := Real.log_le_log (Real.exp_pos 1) this; rw [Real.log_exp] at this; linarith
    calc _ ≤ 2 * ∑ a' ∈ Finset.Ioc L_a U_a, (1 : ℝ) / (a' : ℝ) := h1
      _ ≤ 2 * ∑ a' ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (a' : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun a' ha' => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp ha').1; omega, (Finset.mem_Ioc.mp ha').2.trans hUa_2N⟩)
            (fun _ _ _ => by positivity)) (by norm_num)
      _ ≤ 2 * (Real.log (2 * (N : ℝ)) + 1) := by
          have h1 := sum_inv_Icc_le (2 * N)
          rw [h2N_cast, max_eq_right h2N1] at h1
          exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ (Real.log (2 * (N : ℝ)) + 1) * (Real.log (2 * (N : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_right hlog_ge2 (by positivity)
      _ = (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 4 := pow_le_pow_right₀ hlog1 (by decide)
  have hsum_tot : (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b), α b a') ≤ (2 * (N : ℝ)) ^ (67 / 100 : ℝ) := by
    have h1 := hsum_I_le2 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    simp only [mul_one] at h1
    calc _ ≤ 2 * ∑ _a' ∈ Finset.Ioc L_a U_a, (1 : ℝ) := h1
      _ ≤ 2 * (U_a : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          gcongr; exact_mod_cast Nat.sub_le U_a L_a
      _ ≤ 4 * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by linarith [hUa_le]
      _ ≤ (2 * (N : ℝ)) ^ (1 / 300 : ℝ) * (2 * (N : ℝ)) ^ (2 / 3 : ℝ) := by
          gcongr; exact (by norm_num : (4 : ℝ) ≤ 100).trans (hrp1N.trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)))
      _ = (2 * (N : ℝ)) ^ (67 / 100 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hdiv_sum : ∀ y, 1 ≤ y → y ≤ 2 * N + 2 → ∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b),
      (if a' ∣ y then α b a' else 0) ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (y.divisors.card : ℝ) := by
    intro y hy1 _
    have heq : (∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b), if a' ∣ y then α b a' else 0) =
        ∑ b ∈ I, ∑ a' ∈ Finset.Ioc (A_lo b) (A_hi b), α b a' * (if a' ∣ y then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ => by split_ifs <;> ring
    rw [heq]
    have h1 := hsum_I_le2 (fun a' => if a' ∣ y then (1 : ℝ) else 0) (fun _ => by split_ifs <;> norm_num)
    have hlog_ge2 : 2 ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have : (Real.exp 1 : ℝ) ≤ 2 * (N : ℝ) :=
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans (by exact_mod_cast (by omega : 3 ≤ 2 * N))
      have := Real.log_le_log (Real.exp_pos 1) this; rw [Real.log_exp] at this; linarith
    calc _ ≤ 2 * ∑ a' ∈ Finset.Ioc L_a U_a, (if a' ∣ y then (1 : ℝ) else 0) := h1
      _ = 2 * (((Finset.Ioc L_a U_a).filter (· ∣ y)).card : ℝ) := by rw [Finset.sum_boole]
      _ ≤ 2 * (y.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card fun a' ha' => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha').2, by omega⟩) (by norm_num)
      _ ≤ (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (y.divisors.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  -- Remainder sums `hTrem` and `hwrem` (short diagonal strip `p₂ < p₃ ≤ P2_hi i`)!
  have hdiag_sum : ∑ m ∈ tail_m_set N, ∑ p₂ ∈ (Finset.Icc 1 (Nat.sqrt ((2 * N + 2) / m))), η * (p₂ : ℝ) ≤
      6 * η * (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) := by
    have hper_m : ∀ m ∈ tail_m_set N,
        (∑ p₂ ∈ Finset.Icc 1 (Nat.sqrt ((2 * N + 2) / m)), η * (p₂ : ℝ)) ≤
        η * ((2 * (N : ℝ) + 2) / (m : ℝ)) := fun m hm => by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
      let R_m := Nat.sqrt ((2 * N + 2) / m)
      have hsum_nat : ∑ p₂ ∈ Finset.Icc 1 R_m, (p₂ : ℝ) ≤ (R_m : ℝ) ^ 2 := by
        have h1 : ∀ k : ℕ, 2 * (∑ j ∈ Finset.Icc 1 k, j) = k * (k + 1) := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [Finset.sum_Icc_succ_top (by omega)]; nlinarith
        have h2 : ∑ j ∈ Finset.Icc 1 R_m, j ≤ R_m * R_m := by
          by_cases h0 : R_m = 0
          · rw [h0]; simp
          · have := h1 R_m; nlinarith
        have h2r : (∑ j ∈ Finset.Icc 1 R_m, (j : ℝ)) ≤ (R_m : ℝ) ^ 2 := by
          have h2' : ((∑ j ∈ Finset.Icc 1 R_m, j : ℕ) : ℝ) ≤ ((R_m * R_m : ℕ) : ℝ) := by exact_mod_cast h2
          push_cast at h2'; nlinarith [show (R_m : ℝ) ^ 2 = (R_m : ℝ) * (R_m : ℝ) by ring]
        exact h2r
      have hRm_sq : (R_m : ℝ) ^ 2 ≤ (2 * (N : ℝ) + 2) / (m : ℝ) := by
        have h1 : R_m * R_m ≤ (2 * N + 2) / m := Nat.sqrt_le _
        have h2 : ((R_m * R_m : ℕ) : ℝ) ≤ (((2 * N + 2) / m : ℕ) : ℝ) := by exact_mod_cast h1
        have h3 : (((2 * N + 2) / m : ℕ) : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) / (m : ℝ) := Nat.cast_div_le
        push_cast at h2 h3; nlinarith [show (R_m : ℝ) ^ 2 = (R_m : ℝ) * (R_m : ℝ) by ring]
      exact hsum_nat.trans hRm_sq
    calc _ ≤ ∑ m ∈ tail_m_set N, η * ((2 * (N : ℝ) + 2) / (m : ℝ)) := Finset.sum_le_sum hper_m
      _ = η * (2 * (N : ℝ) + 2) * ∑ m ∈ tail_m_set N, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ η * (3 * (2 * (N : ℝ))) * ∑ m ∈ Finset.Icc 1 (2 * N), (1 : ℝ) / (m : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hη_pos.le)
            (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
              have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1
              have h2 : ChenBridge.chen10_root (2 * N) ≤ 2 * N := by
                dsimp [ChenBridge.chen10_root]; rw [h2N_cast]
                exact_mod_cast (Nat.floor_le (by positivity)).trans
                  ((Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _))
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hm).2.pos, h1.2.trans h2⟩)
            (fun _ _ _ => by positivity))
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ η * (3 * (2 * (N : ℝ))) * (Real.log (2 * (N : ℝ)) + 1) := by
          have h1 := sum_inv_Icc_le (2 * N)
          rw [h2N_cast, max_eq_right h2N1] at h1
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 6 * η * (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) := by nlinarith [show 0 ≤ η * (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1) by positivity]
  have hTrem : (∑ p ∈ hiI N, |T_rem p|) ≤ (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by
    have hnn : ∀ p, 0 ≤ T_rem p := fun p =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hswap : (∑ p ∈ hiI N, |T_rem p|) =
        ∑ m ∈ tail_m_set N, ∑ i ∈ Finset.range J_p2,
          ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            ∑ p ∈ hiI N,
              if ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ p₃ ≤ P2_hi i ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0 := by
      have h1 : (∑ p ∈ hiI N, |T_rem p|) = ∑ p ∈ hiI N, T_rem p :=
        Finset.sum_congr rfl fun p _ => abs_of_nonneg (hnn p)
      rw [h1]; dsimp only [T_rem]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap]
    have hper : ∀ m ∈ tail_m_set N, ∀ i ∈ Finset.range J_p2,
        ∀ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
        (∑ p ∈ hiI N,
          if ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ p₃ ≤ P2_hi i ∧ (m * p₂) * p₃ = (p + 2) / sOf c then (1 : ℝ) else 0) ≤
        if p₂ ≤ Nat.sqrt ((2 * N + 2) / m) then 3 * (η * (p₂ : ℝ)) else 0 := by
      intro m hm i _ p₂ hp₂
      have hp2_mem := (Finset.mem_filter.mp hp₂).1
      have hp2_lo : P2_lo i < p₂ := (Finset.mem_filter.mp hp₂).2.1
      have hp2_hi : p₂ ≤ P2_hi i := (Finset.mem_filter.mp hp₂).2.2
      have hm_pos : 0 < m := (Finset.mem_filter.mp hm).2.pos
      have hp2_pos : 0 < p₂ := (Finset.mem_filter.mp hp2_mem).2.pos
      by_cases hsq : p₂ ≤ Nat.sqrt ((2 * N + 2) / m)
      · rw [if_pos hsq]
        -- Each `p₃ ∈ Ioc p₂ (P2_hi i)` hits at most `sOf c ≤ 3` values of `p` (since `(p + 2) / sOf c = m * p₂ * p₃`)!
        let S_hit := (hiI N).filter (fun p => ∃ p₃, Nat.Prime p₃ ∧ p₂ < p₃ ∧ p₃ ≤ P2_hi i ∧ (m * p₂) * p₃ = (p + 2) / sOf c)
        rw [Finset.sum_boole]
        have hsub_hit : S_hit ⊆ (Finset.Ioc p₂ (P2_hi i)).biUnion (fun p₃ =>
            Finset.Ico (sOf c * ((m * p₂) * p₃) - 2) (sOf c * ((m * p₂) * p₃ + 1) - 2)) := by
          intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨p₃, _, h23, h3hi, heq3⟩
          refine Finset.mem_biUnion.mpr ⟨p₃, Finset.mem_Ioc.mpr ⟨h23, h3hi⟩, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
          · have h1 := Nat.mul_div_le (p + 2) (sOf c); rw [← heq3] at h1; omega
          · have h1 : p + 2 < sOf c * ((m * p₂) * p₃) + sOf c := by
              have h0 := Nat.lt_mul_div_succ (p + 2) hsOf_pos
              rw [Nat.mul_succ, ← heq3] at h0; exact h0
            have hmp3 : 2 ≤ (m * p₂) * p₃ + 1 :=
              Nat.succ_le_succ (Nat.mul_pos (Nat.mul_pos hm_pos hp2_pos) (by omega))
            have h2 : 2 ≤ sOf c * ((m * p₂) * p₃) + sOf c := by
              have h3 := hmp3.trans (Nat.le_mul_of_pos_left _ hsOf_pos)
              rwa [Nat.mul_add, mul_one] at h3
            rw [Nat.mul_add, mul_one]
            exact (fun B (h1 : p + 2 < B + sOf c) (h2 : 2 ≤ B + sOf c) =>
              show p < B + sOf c - 2 by omega) (sOf c * ((m * p₂) * p₃)) h1 h2
        have hcard_le : S_hit.card ≤ (P2_hi i - p₂) * sOf c := by
          calc S_hit.card ≤ ∑ p₃ ∈ Finset.Ioc p₂ (P2_hi i),
                (Finset.Ico (sOf c * ((m * p₂) * p₃) - 2) (sOf c * ((m * p₂) * p₃ + 1) - 2)).card :=
              (Finset.card_le_card hsub_hit).trans Finset.card_biUnion_le
            _ ≤ ∑ _p₃ ∈ Finset.Ioc p₂ (P2_hi i), sOf c := Finset.sum_le_sum fun p₃ _ => by
                rw [Nat.card_Ico, Nat.mul_add, mul_one]
                exact (fun B => show B + sOf c - 2 - (B - 2) ≤ sOf c by omega) (sOf c * ((m * p₂) * p₃))
            _ = (P2_hi i - p₂) * sOf c := by simp [Finset.sum_const, Nat.card_Ioc]
        have hdiff_le : ((P2_hi i - p₂ : ℕ) : ℝ) ≤ η * (p₂ : ℝ) := by
          have h1 : (P2_hi i : ℝ) ≤ (1 + η) * (P2_lo i : ℝ) := (hgeo_p2.2.2.2.1 i).2.2
          have h2 : (P2_lo i : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp2_lo.le
          have h3 : (1 + η) * (P2_lo i : ℝ) ≤ (1 + η) * (p₂ : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (by linarith [hη_pos])
          rw [Nat.cast_sub hp2_hi]; linarith
        have hs3 : (sOf c : ℝ) ≤ 3 := by rcases hsOf_cases with h | h <;> rw [h] <;> norm_num
        calc (S_hit.card : ℝ) ≤ ((P2_hi i - p₂ : ℕ) : ℝ) * (sOf c : ℝ) := by exact_mod_cast hcard_le
          _ ≤ (η * (p₂ : ℝ)) * 3 := mul_le_mul hdiff_le hs3 (by positivity) (by positivity)
          _ = 3 * (η * (p₂ : ℝ)) := by ring
      · rw [if_neg hsq]
        refine (Finset.sum_eq_zero fun p hp => ?_).le
        rw [if_neg]; rintro ⟨p₃, _, h23, _, heq3⟩
        apply hsq; apply Nat.le_sqrt.mpr
        have h1 : m * (p₂ * p₂) ≤ (m * p₂) * p₃ :=
          (Nat.mul_le_mul_left m (Nat.mul_le_mul_left p₂ h23.le)).trans_eq (mul_assoc m p₂ p₃).symm
        have h2 : (p + 2) / sOf c ≤ 2 * N + 2 := (Nat.div_le_self _ _).trans (by have := (Finset.mem_Ioc.mp hp).2; omega)
        have h3 : (m * p₂) * p₃ ≤ 2 * N + 2 := heq3.symm ▸ h2
        exact (Nat.le_div_iff_mul_le hm_pos).mpr ((mul_comm (p₂ * p₂) m).symm ▸ (h1.trans h3))
    calc _ ≤ ∑ m ∈ tail_m_set N, ∑ i ∈ Finset.range J_p2,
            ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
              if p₂ ≤ Nat.sqrt ((2 * N + 2) / m) then 3 * (η * (p₂ : ℝ)) else 0 :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p₂ hp₂ => hper m hm i hi p₂ hp₂
      _ = ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
            if p₂ ≤ Nat.sqrt ((2 * N + 2) / m) then 3 * (η * (p₂ : ℝ)) else 0 :=
          Finset.sum_congr rfl fun m _ => hp2_part _
      _ ≤ 3 * ∑ m ∈ tail_m_set N, ∑ p₂ ∈ Finset.Icc 1 (Nat.sqrt ((2 * N + 2) / m)), η * (p₂ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun p₂ hp₂ => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.pos, (Finset.mem_filter.mp hp₂).2⟩)
            (fun _ _ _ => by positivity)
      _ ≤ 3 * (6 * η * (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1)) := by gcongr
      _ = (18 * (Real.log (2 * (N : ℝ)) + 1)) * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
          dsimp [η]; rw [show (1 - 21 / 10000 : ℝ) = (-21 / 10000 : ℝ) + 1 by norm_num,
            Real.rpow_add h2N_pos, Real.rpow_one]; ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
          gcongr
          have h1 : 18 * (Real.log (2 * (N : ℝ)) + 1) ≤ 10000 * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
            have := le_self_pow₀ hlog1 (by decide : 3 ≠ 0); linarith
          exact h1.trans hlog3N
      _ = (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hwrem : (∑ p ∈ hiI N, |w_rem p|) ≤ (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by
    have hlog_p2 : ∀ p m p₂, p₂ ∈ tail_p2_set N → p₂ < (p + 2) / (sOf c * (m * p₂)) →
        1 ≤ Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)) := by
      intro p m p₂ hp₂ hlt
      have hp2_16 : 16 ≤ p₂ := hz16.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp₂).1).1
      have hpos_d : 0 < sOf c * (m * p₂) := by
        by_contra h0; have : sOf c * (m * p₂) = 0 := by omega
        rw [this, Nat.div_zero] at hlt; omega
      have hdiv_ge : (p₂ : ℝ) ≤ (p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ) := by
        have h1 : (p₂ : ℝ) ≤ (((p + 2) / (sOf c * (m * p₂)) : ℕ) : ℝ) := by exact_mod_cast hlt.le
        have h2 : (((p + 2) / (sOf c * (m * p₂)) : ℕ) : ℝ) ≤ ((p + 2 : ℕ) : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ) := Nat.cast_div_le
        exact h1.trans (h2.trans_eq (by push_cast; rfl))
      have hexp : Real.exp 1 ≤ (p₂ : ℝ) :=
        (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 16)).trans (by exact_mod_cast hp2_16)
      have := Real.log_le_log (Real.exp_pos 1) (hexp.trans hdiv_ge)
      rwa [Real.log_exp] at this
    have hnn : ∀ p, 0 ≤ w_rem p := fun p =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun p₂ hp₂ => by
        split_ifs with h
        · have := hlog_p2 p _ p₂ (Finset.mem_filter.mp hp₂).1 h.1; positivity
        · norm_num
    have hswap : (∑ p ∈ hiI N, |w_rem p|) =
        ∑ m ∈ tail_m_set N, ∑ i ∈ Finset.range J_p2,
          ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
            ∑ p ∈ hiI N,
              if p₂ < (p + 2) / (sOf c * (m * p₂)) ∧ (p + 2) / (sOf c * (m * p₂)) ≤ P2_hi i then
                1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
              else 0 := by
      rw [Finset.sum_congr rfl fun p _ => abs_of_nonneg (hnn p)]
      dsimp only [w_rem]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap]
    have hper : ∀ m ∈ tail_m_set N, ∀ i ∈ Finset.range J_p2,
        ∀ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
        (∑ p ∈ hiI N,
          if p₂ < (p + 2) / (sOf c * (m * p₂)) ∧ (p + 2) / (sOf c * (m * p₂)) ≤ P2_hi i then
            1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
          else 0) ≤
        if p₂ ≤ Nat.sqrt ((2 * N + 2) / m) then 6 * (η * (p₂ : ℝ)) else 0 := by
      intro m hm i _ p₂ hp₂
      have hp2_mem := (Finset.mem_filter.mp hp₂).1
      have hp2_lo : P2_lo i < p₂ := (Finset.mem_filter.mp hp₂).2.1
      have hp2_hi : p₂ ≤ P2_hi i := (Finset.mem_filter.mp hp₂).2.2
      have hm_pos : 0 < m := (Finset.mem_filter.mp hm).2.pos
      have hp2_pos : 0 < p₂ := (Finset.mem_filter.mp hp2_mem).2.pos
      have hmp_pos : 0 < m * p₂ := Nat.mul_pos hm_pos hp2_pos
      have hsmp_pos : 0 < sOf c * (m * p₂) := Nat.mul_pos hsOf_pos hmp_pos
      by_cases hsq : p₂ ≤ Nat.sqrt ((2 * N + 2) / m)
      · rw [if_pos hsq]
        let S_w := (hiI N).filter (fun p => p₂ < (p + 2) / (sOf c * (m * p₂)) ∧ (p + 2) / (sOf c * (m * p₂)) ≤ P2_hi i)
        have hsub_w : S_w ⊆ Finset.Ico (sOf c * (m * p₂) * p₂ - 2) (sOf c * (m * p₂) * (P2_hi i + 1) - 2) := by
          intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · have hlt := ((Nat.lt_div_iff_mul_lt hsmp_pos).mp h1).le.trans (Nat.sub_le _ _)
            rw [mul_comm] at hlt
            exact Nat.sub_le_of_le_add hlt
          · have hlt : p + 2 < sOf c * (m * p₂) * (P2_hi i + 1) := by
              have h0 := Nat.lt_mul_div_succ (p + 2) hsmp_pos
              rw [Nat.mul_succ] at h0
              have hle : (p + 2) / (sOf c * (m * p₂)) * (sOf c * (m * p₂)) ≤ P2_hi i * (sOf c * (m * p₂)) :=
                Nat.mul_le_mul_right _ h2
              rw [mul_comm (sOf c * (m * p₂)) ((p + 2) / (sOf c * (m * p₂)))] at h0
              rw [Nat.mul_add, mul_one, mul_comm (sOf c * (m * p₂)) (P2_hi i)]
              exact h0.trans_le (Nat.add_le_add_right hle _)
            exact Nat.lt_sub_of_add_lt hlt
        have hcard_w : S_w.card ≤ sOf c * (m * p₂) * (P2_hi i - p₂ + 1) := by
          refine (Finset.card_le_card hsub_w).trans ?_
          rw [Nat.card_Ico]
          have h1 : sOf c * (m * p₂) * p₂ ≤ sOf c * (m * p₂) * (P2_hi i + 1) := Nat.mul_le_mul_left _ (by omega)
          have h2 : sOf c * (m * p₂) * (P2_hi i + 1) - sOf c * (m * p₂) * p₂ =
              sOf c * (m * p₂) * (P2_hi i - p₂ + 1) := by
            rw [← Nat.mul_sub_left_distrib]; congr 1; omega
          omega
        have hpt_le : ∀ p ∈ hiI N,
            (if p₂ < (p + 2) / (sOf c * (m * p₂)) ∧ (p + 2) / (sOf c * (m * p₂)) ≤ P2_hi i then
              1 / (((m * p₂ : ℕ) : ℝ) * Real.log ((p + 2 : ℝ) / ((sOf c * (m * p₂) : ℕ) : ℝ)))
            else 0) ≤ if p ∈ S_w then 1 / ((m * p₂ : ℕ) : ℝ) else 0 := fun p hp => by
          by_cases hcnd : p₂ < (p + 2) / (sOf c * (m * p₂)) ∧ (p + 2) / (sOf c * (m * p₂)) ≤ P2_hi i
          · rw [if_pos hcnd, if_pos (Finset.mem_filter.mpr ⟨hp, hcnd⟩)]
            exact one_div_le_one_div_of_le (by exact_mod_cast hmp_pos)
              (le_mul_of_one_le_right (by positivity) (hlog_p2 p m p₂ hp2_mem hcnd.1))
          · have hnp : p ∉ S_w := fun h => hcnd (Finset.mem_filter.mp h).2
            rw [if_neg hcnd, if_neg hnp]
        have hdiff_le : ((P2_hi i - p₂ : ℕ) : ℝ) ≤ η * (p₂ : ℝ) := by
          have h1 : (P2_hi i : ℝ) ≤ (1 + η) * (P2_lo i : ℝ) := (hgeo_p2.2.2.2.1 i).2.2
          have h2 : (P2_lo i : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp2_lo.le
          have h3 : (1 + η) * (P2_lo i : ℝ) ≤ (1 + η) * (p₂ : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (by linarith [hη_pos])
          rw [Nat.cast_sub hp2_hi]; linarith
        have h1_le_ηp2 : 1 ≤ η * (p₂ : ℝ) := by
          have h1 : 4 / η ≤ (p₂ : ℝ) := hLp2_η.trans (by exact_mod_cast (show L_p2 ≤ p₂ by
            dsimp [L_p2]; have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2_mem).1).1; omega))
          have h2 := mul_le_mul_of_nonneg_left h1 hη_pos.le
          have heq : η * (4 / η) = 4 := by field_simp [hη_pos.ne']
          linarith
        have hs3 : (sOf c : ℝ) ≤ 3 := by rcases hsOf_cases with h | h <;> rw [h] <;> norm_num
        calc _ ≤ ∑ p ∈ hiI N, (if p ∈ S_w then 1 / ((m * p₂ : ℕ) : ℝ) else 0) := Finset.sum_le_sum hpt_le
          _ = (S_w.card : ℝ) * (1 / ((m * p₂ : ℕ) : ℝ)) := by
              rw [← Finset.sum_filter, show (hiI N).filter (· ∈ S_w) = S_w from Finset.filter_mem_eq_inter.trans
                (Finset.inter_eq_right.mpr (Finset.filter_subset _ _)), Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((sOf c : ℝ) * ((m * p₂ : ℕ) : ℝ) * (((P2_hi i - p₂ : ℕ) : ℝ) + 1)) * (1 / ((m * p₂ : ℕ) : ℝ)) := by
              gcongr; exact_mod_cast hcard_w
          _ = (sOf c : ℝ) * (((P2_hi i - p₂ : ℕ) : ℝ) + 1) := by
              have hne : ((m * p₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hmp_pos.ne'
              field_simp [hne]
          _ ≤ 3 * (2 * (η * (p₂ : ℝ))) := mul_le_mul hs3 (by linarith) (by positivity) (by norm_num)
          _ = 6 * (η * (p₂ : ℝ)) := by ring
      · rw [if_neg hsq]
        refine (Finset.sum_eq_zero fun p hp => ?_).le
        rw [if_neg]; rintro ⟨h1, _⟩
        apply hsq; apply Nat.le_sqrt.mpr
        have hlt := ((Nat.lt_div_iff_mul_lt hsmp_pos).mp h1).le.trans (Nat.sub_le _ _)
        have h2 : m * (p₂ * p₂) ≤ p₂ * (sOf c * (m * p₂)) := by
          rw [mul_comm p₂ (sOf c * (m * p₂))]
          calc m * (p₂ * p₂) = (m * p₂) * p₂ := (mul_assoc m p₂ p₂).symm
            _ ≤ (sOf c * (m * p₂)) * p₂ := Nat.mul_le_mul_right p₂ (Nat.le_mul_of_pos_left _ hsOf_pos)
        have h3 : p + 2 ≤ 2 * N + 2 := by have := (Finset.mem_Ioc.mp hp).2; omega
        exact (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [mul_comm]; exact h2.trans (hlt.trans h3))
    calc _ ≤ ∑ m ∈ tail_m_set N, ∑ i ∈ Finset.range J_p2,
            ∑ p₂ ∈ (tail_p2_set N).filter (fun p₂ => P2_lo i < p₂ ∧ p₂ ≤ P2_hi i),
              if p₂ ≤ Nat.sqrt ((2 * N + 2) / m) then 6 * (η * (p₂ : ℝ)) else 0 :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p₂ hp₂ => hper m hm i hi p₂ hp₂
      _ = ∑ m ∈ tail_m_set N, ∑ p₂ ∈ tail_p2_set N,
            if p₂ ≤ Nat.sqrt ((2 * N + 2) / m) then 6 * (η * (p₂ : ℝ)) else 0 :=
          Finset.sum_congr rfl fun m _ => hp2_part _
      _ ≤ 6 * ∑ m ∈ tail_m_set N, ∑ p₂ ∈ Finset.Icc 1 (Nat.sqrt ((2 * N + 2) / m)), η * (p₂ : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun p₂ hp₂ => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.pos, (Finset.mem_filter.mp hp₂).2⟩)
            (fun _ _ _ => by positivity)
      _ ≤ 6 * (6 * η * (2 * (N : ℝ)) * (Real.log (2 * (N : ℝ)) + 1)) := by gcongr
      _ = (36 * (Real.log (2 * (N : ℝ)) + 1)) * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
          dsimp [η]; rw [show (1 - 21 / 10000 : ℝ) = (-21 / 10000 : ℝ) + 1 by norm_num,
            Real.rpow_add h2N_pos, Real.rpow_one]; ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 21 / 10000 : ℝ) := by
          gcongr
          have h1 : 36 * (Real.log (2 * (N : ℝ)) + 1) ≤ 10000 * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
            have := le_self_pow₀ hlog1 (by decide : 3 ≠ 0); linarith
          exact h1.trans hlog3N
      _ = (2 * (N : ℝ)) ^ (1 - 20 / 10000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
  have hAB_app := hAB c hc q₀ a θ hq0_pos hq0_le hθ_bd (ℕ × ℕ) I A_lo A_hi P3_lo α
    (T_tail N c) (w_tail_sm N c) T_rem w_rem
    hI_card hblk hT_eq hw_eq hsum_inv hsum_tot hdiv_sum hTrem hwrem
  have hBC_app := hBC c hc q₀ a (θ - (a : ℝ) / (q₀ : ℝ)) hq0_pos hq0_le
  have hCD_app := hCD c hc q₀ a θ hq0_pos hq0_le hθ_bd
  rw [tail_win_eq_aux N c θ hsub]
  have hdiff_eq :
      (∑ p ∈ hiI N,
        if p ≡ c [MOD 18] then
          ((tailSplit_core N c p -
            R_M3_main N * w_tail_sm N c p * B_U N p *
              (w_N N (min (2 * N) ((p + 2) / sOf c)) * 3 * cramer5 (P_two N - 1) (p + 2)) : ℝ) : ℂ) *
            Ex (θ * (p : ℝ))
        else 0) =
      (∑ p ∈ hiI N, if p ≡ c [MOD 18] then ((T_tail N c p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
      ((R_M3_main N : ℂ) * ∑ p ∈ hiI N,
        if p ≡ c [MOD 18] then ((w_tail_sm N c p * B_U N p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpc : p ≡ c [MOD 18]
    · simp only [hpc, ↓reduceIte, tailSplit_core_eq, G_tw]; push_cast; ring
    · simp [hpc]
  rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hmn_nn : 0 ≤ modelNorm5 (z_chen N - 1) := (modelNorm5_pos _).le
  rw [abs_of_nonneg (mul_nonneg hlog_nn hmn_nn)]
  have hinner_le : ‖(∑ p ∈ hiI N, if p ≡ c [MOD 18] then ((T_tail N c p * (B_U N p * R_M3_sum N p) : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0) -
        ((R_M3_main N : ℂ) * ∑ p ∈ hiI N,
          if p ≡ c [MOD 18] then ((w_tail_sm N c p * B_U N p * G_tw N c p : ℝ) : ℂ) * Ex (θ * (p : ℝ)) else 0)‖ ≤
      3 * (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) := by
    have htri : ∀ x y z w : ℂ, ‖x - w‖ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - w‖ := fun x y z w => by
      calc ‖x - w‖ = ‖(x - y) + (y - z) + (z - w)‖ := by ring_nf
        _ ≤ ‖(x - y) + (y - z)‖ + ‖z - w‖ := norm_add_le _ _
        _ ≤ ‖x - y‖ + ‖y - z‖ + ‖z - w‖ := add_le_add (norm_add_le _ _) le_rfl
    have hr1 : (2 * (N : ℝ)) ^ (1 - 1 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have hr2 : (2 * (N : ℝ)) ^ (1 - 10 / 10000 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)
    have htri' := (htri _ _ _ _).trans (add_le_add (add_le_add hAB_app hBC_app) hCD_app)
    linarith [htri', hr1, hr2]
  have hmn_le : modelNorm5 (z_chen N - 1) ≤ (Cm + 1) * (Real.log (2 * (N : ℝ)) + 1) := by
    have hz_le : ((z_chen N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hz : (z_chen N : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hp1 : (2 * (N : ℝ)) ^ (1 / 8 : ℝ) ≤ 2 * (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)).trans_eq (Real.rpow_one _)
      rw [Nat.cast_sub (by omega : 1 ≤ z_chen N)]; simp; linarith
    have hm1 := (hCm (z_chen N - 1) (by omega)).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < z_chen N - 1)) hz_le) hCm_pos.le)
    nlinarith [hm1, hCm_pos.le, hlog_nn]
  have hpref : Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * 3 ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := by
    calc Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * 3
        ≤ (Real.log (2 * (N : ℝ)) + 1) * ((Cm + 1) * (Real.log (2 * (N : ℝ)) + 1)) * 3 := by gcongr; linarith
      _ = 3 * (Cm + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      _ ≤ 10000 * (Cm + 1) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by gcongr; linarith [hCm_pos]
      _ ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) := hlog2N
  calc (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) * ‖_‖
      ≤ (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1)) * (3 * (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ)) := by gcongr
    _ = (Real.log (2 * (N : ℝ)) * modelNorm5 (z_chen N - 1) * 3) * (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) := by ring
    _ ≤ (2 * (N : ℝ)) ^ (1 / 1000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 54 / 1000000 : ℝ) := by gcongr
    _ = (2 * (N : ℝ)) ^ (1 - 53 / 1000000 : ℝ) := by rw [← Real.rpow_add h2N_pos]; congr 1; norm_num
    _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num)

lemma stage2_tail_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => tailSplit_sieved N c p - Surr_tail N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ) := by
  have hrp2 := rpow_ev_ge_2c (4 : ℝ) (by norm_num : (0 : ℝ) < 1 / 10000000)
  filter_upwards [tail_sieved_major_bound inps exps, tailSplit_sieved_minor_bound exps,
      Surr_tail_minor_bound exps inps, hrp2, eventually_ge_atTop 10] with
      N hmaj hmin1 hmin2 h4 hN10 c hc θ
  have h2N1 : (1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  by_cases hM : ChenBridge.IsMajorArc N θ
  · exact (hmaj c hc θ hM).trans (Real.rpow_le_rpow_of_exponent_le h2N1 (by norm_num))
  · have hsub : realFourier (winI N) (fun p => tailSplit_sieved N c p - Surr_tail N c p) θ =
        realFourier (winI N) (tailSplit_sieved N c) θ - realFourier (winI N) (Surr_tail N c) θ := by
      simp only [realFourier, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by push_cast; ring
    rw [hsub]
    calc ‖realFourier (winI N) (tailSplit_sieved N c) θ - realFourier (winI N) (Surr_tail N c) θ‖
        ≤ ‖realFourier (winI N) (tailSplit_sieved N c) θ‖ + ‖realFourier (winI N) (Surr_tail N c) θ‖ := norm_sub_le _ _
      _ ≤ (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) + (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := add_le_add
            (hmin1 c hc θ hM) (hmin2 c hc θ hM)
      _ = 2 * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by ring
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000000 : ℝ) * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ) := by gcongr; linarith
      _ = (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ) := by
          rw [← Real.rpow_add h2N_pos]; congr 1; ring

end Stage2EFinal

end CompactCramer
