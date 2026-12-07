import Conjectures.Cuts.DraftChen10

namespace DraftStage1

open scoped BigOperators Classical
open Finset Filter
open Task73ba2e7b574_proof
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley FareyBrun
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

noncomputable def iterFourFifth : ℕ → ℕ → ℕ
  | 0, n => n
  | j + 1, n => Nat.floor (((iterFourFifth j n : ℕ) : ℝ) ^ (4 / 5 : ℝ))

lemma iterFourFifth_le_self (n : ℕ) : ∀ j, iterFourFifth j n ≤ n := by
  intro j
  induction j with
  | zero => simp [iterFourFifth]
  | @succ j ih =>
    dsimp [iterFourFifth]
    have h1 : ((iterFourFifth j n : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤ (iterFourFifth j n : ℝ) := by
      by_cases h0 : iterFourFifth j n = 0
      · simp [h0]
      · have hge1 : (1 : ℝ) ≤ (iterFourFifth j n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        exact (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact (Nat.floor_le_of_le (h1.trans (by exact_mod_cast ih)))

lemma iterFourFifth_antitone (n : ℕ) : ∀ j, iterFourFifth (j + 1) n ≤ iterFourFifth j n := by
  intro j
  dsimp [iterFourFifth]
  by_cases h0 : iterFourFifth j n = 0
  · simp [h0]
  · have hge1 : (1 : ℝ) ≤ (iterFourFifth j n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have h1 : ((iterFourFifth j n : ℕ) : ℝ) ^ (4 / 5 : ℝ) ≤ (iterFourFifth j n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact Nat.floor_le_of_le h1

lemma iterFourFifth_le_of_le {n : ℕ} : ∀ {j k : ℕ}, j ≤ k → iterFourFifth k n ≤ iterFourFifth j n := by
  intro j k hjk
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact (iterFourFifth_antitone n _).trans ih

lemma iterFourFifth_lt_succ_rpow (n : ℕ) (j : ℕ) :
    ((iterFourFifth j n : ℕ) : ℝ) < ((iterFourFifth (j + 1) n + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
  dsimp [iterFourFifth]
  have hlt := Nat.lt_floor_add_one (((iterFourFifth j n : ℕ) : ℝ) ^ (4 / 5 : ℝ))
  have hlt' : ((iterFourFifth j n : ℕ) : ℝ) ^ (4 / 5 : ℝ) <
      ((Nat.floor (((iterFourFifth j n : ℕ) : ℝ) ^ (4 / 5 : ℝ)) + 1 : ℕ) : ℝ) := by
    push_cast; exact hlt
  have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlt' (by norm_num : (0 : ℝ) < 5 / 4)
  rw [← Real.rpow_mul (Nat.cast_nonneg _)] at hr
  norm_num at hr
  simpa using hr

lemma iterFourFifth_real_le (n : ℕ) : ∀ j, (iterFourFifth j n : ℝ) ≤ (n : ℝ) ^ ((4 / 5 : ℝ) ^ j) := by
  intro j
  induction j with
  | zero => simp [iterFourFifth]
  | @succ j ih =>
    dsimp [iterFourFifth]
    have hfl : (Nat.floor (((iterFourFifth j n : ℕ) : ℝ) ^ (4 / 5 : ℝ)) : ℝ) ≤
        ((iterFourFifth j n : ℕ) : ℝ) ^ (4 / 5 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hr := Real.rpow_le_rpow (Nat.cast_nonneg _) ih (by norm_num : (0 : ℝ) ≤ 4 / 5)
    rw [← Real.rpow_mul (Nat.cast_nonneg _)] at hr
    simpa [pow_succ] using hfl.trans hr

lemma iterFourFifth_terminates (n : ℕ) :
    iterFourFifth (4 * Nat.log 2 n + 10) n ≤ 1 := by
  have hreal := iterFourFifth_real_le n (4 * Nat.log 2 n + 10)
  by_cases hn : n ≤ 1
  · have := iterFourFifth_le_self n (4 * Nat.log 2 n + 10)
    omega
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow4 : (4 / 5 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
    have hpow : (4 / 5 : ℝ) ^ (4 * Nat.log 2 n + 10) ≤ (1 / 2 : ℝ) ^ (Nat.log 2 n + 1) := by
      have h1 : (4 / 5 : ℝ) ^ (4 * Nat.log 2 n + 10) ≤ (4 / 5 : ℝ) ^ (4 * (Nat.log 2 n + 1)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (4 / 5 : ℝ) ^ (4 * (Nat.log 2 n + 1)) = ((4 / 5 : ℝ) ^ 4) ^ (Nat.log 2 n + 1) := by rw [pow_mul]
      rw [h2] at h1
      exact h1.trans (pow_le_pow_left₀ (by positivity) hpow4 _)
    have hnlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hrpow_lt : (n : ℝ) ^ ((4 / 5 : ℝ) ^ (4 * Nat.log 2 n + 10)) < 2 := by
      have hle1 : (n : ℝ) ^ ((4 / 5 : ℝ) ^ (4 * Nat.log 2 n + 10)) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) ^ (Nat.log 2 n + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 hpow
      have hlt2 : (n : ℝ) ^ ((1 / 2 : ℝ) ^ (Nat.log 2 n + 1)) < ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ ((1 / 2 : ℝ) ^ (Nat.log 2 n + 1)) :=
        Real.rpow_lt_rpow hnpos.le hnlt (by positivity)
      rw [← Real.rpow_natCast (2 : ℝ) (Nat.log 2 n + 1), ← Real.rpow_mul (by norm_num)] at hlt2
      have hmul1 : ((Nat.log 2 n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 1 := by
        have hpos_m : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
          intro m; induction m with
          | zero => norm_num
          | succ m ihm =>
            have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            push_cast; rw [pow_succ]; linarith
        have := hpos_m (Nat.log 2 n + 1)
        calc ((Nat.log 2 n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (Nat.log 2 n + 1)
            ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) * (1 / 2 : ℝ) ^ (Nat.log 2 n + 1) := by gcongr
          _ = (2 * (1 / 2 : ℝ)) ^ (Nat.log 2 n + 1) := (mul_pow _ _ _).symm
          _ = 1 := by norm_num
      have hr2 : (2 : ℝ) ^ (((Nat.log 2 n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (Nat.log 2 n + 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul1
      rw [Real.rpow_one] at hr2
      exact (hle1.trans_lt hlt2).trans_le hr2
    have hlt2 : (iterFourFifth (4 * Nat.log 2 n + 10) n : ℝ) < 2 := hreal.trans_lt hrpow_lt
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt2)

lemma sum_linear_fourfifth_pow_le_85 (J : ℕ) :
    ∑ j ∈ Finset.range J, (9 + 2 * (j : ℝ)) * (4 / 5 : ℝ) ^ j ≤ 85 := by
  have hterm : ∀ j : ℕ,
      (9 + 2 * (j : ℝ)) * (4 / 5 : ℝ) ^ j =
        (85 + 10 * (j : ℝ)) * (4 / 5 : ℝ) ^ j -
          (85 + 10 * ((j + 1 : ℕ) : ℝ)) * (4 / 5 : ℝ) ^ (j + 1) := by
    intro j; push_cast; rw [pow_succ]; ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  have htel : ∀ M : ℕ,
      ∑ j ∈ Finset.range M,
        ((85 + 10 * (j : ℝ)) * (4 / 5 : ℝ) ^ j -
          (85 + 10 * ((j + 1 : ℕ) : ℝ)) * (4 / 5 : ℝ) ^ (j + 1)) =
      85 - (85 + 10 * (M : ℝ)) * (4 / 5 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | @succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [htel J]
  have hnn : 0 ≤ (85 + 10 * (J : ℝ)) * (4 / 5 : ℝ) ^ J := by positivity
  linarith

lemma sum_geom_quarter_le (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / 16 : ℝ) ^ j ≤ 16 / 15 := by
  have hterm : ∀ j : ℕ, (1 / 16 : ℝ) ^ j = (16 / 15 : ℝ) * ((1 / 16 : ℝ) ^ j - (1 / 16 : ℝ) ^ (j + 1)) := by
    intro j; rw [pow_succ]; ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
  have htel : ∀ M : ℕ,
      ∑ j ∈ Finset.range M, ((1 / 16 : ℝ) ^ j - (1 / 16 : ℝ) ^ (j + 1)) = 1 - (1 / 16 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | @succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel J]
  have hnn : 0 ≤ (1 / 16 : ℝ) ^ J := by positivity
  nlinarith

lemma mertensSecond_K0_quarter :
    ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4 := by
  obtain ⟨C, hC0, hC⟩ := mertensSecond
  let K₀ : ℕ := max 100 (Nat.ceil (Real.exp (200 * C)) + 10)
  refine ⟨K₀, le_max_left _ _, fun a b haK hab hb_pow => ?_⟩
  have ha100 : 100 ≤ a := (le_max_left _ _).trans haK
  have hK_exp : Real.exp (200 * C) ≤ (K₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 10) (le_max_right 100 _))
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hCa := hC (a : ℝ) ha2
  have hCb := hC (b : ℝ) hb2
  rw [Nat.floor_natCast] at hCa hCb
  have hsum_eq : ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p =
      primeReciprocalSum b - primeReciprocalSum a := by
    unfold primeReciprocalSum primesUpTo
    have hsub : (Finset.range (a + 1)).filter Nat.Prime ⊆ (Finset.range (b + 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hsdiff : ((Finset.range (b + 1)).filter Nat.Prime) \ ((Finset.range (a + 1)).filter Nat.Prime) =
        (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      by_cases hp : Nat.Prime p
      · simp [hp]; omega
      · simp [hp]
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hdiff_err : primeReciprocalSum b - primeReciprocalSum a ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) + (C / Real.log (b : ℝ) + C / Real.log (a : ℝ)) := by
    linarith [(abs_le.mp hCa).1, (abs_le.mp hCb).2]
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hloga_ge : 200 * C ≤ Real.log (a : ℝ) := by
    have hle : Real.exp (200 * C) ≤ (a : ℝ) := hK_exp.trans (by exact_mod_cast haK)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
  have hC_div_a : C / Real.log (a : ℝ) ≤ 1 / 200 := by
    rw [div_le_iff₀ hloga_pos]; linarith
  have hC_div_b : C / Real.log (b : ℝ) ≤ 1 / 200 :=
    (div_le_div_of_nonneg_left hC0.le hloga_pos (Real.log_le_log (by linarith) (by exact_mod_cast hab))).trans hC_div_a
  have hlog_a1 : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (a : ℝ) * (1 + 1 / 400) := by
    have ha_pos : (0 : ℝ) < a := by linarith
    have hdiv : ((a + 1 : ℕ) : ℝ) = (a : ℝ) * (1 + 1 / (a : ℝ)) := by push_cast; field_simp
    rw [hdiv, Real.log_mul ha_pos.ne' (by positivity)]
    have h1a : Real.log (1 + 1 / (a : ℝ)) ≤ 1 / (a : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (a : ℝ) by positivity)
      linarith
    have ha4 : (1 : ℝ) / (a : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha100)
    have hlog100 : (4 : ℝ) ≤ Real.log (a : ℝ) := by
      have hexp4 : Real.exp 4 < (100 : ℝ) := by
        have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : 4 ≠ 0)
        linarith
      exact (Real.log_le_log (Real.exp_pos 4) (hexp4.le.trans (by exact_mod_cast ha100))).trans' (by simp)
    nlinarith
  have hlogb_le : Real.log (b : ℝ) ≤ (5 / 4 : ℝ) * (1 + 1 / 400) * Real.log (a : ℝ) := by
    have h1 := Real.log_le_log (by linarith) hb_pow
    rw [Real.log_rpow (by positivity)] at h1
    nlinarith
  have hloglog : Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) ≤ 235 / 1000 := by
    rw [← Real.log_div hlogb_pos.ne' hloga_pos.ne']
    have hdiv_le : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ (5 / 4 : ℝ) * (1 + 1 / 400) :=
      (div_le_iff₀ hloga_pos).mpr (by nlinarith)
    have hexp_235 : (5 / 4 : ℝ) * (1 + 1 / 400) ≤ Real.exp (235 / 1000) := by
      have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 235 / 1000 by norm_num) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs ⊢
      linarith
    have hlog_le := Real.log_le_log (div_pos hlogb_pos hloga_pos) (hdiv_le.trans hexp_235)
    simpa [Real.log_exp] using hlog_le
  rw [hsum_eq]
  linarith

private lemma nat_interval_cut_cover_tight (cut : ℕ → ℕ) (p : ℕ) :
    ∀ m : ℕ, cut m + 1 ≤ p → p < cut 0 + 1 →
      ∃ j < m, cut (j + 1) + 1 ≤ p ∧ p < cut j + 1
  | 0, h0, hlt0 => by omega
  | m + 1, hm1, h0 =>
    if hm : cut m + 1 ≤ p then
      let ⟨j, hj, h1, h2⟩ := nat_interval_cut_cover_tight cut p m hm h0
      ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    else ⟨m, Nat.lt_succ_self m, hm1, by omega⟩

private lemma one_le_finset_prod_real' {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ s, 1 ≤ g x) : 1 ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha := hg a (Finset.mem_insert_self a s)
    have ih' := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    exact one_le_mul_of_one_le_of_one_le ha ih'

private lemma finset_prod_le_prod_real' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag ih' hs0 (ha0.trans hag)

lemma brun_block_partition_tight :
    ∃ K₀ Cfin : ℕ, 100 ≤ K₀ ∧ 0 < Cfin ∧
      (∀ a b : ℕ, K₀ ≤ a → a ≤ b → (b : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) →
        ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 4) ∧
      ∀ lo hi : ℕ, 5 ≤ lo → lo ≤ hi →
        ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (P : ι → Finset ℕ) (r : ι → ℕ),
          Fintype.card ι ≤ K₀ + 4 * Nat.log 2 (max 1 (hi - 1)) + 12 ∧
          (∀ j : ι, ∀ p ∈ P j, Nat.Prime p ∧ lo ≤ p ∧ p < hi ∧ 5 ≤ p) ∧
          Pairwise (fun j k => Disjoint (P j) (P k)) ∧
          (∀ p ∈ Finset.Ico lo hi, Nat.Prime p → ∃ j : ι, p ∈ P j) ∧
          (∀ j : ι, ∑ p ∈ P j, (1 : ℝ) / p ≤ 1 / 4) ∧
          (∀ j : ι, 6 ≤ r j ∨ (∀ p ∈ P j, K₀ < p)) ∧
          (∑ j : ι, (∑ p ∈ P j, (1 : ℝ) / p) ^ (2 * r j + 1) / ((2 * r j + 1).factorial : ℝ) /
              ∏ p ∈ P j, (1 - 1 / (p : ℝ)) ≤ 1 / 1000000000) ∧
          (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
            (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ (Cfin : ℝ) * (hi : ℝ) ^ (85 : ℕ)) := by
  obtain ⟨K₀, hK₀100, hMK⟩ := mertensSecond_K0_quarter
  let Cfin : ℕ := Nat.ceil (∏ p ∈ (Finset.Icc 5 K₀).filter Nat.Prime, (p : ℝ) ^ 13)
  have hCfin_pos : 0 < Cfin := by
    apply Nat.ceil_pos.mpr
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) 13
  refine ⟨K₀, Cfin, hK₀100, hCfin_pos, hMK, fun lo hi hlo5 hlohi => ?_⟩
  let hi1 : ℕ := max 1 (hi - 1)
  let B : ℕ := max (lo - 1) K₀
  let J : ℕ := if hi ≤ B + 1 then 0 else 4 * Nat.log 2 hi1 + 10
  let cut : ℕ → ℕ := fun j => max B (iterFourFifth j hi1)
  let smallPrimes : Finset ℕ := (Finset.Ico lo (min hi (B + 1))).filter Nat.Prime
  let ι := {p : ℕ // p ∈ smallPrimes} ⊕ Fin J
  let P : ι → Finset ℕ := Sum.elim (fun q => ({q.1} : Finset ℕ))
    (fun j => (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime)
  let r : ι → ℕ := Sum.elim (fun _ => 6) (fun j => 4 + j.1)
  refine ⟨ι, inferInstance, inferInstance, P, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have hsm_card : smallPrimes.card ≤ K₀ :=
      (Finset.card_le_card hsm_sub).trans (by simp [Nat.card_Icc])
    have hJ_le : J ≤ 4 * Nat.log 2 (max 1 (hi - 1)) + 10 := by
      dsimp [J, hi1]; split_ifs <;> omega
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  · -- P j elements
    intro i p hp
    rcases i with q | j
    · simp only [P, Sum.elim_inl, Finset.mem_singleton] at hp
      subst hp
      have hq := q.2; simp only [smallPrimes, Finset.mem_filter, Finset.mem_Ico] at hq
      exact ⟨hq.2, hq.1.1, lt_of_lt_of_le hq.1.2 (min_le_left _ _), le_trans hlo5 hq.1.1⟩
    · simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp
      have hnot : ¬ hi ≤ B + 1 := by
        by_contra hc; simp [J, hc] at j; exact Fin.elim0 j
      have hcut_le_hi1 : cut j.1 ≤ hi1 := by
        dsimp [cut, hi1]; exact max_le (by omega) (iterFourFifth_le_self hi1 j.1)
      have hB_le : B ≤ cut (j.1 + 1) := le_max_left _ _
      exact ⟨hp.2, by omega, by omega, by omega⟩
  · -- Pairwise disjoint
    intro i₁ i₂ hne
    rcases i₁ with q₁ | j₁ <;> rcases i₂ with q₂ | j₂
    · have hne' : q₁.1 ≠ q₂.1 := fun heq => hne (congrArg Sum.inl (Subtype.ext heq))
      simp only [P, Sum.elim_inl, Finset.disjoint_singleton_left, Finset.mem_singleton]
      exact hne'
    · simp only [P, Sum.elim_inl, Sum.elim_inr, Finset.disjoint_singleton_left,
        Finset.mem_filter, Finset.mem_Ico]
      have hq₁ := q₁.2; simp only [smallPrimes, Finset.mem_filter, Finset.mem_Ico] at hq₁
      have hB_le : B ≤ cut (j₂.1 + 1) := le_max_left _ _
      omega
    · simp only [P, Sum.elim_inr, Sum.elim_inl, Finset.disjoint_singleton_right,
        Finset.mem_filter, Finset.mem_Ico]
      have hq₂ := q₂.2; simp only [smallPrimes, Finset.mem_filter, Finset.mem_Ico] at hq₂
      have hB_le : B ≤ cut (j₁.1 + 1) := le_max_left _ _
      omega
    · have hne' : j₁.1 ≠ j₂.1 := fun heq => hne (congrArg Sum.inr (Fin.ext heq))
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have hmono : cut j₂.1 ≤ cut (j₁.1 + 1) := by
          dsimp [cut]; exact max_le_max_left B (iterFourFifth_le_of_le hlt)
        omega
      · have hmono : cut j₁.1 ≤ cut (j₂.1 + 1) := by
          dsimp [cut]; exact max_le_max_left B (iterFourFifth_le_of_le hlt)
        omega
  · -- cover
    intro p hpI hpp
    rw [Finset.mem_Ico] at hpI
    by_cases hltB : p < B + 1
    · have hmem : p ∈ smallPrimes :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpI.1, lt_min hpI.2 hltB⟩, hpp⟩
      exact ⟨Sum.inl ⟨p, hmem⟩, by simp [P]⟩
    · have hnot : ¬ hi ≤ B + 1 := by omega
      have hJeq : J = 4 * Nat.log 2 hi1 + 10 := by dsimp [J]; simp [hnot]
      have hcut0 : cut 0 = hi1 := by dsimp [cut, iterFourFifth]; omega
      have hcutJ : cut J = B := by
        dsimp [cut]; rw [hJeq]
        have ht := iterFourFifth_terminates hi1
        exact max_eq_left (by omega)
      have hcut_lo : cut J + 1 ≤ p := by rw [hcutJ]; omega
      have hcut_hi : p < cut 0 + 1 := by rw [hcut0]; omega
      obtain ⟨j, hj, h1, h2⟩ := nat_interval_cut_cover_tight cut p J hcut_lo hcut_hi
      exact ⟨Sum.inr ⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hpp⟩⟩
  · -- ∑ 1/p ≤ 1/4 for every block
    intro i
    rcases i with q | j
    · simp only [P, Sum.elim_inl, Finset.sum_singleton]
      have hq5 : (5 : ℝ) ≤ q.1 := by
        have := (Finset.mem_filter.mp q.2).1
        exact_mod_cast le_trans hlo5 (Finset.mem_Ico.mp this).1
      rw [one_div_le (by linarith) (by norm_num)]
      linarith
    · simp only [P, Sum.elim_inr]
      have hK_cut : K₀ ≤ cut (j.1 + 1) := le_trans (le_max_right _ _) (le_max_left _ _)
      have hmono : cut (j.1 + 1) ≤ cut j.1 :=
        max_le_max_left B (iterFourFifth_antitone hi1 j.1)
      have hpow : (cut j.1 : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
        have hlt := iterFourFifth_lt_succ_rpow hi1 j.1
        have h1 : (B : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
          have hB_cut : B ≤ cut (j.1 + 1) := le_max_left _ _
          have hB_le : (B : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ cut (j.1 + 1) + 1)
          exact hB_le.trans (by
            have hge1 : (1 : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ cut (j.1 + 1) + 1)
            exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)))
        have h2 : (iterFourFifth j.1 hi1 : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
          refine hlt.le.trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
          exact_mod_cast (Nat.add_le_add_right (le_max_right B _) 1)
        change ((max B (iterFourFifth j.1 hi1) : ℕ) : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)
        rw [Nat.cast_max]; exact max_le h1 h2
      exact hMK (cut (j.1 + 1)) (cut j.1) hK_cut hmono hpow
  · -- r_j ≥ 6 or K₀ < p
    intro i
    rcases i with q | j
    · left; simp [r]
    · right; intro p hp
      simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp
      have hB : K₀ ≤ cut (j.1 + 1) := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
  · -- error sum ≤ 1 / 1000000000
    rw [Fintype.sum_sum_type]
    have hsm_tail :
        ∑ q : {p : ℕ // p ∈ smallPrimes},
          (∑ p ∈ P (Sum.inl q), 1 / (p : ℝ)) ^ (2 * r (Sum.inl q) + 1) /
            ((2 * r (Sum.inl q) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inl q), (1 - 1 / (p : ℝ))) ≤ 1 / 2000000000 := by
      have hterm_sm : ∀ q : {p : ℕ // p ∈ smallPrimes},
          (∑ p ∈ P (Sum.inl q), 1 / (p : ℝ)) ^ (2 * r (Sum.inl q) + 1) /
            ((2 * r (Sum.inl q) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inl q), (1 - 1 / (p : ℝ))) ≤
          (1 / 1000000000000000 : ℝ) * (1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1))) := by
        intro q
        have hq5 : 5 ≤ q.1 := by
          have := (Finset.mem_filter.mp q.2).1
          exact le_trans hlo5 (Finset.mem_Ico.mp this).1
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
      calc ∑ q : {p : ℕ // p ∈ smallPrimes}, _
          ≤ ∑ q : {p : ℕ // p ∈ smallPrimes},
              (1 / 1000000000000000 : ℝ) * (1 / ((q.1 : ℝ) * ((q.1 : ℝ) - 1))) :=
            Finset.sum_le_sum (fun q _ => hterm_sm q)
        _ = (1 / 1000000000000000 : ℝ) * ∑ p ∈ smallPrimes, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [← Finset.mul_sum]
            congr 1; rw [Finset.univ_eq_attach]
            exact Finset.sum_attach smallPrimes (fun p => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
        _ ≤ (1 / 1000000000000000 : ℝ) * (1 / 4) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply sum_inv_mul_sub_one_le
            intro p hp
            rw [Finset.mem_filter, Finset.mem_Ico] at hp
            exact le_trans hlo5 hp.1.1
        _ ≤ 1 / 2000000000 := by norm_num
    have hlg_tail :
        ∑ j : Fin J,
          (∑ p ∈ P (Sum.inr j), 1 / (p : ℝ)) ^ (2 * r (Sum.inr j) + 1) /
            ((2 * r (Sum.inr j) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inr j), (1 - 1 / (p : ℝ))) ≤ 1 / 2000000000 := by
      have hterm_lg : ∀ j : Fin J,
          (∑ p ∈ P (Sum.inr j), 1 / (p : ℝ)) ^ (2 * r (Sum.inr j) + 1) /
            ((2 * r (Sum.inr j) + 1).factorial : ℝ) /
            (∏ p ∈ P (Sum.inr j), (1 - 1 / (p : ℝ))) ≤
          (1 / 50000000000 : ℝ) * (1 / 16 : ℝ) ^ j.1 := by
        intro j
        simp only [P, r, Sum.elim_inr]
        have hK_cut : K₀ ≤ cut (j.1 + 1) := le_trans (le_max_right _ _) (le_max_left _ _)
        have hmono : cut (j.1 + 1) ≤ cut j.1 := max_le_max_left B (iterFourFifth_antitone hi1 j.1)
        have hpow : (cut j.1 : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
          have hlt := iterFourFifth_lt_succ_rpow hi1 j.1
          have h1 : (B : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
            have hB_cut : B ≤ cut (j.1 + 1) := le_max_left _ _
            have hB_le : (B : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ cut (j.1 + 1) + 1)
            have hge1 : (1 : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ cut (j.1 + 1) + 1)
            exact hB_le.trans ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)))
          have h2 : (iterFourFifth j.1 hi1 : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
            refine hlt.le.trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
            exact_mod_cast (Nat.add_le_add_right (le_max_right B _) 1)
          change ((max B (iterFourFifth j.1 hi1) : ℕ) : ℝ) ≤ ((cut (j.1 + 1) + 1 : ℕ) : ℝ) ^ (5 / 4 : ℝ)
          rw [Nat.cast_max]; exact max_le h1 h2
        have hsum_le := hMK (cut (j.1 + 1)) (cut j.1) hK_cut hmono hpow
        have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime, (1 : ℝ) / p :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        have hw_mem : ∀ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 := by
          intro p hp
          have hp_pos : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
          exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact hp_pos⟩
        have hprod_ge : 3 / 4 ≤ ∏ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            (1 - (1 : ℝ) / p) := by
          have := one_sub_sum_le_prod_one_sub _ _ hw_mem
          linarith
        have hnum : (∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
            (1 : ℝ) / p) ^ (2 * (4 + j.1) + 1) ≤ (1 / 4 : ℝ) ^ (9 + 2 * j.1) := by
          have heq : 2 * (4 + j.1) + 1 = 9 + 2 * j.1 := by ring
          rw [heq]; exact pow_le_pow_left₀ hsum_nn hsum_le _
        have hfact_ge : ((Nat.factorial 9 : ℕ) : ℝ) ≤ ((Nat.factorial (2 * (4 + j.1) + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hfact_pos : (0 : ℝ) < ((Nat.factorial 9 : ℕ) : ℝ) := by positivity
        have hpow_eq : (1 / 4 : ℝ) ^ (9 + 2 * j.1) = (1 / 4 : ℝ) ^ 9 * (1 / 16 : ℝ) ^ j.1 := by
          rw [pow_add, pow_mul]; norm_num
        have hdiv1 :
            (∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
                (1 : ℝ) / p) ^ (2 * (4 + j.1) + 1) /
              ((Nat.factorial (2 * (4 + j.1) + 1) : ℕ) : ℝ) /
              (∏ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
            ((1 / 4 : ℝ) ^ 9 * (1 / 16 : ℝ) ^ j.1) / (Nat.factorial 9 : ℝ) / (3 / 4) := by
          have hnum_div : (∑ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime,
              (1 : ℝ) / p) ^ (2 * (4 + j.1) + 1) / ((Nat.factorial (2 * (4 + j.1) + 1) : ℕ) : ℝ) ≤
              ((1 / 4 : ℝ) ^ 9 * (1 / 16 : ℝ) ^ j.1) / (Nat.factorial 9 : ℝ) := by
            rw [← hpow_eq]; exact div_le_div₀ (by positivity) hnum hfact_pos hfact_ge
          calc _ ≤ ((1 / 4 : ℝ) ^ 9 * (1 / 16 : ℝ) ^ j.1) / (Nat.factorial 9 : ℝ) /
                  (∏ p ∈ (Finset.Ico (cut (j.1 + 1) + 1) (cut j.1 + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) :=
                div_le_div_of_nonneg_right hnum_div (by linarith)
            _ ≤ ((1 / 4 : ℝ) ^ 9 * (1 / 16 : ℝ) ^ j.1) / (Nat.factorial 9 : ℝ) / (3 / 4) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod_ge
        have hconst : (1 / 4 : ℝ) ^ 9 / (Nat.factorial 9 : ℝ) / (3 / 4) ≤ 1 / 50000000000 := by
          norm_num [Nat.factorial]
        calc _ ≤ ((1 / 4 : ℝ) ^ 9 * (1 / 16 : ℝ) ^ j.1) / (Nat.factorial 9 : ℝ) / (3 / 4) := hdiv1
          _ = ((1 / 4 : ℝ) ^ 9 / (Nat.factorial 9 : ℝ) / (3 / 4)) * (1 / 16 : ℝ) ^ j.1 := by ring
          _ ≤ (1 / 50000000000 : ℝ) * (1 / 16 : ℝ) ^ j.1 := mul_le_mul_of_nonneg_right hconst (by positivity)
      calc ∑ j : Fin J, _
          ≤ ∑ j : Fin J, (1 / 50000000000 : ℝ) * (1 / 16 : ℝ) ^ j.1 := Finset.sum_le_sum (fun j _ => hterm_lg j)
        _ = (1 / 50000000000 : ℝ) * ∑ j ∈ Finset.range J, (1 / 16 : ℝ) ^ j := by
            rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
        _ ≤ (1 / 50000000000 : ℝ) * (16 / 15) :=
            mul_le_mul_of_nonneg_left (sum_geom_quarter_le J) (by norm_num)
        _ ≤ 1 / 2000000000 := by norm_num
    exact (add_le_add hsm_tail hlg_tail).trans (by norm_num)
  · -- selectedProduct ≤ Cfin * hi^85
    intro f hf
    rw [mem_choices] at hf
    unfold selectedProduct
    have hdisj_i : Pairwise (fun j k => Disjoint (P j) (P k)) := by
      intro i₁ i₂ hne
      rcases i₁ with q₁ | j₁ <;> rcases i₂ with q₂ | j₂
      · have hne' : q₁.1 ≠ q₂.1 := fun heq => hne (congrArg Sum.inl (Subtype.ext heq))
        simp only [P, Sum.elim_inl, Finset.disjoint_singleton_left, Finset.mem_singleton]; exact hne'
      · simp only [P, Sum.elim_inl, Sum.elim_inr, Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_Ico]
        have hq₁ := q₁.2; simp only [smallPrimes, Finset.mem_filter, Finset.mem_Ico] at hq₁
        have hB_le : B ≤ cut (j₂.1 + 1) := le_max_left _ _; omega
      · simp only [P, Sum.elim_inr, Sum.elim_inl, Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_Ico]
        have hq₂ := q₂.2; simp only [smallPrimes, Finset.mem_filter, Finset.mem_Ico] at hq₂
        have hB_le : B ≤ cut (j₁.1 + 1) := le_max_left _ _; omega
      · have hne' : j₁.1 ≠ j₂.1 := fun heq => hne (congrArg Sum.inr (Fin.ext heq))
        rw [Finset.disjoint_left]; intro p hp₁ hp₂
        simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · have hmono : cut j₂.1 ≤ cut (j₁.1 + 1) := max_le_max_left B (iterFourFifth_le_of_le hlt); omega
        · have hmono : cut j₁.1 ≤ cut (j₂.1 + 1) := max_le_max_left B (iterFourFifth_le_of_le hlt); omega
    have hdisj_f : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (f i₁) (f i₂) :=
      fun i₁ i₂ hne => (hdisj_i hne).mono (hf i₁).1 (hf i₂).1
    have hprod_split : (∏ p ∈ selected f, p) = ∏ i : ι, ∏ p ∈ f i, p := by
      unfold selected; exact Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hdisj_f i₁ i₂ hne)
    rw [hprod_split, Nat.cast_prod, Fintype.prod_sum_type]
    have hsm_prod : (∏ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ))) ≤ (Cfin : ℝ) := by
      have hterm : ∀ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ)) ≤ (q.1 : ℝ) ^ 13 := by
        intro q
        have hsub : f (Sum.inl q) ⊆ {q.1} := (hf (Sum.inl q)).1
        have hcard : (f (Sum.inl q)).card ≤ 13 := by simpa [r] using (hf (Sum.inl q)).2
        have hle1 : (∏ p ∈ f (Sum.inl q), (p : ℝ)) ≤ (q.1 : ℝ) ^ (f (Sum.inl q)).card := by
          have : ∀ p ∈ f (Sum.inl q), (p : ℝ) ≤ (q.1 : ℝ) := fun p hp => by rw [Finset.mem_singleton.mp (hsub hp)]
          calc ∏ p ∈ f (Sum.inl q), (p : ℝ)
              ≤ ∏ _p ∈ f (Sum.inl q), (q.1 : ℝ) := finset_prod_le_prod_real' _ _ _ (fun _ _ => by positivity) this
            _ = (q.1 : ℝ) ^ (f (Sum.inl q)).card := by simp
        have hq1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast (Finset.mem_filter.mp q.2).2.one_lt.le
        exact hle1.trans (pow_le_pow_right₀ hq1 hcard)
      have hprod_sm : (∏ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ))) ≤
          ∏ q : {p : ℕ // p ∈ smallPrimes}, (q.1 : ℝ) ^ 13 :=
        finset_prod_le_prod_real' _ _ _ (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity)) (fun q _ => hterm q)
      have hsub_K : smallPrimes ⊆ (Finset.Icc 5 K₀).filter Nat.Prime := by
        intro p hp; rw [Finset.mem_filter, Finset.mem_Ico] at hp; rw [Finset.mem_filter, Finset.mem_Icc]
        have hnot_big : lo - 1 ≤ K₀ := by
          by_contra hbig
          have hBeq : B = lo - 1 := max_eq_left (by omega)
          have : min hi (B + 1) ≤ lo := min_le_of_right_le (by omega)
          omega
        have hBeqK : B = K₀ := max_eq_right hnot_big
        exact ⟨⟨le_trans hlo5 hp.1.1, by omega⟩, hp.2⟩
      calc _ ≤ ∏ q : {p : ℕ // p ∈ smallPrimes}, (q.1 : ℝ) ^ 13 := hprod_sm
        _ = ∏ p ∈ smallPrimes, (p : ℝ) ^ 13 := by
            rw [Finset.univ_eq_attach]; exact Finset.prod_attach smallPrimes (fun p => (p : ℝ) ^ 13)
        _ ≤ ∏ p ∈ (Finset.Icc 5 K₀).filter Nat.Prime, (p : ℝ) ^ 13 := by
            have hprod_split_K : ∏ p ∈ (Finset.Icc 5 K₀).filter Nat.Prime, (p : ℝ) ^ 13 =
                (∏ p ∈ smallPrimes, (p : ℝ) ^ 13) *
                  (∏ p ∈ ((Finset.Icc 5 K₀).filter Nat.Prime \ smallPrimes), (p : ℝ) ^ 13) :=
              (Finset.prod_sdiff (f := fun p : ℕ => (p : ℝ) ^ 13) hsub_K).symm.trans (mul_comm _ _)
            have hge1 : 1 ≤ ∏ p ∈ ((Finset.Icc 5 K₀).filter Nat.Prime \ smallPrimes), (p : ℝ) ^ 13 := by
              apply one_le_finset_prod_real'; intro p hp
              have hp_mem := (Finset.mem_sdiff.mp hp).1
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp_mem).2.one_lt.le
              exact one_le_pow₀ hp1
            have hnn_sm : 0 ≤ ∏ p ∈ smallPrimes, (p : ℝ) ^ 13 := Finset.prod_nonneg (fun _ _ => by positivity)
            rw [hprod_split_K]; exact le_mul_of_one_le_right hnn_sm hge1
        _ ≤ (Cfin : ℝ) := Nat.le_ceil _
    have hlg_prod : (∏ j : Fin J, (∏ p ∈ f (Sum.inr j), (p : ℝ))) ≤ (hi : ℝ) ^ (85 : ℕ) := by
      have hterm : ∀ j : Fin J,
          (∏ p ∈ f (Sum.inr j), (p : ℝ)) ≤ ((hi : ℝ) ^ ((4 / 5 : ℝ) ^ j.1)) ^ (9 + 2 * j.1) := by
        intro j
        by_cases hne : (f (Sum.inr j)).Nonempty
        · obtain ⟨p₀, hp₀⟩ := hne
          have hp₀_mem := (hf (Sum.inr j)).1 hp₀
          simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hp₀_mem
          have hB_lt : B < cut j.1 := by
            have hc : B ≤ cut (j.1 + 1) := le_max_left _ _; omega
          have hcut_eq : cut j.1 = iterFourFifth j.1 hi1 :=
            max_eq_right (Nat.le_of_not_ge (fun h => by simp [cut, max_eq_left h] at hB_lt))
          have hi1_le_hi : (hi1 : ℝ) ≤ hi := by
            have : 5 ≤ hi := le_trans hlo5 hlohi
            exact_mod_cast (show max 1 (hi - 1) ≤ hi by omega)
          have hple : ∀ p ∈ f (Sum.inr j), (p : ℝ) ≤ (hi : ℝ) ^ ((4 / 5 : ℝ) ^ j.1) := by
            intro p hp
            have hpmem := (hf (Sum.inr j)).1 hp
            simp only [P, Sum.elim_inr, Finset.mem_filter, Finset.mem_Ico] at hpmem
            have hp_cut : (p : ℝ) ≤ iterFourFifth j.1 hi1 := by
              rw [← hcut_eq]; exact_mod_cast (by omega : p ≤ cut j.1)
            calc (p : ℝ) ≤ iterFourFifth j.1 hi1 := hp_cut
              _ ≤ (hi1 : ℝ) ^ ((4 / 5 : ℝ) ^ j.1) := iterFourFifth_real_le hi1 j.1
              _ ≤ (hi : ℝ) ^ ((4 / 5 : ℝ) ^ j.1) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hi1_le_hi (by positivity)
          have hprod_le : (∏ p ∈ f (Sum.inr j), (p : ℝ)) ≤
              ((hi : ℝ) ^ ((4 / 5 : ℝ) ^ j.1)) ^ (f (Sum.inr j)).card := by
            calc ∏ p ∈ f (Sum.inr j), (p : ℝ)
                ≤ ∏ _p ∈ f (Sum.inr j), (hi : ℝ) ^ ((4 / 5 : ℝ) ^ j.1) :=
                  finset_prod_le_prod_real' _ _ _ (fun _ _ => by positivity) hple
              _ = _ := by simp
          have hhi_ge1 : (1 : ℝ) ≤ (hi : ℝ) ^ ((4 / 5 : ℝ) ^ j.1) := by
            have : (1 : ℝ) ≤ hi := by exact_mod_cast (le_trans (by decide : 1 ≤ 5) (le_trans hlo5 hlohi))
            exact Real.one_le_rpow this (by positivity)
          have hcard : (f (Sum.inr j)).card ≤ 9 + 2 * j.1 := by
            have hc := (hf (Sum.inr j)).2; simp only [r, Sum.elim_inr] at hc; omega
          exact hprod_le.trans (pow_le_pow_right₀ hhi_ge1 hcard)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
          have : (1 : ℝ) ≤ (hi : ℝ) ^ ((4 / 5 : ℝ) ^ j.1) := by
            have : (1 : ℝ) ≤ hi := by exact_mod_cast (le_trans (by decide : 1 ≤ 5) (le_trans hlo5 hlohi))
            exact Real.one_le_rpow this (by positivity)
          exact one_le_pow₀ this
      have hprod_rpow : (∏ j : Fin J, (∏ p ∈ f (Sum.inr j), (p : ℝ))) ≤
          ∏ j : Fin J, (hi : ℝ) ^ ((9 + 2 * (j.1 : ℝ)) * (4 / 5 : ℝ) ^ j.1) := by
        apply finset_prod_le_prod_real'
        · intro j _; exact Finset.prod_nonneg (fun _ _ => by positivity)
        · intro j _
          have h1 := hterm j
          have hhi0 : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
          have heq : ((hi : ℝ) ^ ((4 / 5 : ℝ) ^ j.1)) ^ (9 + 2 * j.1) =
              (hi : ℝ) ^ ((9 + 2 * (j.1 : ℝ)) * (4 / 5 : ℝ) ^ j.1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hhi0]; congr 1; push_cast; ring
          exact h1.trans_eq heq
      have hhipos : (0 : ℝ) < hi := by
        exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 5) (le_trans hlo5 hlohi))
      rw [← Real.rpow_sum_of_pos hhipos] at hprod_rpow
      have hsum85 : ∑ j : Fin J, (9 + 2 * (j.1 : ℝ)) * (4 / 5 : ℝ) ^ j.1 ≤ 85 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (9 + 2 * (j : ℝ)) * (4 / 5 : ℝ) ^ j) J]
        exact sum_linear_fourfifth_pow_le_85 J
      have hhi1 : (1 : ℝ) ≤ hi := by
        exact_mod_cast (le_trans (by decide : 1 ≤ 5) (le_trans hlo5 hlohi))
      calc _ ≤ (hi : ℝ) ^ (∑ j : Fin J, (9 + 2 * (j.1 : ℝ)) * (4 / 5 : ℝ) ^ j.1) := hprod_rpow
        _ ≤ (hi : ℝ) ^ (85 : ℝ) := Real.rpow_le_rpow_of_exponent_le hhi1 hsum85
        _ = (hi : ℝ) ^ (85 : ℕ) := Real.rpow_natCast (hi : ℝ) 85
    have hsm_nn : 0 ≤ ∏ q : {p : ℕ // p ∈ smallPrimes}, (∏ p ∈ f (Sum.inl q), (p : ℝ)) :=
      Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    have hlg_nn : 0 ≤ ∏ j : Fin J, (∏ p ∈ f (Sum.inr j), (p : ℝ)) :=
      Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    simp only [Nat.cast_prod] at hsm_prod hlg_prod hsm_nn hlg_nn ⊢
    exact mul_le_mul hsm_prod hlg_prod hlg_nn (Nat.cast_nonneg Cfin)

/-! ### Elementary decreasing alternating sum & Bonferroni sieve block bounds -/

lemma alt_sum_range_bounds (c : ℕ → ℝ) (hc_nn : ∀ k, 0 ≤ c k) (hc_anti : ∀ k, c (k + 1) ≤ c k) :
    ∀ a n : ℕ,
      (if Even a then (0 : ℝ) else -c a) ≤ ∑ k ∈ Finset.Ico a (a + n), ((-1 : ℝ) ^ k * c k) ∧
      ∑ k ∈ Finset.Ico a (a + n), ((-1 : ℝ) ^ k * c k) ≤ (if Even a then c a else 0) := by
  intro a n
  induction n generalizing a with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
    split_ifs <;> simp [hc_nn a]
  | @succ n ih =>
    have hsplit : Finset.Ico a (a + (n + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    obtain ⟨ih1, ih2⟩ := ih (a + 1)
    by_cases ha : Even a
    · have ha1 : ¬ Even (a + 1) := by rwa [Nat.even_add_one, not_not]
      have hp1 : (-1 : ℝ) ^ a = 1 := ha.neg_one_pow
      simp only [ha, ↓reduceIte, ha1] at ih1 ih2 ⊢
      rw [hp1, one_mul]
      exact ⟨by linarith [hc_anti a], by linarith⟩
    · have ha1 : Even (a + 1) := by rw [Nat.even_add_one]; exact ha
      have hp1 : (-1 : ℝ) ^ a = -1 := (Nat.not_even_iff_odd.mp ha).neg_one_pow
      simp only [ha, ↓reduceIte, ha1] at ih1 ih2 ⊢
      rw [hp1]
      exact ⟨by linarith, by linarith [hc_anti a]⟩

lemma abs_alt_sum_Ico_le (c : ℕ → ℝ) (hc_nn : ∀ k, 0 ≤ c k) (hc_anti : ∀ k, c (k + 1) ≤ c k)
    (a b : ℕ) :
    |∑ k ∈ Finset.Ico a b, (-1 : ℝ) ^ k * c k| ≤ c a := by
  by_cases hab : a ≤ b
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨h1, h2⟩ := alt_sum_range_bounds c hc_nn hc_anti a n
    rw [abs_le]
    by_cases ha : Even a
    · simp only [ha, ↓reduceIte] at h1 h2; exact ⟨by linarith [hc_nn a], h2⟩
    · simp only [ha, ↓reduceIte] at h1 h2; exact ⟨h1, by linarith [hc_nn a]⟩
  · have hmt : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hmt, Finset.sum_empty, abs_zero]
    exact hc_nn a

noncomputable def elemSym (S : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ S.powersetCard k, ∏ p ∈ A, w p

lemma elemSym_nonneg (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) (k : ℕ) :
    0 ≤ elemSym S w k := by
  apply Finset.sum_nonneg; intro A hA
  exact Finset.prod_nonneg (fun p hp => hw p ((Finset.mem_powersetCard.mp hA).1 hp))

lemma elemSym_succ_mul_le (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * elemSym S w (k + 1) ≤ (∑ p ∈ S, w p) * elemSym S w k := by
  unfold elemSym
  have hL : ((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), ∏ p ∈ A, w p =
      ∑ A ∈ S.powersetCard (k + 1), ∑ p ∈ A, (w p * ∏ r ∈ A.erase p, w r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hcard : A.card = k + 1 := (Finset.mem_powersetCard.mp hA).2
    have hconst : ∑ p ∈ A, (w p * ∏ r ∈ A.erase p, w r) = ∑ _p ∈ A, ∏ r ∈ A, w r := by
      refine Finset.sum_congr rfl fun p hp => ?_
      exact Finset.mul_prod_erase A w hp
    rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  have hR : (∑ p ∈ S, w p) * ∑ B ∈ S.powersetCard k, ∏ r ∈ B, w r =
      ∑ B ∈ S.powersetCard k, ∑ p ∈ S, (w p * ∏ r ∈ B, w r) := by
    rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hL, hR]
  -- Pairwise bijection between {(A, p) : |A|=k+1, p ∈ A} and {(B, p) : |B|=k, p ∈ S \ B}
  have hsub_sum :
      (∑ A ∈ S.powersetCard (k + 1), ∑ p ∈ A, w p * ∏ r ∈ A.erase p, w r) =
      ∑ B ∈ S.powersetCard k, ∑ p ∈ S \ B, w p * ∏ r ∈ B, w r := by
    have hs1 : (∑ A ∈ S.powersetCard (k + 1), ∑ p ∈ A, w p * ∏ r ∈ A.erase p, w r) =
        ∑ x ∈ (S.powersetCard (k + 1)).sigma (fun A => A), w x.2 * ∏ r ∈ x.1.erase x.2, w r := by
      rw [Finset.sum_sigma]
    have hs2 : (∑ B ∈ S.powersetCard k, ∑ p ∈ S \ B, w p * ∏ r ∈ B, w r) =
        ∑ y ∈ (S.powersetCard k).sigma (fun B => S \ B), w y.2 * ∏ r ∈ y.1, w r := by
      rw [Finset.sum_sigma]
    rw [hs1, hs2]
    refine Finset.sum_nbij'
      (fun x => ⟨x.1.erase x.2, x.2⟩)
      (fun y => ⟨insert y.2 y.1, y.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, p⟩ hxp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hxp ⊢
      refine ⟨⟨(Finset.erase_subset p A).trans hxp.1.1, ?_⟩, hxp.1.1 hxp.2, Finset.notMem_erase p A⟩
      rw [Finset.card_erase_of_mem hxp.2, hxp.1.2]; omega
    · rintro ⟨B, p⟩ hyp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hyp ⊢
      refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hyp.2.1, hyp.1.1⟩, ?_⟩, Finset.mem_insert_self p B⟩
      rw [Finset.card_insert_of_notMem hyp.2.2, hyp.1.2]
    · rintro ⟨A, p⟩ hxp
      simp only [Finset.mem_sigma] at hxp
      ext1; exact Finset.insert_erase hxp.2; rfl
    · rintro ⟨B, p⟩ hyp
      simp only [Finset.mem_sigma, Finset.mem_sdiff] at hyp
      ext1; exact Finset.erase_insert hyp.2.2; rfl
    · rintro ⟨A, p⟩ _; rfl
  rw [hsub_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => ?_
  exact mul_nonneg (hw p hp) (Finset.prod_nonneg fun r hr => hw r ((Finset.mem_powersetCard.mp hB).1 hr))

lemma elemSym_le_pow_div_factorial (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) (k : ℕ) :
    elemSym S w k ≤ (∑ p ∈ S, w p) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero =>
    unfold elemSym; simp
  | @succ k ih =>
    have hstep := elemSym_succ_mul_le S w hw k
    have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hsum_nn : 0 ≤ ∑ p ∈ S, w p := Finset.sum_nonneg hw
    have h1 : elemSym S w (k + 1) ≤ ((∑ p ∈ S, w p) * elemSym S w k) / ((k + 1 : ℕ) : ℝ) :=
      (le_div_iff₀ hkpos).mpr (by linarith)
    calc elemSym S w (k + 1)
        ≤ ((∑ p ∈ S, w p) * elemSym S w k) / ((k + 1 : ℕ) : ℝ) := h1
      _ ≤ ((∑ p ∈ S, w p) * ((∑ p ∈ S, w p) ^ k / (k.factorial : ℝ))) / ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ih hsum_nn) hkpos.le
      _ = (∑ p ∈ S, w p) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; ring

lemma elemSym_antitone (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hsum1 : ∑ p ∈ S, w p ≤ 1) (k : ℕ) :
    elemSym S w (k + 1) ≤ elemSym S w k := by
  have hstep := elemSym_succ_mul_le S w hw k
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  have hek_nn := elemSym_nonneg S w hw k
  have hek1_nn := elemSym_nonneg S w hw (k + 1)
  calc elemSym S w (k + 1)
      ≤ ((k + 1 : ℕ) : ℝ) * elemSym S w (k + 1) := le_mul_of_one_le_left hek1_nn hk1
    _ ≤ (∑ p ∈ S, w p) * elemSym S w k := hstep
    _ ≤ 1 * elemSym S w k := mul_le_mul_of_nonneg_right hsum1 hek_nn
    _ = elemSym S w k := one_mul _

lemma prod_one_sub_eq_alt_elemSym (S : Finset ℕ) (w : ℕ → ℝ) :
    ∏ p ∈ S, (1 - w p) = ∑ k ∈ Finset.range (S.card + 1), (-1 : ℝ) ^ k * elemSym S w k := by
  have hprod : ∏ p ∈ S, (1 - w p) = ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * ∏ p ∈ A, w p := by
    rw [show (∏ p ∈ S, (1 - w p)) = ∏ p ∈ S, (1 + -w p) by refine Finset.prod_congr rfl fun _ _ => sub_eq_add_neg _ _]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_neg, mul_comm]
  rw [hprod]
  have hpart : S.powerset = (Finset.range (S.card + 1)).biUnion S.powersetCard := by
    ext A; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hAS; exact ⟨A.card, Nat.lt_succ_of_le (Finset.card_le_card hAS), hAS, rfl⟩
    · rintro ⟨_, _, hAS, _⟩; exact hAS
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold elemSym; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]
  · intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hAi hAj
    exact hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans (Finset.mem_powersetCard.mp hAj).2)

lemma bonferroni_trunc_bounds (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hsum1 : ∑ p ∈ S, w p ≤ 1) (m : ℕ) :
    0 ≤ (∑ A ∈ S.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card * ∏ p ∈ A, w p) ∧
    (∑ A ∈ S.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card * ∏ p ∈ A, w p) ≤ 1 ∧
    |(∑ A ∈ S.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card * ∏ p ∈ A, w p) -
        ∏ p ∈ S, (1 - w p)| ≤ (∑ p ∈ S, w p) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hrew : (∑ A ∈ S.powerset.filter (fun A => A.card ≤ m), (-1 : ℝ) ^ A.card * ∏ p ∈ A, w p) =
      ∑ k ∈ Finset.range (min (m + 1) (S.card + 1)), (-1 : ℝ) ^ k * elemSym S w k := by
    have hpart : S.powerset.filter (fun A => A.card ≤ m) =
        (Finset.range (min (m + 1) (S.card + 1))).biUnion S.powersetCard := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hAS, hcard⟩
        exact ⟨A.card, lt_min (Nat.lt_succ_of_le hcard) (Nat.lt_succ_of_le (Finset.card_le_card hAS)), hAS, rfl⟩
      · rintro ⟨k, hk, hAS, rfl⟩
        exact ⟨hAS, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      unfold elemSym; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]
    · intro i _ j _ hij
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro A hAi hAj
      exact hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans (Finset.mem_powersetCard.mp hAj).2)
  rw [hrew, prod_one_sub_eq_alt_elemSym]
  have he0 : elemSym S w 0 = 1 := by
    unfold elemSym; simp [Finset.powersetCard_zero]
  have h12 := alt_sum_range_bounds (elemSym S w) (elemSym_nonneg S w hw) (elemSym_antitone S w hw hsum1)
    0 (min (m + 1) (S.card + 1))
  rw [zero_add] at h12
  simp only [Finset.range_eq_Ico] at h12 ⊢
  have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
  simp only [h0, ↓reduceIte, he0] at h12
  refine ⟨h12.1, h12.2, ?_⟩
  by_cases hm : m + 1 ≤ S.card + 1
  · rw [min_eq_left hm]
    have hsplit : Finset.Ico 0 (S.card + 1) = Finset.Ico 0 (m + 1) ∪ Finset.Ico (m + 1) (S.card + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
      simp only [Finset.mem_Ico] at hk1 hk2; omega)]
    rw [show (∑ k ∈ Finset.Ico 0 (m + 1), _) - ((∑ k ∈ Finset.Ico 0 (m + 1), _) + ∑ k ∈ Finset.Ico (m + 1) (S.card + 1), _) =
        -(∑ k ∈ Finset.Ico (m + 1) (S.card + 1), (-1 : ℝ) ^ k * elemSym S w k) by ring]
    rw [abs_neg]
    exact (abs_alt_sum_Ico_le (elemSym S w) (elemSym_nonneg S w hw) (elemSym_antitone S w hw hsum1) (m + 1) (S.card + 1)).trans
      (elemSym_le_pow_div_factorial S w hw (m + 1))
  · rw [min_eq_right (by omega : S.card + 1 ≤ m + 1), sub_self, abs_zero]
    exact div_nonneg (pow_nonneg (Finset.sum_nonneg hw) _) (Nat.cast_nonneg _)

section Section2Chen10

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple AnalyticNumberTheory.Sieve
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MeasureTheory intervalIntegral

noncomputable def chen10_z (x : ℕ) : ℕ := Nat.ceil ((x : ℝ) ^ (1 / 10 : ℝ))
noncomputable def chen10_D (x : ℕ) : ℕ := Nat.floor ((x : ℝ) ^ (485 / 1000 : ℝ))
noncomputable def chen10_P1 (x : ℕ) : ℕ := Nat.ceil ((x : ℝ) ^ (6 / 100000 : ℝ))
noncomputable def chen10_Db (x : ℕ) : ℕ := Nat.floor ((x : ℝ) ^ (6 / 1000 : ℝ))
noncomputable def chen10_root (x : ℕ) : ℕ := Nat.floor ((x : ℝ) ^ (1 / 3 : ℝ))
noncomputable def chen10_wM3 (x : ℕ) : ℕ := Nat.ceil ((chen10_D x : ℝ) ^ (2 / 3 : ℝ))
def chen10_Kmax : ℕ := 100000
noncomputable def P_cut_chen10 (X : ℕ) : ℕ := Nat.floor ((2 * (X : ℝ)) ^ (33268 / 100000 : ℝ))
noncomputable def L_cut10 (X : ℕ) : ℕ := Nat.floor ((2 * (X : ℝ)) ^ (99 / 100 : ℝ))

noncomputable def chen10_s0 : ℝ := 485 / 100
noncomputable def chen10_slack : ℝ := 1 / 10000

noncomputable def chen10_a1 : ℝ :=
  2 * Real.exp Real.eulerMascheroniConstant *
    (Real.log (chen10_s0 - 1) + (chen10_s0 - 4) ^ 3 / 144) / chen10_s0

noncomputable def chen10_a2_core : ℝ :=
  (2969 / 7760 : ℝ) * Real.log (37 / 20) + (650 / 970 : ℝ) * Real.log (77 / 60) -
    (5 / 2 : ℝ) * (37 / 200 - 1 / 10) +
    (20 / 97 : ℝ) * Real.log (12000 / 3367)

noncomputable def chen10_a2 : ℝ :=
  2 * Real.exp Real.eulerMascheroniConstant * chen10_a2_core

noncomputable def chen10_c3 : ℝ :=
  (47 / 60 : ℝ) * Real.log (10 / 3) - (256 / 15 : ℝ) * Real.log (27 / 20) +
    (934717 / 200000 : ℝ)

noncomputable def chen10_b3 : ℝ :=
  4 * Real.exp Real.eulerMascheroniConstant / 3

private lemma chen10_lower_near_five {s : ℝ} (hs : 4 ≤ s) (hs' : s ≤ 485 / 100) :
    2 * Real.exp Real.eulerMascheroniConstant *
        (Real.log (s - 1) + (s - 4) ^ 3 / 144) / s ≤
      suzukiContinuousLowerFactor s := by
  have hs6 : s ≤ 6 := hs'.trans (by norm_num)
  rw [suzukiContinuousLowerFactor_eq_second_source_formula jr1965Section13HatSourceContract hs hs6]
  have hamp : suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant :=
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract
  rw [hamp]
  have hpos : ∀ x ∈ Set.Icc (4 : ℝ) s, 0 < x - 1 := fun x hx => by linarith [hx.1]
  have hC : ContinuousOn (fun x : ℝ => x - 1) (Set.uIcc 4 s) :=
    (continuous_id.sub continuous_const).continuousOn
  have hp_cont : ContinuousOn (fun x : ℝ => (x - 1)⁻¹ + (x - 4) ^ 2 / 48) (Set.uIcc 4 s) :=
    (hC.inv₀ (fun x hx => by rw [Set.uIcc_of_le hs] at hx; exact (hpos x hx).ne')).add
      (((continuous_id.sub continuous_const).pow 2).div_const 48).continuousOn
  have hp_int : IntervalIntegrable (fun x : ℝ => (x - 1)⁻¹ + (x - 4) ^ 2 / 48) volume 4 s :=
    hp_cont.intervalIntegrable
  have hlog_int_all : ContinuousOn (fun t : ℝ => Real.log (t - 1) / t) (Set.Icc (2 : ℝ) 4) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
    exact Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => ne_of_gt (by linarith [ht.1] : 0 < t - 1))
  have hj_cont : ContinuousOn (fun x : ℝ => (x - 1)⁻¹ * (1 + ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t))
      (Set.uIcc 4 s) := by
    refine (hC.inv₀ (fun x hx => by rw [Set.uIcc_of_le hs] at hx; exact (hpos x hx).ne')).mul (continuousOn_const.add ?_)
    have hJraw := intervalIntegral.continuousOn_primitive (ContinuousOn.integrableOn_Icc (μ := volume) hlog_int_all)
    have hJcont : ContinuousOn (fun y : ℝ => ∫ t in (2 : ℝ)..y, Real.log (t - 1) / t) (Set.Icc (2 : ℝ) 4) :=
      hJraw.congr (fun y hy => intervalIntegral.integral_of_le hy.1)
    exact hJcont.comp (continuousOn_id.sub continuousOn_const) fun x hx => by
      rw [Set.uIcc_of_le hs] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2, hs']⟩
  have hj : IntervalIntegrable
      (fun x : ℝ => (x - 1)⁻¹ * (1 + ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t)) volume 4 s :=
    hj_cont.intervalIntegrable
  have hpt : ∀ x ∈ Set.Icc (4 : ℝ) s,
      (x - 1)⁻¹ + (x - 4) ^ 2 / 48 ≤
        (x - 1)⁻¹ * (1 + ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t) := by
    intro x hx
    have hx4 : 4 ≤ x := hx.1
    have hxs : x ≤ 485 / 100 := hx.2.trans hs'
    have hx1_pos : 0 < x - 1 := by linarith
    have hx1_le : x - 1 ≤ 4 := by linarith
    have hprof : (x - 4) ^ 2 / 12 ≤ ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t := by
      have hlog_sub : ContinuousOn (fun t : ℝ => Real.log (t - 1) / t) (Set.uIcc 2 (x - 2)) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact hlog_int_all.mono fun t ht => ⟨ht.1, ht.2.trans (by linarith)⟩
      have hlin_int : ContinuousOn (fun t : ℝ => (t - 2) / 6) (Set.uIcc 2 (x - 2)) :=
        ((continuousOn_id.sub continuousOn_const).div_const 6)
      have hmono_t := intervalIntegral.integral_mono_on (by linarith : (2 : ℝ) ≤ x - 2)
        (hlin_int.intervalIntegrable (μ := volume)) (hlog_sub.intervalIntegrable (μ := volume))
        (fun t ht => by
          have ht2 : 2 ≤ t := ht.1
          have htx : t ≤ 285 / 100 := by linarith [ht.2]
          have htm1_pos : 0 < t - 1 := by linarith
          have hlog_lb : (t - 2) / (t - 1) ≤ Real.log (t - 1) := by
            have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr htm1_pos)
            rw [Real.log_inv] at hinv
            have h1 : 1 - (t - 1)⁻¹ = (t - 2) / (t - 1) := by
              field_simp [htm1_pos.ne']; ring
            linarith
          have ht_pos : 0 < t := by linarith
          have hden : (t - 1) * t ≤ 6 := by nlinarith
          calc (t - 2) / 6 ≤ (t - 2) / ((t - 1) * t) :=
                div_le_div_of_nonneg_left (by linarith) (by positivity) hden
            _ = ((t - 2) / (t - 1)) / t := by field_simp [htm1_pos.ne', ht_pos.ne']
            _ ≤ Real.log (t - 1) / t := div_le_div_of_nonneg_right hlog_lb ht_pos.le)
      have hcalc : (∫ t in (2 : ℝ)..(x - 2), (t - 2) / 6) = (x - 4) ^ 2 / 12 := by
        have hd : ∀ t ∈ Set.uIcc (2 : ℝ) (x - 2),
            HasDerivAt (fun u : ℝ => (u - 2) ^ 2 / 12) ((t - 2) / 6) t := fun t _ => by
          have h1 := ((hasDerivAt_id t).sub_const 2).pow 2
          simpa [div_eq_mul_inv] using (h1.div_const 12).congr_deriv (by simp; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlin_int.intervalIntegrable]
        ring
      linarith
    have hdiv : (x - 4) ^ 2 / 48 ≤ (x - 1)⁻¹ * (∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t) := by
      rw [← div_eq_inv_mul]
      calc (x - 4) ^ 2 / 48 = ((x - 4) ^ 2 / 12) / 4 := by ring
        _ ≤ ((x - 4) ^ 2 / 12) / (x - 1) :=
            div_le_div_of_nonneg_left (by positivity) hx1_pos hx1_le
        _ ≤ (∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t) / (x - 1) :=
            div_le_div_of_nonneg_right hprof hx1_pos.le
    rw [mul_add, mul_one]
    exact add_le_add le_rfl hdiv
  have hmono := intervalIntegral.integral_mono_on hs hp_int hj hpt
  have hd : ∀ x ∈ Set.uIcc (4 : ℝ) s,
      HasDerivAt (fun t : ℝ => Real.log (t - 1) + (t - 4) ^ 3 / 144)
        ((x - 1)⁻¹ + (x - 4) ^ 2 / 48) x := by
    intro x hx
    rw [Set.uIcc_of_le hs] at hx
    have hx1 : x - 1 ≠ 0 := (hpos x hx).ne'
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (t - 1)) ((x - 1)⁻¹) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).log hx1
    have hd2 : HasDerivAt (fun t : ℝ => (t - 4) ^ 3 / 144) ((x - 4) ^ 2 / 48) x := by
      have h1 := ((hasDerivAt_id x).sub_const 4).pow 3
      simpa using (h1.div_const 144).congr_deriv (by simp; ring)
    exact hd1.add hd2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hp_int] at hmono
  have hlhs_val : Real.log (s - 1) + (s - 4) ^ 3 / 144 -
      (Real.log ((4 : ℝ) - 1) + ((4 : ℝ) - 4) ^ 3 / 144) =
      Real.log (s - 1) + (s - 4) ^ 3 / 144 - Real.log 3 := by
    norm_num
  rw [hlhs_val] at hmono
  rw [show 2 * Real.exp Real.eulerMascheroniConstant * (Real.log (s - 1) + (s - 4) ^ 3 / 144) / s =
      (2 * Real.exp Real.eulerMascheroniConstant / s) * (Real.log (s - 1) + (s - 4) ^ 3 / 144) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hmono]

private lemma chen10_upper_le_four {s : ℝ} (hs1 : 3 / 2 ≤ s) (hs4 : s ≤ 4) :
    suzukiContinuousUpperFactor s ≤
      (2 * Real.exp Real.eulerMascheroniConstant / s) *
        (if s ≤ 3 then 1 else 1 + (s - 3) ^ 2 / 4) := by
  have hamp : suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant :=
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract
  by_cases hs3 : s ≤ 3
  · simp only [hs3, ↓reduceIte, mul_one]
    exact le_of_eq (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Upper.upperFactor_eq (by linarith) hs3)
  · have h3s : 3 ≤ s := le_of_not_ge hs3
    simp only [hs3, ↓reduceIte]
    rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h3s (hs4.trans (by norm_num)), hamp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    have hlog_int : ContinuousOn (fun t : ℝ => Real.log (t - 1) / t) (Set.uIcc (2 : ℝ) (s - 1)) := by
      rw [Set.uIcc_of_le (by linarith)]
      refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
      exact Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const)
        (fun t ht => ne_of_gt (by linarith [ht.1] : 0 < t - 1))
    have hlin_int : ContinuousOn (fun t : ℝ => (t - 2) / 2) (Set.uIcc (2 : ℝ) (s - 1)) :=
      (continuousOn_id.sub continuousOn_const).div_const 2
    have hmono := intervalIntegral.integral_mono_on (by linarith : (2 : ℝ) ≤ s - 1)
      (hlog_int.intervalIntegrable (μ := volume))
      (hlin_int.intervalIntegrable (μ := volume))
      (fun t ht => by
        have ht2 : 2 ≤ t := ht.1
        have htm1 : 0 < t - 1 := by linarith
        have h1 : Real.log (t - 1) ≤ t - 2 := by
          linarith [Real.log_le_sub_one_of_pos htm1]
        exact (div_le_div_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ t)).trans
          (div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ t - 2) (by norm_num) ht2))
    have hcalc : (∫ t in (2 : ℝ)..(s - 1), (t - 2) / 2) = (s - 3) ^ 2 / 4 := by
      have hd : ∀ t ∈ Set.uIcc (2 : ℝ) (s - 1),
          HasDerivAt (fun u : ℝ => (u - 2) ^ 2 / 4) ((t - 2) / 2) t := fun t _ => by
        have h1 := ((hasDerivAt_id t).sub_const 2).pow 2
        simpa using (h1.div_const 4).congr_deriv (by simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlin_int.intervalIntegrable]
      ring
    linarith

private lemma chen10_upper_general_le_four {K ε : ℝ} (hK : 2 ≤ K) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K →
      ∀ s : ℝ, 3 / 2 ≤ s → s ≤ 4 →
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      2 ≤ z → (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
      S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        ((2 * Real.exp Real.eulerMascheroniConstant / s) *
            (if s ≤ 3 then 1 else 1 + (s - 3) ^ 2 / 4) + ε) *
          suzukiVProduct S (z : ℝ) := by
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) 4 (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.1
    (Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve.eventually_all_odd_depth_suzuki_error_upper_window
      jr1965Section13HatLayers jr1965Section13HatSourceContract.toSection13HatContract
      (C := C) (K := K) (d := 16) (Δ := 1 / 2) (by linarith) (by norm_num) (by norm_num) hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S hlocal s hslo hshi z hz hcut
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have hmain := h S K hK hlocal D hD2 s hslo hshi ((hσ (D : ℝ) hDσ).trans' hshi) hz hcut
  have he := (hE _ hDE _ (show Odd (2 * S.prodPrimes.primeFactors.card + 1) from ⟨_, rfl⟩) s hslo hshi).2
  have hprod := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S
    (z := (z : ℝ)) (fun p hp => by exact_mod_cast hcut p hp)
  have hVnn : 0 ≤ suzukiVProduct S (z : ℝ) := (suzukiVProduct_pos S (z : ℝ)).le
  have hF : suzukiContinuousUpperFactor s ≤
      (2 * Real.exp Real.eulerMascheroniConstant / s) *
        (if s ≤ 3 then 1 else 1 + (s - 3) ^ 2 / 4) := chen10_upper_le_four hslo hshi
  rw [← hprod] at hmain
  nlinarith

private lemma chen10_margin_pos (e₁ C₃ : ℝ) (he0 : 0 ≤ e₁) (he1 : e₁ ≤ 1 / 50000000)
    (_hC0 : 0 ≤ C₃) (hC1 : C₃ ≤ chen10_c3) :
    (1 / 250 : ℝ) ≤
      (1 - 3 * e₁) * (1 - chen10_slack) ^ 3 * chen10_a1 -
        (1 / 2 : ℝ) * (1 + 2 * e₁) * (1 + chen10_slack / 2) * chen10_a2 -
        (1 / 2 : ℝ) * (1 + 2 * e₁) * (1 + chen10_slack / 2) * (30 / 97 : ℝ) *
          chen10_b3 * C₃ := by
  have log_lo_77_20 : (134800 / 100000 : ℝ) ≤ Real.log (77 / 20) := by
    have h := Real.sum_range_le_log_div (x := (57 / 97 : ℝ)) (by norm_num) (by norm_num) 7
    have hlog : Real.log ((1 + (57 / 97 : ℝ)) / (1 - 57 / 97)) = Real.log (77 / 20) := by norm_num
    rw [hlog] at h
    have hnum : (134800 / 200000 : ℝ) ≤
        ∑ i ∈ Finset.range 7, ((57 / 97 : ℝ)) ^ (2 * i + 1) / (2 * i + 1) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    linarith
  have log_hi_37_20 : Real.log (37 / 20 : ℝ) ≤ 61519 / 100000 := by
    have h := Real.log_div_le_sum_range_add (x := (17 / 57 : ℝ)) (by norm_num) (by norm_num) 5
    have hlog : Real.log ((1 + (17 / 57 : ℝ)) / (1 - 17 / 57)) = Real.log (37 / 20) := by norm_num
    rw [hlog] at h
    have hnum : (∑ i ∈ Finset.range 5, ((17 / 57 : ℝ)) ^ (2 * i + 1) / (2 * i + 1)) +
        (17 / 57 : ℝ) ^ (2 * 5 + 1) / (1 - (17 / 57 : ℝ) ^ 2) ≤ 61519 / 200000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    linarith
  have log_hi_77_60 : Real.log (77 / 60 : ℝ) ≤ 24947 / 100000 := by
    have h := Real.log_div_le_sum_range_add (x := (17 / 137 : ℝ)) (by norm_num) (by norm_num) 4
    have hlog : Real.log ((1 + (17 / 137 : ℝ)) / (1 - 17 / 137)) = Real.log (77 / 60) := by norm_num
    rw [hlog] at h
    have hnum : (∑ i ∈ Finset.range 4, ((17 / 137 : ℝ)) ^ (2 * i + 1) / (2 * i + 1)) +
        (17 / 137 : ℝ) ^ (2 * 4 + 1) / (1 - (17 / 137 : ℝ) ^ 2) ≤ 24947 / 200000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    linarith
  have log_hi_12000_3367 : Real.log (12000 / 3367 : ℝ) ≤ 12714 / 10000 := by
    have h := Real.log_div_le_sum_range_add (x := (8633 / 15367 : ℝ)) (by norm_num) (by norm_num) 7
    have hlog : Real.log ((1 + (8633 / 15367 : ℝ)) / (1 - 8633 / 15367)) = Real.log (12000 / 3367) := by norm_num
    rw [hlog] at h
    have hnum : (∑ i ∈ Finset.range 7, ((8633 / 15367 : ℝ)) ^ (2 * i + 1) / (2 * i + 1)) +
        (8633 / 15367 : ℝ) ^ (2 * 7 + 1) / (1 - (8633 / 15367 : ℝ) ^ 2) ≤ 12714 / 20000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    linarith
  have log_hi_10_3 : Real.log (10 / 3 : ℝ) ≤ 12043 / 10000 := by
    have h := Real.log_div_le_sum_range_add (x := (7 / 13 : ℝ)) (by norm_num) (by norm_num) 7
    have hlog : Real.log ((1 + (7 / 13 : ℝ)) / (1 - 7 / 13)) = Real.log (10 / 3) := by norm_num
    rw [hlog] at h
    have hnum : (∑ i ∈ Finset.range 7, ((7 / 13 : ℝ)) ^ (2 * i + 1) / (2 * i + 1)) +
        (7 / 13 : ℝ) ^ (2 * 7 + 1) / (1 - (7 / 13 : ℝ) ^ 2) ≤ 12043 / 20000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    linarith
  have log_lo_27_20 : (30010 / 100000 : ℝ) ≤ Real.log (27 / 20) := by
    have h := Real.sum_range_le_log_div (x := (7 / 47 : ℝ)) (by norm_num) (by norm_num) 4
    have hlog : Real.log ((1 + (7 / 47 : ℝ)) / (1 - 7 / 47)) = Real.log (27 / 20) := by norm_num
    rw [hlog] at h
    have hnum : (30010 / 200000 : ℝ) ≤
        ∑ i ∈ Finset.range 4, ((7 / 47 : ℝ)) ^ (2 * i + 1) / (2 * i + 1) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    linarith
  have heg_lo : (1648 / 1000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
    have hlo : (1 / 2 : ℝ) ≤ Real.eulerMascheroniConstant :=
      le_of_lt Real.one_half_lt_eulerMascheroniConstant
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 5
    have hnum : (1648 / 1000 : ℝ) ≤ ∑ i ∈ Finset.range 5, (1 / 2 : ℝ) ^ i / ↑(Nat.factorial i) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    exact (hnum.trans h).trans (Real.exp_le_exp.mpr hlo)
  set eg := Real.exp Real.eulerMascheroniConstant
  have heg_pos : 0 < eg := Real.exp_pos _
  have ha1_lo : (2 * eg) * (27873 / 100000 : ℝ) ≤ chen10_a1 := by
    unfold chen10_a1 chen10_s0
    have hs : Real.log (485 / 100 - 1 : ℝ) + (485 / 100 - 4 : ℝ) ^ 3 / 144 ≥ 135197 / 100000 := by
      have h1 : Real.log (485 / 100 - 1 : ℝ) = Real.log (77 / 20) := by norm_num
      have h2 : (485 / 100 - 4 : ℝ) ^ 3 / 144 ≥ 426 / 100000 := by norm_num
      linarith
    have h3 : (2 * eg) * ((135197 / 100000 : ℝ) / (485 / 100)) ≤
        2 * eg * (Real.log (485 / 100 - 1 : ℝ) + (485 / 100 - 4 : ℝ) ^ 3 / 144) / (485 / 100) := by
      nlinarith
    nlinarith
  have ha2_hi : chen10_a2 ≤ (2 * eg) * (45225 / 100000 : ℝ) := by
    unfold chen10_a2 chen10_a2_core
    have hcore : (2969 / 7760 : ℝ) * Real.log (37 / 20) + (650 / 970 : ℝ) * Real.log (77 / 60) -
        (5 / 2 : ℝ) * (37 / 200 - 1 / 10) + (20 / 97 : ℝ) * Real.log (12000 / 3367) ≤
        45225 / 100000 := by linarith
    nlinarith
  have hc3_hi : chen10_c3 ≤ 4955 / 10000 := by
    unfold chen10_c3
    linarith
  have ht1 : (1 - 3 * (1 / 50000000 : ℝ)) * (1 - chen10_slack) ^ 3 * (2 * eg * (27873 / 100000)) ≤
      (1 - 3 * e₁) * (1 - chen10_slack) ^ 3 * chen10_a1 := by
    have h1 : (1 - 3 * (1 / 50000000 : ℝ)) ≤ 1 - 3 * e₁ := by linarith
    have h2 : (0 : ℝ) ≤ 1 - 3 * (1 / 50000000 : ℝ) := by norm_num
    have h3 : 0 ≤ (1 - chen10_slack) ^ 3 := by unfold chen10_slack; norm_num
    calc _ ≤ (1 - 3 * e₁) * (1 - chen10_slack) ^ 3 * (2 * eg * (27873 / 100000)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h3) (by positivity)
      _ ≤ (1 - 3 * e₁) * (1 - chen10_slack) ^ 3 * chen10_a1 :=
          mul_le_mul_of_nonneg_left ha1_lo (mul_nonneg (by linarith) h3)
  have ht2 : (1 / 2 : ℝ) * (1 + 2 * e₁) * (1 + chen10_slack / 2) * chen10_a2 ≤
      (1 / 2 : ℝ) * (1 + 2 * (1 / 50000000 : ℝ)) * (1 + chen10_slack / 2) * (2 * eg * (45225 / 100000)) := by
    have h1 : 1 + 2 * e₁ ≤ 1 + 2 * (1 / 50000000 : ℝ) := by linarith
    have h2 : 0 ≤ (1 + chen10_slack / 2) := by unfold chen10_slack; norm_num
    calc _ ≤ (1 / 2 : ℝ) * (1 + 2 * e₁) * (1 + chen10_slack / 2) * (2 * eg * (45225 / 100000)) :=
          mul_le_mul_of_nonneg_left ha2_hi (mul_nonneg (by linarith) h2)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h2) (by positivity)
  have ht3 : (1 / 2 : ℝ) * (1 + 2 * e₁) * (1 + chen10_slack / 2) * (30 / 97 : ℝ) * chen10_b3 * C₃ ≤
      (1 / 2 : ℝ) * (1 + 2 * (1 / 50000000 : ℝ)) * (1 + chen10_slack / 2) * (30 / 97 : ℝ) * (4 * eg / 3) * (4955 / 10000) := by
    have h1 : 1 + 2 * e₁ ≤ 1 + 2 * (1 / 50000000 : ℝ) := by linarith
    have h2 : 0 ≤ (1 + chen10_slack / 2) := by unfold chen10_slack; norm_num
    have hC_hi : C₃ ≤ 4955 / 10000 := hC1.trans hc3_hi
    have hb_eq : chen10_b3 = 4 * eg / 3 := rfl
    rw [hb_eq]
    calc _ ≤ (1 / 2 : ℝ) * (1 + 2 * e₁) * (1 + chen10_slack / 2) * (30 / 97 : ℝ) * (4 * eg / 3) * (4955 / 10000) :=
          mul_le_mul_of_nonneg_left hC_hi (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) h2
  have hdiff : (1 - 3 * (1 / 50000000 : ℝ)) * (1 - chen10_slack) ^ 3 * (2 * (27873 / 100000)) -
      (1 / 2 : ℝ) * (1 + 2 * (1 / 50000000 : ℝ)) * (1 + chen10_slack / 2) * (2 * (45225 / 100000)) -
      (1 / 2 : ℝ) * (1 + 2 * (1 / 50000000 : ℝ)) * (1 + chen10_slack / 2) * (30 / 97 : ℝ) * (4 / 3) * (4955 / 10000) ≥
      25 / 10000 := by
    unfold chen10_slack; norm_num
  have hmain : (25 / 10000 : ℝ) * eg ≤
      (1 - 3 * (1 / 50000000 : ℝ)) * (1 - chen10_slack) ^ 3 * (2 * eg * (27873 / 100000)) -
        (1 / 2 : ℝ) * (1 + 2 * (1 / 50000000 : ℝ)) * (1 + chen10_slack / 2) * (2 * eg * (45225 / 100000)) -
        (1 / 2 : ℝ) * (1 + 2 * (1 / 50000000 : ℝ)) * (1 + chen10_slack / 2) * (30 / 97 : ℝ) * (4 * eg / 3) * (4955 / 10000) := by
    nlinarith only [hdiff, heg_pos]
  have hfin : (1 / 250 : ℝ) ≤ (25 / 10000 : ℝ) * eg := by nlinarith only [heg_lo]
  linarith only [ht1, ht2, ht3, hmain, hfin]

private lemma sum_by_parts_Icc (w B : ℕ → ℝ) (lo hi : ℕ) (hlo : 1 ≤ lo) (hlohi : lo ≤ hi) :
    ∑ n ∈ Finset.Icc lo hi, w n * (B n - B (n - 1)) =
      w hi * B hi - w lo * B (lo - 1) +
        ∑ n ∈ Finset.Ico lo hi, (w n - w (n + 1)) * B n := by
  induction hi, hlohi using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
      ring
  | succ k hk ih =>
      have hk1 : ¬ k + 1 ∈ Finset.Icc lo k := by simp
      have hk2 : ¬ k ∈ Finset.Ico lo k := by simp
      rw [show Finset.Icc lo (k + 1) = insert (k + 1) (Finset.Icc lo k) by ext n; simp; omega]
      rw [Finset.sum_insert hk1, ih]
      rw [show Finset.Ico lo (k + 1) = insert k (Finset.Ico lo k) by ext n; simp; omega]
      rw [Finset.sum_insert hk2]
      simp only [Nat.add_sub_cancel]
      ring

private lemma primeLogReciprocal_step (n : ℕ) (hn : 1 ≤ n) :
    primeLogReciprocal (n : ℝ) - primeLogReciprocal ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0 := by
  rw [primeLogReciprocal_eq_sum_Icc, primeLogReciprocal_eq_sum_Icc]
  have hf1 : Nat.floor (n : ℝ) = n := Nat.floor_natCast n
  have hf2 : Nat.floor ((n - 1 : ℕ) : ℝ) = n - 1 := Nat.floor_natCast (n - 1)
  rw [hf1, hf2]
  have hIcc : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n ∉ Finset.Icc 0 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnot]
  ring

private lemma sum_Ioc_intervalIntegral (f : ℝ → ℝ) (lo hi : ℕ) (hlohi : lo ≤ hi)
    (hf : ContinuousOn f (Set.Icc (lo : ℝ) (hi : ℝ))) :
    ∑ n ∈ Finset.Ioc lo hi, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), f t =
      ∫ t in (lo : ℝ)..(hi : ℝ), f t := by
  induction hi, hlohi using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have hf_lo_k : ContinuousOn f (Set.Icc (lo : ℝ) (k : ℝ)) :=
        hf.mono fun t ht => ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.le_succ k)⟩
      have hf_k_k1 : ContinuousOn f (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
        hf.mono fun t ht => ⟨(by exact_mod_cast hk : (lo : ℝ) ≤ k).trans ht.1, ht.2⟩
      have hi1 : IntervalIntegrable f volume (lo : ℝ) (k : ℝ) := by
        refine hf_lo_k.mono ?_ |>.intervalIntegrable
        rw [Set.uIcc_of_le (by exact_mod_cast hk)]
      have hi2 : IntervalIntegrable f volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        refine hf_k_k1.mono ?_ |>.intervalIntegrable
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
      have hIoc : Finset.Ioc lo (k + 1) = insert (k + 1) (Finset.Ioc lo k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Ioc lo k := by simp only [Finset.mem_Ioc]; omega
      rw [hIoc, Finset.sum_insert hnot, ih hf_lo_k, Nat.add_sub_cancel]
      rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

private lemma sum_Ico_sub_rev (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have hk_not : k ∉ Finset.Ico a k := by simp
      rw [show Finset.Ico a (k + 1) = insert k (Finset.Ico a k) by ext n; simp; omega,
        Finset.sum_insert hk_not, ih]
      ring

private lemma sum_Ico_sub_fwd (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  have h := sum_Ico_sub_rev (fun n => -f n) hab
  simp only [sub_neg_eq_add] at h
  have heq : ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) =
      ∑ n ∈ Finset.Ico a b, (-f (n + 1) + f n) := Finset.sum_congr rfl fun _ _ => by ring
  linarith

lemma mertens_weighted_sum_le_integral (lo hi x : ℕ)
    (hlo : 3 ≤ lo) (hlohi : lo ≤ hi) (hx : 2 ≤ x) (hhix : hi ≤ x)
    (φ Φ : ℝ → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hφ_bound : ∀ u ∈ Set.Icc (Real.log (lo : ℝ) / Real.log (x : ℝ))
        (Real.log (hi : ℝ) / Real.log (x : ℝ)), 0 ≤ φ u ∧ φ u ≤ M)
    (hφ_lip : ∀ u₁ ∈ Set.Icc (Real.log (lo : ℝ) / Real.log (x : ℝ))
        (Real.log (hi : ℝ) / Real.log (x : ℝ)),
      ∀ u₂ ∈ Set.Icc (Real.log (lo : ℝ) / Real.log (x : ℝ))
        (Real.log (hi : ℝ) / Real.log (x : ℝ)), |φ u₁ - φ u₂| ≤ L * |u₁ - u₂|)
    (hΦ : ∀ u ∈ Set.Icc (Real.log (lo : ℝ) / Real.log (x : ℝ))
        (Real.log (hi : ℝ) / Real.log (x : ℝ)), HasDerivAt Φ (φ u / u) u)
    (C_M : ℝ) (hCM_pos : 0 < C_M)
    (hCM : ∀ t : ℝ, 2 ≤ t → |primeLogReciprocal t - Real.log t| ≤ C_M) :
    ∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime,
        φ (Real.log (p : ℝ) / Real.log (x : ℝ)) / (p : ℝ) ≤
      (Φ (Real.log (hi : ℝ) / Real.log (x : ℝ)) - Φ (Real.log (lo : ℝ) / Real.log (x : ℝ))) +
        ((3 * C_M + 2) * (M + L)) / Real.log (lo : ℝ) := by
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hlo3 : (3 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hloglo_gt1 : 1 < Real.log (lo : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) he
      _ ≤ Real.log (lo : ℝ) := Real.log_le_log (by norm_num) hlo3
  have hloglo : 0 < Real.log (lo : ℝ) := zero_lt_one.trans hloglo_gt1
  let uof : ℝ → ℝ := fun t => Real.log t / Real.log (x : ℝ)
  let w : ℝ → ℝ := fun t => φ (uof t) / Real.log t
  have hu_mem : ∀ {t : ℝ}, (lo : ℝ) ≤ t → t ≤ (hi : ℝ) →
      uof t ∈ Set.Icc (uof (lo : ℝ)) (uof (hi : ℝ)) := by
    intro t ht1 ht2
    have hlo_pos : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast (by omega : 0 < lo)
    have ht_pos : 0 < t := hlo_pos.trans_le ht1
    have h1 := div_le_div_of_nonneg_right (Real.log_le_log hlo_pos ht1) hlogx.le
    have h2 := div_le_div_of_nonneg_right (Real.log_le_log ht_pos ht2) hlogx.le
    exact ⟨h1, h2⟩
  have hw_nonneg : ∀ {t : ℝ}, (lo : ℝ) ≤ t → t ≤ (hi : ℝ) → 0 ≤ w t := by
    intro t ht1 ht2
    have hφ := (hφ_bound (uof t) (hu_mem ht1 ht2)).1
    have hlt : 0 < Real.log t := hloglo.trans_le (Real.log_le_log (by positivity) ht1)
    exact div_nonneg hφ hlt.le
  have hw_le : ∀ {t : ℝ}, (lo : ℝ) ≤ t → t ≤ (hi : ℝ) → w t ≤ M / Real.log (lo : ℝ) := by
    intro t ht1 ht2
    have hφ := (hφ_bound (uof t) (hu_mem ht1 ht2)).2
    have hlt : Real.log (lo : ℝ) ≤ Real.log t := Real.log_le_log (by positivity) ht1
    exact (div_le_div_of_nonneg_right hφ (hloglo.trans_le hlt).le).trans
      (div_le_div_of_nonneg_left hM hloglo hlt)
  have hprime_eq :
      ∑ p ∈ (Finset.Icc lo hi).filter Nat.Prime, φ (uof (p : ℝ)) / (p : ℝ) =
        ∑ n ∈ Finset.Icc lo hi,
          w (n : ℝ) * (primeLogReciprocal (n : ℝ) - primeLogReciprocal ((n - 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hlo_n : (lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      (hloglo.trans_le (Real.log_le_log (by positivity) hlo_n)).ne'
    rw [primeLogReciprocal_step n hn1]
    split_ifs with hp
    · dsimp [w]; field_simp [hlogn]
    · simp
  let R : ℕ → ℝ := fun n => primeLogReciprocal (n : ℝ) - Real.log (n : ℝ)
  have hR_bnd : ∀ n : ℕ, lo - 1 ≤ n → |R n| ≤ C_M := fun n hn =>
    hCM (n : ℝ) (by exact_mod_cast (by omega : 2 ≤ n))
  have hsbp := sum_by_parts_Icc (fun n => w (n : ℝ)) (fun n => primeLogReciprocal (n : ℝ))
    lo hi (by omega) hlohi
  have hsbp_log := sum_by_parts_Icc (fun n => w (n : ℝ)) (fun n => Real.log (n : ℝ))
    lo hi (by omega) hlohi
  have hB_split :
      (∑ n ∈ Finset.Icc lo hi,
          w (n : ℝ) * (primeLogReciprocal (n : ℝ) - primeLogReciprocal ((n - 1 : ℕ) : ℝ))) -
        (∑ n ∈ Finset.Icc lo hi, w (n : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) =
        w (hi : ℝ) * R hi - w (lo : ℝ) * R (lo - 1) +
          ∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * R n := by
    rw [hsbp, hsbp_log]
    dsimp [R]
    have hsum : ∑ x_1 ∈ Finset.Ico lo hi,
          ((w (x_1 : ℝ) - w ((x_1 + 1 : ℕ) : ℝ)) * primeLogReciprocal (x_1 : ℝ) -
            (w (x_1 : ℝ) - w ((x_1 + 1 : ℕ) : ℝ)) * Real.log (x_1 : ℝ)) =
        ∑ x_1 ∈ Finset.Ico lo hi,
          (w (x_1 : ℝ) - w ((x_1 + 1 : ℕ) : ℝ)) * (primeLogReciprocal (x_1 : ℝ) - Real.log (x_1 : ℝ)) :=
      Finset.sum_congr rfl fun n _ => by ring
    have hlin : (w (hi : ℝ) * primeLogReciprocal (hi : ℝ) - w (lo : ℝ) * primeLogReciprocal ((lo - 1 : ℕ) : ℝ) +
          ∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * primeLogReciprocal (n : ℝ)) -
        (w (hi : ℝ) * Real.log (hi : ℝ) - w (lo : ℝ) * Real.log ((lo - 1 : ℕ) : ℝ) +
          ∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * Real.log (n : ℝ)) =
        w (hi : ℝ) * (primeLogReciprocal (hi : ℝ) - Real.log (hi : ℝ)) -
          w (lo : ℝ) * (primeLogReciprocal ((lo - 1 : ℕ) : ℝ) - Real.log ((lo - 1 : ℕ) : ℝ)) +
          ∑ x_1 ∈ Finset.Ico lo hi,
            ((w (x_1 : ℝ) - w ((x_1 + 1 : ℕ) : ℝ)) * primeLogReciprocal (x_1 : ℝ) -
              (w (x_1 : ℝ) - w ((x_1 + 1 : ℕ) : ℝ)) * Real.log (x_1 : ℝ)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hlin, hsum]
  have hw_diff : ∀ {a b : ℝ}, (lo : ℝ) ≤ a → a ≤ b → b ≤ (hi : ℝ) →
      |w a - w b| ≤
        (L / (Real.log (x : ℝ) * Real.log (lo : ℝ))) * (Real.log b - Real.log a) +
          M * (1 / Real.log a - 1 / Real.log b) := by
    intro a b ha hab hb
    have ha_pos : 0 < a := (by exact_mod_cast (by omega : 0 < lo) : (0 : ℝ) < lo).trans_le ha
    have hloga : Real.log (lo : ℝ) ≤ Real.log a := Real.log_le_log (by exact_mod_cast (by omega : 0 < lo)) ha
    have hlogb : Real.log a ≤ Real.log b := Real.log_le_log ha_pos hab
    have hloga0 : 0 < Real.log a := hloglo.trans_le hloga
    have hlogb0 : 0 < Real.log b := hloga0.trans_le hlogb
    have hu_diff : |uof a - uof b| = (Real.log b - Real.log a) / Real.log (x : ℝ) := by
      dsimp [uof]
      rw [← sub_div, abs_div, abs_of_pos hlogx, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlogb)]
    have hlip := hφ_lip (uof a) (hu_mem ha (hab.trans hb)) (uof b) (hu_mem (ha.trans hab) hb)
    have hφb := hφ_bound (uof b) (hu_mem (ha.trans hab) hb)
    have hid : w a - w b = (φ (uof a) - φ (uof b)) / Real.log a +
        φ (uof b) * (1 / Real.log a - 1 / Real.log b) := by
      dsimp [w]; ring
    have hterm1 : |φ (uof a) - φ (uof b)| / Real.log a ≤
        (L * ((Real.log b - Real.log a) / Real.log (x : ℝ))) / Real.log (lo : ℝ) := by
      refine (div_le_div_of_nonneg_right (hlip.trans_eq (by rw [hu_diff])) hloga0.le).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) hloglo hloga
    calc |w a - w b|
        ≤ |(φ (uof a) - φ (uof b)) / Real.log a| + |φ (uof b) * (1 / Real.log a - 1 / Real.log b)| := by
          rw [hid]; exact abs_add_le _ _
      _ = |φ (uof a) - φ (uof b)| / Real.log a + φ (uof b) * (1 / Real.log a - 1 / Real.log b) := by
          rw [abs_div, abs_of_pos hloga0, abs_mul, abs_of_nonneg hφb.1,
            abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hloga0 hlogb))]
      _ ≤ (L * ((Real.log b - Real.log a) / Real.log (x : ℝ))) / Real.log (lo : ℝ) +
            M * (1 / Real.log a - 1 / Real.log b) := add_le_add hterm1
              (mul_le_mul_of_nonneg_right hφb.2 (sub_nonneg.mpr (one_div_le_one_div_of_le hloga0 hlogb)))
      _ = (L / (Real.log (x : ℝ) * Real.log (lo : ℝ))) * (Real.log b - Real.log a) +
            M * (1 / Real.log a - 1 / Real.log b) := by ring
  have hvar_sum : ∑ n ∈ Finset.Ico lo hi, |w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)| ≤
      (L + M) / Real.log (lo : ℝ) := by
    have hterm : ∀ n ∈ Finset.Ico lo hi,
        |w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)| ≤
          (L / (Real.log (x : ℝ) * Real.log (lo : ℝ))) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) +
            M * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn' := Finset.mem_Ico.mp hn
      exact hw_diff (by exact_mod_cast hn'.1) (by exact_mod_cast Nat.le_succ n) (by exact_mod_cast hn'.2)
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    have htel1 : ∑ n ∈ Finset.Ico lo hi, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
        Real.log (hi : ℝ) - Real.log (lo : ℝ) :=
      sum_Ico_sub_rev (fun n => Real.log (n : ℝ)) hlohi
    have htel2 : ∑ n ∈ Finset.Ico lo hi, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        1 / Real.log (lo : ℝ) - 1 / Real.log (hi : ℝ) :=
      sum_Ico_sub_fwd (fun n => 1 / Real.log (n : ℝ)) hlohi
    rw [htel1, htel2] at hsum1
    have hloghi_le : Real.log (hi : ℝ) - Real.log (lo : ℝ) ≤ Real.log (x : ℝ) := by
      have h1 : Real.log (hi : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < hi)) (by exact_mod_cast hhix)
      linarith
    have hinv_le : 1 / Real.log (lo : ℝ) - 1 / Real.log (hi : ℝ) ≤ 1 / Real.log (lo : ℝ) := by
      have h1 : 0 ≤ 1 / Real.log (hi : ℝ) := by positivity
      linarith
    calc ∑ n ∈ Finset.Ico lo hi, |w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)|
        ≤ (L / (Real.log (x : ℝ) * Real.log (lo : ℝ))) * Real.log (x : ℝ) +
            M * (1 / Real.log (lo : ℝ)) := by
          refine hsum1.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left hloghi_le (by positivity)
          · exact mul_le_mul_of_nonneg_left hinv_le hM
      _ = (L + M) / Real.log (lo : ℝ) := by
          field_simp [hlogx.ne', hloglo.ne']
  have hR_err : |w (hi : ℝ) * R hi - w (lo : ℝ) * R (lo - 1) +
        ∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * R n| ≤
      3 * C_M * (M + L) / Real.log (lo : ℝ) := by
    have h1 : |w (hi : ℝ) * R hi| ≤ (M / Real.log (lo : ℝ)) * C_M := by
      rw [abs_mul, abs_of_nonneg (hw_nonneg (by exact_mod_cast hlohi) le_rfl)]
      exact mul_le_mul (hw_le (by exact_mod_cast hlohi) le_rfl) (hR_bnd hi (by omega))
        (abs_nonneg _) (by positivity)
    have h2 : |w (lo : ℝ) * R (lo - 1)| ≤ (M / Real.log (lo : ℝ)) * C_M := by
      rw [abs_mul, abs_of_nonneg (hw_nonneg le_rfl (by exact_mod_cast hlohi))]
      exact mul_le_mul (hw_le le_rfl (by exact_mod_cast hlohi)) (hR_bnd (lo - 1) le_rfl)
        (abs_nonneg _) (by positivity)
    have h3 : |∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * R n| ≤
        C_M * ((L + M) / Real.log (lo : ℝ)) := by
      calc |∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * R n|
          ≤ ∑ n ∈ Finset.Ico lo hi, |(w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * R n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico lo hi, |w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)| * C_M := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hR_bnd n (Finset.mem_Ico.mp hn |>.1 |> fun h => by omega)) (abs_nonneg _)
        _ = C_M * ∑ n ∈ Finset.Ico lo hi, |w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)| := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ C_M * ((L + M) / Real.log (lo : ℝ)) := mul_le_mul_of_nonneg_left hvar_sum hCM_pos.le
    calc |w (hi : ℝ) * R hi - w (lo : ℝ) * R (lo - 1) +
            ∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * R n|
        ≤ |w (hi : ℝ) * R hi| + |w (lo : ℝ) * R (lo - 1)| +
            |∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * R n| := by
          have htri1 := abs_add_le (w (hi : ℝ) * R hi - w (lo : ℝ) * R (lo - 1))
            (∑ n ∈ Finset.Ico lo hi, (w (n : ℝ) - w ((n + 1 : ℕ) : ℝ)) * R n)
          have htri2 := abs_sub_le (w (hi : ℝ) * R hi) 0 (w (lo : ℝ) * R (lo - 1))
          simp only [sub_zero, zero_sub, abs_neg] at htri2
          linarith
      _ ≤ (M / Real.log (lo : ℝ)) * C_M + (M / Real.log (lo : ℝ)) * C_M +
            C_M * ((L + M) / Real.log (lo : ℝ)) := by linarith
      _ = C_M * (3 * M + L) / Real.log (lo : ℝ) := by ring
      _ ≤ 3 * C_M * (M + L) / Real.log (lo : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith only [hCM_pos, hL, hM]) hloglo.le
  have hw_cont : ContinuousOn (fun t : ℝ => w t / t) (Set.Icc (lo : ℝ) (hi : ℝ)) := by
    have hlog_pos : ∀ t ∈ Set.Icc (lo : ℝ) (hi : ℝ), t ≠ 0 ∧ Real.log t ≠ 0 := fun t ht =>
      ⟨(by positivity : (0 : ℝ) < lo).trans_le ht.1 |>.ne',
        (hloglo.trans_le (Real.log_le_log (by positivity) ht.1)).ne'⟩
    have hu_cont : ContinuousOn uof (Set.Icc (lo : ℝ) (hi : ℝ)) :=
      (Real.continuousOn_log.mono fun t ht => (hlog_pos t ht).1).div_const _
    have hφ_lip_u : ContinuousOn φ (Set.Icc (uof (lo : ℝ)) (uof (hi : ℝ))) := by
      rw [Metric.continuousOn_iff]
      intro u hu ε hε
      refine ⟨ε / (L + 1), by positivity, fun v hv hdist => ?_⟩
      calc dist (φ v) (φ u) = |φ v - φ u| := rfl
        _ ≤ L * |v - u| := hφ_lip v hv u hu
        _ ≤ (L + 1) * dist v u := by
          rw [Real.dist_eq]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := by field_simp [(by positivity : (0 : ℝ) < L + 1).ne']
    have hφ_comp : ContinuousOn (fun t => φ (uof t)) (Set.Icc (lo : ℝ) (hi : ℝ)) :=
      hφ_lip_u.comp hu_cont (fun t ht => hu_mem ht.1 ht.2)
    have hw_c : ContinuousOn w (Set.Icc (lo : ℝ) (hi : ℝ)) :=
      hφ_comp.div (Real.continuousOn_log.mono fun t ht => (hlog_pos t ht).1)
        (fun t ht => (hlog_pos t ht).2)
    exact hw_c.div continuousOn_id fun t ht => (hlog_pos t ht).1
  have hint_eq : ∫ t in (lo : ℝ)..(hi : ℝ), w t / t =
      Φ (uof (hi : ℝ)) - Φ (uof (lo : ℝ)) := by
    have hd : ∀ t ∈ Set.uIcc (lo : ℝ) (hi : ℝ),
        HasDerivAt (fun s : ℝ => Φ (uof s)) (w t / t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast hlohi)] at ht
      have ht_pos : 0 < t := (by exact_mod_cast (by omega : 0 < lo) : (0 : ℝ) < lo).trans_le ht.1
      have hlogt : Real.log t ≠ 0 := (hloglo.trans_le (Real.log_le_log (by positivity) ht.1)).ne'
      have hu_d : HasDerivAt uof (1 / (t * Real.log (x : ℝ))) t := by
        simpa [uof, div_eq_mul_inv, mul_comm, mul_assoc] using
          ((Real.hasDerivAt_log ht_pos.ne').div_const (Real.log (x : ℝ))).congr_deriv
            (by field_simp [ht_pos.ne', hlogx.ne'])
      have hcomp := (hΦ (uof t) (hu_mem ht.1 ht.2)).comp t hu_d
      refine hcomp.congr_deriv ?_
      dsimp [w, uof]
      field_simp [ht_pos.ne', hlogx.ne', hlogt]
    have hi_int : IntervalIntegrable (fun t => w t / t) volume (lo : ℝ) (hi : ℝ) := by
      refine (hw_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by exact_mod_cast hlohi)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_int
  have hlog_step : ∀ n : ℕ, 2 ≤ n →
      Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hneq : (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
      have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = (n - 1) + 1)
      rw [this]; field_simp [hn1_pos.ne']
    rw [← Real.log_div hn_pos hn1_pos.ne', hneq]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((n - 1 : ℕ) : ℝ))]
  have hIcc_split : Finset.Icc lo hi = insert lo (Finset.Ioc lo hi) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hlo_not_Ioc : lo ∉ Finset.Ioc lo hi := by simp
  have hdisc_Ioc : ∀ n ∈ Finset.Ioc lo hi,
      w (n : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) -
        ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), w t / t ≤
      ((L + M) / Real.log (lo : ℝ)) * (1 / ((n - 2 : ℕ) : ℝ) - 1 / ((n - 1 : ℕ) : ℝ)) := by
    intro n hn
    have hn' := Finset.mem_Ioc.mp hn
    have hlog_int_eq : Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) =
        ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (1 / t) := by
      have hd : ∀ t ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ), HasDerivAt Real.log (1 / t) t := by
        intro t ht
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n - 1 ≤ n))] at ht
        have ht0 : t ≠ 0 := ((by exact_mod_cast (by omega : 0 < n - 1) : (0 : ℝ) < _).trans_le ht.1).ne'
        simpa [one_div] using Real.hasDerivAt_log ht0
      have hi1 : IntervalIntegrable (fun t : ℝ => 1 / t) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
        refine (ContinuousOn.div continuousOn_const continuousOn_id fun t ht => ?_).intervalIntegrable
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n - 1 ≤ n))] at ht
        exact ((by exact_mod_cast (by omega : 0 < n - 1) : (0 : ℝ) < _).trans_le ht.1).ne'
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1).symm
    have hw_c_sub : ContinuousOn (fun t => w t / t) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n - 1 ≤ n))]
      exact hw_cont.mono fun t ht =>
        ⟨(by exact_mod_cast (by omega : lo ≤ n - 1) : (lo : ℝ) ≤ _).trans ht.1,
          ht.2.trans (by exact_mod_cast hn'.2)⟩
    have hconst_int : IntervalIntegrable (fun t : ℝ => w (n : ℝ) / t) volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := by
      refine (ContinuousOn.div continuousOn_const continuousOn_id fun t ht => ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n - 1 ≤ n))] at ht
      exact ((by exact_mod_cast (by omega : 0 < n - 1) : (0 : ℝ) < _).trans_le ht.1).ne'
    have hw_sub_eq : w (n : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
        ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), w (n : ℝ) / t := by
      rw [hlog_int_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hw_sub_eq, ← intervalIntegral.integral_sub hconst_int hw_c_sub.intervalIntegrable]
    have hpt_bnd : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        w (n : ℝ) / t - w t / t ≤
          (L + M) / (((n - 1 : ℕ) : ℝ) ^ 2 * Real.log (lo : ℝ)) := by
      intro t ht
      have ht_lo : (lo : ℝ) ≤ t := (by exact_mod_cast (by omega : lo ≤ n - 1) : (lo : ℝ) ≤ _).trans ht.1
      have ht_hi : t ≤ (hi : ℝ) := ht.2.trans (by exact_mod_cast hn'.2)
      have ht_pos : 0 < t := (by exact_mod_cast (by omega : 0 < lo) : (0 : ℝ) < _).trans_le ht_lo
      have hdiff_tn := hw_diff ht_lo ht.2 (by exact_mod_cast hn'.2)
      have hlog_tn : Real.log (n : ℝ) - Real.log t ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
        have h1 : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log t := Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1)) ht.1
        linarith [hlog_step n (by omega)]
      have hlogt_ge1 : 1 ≤ Real.log t :=
        hloglo_gt1.le.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < lo)) ht_lo)
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        hloglo.trans_le (Real.log_le_log (by exact_mod_cast (by omega : 0 < lo)) (by exact_mod_cast hn'.1.le))
      have hlogt_pos : 0 < Real.log t := zero_lt_one.trans_le hlogt_ge1
      have hinv_tn : 1 / Real.log t - 1 / Real.log (n : ℝ) ≤ (1 / ((n - 1 : ℕ) : ℝ)) / Real.log (lo : ℝ) := by
        have h1 : 1 / Real.log t - 1 / Real.log (n : ℝ) =
            (Real.log (n : ℝ) - Real.log t) / (Real.log t * Real.log (n : ℝ)) := by
          field_simp [hlogt_pos.ne', hlogn_pos.ne']
        rw [h1]
        have hden : Real.log (lo : ℝ) ≤ Real.log t * Real.log (n : ℝ) := by
          have : Real.log (lo : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hn'.1.le)
          nlinarith
        exact (div_le_div_of_nonneg_right hlog_tn (mul_pos hlogt_pos hlogn_pos).le).trans
          (div_le_div_of_nonneg_left (by positivity) hloglo hden)
      have hnum_bnd : w (n : ℝ) - w t ≤ (L + M) / (((n - 1 : ℕ) : ℝ) * Real.log (lo : ℝ)) := by
        calc w (n : ℝ) - w t ≤ |w t - w (n : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
          _ ≤ (L / (Real.log (x : ℝ) * Real.log (lo : ℝ))) * (Real.log (n : ℝ) - Real.log t) +
                M * (1 / Real.log t - 1 / Real.log (n : ℝ)) := hdiff_tn
          _ ≤ (L / (Real.log (x : ℝ) * Real.log (lo : ℝ))) * (1 / ((n - 1 : ℕ) : ℝ)) +
                M * ((1 / ((n - 1 : ℕ) : ℝ)) / Real.log (lo : ℝ)) := by gcongr
          _ ≤ (L / (1 * Real.log (lo : ℝ))) * (1 / ((n - 1 : ℕ) : ℝ)) +
                M * ((1 / ((n - 1 : ℕ) : ℝ)) / Real.log (lo : ℝ)) := by
              have hlogx1 : 1 ≤ Real.log (x : ℝ) :=
                hloglo_gt1.le.trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : lo ≤ x)))
              gcongr
          _ = (L + M) / (((n - 1 : ℕ) : ℝ) * Real.log (lo : ℝ)) := by ring
      have hdiv_t : w (n : ℝ) / t - w t / t = (w (n : ℝ) - w t) / t := by ring
      rw [hdiv_t]
      calc (w (n : ℝ) - w t) / t
          ≤ ((L + M) / (((n - 1 : ℕ) : ℝ) * Real.log (lo : ℝ))) / t :=
            div_le_div_of_nonneg_right hnum_bnd ht_pos.le
        _ ≤ ((L + M) / (((n - 1 : ℕ) : ℝ) * Real.log (lo : ℝ))) / ((n - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < n - 1)) ht.1
        _ = (L + M) / (((n - 1 : ℕ) : ℝ) ^ 2 * Real.log (lo : ℝ)) := by ring
    have hconst_le : ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (w (n : ℝ) / t - w t / t) ≤
        ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), ((L + M) / (((n - 1 : ℕ) : ℝ) ^ 2 * Real.log (lo : ℝ))) := by
      refine intervalIntegral.integral_mono_on (by exact_mod_cast (by omega : n - 1 ≤ n))
        (hconst_int.sub hw_c_sub.intervalIntegrable) intervalIntegrable_const hpt_bnd
    have hconst_val : (∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ),
          ((L + M) / (((n - 1 : ℕ) : ℝ) ^ 2 * Real.log (lo : ℝ)))) =
        (L + M) / (((n - 1 : ℕ) : ℝ) ^ 2 * Real.log (lo : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = (n - 1) + 1)
        linarith
      rw [hdiff1, one_mul]
    have htel_step : (L + M) / (((n - 1 : ℕ) : ℝ) ^ 2 * Real.log (lo : ℝ)) ≤
        ((L + M) / Real.log (lo : ℝ)) * (1 / ((n - 2 : ℕ) : ℝ) - 1 / ((n - 1 : ℕ) : ℝ)) := by
      have hm2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
      have hm1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hsub : ((n - 1 : ℕ) : ℝ) - ((n - 2 : ℕ) : ℝ) = 1 := by
        have : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : n - 1 = n - 2 + 1)
        linarith
      have heq_t : 1 / ((n - 2 : ℕ) : ℝ) - 1 / ((n - 1 : ℕ) : ℝ) =
          1 / (((n - 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
        field_simp [hm2.ne', hm1.ne']; linarith
      rw [heq_t]
      have hsq : ((n - 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
        have : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n - 1)
        nlinarith
      calc (L + M) / (((n - 1 : ℕ) : ℝ) ^ 2 * Real.log (lo : ℝ))
          = ((L + M) / Real.log (lo : ℝ)) / ((n - 1 : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ ((L + M) / Real.log (lo : ℝ)) / (((n - 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hm2 hm1) hsq
        _ = ((L + M) / Real.log (lo : ℝ)) * (1 / (((n - 2 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ))) := by ring
    exact hconst_le.trans (hconst_val.le.trans htel_step)
  have hdisc_sum :
      (∑ n ∈ Finset.Icc lo hi, w (n : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) -
        (Φ (uof (hi : ℝ)) - Φ (uof (lo : ℝ))) ≤
      (2 * (M + L)) / Real.log (lo : ℝ) := by
    rw [hIcc_split, Finset.sum_insert hlo_not_Ioc, ← hint_eq, ← sum_Ioc_intervalIntegral _ lo hi hlohi hw_cont]
    have h1 : w (lo : ℝ) * (Real.log (lo : ℝ) - Real.log ((lo - 1 : ℕ) : ℝ)) ≤ M / Real.log (lo : ℝ) := by
      have hw1 := hw_le (le_refl (lo : ℝ)) (by exact_mod_cast hlohi : (lo : ℝ) ≤ (hi : ℝ))
      have hl1 := hlog_step lo (by omega)
      have hinv1 : 1 / ((lo - 1 : ℕ) : ℝ) ≤ 1 := by
        have : (1 : ℝ) ≤ ((lo - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ lo - 1)
        exact div_le_one_of_le₀ this (by positivity)
      have hlog_nn : 0 ≤ Real.log (lo : ℝ) - Real.log ((lo - 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < lo - 1))
          (by exact_mod_cast (by omega : lo - 1 ≤ lo)))
      calc w (lo : ℝ) * (Real.log (lo : ℝ) - Real.log ((lo - 1 : ℕ) : ℝ))
          ≤ (M / Real.log (lo : ℝ)) * 1 :=
            mul_le_mul hw1 (hl1.trans hinv1) hlog_nn (by positivity)
        _ = M / Real.log (lo : ℝ) := mul_one _
    have h2 : (∑ n ∈ Finset.Ioc lo hi, w (n : ℝ) * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) -
          ∑ n ∈ Finset.Ioc lo hi, ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), w t / t ≤
        (L + M) / Real.log (lo : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum hdisc_Ioc).trans ?_
      rw [← Finset.mul_sum]
      have htel : ∑ n ∈ Finset.Ioc lo hi, (1 / ((n - 2 : ℕ) : ℝ) - 1 / ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
        have hIoc_eq : Finset.Ioc lo hi = Finset.Ico (lo + 1) (hi + 1) := by
          ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
        have hinj : ∑ n ∈ Finset.Ico (lo + 1) (hi + 1),
              (1 / ((n - 2 : ℕ) : ℝ) - 1 / ((n - 1 : ℕ) : ℝ)) =
            ∑ m ∈ Finset.Ico (lo - 1) (hi - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
          · intro m hm; simp only [Finset.mem_Ico] at hm
            exact ⟨m + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            simp only [Finset.mem_Ico] at hn
            have : n - 2 + 1 = n - 1 := by omega
            rw [this]
        rw [hIoc_eq, hinj, sum_Ico_sub_fwd (fun m => 1 / (m : ℝ)) (by omega)]
        have hlo1_ge : (1 : ℝ) ≤ ((lo - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ lo - 1)
        have h1 : 1 / ((lo - 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hlo1_ge (by positivity)
        have h2 : 0 ≤ 1 / ((hi - 1 : ℕ) : ℝ) := by positivity
        linarith
      calc ((L + M) / Real.log (lo : ℝ)) *
            ∑ n ∈ Finset.Ioc lo hi, (1 / ((n - 2 : ℕ) : ℝ) - 1 / ((n - 1 : ℕ) : ℝ))
          ≤ ((L + M) / Real.log (lo : ℝ)) * 1 := mul_le_mul_of_nonneg_left htel (by positivity)
        _ = (L + M) / Real.log (lo : ℝ) := mul_one _
    have h2' : M / Real.log (lo : ℝ) + (L + M) / Real.log (lo : ℝ) ≤ 2 * (M + L) / Real.log (lo : ℝ) := by
      have : 0 ≤ L / Real.log (lo : ℝ) := by positivity
      linarith [show M / Real.log (lo : ℝ) + (L + M) / Real.log (lo : ℝ) = (2 * M + L) / Real.log (lo : ℝ) by ring,
        show (2 * M + L) / Real.log (lo : ℝ) ≤ 2 * (M + L) / Real.log (lo : ℝ) by gcongr; linarith]
    linarith
  have hR_le := (le_abs_self _).trans hR_err
  rw [← hB_split] at hR_le
  rw [hprime_eq]
  have hconst : (3 * C_M * (M + L)) / Real.log (lo : ℝ) + (2 * (M + L)) / Real.log (lo : ℝ) =
      ((3 * C_M + 2) * (M + L)) / Real.log (lo : ℝ) := by ring
  linarith

private lemma chen10_a1_le_at_4849 :
    chen10_a1 ≤ 2 * Real.exp Real.eulerMascheroniConstant *
      (Real.log ((4849 / 1000 : ℝ) - 1) + ((4849 / 1000 : ℝ) - 4) ^ 3 / 144) / (4849 / 1000 : ℝ) := by
  unfold chen10_a1 chen10_s0
  have heg_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hlog_step : Real.log ((485 / 100 : ℝ) - 1) - Real.log ((4849 / 1000 : ℝ) - 1) ≤ 1 / 3849 := by
    have hdiv : ((485 / 100 : ℝ) - 1) / ((4849 / 1000 : ℝ) - 1) = 1 + 1 / 3849 := by norm_num
    rw [← Real.log_div (by norm_num) (by norm_num), hdiv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 3849)]
  have hlog_lo_3849 : (1347 / 1000 : ℝ) ≤ Real.log ((4849 / 1000 : ℝ) - 1) := by
    have h := Real.sum_range_le_log_div (x := (2849 / 4849 : ℝ)) (by norm_num) (by norm_num) 5
    have hlog : Real.log ((1 + (2849 / 4849 : ℝ)) / (1 - 2849 / 4849)) =
        Real.log ((4849 / 1000 : ℝ) - 1) := by norm_num
    rw [hlog] at h
    have hnum : (1347 / 2000 : ℝ) ≤
        ∑ i ∈ Finset.range 5, ((2849 / 4849 : ℝ)) ^ (2 * i + 1) / (2 * i + 1) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    linarith
  have hcore : (Real.log ((485 / 100 : ℝ) - 1) + ((485 / 100 : ℝ) - 4) ^ 3 / 144) / (485 / 100 : ℝ) ≤
      (Real.log ((4849 / 1000 : ℝ) - 1) + ((4849 / 1000 : ℝ) - 4) ^ 3 / 144) / (4849 / 1000 : ℝ) := by
    linarith
  nlinarith

lemma chen10_A1_density_lower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      let P₁ := chen10_P1 x
      let z := chen10_z x
      let D_ros := chen10_D x
      (hP1 : 5 ≤ P₁) →
      (chen10_a1 - ε) * sieveProductPrimeFactors (totientSieve P₁ z hP1) ≤
        (totientSieve P₁ z hP1).mainSum
          (LinearSieve.lowerRosserWeight (prodPrimesIco P₁ z) D_ros) := by
  obtain ⟨K, hK, hlocal_all⟩ := totientSieve_hasDimOne
  let s_lo : ℝ := 4849 / 1000
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s_lo (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.1 (eventually_all_depth_suzuki_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := s_lo)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) (by norm_num) ε hε)
  have hpow_gt : ∀ᶠ x : ℕ in atTop,
      ((chen10_z x : ℝ) : ℝ) < (chen10_D x : ℝ) ^ (1 / s_lo) := by
    have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ (1 / 50000 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 50000)).comp tendsto_natCast_atTop_atTop
    filter_upwards [(eventually_ge_atTop (1000000 : ℕ)), (hlim.eventually (eventually_gt_atTop (10 : ℝ)))] with x hx hxp
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    have hD_lo : (1 / 2 : ℝ) * (x : ℝ) ^ (485 / 1000 : ℝ) ≤ (chen10_D x : ℝ) := by
      dsimp [chen10_D]
      have hxD : (2 : ℝ) ≤ (x : ℝ) ^ (485 / 1000 : ℝ) := by
        calc (2 : ℝ) ≤ 10 ^ (24 : ℕ) := by norm_num
          _ ≤ ((x : ℝ) ^ (1 / 50000 : ℝ)) ^ (24 : ℕ) := by gcongr
          _ ≤ (x : ℝ) ^ (485 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      linarith [Nat.sub_one_lt_floor ((x : ℝ) ^ (485 / 1000 : ℝ))]
    have hz_hi : (chen10_z x : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 10 : ℝ) := by
      dsimp [chen10_z]
      have hxz : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (x : ℝ) ^ (1 / 10 : ℝ))]
    have hpow_half : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / s_lo) := by
      have h1 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / s_lo) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by dsimp [s_lo]; norm_num)
      simpa using h1
    have hpow_x : 4 * (x : ℝ) ^ (1 / 10 : ℝ) ≤ ((1 / 2 : ℝ) * (x : ℝ) ^ (485 / 1000 : ℝ)) ^ (1 / s_lo) := by
      have h12 : (1 / 2 : ℝ) ^ (1 / s_lo) * (x : ℝ) ^ (485 / 4849 : ℝ) =
          ((1 / 2 : ℝ) * (x : ℝ) ^ (485 / 1000 : ℝ)) ^ (1 / s_lo) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx_pos.le]
        congr 2; dsimp [s_lo]; norm_num
      have hx_tail : 8 ≤ (x : ℝ) ^ (1 / 48490 : ℝ) := by
        have hx2 : (10 : ℝ) ≤ (x : ℝ) ^ (1 / 50000 : ℝ) := hxp.le
        calc (8 : ℝ) ≤ 10 := by norm_num
          _ ≤ (x : ℝ) ^ (1 / 50000 : ℝ) := hx2
          _ ≤ (x : ℝ) ^ (1 / 48490 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have hx_pow : 8 * (x : ℝ) ^ (1 / 10 : ℝ) ≤ (x : ℝ) ^ (485 / 4849 : ℝ) := by
        have heq : (485 / 4849 : ℝ) = 1 / 10 + 1 / 48490 := by norm_num
        rw [heq, Real.rpow_add hx_pos]
        nlinarith [Real.rpow_nonneg hx_pos.le (1 / 10 : ℝ)]
      rw [← h12]
      calc 4 * (x : ℝ) ^ (1 / 10 : ℝ) = (1 / 2 : ℝ) * (8 * (x : ℝ) ^ (1 / 10 : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (1 / s_lo) * (x : ℝ) ^ (485 / 4849 : ℝ) := by
          exact mul_le_mul hpow_half hx_pow (by positivity) (by positivity)
    have hpow_D : ((1 / 2 : ℝ) * (x : ℝ) ^ (485 / 1000 : ℝ)) ^ (1 / s_lo) ≤ (chen10_D x : ℝ) ^ (1 / s_lo) :=
      Real.rpow_le_rpow (by positivity) hD_lo (by positivity)
    have hxr_pos : 0 < (x : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx_pos (1 / 10 : ℝ)
    linarith only [hz_hi, hpow_x, hpow_D, hxr_pos]
  have hD_lim : Tendsto chen10_D atTop atTop := by
    have hr : Tendsto (fun x : ℕ => ((chen10_D x : ℕ) : ℝ)) atTop atTop := by
      have h0 : Tendsto (fun x : ℕ => (x : ℝ) ^ (485 / 1000 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 485 / 1000)).comp tendsto_natCast_atTop_atTop
      have hsub : ∀ x : ℕ, ((x : ℝ) ^ (485 / 1000 : ℝ)) - 1 ≤ (chen10_D x : ℝ) := fun x => by
        dsimp [chen10_D]; exact le_of_lt (Nat.sub_one_lt_floor _)
      exact tendsto_atTop_mono hsub (h0.atTop_add tendsto_const_nhds)
    exact tendsto_natCast_atTop_iff.mp hr
  have hz_lim : Tendsto chen10_z atTop atTop := by
    have hr : Tendsto (fun x : ℕ => ((chen10_z x : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun x => Nat.le_ceil _)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop)
    exact tendsto_natCast_atTop_iff.mp hr
  filter_upwards [hpow_gt, hD_lim.eventually (eventually_ge_atTop (max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊))),
    hz_lim.eventually (eventually_ge_atTop 2)] with x hxz hDx hzx
  intro P₁ z D_ros hP1
  have hD2 : 2 ≤ D_ros := (le_max_left _ _).trans hDx
  have hDσ : Dσ ≤ (D_ros : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hDx))
  have hDE : DE ≤ (D_ros : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hDx))
  let z' := ⌈(D_ros : ℝ) ^ (1 / s_lo)⌉₊
  have hzz' : z < z' := Nat.lt_ceil.mpr hxz
  have hz'2 : 2 ≤ z' := by omega
  let S := totientSieve P₁ z hP1
  have hmain := h S K hK (hlocal_all P₁ z hP1) D_ros hD2 s_lo (by norm_num) (hσ (D_ros : ℝ) hDσ) hz'2
  have herror := (hE (D_ros : ℝ) hDE (2 * ((suzukiSupportedBelow S z').card + 1))).2
  have hsupp_eq : suzukiSupportedBelow S z' = S.prodPrimes.primeFactors := by
    ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    have hltz : p < z := (mem_primeFactors_prodPrimesIco hp).2.2
    exact hltz.trans hzz'
  have hVeq : suzukiVProduct S (z' : ℝ) = sieveProductPrimeFactors S :=
    suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (z := (z' : ℝ)) fun p hp => by
      exact_mod_cast ((mem_primeFactors_prodPrimesIco hp).2.2.trans hzz')
  have hVpos : 0 ≤ suzukiVProduct S (z' : ℝ) := (suzukiVProduct_pos S (z' : ℝ)).le
  have hlower_s : chen10_a1 ≤ suzukiContinuousLowerFactor s_lo :=
    chen10_a1_le_at_4849.trans (chen10_lower_near_five (by norm_num) (by norm_num))
  have hstep1 : (chen10_a1 - ε) * suzukiVProduct S (z' : ℝ) ≤
      (suzukiContinuousLowerFactor s_lo -
          C * Real.exp (Real.sqrt K) *
            errorEnvelope jr1965Section13HatLayers (2 * ((suzukiSupportedBelow S z').card + 1))
              (D_ros : ℝ) 16 s_lo * (Real.log (D_ros : ℝ)) ^ (-(1 / 2 : ℝ))) *
        suzukiVProduct S (z' : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hVpos
    linarith
  have hmain' : suzukiVProduct S (z' : ℝ) * (suzukiContinuousLowerFactor s_lo -
          C * Real.exp (Real.sqrt K) *
            errorEnvelope jr1965Section13HatLayers (2 * ((suzukiSupportedBelow S z').card + 1))
              (D_ros : ℝ) 16 s_lo * (Real.log (D_ros : ℝ)) ^ (-(1 / 2 : ℝ))) ≤
      lowerRosserSetDensitySum S.nu D_ros (suzukiSupportedBelow S z') := hmain
  rw [mul_comm (suzukiVProduct S (z' : ℝ))] at hmain'
  have hfinal := hstep1.trans hmain'
  rw [hVeq, hsupp_eq, ← mainSum_lowerRosserWeight_eq_setDensitySum S D_ros] at hfinal
  exact hfinal

private lemma f_up_lipschitz {a b : ℝ} (ha1 : 3 / 2 ≤ a) (ha4 : a ≤ 4)
    (hb1 : 3 / 2 ≤ b) (hb4 : b ≤ 4) :
    |(if a ≤ 3 then (1 : ℝ) else 1 + (a - 3) ^ 2 / 4) / a -
        (if b ≤ 3 then (1 : ℝ) else 1 + (b - 3) ^ 2 / 4) / b| ≤
      3 * |a - b| := by
  let f : ℝ → ℝ := fun s => (if s ≤ 3 then (1 : ℝ) else 1 + (s - 3) ^ 2 / 4) / s
  have hmono_le : ∀ {x y : ℝ}, 3 / 2 ≤ x → x ≤ y → y ≤ 4 → |f x - f y| ≤ 3 * (y - x) := by
    intro x y hx hxy hy
    have hinv_lip : ∀ {u v : ℝ}, 3 / 2 ≤ u → u ≤ v → |1 / u - 1 / v| ≤ (4 / 9) * (v - u) := by
      intro u v hu huv
      have hu0 : 0 < u := by linarith
      have hv0 : 0 < v := by linarith
      have heq : 1 / u - 1 / v = (v - u) / (u * v) := by field_simp [hu0.ne', hv0.ne']
      rw [heq, abs_div, abs_of_nonneg (sub_nonneg.mpr huv), abs_of_pos (mul_pos hu0 hv0)]
      have hden : (9 / 4 : ℝ) ≤ u * v := by nlinarith
      calc (v - u) / (u * v) ≤ (v - u) / (9 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by norm_num) hden
        _ = (4 / 9 : ℝ) * (v - u) := by ring
    have hhi_eq : ∀ {s : ℝ}, 3 ≤ s → f s = (13 / 4 : ℝ) * (1 / s) - 3 / 2 + s / 4 := by
      intro s hs
      dsimp [f]
      split_ifs with hs3
      · have hs_eq : s = 3 := le_antisymm hs3 hs
        subst hs_eq; norm_num
      · have hs0 : s ≠ 0 := by linarith
        field_simp [hs0]; ring
    by_cases hy3 : y ≤ 3
    · have hx3 : x ≤ 3 := hxy.trans hy3
      dsimp [f]; rw [ite_eq_left hx3, ite_eq_left hy3]
      calc |1 / x - 1 / y| ≤ (4 / 9) * (y - x) := hinv_lip hx hxy
        _ ≤ 3 * (y - x) := by nlinarith
    · by_cases hx3 : 3 ≤ x
      · rw [hhi_eq hx3, hhi_eq (hx3.trans hxy)]
        have hdiff : ((13 / 4 : ℝ) * (1 / x) - 3 / 2 + x / 4) -
              ((13 / 4 : ℝ) * (1 / y) - 3 / 2 + y / 4) =
            (13 / 4 : ℝ) * (1 / x - 1 / y) - (y - x) / 4 := by ring
        rw [hdiff]
        calc |(13 / 4 : ℝ) * (1 / x - 1 / y) - (y - x) / 4|
            ≤ |(13 / 4 : ℝ) * (1 / x - 1 / y)| + |(y - x) / 4| := by
              simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le ((13 / 4 : ℝ) * (1 / x - 1 / y)) 0 ((y - x) / 4)
          _ = (13 / 4 : ℝ) * |1 / x - 1 / y| + (y - x) / 4 := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 4), abs_div,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (sub_nonneg.mpr hxy)]
          _ ≤ (13 / 4 : ℝ) * ((4 / 9 : ℝ) * (y - x)) + (y - x) / 4 := by
              have := hinv_lip hx hxy
              linarith
          _ ≤ 3 * (y - x) := by nlinarith
      · have hxlt : x ≤ 3 := le_of_not_ge hx3
        have h3y : 3 ≤ y := le_of_not_ge hy3
        have hfx3 : |f x - f 3| ≤ 3 * (3 - x) := by
          dsimp [f]; rw [ite_eq_left hxlt, ite_eq_left (le_refl 3)]
          calc |1 / x - 1 / 3| ≤ (4 / 9) * (3 - x) := hinv_lip hx hxlt
            _ ≤ 3 * (3 - x) := by nlinarith
        have h3fy : |f 3 - f y| ≤ 3 * (y - 3) := by
          rw [hhi_eq (le_refl 3), hhi_eq h3y]
          have hdiff : ((13 / 4 : ℝ) * (1 / 3) - 3 / 2 + 3 / 4) -
                ((13 / 4 : ℝ) * (1 / y) - 3 / 2 + y / 4) =
              (13 / 4 : ℝ) * (1 / 3 - 1 / y) - (y - 3) / 4 := by ring
          rw [hdiff]
          calc |(13 / 4 : ℝ) * (1 / 3 - 1 / y) - (y - 3) / 4|
              ≤ |(13 / 4 : ℝ) * (1 / 3 - 1 / y)| + |(y - 3) / 4| := by
                simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le ((13 / 4 : ℝ) * (1 / 3 - 1 / y)) 0 ((y - 3) / 4)
            _ = (13 / 4 : ℝ) * |1 / 3 - 1 / y| + (y - 3) / 4 := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 4), abs_div,
                  abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg (sub_nonneg.mpr h3y)]
            _ ≤ (13 / 4 : ℝ) * ((4 / 9 : ℝ) * (y - 3)) + (y - 3) / 4 := by
                have := hinv_lip (by norm_num) h3y
                linarith
            _ ≤ 3 * (y - 3) := by nlinarith
        have htri : |f x - f y| ≤ |f x - f 3| + |f 3 - f y| := by
          simpa using abs_sub_le (f x) (f 3) (f y)
        linarith
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
    simpa [f, abs_sub_comm] using hmono_le ha1 hab hb4
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    simpa [f, abs_sub_comm] using hmono_le hb1 hba ha4

private lemma monotone_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    ∀ ⦃u v⦄, a ≤ u → u ≤ v → v ≤ b → f u ≤ f v := by
  intro u v hau huv hvb
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc u v) := fun x hx =>
      (hderiv x ⟨hau.trans hx.1, hx.2.trans hvb⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo u v, HasDerivAt f (f' x) x := fun x hx =>
      hderiv x ⟨hau.trans hx.1.le, hx.2.le.trans hvb⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hc_nn : 0 ≤ f' c := hnn c ⟨hau.trans hc.1.le, hc.2.le.trans hvb⟩
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    linarith [mul_nonneg hc_nn (sub_nonneg.mpr huv)]

private lemma tendsto_chen10_z : Tendsto chen10_z atTop atTop := by
  have hr : Tendsto (fun x : ℕ => ((chen10_z x : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun x => Nat.le_ceil _)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop)
  exact tendsto_natCast_atTop_iff.mp hr

set_option maxHeartbeats 1500000 in
lemma chen10_A2_density_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      let P₁ := chen10_P1 x
      let z := chen10_z x
      let y := chen10_root x
      let D_ros := chen10_D x
      (hP1 : 5 ≤ P₁) →
      ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
        (1 / ((p : ℝ) - 1)) * (totientSieve P₁ z hP1).mainSum
          (LinearSieve.upperRosserWeight (prodPrimesIco P₁ z) (D_ros / p)) ≤
        (chen10_a2 + ε) * sieveProductPrimeFactors (totientSieve P₁ z hP1) := by
  obtain ⟨K, hK, hlocal_all⟩ := totientSieve_hasDimOne
  obtain ⟨C_M, hCM_pos, hCM⟩ := mertensFirst
  have heg_pos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  let δ : ℝ := min (ε / 100) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  obtain ⟨D₀, hD₀⟩ := chen10_upper_general_le_four hK hδ
  have hlarge : ∀ᶠ x : ℕ in atTop,
      ((x : ℝ) ≥ 1000000) ∧
      (∀ p ∈ Finset.Icc (chen10_z x) (chen10_root x),
        D₀ ≤ chen10_D x / p ∧ 2 ≤ chen10_D x / p ∧
        3 / 2 ≤ Real.log ((chen10_D x / p : ℕ) : ℝ) / Real.log (chen10_z x : ℝ) ∧
        Real.log ((chen10_D x / p : ℕ) : ℝ) / Real.log (chen10_z x : ℝ) ≤ 4) ∧
      60 / Real.log (x : ℝ) ≤ δ / (20 * Real.exp Real.eulerMascheroniConstant) ∧
      2 ≤ chen10_z x ∧ 3 ≤ chen10_z x ∧ chen10_z x ≤ Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) ∧
      Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 ≤ chen10_root x ∧ chen10_root x ≤ x ∧
      (1 / ((chen10_z x : ℝ) - 1)) * (chen10_a2 + 1) ≤ ε / 4 ∧
      (3 * C_M + 2) / Real.log (chen10_z x : ℝ) ≤ 1 ∧
      (2 * Real.exp Real.eulerMascheroniConstant) *
          (((3 * C_M + 2) * (1 + 30)) / Real.log (chen10_z x : ℝ) +
           ((3 * C_M + 2) * (1 + 5)) / Real.log ((Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 : ℕ) : ℝ)) +
        3 * (δ + 6 * Real.exp Real.eulerMascheroniConstant * (60 / Real.log (x : ℝ))) ≤ ε / 2 := by
    have hr_1 : Tendsto (fun x : ℕ => (x : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
    have hlogx : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlogz : Tendsto (fun x : ℕ => Real.log (chen10_z x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_iff.mpr tendsto_chen10_z)
    have hlogcut : Tendsto (fun x : ℕ => Real.log ((Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 : ℕ) : ℝ)) atTop atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      have hfl : ∀ x : ℕ, (x : ℝ) ^ (185 / 1000 : ℝ) ≤ (Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 : ℕ) := fun x => by
        push_cast; exact (Nat.lt_floor_add_one _).le
      exact tendsto_atTop_mono hfl ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 185 / 1000)).comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (1000000 : ℕ),
      hr_1.eventually (eventually_gt_atTop (max (D₀ : ℝ) 100)),
      hlogx.eventually (eventually_gt_atTop (max 3000 (1200 * Real.exp Real.eulerMascheroniConstant / δ))),
      hlogx.eventually (eventually_gt_atTop (10000 * Real.exp Real.eulerMascheroniConstant / ε)),
      hlogz.eventually (eventually_gt_atTop (max (3 * C_M + 2) (1000 * (3 * C_M + 2) * 35 * Real.exp Real.eulerMascheroniConstant / ε))),
      hlogcut.eventually (eventually_gt_atTop (1000 * (3 * C_M + 2) * 10 * Real.exp Real.eulerMascheroniConstant / ε)),
      tendsto_chen10_z.eventually (eventually_gt_atTop (⌈4 * (chen10_a2 + 1) / ε⌉₊ + 10))] with x hx hx100 hlogx1 hlogx2 hlogz1 hlogcut1 hzbig
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    have hz_ge10 : 10 ≤ chen10_z x := by have : ⌈4 * (chen10_a2 + 1) / ε⌉₊ + 10 < chen10_z x := hzbig; omega
    have hz2 : 2 ≤ chen10_z x := by omega
    have hz3 : 3 ≤ chen10_z x := by omega
    have hD_lo : (1 / 2 : ℝ) * (x : ℝ) ^ (485 / 1000 : ℝ) ≤ (chen10_D x : ℝ) := by
      dsimp [chen10_D]
      have : (2 : ℝ) ≤ (x : ℝ) ^ (485 / 1000 : ℝ) := by
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (x : ℝ) ^ (1 / 100 : ℝ) := (le_max_right _ _).trans hx100.le
          _ ≤ (x : ℝ) ^ (485 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      linarith [Nat.sub_one_lt_floor ((x : ℝ) ^ (485 / 1000 : ℝ))]
    have hD_hi : (chen10_D x : ℝ) ≤ (x : ℝ) ^ (485 / 1000 : ℝ) := by
      dsimp [chen10_D]; exact Nat.floor_le (by positivity)
    have hz_lo : (x : ℝ) ^ (1 / 10 : ℝ) ≤ (chen10_z x : ℝ) := by dsimp [chen10_z]; exact Nat.le_ceil _
    have hz_hi : (chen10_z x : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 10 : ℝ) := by
      dsimp [chen10_z]
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (x : ℝ) ^ (1 / 10 : ℝ)),
        Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    have hy_hi : (chen10_root x : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp [chen10_root]; exact Nat.floor_le (by positivity)
    have hy_lo : (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) ≤ (chen10_root x : ℝ) := by
      dsimp [chen10_root]
      have : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (x : ℝ) ^ (1 / 100 : ℝ) := (le_max_right _ _).trans hx100.le
          _ ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      linarith [Nat.sub_one_lt_floor ((x : ℝ) ^ (1 / 3 : ℝ))]
    have hx_15 : 100 * max (D₀ : ℝ) 100 ≤ (x : ℝ) ^ (91 / 600 : ℝ) := by
      have hx100' : max (D₀ : ℝ) 100 ≤ (x : ℝ) ^ (1 / 100 : ℝ) := hx100.le
      have hx_gt : (100 : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) := (le_max_right _ _).trans hx100'
      calc 100 * max (D₀ : ℝ) 100 ≤ (x : ℝ) ^ (1 / 100 : ℝ) * (x : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul hx_gt hx100' (by positivity) (by positivity)
        _ = (x : ℝ) ^ (2 / 100 : ℝ) := by rw [← Real.rpow_add hx_pos]; congr 1; norm_num
        _ ≤ (x : ℝ) ^ (91 / 600 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hlogx_3000 : 3000 ≤ Real.log (x : ℝ) := (le_max_left _ _).trans hlogx1.le
    refine ⟨by exact_mod_cast hx, ?_, ?_, hz2, hz3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hpz, hpy⟩ := Finset.mem_Icc.mp hp
      have hp_ge3 : 3 ≤ p := hz3.trans hpz
      have hp_pos_nat : 0 < p := by omega
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pos_nat
      have hp_le_y : (p : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
        (by exact_mod_cast hpy : (p : ℝ) ≤ (chen10_root x : ℝ)).trans hy_hi
      have hDp_lo : (1 / 4 : ℝ) * (x : ℝ) ^ (91 / 600 : ℝ) ≤ ((chen10_D x / p : ℕ) : ℝ) := by
        have hlt_mul : chen10_D x < (chen10_D x / p + 1) * p :=
          (Nat.lt_mul_div_succ (chen10_D x) hp_pos_nat).trans_eq (mul_comm _ _)
        have hquo : (chen10_D x : ℝ) / p - 1 < ((chen10_D x / p : ℕ) : ℝ) := by
          have h1 : (chen10_D x : ℝ) < (((chen10_D x / p : ℕ) : ℝ) + 1) * p := by exact_mod_cast hlt_mul
          have h2 : (chen10_D x : ℝ) / p < ((chen10_D x / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hp_pos).mpr h1
          linarith
        have hDdiv : (1 / 2 : ℝ) * (x : ℝ) ^ (91 / 600 : ℝ) ≤ (chen10_D x : ℝ) / p := by
          have hexp : (485 / 1000 : ℝ) = 91 / 600 + 1 / 3 := by norm_num
          have hp_pow : (x : ℝ) ^ (91 / 600 : ℝ) * (p : ℝ) ≤ (x : ℝ) ^ (485 / 1000 : ℝ) := by
            rw [hexp, Real.rpow_add hx_pos]; gcongr
          have hle : (1 / 2 : ℝ) * (x : ℝ) ^ (91 / 600 : ℝ) * p ≤ (chen10_D x : ℝ) := by nlinarith only [hD_lo, hp_pow]
          exact (le_div_iff₀ hp_pos).mpr hle
        have hx15_ge4 : (4 : ℝ) ≤ (x : ℝ) ^ (91 / 600 : ℝ) := by
          have h100 : (100 : ℝ) ≤ max (D₀ : ℝ) 100 := le_max_right _ _
          nlinarith only [hx_15, h100]
        linarith only [hquo, hDdiv, hx15_ge4]
      have hDp_real : (chen10_D x / p : ℕ) ≥ D₀ ∧ 2 ≤ chen10_D x / p := by
        have h100 : 100 * max (D₀ : ℝ) 100 ≤ (x : ℝ) ^ (91 / 600 : ℝ) := hx_15
        have hmax : max (D₀ : ℝ) 100 ≤ ((chen10_D x / p : ℕ) : ℝ) := by
          have h0 : 0 ≤ max (D₀ : ℝ) 100 := by positivity
          nlinarith only [hDp_lo, h100, h0]
        exact ⟨by exact_mod_cast (le_max_left (D₀ : ℝ) 100).trans hmax,
          by exact_mod_cast (by norm_num : (2 : ℝ) ≤ 100).trans ((le_max_right (D₀ : ℝ) 100).trans hmax)⟩
      have hs_p_bnd : 3 / 2 ≤ Real.log ((chen10_D x / p : ℕ) : ℝ) / Real.log (chen10_z x : ℝ) ∧
          Real.log ((chen10_D x / p : ℕ) : ℝ) / Real.log (chen10_z x : ℝ) ≤ 4 := by
        have hz_pos : 0 < (chen10_z x : ℝ) := by exact_mod_cast (by omega : 0 < chen10_z x)
        have hz1 : 1 < (chen10_z x : ℝ) := by exact_mod_cast (by omega : 1 < chen10_z x)
        have hlogz_pos : 0 < Real.log (chen10_z x : ℝ) := Real.log_pos hz1
        have hlogz_hi : Real.log (chen10_z x : ℝ) ≤ (1 / 10 : ℝ) * Real.log (x : ℝ) + Real.log 2 := by
          have h := Real.log_le_log hz_pos hz_hi
          rwa [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos, add_comm] at h
        have hlogz_lo : (1 / 10 : ℝ) * Real.log (x : ℝ) ≤ Real.log (chen10_z x : ℝ) := by
          have h := Real.log_le_log (by positivity) hz_lo
          rwa [Real.log_rpow hx_pos] at h
        have hlogDp_lo : (91 / 600 : ℝ) * Real.log (x : ℝ) - Real.log 4 ≤ Real.log ((chen10_D x / p : ℕ) : ℝ) := by
          have h := Real.log_le_log (by positivity) hDp_lo
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos] at h
          have h14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
          linarith only [h, h14]
        have hlogDp_hi : Real.log ((chen10_D x / p : ℕ) : ℝ) ≤ (385 / 1000 : ℝ) * Real.log (x : ℝ) := by
          have hdp_le : ((chen10_D x / p : ℕ) : ℝ) ≤ (x : ℝ) ^ (385 / 1000 : ℝ) := by
            have h1 : ((chen10_D x / p : ℕ) : ℝ) ≤ (chen10_D x : ℝ) / p := Nat.cast_div_le
            have h2 : (chen10_D x : ℝ) / p ≤ (x : ℝ) ^ (485 / 1000 : ℝ) / (x : ℝ) ^ (1 / 10 : ℝ) :=
              div_le_div₀ (by positivity) hD_hi (by positivity) (hz_lo.trans (by exact_mod_cast hpz))
            have h3 : (x : ℝ) ^ (485 / 1000 : ℝ) / (x : ℝ) ^ (1 / 10 : ℝ) = (x : ℝ) ^ (385 / 1000 : ℝ) := by
              rw [← Real.rpow_sub hx_pos]; congr 1; norm_num
            linarith only [h1, h2, h3]
          have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < chen10_D x / p)) hdp_le
          rwa [Real.log_rpow hx_pos] at h
        have hlog2_lt1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
        have hlog4_lt2 : Real.log 4 < 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
        constructor
        · rw [le_div_iff₀ hlogz_pos]
          linarith only [hlogx_3000, hlogz_hi, hlogDp_lo, hlog2_lt1, hlog4_lt2]
        · rw [div_le_iff₀ hlogz_pos]
          linarith only [hlogx_3000, hlogz_lo, hlogDp_hi]
      exact ⟨hDp_real.1, hDp_real.2, hs_p_bnd.1, hs_p_bnd.2⟩
    · have hdx : 1200 * Real.exp Real.eulerMascheroniConstant / δ ≤ Real.log (x : ℝ) :=
        (le_max_right _ _).trans hlogx1.le
      have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith only [hlogx_3000]
      rw [div_le_div_iff₀ hlogx_pos (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hdx
      nlinarith only [hdx, heg_pos, hδ]
    · dsimp [chen10_z]
      refine Nat.ceil_le.mpr ?_
      have : (x : ℝ) ^ (1 / 10 : ℝ) ≤ (Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) : ℝ) := by
        have hpow_le : 2 * (x : ℝ) ^ (1 / 10 : ℝ) ≤ (x : ℝ) ^ (185 / 1000 : ℝ) := by
          have hexp : (185 / 1000 : ℝ) = 1 / 10 + 85 / 1000 := by norm_num
          rw [hexp, Real.rpow_add hx_pos]
          have h2 : 2 ≤ (x : ℝ) ^ (85 / 1000 : ℝ) := by
            calc (2 : ℝ) ≤ 100 := by norm_num
              _ ≤ (x : ℝ) ^ (1 / 100 : ℝ) := (le_max_right _ _).trans hx100.le
              _ ≤ (x : ℝ) ^ (85 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          nlinarith only [h2, Real.rpow_nonneg hx_pos.le (1 / 10 : ℝ)]
        linarith only [Nat.sub_one_lt_floor ((x : ℝ) ^ (185 / 1000 : ℝ)),
          Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10), hpow_le]
      exact_mod_cast this
    · have hpow_le : (x : ℝ) ^ (185 / 1000 : ℝ) + 2 ≤ (chen10_root x : ℝ) := by
        have hgap : 100 ≤ (x : ℝ) ^ (1 / 3 - 185 / 1000 : ℝ) :=
          (le_max_right _ _).trans (hx100.le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
        have hy_lo2 : 50 * (x : ℝ) ^ (185 / 1000 : ℝ) ≤ (chen10_root x : ℝ) := by
          have hr : (x : ℝ) ^ (1 / 3 : ℝ) = (x : ℝ) ^ (185 / 1000 : ℝ) * (x : ℝ) ^ (1 / 3 - 185 / 1000 : ℝ) := by
            rw [← Real.rpow_add hx_pos]; ring_nf
          nlinarith only [hr, hgap, hy_lo, Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 185 / 1000)]
        nlinarith only [hy_lo2, Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 185 / 1000)]
      have hfl : ((Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 : ℕ) : ℝ) ≤ (chen10_root x : ℝ) := by
        push_cast
        linarith [Nat.floor_le (by positivity : 0 ≤ (x : ℝ) ^ (185 / 1000 : ℝ))]
      exact_mod_cast hfl
    · have : (chen10_root x : ℝ) ≤ (x : ℝ) :=
        hy_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one _))
      exact_mod_cast this
    · have ha2_nn : 0 ≤ chen10_a2 := by
        unfold chen10_a2 chen10_a2_core
        have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 77 / 60)
        have h1 : (1 / 2 : ℝ) ≤ Real.log (37 / 20 : ℝ) := by
          have h := Real.sum_range_le_log_div (x := (17 / 57 : ℝ)) (by norm_num) (by norm_num) 2
          have hl : Real.log ((1 + (17 / 57 : ℝ)) / (1 - 17 / 57)) = Real.log (37 / 20) := by norm_num
          rw [hl] at h
          have hn : (1 / 4 : ℝ) ≤ ∑ i ∈ Finset.range 2, ((17 / 57 : ℝ)) ^ (2 * i + 1) / (2 * i + 1) := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
          linarith only [h, hn]
        have h3 : (1 : ℝ) ≤ Real.log (12000 / 3367 : ℝ) := by
          have h : Real.exp 1 ≤ 12000 / 3367 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (12000 / 3367 : ℝ) := Real.log_le_log (Real.exp_pos 1) h
        nlinarith only [l2, h1, h3, heg_pos]
      have hzd : 4 * (chen10_a2 + 1) / ε ≤ (chen10_z x : ℝ) - 1 := by
        have h1 : (⌈4 * (chen10_a2 + 1) / ε⌉₊ : ℝ) + 1 ≤ (chen10_z x : ℝ) := by
          exact_mod_cast (show ⌈4 * (chen10_a2 + 1) / ε⌉₊ + 1 ≤ chen10_z x by omega)
        linarith [Nat.le_ceil (4 * (chen10_a2 + 1) / ε)]
      have hz1_pos : (0 : ℝ) < (chen10_z x : ℝ) - 1 := by
        have h1 : (1 : ℝ) < (chen10_z x : ℝ) := by exact_mod_cast (by omega : 1 < chen10_z x)
        linarith only [h1]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hz1_pos (by norm_num)]
      have hzd' : 4 * (chen10_a2 + 1) ≤ ((chen10_z x : ℝ) - 1) * ε := (div_le_iff₀ hε).mp hzd
      nlinarith only [hzd']
    · have hzlog : 0 < Real.log (chen10_z x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < chen10_z x))
      have h1 : 3 * C_M + 2 ≤ Real.log (chen10_z x : ℝ) := (le_max_left _ _).trans hlogz1.le
      exact (div_le_one hzlog).mpr h1
    · have hdx : 1200 * Real.exp Real.eulerMascheroniConstant / δ ≤ Real.log (x : ℝ) :=
        (le_max_right _ _).trans hlogx1.le
      have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith only [hlogx_3000]
      have h1 : 60 / Real.log (x : ℝ) ≤ δ / (20 * Real.exp Real.eulerMascheroniConstant) := by
        rw [div_le_div_iff₀ hlogx_pos (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hdx
        nlinarith only [hdx]
      have h2 : 3 * (δ + 6 * Real.exp Real.eulerMascheroniConstant * (60 / Real.log (x : ℝ))) ≤ 4 * δ := by
        have h3 : 6 * Real.exp Real.eulerMascheroniConstant * (δ / (20 * Real.exp Real.eulerMascheroniConstant)) = 3 / 10 * δ := by
          field_simp [heg_pos.ne']; ring
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * Real.exp Real.eulerMascheroniConstant)
        linarith only [this, h3, hδ]
      have hzlog : 0 < Real.log (chen10_z x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < chen10_z x))
      have hclog : 0 < Real.log ((Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 : ℕ) : ℝ) := Real.log_pos (by
        have hpow1 : (1 : ℝ) ≤ (x : ℝ) ^ (185 / 1000 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
        have hfloor1 : 0 < Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) := Nat.floor_pos.mpr hpow1
        have h2' : (2 : ℝ) ≤ (Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) : ℝ) := by exact_mod_cast hfloor1
          linarith only [this]
        have heqc : ((Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 : ℕ) : ℝ) =
            (Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) : ℝ) + 1 := by push_cast; rfl
        linarith only [h2', heqc])
      have hz_d : (2 * Real.exp Real.eulerMascheroniConstant) * ((3 * C_M + 2) * (1 + 30) / Real.log (chen10_z x : ℝ)) ≤ ε / 5 := by
        rw [mul_div_assoc', div_le_div_iff₀ hzlog (by norm_num)]
        have hlt : 1000 * (3 * C_M + 2) * 35 * Real.exp Real.eulerMascheroniConstant / ε ≤ Real.log (chen10_z x : ℝ) :=
          (le_max_right _ _).trans hlogz1.le
        rw [div_le_iff₀ hε] at hlt
        nlinarith only [hlt, heg_pos, hCM_pos]
      have hcut_d : (2 * Real.exp Real.eulerMascheroniConstant) * ((3 * C_M + 2) * (1 + 5) /
            Real.log ((Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 : ℕ) : ℝ)) ≤ ε / 5 := by
        rw [mul_div_assoc', div_le_div_iff₀ hclog (by norm_num)]
        have hlt : 1000 * (3 * C_M + 2) * 10 * Real.exp Real.eulerMascheroniConstant / ε <
            Real.log ((Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ)) + 1 : ℕ) : ℝ) := hlogcut1
        rw [div_lt_iff₀ hε] at hlt
        nlinarith only [hlt, heg_pos, hCM_pos]
      have h4d : 4 * δ ≤ ε / 10 := by
        have hδ_le : δ ≤ ε / 100 := min_le_left _ _
        linarith only [hδ_le, hε]
      rw [mul_add]
      linarith only [h2, hz_d, hcut_d, h4d]
  filter_upwards [hlarge] with x hx_all
  obtain ⟨hx1e6, hps, hlog60, hz2, hz3, hz_cut, hcut_y, hy_x, h_invz, hlogz_cm, h_errs⟩ := hx_all
  intro P₁ z y D_ros hP1
  set S := totientSieve P₁ z hP1
  set V := sieveProductPrimeFactors S
  have hV_pos : 0 ≤ V := (sieveProductPrimeFactors_totient_pos hP1).le
  let f_up : ℝ → ℝ := fun s => (if s ≤ 3 then (1 : ℝ) else 1 + (s - 3) ^ 2 / 4) / s
  have hf_up_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ f_up s := fun s hs => by
    dsimp [f_up]; split_ifs <;> positivity
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  let err_lin : ℝ := δ + 6 * Real.exp Real.eulerMascheroniConstant * (60 / Real.log (x : ℝ))
  have herr_lin_nn : 0 ≤ err_lin := by positivity
  have hpt : ∀ p ∈ (Finset.Icc z y).filter Nat.Prime,
      (1 / ((p : ℝ) - 1)) * S.mainSum (LinearSieve.upperRosserWeight (prodPrimesIco P₁ z) (D_ros / p)) ≤
        (1 + 1 / ((z : ℝ) - 1)) * (1 / (p : ℝ)) *
          (2 * Real.exp Real.eulerMascheroniConstant *
              f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) + err_lin) * V := by
    intro p hp
    have hp_Icc := (Finset.mem_filter.mp hp).1
    obtain ⟨hpz, hpy⟩ := Finset.mem_Icc.mp hp_Icc
    obtain ⟨hpD0, hpD2, hsp_lo, hsp_hi⟩ := hps p hp_Icc
    let s_p : ℝ := Real.log ((D_ros / p : ℕ) : ℝ) / Real.log (z : ℝ)
    have hD_ceil : ⌈((D_ros / p : ℕ) : ℝ) ^ (1 / s_p)⌉₊ = z := by
      have hz1 : 1 < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
      have hlogz : Real.log (z : ℝ) ≠ 0 := (Real.log_pos hz1).ne'
      have hDp_pos : 0 < ((D_ros / p : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hpD2)
      have hrp : ((D_ros / p : ℕ) : ℝ) ^ (1 / s_p) = (z : ℝ) := by
        rw [Real.rpow_def_of_pos hDp_pos]
        have hlogDp_ne : Real.log ((D_ros / p : ℕ) : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hpD2))).ne'
        have heq : Real.log ((D_ros / p : ℕ) : ℝ) * (1 / s_p) = Real.log (z : ℝ) := by
          dsimp [s_p]; field_simp [hlogz, hlogDp_ne]
        rw [heq, Real.exp_log (by exact_mod_cast (by omega : 0 < z))]
      rw [hrp, Nat.ceil_natCast]
    have hcut : ∀ q ∈ S.prodPrimes.primeFactors, q < ⌈((D_ros / p : ℕ) : ℝ) ^ (1 / s_p)⌉₊ := fun q hq => by
      rw [hD_ceil]; exact (mem_primeFactors_prodPrimesIco hq).2.2
    have hupper := hD₀ (D_ros / p) hpD0 S (hlocal_all P₁ z hP1) s_p hsp_lo hsp_hi
      (by rw [hD_ceil]; exact hz2) hcut
    have hVeq : suzukiVProduct S (⌈((D_ros / p : ℕ) : ℝ) ^ (1 / s_p)⌉₊ : ℝ) = V := by
      rw [hD_ceil]
      exact suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S fun q hq => by
        exact_mod_cast (mem_primeFactors_prodPrimesIco hq).2.2
    rw [hVeq] at hupper
    let u_p : ℝ := Real.log (p : ℝ) / Real.log (x : ℝ)
    let s_id : ℝ := 485 / 100 - 10 * u_p
    have hu_bnd : 1 / 10 ≤ u_p ∧ u_p ≤ 1 / 3 := by
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hz_lo : (x : ℝ) ^ (1 / 10 : ℝ) ≤ (p : ℝ) := by
        dsimp [z, chen10_z] at hpz ⊢
        exact (Nat.le_ceil _).trans (by exact_mod_cast hpz)
      have hy_hi : (p : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
        dsimp [y, chen10_root] at hpy ⊢
        exact (by exact_mod_cast hpy : (p : ℝ) ≤ (chen10_root x : ℝ)).trans (Nat.floor_le (by positivity))
      constructor
      · rw [le_div_iff₀ hlogx_pos]
        have h := Real.log_le_log (by positivity) hz_lo
        rwa [Real.log_rpow hx_pos] at h
      · rw [div_le_iff₀ hlogx_pos]
        have h := Real.log_le_log hp_pos_r hy_hi
        rwa [Real.log_rpow hx_pos] at h
    have hs_id_bnd : 3 / 2 ≤ s_id ∧ s_id ≤ 4 := by dsimp [s_id]; constructor <;> linarith
    have hs_gap : |s_p - s_id| ≤ 60 / Real.log (x : ℝ) := by
      have hp_pos_nat : 0 < p := lt_of_lt_of_le (by omega) hpz
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos_nat
      have hz_lo : (x : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) := by dsimp [z, chen10_z]; exact Nat.le_ceil _
      have hz_hi : (z : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 10 : ℝ) := by
        dsimp [z, chen10_z]
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (x : ℝ) ^ (1 / 10 : ℝ)),
          Real.one_le_rpow (by linarith only [hx1e6] : (1 : ℝ) ≤ x) (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      have hD_lo : (1 / 2 : ℝ) * (x : ℝ) ^ (485 / 1000 : ℝ) ≤ (D_ros : ℝ) := by
        dsimp [D_ros, chen10_D]
        have : (2 : ℝ) ≤ (x : ℝ) ^ (485 / 1000 : ℝ) := by
          have hx1 : (1 : ℝ) ≤ x := by linarith
          have hx10 : (10 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
            have hx4 : (10 : ℝ) ^ (4 : ℕ) ≤ (x : ℝ) := by linarith only [hx1e6]
            calc (10 : ℝ) = ((10 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
                  norm_num
              _ ≤ (x : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hx4 (by norm_num)
          exact (by norm_num : (2 : ℝ) ≤ 10).trans (hx10.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
        linarith [Nat.sub_one_lt_floor ((x : ℝ) ^ (485 / 1000 : ℝ))]
      have hD_hi : (D_ros : ℝ) ≤ (x : ℝ) ^ (485 / 1000 : ℝ) := by dsimp [D_ros, chen10_D]; exact Nat.floor_le (by positivity)
      have hDp_lo' : (1 / 4 : ℝ) * ((x : ℝ) ^ (485 / 1000 : ℝ) / p) ≤ ((D_ros / p : ℕ) : ℝ) := by
        have hlt_mul := Nat.lt_div_mul_add hp_pos_nat (a := D_ros)
        have h1 : (D_ros : ℝ) / p - 1 < ((D_ros / p : ℕ) : ℝ) := by
          have h1' : (D_ros : ℝ) < ((D_ros / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast hlt_mul
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos_r]
          linarith only [h1']
        have hDp_half : (1 / 2 : ℝ) * ((x : ℝ) ^ (485 / 1000 : ℝ) / p) ≤ (D_ros : ℝ) / p := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right hD_lo hp_pos_r.le
        have hp_le_y : (p : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
          (by exact_mod_cast hpy : (p : ℝ) ≤ chen10_root x).trans (Nat.floor_le (by positivity))
        have hx_gap : 4 ≤ (x : ℝ) ^ (485 / 1000 : ℝ) / (p : ℝ) := by
          have : (x : ℝ) ^ (485 / 1000 : ℝ) / (p : ℝ) ≥ (x : ℝ) ^ (91 / 600 : ℝ) := by
            rw [ge_iff_le, le_div_iff₀ hp_pos_r]
            have hexp : (485 / 1000 : ℝ) = 91 / 600 + 1 / 3 := by norm_num
            rw [hexp, Real.rpow_add hx_pos]; gcongr
          have h4pow : (4 : ℝ) ≤ (x : ℝ) ^ (91 / 600 : ℝ) := by
            have hx1e6_r : (1000000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1e6
            have hx7 : (4 : ℝ) ^ (7 : ℕ) ≤ (x : ℝ) := by
              rw [show (4 : ℝ) ^ (7 : ℕ) = (16384 : ℝ) by norm_num]
              linarith only [hx1e6_r]
            calc (4 : ℝ) = ((4 : ℝ) ^ (7 : ℕ)) ^ (1 / 7 : ℝ) := by
                  rw [← Real.rpow_natCast (4 : ℝ) 7, ← Real.rpow_mul (by norm_num)]
                  norm_num
              _ ≤ (x : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_le_rpow (by positivity) hx7 (by norm_num)
              _ ≤ (x : ℝ) ^ (91 / 600 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith only [this, h4pow]
        linarith only [h1, hDp_half, hx_gap]
      have hDp_hi' : ((D_ros / p : ℕ) : ℝ) ≤ (x : ℝ) ^ (485 / 1000 : ℝ) / p := by
        exact (Nat.cast_div_le).trans (div_le_div_of_nonneg_right hD_hi hp_pos_r.le)
      have hlogDp_gap : |Real.log ((D_ros / p : ℕ) : ℝ) - (485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ))| ≤ Real.log 4 := by
        have hlo : 485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ) - Real.log 4 ≤ Real.log ((D_ros / p : ℕ) : ℝ) := by
          have h := Real.log_le_log (by positivity) hDp_lo'
          rw [Real.log_mul (by norm_num) (div_ne_zero (Real.rpow_pos_of_pos hx_pos _).ne' hp_pos_r.ne'),
            Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' hp_pos_r.ne',
            Real.log_rpow hx_pos, show Real.log (1 / 4 : ℝ) = -Real.log 4 by rw [one_div, Real.log_inv]] at h
          linarith
        have hhi : Real.log ((D_ros / p : ℕ) : ℝ) ≤ 485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ) := by
          have hDp_pos2 : 0 < ((D_ros / p : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hpD2)
          have h := Real.log_le_log hDp_pos2 hDp_hi'
          rwa [Real.log_div (Real.rpow_pos_of_pos hx_pos _).ne' hp_pos_r.ne', Real.log_rpow hx_pos] at h
        rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
      have hlogz_gap : 0 ≤ Real.log (z : ℝ) - 1 / 10 * Real.log (x : ℝ) ∧
          Real.log (z : ℝ) - 1 / 10 * Real.log (x : ℝ) ≤ Real.log 2 := by
        have h1 := Real.log_le_log (by positivity) hz_lo
        have h2 := Real.log_le_log (by positivity) hz_hi
        rw [Real.log_rpow hx_pos] at h1
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx_pos, add_comm] at h2
        constructor <;> linarith
      have hlogz_lo : 1 / 10 * Real.log (x : ℝ) ≤ Real.log (z : ℝ) := by linarith
      have hlogx_pos' : 0 < 1 / 10 * Real.log (x : ℝ) := by positivity
      have hlogz_pos : 0 < Real.log (z : ℝ) := lt_of_lt_of_le hlogx_pos' hlogz_lo
      have hid_diff : s_p - s_id =
          ((Real.log ((D_ros / p : ℕ) : ℝ) - (485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ))) * (1 / 10 * Real.log (x : ℝ)) -
            (485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ)) * (Real.log (z : ℝ) - 1 / 10 * Real.log (x : ℝ))) /
            (Real.log (z : ℝ) * (1 / 10 * Real.log (x : ℝ))) := by
        dsimp [s_p, s_id, u_p]
        field_simp [hlogz_pos.ne', hlogx_pos.ne']
        ring
      have hlog2_lt1 : Real.log 2 < 1 := by rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
      have hlog4_lt2 : Real.log 4 < 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
      have hnum_bnd : |(Real.log ((D_ros / p : ℕ) : ℝ) - (485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ))) * (1 / 10 * Real.log (x : ℝ)) -
            (485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ)) * (Real.log (z : ℝ) - 1 / 10 * Real.log (x : ℝ))| ≤
          6 * (1 / 10 * Real.log (x : ℝ)) := by
        have hlin : |485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ)| ≤ 4 * (1 / 10 * Real.log (x : ℝ)) := by
          have : 485 / 1000 - u_p ≤ 4 / 10 := by linarith [hu_bnd.1]
          have : 0 ≤ 485 / 1000 - u_p := by linarith [hu_bnd.2]
          have h1 : 485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ) = (485 / 1000 - u_p) * Real.log (x : ℝ) := by
            dsimp [u_p]; field_simp [hlogx_pos.ne']
          rw [h1, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hlogx_pos]
          nlinarith
        calc |_ - _| ≤ |Real.log ((D_ros / p : ℕ) : ℝ) - (485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ))| * |1 / 10 * Real.log (x : ℝ)| +
                |485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ)| * |Real.log (z : ℝ) - 1 / 10 * Real.log (x : ℝ)| := by
              simpa only [← abs_mul, sub_zero, zero_sub, abs_neg] using abs_sub_le
                ((Real.log ((D_ros / p : ℕ) : ℝ) - (485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ))) * (1 / 10 * Real.log (x : ℝ)))
                0
                ((485 / 1000 * Real.log (x : ℝ) - Real.log (p : ℝ)) * (Real.log (z : ℝ) - 1 / 10 * Real.log (x : ℝ)))
          _ ≤ Real.log 4 * (1 / 10 * Real.log (x : ℝ)) + (4 * (1 / 10 * Real.log (x : ℝ))) * Real.log 2 := by
              rw [abs_of_pos hlogx_pos', abs_of_nonneg hlogz_gap.1]
              exact add_le_add (mul_le_mul_of_nonneg_right hlogDp_gap hlogx_pos'.le)
                (mul_le_mul hlin hlogz_gap.2 hlogz_gap.1 (by positivity))
          _ ≤ 2 * (1 / 10 * Real.log (x : ℝ)) + 4 * (1 / 10 * Real.log (x : ℝ)) := by nlinarith [hlog2_lt1, hlog4_lt2]
          _ = 6 * (1 / 10 * Real.log (x : ℝ)) := by ring
      rw [hid_diff, abs_div, abs_of_pos (mul_pos hlogz_pos hlogx_pos')]
      calc _ ≤ (6 * (1 / 10 * Real.log (x : ℝ))) / (Real.log (z : ℝ) * (1 / 10 * Real.log (x : ℝ))) :=
            div_le_div_of_nonneg_right hnum_bnd (mul_pos hlogz_pos hlogx_pos').le
        _ = 6 / Real.log (z : ℝ) := by field_simp [hlogx_pos'.ne', hlogz_pos.ne']
        _ ≤ 6 / (1 / 10 * Real.log (x : ℝ)) := div_le_div_of_nonneg_left (by norm_num) hlogx_pos' hlogz_lo
        _ = 60 / Real.log (x : ℝ) := by ring
    have hflip : f_up s_p ≤ f_up s_id + 3 * (60 / Real.log (x : ℝ)) := by
      have h := f_up_lipschitz hsp_lo hsp_hi hs_id_bnd.1 hs_id_bnd.2
      have h1 : f_up s_p - f_up s_id ≤ |f_up s_p - f_up s_id| := le_abs_self _
      have h2 : |f_up s_p - f_up s_id| ≤ 3 * (60 / Real.log (x : ℝ)) :=
        h.trans (mul_le_mul_of_nonneg_left hs_gap (by norm_num))
      linarith only [h1, h2]
    have hcoeff_le : (2 * Real.exp Real.eulerMascheroniConstant * f_up s_p + δ) * V ≤
        (2 * Real.exp Real.eulerMascheroniConstant * f_up s_id + err_lin) * V := by
      refine mul_le_mul_of_nonneg_right ?_ hV_pos
      dsimp [err_lin]
      nlinarith only [heg_pos, hflip]
    have hp_inv : 1 / ((p : ℝ) - 1) ≤ (1 + 1 / ((z : ℝ) - 1)) * (1 / (p : ℝ)) := by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      have hz1 : (1 : ℝ) < z := by exact_mod_cast (by omega : 1 < z)
      have hpz' : (z : ℝ) ≤ p := by exact_mod_cast hpz
      have h1 : (1 + 1 / ((z : ℝ) - 1)) * (1 / (p : ℝ)) - 1 / ((p : ℝ) - 1) =
          ((p : ℝ) - z) / (((z : ℝ) - 1) * (p : ℝ) * ((p : ℝ) - 1)) := by
        field_simp [(by linarith only [hz1] : (z : ℝ) - 1 ≠ 0), (by linarith only [hp1] : (p : ℝ) ≠ 0),
          (by linarith only [hp1] : (p : ℝ) - 1 ≠ 0)]
        ring
      have hdiff_nn : 0 ≤ ((p : ℝ) - z) / (((z : ℝ) - 1) * (p : ℝ) * ((p : ℝ) - 1)) :=
        div_nonneg (by linarith only [hpz'])
          (mul_nonneg (mul_nonneg (by linarith only [hz1]) (by linarith only [hp1])) (by linarith only [hp1]))
      linarith only [h1, hdiff_nn]
    have hmain_pos : 0 ≤ (2 * Real.exp Real.eulerMascheroniConstant * f_up s_id + err_lin) * V :=
      mul_nonneg (add_nonneg (mul_nonneg (by positivity) (hf_up_nn s_id (by linarith only [hs_id_bnd.1]))) herr_lin_nn) hV_pos
    have hupper' : S.mainSum (LinearSieve.upperRosserWeight (prodPrimesIco P₁ z) (D_ros / p)) ≤
        (2 * Real.exp Real.eulerMascheroniConstant * f_up s_p + δ) * V := by
      refine hupper.trans_eq ?_
      dsimp [f_up]; ring
    have hp_sub_pos : 0 < (p : ℝ) - 1 := by
      have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < z) hpz)
      linarith only [this]
    calc (1 / ((p : ℝ) - 1)) * S.mainSum (LinearSieve.upperRosserWeight (prodPrimesIco P₁ z) (D_ros / p))
        ≤ (1 / ((p : ℝ) - 1)) * ((2 * Real.exp Real.eulerMascheroniConstant * f_up s_p + δ) * V) :=
          mul_le_mul_of_nonneg_left hupper' (one_div_nonneg.mpr hp_sub_pos.le)
      _ ≤ (1 / ((p : ℝ) - 1)) * ((2 * Real.exp Real.eulerMascheroniConstant * f_up s_id + err_lin) * V) :=
          mul_le_mul_of_nonneg_left hcoeff_le (one_div_nonneg.mpr hp_sub_pos.le)
      _ ≤ ((1 + 1 / ((z : ℝ) - 1)) * (1 / (p : ℝ))) *
            ((2 * Real.exp Real.eulerMascheroniConstant * f_up s_id + err_lin) * V) :=
          mul_le_mul_of_nonneg_right hp_inv hmain_pos
      _ = _ := by ring
  have hsum1 :
      ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
          (1 / ((p : ℝ) - 1)) * S.mainSum (LinearSieve.upperRosserWeight (prodPrimesIco P₁ z) (D_ros / p)) ≤
        (1 + 1 / ((z : ℝ) - 1)) *
          (∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
            (1 / (p : ℝ)) * (2 * Real.exp Real.eulerMascheroniConstant *
              f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) + err_lin)) * V := by
    calc ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
            (1 / ((p : ℝ) - 1)) * S.mainSum (LinearSieve.upperRosserWeight (prodPrimesIco P₁ z) (D_ros / p))
        ≤ ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
            (1 + 1 / ((z : ℝ) - 1)) * (1 / (p : ℝ)) *
              (2 * Real.exp Real.eulerMascheroniConstant *
                  f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) + err_lin) * V :=
          Finset.sum_le_sum hpt
      _ = (1 + 1 / ((z : ℝ) - 1)) *
            (∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
              (1 / (p : ℝ)) * (2 * Real.exp Real.eulerMascheroniConstant *
                f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) + err_lin)) * V := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
  let p_cut : ℕ := Nat.floor ((x : ℝ) ^ (185 / 1000 : ℝ))
  have hsub_split : (Finset.Icc z y).filter Nat.Prime ⊆
      (Finset.Icc z p_cut).filter Nat.Prime ∪ (Finset.Icc (p_cut + 1) y).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    have hp' := Finset.mem_filter.mp hp
    have hI := Finset.mem_Icc.mp hp'.1
    by_cases hpc : p ≤ p_cut
    · exact Or.inl ⟨⟨hI.1, hpc⟩, hp'.2⟩
    · exact Or.inr ⟨⟨by omega, hI.2⟩, hp'.2⟩
  have hpiece1 :
      ∑ p ∈ (Finset.Icc z p_cut).filter Nat.Prime,
          (1 / (p : ℝ)) * f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) ≤
        ((2969 / 7760 : ℝ) * Real.log (37 / 20) + (650 / 970 : ℝ) * Real.log (77 / 60) -
            (5 / 2 : ℝ) * (37 / 200 - 1 / 10)) +
          ((3 * C_M + 2) * (1 + 30)) / Real.log (z : ℝ) := by
    let φ₁ : ℝ → ℝ := fun u => (1 + (485 / 100 - 10 * u - 3) ^ 2 / 4) / (485 / 100 - 10 * u)
    let Φ₁ : ℝ → ℝ := fun u =>
      (2969 / 7760 : ℝ) * Real.log u - (650 / 970 : ℝ) * Real.log (485 / 1000 - u) - (5 / 2 : ℝ) * u
    have hu_lo : 1 / 10 ≤ Real.log (z : ℝ) / Real.log (x : ℝ) := by
      rw [le_div_iff₀ hlogx_pos]
      have h := Real.log_le_log (by positivity) (by dsimp [z, chen10_z]; exact Nat.le_ceil _ : (x : ℝ) ^ (1 / 10 : ℝ) ≤ z)
      rwa [Real.log_rpow hx_pos] at h
    have hu_hi : Real.log (p_cut : ℝ) / Real.log (x : ℝ) ≤ 185 / 1000 := by
      rw [div_le_iff₀ hlogx_pos]
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < p_cut))
        (Nat.floor_le (by positivity) : (p_cut : ℝ) ≤ (x : ℝ) ^ (185 / 1000 : ℝ))
      rwa [Real.log_rpow hx_pos] at h
    have hsum_eq : ∑ p ∈ (Finset.Icc z p_cut).filter Nat.Prime,
          (1 / (p : ℝ)) * f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) =
        ∑ p ∈ (Finset.Icc z p_cut).filter Nat.Prime, φ₁ (Real.log (p : ℝ) / Real.log (x : ℝ)) / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hup : Real.log (p : ℝ) / Real.log (x : ℝ) ≤ 185 / 1000 :=
        (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hp'.2)) hlogx_pos.le).trans hu_hi
      have hge3 : ¬ (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ)) ≤ 3) ∨
          (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ)) = 3) := by
        by_cases h3 : 485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ)) ≤ 3
        · exact Or.inr (le_antisymm h3 (by linarith))
        · exact Or.inl h3
      have hnum_eq : (if 485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ)) ≤ 3 then (1 : ℝ)
          else 1 + (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ)) - 3) ^ 2 / 4) =
          1 + (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ)) - 3) ^ 2 / 4 := by
        rcases hge3 with hn3 | h3
        · exact ite_eq_right hn3
        · rw [h3, ite_eq_left le_rfl]; norm_num
      dsimp [f_up, φ₁]
      rw [hnum_eq]; ring
    have hΦ_mono : ∀ u ∈ Set.Icc (1 / 10 : ℝ) (185 / 1000 : ℝ), HasDerivAt Φ₁ (φ₁ u / u) u := by
      intro u hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hsub0 : 485 / 1000 - u ≠ 0 := by linarith [hu.2]
      have hfrac : 485 - u * 1000 ≠ 0 := by linarith only [hu.2]
      have hd1 := (Real.hasDerivAt_log hu0).const_mul (2969 / 7760 : ℝ)
      have hd_sub : HasDerivAt (fun t : ℝ => 485 / 1000 - t) (-1) u :=
        ((hasDerivAt_const u (485 / 1000 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      have hd2 := ((Real.hasDerivAt_log hsub0).comp u hd_sub).const_mul (650 / 970 : ℝ)
      have hd3 := (hasDerivAt_id u).const_mul (5 / 2 : ℝ)
      refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
      dsimp [φ₁]
      rw [show (485 / 100 - 10 * u : ℝ) = (485 - u * 1000) / 100 by ring,
        show (485 / 1000 - u : ℝ) = (485 - u * 1000) / 1000 by ring]
      field_simp [hu0, hfrac]; ring
    have hpc_x : p_cut ≤ x := by omega
    have hbm := mertens_weighted_sum_le_integral z p_cut x hz3 hz_cut (by exact_mod_cast (by omega : 2 ≤ x)) hpc_x
      φ₁ Φ₁ 30 1 (by norm_num) (by norm_num)
      (fun u hu => by
        have h1 : 1 / 10 ≤ u := hu_lo.trans hu.1
        have h2 : u ≤ 185 / 1000 := hu.2.trans hu_hi
        have hden : 3 ≤ 485 / 100 - 10 * u := by linarith
        have hnum : 1 + (485 / 100 - 10 * u - 3) ^ 2 / 4 ≤ 3 := by nlinarith
        dsimp [φ₁]
        exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩)
      (fun u₁ hu₁ u₂ hu₂ => by
        have hu1a : 1 / 10 ≤ u₁ := hu_lo.trans hu₁.1
        have hu1b : u₁ ≤ 185 / 1000 := hu₁.2.trans hu_hi
        have hu2a : 1 / 10 ≤ u₂ := hu_lo.trans hu₂.1
        have hu2b : u₂ ≤ 185 / 1000 := hu₂.2.trans hu_hi
        have hs1 : 3 ≤ 485 / 100 - 10 * u₁ ∧ 485 / 100 - 10 * u₁ ≤ 4 := ⟨by linarith, by linarith⟩
        have hs2 : 3 ≤ 485 / 100 - 10 * u₂ ∧ 485 / 100 - 10 * u₂ ≤ 4 := ⟨by linarith, by linarith⟩
        have hfl := f_up_lipschitz (by linarith [hs1.1]) hs1.2 (by linarith [hs2.1]) hs2.2
        have h1eq : φ₁ u₁ = f_up (485 / 100 - 10 * u₁) := by
          dsimp [φ₁, f_up]
          have hs3 : (if 485 / 100 - 10 * u₁ ≤ 3 then (1 : ℝ) else 1 + (485 / 100 - 10 * u₁ - 3) ^ 2 / 4) =
              1 + (485 / 100 - 10 * u₁ - 3) ^ 2 / 4 := by
            by_cases h3 : 485 / 100 - 10 * u₁ = 3
            · rw [h3, ite_eq_left le_rfl]; norm_num
            · exact ite_eq_right (fun h => h3 (le_antisymm h hs1.1))
          rw [hs3]
        have h2eq : φ₁ u₂ = f_up (485 / 100 - 10 * u₂) := by
          dsimp [φ₁, f_up]
          have hs3 : (if 485 / 100 - 10 * u₂ ≤ 3 then (1 : ℝ) else 1 + (485 / 100 - 10 * u₂ - 3) ^ 2 / 4) =
              1 + (485 / 100 - 10 * u₂ - 3) ^ 2 / 4 := by
            by_cases h3 : 485 / 100 - 10 * u₂ = 3
            · rw [h3, ite_eq_left le_rfl]; norm_num
            · exact ite_eq_right (fun h => h3 (le_antisymm h hs2.1))
          rw [hs3]
        rw [h1eq, h2eq]
        calc |f_up (485 / 100 - 10 * u₁) - f_up (485 / 100 - 10 * u₂)|
            ≤ 3 * |(485 / 100 - 10 * u₁) - (485 / 100 - 10 * u₂)| := hfl
          _ = 30 * |u₁ - u₂| := by
              rw [show (485 / 100 - 10 * u₁) - (485 / 100 - 10 * u₂) = (-10) * (u₁ - u₂) by ring,
                abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
              ring)
      (fun u hu => hΦ_mono u ⟨hu_lo.trans hu.1, hu.2.trans hu_hi⟩) C_M hCM_pos hCM
    have hΦ_inc := monotone_of_hasDerivAt_nonneg hΦ_mono fun u hu => by
      have hu_pos : 0 < u := by linarith [hu.1]
      have hden : 0 < 485 / 100 - 10 * u := by linarith [hu.2]
      dsimp [φ₁]; positivity
    have hlo_mem : Real.log (z : ℝ) / Real.log (x : ℝ) ≤ Real.log (p_cut : ℝ) / Real.log (x : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast hz_cut)) hlogx_pos.le
    have hΦ_bnd : Φ₁ (Real.log (p_cut : ℝ) / Real.log (x : ℝ)) - Φ₁ (Real.log (z : ℝ) / Real.log (x : ℝ)) ≤
        Φ₁ (185 / 1000 : ℝ) - Φ₁ (1 / 10 : ℝ) := by
      have ha := hΦ_inc le_rfl hu_lo (hlo_mem.trans hu_hi)
      have hb := hΦ_inc (hu_lo.trans hlo_mem) hu_hi le_rfl
      linarith
    have hΦ_eval : Φ₁ (185 / 1000 : ℝ) - Φ₁ (1 / 10 : ℝ) =
        (2969 / 7760 : ℝ) * Real.log (37 / 20) + (650 / 970 : ℝ) * Real.log (77 / 60) -
          (5 / 2 : ℝ) * (37 / 200 - 1 / 10) := by
      dsimp [Φ₁]
      rw [show (485 / 1000 - 185 / 1000 : ℝ) = 3 / 10 by norm_num,
        show (485 / 1000 - 1 / 10 : ℝ) = 385 / 1000 by norm_num]
      rw [show (2969 / 7760 : ℝ) * Real.log (185 / 1000) - (650 / 970 : ℝ) * Real.log (3 / 10) - (5 / 2 : ℝ) * (185 / 1000) -
          ((2969 / 7760 : ℝ) * Real.log (1 / 10) - (650 / 970 : ℝ) * Real.log (385 / 1000) - (5 / 2 : ℝ) * (1 / 10)) =
          (2969 / 7760 : ℝ) * (Real.log (185 / 1000) - Real.log (1 / 10)) +
            (650 / 970 : ℝ) * (Real.log (385 / 1000) - Real.log (3 / 10)) -
            (5 / 2 : ℝ) * (37 / 200 - 1 / 10) by ring]
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hsum_eq]
    linarith only [hbm, hΦ_bnd, hΦ_eval]
  have hpiece2 :
      ∑ p ∈ (Finset.Icc (p_cut + 1) y).filter Nat.Prime,
          (1 / (p : ℝ)) * f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) ≤
        (20 / 97 : ℝ) * Real.log (12000 / 3367) +
          ((3 * C_M + 2) * (1 + 5)) / Real.log ((p_cut + 1 : ℕ) : ℝ) := by
    let φ₂ : ℝ → ℝ := fun u => 1 / (485 / 100 - 10 * u)
    let Φ₂ : ℝ → ℝ := fun u => (20 / 97 : ℝ) * (Real.log u - Real.log (485 / 1000 - u))
    have hpcut_pos : 0 < (p_cut + 1 : ℕ) := Nat.succ_pos _
    have hu_lo : 185 / 1000 ≤ Real.log ((p_cut + 1 : ℕ) : ℝ) / Real.log (x : ℝ) := by
      rw [le_div_iff₀ hlogx_pos]
      have hgt : (x : ℝ) ^ (185 / 1000 : ℝ) ≤ ((p_cut + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.lt_floor_add_one _).le
      have h := Real.log_le_log (by positivity) hgt
      rwa [Real.log_rpow hx_pos] at h
    have hu_hi : Real.log (y : ℝ) / Real.log (x : ℝ) ≤ 1 / 3 := by
      rw [div_le_iff₀ hlogx_pos]
      have hy_le : (y : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by dsimp [y, chen10_root]; exact Nat.floor_le (by positivity)
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le
      rwa [Real.log_rpow hx_pos] at h
    have hsum_eq : ∑ p ∈ (Finset.Icc (p_cut + 1) y).filter Nat.Prime,
          (1 / (p : ℝ)) * f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) =
        ∑ p ∈ (Finset.Icc (p_cut + 1) y).filter Nat.Prime, φ₂ (Real.log (p : ℝ) / Real.log (x : ℝ)) / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hup : 185 / 1000 ≤ Real.log (p : ℝ) / Real.log (x : ℝ) :=
        hu_lo.trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hp'.1)) hlogx_pos.le)
      dsimp [f_up, φ₂]
      rw [ite_eq_left (by linarith)]
      ring
    have hΦ_mono : ∀ u ∈ Set.Icc (185 / 1000 : ℝ) (1 / 3 : ℝ), HasDerivAt Φ₂ (φ₂ u / u) u := by
      intro u hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hsub0 : 485 / 1000 - u ≠ 0 := by linarith [hu.2]
      have hfrac : 485 - u * 1000 ≠ 0 := by linarith only [hu.2]
      have hd_sub : HasDerivAt (fun t : ℝ => 485 / 1000 - t) (-1) u :=
        ((hasDerivAt_const u (485 / 1000 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      have hd := ((Real.hasDerivAt_log hu0).sub ((Real.hasDerivAt_log hsub0).comp u hd_sub)).const_mul (20 / 97 : ℝ)
      refine hd.congr_deriv ?_
      dsimp [φ₂]
      rw [show (485 / 100 - 10 * u : ℝ) = (485 - u * 1000) / 100 by ring,
        show (485 / 1000 - u : ℝ) = (485 - u * 1000) / 1000 by ring]
      field_simp [hu0, hfrac]; ring
    have hpcut3 : 3 ≤ p_cut + 1 := by omega
    have hbm := mertens_weighted_sum_le_integral (p_cut + 1) y x hpcut3 hcut_y (by linarith) hy_x
      φ₂ Φ₂ 5 1 (by norm_num) (by norm_num)
      (fun u hu => by
        have h1 : 185 / 1000 ≤ u := hu_lo.trans hu.1
        have h2 : u ≤ 1 / 3 := hu.2.trans hu_hi
        have hden : 3 / 2 ≤ 485 / 100 - 10 * u := by linarith
        dsimp [φ₂]
        exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩)
      (fun u₁ hu₁ u₂ hu₂ => by
        have h1a : 3 / 2 ≤ 485 / 100 - 10 * u₁ := by linarith [hu_lo.trans hu₁.1, hu₁.2.trans hu_hi]
        have h2a : 3 / 2 ≤ 485 / 100 - 10 * u₂ := by linarith [hu_lo.trans hu₂.1, hu₂.2.trans hu_hi]
        have h1ne : 485 / 100 - 10 * u₁ ≠ 0 := by linarith only [h1a]
        have h2ne : 485 / 100 - 10 * u₂ ≠ 0 := by linarith only [h2a]
        dsimp [φ₂]
        have heq : 1 / (485 / 100 - 10 * u₁) - 1 / (485 / 100 - 10 * u₂) =
            10 * (u₁ - u₂) / ((485 / 100 - 10 * u₁) * (485 / 100 - 10 * u₂)) := by
          rw [div_sub_div _ _ h1ne h2ne]; ring
        have hp12 : 0 < (485 / 100 - 10 * u₁) * (485 / 100 - 10 * u₂) :=
          mul_pos (by linarith only [h1a]) (by linarith only [h2a])
        rw [heq, abs_div, abs_of_pos hp12, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
        have hden : (9 / 4 : ℝ) ≤ (485 / 100 - 10 * u₁) * (485 / 100 - 10 * u₂) := by nlinarith only [h1a, h2a]
        calc 10 * |u₁ - u₂| / ((485 / 100 - 10 * u₁) * (485 / 100 - 10 * u₂))
            ≤ 10 * |u₁ - u₂| / (9 / 4 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
          _ ≤ 5 * |u₁ - u₂| := by nlinarith [abs_nonneg (u₁ - u₂)])
      (fun u hu => hΦ_mono u ⟨hu_lo.trans hu.1, hu.2.trans hu_hi⟩) C_M hCM_pos hCM
    have hΦ_inc := monotone_of_hasDerivAt_nonneg hΦ_mono fun u hu => by
      have hu_pos : 0 < u := by linarith [hu.1]
      have hden : 0 < 485 / 100 - 10 * u := by linarith [hu.2]
      dsimp [φ₂]; positivity
    have hlo_mem : Real.log ((p_cut + 1 : ℕ) : ℝ) / Real.log (x : ℝ) ≤ Real.log (y : ℝ) / Real.log (x : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hcut_y)) hlogx_pos.le
    have hΦ_bnd : Φ₂ (Real.log (y : ℝ) / Real.log (x : ℝ)) - Φ₂ (Real.log ((p_cut + 1 : ℕ) : ℝ) / Real.log (x : ℝ)) ≤
        Φ₂ (1 / 3 : ℝ) - Φ₂ (185 / 1000 : ℝ) := by
      have ha := hΦ_inc le_rfl hu_lo (hlo_mem.trans hu_hi)
      have hb := hΦ_inc (hu_lo.trans hlo_mem) hu_hi le_rfl
      linarith
    have hΦ_eval : Φ₂ (1 / 3 : ℝ) - Φ₂ (185 / 1000 : ℝ) = (20 / 97 : ℝ) * Real.log (12000 / 3367) := by
      dsimp [Φ₂]
      rw [show (20 / 97 : ℝ) * (Real.log (1 / 3) - Real.log (485 / 1000 - 1 / 3)) -
          (20 / 97 : ℝ) * (Real.log (185 / 1000) - Real.log (485 / 1000 - 185 / 1000)) =
          (20 / 97 : ℝ) * ((Real.log (1 / 3) - Real.log (185 / 1000)) +
            (Real.log (485 / 1000 - 185 / 1000) - Real.log (485 / 1000 - 1 / 3))) by ring]
      rw [show (485 / 1000 - 185 / 1000 : ℝ) = 3 / 10 by norm_num,
        show (485 / 1000 - 1 / 3 : ℝ) = 91 / 600 by norm_num]
      have ha1 : ((1 / 3 : ℝ) / (185 / 1000)) ≠ 0 := by norm_num
      have ha2 : ((3 / 10 : ℝ) / (91 / 600)) ≠ 0 := by norm_num
      rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num),
        ← Real.log_mul ha1 ha2]
      congr 2; norm_num
    rw [hsum_eq]
    linarith only [hbm, hΦ_bnd, hΦ_eval]
  have hsum_fup :
      ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
          (1 / (p : ℝ)) * f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) ≤
        chen10_a2_core +
          (((3 * C_M + 2) * (1 + 30)) / Real.log (z : ℝ) +
           ((3 * C_M + 2) * (1 + 5)) / Real.log ((p_cut + 1 : ℕ) : ℝ)) := by
    have heq_split : (Finset.Icc z y).filter Nat.Prime =
        (Finset.Icc z p_cut).filter Nat.Prime ∪ (Finset.Icc (p_cut + 1) y).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ?_, fun h => ?_⟩
      · by_cases hpc : p ≤ p_cut
        · exact Or.inl ⟨⟨h1, hpc⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rcases h with ⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩
        · exact ⟨⟨h1, h2.trans (by omega : p_cut ≤ y)⟩, hp⟩
        · exact ⟨⟨hz_cut.trans (by omega : p_cut ≤ p), h2⟩, hp⟩
    have h1 : ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
          (1 / (p : ℝ)) * f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) ≤
        ∑ p ∈ (Finset.Icc z p_cut).filter Nat.Prime ∪ (Finset.Icc (p_cut + 1) y).filter Nat.Prime,
          (1 / (p : ℝ)) * f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) := by
      rw [heq_split]
    have hdisj : Disjoint ((Finset.Icc z p_cut).filter Nat.Prime) ((Finset.Icc (p_cut + 1) y).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [Finset.sum_union hdisj] at h1
    unfold chen10_a2_core
    linarith only [h1, hpiece1, hpiece2]
  have hsum_inv : ∑ p ∈ (Finset.Icc z y).filter Nat.Prime, (1 / (p : ℝ)) ≤ 3 := by
    have hz_y : z ≤ y := hz_cut.trans (by omega)
    have hbm := mertens_weighted_sum_le_integral z y x hz3 hz_y (by linarith) hy_x
      (fun _ => 1) Real.log 0 1 (by norm_num) (by norm_num)
      (fun _ _ => ⟨by norm_num, by norm_num⟩)
      (fun _ _ _ _ => by norm_num)
      (fun u hu => by
        have h1 : Real.log (z : ℝ) / Real.log (x : ℝ) ≤ u := hu.1
        have hz1 : 1 < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
        have hu_pos : 0 < u := lt_of_lt_of_le (div_pos (Real.log_pos hz1) hlogx_pos) h1
        simpa [one_div] using Real.hasDerivAt_log hu_pos.ne')
      C_M hCM_pos hCM
    have h_eq : ∑ p ∈ (Finset.Icc z y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ (Finset.Icc z y).filter Nat.Prime, 1 / (p : ℝ) := rfl
    have hu_lo : 1 / 10 ≤ Real.log (z : ℝ) / Real.log (x : ℝ) := by
      rw [le_div_iff₀ hlogx_pos]
      have h := Real.log_le_log (by positivity) (by dsimp [z, chen10_z]; exact Nat.le_ceil _ : (x : ℝ) ^ (1 / 10 : ℝ) ≤ z)
      rwa [Real.log_rpow hx_pos] at h
    have hu_hi : Real.log (y : ℝ) / Real.log (x : ℝ) ≤ 1 / 3 := by
      rw [div_le_iff₀ hlogx_pos]
      have hy_le : (y : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by dsimp [y, chen10_root]; exact Nat.floor_le (by positivity)
      have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le
      rwa [Real.log_rpow hx_pos] at h
    have hlog_bnd : Real.log (Real.log (y : ℝ) / Real.log (x : ℝ)) - Real.log (Real.log (z : ℝ) / Real.log (x : ℝ)) ≤
        Real.log (10 / 3 : ℝ) := by
      have h1 : Real.log (Real.log (y : ℝ) / Real.log (x : ℝ)) ≤ Real.log (1 / 3 : ℝ) :=
        Real.log_le_log (lt_of_lt_of_le (by norm_num) (hu_lo.trans (div_le_div_of_nonneg_right
          (Real.log_le_log (by positivity) (by exact_mod_cast hz_y)) hlogx_pos.le))) hu_hi
      have h2 : Real.log (1 / 10 : ℝ) ≤ Real.log (Real.log (z : ℝ) / Real.log (x : ℝ)) :=
        Real.log_le_log (by norm_num) hu_lo
      have heq : Real.log (1 / 3 : ℝ) - Real.log (1 / 10 : ℝ) = Real.log (10 / 3 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      linarith only [h1, h2, heq]
    have hlog10_3 : Real.log (10 / 3 : ℝ) ≤ 2 := by
      have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h1 : (10 / 3 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith only [hexp1]
      calc Real.log (10 / 3 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
        _ = 2 := Real.log_exp 2
    have hcm1 : ((3 * C_M + 2) * (1 + 0)) / Real.log (z : ℝ) ≤ 1 := by
      simpa using hlogz_cm
    linarith only [hbm, hlog_bnd, hlog10_3, hcm1]
  have hmain_comb : (1 + 1 / ((z : ℝ) - 1)) *
      (∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
        (1 / (p : ℝ)) * (2 * Real.exp Real.eulerMascheroniConstant *
          f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) + err_lin)) * V ≤
      (chen10_a2 + ε) * V := by
    have hexpand : ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
          (1 / (p : ℝ)) * (2 * Real.exp Real.eulerMascheroniConstant *
            f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) + err_lin) =
        2 * Real.exp Real.eulerMascheroniConstant *
          ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
            (1 / (p : ℝ)) * f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) +
          err_lin * ∑ p ∈ (Finset.Icc z y).filter Nat.Prime, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hsum_le : ∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
          (1 / (p : ℝ)) * (2 * Real.exp Real.eulerMascheroniConstant *
            f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) + err_lin) ≤
        chen10_a2 + ε / 2 := by
      rw [hexpand]
      unfold chen10_a2
      have h1 := mul_le_mul_of_nonneg_left hsum_fup (by positivity : 0 ≤ 2 * Real.exp Real.eulerMascheroniConstant)
      have h2 := mul_le_mul_of_nonneg_left hsum_inv herr_lin_nn
      dsimp [p_cut] at h1
      dsimp [err_lin] at h2
      linarith only [h1, h2, h_errs]
    have ha2_e_bnd : (1 + 1 / ((z : ℝ) - 1)) * (chen10_a2 + ε / 2) ≤ chen10_a2 + ε := by
      have hz1_pos : 0 < (z : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
        linarith only [this]
      have h1z_le : (1 / ((z : ℝ) - 1)) * (chen10_a2 + ε / 2) ≤ ε / 2 := by
        by_cases hbig : ε / 2 ≤ 1
        · calc (1 / ((z : ℝ) - 1)) * (chen10_a2 + ε / 2)
              ≤ (1 / ((z : ℝ) - 1)) * (chen10_a2 + 1) := by gcongr
            _ ≤ ε / 4 := h_invz
            _ ≤ ε / 2 := by linarith only [hε]
        · push Not at hbig
          have hzd2 : (1 / ((z : ℝ) - 1)) ≤ 1 / 2 := by
            have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
            exact one_div_le_one_div_of_le (by norm_num) (by linarith only [this])
          have ha2_nn : 0 ≤ chen10_a2 := by
            unfold chen10_a2 chen10_a2_core
            have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 77 / 60)
            have h1 : (1 / 2 : ℝ) ≤ Real.log (37 / 20 : ℝ) := by
              have h := Real.sum_range_le_log_div (x := (17 / 57 : ℝ)) (by norm_num) (by norm_num) 2
              have hl : Real.log ((1 + (17 / 57 : ℝ)) / (1 - 17 / 57)) = Real.log (37 / 20) := by norm_num
              rw [hl] at h
              have hn : (1 / 4 : ℝ) ≤ ∑ i ∈ Finset.range 2, ((17 / 57 : ℝ)) ^ (2 * i + 1) / (2 * i + 1) := by
                simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
              linarith only [h, hn]
            have h3 : (1 : ℝ) ≤ Real.log (12000 / 3367 : ℝ) := by
              have h : Real.exp 1 ≤ 12000 / 3367 := le_trans Real.exp_one_lt_d9.le (by norm_num)
              calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                _ ≤ Real.log (12000 / 3367 : ℝ) := Real.log_le_log (Real.exp_pos 1) h
            nlinarith only [l2, h1, h3, heg_pos]
          have : (1 / ((z : ℝ) - 1)) * chen10_a2 ≤ ε / 4 := by
            calc (1 / ((z : ℝ) - 1)) * chen10_a2 ≤ (1 / ((z : ℝ) - 1)) * (chen10_a2 + 1) := by
                  gcongr; linarith only
              _ ≤ ε / 4 := h_invz
          nlinarith only [this, hzd2, hbig, hε]
      nlinarith only [h1z_le, show (1 + 1 / ((z : ℝ) - 1)) * (chen10_a2 + ε / 2) =
        chen10_a2 + ε / 2 + (1 / ((z : ℝ) - 1)) * (chen10_a2 + ε / 2) by ring]
    have h1z_pos : 0 ≤ 1 + 1 / ((z : ℝ) - 1) := by
      have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz3
      exact add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith only [this]))
    calc (1 + 1 / ((z : ℝ) - 1)) *
          (∑ p ∈ (Finset.Icc z y).filter Nat.Prime,
            (1 / (p : ℝ)) * (2 * Real.exp Real.eulerMascheroniConstant *
              f_up (485 / 100 - 10 * (Real.log (p : ℝ) / Real.log (x : ℝ))) + err_lin)) * V
        ≤ (1 + 1 / ((z : ℝ) - 1)) * (chen10_a2 + ε / 2) * V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le h1z_pos) hV_pos
      _ ≤ (chen10_a2 + ε) * V := mul_le_mul_of_nonneg_right ha2_e_bnd hV_pos
  exact hsum1.trans hmain_comb

lemma chen10_M3_density_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      let P₁ := chen10_P1 x
      let wM3 := chen10_wM3 x
      let D_ros := chen10_D x
      (hP1 : 5 ≤ P₁) →
      (totientSieve P₁ wM3 hP1).mainSum
          (LinearSieve.upperRosserWeight (prodPrimesIco P₁ wM3) D_ros) ≤
        (chen10_b3 + ε) * sieveProductPrimeFactors (totientSieve P₁ wM3 hP1) := by
  obtain ⟨K, hK, hlocal_all⟩ := totientSieve_hasDimOne
  obtain ⟨D₀, hD₀⟩ := chen10_upper_general_le_four hK hε
  have hD_lim : Tendsto chen10_D atTop atTop := by
    have hr : Tendsto (fun x : ℕ => ((chen10_D x : ℕ) : ℝ)) atTop atTop := by
      have hr0 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 485 / 1000)).comp tendsto_natCast_atTop_atTop
      have hsub : ∀ x : ℕ, ((x : ℝ) ^ (485 / 1000 : ℝ)) - 1 ≤ (chen10_D x : ℝ) := fun x => by
        dsimp [chen10_D]; exact le_of_lt (Nat.sub_one_lt_floor _)
      exact tendsto_atTop_mono hsub (hr0.atTop_add tendsto_const_nhds)
    exact tendsto_natCast_atTop_iff.mp hr
  have hw_lim : Tendsto chen10_wM3 atTop atTop := by
    have hr : Tendsto (fun x : ℕ => ((chen10_wM3 x : ℕ) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun x => Nat.le_ceil _)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp (tendsto_natCast_atTop_iff.mpr hD_lim))
    exact tendsto_natCast_atTop_iff.mp hr
  filter_upwards [hD_lim.eventually (eventually_ge_atTop (max D₀ 2)),
    hw_lim.eventually (eventually_ge_atTop 2)] with x hDx hwx
  intro P₁ wM3 D_ros hP1
  have hw_eq : wM3 = ⌈(D_ros : ℝ) ^ (1 / (3 / 2 : ℝ))⌉₊ := by
    dsimp [wM3, chen10_wM3]
    rw [show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num]
  have hcut : ∀ p ∈ (totientSieve P₁ wM3 hP1).prodPrimes.primeFactors, p < wM3 := fun p hp =>
    (mem_primeFactors_prodPrimesIco hp).2.2
  have hmain := hD₀ D_ros (le_trans (le_max_left _ _) hDx) (totientSieve P₁ wM3 hP1)
    (hlocal_all P₁ wM3 hP1) (3 / 2) (by norm_num) (by norm_num)
    (by rw [← hw_eq]; exact hwx) (by rw [← hw_eq]; exact hcut)
  have hprod : suzukiVProduct (totientSieve P₁ wM3 hP1) (⌈(D_ros : ℝ) ^ (1 / (3 / 2 : ℝ))⌉₊ : ℝ) =
      sieveProductPrimeFactors (totientSieve P₁ wM3 hP1) := by
    rw [← hw_eq]
    exact suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt _ (fun p hp => by exact_mod_cast hcut p hp)
  have hcoeff : (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ)) *
      (if (3 / 2 : ℝ) ≤ 3 then 1 else 1 + ((3 / 2 : ℝ) - 3) ^ 2 / 4) = chen10_b3 := by
    rw [ite_eq_left (by norm_num)]
    unfold chen10_b3
    ring
  rw [hprod, hcoeff] at hmain
  exact hmain

private lemma log_one_add_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 := by
  let g : ℝ → ℝ := fun u =>
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 - Real.log (1 + u)
  let g' : ℝ → ℝ := fun u => u ^ 5 / (1 + u)
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g' u) u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
    have d1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5)
        (1 - u + u ^ 2 - u ^ 3 + u ^ 4) u := by
      have hp1 := hasDerivAt_id u
      have hp2 := ((hasDerivAt_id u).pow 2).div_const 2
      have hp3 := ((hasDerivAt_id u).pow 3).div_const 3
      have hp4 := ((hasDerivAt_id u).pow 4).div_const 4
      have hp5 := ((hasDerivAt_id u).pow 5).div_const 5
      refine ((((hp1.sub hp2).add hp3).sub hp4).add hp5).congr_deriv ?_
      simp
    have d2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      have dadd : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 u := by
        have := (hasDerivAt_id u).const_add (1 : ℝ)
        exact this
      have dc : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
        (Real.hasDerivAt_log hu1).comp u dadd
      exact dc.congr_deriv (by rw [mul_one, one_div])
    refine (d1.sub d2).congr_deriv ?_
    dsimp [g']
    field_simp [hu1]; ring
  have hmono := monotone_of_hasDerivAt_nonneg hderiv fun u hu => by
    have hu0 : 0 ≤ u := hu.1
    dsimp [g']; positivity
  have hle := hmono (le_refl 0) ht (le_refl t)
  dsimp [g] at hle
  simp only [Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at hle
  linarith only [hle]

set_option maxHeartbeats 1200000 in
lemma chen10_E3_double_sum_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      let z := chen10_z x
      let y := chen10_root x
      ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) *
          ∑ p₂ ∈ (Finset.Ioc y (Nat.floor (Real.sqrt ((x : ℝ) / (p₁ : ℝ))))).filter Nat.Prime,
            (1 / (((p₂ : ℝ) - 1) *
              (1 - Real.log (p₁ : ℝ) / Real.log (x : ℝ) -
                Real.log (p₂ : ℝ) / Real.log (x : ℝ)))) ≤
        chen10_c3 + ε := by
  obtain ⟨C_M, hCM_pos, hCM⟩ := mertensFirst
  have z_lim : Tendsto chen10_z atTop atTop := tendsto_chen10_z
  have hlogx : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogz : Tendsto (fun x : ℕ => Real.log (chen10_z x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_iff.mpr z_lim)
  have hlogy : Tendsto (fun x : ℕ => Real.log ((chen10_root x + 1 : ℕ) : ℝ)) atTop atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    have hfl : ∀ x : ℕ, (x : ℝ) ^ (1 / 3 : ℝ) ≤ (chen10_root x + 1 : ℕ) := fun x => by
      dsimp [chen10_root]; push_cast; exact (Nat.lt_floor_add_one _).le
    exact tendsto_atTop_mono hfl ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1000000 : ℕ),
    z_lim.eventually (eventually_ge_atTop (max (⌈4 * (chen10_c3 + 2) / ε⌉₊ + 10) 100)),
    hlogz.eventually (eventually_gt_atTop (max (3 * C_M + 2) (1000 * (3 * C_M + 2) * 40 / ε))),
    hlogy.eventually (eventually_gt_atTop (1000 * (3 * C_M + 2) * 15 / ε))] with x hx hzx hlogz1 hlogy1
  intro z y
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hz_lo : (x : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) := by dsimp [z, chen10_z]; exact Nat.le_ceil _
  have hy_hi : (y : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by dsimp [y, chen10_root]; exact Nat.floor_le (by positivity)
  have hy_lo_half : (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by
    dsimp [y, chen10_root]
    have hx_big : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
      have : (2 : ℝ) ^ 3 ≤ (x : ℝ) := by exact_mod_cast (by omega : 8 ≤ x)
      calc (2 : ℝ) = ((2 : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
    linarith [Nat.sub_one_lt_floor ((x : ℝ) ^ (1 / 3 : ℝ))]
  have hz3 : 3 ≤ z := by have := le_trans (le_max_right _ _) hzx; omega
  have hzy : z ≤ y := by
    have hz_hi : (z : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 10 : ℝ) := by
      dsimp [z, chen10_z]
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (x : ℝ) ^ (1 / 10 : ℝ)),
        Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    have h4x : 4 * (x : ℝ) ^ (1 / 10 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
      have hexp : (1 / 3 : ℝ) = 1 / 10 + 7 / 30 := by norm_num
      rw [hexp, Real.rpow_add hx_pos]
      have h4 : (4 : ℝ) ≤ (x : ℝ) ^ (7 / 30 : ℝ) := by
        have : (4 : ℝ) ^ 5 ≤ (x : ℝ) := by exact_mod_cast (by omega : 1024 ≤ x)
        calc (4 : ℝ) = ((4 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by norm_num
          _ ≤ (x : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
          _ ≤ (x : ℝ) ^ (7 / 30 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      nlinarith [Real.rpow_nonneg hx_pos.le (1 / 10 : ℝ)]
    exact_mod_cast (by linarith : (z : ℝ) ≤ (y : ℝ))
  have hy_pos : 0 < y := by omega
  have hy_ge3 : 3 ≤ y := by omega
  have hy_x : y ≤ x := by
    have : (y : ℝ) ≤ (x : ℝ) := hy_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast this
  let err_in : ℝ := ((3 * C_M + 2) * (3 + 9)) / Real.log ((y + 1 : ℕ) : ℝ)
  have herr_in_nn : 0 ≤ err_in := by
    have : 0 < Real.log ((y + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y + 1))
    positivity
  let tpoly : ℝ → ℝ := fun u =>
    let t := 1 - 3 * u
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5
  let φ_out : ℝ → ℝ := fun u => tpoly u / (1 - u)
  let Φ_out : ℝ → ℝ := fun u =>
    (47 / 60 : ℝ) * Real.log u + (256 / 15 : ℝ) * Real.log (1 - u) +
      (297 / 20 : ℝ) * u + (477 / 40 : ℝ) * u ^ 2 - (243 / 60 : ℝ) * u ^ 3 + (243 / 20 : ℝ) * u ^ 4
  have htpoly_bnd : ∀ u ∈ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ), 0 ≤ tpoly u ∧ tpoly u ≤ 1 := by
    intro u hu
    let t : ℝ := 1 - 3 * u
    have ht0 : 0 ≤ t := by dsimp [t]; linarith [hu.2]
    have ht1 : t ≤ 1 := by dsimp [t]; linarith [hu.1]
    have h1 : t ^ 2 / 2 ≤ t := by nlinarith
    have h2 : t ^ 4 / 4 ≤ t ^ 3 / 3 := by
      have : t ^ 3 * (1 / 3 - t / 4) ≥ 0 := by
        have : 0 ≤ t ^ 3 := by positivity
        nlinarith
      linarith
    have hquad1 : t ^ 2 * (t / 3 - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith only [ht1])
    have hquad2 : t ^ 4 * (t / 5 - 1 / 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0 4) (by linarith only [ht1])
    have hsplit_t : t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 =
        t + t ^ 2 * (t / 3 - 1 / 2) + t ^ 4 * (t / 5 - 1 / 4) := by ring
    dsimp [tpoly]
    change 0 ≤ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 ∧
      t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 ≤ 1
    constructor
    · nlinarith only [ht0, ht1, pow_nonneg ht0 5]
    · linarith only [ht1, hquad1, hquad2, hsplit_t]
  have hinner : ∀ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
      ∑ p₂ ∈ (Finset.Ioc y (Nat.floor (Real.sqrt ((x : ℝ) / (p₁ : ℝ))))).filter Nat.Prime,
          (1 / (((p₂ : ℝ) - 1) *
            (1 - Real.log (p₁ : ℝ) / Real.log (x : ℝ) -
              Real.log (p₂ : ℝ) / Real.log (x : ℝ)))) ≤
        (1 + 1 / (y : ℝ)) * (φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) + err_in) := by
    intro p₁ hp₁
    have hp1_Icc := (Finset.mem_filter.mp hp₁).1
    obtain ⟨hp1z, hp1y⟩ := Finset.mem_Icc.mp hp1_Icc
    let hi : ℕ := Nat.floor (Real.sqrt ((x : ℝ) / (p₁ : ℝ)))
    let u : ℝ := Real.log (p₁ : ℝ) / Real.log (x : ℝ)
    have hu_bnd : 1 / 10 ≤ u ∧ u ≤ 1 / 3 := by
      constructor
      · rw [le_div_iff₀ hlogx_pos]
        have h := Real.log_le_log (by positivity) (hz_lo.trans (by exact_mod_cast hp1z : (z : ℝ) ≤ (p₁ : ℝ)))
        rwa [Real.log_rpow hx_pos] at h
      · rw [div_le_iff₀ hlogx_pos]
        have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < p₁)) ((by exact_mod_cast hp1y : (p₁ : ℝ) ≤ y).trans hy_hi)
        rwa [Real.log_rpow hx_pos] at h
    have h1mu_pos : 0 < 1 - u := by linarith [hu_bnd.2]
    have hlog23 : Real.log (2 - 3 * u) / (1 - u) ≤ φ_out u := by
      have h23 : 2 - 3 * u = 1 + (1 - 3 * u) := by ring
      rw [h23]
      exact div_le_div_of_nonneg_right (log_one_add_le_taylor5 (by linarith [hu_bnd.2])) h1mu_pos.le
    by_cases h_in : y + 1 ≤ hi
    · have hi_le_x : hi ≤ x := by
        have hp1_ge1 : (1 : ℝ) ≤ p₁ := by exact_mod_cast (by omega : 1 ≤ p₁)
        have hsq : Real.sqrt ((x : ℝ) / (p₁ : ℝ)) ≤ (x : ℝ) := by
          have : (x : ℝ) / (p₁ : ℝ) ≤ (x : ℝ) := div_le_self (by positivity) hp1_ge1
          exact (Real.sqrt_le_sqrt this).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
        exact_mod_cast ((Nat.floor_le (by positivity)).trans hsq : (hi : ℝ) ≤ x)
      have hv_lo : 1 / 3 ≤ Real.log ((y + 1 : ℕ) : ℝ) / Real.log (x : ℝ) := by
        rw [le_div_iff₀ hlogx_pos]
        have hgt : (x : ℝ) ^ (1 / 3 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by
          dsimp [y, chen10_root]; push_cast; exact (Nat.lt_floor_add_one _).le
        have h := Real.log_le_log (by positivity) hgt
        rwa [Real.log_rpow hx_pos] at h
      have hv_hi : Real.log (hi : ℝ) / Real.log (x : ℝ) ≤ (1 - u) / 2 := by
        rw [div_le_iff₀ hlogx_pos]
        have hle : (hi : ℝ) ≤ Real.sqrt ((x : ℝ) / (p₁ : ℝ)) := Nat.floor_le (by positivity)
        have h2 : 2 * Real.log (hi : ℝ) ≤ Real.log (x : ℝ) - Real.log (p₁ : ℝ) := by
          have hlogsq : Real.log (hi : ℝ) ≤ Real.log (Real.sqrt ((x : ℝ) / (p₁ : ℝ))) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < hi)) hle
          have hrw : Real.log (Real.sqrt ((x : ℝ) / (p₁ : ℝ))) = (1 / 2 : ℝ) * (Real.log (x : ℝ) - Real.log (p₁ : ℝ)) := by
            have hp1_pos_r : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 0 < p₁)
            rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity), Real.log_div hx_pos.ne' hp1_pos_r.ne']
          linarith
        dsimp [u]
        have : (1 - Real.log (p₁ : ℝ) / Real.log (x : ℝ)) / 2 * Real.log (x : ℝ) = (Real.log (x : ℝ) - Real.log (p₁ : ℝ)) / 2 := by
          field_simp [hlogx_pos.ne']
        linarith
      let φ_in : ℝ → ℝ := fun v => 1 / (1 - u - v)
      let Φ_in : ℝ → ℝ := fun v => (1 / (1 - u)) * (Real.log v - Real.log (1 - u - v))
      have hΦ_in : ∀ v ∈ Set.Icc (1 / 3 : ℝ) ((1 - u) / 2), HasDerivAt Φ_in (φ_in v / v) v := by
        intro v hv
        have hv0 : v ≠ 0 := by linarith [hv.1]
        have hden0 : 1 - u - v ≠ 0 := by linarith [hv.2, hu_bnd.2]
        have hd_sub : HasDerivAt (fun t : ℝ => (1 - u) - t) (-1) v :=
          (hasDerivAt_id v).const_sub (1 - u)
        have hd := ((Real.hasDerivAt_log hv0).sub ((Real.hasDerivAt_log hden0).comp v hd_sub)).const_mul (1 / (1 - u))
        refine hd.congr_deriv ?_
        dsimp [φ_in]
        field_simp [hv0, hden0, h1mu_pos.ne']; ring
      have hbm := mertens_weighted_sum_le_integral (y + 1) hi x (by omega) h_in (by exact_mod_cast (by omega : 2 ≤ x)) hi_le_x
        φ_in Φ_in 9 3 (by norm_num) (by norm_num)
        (fun v hv => by
          have hv1 : 1 / 3 ≤ v := hv_lo.trans hv.1
          have hv2 : v ≤ (1 - u) / 2 := hv.2.trans hv_hi
          have hden : 1 / 3 ≤ 1 - u - v := by linarith [hu_bnd.2]
          dsimp [φ_in]
          exact ⟨by positivity, (div_le_iff₀ (by linarith)).mpr (by linarith)⟩)
        (fun v₁ hv₁ v₂ hv₂ => by
          have hd1 : 1 / 3 ≤ 1 - u - v₁ := by linarith [hv₁.2.trans hv_hi, hu_bnd.2]
          have hd2 : 1 / 3 ≤ 1 - u - v₂ := by linarith [hv₂.2.trans hv_hi, hu_bnd.2]
          have heq : 1 / (1 - u - v₁) - 1 / (1 - u - v₂) =
              (v₁ - v₂) / ((1 - u - v₁) * (1 - u - v₂)) := by
            field_simp [(by linarith : 1 - u - v₁ ≠ 0), (by linarith : 1 - u - v₂ ≠ 0)]; ring
          have hpos12 : 0 < (1 - u - v₁) * (1 - u - v₂) :=
            mul_pos (by linarith only [hd1]) (by linarith only [hd2])
          dsimp [φ_in]
          rw [heq, abs_div, abs_of_pos hpos12]
          have hden : (1 / 9 : ℝ) ≤ (1 - u - v₁) * (1 - u - v₂) := by nlinarith only [hd1, hd2]
          calc |v₁ - v₂| / ((1 - u - v₁) * (1 - u - v₂))
              ≤ |v₁ - v₂| / (1 / 9 : ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
            _ = 9 * |v₁ - v₂| := by ring)
        (fun v hv => hΦ_in v ⟨hv_lo.trans hv.1, hv.2.trans hv_hi⟩) C_M hCM_pos hCM
      have hΦ_inc := monotone_of_hasDerivAt_nonneg hΦ_in fun v hv => by
        have hv0 : 0 < v := by linarith [hv.1]
        have hden0 : 0 < 1 - u - v := by linarith [hv.2, hu_bnd.2]
        dsimp [φ_in]; positivity
      have hv_lo_hi : Real.log ((y + 1 : ℕ) : ℝ) / Real.log (x : ℝ) ≤ Real.log (hi : ℝ) / Real.log (x : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h_in)) hlogx_pos.le
      have hΦ_hi_le : Φ_in (Real.log (hi : ℝ) / Real.log (x : ℝ)) ≤ Φ_in ((1 - u) / 2) :=
        hΦ_inc (hv_lo.trans hv_lo_hi) hv_hi le_rfl
      have hΦ_hi_zero : Φ_in ((1 - u) / 2) = 0 := by
        dsimp [Φ_in]
        rw [show 1 - u - (1 - u) / 2 = (1 - u) / 2 by ring, sub_self, mul_zero]
      have hΦ_lo_ge : Φ_in (1 / 3 : ℝ) ≤ Φ_in (Real.log ((y + 1 : ℕ) : ℝ) / Real.log (x : ℝ)) :=
        hΦ_inc le_rfl hv_lo (hv_lo_hi.trans hv_hi)
      have hΦ_lo_eval : -Φ_in (1 / 3 : ℝ) = Real.log (2 - 3 * u) / (1 - u) := by
        dsimp [Φ_in]
        have hdiv : (1 - u - 1 / 3 : ℝ) / (1 / 3 : ℝ) = 2 - 3 * u := by ring
        rw [show -(1 / (1 - u) * (Real.log (1 / 3) - Real.log (1 - u - 1 / 3))) =
            1 / (1 - u) * (Real.log (1 - u - 1 / 3) - Real.log (1 / 3)) by ring,
          ← Real.log_div (by linarith [hu_bnd.2]) (by norm_num), hdiv, one_div_mul_eq_div]
      have hIoc_eq : (Finset.Ioc y hi).filter Nat.Prime = (Finset.Icc (y + 1) hi).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨h1, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩⟩
      have hpt_in : ∀ p₂ ∈ (Finset.Icc (y + 1) hi).filter Nat.Prime,
          (1 / (((p₂ : ℝ) - 1) *
            (1 - Real.log (p₁ : ℝ) / Real.log (x : ℝ) -
              Real.log (p₂ : ℝ) / Real.log (x : ℝ)))) ≤
            (1 + 1 / (y : ℝ)) * (φ_in (Real.log (p₂ : ℝ) / Real.log (x : ℝ)) / (p₂ : ℝ)) := by
        intro p₂ hp₂
        have hp2_Icc := (Finset.mem_filter.mp hp₂).1
        obtain ⟨hp2_lo, hp2_hi⟩ := Finset.mem_Icc.mp hp2_Icc
        have hv2_mem : Real.log (p₂ : ℝ) / Real.log (x : ℝ) ∈ Set.Icc (1 / 3 : ℝ) ((1 - u) / 2) := by
          have h1 : Real.log ((y + 1 : ℕ) : ℝ) / Real.log (x : ℝ) ≤ Real.log (p₂ : ℝ) / Real.log (x : ℝ) :=
            div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hp2_lo)) hlogx_pos.le
          have h2 : Real.log (p₂ : ℝ) / Real.log (x : ℝ) ≤ Real.log (hi : ℝ) / Real.log (x : ℝ) :=
            div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < p₂)) (by exact_mod_cast hp2_hi)) hlogx_pos.le
          exact ⟨hv_lo.trans h1, h2.trans hv_hi⟩
        have hden_pos : 0 < 1 - u - Real.log (p₂ : ℝ) / Real.log (x : ℝ) := by linarith [hv2_mem.2, hu_bnd.2]
        have hp2_inv : 1 / ((p₂ : ℝ) - 1) ≤ (1 + 1 / (y : ℝ)) * (1 / (p₂ : ℝ)) := by
          have hp2_gt1 : (1 : ℝ) < p₂ := by exact_mod_cast (by omega : 1 < p₂)
          have hy_p2 : (y : ℝ) ≤ (p₂ : ℝ) - 1 := by
            have h1 : ((y + 1 : ℕ) : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp2_lo
            push_cast at h1; linarith
          have hdiff : (1 + 1 / (y : ℝ)) * (1 / (p₂ : ℝ)) - 1 / ((p₂ : ℝ) - 1) =
              ((p₂ : ℝ) - 1 - y) / ((y : ℝ) * (p₂ : ℝ) * ((p₂ : ℝ) - 1)) := by
            field_simp [(by exact_mod_cast hy_pos.ne' : (y : ℝ) ≠ 0), (by positivity : (p₂ : ℝ) ≠ 0),
              (by linarith only [hp2_gt1] : (p₂ : ℝ) - 1 ≠ 0)]
            ring
          have hdiff_nn : 0 ≤ ((p₂ : ℝ) - 1 - y) / ((y : ℝ) * (p₂ : ℝ) * ((p₂ : ℝ) - 1)) :=
            div_nonneg (by linarith only [hy_p2])
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg y) (Nat.cast_nonneg p₂)) (by linarith only [hp2_gt1]))
          linarith only [hdiff, hdiff_nn]
        have hterm_eq : 1 / (((p₂ : ℝ) - 1) * (1 - u - Real.log (p₂ : ℝ) / Real.log (x : ℝ))) =
            (1 / ((p₂ : ℝ) - 1)) * φ_in (Real.log (p₂ : ℝ) / Real.log (x : ℝ)) := by
          dsimp [φ_in]; rw [div_mul_div_comm, mul_one]
        have hterm_eq2 : (1 + 1 / (y : ℝ)) * (φ_in (Real.log (p₂ : ℝ) / Real.log (x : ℝ)) / (p₂ : ℝ)) =
            ((1 + 1 / (y : ℝ)) * (1 / (p₂ : ℝ))) * φ_in (Real.log (p₂ : ℝ) / Real.log (x : ℝ)) := by
          ring
        change 1 / (((p₂ : ℝ) - 1) * (1 - u - Real.log (p₂ : ℝ) / Real.log (x : ℝ))) ≤ _
        rw [hterm_eq, hterm_eq2]
        exact mul_le_mul_of_nonneg_right hp2_inv (by dsimp [φ_in]; positivity)
      rw [hIoc_eq]
      calc ∑ p₂ ∈ (Finset.Icc (y + 1) hi).filter Nat.Prime,
              1 / (((p₂ : ℝ) - 1) * (1 - Real.log (p₁ : ℝ) / Real.log (x : ℝ) - Real.log (p₂ : ℝ) / Real.log (x : ℝ)))
          ≤ ∑ p₂ ∈ (Finset.Icc (y + 1) hi).filter Nat.Prime,
              (1 + 1 / (y : ℝ)) * (φ_in (Real.log (p₂ : ℝ) / Real.log (x : ℝ)) / (p₂ : ℝ)) :=
            Finset.sum_le_sum hpt_in
        _ = (1 + 1 / (y : ℝ)) * ∑ p₂ ∈ (Finset.Icc (y + 1) hi).filter Nat.Prime,
              φ_in (Real.log (p₂ : ℝ) / Real.log (x : ℝ)) / (p₂ : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (1 + 1 / (y : ℝ)) * (φ_out u + err_in) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp [err_in]
            linarith [hbm, hΦ_hi_le, hΦ_hi_zero, hΦ_lo_ge, hΦ_lo_eval, hlog23]
    · have hemp : (Finset.Ioc y hi).filter Nat.Prime = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        exfalso
        have := Finset.mem_Ioc.mp hp
        omega
      rw [hemp, Finset.sum_empty]
      have hφ_nn : 0 ≤ φ_out u := by
        have := (htpoly_bnd u hu_bnd).1
        dsimp [φ_out]; positivity
      positivity
  have hsum_inner :
      ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) *
          ∑ p₂ ∈ (Finset.Ioc y (Nat.floor (Real.sqrt ((x : ℝ) / (p₁ : ℝ))))).filter Nat.Prime,
            (1 / (((p₂ : ℝ) - 1) *
              (1 - Real.log (p₁ : ℝ) / Real.log (x : ℝ) -
                Real.log (p₂ : ℝ) / Real.log (x : ℝ)))) ≤
      (1 + 1 / (y : ℝ)) * (1 + 1 / ((z : ℝ) - 1)) *
        (∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
            (1 / (p₁ : ℝ)) * φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) +
          err_in * ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime, (1 / (p₁ : ℝ))) := by
    have hpt1 : ∀ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
        (1 / ((p₁ : ℝ) - 1)) *
          ∑ p₂ ∈ (Finset.Ioc y (Nat.floor (Real.sqrt ((x : ℝ) / (p₁ : ℝ))))).filter Nat.Prime,
            (1 / (((p₂ : ℝ) - 1) *
              (1 - Real.log (p₁ : ℝ) / Real.log (x : ℝ) -
                Real.log (p₂ : ℝ) / Real.log (x : ℝ)))) ≤
          (1 + 1 / (y : ℝ)) * (1 + 1 / ((z : ℝ) - 1)) *
            ((1 / (p₁ : ℝ)) * φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) + err_in * (1 / (p₁ : ℝ))) := by
      intro p₁ hp₁
      have hp1z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).1
      have hp1y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
      have hp1_gt1 : (1 : ℝ) < p₁ := by exact_mod_cast (by omega : 1 < p₁)
      have hinv1 : 1 / ((p₁ : ℝ) - 1) ≤ (1 + 1 / ((z : ℝ) - 1)) * (1 / (p₁ : ℝ)) := by
        have hz1_r : (z : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
          linarith
        have h1 : (1 + 1 / ((z : ℝ) - 1)) * (1 / (p₁ : ℝ)) - 1 / ((p₁ : ℝ) - 1) =
            ((p₁ : ℝ) - z) / (((z : ℝ) - 1) * (p₁ : ℝ) * ((p₁ : ℝ) - 1)) := by
          field_simp [hz1_r, (by positivity : (p₁ : ℝ) ≠ 0), (by linarith : (p₁ : ℝ) - 1 ≠ 0)]
          ring
        have hnn : 0 ≤ ((p₁ : ℝ) - z) / (((z : ℝ) - 1) * (p₁ : ℝ) * ((p₁ : ℝ) - 1)) := by
          have hz_sub : 0 < (z : ℝ) - 1 := by
            have : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 1 < z)
            linarith
          exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hp1z))
            (mul_nonneg (mul_nonneg hz_sub.le (by positivity)) (by linarith [hp1_gt1]))
        linarith
      have hu_mem : Real.log (p₁ : ℝ) / Real.log (x : ℝ) ∈ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ) := by
        constructor
        · rw [le_div_iff₀ hlogx_pos]
          have h := Real.log_le_log (by positivity) (hz_lo.trans (by exact_mod_cast hp1z : (z : ℝ) ≤ (p₁ : ℝ)))
          rwa [Real.log_rpow hx_pos] at h
        · rw [div_le_iff₀ hlogx_pos]
          have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < p₁)) ((by exact_mod_cast hp1y : (p₁ : ℝ) ≤ y).trans hy_hi)
          rwa [Real.log_rpow hx_pos] at h
      have hφ_nn : 0 ≤ φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) + err_in := by
        have := (htpoly_bnd _ hu_mem).1
        have : 0 < 1 - Real.log (p₁ : ℝ) / Real.log (x : ℝ) := by linarith [hu_mem.2]
        dsimp [φ_out]; positivity
      calc _ ≤ (1 / ((p₁ : ℝ) - 1)) * ((1 + 1 / (y : ℝ)) * (φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) + err_in)) :=
            mul_le_mul_of_nonneg_left (hinner p₁ hp₁) (div_nonneg zero_le_one (by linarith [hp1_gt1]))
        _ ≤ ((1 + 1 / ((z : ℝ) - 1)) * (1 / (p₁ : ℝ))) *
              ((1 + 1 / (y : ℝ)) * (φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) + err_in)) :=
            mul_le_mul_of_nonneg_right hinv1 (mul_nonneg (by positivity) hφ_nn)
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu_lo : 1 / 10 ≤ Real.log (z : ℝ) / Real.log (x : ℝ) := by
    rw [le_div_iff₀ hlogx_pos]
    have h := Real.log_le_log (by positivity) hz_lo
    rwa [Real.log_rpow hx_pos] at h
  have hu_hi : Real.log (y : ℝ) / Real.log (x : ℝ) ≤ 1 / 3 := by
    rw [div_le_iff₀ hlogx_pos]
    have h := Real.log_le_log (by exact_mod_cast hy_pos) hy_hi
    rwa [Real.log_rpow hx_pos] at h
  have hΦ_out_deriv : ∀ u ∈ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ), HasDerivAt Φ_out (φ_out u / u) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have h1u0 : 1 - u ≠ 0 := by linarith [hu.2]
    have d1 := (Real.hasDerivAt_log hu0).const_mul (47 / 60 : ℝ)
    have d_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have d2 := ((Real.hasDerivAt_log h1u0).comp u d_sub).const_mul (256 / 15 : ℝ)
    have d3 := (hasDerivAt_id u).const_mul (297 / 20 : ℝ)
    have d4 := ((hasDerivAt_id u).pow 2).const_mul (477 / 40 : ℝ)
    have d5 := ((hasDerivAt_id u).pow 3).const_mul (243 / 60 : ℝ)
    have d6 := ((hasDerivAt_id u).pow 4).const_mul (243 / 20 : ℝ)
    refine (((((d1.add d2).add d3).add d4).sub d5).add d6).congr_deriv ?_
    dsimp [φ_out, tpoly]
    field_simp [hu0, h1u0]; ring
  have hφ_out_lip : ∀ u₁ ∈ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ), ∀ u₂ ∈ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ),
      |φ_out u₁ - φ_out u₂| ≤ 36 * |u₁ - u₂| := by
    let φ_out' : ℝ → ℝ := fun u =>
      let t := 1 - 3 * u
      ((-3 * (1 - t + t ^ 2 - t ^ 3 + t ^ 4)) * (1 - u) + tpoly u) / (1 - u) ^ 2
    have hderiv_φ : ∀ u ∈ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ), HasDerivAt φ_out (φ_out' u) u := by
      intro u hu
      have h1u0 : 1 - u ≠ 0 := by linarith [hu.2]
      have ht_d : HasDerivAt (fun x : ℝ => 1 - 3 * x) (-3) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul 3)).congr_deriv (by ring)
      have hp_d : HasDerivAt tpoly (-3 * (1 - (1 - 3 * u) + (1 - 3 * u) ^ 2 - (1 - 3 * u) ^ 3 + (1 - 3 * u) ^ 4)) u := by
        have p1 := ht_d
        have p2 := (ht_d.pow 2).div_const 2
        have p3 := (ht_d.pow 3).div_const 3
        have p4 := (ht_d.pow 4).div_const 4
        have p5 := (ht_d.pow 5).div_const 5
        refine ((((p1.sub p2).add p3).sub p4).add p5).congr_deriv ?_
        ring
      have hden_d : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      refine (hp_d.div hden_d h1u0).congr_deriv ?_
      dsimp [φ_out']
      field_simp [h1u0]; ring
    have hderiv_bnd : ∀ u ∈ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ), |φ_out' u| ≤ 36 := by
      intro u hu
      let t : ℝ := 1 - 3 * u
      have ht0 : 0 ≤ t := by dsimp [t]; linarith [hu.2]
      have ht1 : t ≤ 1 := by dsimp [t]; linarith [hu.1]
      have hsum_bnd : |1 - t + t ^ 2 - t ^ 3 + t ^ 4| ≤ 5 := by
        have h1d := abs_add_le (1 - t + t ^ 2 - t ^ 3) (t ^ 4)
        have h1c := abs_sub_le (1 - t + t ^ 2) 0 (t ^ 3)
        have h1b := abs_add_le (1 - t) (t ^ 2)
        have h1a := abs_sub_le (1 : ℝ) 0 t
        simp only [sub_zero, zero_sub, abs_neg, abs_one, abs_pow] at h1a h1b h1c h1d
        have hp_le1 : ∀ k : ℕ, t ^ k ≤ 1 := fun k => pow_le_one₀ ht0 ht1
        rw [abs_of_nonneg ht0] at h1a h1b h1c h1d
        linarith only [h1a, h1b, h1c, h1d, ht0, ht1, hp_le1 2, hp_le1 3, hp_le1 4]
      have hp_bnd : |tpoly u| ≤ 1 := by
        have hb := htpoly_bnd u hu
        rw [abs_of_nonneg hb.1]; exact hb.2
      have h1u_bnd : 2 / 3 ≤ 1 - u ∧ 1 - u ≤ 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hnum : |(-3 * (1 - t + t ^ 2 - t ^ 3 + t ^ 4)) * (1 - u) + tpoly u| ≤ 16 := by
        have hmul : |(-3 * (1 - t + t ^ 2 - t ^ 3 + t ^ 4)) * (1 - u)| ≤ 3 * 5 * 1 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (by linarith [h1u_bnd.1] : 0 ≤ 1 - u)]
          have ha_nn : 0 ≤ |1 - t + t ^ 2 - t ^ 3 + t ^ 4| := abs_nonneg _
          nlinarith only [hsum_bnd, h1u_bnd.1, h1u_bnd.2, ha_nn]
        calc |(-3 * (1 - t + t ^ 2 - t ^ 3 + t ^ 4)) * (1 - u) + tpoly u|
            ≤ |(-3 * (1 - t + t ^ 2 - t ^ 3 + t ^ 4)) * (1 - u)| + |tpoly u| := abs_add_le _ _
          _ ≤ 3 * 5 * 1 + 1 := add_le_add hmul hp_bnd
          _ = 16 := by norm_num
      have hden : (4 / 9 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith [h1u_bnd.1]
      dsimp [φ_out']
      rw [abs_div, abs_of_pos (by linarith [h1u_bnd.1] : 0 < (1 - u) ^ 2)]
      calc _ ≤ 16 / (4 / 9 : ℝ) := div_le_div₀ (by norm_num) hnum (by norm_num) hden
        _ = 36 := by norm_num
    intro u₁ hu₁ u₂ hu₂
    rcases le_total u₁ u₂ with h12 | h21
    · rcases eq_or_lt_of_le h12 with rfl | hlt
      · simp
      · have hcont : ContinuousOn φ_out (Set.Icc u₁ u₂) := fun w hw =>
          (hderiv_φ w ⟨hu₁.1.trans hw.1, hw.2.trans hu₂.2⟩).continuousAt.continuousWithinAt
        have hdiff : ∀ w ∈ Set.Ioo u₁ u₂, HasDerivAt φ_out (φ_out' w) w := fun w hw =>
          hderiv_φ w ⟨hu₁.1.trans hw.1.le, hw.2.le.trans hu₂.2⟩
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ_out φ_out' hlt hcont hdiff
        have hc_bnd := hderiv_bnd c ⟨hu₁.1.trans hc.1.le, hc.2.le.trans hu₂.2⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
        rw [show φ_out u₁ - φ_out u₂ = - (φ_out' c * (u₂ - u₁)) by linarith, abs_neg, abs_mul,
          abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr h12)]
        exact mul_le_mul_of_nonneg_right hc_bnd (sub_nonneg.mpr h12)
    · rcases eq_or_lt_of_le h21 with rfl | hlt
      · simp
      · have hcont : ContinuousOn φ_out (Set.Icc u₂ u₁) := fun w hw =>
          (hderiv_φ w ⟨hu₂.1.trans hw.1, hw.2.trans hu₁.2⟩).continuousAt.continuousWithinAt
        have hdiff : ∀ w ∈ Set.Ioo u₂ u₁, HasDerivAt φ_out (φ_out' w) w := fun w hw =>
          hderiv_φ w ⟨hu₂.1.trans hw.1.le, hw.2.le.trans hu₁.2⟩
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ_out φ_out' hlt hcont hdiff
        have hc_bnd := hderiv_bnd c ⟨hu₂.1.trans hc.1.le, hc.2.le.trans hu₁.2⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
        have heq : φ_out u₁ - φ_out u₂ = φ_out' c * (u₁ - u₂) := by linarith
        rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr h21)]
        exact mul_le_mul_of_nonneg_right hc_bnd (sub_nonneg.mpr h21)
  have houter := mertens_weighted_sum_le_integral z y x hz3 hzy (by exact_mod_cast (by omega : 2 ≤ x)) hy_x
    φ_out Φ_out 36 2 (by norm_num) (by norm_num)
    (fun u hu => by
      have hm : u ∈ Set.Icc (1 / 10 : ℝ) (1 / 3 : ℝ) := ⟨hu_lo.trans hu.1, hu.2.trans hu_hi⟩
      have hb := htpoly_bnd u hm
      have h1u : 2 / 3 ≤ 1 - u := by linarith [hm.2]
      dsimp [φ_out]
      exact ⟨div_nonneg hb.1 (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩)
    (fun u₁ hu₁ u₂ hu₂ => hφ_out_lip u₁ ⟨hu_lo.trans hu₁.1, hu₁.2.trans hu_hi⟩
      u₂ ⟨hu_lo.trans hu₂.1, hu₂.2.trans hu_hi⟩)
    (fun u hu => hΦ_out_deriv u ⟨hu_lo.trans hu.1, hu.2.trans hu_hi⟩) C_M hCM_pos hCM
  have hΦ_out_inc := monotone_of_hasDerivAt_nonneg hΦ_out_deriv fun u hu => by
    have hb := (htpoly_bnd u hu).1
    have hu_pos : 0 < u := by linarith [hu.1]
    have h1u_pos : 0 < 1 - u := by linarith [hu.2]
    dsimp [φ_out]; positivity
  have hzy_log : Real.log (z : ℝ) / Real.log (x : ℝ) ≤ Real.log (y : ℝ) / Real.log (x : ℝ) :=
    div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hzy)) hlogx_pos.le
  have hΦ_out_bnd : Φ_out (Real.log (y : ℝ) / Real.log (x : ℝ)) - Φ_out (Real.log (z : ℝ) / Real.log (x : ℝ)) ≤
      Φ_out (1 / 3 : ℝ) - Φ_out (1 / 10 : ℝ) := by
    have ha := hΦ_out_inc le_rfl hu_lo (hzy_log.trans hu_hi)
    have hb := hΦ_out_inc (hu_lo.trans hzy_log) hu_hi le_rfl
    linarith
  have hΦ_out_eval : Φ_out (1 / 3 : ℝ) - Φ_out (1 / 10 : ℝ) = chen10_c3 := by
    dsimp [Φ_out]
    unfold chen10_c3
    have h1 : Real.log (1 / 3 : ℝ) - Real.log (1 / 10 : ℝ) = Real.log (10 / 3 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log (1 - (1 / 3 : ℝ)) - Real.log (1 - (1 / 10 : ℝ)) = -Real.log (27 / 20 : ℝ) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have : (1 - (1 / 3 : ℝ)) / (1 - (1 / 10 : ℝ)) = (27 / 20 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    have hlin : (47 / 60 : ℝ) * Real.log (1 / 3) + (256 / 15 : ℝ) * Real.log (1 - 1 / 3) +
          (297 / 20 : ℝ) * (1 / 3) + (477 / 40 : ℝ) * (1 / 3) ^ 2 - (243 / 60 : ℝ) * (1 / 3) ^ 3 +
          (243 / 20 : ℝ) * (1 / 3) ^ 4 -
        ((47 / 60 : ℝ) * Real.log (1 / 10) + (256 / 15 : ℝ) * Real.log (1 - 1 / 10) +
          (297 / 20 : ℝ) * (1 / 10) + (477 / 40 : ℝ) * (1 / 10) ^ 2 - (243 / 60 : ℝ) * (1 / 10) ^ 3 +
          (243 / 20 : ℝ) * (1 / 10) ^ 4) =
        (47 / 60 : ℝ) * (Real.log (1 / 3) - Real.log (1 / 10)) +
          (256 / 15 : ℝ) * (Real.log (1 - 1 / 3) - Real.log (1 - 1 / 10)) + (934717 / 200000 : ℝ) := by
      ring
    rw [hlin, h1, h2]; ring
  have hsum_inv : ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime, (1 / (p₁ : ℝ)) ≤ 3 := by
    have hbm := mertens_weighted_sum_le_integral z y x hz3 hzy (by exact_mod_cast (by omega : 2 ≤ x)) hy_x
      (fun _ => 1) Real.log 0 1 (by norm_num) (by norm_num)
      (fun _ _ => ⟨by norm_num, by norm_num⟩)
      (fun _ _ _ _ => by norm_num)
      (fun u hu => by
        have hu_pos : 0 < u := by linarith [hu_lo.trans hu.1]
        simpa [one_div] using Real.hasDerivAt_log hu_pos.ne')
      C_M hCM_pos hCM
    have hlog_bnd : Real.log (Real.log (y : ℝ) / Real.log (x : ℝ)) - Real.log (Real.log (z : ℝ) / Real.log (x : ℝ)) ≤
        Real.log (10 / 3 : ℝ) := by
      have h1 : Real.log (Real.log (y : ℝ) / Real.log (x : ℝ)) ≤ Real.log (1 / 3 : ℝ) :=
        Real.log_le_log (by linarith [hu_lo.trans hzy_log]) hu_hi
      have h2 : Real.log (1 / 10 : ℝ) ≤ Real.log (Real.log (z : ℝ) / Real.log (x : ℝ)) :=
        Real.log_le_log (by norm_num) hu_lo
      have heq : Real.log (1 / 3 : ℝ) - Real.log (1 / 10 : ℝ) = Real.log (10 / 3 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      linarith
    have hlog10_3 : Real.log (10 / 3 : ℝ) ≤ 2 := by
      have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h1 : (10 / 3 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [hexp1]
      calc Real.log (10 / 3 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h1
        _ = 2 := Real.log_exp 2
    have hcm1 : ((3 * C_M + 2) * (1 + 0)) / Real.log (z : ℝ) ≤ 1 := by
      have hzlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have h1 : 3 * C_M + 2 ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hlogz1.le
      have h2 : (3 * C_M + 2) * (1 + 0) ≤ Real.log (z : ℝ) := by linarith
      exact (div_le_one hzlog).mpr h2
    linarith
  have houter_le :
      ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
          (1 / (p₁ : ℝ)) * φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) +
        err_in * ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime, (1 / (p₁ : ℝ)) ≤
      chen10_c3 + ε / 4 := by
    have houter_eq :
        ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
            (1 / (p₁ : ℝ)) * φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) =
          ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
            φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) / (p₁ : ℝ) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hzlog : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hylog : 0 < Real.log ((y + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y + 1))
    have h_eo : ((3 * C_M + 2) * (2 + 36)) / Real.log (z : ℝ) ≤ ε / 8 := by
      rw [div_le_div_iff₀ hzlog (by norm_num)]
      have hlt : 1000 * (3 * C_M + 2) * 40 / ε ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hlogz1.le
      rw [div_le_iff₀ hε] at hlt
      nlinarith [hCM_pos]
    have h_ei : err_in * 3 ≤ ε / 8 := by
      dsimp [err_in]
      have h1 : 3 * ((3 * C_M + 2) * (3 + 9)) / Real.log ((y + 1 : ℕ) : ℝ) ≤ ε / 8 := by
        rw [div_le_div_iff₀ hylog (by norm_num)]
        have hlt : 1000 * (3 * C_M + 2) * 15 / ε ≤ Real.log ((y + 1 : ℕ) : ℝ) := hlogy1.le
        rw [div_le_iff₀ hε] at hlt
        nlinarith [hCM_pos]
      linarith [show ((3 * C_M + 2) * (3 + 9)) / Real.log ((y + 1 : ℕ) : ℝ) * 3 =
          3 * ((3 * C_M + 2) * (3 + 9)) / Real.log ((y + 1 : ℕ) : ℝ) by ring]
    have h2 : err_in * ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime, (1 / (p₁ : ℝ)) ≤ err_in * 3 :=
      mul_le_mul_of_nonneg_left hsum_inv herr_in_nn
    rw [houter_eq]
    linarith [houter, hΦ_out_bnd, hΦ_out_eval]
  have hpre : (1 + 1 / (y : ℝ)) * (1 + 1 / ((z : ℝ) - 1)) * (chen10_c3 + ε / 4) ≤ chen10_c3 + ε := by
    have hc3_nn : 0 ≤ chen10_c3 := by
      have h1 : 0 ≤ Φ_out (1 / 3 : ℝ) - Φ_out (1 / 10 : ℝ) :=
        sub_nonneg.mpr (hΦ_out_inc le_rfl (by norm_num) le_rfl)
      linarith [hΦ_out_eval]
    have hc3_le7 : chen10_c3 ≤ 7 := by
      unfold chen10_c3
      have hlog10_3' : Real.log (10 / 3 : ℝ) ≤ 2 := by
        have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h1 : (10 / 3 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [hexp1]
        exact (Real.log_le_log (by norm_num) h1).trans_eq (Real.log_exp 2)
      have hlog27 : 0 ≤ Real.log (27 / 20 : ℝ) := Real.log_nonneg (by norm_num)
      linarith
    have hyz : (z : ℝ) - 1 ≤ (y : ℝ) := by
      have : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hzy
      linarith
    have hz100 : (100 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hzx)
    have hz1_pos : 0 < (z : ℝ) - 1 := by linarith
    have h1y : 1 + 1 / (y : ℝ) ≤ 1 + 1 / ((z : ℝ) - 1) := add_le_add
        le_rfl (one_div_le_one_div_of_le hz1_pos hyz)
    have hzd_big : 4 * (chen10_c3 + 2) / ε ≤ (z : ℝ) - 1 := by
      have h1 : (⌈4 * (chen10_c3 + 2) / ε⌉₊ : ℕ) + 1 ≤ z :=
        Nat.add_le_of_le_sub (by omega : 1 ≤ z) (by
          have := le_trans (le_max_left (⌈4 * (chen10_c3 + 2) / ε⌉₊ + 10) 100) hzx
          omega)
      have h2 : (⌈4 * (chen10_c3 + 2) / ε⌉₊ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (4 * (chen10_c3 + 2) / ε)]
    have hz1_ge : 1 / ((z : ℝ) - 1) ≤ min (ε / (4 * (chen10_c3 + 2))) (1 / 2) := by
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ hz1_pos (by positivity)]
        rw [div_le_iff₀ hε] at hzd_big; linarith
      · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hinv_le : 1 / ((z : ℝ) - 1) ≤ ε / (4 * (chen10_c3 + 2)) := hz1_ge.trans (min_le_left _ _)
    have hinv_half : 1 / ((z : ℝ) - 1) ≤ 1 / 2 := hz1_ge.trans (min_le_right _ _)
    have hsq : (1 + 1 / ((z : ℝ) - 1)) ^ 2 ≤ 1 + 3 / ((z : ℝ) - 1) := by
      have hinv0 : 0 ≤ 1 / ((z : ℝ) - 1) := by positivity
      have hsq_le : (1 / ((z : ℝ) - 1)) * (1 / ((z : ℝ) - 1)) ≤ (1 / 2 : ℝ) * (1 / ((z : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hinv_half hinv0
      have hexp : (1 + 1 / ((z : ℝ) - 1)) ^ 2 =
          1 + 2 * (1 / ((z : ℝ) - 1)) + (1 / ((z : ℝ) - 1)) * (1 / ((z : ℝ) - 1)) := by ring
      have h3eq : 3 / ((z : ℝ) - 1) = 3 * (1 / ((z : ℝ) - 1)) := by ring
      rw [hexp, h3eq]
      linarith only [hinv0, hsq_le]
    have hprod_le : (1 + 1 / (y : ℝ)) * (1 + 1 / ((z : ℝ) - 1)) ≤ 1 + 3 / ((z : ℝ) - 1) := by
      have hpos1 : 0 ≤ 1 + 1 / ((z : ℝ) - 1) := by positivity
      have h1 : (1 + 1 / (y : ℝ)) * (1 + 1 / ((z : ℝ) - 1)) ≤ (1 + 1 / ((z : ℝ) - 1)) ^ 2 := by
        nlinarith only [h1y, hpos1]
      exact h1.trans hsq
    have h3c : 3 / ((z : ℝ) - 1) * (chen10_c3 + ε / 4) ≤ 3 * ε / 4 := by
      by_cases hbig : ε / 4 ≤ 2
      · calc 3 / ((z : ℝ) - 1) * (chen10_c3 + ε / 4)
            ≤ 3 * (1 / ((z : ℝ) - 1)) * (chen10_c3 + 2) := by
              rw [show 3 / ((z : ℝ) - 1) = 3 * (1 / ((z : ℝ) - 1)) by ring]
              gcongr
          _ ≤ 3 * (ε / (4 * (chen10_c3 + 2))) * (chen10_c3 + 2) := by gcongr
          _ = 3 * ε / 4 := by field_simp [(by linarith : chen10_c3 + 2 ≠ 0)]
      · push Not at hbig
        have hz99 : 1 / ((z : ℝ) - 1) ≤ 1 / 99 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h3a : (3 / ((z : ℝ) - 1)) * chen10_c3 ≤ (74 / 100 : ℝ) * ε := by
          have h1 : (3 / ((z : ℝ) - 1)) * chen10_c3 ≤
              3 * (ε / (4 * (chen10_c3 + 2))) * chen10_c3 := by
            rw [show 3 / ((z : ℝ) - 1) = 3 * (1 / ((z : ℝ) - 1)) by ring]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hc3_nn
          have h2 : 3 * (ε / (4 * (chen10_c3 + 2))) * chen10_c3 =
              (3 * chen10_c3 / (4 * (chen10_c3 + 2))) * ε := by ring
          have h3 : 3 * chen10_c3 / (4 * (chen10_c3 + 2)) ≤ 74 / 100 := by
            rw [div_le_iff₀ (by linarith)]
            linarith only [hc3_le7]
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right h3 hε.le)
        have h3b : (3 / ((z : ℝ) - 1)) * (ε / 4) ≤ (1 / 100 : ℝ) * ε := by
          calc (3 / ((z : ℝ) - 1)) * (ε / 4)
              = 3 * (1 / ((z : ℝ) - 1)) * (ε / 4) := by ring
            _ ≤ 3 * (1 / 99) * (ε / 4) := by gcongr
            _ ≤ (1 / 100 : ℝ) * ε := by linarith only [hε]
        linarith only [h3a, h3b, show 3 / ((z : ℝ) - 1) * (chen10_c3 + ε / 4) =
          (3 / ((z : ℝ) - 1)) * chen10_c3 + (3 / ((z : ℝ) - 1)) * (ε / 4) by ring]
    calc (1 + 1 / (y : ℝ)) * (1 + 1 / ((z : ℝ) - 1)) * (chen10_c3 + ε / 4)
        ≤ (1 + 3 / ((z : ℝ) - 1)) * (chen10_c3 + ε / 4) :=
          mul_le_mul_of_nonneg_right hprod_le (by linarith)
      _ = chen10_c3 + ε / 4 + 3 / ((z : ℝ) - 1) * (chen10_c3 + ε / 4) := by ring
      _ ≤ chen10_c3 + ε := by linarith
  have hfinal_nn : 0 ≤ chen10_c3 + ε / 4 := by
    have : 0 ≤ Φ_out (1 / 3 : ℝ) - Φ_out (1 / 10 : ℝ) :=
      sub_nonneg.mpr (hΦ_out_inc le_rfl (by norm_num) le_rfl)
    linarith [hΦ_out_eval]
  have hz_sub_nn : 0 ≤ (z : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    linarith
  have hmul : (1 + 1 / (y : ℝ)) * (1 + 1 / ((z : ℝ) - 1)) *
      (∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime,
          (1 / (p₁ : ℝ)) * φ_out (Real.log (p₁ : ℝ) / Real.log (x : ℝ)) +
        err_in * ∑ p₁ ∈ (Finset.Icc z y).filter Nat.Prime, (1 / (p₁ : ℝ))) ≤
      (1 + 1 / (y : ℝ)) * (1 + 1 / ((z : ℝ) - 1)) * (chen10_c3 + ε / 4) :=
    mul_le_mul_of_nonneg_left houter_le
      (mul_nonneg (by positivity) (add_nonneg zero_le_one (one_div_nonneg.mpr hz_sub_nn)))
  linarith

end Section2Chen10

end DraftStage1
