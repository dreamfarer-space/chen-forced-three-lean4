# 方案 A：四块均衡自然拆分 — 3 个前置模块纯 Lean 语句声明清单（本地备用，勿直接贴入公开讨论）

> 本文件按 `DraftChen*` / `Task73ba2e7b574_base` 现有真实依赖边界提取，汇总 3 个前置命题模块的核心公开接口与纯 Lean 语句签名（`sorry`-free 完整实现已本地留档；每块经内核闭合裁剪后均在 `0.935–1.483 MiB` 之间，社区依赖闭包 `8–11 ≤ 16`）。

---

## 前置模块 1（A1）：次弧 Rosser Type-II 与模 18 双线性核心
- **源码对应**：`Task73ba2e7b574_base.lean`（内核裁剪后 **1,009,347 B / 0.963 MiB**，222 顶层声明，社区依赖闭包 **8**）
- **数学用途**：为 `q ≡ c (mod 18)`（`c ∈ {1,5,11,13,17}`）上的线性/Rosser/Brun 加权素数和提供非主弧幂次省指数和上界，涵盖 Type-I/Type-II 条带双线性、von Mangoldt 次弧、筛化素数和、模 18 `Case A / Case A (-2)` 及切换尾项 `S2` / `S3`。
- **最小依赖头**：
```lean
import Mathlib
import Statements
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Cuts.Taske501a766669a89fff4ee44e7
import Conjectures.Cuts.Task1a7e94ca94d6edbbbfe77fd8
import Main
```
- **核心对外接口（`Task73ba2e7b574_base_proof.Section3MinorArcs`）**：
```lean
-- 1) 筛化素数加权次弧指数和界
theorem minor_arc_sieved_prime_sum (K_max : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ (D_ros D_b P₁ L_low U_hi c : ℕ)
      (use_p1 : Bool) (activeStep : ℕ → Bool) (cap : ℕ → ℕ)
      (P1_set B_set P_prime_set : Finset ℕ) (w_b sign_ros : ℕ → ℝ) (α : ℝ),
      ¬ IsMajorArc X α → c ∈ R18 →
      L_cut X ≤ L_low → L_low ≤ U_hi → U_hi ≤ 2 * X →
      0 < D_ros → 0 < D_b → 5 ≤ P₁ →
      (D_ros : ℝ) ≤ 2 * (2 * X : ℝ) ^ (496 / 1000 : ℝ) →
      (D_b : ℝ) ≤ (2 * X : ℝ) ^ (16 / 10000 : ℝ) →
      (if use_p1 = true then
          ∀ p₁ ∈ P1_set, Nat.Prime p₁ ∧ P₁ ≤ p₁ ∧ p₁ ≤ min D_ros (P_cut_chen X)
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
        s.card ≤ K_max ∧ capacity id (cap p₁) 1 (s.sort (fun x1 x2 => x1 ≥ x2))) →
      ‖∑ q ∈ Finset.Ioc L_low U_hi,
          if Nat.Prime q ∧ Nat.ModEq 18 q c then
            (rosserSieveVal use_p1 activeStep cap P1_set B_set P_prime_set w_b sign_ros (q + 2) : ℂ) *
              Ex (α * (q : ℝ))
          else 0‖ ≤ (X : ℝ) ^ (1 - 52 / 1000000 : ℝ)

-- 2) 模 18 `Case A (-2)` 双线性次弧界（以及 `minor_arc_bilinear_mod18_caseA`）
theorem minor_arc_bilinear_mod18_caseA_minusTwo (K_max : ℕ) : ∀ᶠ X : ℕ in atTop, ...

-- 3) 切换尾项 `S₂` 与 `S₃`（Rosser 上界 × Brun 上界权重）次弧指数和界
theorem minor_arc_S2_tail_switched_bound :
    ∃ (K₀ : ℕ) (Cfin : ℝ), 100 ≤ K₀ ∧ 0 < Cfin ∧
      ∀ᶠ X : ℕ in atTop,
        ∀ (P₁ D_ros D_b wM3 : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
          (P : ι → Finset ℕ) (r : ι → ℕ),
          P₁ = chen10_P1 (2 * X) → wM3 = chen10_wM3 (2 * X) →
          D_ros = chen10_D (2 * X) → D_b = chen10_Db (2 * X) →
          (∀ j, ∀ p ∈ P j, Nat.Prime p ∧ 5 ≤ p ∧ p < P₁ ∧ 5 ≤ p) →
          Pairwise (fun j k => Disjoint (P j) (P k)) →
          (∀ f ∈ ErdosStraus.BrunHooley.choices P (fun j => 2 * r j + 1),
            (ErdosStraus.BrunHooley.selectedProduct f : ℝ) ≤ Cfin * (P₁ : ℝ) ^ 34) →
          ∀ (L_low U_hi c : ℕ) (α : ℝ),
            ¬ IsMajorArc X α → c ∈ R18 → L_cut X ≤ L_low → L_low ≤ U_hi → U_hi ≤ 2 * X →
            ‖∑ p ∈ Finset.Ioc L_low U_hi, ...‖ ≤ (X : ℝ) ^ (1 - 56 / 1000000 : ℝ)

theorem minor_arc_S3_switched_bound :
    ∃ (K₀ : ℕ) (Cfin : ℝ), 100 ≤ K₀ ∧ 0 < Cfin ∧
      ∀ᶠ X : ℕ in atTop, ... ≤ (X : ℝ) ^ (1 - 56 / 1000000 : ℝ)
```

---

## 前置模块 2（A2）：Compact Cramér 模型、尾部筛与 Stage 1–2 ($G_2$) Fourier 转移
- **源码对应**：`DraftChen10Stage1` → `DraftChenCramer` → `DraftChenMain` → `DraftChenTail` → `DraftChenStep4` → `DraftChenStage2`（内核裁剪后 **1,555,082 B / 1.483 MiB**，429 顶层声明，社区依赖闭包 **8**）
- **数学用途**：定义强迫三因子陈素数指示加权 `F_chen`、紧致 Cramér 模型 `pairModel`（及参数接口结构 `ChenGrhInputs`、`Step4ExtraInputs`）；在 `ChenGrhInputs` 与 `Step4ExtraInputs` 下证明冰冻测试模型上的稠密转移 `cramer_on_frozen_test`、第一层与 `G₂` 的 Fourier 误差界。
- **最小依赖头**：
```lean
import Mathlib
import Main
import Conjectures.Goldbach.AnalyticLargeSieve
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.FareyInitialSieveLower
import Conjectures.Goldbach.UnconditionalMinorFiveSixths
import Conjectures.Cuts.Taske724d7d203de1af512de02c5
import Conjectures.Cuts.Taske501a766669a89fff4ee44e7
import Conjectures.Cuts.Task1a7e94ca94d6edbbbfe77fd8
```
- **核心公开定义与定理签名（`CompactCramer` 命名空间）**：
```lean
def chenStar (p : ℕ) : Prop :=
  3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p + 2 ∧
    ((p + 2) / if 3 ∣ p + 2 then 3 else 1).primeFactorsList.length ≤ 2

def R18 : Finset ℕ := {1, 5, 11, 13, 17}
noncomputable def winLo (N : ℕ) : ℕ := Nat.floor ((2 * (N : ℝ)) ^ (99 / 100 : ℝ))
noncomputable def winI (N : ℕ) : Finset ℕ := Finset.Ioc (winLo N) (2 * N)
noncomputable def boxConv (N : ℕ) (f g : ℕ → ℝ) (n : ℕ) : ℝ := ...
noncomputable def realFourier (I : Finset ℕ) (f : ℕ → ℝ) (θ : ℝ) : ℂ := ...
noncomputable def pairModel (N c p : ℕ) : ℝ := ...
noncomputable def F_chen (N c p : ℕ) : ℝ := ...

structure ChenGrhInputs where ...
structure Step4ExtraInputs : Type 1 where ...

theorem cramer_on_frozen_test :
    ∀ᶠ N : ℕ in atTop, ∀ (c₁ c₂ : ℕ), c₁ ∈ R18 → c₂ ∈ R18 →
      ∀ {K : ℝ}, 0 ≤ K → ∀ (h : ℕ → ℝ),
        (∀ b ∈ winI N, 0 ≤ h b ∧ h b ≤ K * pairModel N c₂ b) →
        ∃ E ⊆ Finset.Ioc N (2 * N), (E.card : ℝ) ≤ (N : ℝ) ^ (1 - 1 / 10000 : ℝ) ∧
          ∀ m ∈ Finset.Ioc N (2 * N), m ∉ E → Nat.ModEq 18 m (c₁ + c₂) →
            |boxConv N (pairModel N c₁) h m - boxConv N (smallPairModel N c₁) h m| ≤
              (1 / 10 ^ 10) * (K + 1) * (N : ℝ) * singSeries5 m

lemma stage1_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => A1_only N c p - Surr_A1_lam N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ)

lemma stage2_G2_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ (c : ℕ), c ∈ R18 →
      ∀ (w_b : ℕ → ℝ) (C_b : ℝ), 0 < C_b → (∀ d ∈ B_set N, |w_b d| ≤ C_b) →
        ∀ θ : ℝ,
          ‖realFourier (winI N) (fun p => G₂_U N c w_b p - G₂_w N c w_b p) θ‖ ≤
            C_b * (2 * (N : ℝ)) ^ (1 - 515 / 10000000 : ℝ)
```

---

## 前置模块 3（A3）：Stage 2 $A_2$ 分块误差、GRH 主弧转移与筛化 $M_3$ / 尾项 Fourier 界
- **源码对应**：`DraftChenStage2C` → `DraftChenStage2D` → `DraftChenStage2E` + `DraftChenStage3`（内核裁剪后 **1,189,215 B / 1.134 MiB**，193 顶层声明，社区依赖闭包 **9** = 8 基础 + A2）
- **数学用途**：处理双线/半素数分块 $A_2$、$\text{tailSplit}$ 与 $M_3$ 的替代函数与筛化主部，完成 GRH 主弧相移求和与非主弧界组装，导出 `stage2_M3_fourier_bound`、`stage2_tail_fourier_bound`、`stage12_cram_fourier_bound` 与 `R_main_lower_ev`。
- **最小依赖头**：`import <A2>` + 8 个基础社区模块（闭包合计 **9**）。
- **核心公开定理签名（`CompactCramer` 命名空间）**：
```lean
lemma stage2_M3_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => M3_sieved N c p - Surr_M3 N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ)

lemma stage2_tail_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => tailSplit_sieved N c p - Surr_tail N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ)

lemma stage12_cram_fourier_bound (inps : ChenGrhInputs.{0, 0}) (exps : Step4ExtraInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop, ∀ c ∈ R18, ∀ θ : ℝ,
      ‖realFourier (winI N) (fun p => A1_only N c p - S_cram N c p) θ‖ ≤
        (2 * (N : ℝ)) ^ (1 - 515 / 10000000 + 1 / 10000000 : ℝ)

lemma R_main_lower_ev (inps : ChenGrhInputs.{0, 0}) :
    ∀ᶠ N : ℕ in atTop,
      (9 / 20 : ℝ) * modelNorm5 (Y_mid N) ≤ R_main N * modelNorm5 (z_chen N - 1)
```

---

## 最终合流模块（A4）：桥接实例化与二进拼接终结 `Task73ba2e7b574babbaab3c31cf`
- **源码对应**：`ChenBridgeImpl` → `DraftChenFinal1` → `DraftChenFinal2` → `DraftChenFinalBrun` → `DraftChenFinal3` → `Task73ba2e7b574babbaab3c31cf`（内核裁剪后 **980,555 B / 0.935 MiB**，168 顶层声明，社区依赖闭包 **11** = 8 基础 + A1 + A2 + A3）
- **核心任务**：实例化 `chenGrhInputs_impl : ChenGrhInputs` 与 `step4ExtraInputs_impl : Step4ExtraInputs`（依赖 `Main` 与 A1），结合 A2/A3 与中段精密 Brun 误差、二进拼接即直接推出冻结命题 `Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf`。
