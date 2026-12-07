# Lean 4.36 Formalization Guide

This directory contains all **18 clean, self-contained, readable Lean 4.36 proof modules** for `Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf` (the forced-three Chen prime pairs exceptional-set bound $O(X^{1 - 10^{-4}})$ under GRH).

## Verification Summary

- **Toolchain:** Lean `4.36.0` with pinned `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Upstream Baseline:** `CGandGameEngineLearner/goldbach-proofs` commit `23bf681cc35a73951b23e4b2a6fa753f536b5881`
- **Sorry / Guard Status:** `0 sorry`, `0 admit`, `0` custom `axiom`, `0` static guard issues across all 18 modules (`6,779,300 B` / `6.465 MiB` readable source; `4,734,199 B` / `4.515 MiB` kernel-reachable closure with `4,928` kernel constants and `1,012` top-level source declarations)
- **Kernel Axiom Audit:**
  ```lean
  #print axioms Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf
  -- 'Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

## External Dependencies (from `goldbach-proofs` baseline)

Aside from `Mathlib` and the two roots (`Main`, `Statements`) of the pinned upstream `GRH` library (`Migrated/lsernau/grh-lean/grh_show_term`), the 18 modules depend on **8 verified community modules** (7 direct + 1 transitive):
- `Conjectures.Goldbach.GrhProgressionError` (explicitly conditional on GRH; discharged in `Task73ba2e7b574_base.lean:L24938` via `Main.LFunction_eq_zero_re`)
- `Conjectures.Goldbach.AnalyticLargeSieve` (used for `parseval`)
- `Conjectures.Goldbach.FareyInitialSieveLower`
- `Conjectures.Goldbach.UnconditionalMinorFiveSixths`
- `Conjectures.Cuts.Task1a7e94ca94d6edbbbfe77fd8` (imported in headers, not invoked by `chen_goldbach_final`)
- `Conjectures.Cuts.Taske501a766669a89fff4ee44e7`
- `Conjectures.Cuts.Taske724d7d203de1af512de02c5` (transitively imports `Conjectures.Goldbach.RoughFifthMass`)

## Four-Block Module Dependency Order

1. **Block A1 — Unconditional Minor Arcs (`0.963 MiB` pruned, 222 decls):**
   `Task73ba2e7b574_base.lean`
2. **Block A2 — Compact Cramér Model & Stage 1–2 ($G_2$) (`1.483 MiB` pruned, 429 decls):**
   `DraftChen10.lean` → `DraftChen10Stage1.lean` → `DraftChenCramer.lean` → `DraftChenMain.lean` → `DraftChenTail.lean` → `DraftChenStep4.lean` → `DraftChenStage2.lean`
3. **Block A3 — Stage-2 GRH Major Arcs & $M_3$/Tail Fourier (`1.134 MiB` pruned, 193 decls):**
   `DraftChenStage2C.lean` → `DraftChenStage2D.lean` → `DraftChenStage2E.lean` → `DraftChenStage3.lean`
4. **Block A4 — Interface Instantiation, Sharp Brun Margin & Dyadic Chaining (`0.935 MiB` pruned, 168 decls):**
   `ChenBridgeImpl.lean` → `DraftChenFinal1.lean` → `DraftChenFinal2.lean` → `DraftChenFinalBrun.lean` → `DraftChenFinal3.lean` → `Task73ba2e7b574babbaab3c31cf.lean`

## How to Reproduce the Lean Build

```bash
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git
cd goldbach-proofs
git checkout 23bf681cc35a73951b23e4b2a6fa753f536b5881

# Copy the 18 modules into lean/Conjectures/Cuts/
cp /path/to/chen-forced-three-lean4/lean/Conjectures/Cuts/*.lean lean/Conjectures/Cuts/

# Build and audit axioms
cd lean
LEAN_NUM_THREADS=2 lake build Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf
lake env lean --stdin <<'EOF'
import Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf
#print axioms Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf
EOF
```

See [`metadata/ARCHIVE_MANIFEST.md`](metadata/ARCHIVE_MANIFEST.md) for SHA256 checksums and [`metadata/SchemeA_Prerequisite_Statements.md`](metadata/SchemeA_Prerequisite_Statements.md) for clean reusable interface declarations of Blocks A1–A4.
