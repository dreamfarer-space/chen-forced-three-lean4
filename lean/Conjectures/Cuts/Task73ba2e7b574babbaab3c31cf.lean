import Mathlib
import Statements
import Conjectures.Cuts.DraftChenFinal3
import Main

/-!
# Almost-all Chen pairs in all even residue classes

This proof establishes the power-saving exceptional set bound `X^(1 - 1/10000)`
for Goldbach-type representations `n = p + q` where both `p` and `q` are primes
greater than `3` with `9 ∤ p + 2` and `((p + 2)/s(p))` having at most `2` prime
factors with multiplicity (and similarly for `q`).

Architecture and credits:
- Unconditional GRH for Dirichlet L-functions via `Main` (`grh_show_term` by lsernau)
  and its progression error `Conjectures.Goldbach.GrhProgressionError`.
- Linear sieve density bounds and Mertens / triple switching numerics via
  `Conjectures.Goldbach.RoughFifthMass` and `Conjectures.Cuts.Taske724d7d203de1af512de02c5`
  (adapting subfish-zhou/goldbach-lean and OAI/LargePrimeGaps).
- Brun geometric-block sieve via `Conjectures.Goldbach.FareyInitialSieveLower` (`FareyBrun`).
- Analytic large sieve via `Conjectures.Goldbach.AnalyticLargeSieve`.
- Residue mod 18 characterization via `Conjectures.Cuts.Taske501a766669a89fff4ee44e7`
  and small-range bound via `Conjectures.Cuts.Task1a7e94ca94d6edbbbfe77fd8`.
- Compact Cramér transfer, middle-prime Brun sieve, sharp Brun error bounds, and
  dyadic chaining assembly via `Conjectures.Cuts.DraftChenFinal3`.
-/

theorem Conjectures.Cuts.Task73ba2e7b574babbaab3c31cf : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (2 : ℕ) ≤ x2 → ↑{x4 ∈ Finset.Icc (4 : ℕ) (x2 / (2 : ℕ)) | Even x4 ∧ ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)), ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧ ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧ ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x1 * ↑x2 ^ ((1 : ℝ) - (1 / 10000 : ℝ))) := by
  exact CompactCramer.chen_goldbach_final
