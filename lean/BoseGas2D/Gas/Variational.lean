-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.VariationalDefs
import BoseGas2D.Gas.Peierls
import BoseGas2D.Gas.GalerkinMain

/-!
# Partition functions and energies of functions

The partition function of a Schrödinger operator on the torus is compared with sums
`∑ exp(-t q(f))` over families of functions, where `q(f)` is the energy of `f`. A group `G` of
permutations of the particles restricts the functions to a symmetry class.
-/

public section

open MeasureTheory Set

namespace BoseGas2D.Gas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lower bound (Peierls).** For Lipschitz functions `ξ_a` with the symmetry `G` and the Bessel
bound `b`. -/
theorem sum_exp_energy_le_symTrace {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    (hUG : IsInvariant G U) {t : ℝ} (ht : 0 < t) {α : Type*} [Fintype α]
    (ξ : α → (ι → Plane) → ℝ) (hξ : ∀ a, ∃ C, LipschitzWith C (ξ a)) (hξp : ∀ a, IsPeriodic L (ξ a))
    (hξG : ∀ a, IsInvariant G (ξ a)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ c : α → ℝ, ∫ X in cells ι L, (∑ a, c a * ξ a X) ^ 2 ≤ b * ∑ a, c a ^ 2) :
    ∑ a, (∫ X in cells ι L, ξ a X ^ 2) *
        Real.exp (-t * (formEnergy L U (ξ a) / ∫ X in cells ι L, ξ a X ^ 2)) ≤
      b * symTrace L G U t :=
  Peierls.main hL G hU hB hUp hUG ht ξ hξ hξp hξG hb0 hb

/-- **Upper bound.** If the sums over all finite orthonormal families of functions with the symmetry
`G` that are finite sums of products are at most `C`, so is the trace. -/
theorem symTrace_le_of_forall_family {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    (hUG : IsInvariant G U) {t : ℝ} (ht : 0 < t) {C : ℝ}
    (h : ∀ (r : ℕ) (φ : Fin r → (ι → Plane) → ℝ), (∀ a, IsProductSum L (φ a)) →
      (∀ a, IsPeriodic L (φ a)) → (∀ a, IsInvariant G (φ a)) →
      (∀ a a', ∫ X in cells ι L, φ a X * φ a' X = if a = a' then 1 else 0) →
        ∑ a, Real.exp (-t * formEnergy L U (φ a)) ≤ C) :
    symTrace L G U t ≤ C :=
  Galerkin.main hL G hU hB hUp hUG ht h

end BoseGas2D.Gas
