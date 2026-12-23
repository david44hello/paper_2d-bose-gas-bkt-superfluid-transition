-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.ContactBoundWhole

/-!
# Contact of a free arm with a regular obstacle

In two dimensions a free path that meets a regular obstacle returns to it on a logarithmic number of
scales. So the probability of a contact is the expected time near the obstacle divided by
`ℓ = log(1/ρ)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The point at the time `k h` on the segment from `a` to `z`. -/
def linePoint (j : ℕ) (a z : Plane) (k : ℕ) : Plane := a + ((k : ℝ) / (j + 1)) • (z - a)

/-- The expected time, weighted with one over the time, that a free arm from `a` to `z` spends near
the path `l`, counted from the start and from the end. -/
def occupation (ρ ε L h C : ℝ) {j : ℕ} (a z : Plane) (l : Fin (j + 2) → Plane) : ℝ :=
  ∑ k : Fin (j + 2),
    ((if ρ ^ (-1 + ε) ≤ k * h ∧ k * h ≤ 3 / 4 * ((j + 1) * h) then
        (k : ℝ)⁻¹ * Real.exp (-torusNorm L (l k - linePoint j a z k) ^ 2 / (C * (k * h))) else 0) +
      if ρ ^ (-1 + ε) ≤ (j + 1 - k) * h ∧ (j + 1 - k) * h ≤ 3 / 4 * ((j + 1) * h) then
        ((j : ℝ) + 1 - k)⁻¹ *
          Real.exp (-torusNorm L (l k - linePoint j a z k) ^ 2 / (C * ((j + 1 - k) * h))) else 0)

/-- The two parts of `occupation` are the parts for the two directions of the time. -/
private theorem occupation_eq (ρ ε L h C : ℝ) {j : ℕ} (a z : Plane) (l : Fin (j + 2) → Plane) :
    occupation ρ ε L h C a z l =
      ContactBound.halfOcc L h (ρ ^ (-1 + ε)) C j a z (ContactBound.forwardPath l) +
        ContactBound.halfOcc L h (ρ ^ (-1 + ε)) C j z a (ContactBound.backwardPath l) := by
  unfold occupation ContactBound.halfOcc
  rw [Finset.sum_add_distrib, Finset.sum_range, Finset.sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContactBound.forwardPath_val]
    rfl
  · rw [← Equiv.sum_comp Fin.revPerm fun k : Fin (j + 2) =>
      if ρ ^ (-1 + ε) ≤ ((k : ℕ) : ℝ) * h ∧ ((k : ℕ) : ℝ) * h ≤ 3 / 4 * ((j + 1) * h) then
        ((k : ℕ) : ℝ)⁻¹ * Real.exp (-torusNorm L (ContactBound.backwardPath l k -
          ContactBound.meanPoint j z a k) ^ 2 / (C * (((k : ℕ) : ℝ) * h))) else 0]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (((Fin.rev k : Fin (j + 2)) : ℕ) : ℝ) = j + 1 - (k : ℕ) := by
      rw [Fin.val_rev, show j + 2 - ((k : ℕ) + 1) = j + 1 - k by omega, Nat.cast_sub (by omega)]
      push_cast
      ring
    have h2 : ContactBound.meanPoint j z a (Fin.rev k : Fin (j + 2)) = linePoint j a z k := by
      unfold ContactBound.meanPoint linePoint
      rw [h1]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      ring
    simp only [Fin.revPerm_apply]
    rw [ContactBound.backwardPath_rev, h2, h1]

/-- **One obstacle.** -/
theorem exists_contact_bound (R c₀ C₀ : ℝ) (hR : 0 < R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε K B : ℝ, 0 < ε → ε ≤ 1 / 8 → 1 ≤ K → 1 ≤ B → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧
      ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ (L h : ℝ) (k j : ℕ), 0 < L → 0 < h → h ≤ 1 → 100 ≤ k →
        IsScale ρ L K B k ((j + 1) * h) → ∀ (a z : Plane) (l : Fin (j + 2) → Plane),
          ‖z - a‖ ≤ 6 * (L / k) → IsRegularArm ρ ε c₀ C₀ h l →
          guardRadius ρ < torusNorm L (a - l 0) → guardRadius ρ < torusNorm L (z - l (Fin.last _)) →
            armIntegral h a z ({w | Confined (10 * (L / k)) w ∧
                Contact L R w fun i => l i.castSucc}.indicator 1) ≤
              ENNReal.ofReal (heat ((j + 1) * h) (z - a) *
                (C / Real.log (1 / ρ) * occupation ρ ε L h C a z l + ρ ^ 4)) := by
  obtain ⟨C, hC, hhalf⟩ := ContactBound.exists_half_bound R c₀ C₀ hR hc₀ hC₀
  refine ⟨C, hC, fun ε K B hε hε' hK hB => ?_⟩
  obtain ⟨ρ₁, hρ₁, hρ₁', hmain⟩ := hhalf ε K B hε hε' hK hB
  refine ⟨ρ₁, hρ₁, hρ₁', fun ρ hρ hρρ L h k j hL hh hh1 hk hs a z l hz hl ha0 hz0 => ?_⟩
  obtain ⟨hlog, hbound⟩ := hmain ρ hρ hρρ
  have hδ : 0 < ((j : ℝ) + 1) * h := by positivity
  have h1 := hbound L h k j hL hh hh1 hk hs a z (ContactBound.forwardPath l) hz
    (ContactBound.forward_window hl) (ContactBound.forward_scales hl) ha0
  have h2 := hbound L h k j hL hh hh1 hk hs z a (ContactBound.backwardPath l)
    (by rwa [norm_sub_rev]) (ContactBound.backward_window hl) (ContactBound.backward_scales hl) hz0
  rw [Unfold.heat_sub_comm] at h2
  refine (ContactBound.contact_le_halves hh a z hz l).trans ((add_le_add h1 h2).trans ?_)
  have hheat := Unfold.heat_nonneg hδ (z - a)
  have ho1 := ContactBound.halfOcc_nonneg L h (ρ ^ (-1 + ε)) C j a z (ContactBound.forwardPath l)
  have ho2 := ContactBound.halfOcc_nonneg L h (ρ ^ (-1 + ε)) C j z a (ContactBound.backwardPath l)
  rw [← ENNReal.ofReal_add (mul_nonneg hheat (by positivity)) (mul_nonneg hheat (by positivity)),
    occupation_eq]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- **Escape.** A free arm between points at distance at most `6 s` rarely leaves the ball of radius
`10 s` about its start. -/
theorem exists_escape_bound : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (h s : ℝ) (j : ℕ) (a z : Plane), 0 < h →
    0 < s → ‖z - a‖ ≤ 6 * s →
      armIntegral h a z ({w : Fin (j + 1) → Plane | ¬Confined (10 * s) w}.indicator 1) ≤
        ENNReal.ofReal (C * Real.exp (-c * s ^ 2 / ((j + 1) * h)) * heat ((j + 1) * h) (z - a)) :=
  ⟨7, 4, by norm_num, by norm_num, fun _ _ _ a z hh hs hz => ContactBound.escape_le hh hs a z hz⟩

end BoseGas2D.Gas
