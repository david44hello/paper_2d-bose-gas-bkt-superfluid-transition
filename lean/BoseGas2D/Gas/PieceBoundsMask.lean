-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FlagMix

/-!
# The worst mean values and single laws of masks

The worst mean value of a nonnegative function is at most the mean value in each admitted law. If
all vertices are flagged, the mask with all edges erased is admitted, and the three functions of
Proposition 6.1 vanish there.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.PieceBounds

open Planar (Edge Dir Mask Vertex condVariance currentAffinity divergence current currentTransport
  Coins)

variable {N : ℕ}

theorem worstMean_le {p : ℝ} {F : Finset (Vertex N)} {f : Mask N → ℝ} (hf : ∀ m, 0 ≤ f m)
    {μ : Measure (Mask N)} (hμ : IsFlagLaw p F μ) : worstMean p F f ≤ ∫ m, f m ∂μ :=
  csInf_le ⟨0, by rintro x ⟨μ', _, rfl⟩; exact integral_nonneg hf⟩ ⟨μ, hμ, rfl⟩

/-- The mask with all edges erased is admitted if all vertices are flagged. -/
theorem isFlagLaw_univ [NeZero N] (p : ℝ) :
    IsFlagLaw p (Finset.univ : Finset (Vertex N)) (Measure.dirac fun _ => true) where
  prob := inferInstance
  sparse S hS := by
    have h : S = ∅ := Finset.eq_empty_of_forall_notMem fun e he => hS e he (Finset.mem_univ _)
    subst h
    simp

theorem worstMean_univ_le [NeZero N] (p : ℝ) {f : Mask N → ℝ} (hf : ∀ m, 0 ≤ f m)
    (h0 : f (fun _ => true) = 0) : worstMean p Finset.univ f ≤ 0 := by
  refine (worstMean_le hf (isFlagLaw_univ p)).trans ?_
  rw [integral_dirac, h0]

/-! ### The three functions are nonnegative -/

theorem coinMean_nonneg {M : ℕ} [NeZero N] {f : Coins N M → ℝ} (hf : ∀ l, 0 ≤ f l) :
    0 ≤ Planar.coinMean f :=
  div_nonneg (Finset.sum_nonneg fun l _ => hf l) (Nat.cast_nonneg _)

theorem condVariance_nonneg [NeZero N] (M : ℕ) (m : Mask N) : 0 ≤ condVariance M m :=
  coinMean_nonneg fun _ => sq_nonneg _

theorem currentAffinity_nonneg [NeZero N] (M : ℕ) (m : Mask N) (b b' : Vertex N) :
    0 ≤ currentAffinity M m b b' :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem eastPresent_nonneg (b : Vertex N) (m : Mask N) : 0 ≤ eastPresent b m := by
  unfold eastPresent
  split_ifs <;> norm_num

/-! ### All edges erased -/

theorem current_erased [NeZero N] {M : ℕ} (l : Coins N M) :
    current (fun _ => true) l = 0 := by
  funext e
  simp [current]

theorem divergence_zero [NeZero N] : divergence (0 : Edge N → ℤ) = 0 := by
  funext x
  simp [divergence]

theorem condVariance_erased [NeZero N] (M : ℕ) :
    condVariance M (fun _ : Edge N => true) = 0 := by
  simp [condVariance, current_erased, Planar.coinMean, currentTransport]

theorem currentAffinity_erased [NeZero N] (M : ℕ) {b b' : Vertex N} (hb : b ≠ b') :
    currentAffinity M (fun _ : Edge N => true) b b' = 0 := by
  classical
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hd
  have h : Planar.divLaw M (fun _ : Edge N => true)
      (divergence (current (fun _ => true) l) + Pi.single b 1 - Pi.single b' 1) = 0 := by
    have hne : ∀ l' : Coins N M, ¬(divergence (current (fun _ => true) l') =
        divergence (current (fun _ => true) l) + Pi.single b 1 - Pi.single b' 1) := by
      intro l' h
      rw [current_erased, current_erased, divergence_zero] at h
      have h1 := congrFun h b
      simp [Pi.single_apply, hb] at h1
    simp [Planar.divLaw, Planar.coinMean, hne]
  rw [h, mul_zero, Real.sqrt_zero]

theorem eastPresent_erased (b : Vertex N) : eastPresent b (fun _ => true) = 0 := by
  simp [eastPresent]

/-- The function of the mask in the bound of the overlap. -/
theorem overlap_nonneg [NeZero N] (M : ℕ) (b b' : Vertex N) (m : Mask N) :
    0 ≤ (if b = b' then eastPresent b else fun m => currentAffinity M m b b') m := by
  split_ifs
  · exact eastPresent_nonneg b m
  · exact currentAffinity_nonneg M m b b'

theorem overlap_erased [NeZero N] (M : ℕ) (b b' : Vertex N) :
    (if b = b' then eastPresent b else fun m => currentAffinity M m b b') (fun _ => true) = 0 := by
  split_ifs with h
  · exact eastPresent_erased b
  · exact currentAffinity_erased M h

/-- The mean value of the function in the bound of the overlap. -/
theorem integral_overlap [NeZero N] (M : ℕ) (b b' : Vertex N) (μ : Measure (Mask N))
    [IsProbabilityMeasure μ] :
    ∫ m, (if b = b' then eastPresent b else fun m => currentAffinity M m b b') m ∂μ =
      if b = b' then μ.real {m | m (b, .east) = false} else ∫ m, currentAffinity M m b b' ∂μ := by
  split_ifs with h
  · have h1 : eastPresent b = Set.indicator {m : Mask N | m (b, .east) = false} 1 := by
      funext m
      cases hm : m (b, .east) <;> simp [eastPresent, Set.indicator, hm]
    rw [h1, integral_indicator_one (Set.toFinite _).measurableSet]
  · rfl

end BoseGas2D.Gas.PieceBounds
