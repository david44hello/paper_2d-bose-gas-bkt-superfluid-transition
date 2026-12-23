-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ReserveHalf

/-!
# The time near one obstacle, summed over all candidates

For the realized arms, and for the mean over the other end of the arm in a cell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

open Choice

theorem corner_add (s : ℝ) (q q' : Fin 2 → ℤ) : corner s (q + q') = corner s q + corner s q' := by
  ext l
  simp only [corner_apply, PiLp.add_apply, Pi.add_apply]
  push_cast
  ring

theorem lintegral_planeBox (s : ℝ) (q : Fin 2 → ℤ) (f : Plane → ℝ≥0∞) :
    ∫⁻ z in planeBox s q, f z = ∫⁻ w in cell s, f (corner s q + w) := by
  rw [← lintegral_indicator (measurableSet_planeBox s q),
    ← lintegral_indicator (LoopBounds.measurableSet_cell s),
    ← lintegral_add_left_eq_self _ (corner s q)]
  refine lintegral_congr fun w => ?_
  have h : corner s q + w ∈ planeBox s q ↔ w ∈ cell s := by rw [mem_planeBox_iff, add_sub_cancel_left]
  by_cases hw : w ∈ cell s
  · rw [indicator_of_mem hw, indicator_of_mem (h.2 hw)]
  · rw [indicator_of_notMem hw, indicator_of_notMem fun h' => hw (h.1 h')]

theorem volume_planeBox {s : ℝ} (hs : 0 < s) (q : Fin 2 → ℤ) :
    volume (planeBox s q) = ENNReal.ofReal (s ^ 2) := by
  have h := lintegral_planeBox s q fun _ => 1
  rwa [setLIntegral_one, setLIntegral_one, LoopBounds.volume_cell hs] at h

variable {ι : Type*}

/-- **Realized arms.** -/
theorem sum_occupation_short (S : Finset ι) {ρ ε L h C D r : ℝ} {j : ℕ} (hρ : 0 < ρ) (hL : 0 < L)
    (hh : 0 < h) (h1 : ρ ^ (-1 + ε) ≤ (j + 1) * h) (hC : 0 < C) (hD : 0 < D) (hr : 0 < r)
    (a z : ι → Plane) (ha : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ torusNorm L (a i - a i'))
    (hz : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ torusNorm L (z i - z i'))
    (haz : ∀ i ∈ S, ‖z i - a i‖ ≤ D * √((j + 1) * h)) (l : Fin (j + 2) → Plane) :
    ∑ i ∈ S, occupation ρ ε L h C (a i) (z i) l ≤ 22 * Real.exp (D ^ 2 / C) *
      (1 + Real.log ((j + 1) * h / ρ ^ (-1 + ε)) + 4 * C * ((j + 1) * h) / r ^ 2) := by
  have ht : 0 < ρ ^ (-1 + ε) := Real.rpow_pos_of_pos hρ _
  simp_rw [occupation_eq]
  rw [Finset.sum_add_distrib]
  have h2 := sum_halfOcc_short S hL hh ht h1 hC hD hr a z ha haz l
  have h3 := sum_halfOcc_short S hL hh ht h1 hC hD hr z a hz
    (fun i hi => by rw [norm_sub_rev]; exact haz i hi) fun k => l k.rev
  linarith

theorem measurable_ofReal_halfOcc (t₀ L h C : ℝ) {j : ℕ} (a : Plane) (l : Fin (j + 2) → Plane) :
    Measurable fun z => ENNReal.ofReal (halfOcc t₀ L h C a z l) := by
  unfold halfOcc linePoint
  fun_prop

theorem sum_lintegral_common (S : Finset ι) {t₀ L h C r s : ℝ} {j : ℕ} (hs : 0 < s)
    (hL : 20 * s ≤ L) (hh : 0 < h) (ht : 0 < t₀) (h1 : t₀ ≤ (j + 1) * h) (hC : 0 < C) (hr : 0 < r)
    (a : ι → Plane) (q : ι → Fin 2 → ℤ)
    (ha : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ torusNorm L (a i - a i'))
    (hq : ∀ i ∈ S, ∀ i' ∈ S, ∃ u, corner s (q i) = corner s (q i') + period L u ∧
      ‖a i - a i' - period L u‖ ≤ L / 2) (l : Fin (j + 2) → Plane) :
    ∑ i ∈ S, ∫⁻ z in planeBox s (q i), ENNReal.ofReal (halfOcc t₀ L h C (a i) z l) ≤
      ENNReal.ofReal (s ^ 2 * (11 * (1 + Real.log ((j + 1) * h / t₀) +
        64 * C * ((j + 1) * h) / r ^ 2))) := by
  have hL0 : 0 < L := by linarith
  set M := 11 * (1 + Real.log ((j + 1) * h / t₀) + 64 * C * ((j + 1) * h) / r ^ 2) with hM
  have hm : ∀ i, Measurable fun w => ENNReal.ofReal (halfOcc t₀ L h C (a i) (corner s (q i) + w) l) :=
    fun i => (measurable_ofReal_halfOcc t₀ L h C (a i) l).comp (measurable_const_add (corner s (q i)))
  rw [Finset.sum_congr rfl fun i _ => lintegral_planeBox s (q i) _,
    ← lintegral_finset_sum _ fun i _ => hm i]
  calc _ ≤ ∫⁻ _ in cell s, ENNReal.ofReal M := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => halfOcc_nonneg ..]
        refine ENNReal.ofReal_le_ofReal
          (sum_halfOcc_common S hL0 hh ht h1 hC hr a (fun i => corner s (q i) + w) ha ?_ l)
        intro i hi i' hi'
        obtain ⟨u, hu, hu'⟩ := hq i hi i' hi'
        exact ⟨u, by rw [hu]; abel, hu'⟩
    _ = _ := by
        rw [setLIntegral_const, LoopBounds.volume_cell hs, ENNReal.ofReal_mul (sq_nonneg s), mul_comm]

/-- **Arms to a point in a cell.** The cells `q i` and the starts `a i` differ by common lattice vectors
up to a bounded displacement. -/
theorem sum_lintegral_occupation (S : Finset ι) {ρ ε L h C r s : ℝ} {j : ℕ} (hρ : 0 < ρ) (hs : 0 < s)
    (hL : 20 * s ≤ L) (hh : 0 < h) (h1 : ρ ^ (-1 + ε) ≤ (j + 1) * h) (hC : 0 < C) (hr : 0 < r)
    (a : ι → Plane) (q : ι → Fin 2 → ℤ)
    (ha : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ torusNorm L (a i - a i'))
    (hq : ∀ i ∈ S, ∀ i' ∈ S, ∃ u, corner s (q i) = corner s (q i') + period L u ∧
      ‖a i - a i' - period L u‖ ≤ L / 2) (l : Fin (j + 2) → Plane) :
    ∑ i ∈ S, ∫⁻ z in planeBox s (q i), ENNReal.ofReal (occupation ρ ε L h C (a i) z l) ≤
      ENNReal.ofReal (s ^ 2 * (11 * (1 + Real.log ((j + 1) * h / ρ ^ (-1 + ε)) +
        64 * C * ((j + 1) * h) / r ^ 2)) + S.card * (104 * C * ((j + 1) * h))) := by
  have ht : 0 < ρ ^ (-1 + ε) := Real.rpow_pos_of_pos hρ _
  have hlog : 0 ≤ Real.log ((j + 1) * h / ρ ^ (-1 + ε)) :=
    Real.log_nonneg ((one_le_div ht).2 h1)
  have h2 : ∀ i, ∫⁻ z in planeBox s (q i), ENNReal.ofReal (occupation ρ ε L h C (a i) z l) =
      (∫⁻ z in planeBox s (q i), ENNReal.ofReal (halfOcc (ρ ^ (-1 + ε)) L h C (a i) z l)) +
        ∫⁻ z in planeBox s (q i), ENNReal.ofReal (halfOcc (ρ ^ (-1 + ε)) L h C z (a i) fun k => l k.rev) :=
      fun i => by
    rw [← lintegral_add_left (measurable_ofReal_halfOcc _ L h C (a i) l)]
    refine lintegral_congr fun z => ?_
    rw [occupation_eq, ENNReal.ofReal_add (halfOcc_nonneg ..) (halfOcc_nonneg ..)]
  have h3 := sum_lintegral_common S hs hL hh ht h1 hC hr a q ha hq l
  have h4 : ∑ i ∈ S, ∫⁻ z in planeBox s (q i),
      ENNReal.ofReal (halfOcc (ρ ^ (-1 + ε)) L h C z (a i) fun k => l k.rev) ≤
        ENNReal.ofReal (S.card * (104 * C * ((j + 1) * h))) := by
    refine (Finset.sum_le_sum fun i _ => lintegral_halfOcc_start hs hL hh ht hC (q i) (a i) _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h3 h4

end BoseGas2D.Gas.Reserve
