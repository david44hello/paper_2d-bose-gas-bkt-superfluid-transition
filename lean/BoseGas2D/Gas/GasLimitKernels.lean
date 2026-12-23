-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trotter
import BoseGas2D.Gas.LegsBasic

/-!
# The kernels of the gas between zero and the free kernel

The kernels on the time grid, the sums of the Dyson series and their decreasing limit are measurable
and lie between zero and the free kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Limit

section Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_energy {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) :
    Measurable (energy (ι := ι) v L m) := by
  unfold energy
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun k _ => ?_) _
  split_ifs
  · exact measurable_const
  · exact ((hv.comp ((measurable_torusNorm L).comp (by fun_prop))).min
      measurable_const).ennreal_toReal

theorem energy_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Plane) : 0 ≤ energy v L m X := by
  unfold energy
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

theorem energy_mono (v : ℝ → ℝ≥0∞) (L : ℝ) {m m' : ℕ} (hm : m ≤ m') (X : ι → Plane) :
    energy v L m X ≤ energy v L m' X := by
  unfold energy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
    (by norm_num)
  split_ifs
  · exact le_rfl
  · refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m') (min_le_right _ _)) ?_
    exact min_le_min le_rfl (by exact_mod_cast hm)

theorem exists_energy_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) :
    ∃ B : ℝ, ∀ X : ι → Plane, |energy v L m X| ≤ B := by
  refine ⟨2⁻¹ * ∑ _i : ι, ∑ _k : ι, (m : ℝ), fun X => ?_⟩
  rw [abs_of_nonneg (energy_nonneg v L m X)]
  unfold energy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
    (by norm_num)
  split_ifs
  · exact Nat.cast_nonneg m
  · refine (ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right _ _)).trans ?_
    simp

end Energy

/-- Measurable kernels between zero and the free kernel. -/
structure IsDominated {ι : Type*} [Fintype ι] (t : ℝ) (K : (ι → Plane) → (ι → Plane) → ℝ) :
    Prop where
  measurable : Measurable (Function.uncurry K)
  nonneg : ∀ X Y, 0 ≤ K X Y
  le : ∀ X Y, K X Y ≤ freeKernel t X Y

variable {ι : Type*} [Fintype ι]

theorem IsDominated.of_tendsto {t : ℝ} {K : ℕ → (ι → Plane) → (ι → Plane) → ℝ}
    {K' : (ι → Plane) → (ι → Plane) → ℝ} (hK : ∀ k, IsDominated t (K k))
    (hlim : ∀ X Y, Tendsto (fun k => K k X Y) atTop (𝓝 (K' X Y))) : IsDominated t K' where
  measurable := measurable_of_tendsto_metrizable (fun k => (hK k).measurable)
    (tendsto_pi_nhds.2 fun p => hlim p.1 p.2)
  nonneg X Y := ge_of_tendsto' (hlim X Y) fun k => (hK k).nonneg X Y
  le X Y := le_of_tendsto' (hlim X Y) fun k => (hK k).le X Y

variable [DecidableEq ι]

theorem isDominated_gridKernel {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (m j : ℕ) : IsDominated t (gridKernel (energy (ι := ι) v L m) (t / (j + 1)) j) where
  measurable := measurable_gridKernel (measurable_energy hv L m) _ j
  nonneg X Y := (gridKernel_nonneg_le (measurable_energy hv L m) (energy_nonneg v L m) ht j X Y).1
  le X Y := (gridKernel_nonneg_le (measurable_energy hv L m) (energy_nonneg v L m) ht j X Y).2

theorem tendsto_gridKernel_energy {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (m : ℕ) (X Y : ι → Plane) :
    Tendsto (fun j : ℕ => gridKernel (energy v L m) (t / (j + 1)) j X Y) atTop
      (𝓝 (boundedKernel (energy v L m) t X Y)) := by
  obtain ⟨B, hB⟩ := exists_energy_le (ι := ι) v L m
  exact tendsto_gridKernel (measurable_energy hv L m) hB ht X Y

theorem isDominated_boundedKernel {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (m : ℕ) : IsDominated t (boundedKernel (energy (ι := ι) v L m) t) :=
  IsDominated.of_tendsto (fun j => isDominated_gridKernel hv L ht m j)
    (tendsto_gridKernel_energy hv L ht m)

theorem antitone_boundedKernel {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Plane) : Antitone fun m : ℕ => boundedKernel (energy v L m) t X Y := by
  intro m m' hm
  refine le_of_tendsto_of_tendsto' (tendsto_gridKernel_energy hv L ht m' X Y)
    (tendsto_gridKernel_energy hv L ht m X Y) fun j => ?_
  exact gridKernel_anti (measurable_energy hv L m) (measurable_energy hv L m')
    (energy_nonneg v L m) (energy_mono v L hm) ht j X Y

theorem tendsto_boundedKernel {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Plane) : Tendsto (fun m : ℕ => boundedKernel (energy v L m) t X Y) atTop
      (𝓝 (planeKernel v L t X Y)) := by
  refine tendsto_atTop_ciInf (antitone_boundedKernel hv L ht X Y) ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (isDominated_boundedKernel hv L ht m).nonneg X Y

theorem isDominated_planeKernel {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t) :
    IsDominated t (planeKernel (ι := ι) v L t) :=
  IsDominated.of_tendsto (fun m => isDominated_boundedKernel hv L ht m)
    (tendsto_boundedKernel hv L ht)

/-- An inequality that holds on the time grid with an even number of steps passes to the kernel of
the gas, when it is continuous under dominated convergence of the kernels. -/
theorem nonneg_of_grid {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    {F : ((ι → Plane) → (ι → Plane) → ℝ) → ℝ}
    (hF : ∀ (K : ℕ → (ι → Plane) → (ι → Plane) → ℝ) (K' : (ι → Plane) → (ι → Plane) → ℝ),
      (∀ k, IsDominated t (K k)) → (∀ X Y, Tendsto (fun k => K k X Y) atTop (𝓝 (K' X Y))) →
        Tendsto (fun k => F (K k)) atTop (𝓝 (F K')))
    (h : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r →
      0 ≤ F (gridKernel (energy v L m) (t / (j + 1)) j)) : 0 ≤ F (planeKernel v L t) := by
  refine ge_of_tendsto' (hF _ _ (fun m => isDominated_boundedKernel hv L ht m)
    (tendsto_boundedKernel hv L ht)) fun m => ?_
  have hodd : Tendsto (fun r : ℕ => 2 * r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => by simp only [id]; omega) tendsto_id
  refine ge_of_tendsto' (hF (fun r => gridKernel (energy v L m) (t / ((2 * r + 1 : ℕ) + 1))
    (2 * r + 1)) _ (fun r => isDominated_gridKernel hv L ht m (2 * r + 1))
    fun X Y => (tendsto_gridKernel_energy hv L ht m X Y).comp hodd) fun r => ?_
  exact h m (2 * r + 1) (r + 1) (by omega) (by omega)

end BoseGas2D.Gas.Limit
