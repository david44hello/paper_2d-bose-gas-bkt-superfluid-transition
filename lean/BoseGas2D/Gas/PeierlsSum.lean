-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PeierlsLattice

/-!
# The free kernel summed over the lattice

The free kernel has total mass one. The value at time `t` is at most a constant times the average of
the kernel at time `2t` over a translate of the cell, so the sum over the lattice is bounded.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Peierls

open Trotter

variable {ι : Type*} [Fintype ι]

/-- A sum of countably many measurable functions is measurable. -/
theorem measurable_tsum_real {β S : Type*} [Countable β] [MeasurableSpace S] {F : β → S → ℝ}
    (hF : ∀ b, Measurable (F b)) (hs : ∀ x, Summable fun b => F b x) :
    Measurable fun x => ∑' b, F b x := by
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset β))
    (f := fun s x => ∑ b ∈ s, F b x) (fun s => Finset.measurable_sum _ fun b _ => hF b) ?_
  exact tendsto_pi_nhds.2 fun x => (hs x).hasSum

theorem prod_mono {p q : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h : ∀ i, p i ≤ q i) :
    ∏ i, p i ≤ ∏ i, q i := by
  gcongr with i
  · exact fun i _ => h0 i
  · exact h i

theorem heat_neg (t : ℝ) (z : Plane) : heat t (-z) = heat t z := by simp [heat]

theorem freeKernel_symm (t : ℝ) (X Y : ι → Plane) : freeKernel t X Y = freeKernel t Y X := by
  unfold freeKernel
  exact Finset.prod_congr rfl fun i _ => by rw [← heat_neg, neg_sub]

theorem freeKernel_add (t : ℝ) (X Y l : ι → Plane) :
    freeKernel t (X + l) (Y + l) = freeKernel t X Y := by
  unfold freeKernel
  exact Finset.prod_congr rfl fun i _ => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]

theorem freeKernel_comp_perm (t : ℝ) (X Y : ι → Plane) (π : Equiv.Perm ι) :
    freeKernel t (X ∘ π) (Y ∘ π) = freeKernel t X Y :=
  Equiv.prod_comp π fun i => heat t (Y i - X i)

theorem integral_heat_sub {t : ℝ} (ht : 0 < t) (x : Plane) : ∫ y, heat t (y - x) = 1 := by
  have h : ∀ y : Plane, heat t (y - x) =
      (4 * Real.pi * t)⁻¹ * Real.exp (-(4 * t)⁻¹ * ‖y - x‖ ^ 2) := fun y => by
    rw [heat]; congr 2; ring
  simp_rw [h]
  rw [integral_const_mul, integral_gauss (by positivity)]
  have := Real.pi_pos
  field_simp

theorem integral_freeKernel {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    ∫ Y, freeKernel t X Y = 1 := by
  unfold freeKernel
  rw [integral_fintype_prod_volume_eq_prod fun (i : ι) (y : Plane) => heat t (y - X i)]
  exact Finset.prod_eq_one fun i _ => integral_heat_sub ht _

theorem integrable_freeKernel {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    Integrable fun Y => freeKernel t X Y := by
  by_contra h
  have := integral_freeKernel ht X
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem lintegral_freeKernel {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    ∫⁻ Y, ENNReal.ofReal (freeKernel t X Y) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_freeKernel ht X)
    (ae_of_all _ fun Y => (freeKernel_pos ht X Y).le), integral_freeKernel ht, ENNReal.ofReal_one]

theorem heat_le_const {t : ℝ} (ht : 0 < t) (z : Plane) : heat t z ≤ (4 * Real.pi * t)⁻¹ := by
  have := Real.pi_pos
  unfold heat
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

theorem freeKernel_le_const {t : ℝ} (ht : 0 < t) (X Y : ι → Plane) :
    freeKernel t X Y ≤ ((4 * Real.pi * t)⁻¹) ^ Fintype.card ι := by
  unfold freeKernel
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact prod_mono (fun i => (heat_pos ht _).le) fun i => heat_le_const ht _

/-- The heat kernel at a shifted point and the double time. -/
theorem heat_le_shift {t r : ℝ} (ht : 0 < t) (z w : Plane) (hw : ‖w‖ ≤ r) :
    heat t z ≤ 2 * Real.exp (r ^ 2 / (4 * t)) * heat (2 * t) (z + w) := by
  have hpi := Real.pi_pos
  have h1 : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * r ^ 2 := by
    have h2 := norm_add_le z w
    have h3 : ‖z + w‖ ^ 2 ≤ (‖z‖ + r) ^ 2 := by
      have := norm_nonneg (z + w)
      gcongr
      linarith
    nlinarith [sq_nonneg (‖z‖ - r)]
  have h2 : -‖z‖ ^ 2 / (4 * t) ≤ r ^ 2 / (4 * t) + -‖z + w‖ ^ 2 / (4 * (2 * t)) := by
    have h3 : r ^ 2 / (4 * t) + -‖z + w‖ ^ 2 / (4 * (2 * t)) - -‖z‖ ^ 2 / (4 * t) =
        (2 * ‖z‖ ^ 2 + 2 * r ^ 2 - ‖z + w‖ ^ 2) / (8 * t) := by field_simp; ring
    have h4 : 0 ≤ (2 * ‖z‖ ^ 2 + 2 * r ^ 2 - ‖z + w‖ ^ 2) / (8 * t) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  unfold heat
  calc _ ≤ (4 * Real.pi * t)⁻¹ *
        (Real.exp (r ^ 2 / (4 * t)) * Real.exp (-‖z + w‖ ^ 2 / (4 * (2 * t)))) := by
        rw [← Real.exp_add]
        gcongr
    _ = _ := by field_simp

theorem freeKernel_le_shift {t L : ℝ} (ht : 0 < t) (X Y : ι → Plane) {W : ι → Plane}
    (hW : W ∈ cells ι L) : freeKernel t X Y ≤
      (2 * Real.exp ((2 * L) ^ 2 / (4 * t))) ^ Fintype.card ι * freeKernel (2 * t) X (Y + W) := by
  unfold freeKernel
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine prod_mono (fun i => (heat_pos ht _).le) fun i => ?_
  have := heat_le_shift ht (Y i - X i) (W i) (norm_le_of_mem_cell (hW i))
  rwa [show Y i - X i + W i = (Y + W) i - X i by rw [Pi.add_apply]; abel] at this

theorem tsum_ofReal_freeKernel_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (X Y : ι → Plane) :
    volume (cells ι L) * ∑' u, ENNReal.ofReal (freeKernel t X (Y + lat L u)) ≤
      ENNReal.ofReal ((2 * Real.exp ((2 * L) ^ 2 / (4 * t))) ^ Fintype.card ι) := by
  set c : ℝ := (2 * Real.exp ((2 * L) ^ 2 / (4 * t))) ^ Fintype.card ι
  have hc : 0 ≤ c := by positivity
  rw [← ENNReal.tsum_mul_left]
  calc _ ≤ ∑' u, ∫⁻ W in cells ι L,
        ENNReal.ofReal c * ENNReal.ofReal (freeKernel (2 * t) X (Y + (W + lat L u))) := by
        refine ENNReal.tsum_le_tsum fun u => ?_
        rw [mul_comm, ← setLIntegral_const]
        refine setLIntegral_mono' (measurableSet_cells L) fun W hW => ?_
        rw [← ENNReal.ofReal_mul hc]
        refine ENNReal.ofReal_le_ofReal ((freeKernel_le_shift ht X _ hW).trans_eq ?_)
        rw [add_assoc, add_comm (lat L u)]
    _ = ∫⁻ W, ENNReal.ofReal c * ENNReal.ofReal (freeKernel (2 * t) X (Y + W)) :=
        (lintegral_unfold hL fun W =>
          ENNReal.ofReal c * ENNReal.ofReal (freeKernel (2 * t) X (Y + W))).symm
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left_eq_self (fun W => ENNReal.ofReal (freeKernel (2 * t) X W)) Y,
          lintegral_freeKernel (by positivity), mul_one]

/-- The sum of the free kernel over the lattice is bounded uniformly. -/
theorem exists_lattice_bound {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X Y : ι → Plane, (Summable fun u => freeKernel t X (Y + lat L u)) ∧
      ∑' u, freeKernel t X (Y + lat L u) ≤ M := by
  set c := ENNReal.ofReal ((2 * Real.exp ((2 * L) ^ 2 / (4 * t))) ^ Fintype.card ι) with hcdef
  have hM : c / volume (cells ι L) ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (volume_cells_pos hL).ne'
  refine ⟨(c / volume (cells ι L)).toReal, ENNReal.toReal_nonneg, fun X Y => ?_⟩
  have h1 : ∑' u, ENNReal.ofReal (freeKernel t X (Y + lat L u)) ≤ c / volume (cells ι L) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (volume_cells_pos hL).ne')
      (Or.inl (volume_cells_ne_top L)), mul_comm]
    exact tsum_ofReal_freeKernel_le hL ht X Y
  have h2 : ∀ u : ι → Fin 2 → ℤ, (ENNReal.ofReal (freeKernel t X (Y + lat L u))).toReal =
      freeKernel t X (Y + lat L u) := fun u => ENNReal.toReal_ofReal (freeKernel_pos ht _ _).le
  have hne := ne_top_of_le_ne_top hM h1
  have h3 := ENNReal.summable_toReal hne
  have h4 := ENNReal.tsum_toReal_eq fun u : ι → Fin 2 → ℤ =>
    (ENNReal.ofReal_ne_top (r := freeKernel t X (Y + lat L u)))
  simp_rw [h2] at h3 h4
  exact ⟨h3, h4 ▸ ENNReal.toReal_mono hM h1⟩

/-! ### Permutations of the particles -/

/-- The permutation of the particles as a measurable equivalence. -/
theorem exists_permEquiv (π : Equiv.Perm ι) : ∃ e : (ι → Plane) ≃ᵐ (ι → Plane),
    MeasurePreserving e volume volume ∧ ∀ X, e X = X ∘ π := by
  refine ⟨MeasurableEquiv.piCongrLeft (fun _ : ι => Plane) π.symm,
    volume_measurePreserving_piCongrLeft (fun _ : ι => Plane) π.symm, fun X => ?_⟩
  funext j
  obtain ⟨i, rfl⟩ := π.symm.surjective j
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Function.comp_apply,
    Equiv.apply_symm_apply]

theorem integral_comp_perm (π : Equiv.Perm ι) (F : (ι → Plane) → ℝ) :
    ∫ X, F (X ∘ π) = ∫ X, F X := by
  obtain ⟨e, he, h⟩ := exists_permEquiv π
  rw [← he.integral_comp' F]
  simp_rw [h]

theorem integrable_comp_perm (π : Equiv.Perm ι) {F : (ι → Plane) → ℝ} (hF : Integrable F) :
    Integrable fun X => F (X ∘ π) := by
  obtain ⟨e, he, h⟩ := exists_permEquiv π
  have := he.integrable_comp_of_integrable hF
  refine this.congr (ae_of_all _ fun X => ?_)
  rw [Function.comp_apply, h]

end BoseGas2D.Gas.Peierls
