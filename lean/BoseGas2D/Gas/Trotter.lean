-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions
public import BoseGas2D.Gas.TrotterLimit

/-!
# The Dyson series is the limit of the kernels on a time grid
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas

variable {ι : Type*} [Fintype ι]

/-- The kernel of `(exp(-h U) exp(h Δ))^(j+1)`. -/
def gridKernel (U : (ι → Plane) → ℝ) (h : ℝ) : ℕ → (ι → Plane) → (ι → Plane) → ℝ
  | 0, X, Y => Real.exp (-h * U X) * freeKernel h X Y
  | j + 1, X, Y => Real.exp (-h * U X) * ∫ Q, freeKernel h X Q * gridKernel U h j Q Y

namespace Trotter

theorem measurable_grid {U : (ι → Plane) → ℝ} (hU : Measurable U) (h : ℝ) (j : ℕ) :
    Measurable (Function.uncurry (gridKernel U h j)) := by
  have he : Measurable fun X => Real.exp (-h * U X) := by fun_prop
  induction j with
  | zero => exact measurable_lmul he (measurable_freeKernel h)
  | succ j ih => exact measurable_lmul he (measurable_comp (measurable_freeKernel h) ih)

omit [Fintype ι] in
theorem exp_step_le_one {U : (ι → Plane) → ℝ} (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h)
    (X : ι → Plane) : Real.exp (-h * U X) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hh.le (hU0 X)])

theorem grid_bounds {U : (ι → Plane) → ℝ} (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h) (j : ℕ)
    (X Y : ι → Plane) :
    0 ≤ gridKernel U h j X Y ∧ gridKernel U h j X Y ≤ freeKernel (((j : ℝ) + 1) * h) X Y := by
  induction j generalizing X with
  | zero =>
    have hf := (freeKernel_pos hh X Y).le
    refine ⟨mul_nonneg (Real.exp_pos _).le hf, ?_⟩
    simpa [gridKernel] using mul_le_mul_of_nonneg_right (exp_step_le_one hU0 hh X) hf
  | succ j ih =>
    have hj : 0 < ((j : ℝ) + 1) * h := by positivity
    have h0 : ∀ Q, 0 ≤ freeKernel h X Q * gridKernel U h j Q Y := fun Q =>
      mul_nonneg (freeKernel_pos hh X Q).le (ih Q).1
    have h1 : 0 ≤ ∫ Q, freeKernel h X Q * gridKernel U h j Q Y := integral_nonneg h0
    have h2 : ∫ Q, freeKernel h X Q * gridKernel U h j Q Y ≤
        freeKernel (((j + 1 : ℕ) + 1 : ℝ) * h) X Y := by
      have ht : ((j + 1 : ℕ) + 1 : ℝ) * h = h + ((j : ℝ) + 1) * h := by push_cast; ring
      rw [ht, ← integral_freeKernel_mul hh hj]
      exact integral_mono_of_nonneg (ae_of_all _ h0) (integrable_freeKernel_mul hh hj X Y)
        (ae_of_all _ fun Q => mul_le_mul_of_nonneg_left (ih Q).2 (freeKernel_pos hh X Q).le)
    rw [gridKernel]
    exact ⟨mul_nonneg (Real.exp_pos _).le h1,
      (mul_le_of_le_one_left h1 (exp_step_le_one hU0 hh X)).trans h2⟩

theorem dominated_grid {U : (ι → Plane) → ℝ} (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) {h : ℝ}
    (hh : 0 < h) (j : ℕ) : Dominated 1 (((j : ℝ) + 1) * h) (gridKernel U h j) :=
  ⟨measurable_grid hU h j, fun X Y => by
    have := grid_bounds hU0 hh j X Y
    rw [abs_of_nonneg this.1, one_mul]
    exact this.2⟩

theorem grid_anti {U U' : (ι → Plane) → ℝ} (hU : Measurable U) (hU' : Measurable U')
    (hU0 : ∀ X, 0 ≤ U X) (hle : ∀ X, U X ≤ U' X) {h : ℝ} (hh : 0 < h) (j : ℕ) (X Y : ι → Plane) :
    gridKernel U' h j X Y ≤ gridKernel U h j X Y := by
  have hU0' : ∀ X, 0 ≤ U' X := fun X => (hU0 X).trans (hle X)
  have he : ∀ X, Real.exp (-h * U' X) ≤ Real.exp (-h * U X) := fun X =>
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left (hle X) hh.le])
  induction j generalizing X with
  | zero => exact mul_le_mul_of_nonneg_right (he X) (freeKernel_pos hh X Y).le
  | succ j ih =>
    have hj : 0 < ((j : ℝ) + 1) * h := by positivity
    have h0 : ∀ Q, 0 ≤ freeKernel h X Q * gridKernel U' h j Q Y := fun Q =>
      mul_nonneg (freeKernel_pos hh X Q).le (grid_bounds hU0' hh j Q Y).1
    rw [gridKernel, gridKernel]
    refine mul_le_mul (he X) ?_ (integral_nonneg h0) (Real.exp_pos _).le
    exact integral_mono_of_nonneg (ae_of_all _ h0)
      ((Dominated.free hh).integrable (dominated_grid hU hU0 hh j) hh hj X Y)
      (ae_of_all _ fun Q => mul_le_mul_of_nonneg_left (ih Q) (freeKernel_pos hh X Q).le)

/-- The kernel of `P (exp(-hU) P)^j` with `P = exp(hΔ)`: the grid kernel without its first factor. -/
def innerKernel (U : (ι → Plane) → ℝ) (h : ℝ) : ℕ → (ι → Plane) → (ι → Plane) → ℝ
  | 0 => freeKernel h
  | j + 1 => comp (freeKernel h) (gridKernel U h j)

theorem gridKernel_eq (U : (ι → Plane) → ℝ) (h : ℝ) (j : ℕ) (X Y : ι → Plane) :
    gridKernel U h j X Y = Real.exp (-h * U X) * innerKernel U h j X Y := by
  cases j <;> rfl

theorem innerKernel_succ (U : (ι → Plane) → ℝ) (h : ℝ) (j : ℕ) :
    innerKernel U h (j + 1) =
      comp (freeKernel h) (lmul (fun X => 1 - stepW U h X) (innerKernel U h j)) := by
  have : lmul (fun X => 1 - stepW U h X) (innerKernel U h j) = gridKernel U h j := by
    funext X Y
    rw [gridKernel_eq, lmul, stepW, sub_sub_cancel]
  rw [this, innerKernel]

theorem innerKernel_eq_tsum {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ}
    (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h) (h1 : h * B ≤ 1) (j : ℕ) (X Y : ι → Plane) :
    innerKernel U h j X Y = ∑' k, gridTerm (stepW U h) h k j X Y := by
  have hW := measurable_stepW hU h
  have hb := abs_stepW_le hB hh h1
  rw [eq_sum_gridTerm hW hb hh (F := innerKernel U h) rfl (innerKernel_succ U h) j (j + 1)
    (Nat.lt_succ_self j) X Y]
  refine (tsum_eq_sum fun k hk => gridTerm_eq_zero hW hb hh ?_ X Y).symm
  exact not_lt.1 fun hlt => hk (Finset.mem_range.2 hlt)

theorem tendsto_step (t : ℝ) : Tendsto (fun j : ℕ => t / ((j : ℝ) + 1)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t

theorem tendsto_innerKernel {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ}
    (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t) (X Y : ι → Plane) :
    Tendsto (fun j : ℕ => innerKernel U (t / (j + 1)) j X Y) atTop
      (𝓝 (boundedKernel U t X Y)) := by
  have h0 : ∀ j : ℕ, 0 < t / ((j : ℝ) + 1) := fun j => by positivity
  have hm : ∀ j : ℕ, ((j : ℝ) + 1) * (t / ((j : ℝ) + 1)) = t := fun j => by field_simp
  have hs1 : ∀ᶠ j : ℕ in atTop, t / ((j : ℝ) + 1) * B ≤ 1 := by
    have : Tendsto (fun j : ℕ => t / ((j : ℝ) + 1) * B) atTop (𝓝 0) := by
      simpa using (tendsto_step t).mul_const B
    exact this.eventually (Iic_mem_nhds one_pos)
  have hlim : Tendsto (fun j : ℕ => ∑' k, gridTerm (stepW U (t / (j + 1))) (t / (j + 1)) k j X Y)
      atTop (𝓝 (∑' k, dyson U k t X Y)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((Real.summable_pow_div_factorial (2 * B * t)).mul_right (freeKernel t X Y))
      (fun k => ?_) ?_
    · refine tendsto_gridTerm hU hB k ht h0 (tendsto_step t) ?_ X Y
      simp_rw [hm]
      exact tendsto_const_nhds
    · filter_upwards [hs1] with j hj k
      have := (dominated_gridTerm_stepW hU hB (h0 j) hj j k (hm j).le).le X Y
      rwa [hm j] at this
  refine hlim.congr' ?_
  filter_upwards [hs1] with j hj
  exact (innerKernel_eq_tsum hU hB (h0 j) hj j X Y).symm

end Trotter

open Trotter

/-- The kernels on the time grid lie between zero and the free kernel. -/
theorem gridKernel_nonneg_le {U : (ι → Plane) → ℝ} (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X)
    {t : ℝ} (ht : 0 < t) (j : ℕ) (X Y : ι → Plane) :
    0 ≤ gridKernel U (t / (j + 1)) j X Y ∧
      gridKernel U (t / (j + 1)) j X Y ≤ freeKernel t X Y := by
  have h := grid_bounds hU0 (by positivity : 0 < t / ((j : ℝ) + 1)) j X Y
  rwa [mul_div_cancel₀ t (by positivity : (j : ℝ) + 1 ≠ 0)] at h

/-- The kernels on the time grid decrease when the potential increases. -/
theorem gridKernel_anti {U U' : (ι → Plane) → ℝ} (hU : Measurable U) (hU' : Measurable U')
    (hU0 : ∀ X, 0 ≤ U X) (h : ∀ X, U X ≤ U' X) {t : ℝ} (ht : 0 < t) (j : ℕ) (X Y : ι → Plane) :
    gridKernel U' (t / (j + 1)) j X Y ≤ gridKernel U (t / (j + 1)) j X Y :=
  grid_anti hU hU' hU0 h (by positivity) j X Y

theorem measurable_gridKernel {U : (ι → Plane) → ℝ} (hU : Measurable U) (h : ℝ) (j : ℕ) :
    Measurable (Function.uncurry (gridKernel U h j)) :=
  measurable_grid hU h j

/-- **The product formula**: for a bounded measurable potential the kernels on the time grid converge
to the sum of the Dyson series, for every pair of points. -/
theorem tendsto_gridKernel {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ}
    (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t) (X Y : ι → Plane) :
    Tendsto (fun j : ℕ => gridKernel U (t / (j + 1)) j X Y) atTop (𝓝 (boundedKernel U t X Y)) := by
  have he : Tendsto (fun j : ℕ => Real.exp (-(t / ((j : ℝ) + 1)) * U X)) atTop (𝓝 1) := by
    have := ((tendsto_step t).neg.mul_const (U X)).rexp
    simpa using this
  have := he.mul (tendsto_innerKernel hU hB ht X Y)
  rw [one_mul] at this
  exact this.congr fun j => (gridKernel_eq U _ j X Y).symm

end BoseGas2D.Gas
