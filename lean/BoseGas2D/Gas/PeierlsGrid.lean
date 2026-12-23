-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PeierlsBessel

/-!
# The symmetric product formula

The kernel of `A = exp(-hU/2) exp(hΔ) exp(-hU/2)` is symmetric. Its powers are the kernels on the
time grid with one half factor at each end, and their traces converge to the trace of
`exp(-t(-Δ + U))`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Peierls

open Trotter

variable {ι : Type*} [Fintype ι] {L : ℝ} {U : (ι → Plane) → ℝ} {B h : ℝ}

/-- The factor `exp(-hU/2)`. -/
def half (U : (ι → Plane) → ℝ) (h : ℝ) (X : ι → Plane) : ℝ := Real.exp (-h * U X / 2)

/-- The kernel of the power `j + 1` of `exp(-hU/2) exp(hΔ) exp(-hU/2)`. -/
def symKernel (U : (ι → Plane) → ℝ) (h : ℝ) (j : ℕ) (X Y : ι → Plane) : ℝ :=
  half U h X * innerKernel U h j X Y * half U h Y

theorem symKernel_zero (U : (ι → Plane) → ℝ) (h : ℝ) (X Y : ι → Plane) :
    symKernel U h 0 X Y = half U h X * freeKernel h X Y * half U h Y := rfl

omit [Fintype ι] in
theorem measurable_half (hU : Measurable U) (h : ℝ) : Measurable (half U h) := by
  unfold half; fun_prop

omit [Fintype ι] in
theorem half_pos (X : ι → Plane) : 0 < half U h X := Real.exp_pos _

omit [Fintype ι] in
theorem half_mul_half (X : ι → Plane) : half U h X * half U h X = Real.exp (-h * U X) := by
  unfold half
  rw [← Real.exp_add]
  ring_nf

omit [Fintype ι] in
theorem exp_neg_mul_le (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (X : ι → Plane) :
    -h * U X ≤ h * B := by
  nlinarith [mul_le_mul_of_nonneg_left ((neg_le_abs (U X)).trans (hB X)) hh.le]

omit [Fintype ι] in
theorem half_le (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (X : ι → Plane) :
    half U h X ≤ Real.exp (h * B / 2) :=
  Real.exp_le_exp.2 (by linarith [exp_neg_mul_le hB hh X])

theorem gridKernel_eq_lmul (U : (ι → Plane) → ℝ) (h : ℝ) (j : ℕ) :
    gridKernel U h j = lmul (fun X => Real.exp (-h * U X)) (innerKernel U h j) := by
  funext X Y
  rw [gridKernel_eq, lmul]

theorem dominated_inner (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (j : ℕ) :
    Dominated (Real.exp (h * B) ^ j) (((j : ℝ) + 1) * h) (innerKernel U h j) := by
  induction j with
  | zero => simpa [innerKernel] using Dominated.free (ι := ι) hh
  | succ j ih =>
    rw [innerKernel, gridKernel_eq_lmul]
    have h1 := ih.lmul (V := fun X => Real.exp (-h * U X)) (b := Real.exp (h * B)) (by fun_prop)
      fun X => by
        rw [Real.abs_exp]
        exact Real.exp_le_exp.2 (exp_neg_mul_le hB hh X)
    have h2 := (Dominated.free hh).comp h1 hh (by positivity)
    have h3 : 1 * (Real.exp (h * B) * Real.exp (h * B) ^ j) = Real.exp (h * B) ^ (j + 1) := by ring
    have h4 : h + ((j : ℝ) + 1) * h = (((j + 1 : ℕ) : ℝ) + 1) * h := by push_cast; ring
    rwa [h3, h4] at h2

theorem dominated_lmul_inner (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (j : ℕ) :
    Dominated (Real.exp (h * B) * Real.exp (h * B) ^ j) (((j : ℝ) + 1) * h)
      (lmul (fun X => Real.exp (-h * U X)) (innerKernel U h j)) :=
  (dominated_inner hU hB hh j).lmul (by fun_prop) fun X => by
    rw [Real.abs_exp]
    exact Real.exp_le_exp.2 (exp_neg_mul_le hB hh X)

theorem comp_inner (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (i j : ℕ) :
    comp (innerKernel U h i) (lmul (fun X => Real.exp (-h * U X)) (innerKernel U h j)) =
      innerKernel U h (i + j + 1) := by
  induction i with
  | zero => rw [zero_add, innerKernel, innerKernel, gridKernel_eq_lmul]
  | succ i ih =>
    funext X Y
    rw [innerKernel, gridKernel_eq_lmul, ← (Dominated.free hh).comp_assoc
      (dominated_lmul_inner hU hB hh i) (dominated_lmul_inner hU hB hh j) hh (by positivity)
      (by positivity)]
    have h1 : comp (lmul (fun X => Real.exp (-h * U X)) (innerKernel U h i))
        (lmul (fun X => Real.exp (-h * U X)) (innerKernel U h j)) =
          gridKernel U h (i + j + 1) := by
      rw [gridKernel_eq_lmul, ← ih]
      funext X Y
      unfold comp lmul
      rw [← integral_const_mul]
      simp only [mul_assoc]
    rw [h1, show i + 1 + j + 1 = (i + j + 1) + 1 by ring, innerKernel]

theorem comp_symKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (i j : ℕ) :
    comp (symKernel U h i) (symKernel U h j) = symKernel U h (i + j + 1) := by
  funext X Y
  rw [symKernel, ← comp_inner hU hB hh]
  unfold comp symKernel lmul
  rw [← integral_const_mul, ← integral_mul_const]
  congr 1 with Q
  beta_reduce
  rw [← half_mul_half]
  ring

theorem sq_symKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (k : ℕ) :
    sq (symKernel U h 0) k = symKernel U h (2 ^ k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := Nat.one_le_two_pow (n := k)
    rw [sq, ih, comp_symKernel hU hB hh]
    congr 1
    rw [pow_succ]
    omega

theorem dominated_symKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (j : ℕ) :
    Dominated (Real.exp (((j : ℝ) + 1) * h * B)) (((j : ℝ) + 1) * h) (symKernel U h j) := by
  have hd := dominated_inner hU hB hh j
  refine ⟨(((measurable_half hU h).comp measurable_fst).mul hd.measurable).mul
    ((measurable_half hU h).comp measurable_snd), fun X Y => ?_⟩
  have hp := (freeKernel_pos (ι := ι) (by positivity : 0 < ((j : ℝ) + 1) * h) X Y).le
  have he : Real.exp (((j : ℝ) + 1) * h * B) =
      Real.exp (h * B / 2) * Real.exp (h * B) ^ j * Real.exp (h * B / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  unfold symKernel
  rw [abs_mul, abs_mul, abs_of_pos (half_pos X), abs_of_pos (half_pos Y), he]
  calc _ ≤ Real.exp (h * B / 2) * (Real.exp (h * B) ^ j * freeKernel (((j : ℝ) + 1) * h) X Y) *
        Real.exp (h * B / 2) := by
        gcongr
        · exact (half_pos Y).le
        · exact half_le hB hh X
        · exact hd.le X Y
        · exact half_le hB hh Y
    _ = _ := by ring

theorem good_symKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    {G : Subgroup (Equiv.Perm ι)} (hUG : IsInvariant G U) (hh : 0 < h) :
    Good L G (Real.exp (h * B)) h (symKernel U h 0) where
  dom := by simpa using dominated_symKernel hU hB hh 0
  symm X Y := by
    rw [symKernel_zero, symKernel_zero, freeKernel_symm h X Y]
    ring
  shift X Y u := by
    have hs : ∀ X, U (X + lat L u) = U X := fun X => hUp X u
    rw [symKernel_zero, symKernel_zero]
    unfold half
    rw [freeKernel_add, hs, hs]
  perm π hπ X Y := by
    rw [symKernel_zero, symKernel_zero]
    unfold half
    rw [freeKernel_comp_perm, hUG π hπ, hUG π hπ]

/-! ### The limit of the traces -/

/-- The number of steps minus one. -/
def lastStep (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

theorem lastStep_add_one (k : ℕ) : ((lastStep k : ℕ) : ℝ) + 1 = 2 ^ (k + 1) := by
  have h1 := Nat.one_le_two_pow (n := k + 1)
  unfold lastStep
  rw [Nat.cast_sub h1]
  push_cast
  ring

theorem tendsto_lastStep : Tendsto lastStep atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun k => ?_) tendsto_id
  have := Nat.lt_two_pow_self (n := k + 1)
  simp only [id, lastStep]
  omega

theorem tendsto_symKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Plane) :
    Tendsto (fun k => symKernel U (t / 2 ^ (k + 1)) (lastStep k) X Y) atTop
      (𝓝 (boundedKernel U t X Y)) := by
  have h1 := (tendsto_innerKernel hU hB ht X Y).comp tendsto_lastStep
  have h2 := (tendsto_step t).comp tendsto_lastStep
  simp only [Function.comp_def, lastStep_add_one] at h1 h2
  have h3 : ∀ Z, Tendsto (fun k : ℕ => half U (t / 2 ^ (k + 1)) Z) atTop (𝓝 1) := fun Z => by
    have := ((h2.neg.mul_const (U Z)).div_const 2).rexp
    simpa [half] using this
  simpa [symKernel] using ((h3 X).mul h1).mul (h3 Y)

theorem dominated_symKernel_lastStep (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ}
    (ht : 0 < t) (k : ℕ) :
    Dominated (Real.exp (t * B)) t (symKernel U (t / 2 ^ (k + 1)) (lastStep k)) := by
  have := dominated_symKernel hU hB (by positivity : 0 < t / 2 ^ (k + 1)) (lastStep k)
  rwa [lastStep_add_one, mul_div_cancel₀ t (by positivity)] at this

/-- The traces of the symmetric product formula converge. -/
theorem tendsto_tr (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G] (hU : Measurable U)
    (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => tr L G (symKernel U (t / 2 ^ (k + 1)) (lastStep k))) atTop
      (𝓝 (tr L G (boundedKernel U t))) := by
  obtain ⟨M, _, hM⟩ := exists_per_bound (ι := ι) hL ht
  obtain ⟨M', _, hM'⟩ := exists_lattice_bound (ι := ι) hL ht
  have hD := dominated_symKernel_lastStep hU hB ht
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun π _ => ?_)
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (t * B) * M)
    (fun k => (integrableOn_per_diag (hD k) hL ht _).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun X => hM (hD k) X _) (ae_of_all _ fun X => ?_)
  refine tendsto_tsum_of_dominated_convergence
    ((hM' X (X ∘ (π : Equiv.Perm ι))).1.mul_left (Real.exp (t * B)))
    (fun u => tendsto_symKernel hU hB ht X _) (Eventually.of_forall fun k u => (hD k).le X _)

theorem symTrace_eq_tr [DecidableEq ι] (G : Subgroup (Equiv.Perm ι)) [Fintype G] (t : ℝ) :
    symTrace L G U t = tr L G (boundedKernel U t) := rfl

end BoseGas2D.Gas.Peierls
