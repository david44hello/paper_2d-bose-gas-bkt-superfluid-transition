-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LegsBasic

/-!
# Exponential sums over the lattice

Sums of `exp(-a |z + L u|)` over `u` in `ℤ²` are bounded uniformly in `z` and in `L ≥ 1`.
The arithmetic and geometric mean turns a Gaussian with the factor `exp(-c s)` into such an
exponential.
-/

@[expose] public section

open MeasureTheory Set

namespace BoseGas2D.Gas

/-! ### One-variable facts -/

theorem pow_mul_exp_le {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * Real.exp (-β * x) ≤ (n.factorial : ℝ) / β ^ n := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hβ.le hx) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hβ n)]
  linarith

theorem summable_exp_nat {β : ℝ} (hβ : 0 < β) : Summable fun n : ℕ => Real.exp (-β * n) := by
  have h := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hβ)
  exact h.congr fun n => by rw [mul_comm]

theorem exists_geom_le {β : ℝ} (hβ : 0 < β) :
    ∃ G : ℝ, 0 < G ∧ ∀ s : Finset ℕ, ∑ k ∈ s, Real.exp (-β * k) ≤ G :=
  ⟨∑' n : ℕ, Real.exp (-β * n), (summable_exp_nat hβ).tsum_pos (fun _ => (Real.exp_pos _).le) 0
    (Real.exp_pos _), fun s => (summable_exp_nat hβ).sum_le_tsum s fun _ _ => (Real.exp_pos _).le⟩

theorem summable_exp_abs_int {β : ℝ} (hβ : 0 < β) :
    Summable fun n : ℤ => Real.exp (-β * |(n : ℝ)|) := by
  refine Summable.of_nat_of_neg ?_ ?_ <;>
  · refine (summable_exp_nat hβ).congr fun n => ?_
    simp

/-! ### The product exponential on `ℤ²` -/

/-- The product of two exponentials on `ℤ²`. -/
noncomputable def latticeExp (β : ℝ) (u : Fin 2 → ℤ) : ℝ :=
  Real.exp (-β * |(u 0 : ℝ)|) * Real.exp (-β * |(u 1 : ℝ)|)

theorem latticeExp_pos (β : ℝ) (u : Fin 2 → ℤ) : 0 < latticeExp β u :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem summable_latticeExp {β : ℝ} (hβ : 0 < β) : Summable (latticeExp β) := by
  have h := (summable_exp_abs_int hβ).mul_of_nonneg (summable_exp_abs_int hβ)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  exact (finTwoArrowEquiv ℤ).summable_iff.2 h

/-! ### Norms of lattice translates -/

theorem abs_apply_le_norm (x : Plane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

theorem period_coord (L : ℝ) (u : Fin 2 → ℤ) (i : Fin 2) : period L u i = L * (u i : ℝ) := rfl

theorem norm_sq_period (L : ℝ) (u : Fin 2 → ℤ) :
    ‖period L u‖ ^ 2 = L ^ 2 * ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, period_coord, period_coord]
  ring

theorem abs_floor_add_le {L : ℝ} (hL : 1 ≤ L) (y : ℝ) (n : ℤ) :
    |((⌊y / L⌋ + n : ℤ) : ℝ)| - 1 ≤ |y + L * n| := by
  have hL0 : 0 < L := by linarith
  have heq : y + L * n = L * (y / L + n) := by field_simp
  have h1 : |y / L + n| ≤ |y + L * n| := by
    rw [heq, abs_mul, abs_of_pos hL0]
    exact le_mul_of_one_le_left (abs_nonneg _) hL
  have h2 : |((⌊y / L⌋ + n : ℤ) : ℝ)| ≤ |y / L + n| + 1 := by
    have h3 := Int.floor_le (y / L)
    have h4 := Int.lt_floor_add_one (y / L)
    push_cast
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (y / L + n)]
    · linarith [le_abs_self (y / L + n)]
  linarith

theorem exp_norm_add_period_le {β L : ℝ} (hβ : 0 < β) (hL : 1 ≤ L) (z : Plane) (u : Fin 2 → ℤ) :
    Real.exp (-β * ‖z + period L u‖) ≤
      Real.exp β * latticeExp (β / 2) ((fun i => ⌊z i / L⌋) + u) := by
  have h0 := (abs_floor_add_le hL (z 0) (u 0)).trans (abs_apply_le_norm (z + period L u) 0)
  have h1 := (abs_floor_add_le hL (z 1) (u 1)).trans (abs_apply_le_norm (z + period L u) 1)
  unfold latticeExp
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  simp only [Pi.add_apply]
  nlinarith

/-- The sum over the images is bounded uniformly in the point and in the side. -/
theorem exists_image_sum_le {β : ℝ} (hβ : 0 < β) :
    ∃ S : ℝ, 0 < S ∧ ∀ (L : ℝ) (z : Plane), 1 ≤ L →
      (Summable fun u : Fin 2 → ℤ => Real.exp (-β * ‖z + period L u‖)) ∧
        ∑' u : Fin 2 → ℤ, Real.exp (-β * ‖z + period L u‖) ≤ S := by
  have hsum := summable_latticeExp (half_pos hβ)
  refine ⟨Real.exp β * ∑' u, latticeExp (β / 2) u, mul_pos (Real.exp_pos _)
    (hsum.tsum_pos (fun u => (latticeExp_pos _ u).le) 0 (latticeExp_pos _ 0)), fun L z hL => ?_⟩
  have hshift : Summable fun u : Fin 2 → ℤ =>
      Real.exp β * latticeExp (β / 2) ((fun i => ⌊z i / L⌋) + u) :=
    ((Equiv.addLeft (fun i => ⌊z i / L⌋ : Fin 2 → ℤ)).summable_iff.2 hsum).mul_left _
  have hs : Summable fun u : Fin 2 → ℤ => Real.exp (-β * ‖z + period L u‖) :=
    hshift.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (exp_norm_add_period_le hβ hL z)
  refine ⟨hs, (hs.tsum_le_tsum (exp_norm_add_period_le hβ hL z) hshift).trans_eq ?_⟩
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addLeft (fun i => ⌊z i / L⌋ : Fin 2 → ℤ)).tsum_eq (latticeExp (β / 2))

/-! ### The arithmetic and geometric mean -/

/-- The rate of the spatial decay. -/
noncomputable def chainRate (b c : ℝ) : ℝ := √(c / (2 * b))

theorem chainRate_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : 0 < chainRate b c :=
  Real.sqrt_pos.2 (by positivity)

theorem chainRate_mul_le {b c s r : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    chainRate b c * r ≤ c * s / 2 + r ^ 2 / (4 * (s * b)) := by
  have hsq : chainRate b c ^ 2 = c / (2 * b) := Real.sq_sqrt (by positivity)
  have h : c * s / 2 + r ^ 2 / (4 * (s * b)) - chainRate b c * r =
      (r - 2 * chainRate b c * s * b) ^ 2 / (4 * (s * b)) := by
    rw [sub_sq, mul_pow, mul_pow, mul_pow, hsq]
    field_simp
    ring
  have h' : 0 ≤ (r - 2 * chainRate b c * s * b) ^ 2 / (4 * (s * b)) := by positivity
  linarith

theorem exp_mul_heat_le {b c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 1 ≤ s) (x : Plane) :
    Real.exp (-c * s) * heat (s * b) x ≤
      (4 * Real.pi * b)⁻¹ * (Real.exp (-(c / 2) * s) * Real.exp (-chainRate b c * ‖x‖)) := by
  have hs0 : 0 < s := by linarith
  have hexp : Real.exp (-c * s) * Real.exp (-‖x‖ ^ 2 / (4 * (s * b))) ≤
      Real.exp (-(c / 2) * s) * Real.exp (-chainRate b c * ‖x‖) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, neg_div]
    linarith [chainRate_mul_le (r := ‖x‖) hb hc hs0]
  have hinv : (4 * Real.pi * (s * b))⁻¹ ≤ (4 * Real.pi * b)⁻¹ := by
    have := Real.pi_pos
    refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_mul_of_one_le_left hb.le hs
  unfold heat
  calc _ = (4 * Real.pi * (s * b))⁻¹ *
        (Real.exp (-c * s) * Real.exp (-‖x‖ ^ 2 / (4 * (s * b)))) := by ring
    _ ≤ _ := mul_le_mul hinv hexp (by positivity) (by have := Real.pi_pos; positivity)

theorem torusNorm_le (L : ℝ) (z : Plane) (u : Fin 2 → ℤ) : torusNorm L z ≤ ‖z + period L u‖ :=
  ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u

end BoseGas2D.Gas
