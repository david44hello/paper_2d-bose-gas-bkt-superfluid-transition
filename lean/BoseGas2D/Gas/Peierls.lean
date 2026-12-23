-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PeierlsSmall

/-!
# The Peierls lower bound for the trace

With `n = 2^(k+1)` steps of length `h = t / n` the Bessel bound and convexity give
`∑ ‖ξ_a‖² (⟨ξ_a, A ξ_a⟩ / ‖ξ_a‖²)^n ≤ b Tr A^n` for `A = exp(-hU/2) exp(hΔ) exp(-hU/2)`. The limit
`k → ∞` is the claim.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BoseGas2D.Gas.Peierls

open Trotter

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ} {U f : (ι → Plane) → ℝ} {B : ℝ}

omit [DecidableEq ι] in
/-- A Lipschitz function on the torus is bounded. -/
theorem obs_of_lipschitz (hL : 0 < L) {C : ℝ≥0} (hC : LipschitzWith C f) (hp : IsPeriodic L f) :
    Obs L f := by
  have hper : ∀ X u, f (X + lat L u) = f X := fun X u => hp X u
  refine ⟨hC.continuous.measurable, ⟨|f 0| + C * (2 * L), by positivity, fun X => ?_⟩, hper⟩
  obtain ⟨u, hu⟩ := mem_iUnion.1 (iUnion_tile (ι := ι) hL ▸ mem_univ X)
  have h1 : f X = f (X - lat L u) := by rw [← hper (X - lat L u) u, sub_add_cancel]
  have h2 : ‖X - lat L u‖ ≤ 2 * L :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => norm_le_of_mem_cell (hu i)
  have h3 := hC.dist_le_mul (X - lat L u) 0
  rw [Real.dist_eq, dist_zero_right] at h3
  have h4 := abs_sub_abs_le_abs_sub (f (X - lat L u)) (f 0)
  have h5 := mul_le_mul_of_nonneg_left h2 C.coe_nonneg
  rw [h1]
  linarith

/-- The step `t / n`, which is positive also for `n = 0`. -/
def step (t : ℝ) (n : ℕ) : ℝ := t / max (n : ℝ) 1

theorem step_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < step t n :=
  div_pos ht (lt_max_of_lt_right one_pos)

theorem mul_step {t : ℝ} {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * step t n = t := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≠ 0 := by positivity
  rw [step, max_eq_left h1]
  field_simp

theorem tendsto_step_zero (t : ℝ) : Tendsto (step t) atTop (𝓝 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [step, max_eq_left h1]

theorem step_two_pow (t : ℝ) (k : ℕ) : step t (2 ^ (k + 1)) = t / 2 ^ (k + 1) := by
  have h1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
  rw [step]
  push_cast
  rw [max_eq_left h1]

theorem tendsto_two_pow : Tendsto (fun k : ℕ => 2 ^ (k + 1)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)

/-- The powers of the normalized expectation value of one step converge to an exponential of the
energy. -/
theorem exists_tendsto_pow (hL : 0 < L) {C : ℝ≥0} (hf : Obs L f) (hC : LipschitzWith C f)
    (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U) {t : ℝ} (ht : 0 < t)
    (hN : 0 < ∫ X in cells ι L, f X ^ 2) :
    ∃ r, Real.exp (-t * (formEnergy L U f / ∫ X in cells ι L, f X ^ 2)) ≤ r ∧
      Tendsto (fun k : ℕ => ((∫ X in cells ι L, f X * act (symKernel U (t / 2 ^ (k + 1)) 0) f X) /
        ∫ X in cells ι L, f X ^ 2) ^ 2 ^ (k + 1)) atTop (𝓝 r) := by
  obtain ⟨q, hq, hlim⟩ := exists_tendsto_defect hL hf hC hU hB hUp
  set N := ∫ X in cells ι L, f X ^ 2
  have h1 := hlim (step t) (step_pos ht) (tendsto_step_zero t)
  set e : ℕ → ℝ := fun n => ∫ X in cells ι L, f X * act (symKernel U (step t n) 0) f X with he
  refine ⟨Real.exp (-t * (q / N)), Real.exp_le_exp.2 ?_, ?_⟩
  · have := div_le_div_of_nonneg_right hq hN.le
    nlinarith
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (e n / N - 1)) atTop (𝓝 (-t * (q / N))) := by
    refine ((h1.div_const N).const_mul (-t)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h3 := mul_step (t := t) hn
    have h4 := (step_pos ht n).ne'
    have h5 : -t * ((step t n)⁻¹ * (N - e n) / N) =
        -((n : ℝ) * step t n) * ((step t n)⁻¹ * (N - e n) / N) := by rw [h3]
    refine h5.trans ?_
    field_simp
    ring
  have h6 := (Real.tendsto_one_add_pow_exp_of_tendsto h2).comp tendsto_two_pow
  refine h6.congr fun k => ?_
  simp only [Function.comp_apply, he, step_two_pow]
  rw [add_sub_cancel]

/-- **Lower bound (Peierls).** For Lipschitz functions `ξ_a` with the symmetry `G` and the Bessel
bound `b ≥ 0`. -/
theorem main {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    (hUG : IsInvariant G U) {t : ℝ} (ht : 0 < t) {α : Type*} [Fintype α]
    (ξ : α → (ι → Plane) → ℝ) (hξ : ∀ a, ∃ C, LipschitzWith C (ξ a)) (hξp : ∀ a, IsPeriodic L (ξ a))
    (hξG : ∀ a, IsInvariant G (ξ a)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ c : α → ℝ, ∫ X in cells ι L, (∑ a, c a * ξ a X) ^ 2 ≤ b * ∑ a, c a ^ 2) :
    ∑ a, (∫ X in cells ι L, ξ a X ^ 2) *
        Real.exp (-t * (formEnergy L U (ξ a) / ∫ X in cells ι L, ξ a X ^ 2)) ≤
      b * symTrace L G U t := by
  have hobs : ∀ a, Obs L (ξ a) := fun a => by
    obtain ⟨C, hC⟩ := hξ a
    exact obs_of_lipschitz hL hC (hξp a)
  have hh : ∀ k : ℕ, 0 < t / 2 ^ (k + 1) := fun k => by positivity
  have hN0 : ∀ a, 0 ≤ ∫ X in cells ι L, ξ a X ^ 2 := fun a => integral_nonneg fun X => sq_nonneg _
  have hgood : ∀ k : ℕ, Good L G (Real.exp (t / 2 ^ (k + 1) * B)) (t / 2 ^ (k + 1))
      (symKernel U (t / 2 ^ (k + 1)) 0) := fun k => good_symKernel hU hB hUp hUG (hh k)
  have hterm : ∀ a, ∃ (r : ℝ) (x : ℕ → ℝ),
      (∫ X in cells ι L, ξ a X ^ 2) *
        Real.exp (-t * (formEnergy L U (ξ a) / ∫ X in cells ι L, ξ a X ^ 2)) ≤ r ∧
      Tendsto x atTop (𝓝 r) ∧ ∀ k, x k ≤ ∫ X in cells ι L,
        ξ a X * act (sq (symKernel U (t / 2 ^ (k + 1)) 0) (k + 1)) (ξ a) X := fun a => by
    obtain ⟨C, hC⟩ := hξ a
    rcases (hN0 a).eq_or_lt with h0 | h0
    · refine ⟨0, fun _ => 0, by rw [← h0, zero_mul], tendsto_const_nhds, fun k => ?_⟩
      obtain ⟨c', t', ht', h'⟩ := (hgood k).sq (hh k) k
      rw [sq, h'.integral_act_comp hL ht' (hobs a)]
      exact integral_nonneg fun X => sq_nonneg _
    · obtain ⟨r, hr, hlim⟩ := exists_tendsto_pow hL (hobs a) hC hU hB hUp ht h0
      refine ⟨_, _, mul_le_mul_of_nonneg_left hr h0.le, hlim.const_mul _, fun k => ?_⟩
      have h1 := (hgood k).pow_le hL (hh k) (hobs a) h0 k
      rw [le_div_iff₀ h0] at h1
      rwa [mul_comm]
  choose r x hr hx hle using hterm
  refine (Finset.sum_le_sum fun a _ => hr a).trans ?_
  rw [symTrace_eq_tr]
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun a _ => hx a)
    ((tendsto_tr hL G hU hB ht).const_mul b) fun k => ?_
  refine (Finset.sum_le_sum fun a _ => hle a k).trans ?_
  obtain ⟨c', t', ht', h'⟩ := (hgood k).sq (hh k) k
  have h1 := h'.sum_le_tr hL ht' hobs hξG hb0 hb
  have h2 := sq_symKernel hU hB (hh k) (k + 1)
  rw [show lastStep k = 2 ^ (k + 1) - 1 from rfl, ← h2]
  exact h1

omit [DecidableEq ι] in
/-- The Bessel bound of a nonempty family is nonnegative. -/
theorem bessel_nonneg {α : Type*} [Fintype α] [Nonempty α] {ξ : α → (ι → Plane) → ℝ} {b : ℝ}
    (hb : ∀ c : α → ℝ, ∫ X in cells ι L, (∑ a, c a * ξ a X) ^ 2 ≤ b * ∑ a, c a ^ 2) : 0 ≤ b := by
  have h1 := (integral_nonneg fun X => sq_nonneg _).trans (hb fun _ => 1)
  have h2 : (0 : ℝ) < ∑ _a : α, (1 : ℝ) ^ 2 := by
    simp [Fintype.card_pos]
  exact nonneg_of_mul_nonneg_left h1 h2

/-- The lower bound for a nonempty family. -/
theorem main_of_nonempty {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    (hUG : IsInvariant G U) {t : ℝ} (ht : 0 < t) {α : Type*} [Fintype α] [Nonempty α]
    (ξ : α → (ι → Plane) → ℝ) (hξ : ∀ a, ∃ C, LipschitzWith C (ξ a)) (hξp : ∀ a, IsPeriodic L (ξ a))
    (hξG : ∀ a, IsInvariant G (ξ a)) {b : ℝ}
    (hb : ∀ c : α → ℝ, ∫ X in cells ι L, (∑ a, c a * ξ a X) ^ 2 ≤ b * ∑ a, c a ^ 2) :
    ∑ a, (∫ X in cells ι L, ξ a X ^ 2) *
        Real.exp (-t * (formEnergy L U (ξ a) / ∫ X in cells ι L, ξ a X ^ 2)) ≤
      b * symTrace L G U t :=
  main hL G hU hB hUp hUG ht ξ hξ hξp hξG (bessel_nonneg hb) hb

/-- The trace is positive. -/
theorem symTrace_pos {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    (hUG : IsInvariant G U) {t : ℝ} (ht : 0 < t) : 0 < symTrace L G U t := by
  have hV : 0 < volume.real (cells ι L) :=
    ENNReal.toReal_pos (volume_cells_pos hL).ne' (volume_cells_ne_top L)
  have h := main hL G hU hB hUp hUG ht (fun (_ : Unit) (_ : ι → Plane) => (1 : ℝ))
    (fun _ => ⟨0, LipschitzWith.const 1⟩) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) hV.le
    (fun c => by simp [mul_comm])
  have h1 : 0 < volume.real (cells ι L) * symTrace L G U t := by
    refine lt_of_lt_of_le ?_ h
    simp only [Finset.univ_unique, Finset.sum_singleton, one_pow, integral_const, smul_eq_mul,
      mul_one, measureReal_restrict_apply_univ]
    exact mul_pos hV (Real.exp_pos _)
  exact (mul_pos_iff_of_pos_left hV).1 h1

/-- Without `0 ≤ b` the bound fails for the empty family: its left side is zero, and the Bessel
bound holds for every `b`. -/
theorem not_le_of_isEmpty {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    (hUG : IsInvariant G U) {t : ℝ} (ht : 0 < t) (ξ : Empty → (ι → Plane) → ℝ) {b : ℝ}
    (hb : b < 0) :
    (∀ c : Empty → ℝ, ∫ X in cells ι L, (∑ a, c a * ξ a X) ^ 2 ≤ b * ∑ a, c a ^ 2) ∧
      ¬ ∑ a, (∫ X in cells ι L, ξ a X ^ 2) *
          Real.exp (-t * (formEnergy L U (ξ a) / ∫ X in cells ι L, ξ a X ^ 2)) ≤
        b * symTrace L G U t := by
  refine ⟨fun c => by simp, ?_⟩
  simpa using mul_neg_of_neg_of_pos hb (symTrace_pos hL G hU hB hUp hUG ht)

end BoseGas2D.Gas.Peierls
