-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.FieldBoundBoxes

/-!
# Particle numbers along the paths

A particle that is in a box at one time is near this box at the other times, or its path is long. So the
number of particles in a set of boxes changes with the time only by the number of visits of long paths.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.CountBound

variable {L : ℝ} {k n j r : ℕ}

open Classical in
/-- The number of visits of the boxes in `U` by paths of the class `S`. -/
@[expose] noncomputable def visitCount (L : ℝ) [NeZero k] (U : Finset (Fin 2 → ZMod k))
    (S : Set (Fin (r + 1) → Plane)) (w : Legs n j) : ℝ :=
  ∑ i, ((U.filter fun c => (fun k' : Fin (r + 1) => w i ⟨min k' j, by omega⟩) ∈ S ∧
    Visits L 0 c fun k' : Fin (r + 1) => w i ⟨min k' j, by omega⟩).card : ℝ)

theorem torusNorm_le_norm (L : ℝ) (z : Plane) : torusNorm L z ≤ ‖z‖ := by
  have h : BddBelow (range fun u : Fin 2 → ℤ => ‖z + period L u‖) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  have h1 : period L 0 = 0 := by ext i; simp [period]
  exact (ciInf_le h 0).trans_eq (by simp only [h1, add_zero])

/-- Points near a point in the central part of a box lie in the same box. -/
theorem boxOf_eq_of_core (hL : 0 < L) (hk : 0 < k) {x y : Plane} (hx : x ∈ boxCore L k)
    (h : ‖x - y‖ < L / k / 6) : boxOf L k y = boxOf L k x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  funext i
  have h1 : |x i - y i| < L / k / 6 := by
    have := PiLp.norm_apply_le (x - y) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans_lt h
  have h2 : |x i * k / L - y i * k / L| < 1 / 6 := by
    have h3 : x i * k / L - y i * k / L = (x i - y i) * (k / L) := by ring
    rw [h3, abs_mul, abs_of_pos (div_pos hk' hL)]
    calc _ < L / k / 6 * (k / L) := by gcongr
      _ = 1 / 6 := by field_simp
  obtain ⟨h4, h5⟩ := hx i
  obtain ⟨h6, h7⟩ := abs_lt.1 h2
  have h8 := Int.floor_add_fract (x i * k / L)
  have h9 : ⌊y i * k / L⌋ = ⌊x i * k / L⌋ := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  simp only [boxOf, h9]

/-- Comparison of two counts, with an additional term for the exceptions. -/
theorem card_filter_le_add {P Q : Fin n → Prop} [DecidablePred P] [DecidablePred Q] {a : Fin n → ℕ}
    (h : ∀ i, P i → Q i ∨ 1 ≤ a i) :
    ((Finset.univ.filter P).card : ℝ) ≤ (Finset.univ.filter Q).card + ∑ i, (a i : ℝ) := by
  have h1 : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card + ∑ i, a i := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hP : P i
    · rcases h i hP with h2 | h2
      · simp [hP, h2]
      · simp only [hP, ite_true]; omega
    · simp [hP]
  exact_mod_cast h1

section Paths

variable [NeZero k] {U : Finset (Fin 2 → ZMod k)} {w : Legs n j} {d : ℝ}

/-- A path is long or stays near each of its positions. -/
theorem long_or_near (w : Legs n j) (d : ℝ) (i : Fin n) {a b : Fin (j + 1)} (ha : (a : ℕ) ≤ r)
    (hb : (b : ℕ) ≤ r) :
    (fun k' : Fin (r + 1) => w i ⟨min k' j, by omega⟩) ∈ {l : Fin (r + 1) → Plane | IsLong d l} ∨
      ‖w i a - w i b‖ ≤ d := by
  rcases le_or_gt ‖w i a - w i b‖ d with h | h
  · exact .inr h
  · refine .inl ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ?_⟩
    have h1 : ∀ c : Fin (j + 1), (⟨min (c : ℕ) j, by omega⟩ : Fin (j + 1)) = c := fun c =>
      Fin.ext (min_eq_left (Nat.lt_succ_iff.1 c.2))
    simpa only [h1] using h

open Classical in
/-- A long path that is in a box of `U` at some time is counted. -/
theorem one_le_visits {S : Set (Fin (r + 1) → Plane)} (i : Fin n) {a : Fin (j + 1)} (ha : (a : ℕ) ≤ r)
    (hU : boxOf L k (w i a) ∈ U) (hS : (fun k' : Fin (r + 1) => w i ⟨min k' j, by omega⟩) ∈ S) :
    1 ≤ (U.filter fun c => (fun k' : Fin (r + 1) => w i ⟨min k' j, by omega⟩) ∈ S ∧
      Visits L 0 c fun k' : Fin (r + 1) => w i ⟨min k' j, by omega⟩).card := by
  refine Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hU, hS, ⟨a, by omega⟩, ?_⟩⟩
  have h1 : (⟨min (a : ℕ) j, by omega⟩ : Fin (j + 1)) = a :=
    Fin.ext (min_eq_left (Nat.lt_succ_iff.1 a.2))
  simp only [h1]
  exact FieldBound.subset_boxNear 0 _ (Finset.mem_singleton_self _)

/-- The particles in `U` at the time `0` are near `U` at the time `b`, up to long paths. -/
theorem boxCount_zero_le (hL : 0 < L) (hd : d < L / k) (U : Finset (Fin 2 → ZMod k)) (w : Legs n j)
    {b : Fin (j + 1)} (hb : (b : ℕ) ≤ r) :
    (boxCount L k U (fun i => w i 0) : ℝ) ≤ boxCount L k (boxNear 1 U) (fun i => w i b) +
      visitCount L U {l : Fin (r + 1) → Plane | IsLong d l} w := by
  classical
  unfold boxCount visitCount
  refine card_filter_le_add fun i hi => ?_
  rcases long_or_near w d i hb (a := b) (b := 0) (Nat.zero_le _) with h | h
  · exact .inr (one_le_visits i (a := 0) (Nat.zero_le _) hi h)
  · exact .inl (FieldBound.boxOf_mem_boxNear hL hi ((torusNorm_le_norm L _).trans_lt (h.trans_lt hd)))

/-- The particles in the central parts of `U` at the time `b` are in `U` at the time `0`, up to long
paths. -/
theorem coreCount_le (hL : 0 < L) (hd : d < L / k / 6) (U : Finset (Fin 2 → ZMod k)) (w : Legs n j)
    {b : Fin (j + 1)} (hb : (b : ℕ) ≤ r) :
    (coreCount L k U (fun i => w i b) : ℝ) ≤ boxCount L k U (fun i => w i 0) +
      visitCount L U {l : Fin (r + 1) → Plane | IsLong d l} w := by
  classical
  unfold boxCount visitCount coreCount
  refine card_filter_le_add fun i hi => ?_
  rcases long_or_near w d i hb (a := b) (b := 0) (Nat.zero_le _) with h | h
  · exact .inr (one_le_visits i hb hi.1 h)
  · refine .inl ?_
    rw [boxOf_eq_of_core hL (NeZero.pos k) hi.2 (h.trans_lt hd)]
    exact hi.1

end Paths

/-! ### Sums over the boxes -/

theorem boxCount_eq_sum (L : ℝ) (k : ℕ) (U : Finset (Fin 2 → ZMod k)) (X : Fin n → Plane) :
    (boxCount L k U X : ℝ) = ∑ b ∈ U, ((Finset.univ.filter fun i => boxOf L k (X i) = b).card : ℝ) := by
  have h : boxCount L k U X = ∑ b ∈ U, (Finset.univ.filter fun i => boxOf L k (X i) = b).card := by
    unfold boxCount
    rw [Finset.card_eq_sum_card_fiberwise (f := fun i => boxOf L k (X i)) (t := U)
      fun i hi => by simpa using hi]
    refine Finset.sum_congr rfl fun b hb => congrArg _ ?_
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hb
  exact_mod_cast h

theorem le_boxCount_of_many {X : Fin n → Plane} {U : Finset (Fin 2 → ZMod k)} {M : ℝ}
    (h : ∀ b ∈ U, M < (Finset.univ.filter fun i => boxOf L k (X i) = b).card) :
    M * U.card ≤ boxCount L k U X := by
  rw [boxCount_eq_sum, mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun b hb => (h b hb).le

theorem boxCount_le_of_few {X : Fin n → Plane} {U : Finset (Fin 2 → ZMod k)} {M : ℝ}
    (h : ∀ b ∈ U, (Finset.univ.filter fun i => boxOf L k (X i) = b).card < M) :
    boxCount L k U X ≤ M * U.card := by
  rw [boxCount_eq_sum, mul_comm, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun b hb => (h b hb).le

end BoseGas2D.Gas.CountBound
