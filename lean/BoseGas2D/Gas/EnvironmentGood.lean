-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.EnvironmentVisits
public import BoseGas2D.Gas.Reserve
import BoseGas2D.Gas.EnvironmentMean
import BoseGas2D.Gas.RemovalBoxes
import BoseGas2D.Gas.LegsBasic

/-!
# The kinds of failure

If no box near `x` fails in one of 13 ways, then the surroundings of `x` are good.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Environment

/-- The kinds of failure: too few, too many, or too many crowded particles at one of the three cuts,
too many long visitors or an irregular visitor among the first or the second arms. -/
abbrev Kind : Type := Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Bool ⊕ Bool

variable {n j j' : ℕ}

/-- The three cuts. -/
def cutTime (hj : 2 * (j' + 1) ≤ j) (a : Fin 3) : Fin (j + 1) := ⟨a * (j' + 1), by
  have h : (a : ℕ) * (j' + 1) ≤ 2 * (j' + 1) := Nat.mul_le_mul_right _ (by omega)
  omega⟩

/-- The beginning of the first and of the second arms. -/
def armStart (j' : ℕ) (e : Bool) : ℕ := if e then j' + 1 else 0

theorem armStart_le (hj : 2 * (j' + 1) ≤ j) (e : Bool) : armStart j' e + (j' + 1) ≤ j := by
  unfold armStart
  split_ifs <;> omega

open Classical in
/-- The number of particles in the box `y` at the time `a`. -/
def countAt (L : ℝ) (k : ℕ) (a : Fin (j + 1)) (y : Fin 2 → ZMod k) (w : Legs n j) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (w i a) = y).card

open Classical in
/-- The number of particles in the box `y` that have another particle within the distance `d`. -/
def crowdAt (L d : ℝ) (k : ℕ) (a : Fin (j + 1)) (y : Fin 2 → ZMod k) (w : Legs n j) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (w i a) = y ∧
    ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ d).card

/-- The configurations for which the box `y` has a failure of the given kind. -/
def failure (L d lo hi cr : ℝ) {k : ℕ} [NeZero k] (hj : 2 * (j' + 1) ≤ j)
    (S₁ S₂ : Set (Fin (j' + 1 + 1) → Plane)) : Kind → (Fin 2 → ZMod k) → Set (Legs n j)
  | .inl a, y => {w | (countAt L k (cutTime hj a) y w : ℝ) < lo}
  | .inr (.inl a), y => {w | hi < countAt L k (cutTime hj a) y w}
  | .inr (.inr (.inl a)), y => {w | cr < crowdAt L d k (cutTime hj a) y w}
  | .inr (.inr (.inr (.inl e))), y =>
    {w | cr ≤ visitors L 150 S₁ (fun i => armAt (armStart j' e) (armStart_le hj e) (w i)) y}
  | .inr (.inr (.inr (.inr e))), y =>
    {w | 1 ≤ (visitors L 150 S₂ (fun i => armAt (armStart j' e) (armStart_le hj e) (w i)) y : ℝ)}

theorem measurable_countAt (L : ℝ) (k : ℕ) (a : Fin (j + 1)) (y : Fin 2 → ZMod k) :
    Measurable fun w : Legs n j => (countAt L k a y w : ℝ) := by
  classical
  unfold countAt
  refine measurable_card_filter (fun i (w : Legs n j) => boxOf L k (w i a) = y) fun i => ?_
  have h : Measurable fun w : Legs n j => w i a := by fun_prop
  exact h (Removal.measurableSet_boxOf L k {y})

theorem measurable_crowdAt (L d : ℝ) (k : ℕ) (a : Fin (j + 1)) (y : Fin 2 → ZMod k) :
    Measurable fun w : Legs n j => (crowdAt L d k a y w : ℝ) := by
  classical
  unfold crowdAt
  refine measurable_card_filter (fun i (w : Legs n j) => boxOf L k (w i a) = y ∧
    ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ d) fun i => ?_
  have h : Measurable fun w : Legs n j => w i a := by fun_prop
  refine (h (Removal.measurableSet_boxOf L k {y})).inter ?_
  have h2 : {w : Legs n j | ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ d} =
      ⋃ i', {w : Legs n j | i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ d} := by
    ext w
    simp
  change MeasurableSet {w : Legs n j | ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ d}
  rw [h2]
  refine MeasurableSet.iUnion fun i' => (MeasurableSet.const _).inter ?_
  exact measurableSet_le ((measurable_torusNorm L).comp (by fun_prop)) measurable_const

theorem measurableSet_failure (L d lo hi cr : ℝ) {k : ℕ} [NeZero k] (hj : 2 * (j' + 1) ≤ j)
    {S₁ S₂ : Set (Fin (j' + 1 + 1) → Plane)} (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂) (t : Kind)
    (y : Fin 2 → ZMod k) :
    MeasurableSet (failure (n := n) L d lo hi cr hj S₁ S₂ t y) := by
  have harm : ∀ e, Measurable fun (w : Legs n j) (i : Fin n) =>
      armAt (armStart j' e) (armStart_le hj e) (w i) := fun e => by
    unfold armAt
    fun_prop
  rcases t with a | a | a | e | e
  · exact measurableSet_lt (measurable_countAt L k _ y) measurable_const
  · exact measurableSet_lt measurable_const (measurable_countAt L k _ y)
  · exact measurableSet_lt measurable_const (measurable_crowdAt L d k _ y)
  · exact measurableSet_le measurable_const ((measurable_visitors L 150 n h₁ y).comp (harm e))
  · exact measurableSet_le measurable_const ((measurable_visitors L 150 n h₂ y).comp (harm e))

/-! ### The arms with their ends -/

theorem withEnd_first (hj : 2 * (j' + 1) ≤ j) (w : Fin (j + 1) → Plane) :
    withEnd (firstArm hj w) (secondArm hj w 0) =
      armAt (armStart j' false) (armStart_le hj false) w := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [withEnd, armAt, armStart, secondArm]
  · simp [withEnd, armAt, armStart, firstArm]

theorem withEnd_second (hj : 2 * (j' + 1) ≤ j) (w : Fin (j + 1) → Plane) :
    withEnd (secondArm hj w) (secondAnchor hj w) =
      armAt (armStart j' true) (armStart_le hj true) w := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [withEnd, armAt, armStart, secondAnchor, Fin.snoc_last, Fin.val_last, ite_true]
    congr 1
    exact Fin.ext (by simp only; omega)
  · simp [withEnd, armAt, armStart, secondArm]

/-! ### Good surroundings -/

theorem isGoodEnvironment_of_no_failure {ρ L ζ c C a₀ D ε c₀ C₀ h : ℝ} {k : ℕ} [NeZero k]
    (hj : 2 * (j' + 1) ≤ j) (w : Legs n j) (x : Fin 2 → ZMod k)
    (hno : ∀ t, ∀ y ∈ boxNear 200 {x}, w ∉ failure L (ζ / √ρ) (c * (ρ * (L / k) ^ 2))
      (C * (ρ * (L / k) ^ 2)) (a₀ * (ρ * (L / k) ^ 2)) hj
      {l | IsLong (D * √((j' + 1) * h)) l} {l | ¬IsRegularArm ρ ε c₀ C₀ h l} t y) :
    IsGoodEnvironment ρ L ζ c C a₀ D ε c₀ C₀ h (fun i => firstArm hj (w i))
      (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i)) x := by
  classical
  have hx : x ∈ boxNear 200 {x} := Removal.subset_boxNear 200 {x} (Finset.mem_singleton_self x)
  have hcount : ∀ (a : Fin 3), ∀ y ∈ boxNear 200 {x},
      c * (ρ * (L / k) ^ 2) ≤ countAt L k (cutTime hj a) y w ∧
      countAt L k (cutTime hj a) y w ≤ C * (ρ * (L / k) ^ 2) ∧
      crowdAt L (ζ / √ρ) k (cutTime hj a) y w ≤ a₀ * (ρ * (L / k) ^ 2) := fun a y hy =>
    ⟨not_lt.1 (hno (.inl a) y hy), not_lt.1 (hno (.inr (.inl a)) y hy),
      not_lt.1 (hno (.inr (.inr (.inl a))) y hy)⟩
  have hlong : ∀ e, (visitors L 150 {l | IsLong (D * √((j' + 1) * h)) l}
      (fun i => armAt (armStart j' e) (armStart_le hj e) (w i)) x : ℝ) ≤ a₀ * (ρ * (L / k) ^ 2) :=
    fun e => (not_le.1 (hno (.inr (.inr (.inr (.inl e)))) x hx)).le
  have hreg : ∀ e i, Visits L 150 x (armAt (armStart j' e) (armStart_le hj e) (w i)) →
      IsRegularArm ρ ε c₀ C₀ h (armAt (armStart j' e) (armStart_le hj e) (w i)) := by
    intro e i hi
    by_contra hcon
    refine hno (.inr (.inr (.inr (.inr e)))) x hx ?_
    have h1 : 1 ≤ visitors L 150 {l | ¬IsRegularArm ρ ε c₀ C₀ h l}
        (fun i => armAt (armStart j' e) (armStart_le hj e) (w i)) x := one_le_visitors hcon hi
    change (1 : ℝ) ≤ _
    exact_mod_cast h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (fun i => firstArm hj (w i) 0) = fun i => w i (cutTime hj 0) := by
      funext i
      simp [firstArm, cutTime]
    have h1 : (fun i => secondArm hj (w i) 0) = fun i => w i (cutTime hj 1) := by
      funext i
      simp [secondArm, cutTime]
    have h2 : (fun i => secondAnchor hj (w i)) = fun i => w i (cutTime hj 2) := by
      funext i
      simp [secondAnchor, cutTime]
    intro X hX y hy
    rw [h0, h1, h2] at hX
    rcases hX with rfl | rfl | rfl
    · exact hcount 0 y hy
    · exact hcount 1 y hy
    · exact hcount 2 y hy
  · simp_rw [withEnd_first]
    exact hlong false
  · simp_rw [withEnd_second]
    exact hlong true
  · simp_rw [withEnd_first]
    exact hreg false
  · simp_rw [withEnd_second]
    exact hreg true

open Classical in
/-- The number of points near the box `x`. -/
theorem card_near_le {L M : ℝ} {k : ℕ} [NeZero k] {r r' : ℕ} (hr : r ≤ r') (hM : 0 ≤ M)
    (X : Fin n → Plane) (x : Fin 2 → ZMod k)
    (h : ∀ y ∈ boxNear r' {x}, ((Finset.univ.filter fun i => boxOf L k (X i) = y).card : ℝ) ≤ M) :
    ((Finset.univ.filter fun i => boxOf L k (X i) ∈ boxNear r {x}).card : ℝ) ≤
      (2 * r + 1) ^ 2 * M := by
  have h1 : (Finset.univ.filter fun i => boxOf L k (X i) ∈ boxNear r {x}).card =
      ∑ y ∈ boxNear r {x}, (Finset.univ.filter fun i => boxOf L k (X i) = y).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun i => boxOf L k (X i))
      (s := Finset.univ.filter fun i => boxOf L k (X i) ∈ boxNear r {x}) (t := boxNear r {x})
      fun i hi => (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2]
    refine Finset.sum_congr rfl fun y hy => ?_
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
  have hsub : boxNear r {x} ⊆ boxNear r' {x} := by
    intro y hy
    simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨c', h1, h2⟩ := hy
    exact ⟨c', h1, fun i => (h2 i).trans hr⟩
  have h2 : ((boxNear r {x} : Finset (Fin 2 → ZMod k)).card : ℝ) ≤ (2 * r + 1) ^ 2 := by
    have := Removal.card_boxNear_le r ({x} : Finset (Fin 2 → ZMod k))
    rw [Finset.card_singleton, one_mul] at this
    exact_mod_cast this
  rw [h1]
  push_cast
  calc _ ≤ ∑ _y ∈ boxNear r {x}, M := Finset.sum_le_sum fun y hy => h y (hsub hy)
    _ = (boxNear r {x} : Finset (Fin 2 → ZMod k)).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-! ### The probability of the single kinds -/

theorem gridMean_if_le {v : ℝ → ℝ≥0∞} {L T : ℝ} {m : ℕ} {E F : Legs n j → Prop} {_ : DecidablePred E}
    {_ : DecidablePred F} (h : ∀ w, E w → F w) :
    gridMean v L T m (fun w : Legs n j => if E w then 1 else 0) ≤
      gridMean v L T m (fun w : Legs n j => if F w then 1 else 0) := by
  refine gridMean_mono fun w => ?_
  by_cases hw : E w
  · rw [ite_eq_left hw, ite_eq_left (h w hw)]
  · rw [ite_eq_right hw]
    exact zero_le

open Classical in
theorem gridMean_failure_le {v : ℝ → ℝ≥0∞} {L T d lo hi cr : ℝ} {m k : ℕ} [NeZero k]
    (hj : 2 * (j' + 1) ≤ j) {S₁ S₂ : Set (Fin (j' + 1 + 1) → Plane)} {U : Finset (Fin 2 → ZMod k)}
    {R : ℝ≥0∞}
    (h₁ : ∀ a : Fin (j + 1), gridMean v L T m (fun w : Legs n j => if ∀ b ∈ U,
      (Finset.univ.filter fun i => boxOf L k (w i a) = b).card < lo then 1 else 0) ≤ R)
    (h₂ : ∀ a : Fin (j + 1), gridMean v L T m (fun w : Legs n j => if ∀ b ∈ U,
      hi < (Finset.univ.filter fun i => boxOf L k (w i a) = b).card then 1 else 0) ≤ R)
    (h₃ : ∀ a : Fin (j + 1), gridMean v L T m (fun w : Legs n j => if ∀ b ∈ U,
      cr < (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
        ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ d).card then 1 else 0) ≤ R)
    (h₄ : ∀ (a : ℕ) (ha : a + (j' + 1) ≤ j), gridMean v L T m (fun w : Legs n j => if ∀ c ∈ U,
      cr ≤ visitors L 150 S₁ (fun i => armAt a ha (w i)) c then 1 else 0) ≤ R)
    (h₅ : ∀ (a : ℕ) (ha : a + (j' + 1) ≤ j), gridMean v L T m (fun w : Legs n j => if ∀ c ∈ U,
      (1 : ℝ) ≤ visitors L 150 S₂ (fun i => armAt a ha (w i)) c then 1 else 0) ≤ R) (t : Kind) :
    gridMean v L T m (fun w : Legs n j =>
      if ∀ y ∈ U, w ∈ failure L d lo hi cr hj S₁ S₂ t y then 1 else 0) ≤ R := by
  rcases t with a | a | a | e | e
  · exact le_trans (gridMean_if_le fun w h y hy => h y hy) (h₁ (cutTime hj a))
  · exact le_trans (gridMean_if_le fun w h y hy => h y hy) (h₂ (cutTime hj a))
  · exact le_trans (gridMean_if_le fun w h y hy => h y hy) (h₃ (cutTime hj a))
  · exact le_trans (gridMean_if_le fun w h y hy => h y hy) (h₄ _ (armStart_le hj e))
  · exact le_trans (gridMean_if_le fun w h y hy => h y hy) (h₅ _ (armStart_le hj e))

end BoseGas2D.Gas.Environment
