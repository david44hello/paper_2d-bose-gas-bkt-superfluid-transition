-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.State
public import BoseGas2D.Planar.Vote

/-!
# The fields at the next scale

The construction in Lemma 3.1. At each center of the net a posterior probability decides whether to
vote, and a test charge is rounded to an integer proposal. After the election the neutral clusters
are transported away.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

/-! ### Rounding -/

/-- The nearest integer, with half ties towards zero. -/
def roundZero (s : ℝ) : ℤ := if 0 ≤ s then ⌈s - 1 / 2⌉ else ⌊s + 1 / 2⌋

lemma roundZero_neg (s : ℝ) : roundZero (-s) = -roundZero s := by
  unfold roundZero
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [if_pos (by linarith), if_neg (by linarith), ← Int.ceil_neg]; congr 1; ring
  · norm_num
  · rw [if_neg (by linarith), if_pos h.le, ← Int.floor_neg]; congr 1; ring

lemma roundZero_eq {s : ℝ} {q : ℤ} (h : |s - q| < 1 / 2) : roundZero s = q := by
  rw [abs_lt] at h
  unfold roundZero
  split_ifs with h0
  · rw [Int.ceil_eq_iff]; constructor <;> linarith
  · rw [Int.floor_eq_iff]; constructor <;> linarith

lemma abs_roundZero_le (s : ℝ) : |(roundZero s : ℝ)| ≤ |s| + 1 := by
  unfold roundZero
  split_ifs with h0
  · have h₁ := Int.le_ceil (s - 1 / 2)
    have h₂ := Int.ceil_lt_add_one (s - 1 / 2)
    rw [abs_le, abs_of_nonneg h0]; constructor <;> linarith
  · push Not at h0
    have h₁ := Int.floor_le (s + 1 / 2)
    have h₂ := Int.lt_floor_add_one (s + 1 / 2)
    rw [abs_le, abs_of_neg h0]; constructor <;> linarith

lemma measurable_roundZero : Measurable roundZero :=
  Measurable.ite measurableSet_Ici (Int.measurable_ceil.comp (measurable_id.sub_const _))
    (Int.measurable_floor.comp (measurable_id.add_const _))

/-! ### Cutoffs -/

omit [NeZero n] in
lemma cutoff_nonneg (r a b : ℕ) (z x : Vertex n) : 0 ≤ cutoff r a b z x := le_max_left _ _

omit [NeZero n] in
lemma cutoff_le_one (r a b : ℕ) (z x : Vertex n) : cutoff r a b z x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

omit [NeZero n] in
lemma cutoff_eq_one {r a b : ℕ} (hr : 0 < r) (hab : a < b) {z x : Vertex n}
    (h : supDist x z ≤ a * r) : cutoff r a b z x = 1 := by
  have h₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have h₁ : (a : ℝ) < b := by exact_mod_cast hab
  have h₂ : (supDist x z : ℝ) ≤ a * r := by exact_mod_cast h
  have h₃ : 0 < ((b : ℝ) - a) * r := mul_pos (by linarith) h₀
  have : 1 ≤ ((b : ℝ) * r - supDist x z) / ((b - a) * r) := by
    rw [le_div_iff₀ h₃]; nlinarith
  unfold cutoff
  rw [min_eq_left this, max_eq_right zero_le_one]

omit [NeZero n] in
lemma cutoff_eq_zero {r a b : ℕ} (hab : a < b) {z x : Vertex n} (h : b * r ≤ supDist x z) :
    cutoff r a b z x = 0 := by
  have h₁ : (a : ℝ) < b := by exact_mod_cast hab
  have h₂ : (b : ℝ) * r ≤ supDist x z := by exact_mod_cast h
  have : ((b : ℝ) * r - supDist x z) / ((b - a) * r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  unfold cutoff
  rw [min_eq_right (this.trans zero_le_one), max_eq_left this]

namespace ScaleState

variable {r : ℕ} (S : ScaleState n r)

/-! ### Events at a center -/

/-- The total charge in the patch `B_{300r}(z)`. -/
def patchCharge (m : Mask n) (z : Vertex n) (ξ : Edge n → ℝ) : ℤ :=
  ∑ u ∈ ball z (300 * r), S.k m ξ u

/-- Two marks in the patch are more than `12 r` apart. -/
def wide (m : Mask n) (z : Vertex n) : Set (Edge n → ℝ) :=
  {ξ | ∃ u u', S.k m ξ u ≠ 0 ∧ S.k m ξ u' ≠ 0 ∧ supDist u z ≤ 300 * r ∧ supDist u' z ≤ 300 * r ∧
    12 * r < supDist u u'}

/-- The event `N`: the marks form one group or none, and the group is empty, neutral, or farther than
`96 r` from the center. -/
def neutral (m : Mask n) (z : Vertex n) : Set (Edge n → ℝ) :=
  {ξ | ξ ∉ S.wide m z ∧ ((∀ u, S.k m ξ u ≠ 0 → supDist u z ≤ 300 * r → 96 * r < supDist u z) ∨
    S.patchCharge m z ξ = 0)}

/-- The event `P`: there is one group, with a mark within `4 r` and a nonzero total charge. -/
def close (m : Mask n) (z : Vertex n) : Set (Edge n → ℝ) :=
  {ξ | ξ ∉ S.wide m z ∧ (∃ u, S.k m ξ u ≠ 0 ∧ supDist u z ≤ 4 * r) ∧ S.patchCharge m z ξ ≠ 0}

/-- The data `F_z` on `B_{304r}(z)`. -/
def patchData (r : ℕ) (z : Vertex n) (ξ : Edge n → ℝ) : Vertex n → UnitAddCircle :=
  localize z (304 * r) (faceData ξ)

/-- The mask with everything beyond distance `s` of `z` set to "not erased". -/
def truncMask (z : Vertex n) (s : ℕ) (m : Mask n) : Mask n :=
  fun e => if supDist e.1 z ≤ s then m e else false

open Classical in
/-- An even version of `P(N | F_z)`, chosen separately for each mask pattern on `B_{305r}(z)`. -/
def posterior (ν : Edge n → Bool → Measure ℝ) (m : Mask n) (z : Vertex n) :
    (Vertex n → UnitAddCircle) → ℝ :=
  if h : ∃ p : (Vertex n → UnitAddCircle) → ℝ,
      IsPosterior (errorMeasure ν (truncMask z (305 * r) m)) (patchData r z)
        (S.neutral (truncMask z (305 * r) m) z) p ∧ ∀ x, p (-x) = p x
  then h.choose else fun _ => 0

/-- The observable statistic `-⟨h_z, v⟩`. -/
def statistic (a b : ℕ) (m : Mask n) (z : Vertex n) (d : Vertex n → UnitAddCircle) : ℝ :=
  -∑ x, cutoff r a b z x * S.v m d x

variable (ν : Edge n → Bool → Measure ℝ) (G : Finset (Vertex n)) (η : ℝ)

open Classical in
/-- The proposals: zero where no vote is cast. -/
def proposal (m : Mask n) (d : Vertex n → UnitAddCircle) (z : Vertex n) : ℤ :=
  if z ∈ G ∧ S.posterior ν m z (localize z (304 * r) d) < η then
    roundZero (S.statistic 120 128 m z d) else 0

/-- The observable correction: the proposals that survive the election. -/
def correction (m : Mask n) (d : Vertex n → UnitAddCircle) : Vertex n → ℤ :=
  elect r (S.proposal ν G η m d)

/-- The charges after the correction. -/
def corrected (m : Mask n) (ξ : Edge n → ℝ) : Vertex n → ℤ :=
  S.k m ξ - S.correction ν G η m (faceData ξ)

/-- The hidden transport `J`. -/
def hidden (m : Mask n) (ξ : Edge n → ℝ) : Edge n → ℤ := transport (128 * r) (S.corrected ν G η m ξ)

/-- The event of a vote at `z`. -/
def voteAt (m : Mask n) (z : Vertex n) : Set (Edge n → ℝ) :=
  voteSet (patchData r z) (S.posterior ν m z) η

/-! ### Measurability -/

lemma measurableSet_k (m : Mask n) (Q : (Vertex n → ℤ) → Prop) :
    MeasurableSet {ξ | Q (S.k m ξ)} :=
  S.measurable_k m (MeasurableSet.of_discrete (s := {κ | Q κ}))

omit [NeZero n] in
lemma measurable_patchData [NeZero n] (z : Vertex n) : Measurable (patchData (n := n) r z) :=
  (measurable_localize z _).comp measurable_faceData

lemma measurableSet_wide (m : Mask n) (z : Vertex n) : MeasurableSet (S.wide m z) :=
  S.measurableSet_k m fun κ => ∃ u u', κ u ≠ 0 ∧ κ u' ≠ 0 ∧ supDist u z ≤ 300 * r ∧
    supDist u' z ≤ 300 * r ∧ 12 * r < supDist u u'

lemma measurableSet_charge (m : Mask n) (z : Vertex n) :
    MeasurableSet {ξ | S.patchCharge m z ξ = 0} :=
  S.measurableSet_k m fun κ => ∑ u ∈ ball z (300 * r), κ u = 0

lemma measurableSet_neutral (m : Mask n) (z : Vertex n) : MeasurableSet (S.neutral m z) :=
  (S.measurableSet_wide m z).compl.inter ((S.measurableSet_k m fun κ =>
    ∀ u, κ u ≠ 0 → supDist u z ≤ 300 * r → 96 * r < supDist u z).union (S.measurableSet_charge m z))

lemma measurableSet_close (m : Mask n) (z : Vertex n) : MeasurableSet (S.close m z) :=
  (S.measurableSet_wide m z).compl.inter ((S.measurableSet_k m fun κ =>
    ∃ u, κ u ≠ 0 ∧ supDist u z ≤ 4 * r).inter (S.measurableSet_charge m z).compl)

lemma measurableSet_mark (m : Mask n) (x : Vertex n) : MeasurableSet (S.mark m x) :=
  S.measurableSet_k m fun κ => ∃ y, supDist y x ≤ r ∧ κ y ≠ 0

/-! ### Signs -/

lemma patchCharge_neg (m : Mask n) (z : Vertex n) (ξ : Edge n → ℝ) :
    S.patchCharge m z (-ξ) = -S.patchCharge m z ξ := by
  simp [patchCharge, S.odd_k]

lemma neg_mem_neutral (m : Mask n) (z : Vertex n) (ξ : Edge n → ℝ) :
    -ξ ∈ S.neutral m z ↔ ξ ∈ S.neutral m z := by
  simp [neutral, wide, patchCharge_neg, S.odd_k]

omit [NeZero n] in
lemma patchData_neg (z : Vertex n) (ξ : Edge n → ℝ) :
    patchData r z (-ξ) = -patchData r z ξ := by
  simp [patchData, faceData_neg, localize_neg]

lemma statistic_neg (a b : ℕ) (m : Mask n) (z : Vertex n) (d : Vertex n → UnitAddCircle) :
    S.statistic a b m z (-d) = -S.statistic a b m z d := by
  simp [statistic, S.odd_v]

lemma posterior_neg (m : Mask n) (z : Vertex n) (d : Vertex n → UnitAddCircle) :
    S.posterior ν m z (-d) = S.posterior ν m z d := by
  unfold posterior
  split_ifs with h
  · exact h.choose_spec.2 d
  · rfl

lemma measurable_posterior (m : Mask n) (z : Vertex n) : Measurable (S.posterior ν m z) := by
  unfold posterior
  split_ifs with h
  · exact h.choose_spec.1.meas
  · exact measurable_const

lemma proposal_neg (m : Mask n) (d : Vertex n → UnitAddCircle) :
    S.proposal ν G η m (-d) = -S.proposal ν G η m d := by
  funext z
  simp only [proposal, localize_neg, posterior_neg, statistic_neg, roundZero_neg, Pi.neg_apply]
  split_ifs <;> simp

lemma correction_neg (m : Mask n) (d : Vertex n → UnitAddCircle) :
    S.correction ν G η m (-d) = -S.correction ν G η m d := by
  rw [correction, proposal_neg, elect_neg]; rfl

lemma corrected_neg (m : Mask n) (ξ : Edge n → ℝ) :
    S.corrected ν G η m (-ξ) = -S.corrected ν G η m ξ := by
  rw [corrected, S.odd_k, faceData_neg, correction_neg, corrected]; abel

lemma hidden_neg (m : Mask n) (ξ : Edge n → ℝ) :
    S.hidden ν G η m (-ξ) = -S.hidden ν G η m ξ := by
  rw [hidden, corrected_neg, transport_neg]; rfl

lemma measurable_statistic (a b : ℕ) (m : Mask n) (z : Vertex n) :
    Measurable (S.statistic a b m z) :=
  (Finset.measurable_sum _ fun x _ =>
    ((measurable_pi_iff.1 (S.measurable_v m) x).const_mul _)).neg

lemma measurable_proposal (m : Mask n) : Measurable (S.proposal ν G η m) := by
  refine measurable_pi_iff.2 fun z => ?_
  by_cases hz : z ∈ G
  · simp only [proposal, hz, true_and]
    exact Measurable.ite (measurableSet_lt ((S.measurable_posterior ν m z).comp
      (measurable_localize z _)) measurable_const)
      (measurable_roundZero.comp (S.measurable_statistic _ _ m z)) measurable_const
  · simp only [proposal, hz, false_and, if_false]
    exact measurable_const

lemma measurable_correction (m : Mask n) : Measurable (S.correction ν G η m) :=
  (Measurable.of_discrete (f := elect (n := n) r)).comp (S.measurable_proposal ν G η m)

lemma measurable_corrected (m : Mask n) : Measurable (S.corrected ν G η m) :=
  (S.measurable_k m).sub ((S.measurable_correction ν G η m).comp measurable_faceData)

lemma measurable_hidden (m : Mask n) : Measurable (S.hidden ν G η m) :=
  (Measurable.of_discrete (f := transport (n := n) (128 * r))).comp (S.measurable_corrected ν G η m)

/-! ### Locality -/

omit [NeZero n] in
lemma truncMask_congr {z : Vertex n} {s : ℕ} {m m' : Mask n}
    (h : ∀ e : Edge n, supDist e.1 z ≤ s → m e = m' e) : truncMask z s m = truncMask z s m' := by
  funext e
  by_cases he : supDist e.1 z ≤ s
  · simp [truncMask, he, h e he]
  · simp [truncMask, he]

omit [NeZero n] in
lemma localize_congr {z : Vertex n} {s : ℕ} {d d' : Vertex n → UnitAddCircle}
    (h : ∀ y, supDist y z ≤ s → d y = d' y) : localize z s d = localize z s d' := by
  funext y
  by_cases hy : supDist y z ≤ s
  · simp [localize, hy, h y hy]
  · simp [localize, hy]

lemma statistic_congr {a b : ℕ} (hab : a < b) {m m' : Mask n} {z : Vertex n}
    {d d' : Vertex n → UnitAddCircle}
    (hm : ∀ e : Edge n, supDist e.1 z ≤ (b + 1) * r → m e = m' e)
    (hd : ∀ y, supDist y z ≤ (b + 1) * r → d y = d' y) :
    S.statistic a b m z d = S.statistic a b m' z d' := by
  unfold statistic
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : supDist x z ≤ b * r
  · rw [S.local_v m m' d d' x (fun e he => hm e ?_) fun y hy => hd y ?_]
    · have := supDist_triangle e.1 x z; rw [add_mul]; omega
    · have := supDist_triangle y x z; rw [add_mul]; omega
  · rw [cutoff_eq_zero hab (by omega), zero_mul, zero_mul]

lemma proposal_congr {m m' : Mask n} {z : Vertex n} {d d' : Vertex n → UnitAddCircle}
    (hm : ∀ e : Edge n, supDist e.1 z ≤ 305 * r → m e = m' e)
    (hd : ∀ y, supDist y z ≤ 304 * r → d y = d' y) :
    S.proposal ν G η m d z = S.proposal ν G η m' d' z := by
  have h₁ : S.posterior ν m z = S.posterior ν m' z := by
    unfold posterior; rw [truncMask_congr hm]
  have h₂ : S.statistic 120 128 m z d = S.statistic 120 128 m' z d' :=
    S.statistic_congr (by norm_num) (fun e he => hm e (by omega)) fun y hy => hd y (by omega)
  simp only [proposal, h₁, h₂, localize_congr hd]

lemma correction_congr {m m' : Mask n} {x : Vertex n} {d d' : Vertex n → UnitAddCircle}
    (hm : ∀ e : Edge n, supDist e.1 x ≤ 529 * r → m e = m' e)
    (hd : ∀ y, supDist y x ≤ 528 * r → d y = d' y) :
    S.correction ν G η m d x = S.correction ν G η m' d' x :=
  elect_congr fun z hz => S.proposal_congr ν G η
    (fun e he => hm e (by have := supDist_triangle e.1 z x; omega))
    fun y hy => hd y (by have := supDist_triangle y z x; omega)

lemma corrected_congr (hr : 1 ≤ r) {m m' : Mask n} {ξ ξ' : Edge n → ℝ} {x : Vertex n}
    (h : AgreeNear x (529 * r) m m' ξ ξ') :
    S.corrected ν G η m ξ x = S.corrected ν G η m' ξ' x := by
  simp only [corrected, Pi.sub_apply]
  rw [S.local_k m m' ξ ξ' x fun e he => h e (by omega),
    S.correction_congr ν G η (fun e he => (h e he).1) fun y hy => faceData_congr fun e he =>
      (h e (by have := supDist_triangle e.1 y x; omega)).2]

lemma hidden_congr (hr : 1 ≤ r) {m m' : Mask n} {ξ ξ' : Edge n → ℝ} {e : Edge n}
    (h : AgreeNear e.1 (1042 * r) m m' ξ ξ') :
    S.hidden ν G η m ξ e = S.hidden ν G η m' ξ' e :=
  transport_congr fun y hy => S.corrected_congr ν G η hr fun e' he' =>
    h e' (by have := supDist_triangle e'.1 y e.1; omega)

/-! ### The next state -/

omit [NeZero n] in
lemma curl_intCast (J : Edge n → ℤ) (x : Vertex n) :
    curl (fun e => (J e : ℝ)) x = ((curl J x : ℤ) : ℝ) := by
  simp [curl]

/-- The fields at scale `2048 r`. -/
def next (hr : 1 ≤ r) : ScaleState n (2048 * r) where
  E m ξ e := S.E m ξ e - S.hidden ν G η m ξ e
  k m ξ := residual (128 * r) (S.corrected ν G η m ξ)
  v m d x := S.v m d x + S.correction ν G η m d x
  measurable_E m := measurable_pi_iff.2 fun e => (measurable_pi_iff.1 (S.measurable_E m) e).sub
    ((Measurable.of_discrete (f := fun q : ℤ => (q : ℝ))).comp
      (measurable_pi_iff.1 (S.measurable_hidden ν G η m) e))
  measurable_k m := (Measurable.of_discrete (f := residual (n := n) (128 * r))).comp
    (S.measurable_corrected ν G η m)
  measurable_v m := measurable_pi_iff.2 fun x => (measurable_pi_iff.1 (S.measurable_v m) x).add
    ((Measurable.of_discrete (f := fun q : ℤ => (q : ℝ))).comp
      (measurable_pi_iff.1 (S.measurable_correction ν G η m) x))
  local_E m m' ξ ξ' e h := by
    rw [S.local_E m m' ξ ξ' e fun e' he' => h e' (by omega),
      S.hidden_congr ν G η hr fun e' he' => h e' (by omega)]
  local_k m m' ξ ξ' x h := residual_congr fun y hy => S.corrected_congr ν G η hr fun e he =>
    h e (by have := supDist_triangle e.1 y x; omega)
  local_v m m' d d' x hm hd := by
    rw [S.local_v m m' d d' x (fun e he => hm e (by omega)) fun y hy => hd y (by omega),
      S.correction_congr ν G η (fun e he => hm e (by omega)) fun y hy => hd y (by omega)]
  odd_E m ξ := by
    funext e
    rw [S.odd_E, hidden_neg]
    simp only [Pi.neg_apply, Int.cast_neg]; ring
  odd_k m ξ := by rw [corrected_neg, residual_neg]
  odd_v m d := by
    funext x
    rw [S.odd_v, correction_neg]
    simp only [Pi.neg_apply, Int.cast_neg]; ring
  lift m ξ hξ x := by
    have h₁ := S.lift m ξ hξ x
    have h₂ := congrFun (curl_transport (128 * r) (S.corrected ν G η m ξ)) x
    have h₃ : curl (fun e => S.E m ξ e - (S.hidden ν G η m ξ e : ℝ)) x =
        curl (S.E m ξ) x - ((curl (S.hidden ν G η m ξ) x : ℤ) : ℝ) := by
      rw [← curl_intCast]
      exact congrFun (curl_sub (S.E m ξ) fun e => (S.hidden ν G η m ξ e : ℝ)) x
    rw [h₁, h₃]
    unfold hidden
    rw [h₂]
    simp only [corrected, Pi.sub_apply, Int.cast_sub]
    ring

end ScaleState

end BoseGas2D.Planar
