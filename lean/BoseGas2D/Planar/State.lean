-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Product
public import BoseGas2D.Planar.Charges

/-!
# The fields at scale `r`

At scale `r` there are real errors `E` on the edges, integer charges `k` on the faces, and a real
observable lift `v = dE - k`. Every entry uses the errors and the mask only within distance `r`,
`v` can be computed from the face curls modulo one, and all three fields are odd.

Positions of edges are measured from their starting points.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

/-- The data: the curls of the observed errors modulo one. -/
def faceData (ξ : Edge n → ℝ) : Vertex n → UnitAddCircle := curl fun e => (ξ e : UnitAddCircle)

/-- Errors in `[-1/2,1/2]` for which no face curl is a half turn. -/
def Generic (n : ℕ) [NeZero n] : Set (Edge n → ℝ) :=
  {ξ | (∀ x, faceData ξ x ≠ ((1 / 2 : ℝ) : UnitAddCircle)) ∧ ∀ e, |ξ e| ≤ 1 / 2}

/-- Two pairs (mask, errors) agree on the edges that start within distance `s` of `x`. -/
def AgreeNear (x : Vertex n) (s : ℕ) (m m' : Mask n) (ξ ξ' : Edge n → ℝ) : Prop :=
  ∀ e : Edge n, supDist e.1 x ≤ s → m e = m' e ∧ ξ e = ξ' e

/-- The fields `E`, `k`, `v` at scale `r`, as functions of the mask and of the original errors. -/
structure ScaleState (n : ℕ) [NeZero n] (r : ℕ) where
  /-- the real errors -/
  E : Mask n → (Edge n → ℝ) → Edge n → ℝ
  /-- the integer charges -/
  k : Mask n → (Edge n → ℝ) → Vertex n → ℤ
  /-- the observable lift, a function of the mask and the data -/
  v : Mask n → (Vertex n → UnitAddCircle) → Vertex n → ℝ
  measurable_E : ∀ m, Measurable (E m)
  measurable_k : ∀ m, Measurable (k m)
  measurable_v : ∀ m, Measurable (v m)
  local_E : ∀ m m' ξ ξ' (e : Edge n), AgreeNear e.1 r m m' ξ ξ' → E m ξ e = E m' ξ' e
  local_k : ∀ m m' ξ ξ' x, AgreeNear x r m m' ξ ξ' → k m ξ x = k m' ξ' x
  local_v : ∀ m m' d d' x, (∀ e : Edge n, supDist e.1 x ≤ r → m e = m' e) →
    (∀ y, supDist y x ≤ r → d y = d' y) → v m d x = v m' d' x
  odd_E : ∀ m ξ, E m (-ξ) = -E m ξ
  odd_k : ∀ m ξ, k m (-ξ) = -k m ξ
  odd_v : ∀ m d, v m (-d) = -v m d
  lift : ∀ m, ∀ ξ ∈ Generic n, ∀ x, v m (faceData ξ) x = curl (E m ξ) x - (k m ξ x : ℝ)

/-! ### The data -/

lemma measurable_faceData : Measurable (faceData (n := n)) := by
  refine measurable_pi_iff.2 fun x => ?_
  have h : ∀ e : Edge n, Measurable fun ξ : Edge n → ℝ => (ξ e : UnitAddCircle) := fun e =>
    AddCircle.measurable_mk'.comp (measurable_pi_apply e)
  exact (((h _).add (h _)).sub (h _)).sub (h _)

omit [NeZero n] in
lemma faceData_neg (ξ : Edge n → ℝ) : faceData (-ξ) = -faceData ξ := by
  funext x
  simp only [faceData, curl, Pi.neg_apply, AddCircle.coe_neg]
  abel

omit [NeZero n] in
lemma faceData_eq_coe (ξ : Edge n → ℝ) (x : Vertex n) :
    faceData ξ x = ((curl ξ x : ℝ) : UnitAddCircle) := by
  simp [faceData, curl]

lemma faceData_congr {ξ ξ' : Edge n → ℝ} {x : Vertex n}
    (h : ∀ e : Edge n, supDist e.1 x ≤ 1 → ξ e = ξ' e) : faceData ξ x = faceData ξ' x := by
  simp only [faceData, curl]
  rw [h (x, .east) (by simp), h ((x.1 + 1, x.2), .north) (supDist_east x),
    h ((x.1, x.2 + 1), .east) (supDist_north x), h (x, .north) (by simp)]

lemma curl_congr {A : Type*} [AddCommGroup A] {E E' : Edge n → A} {x : Vertex n}
    (h : ∀ e : Edge n, supDist e.1 x ≤ 1 → E e = E' e) : curl E x = curl E' x := by
  simp only [curl]
  rw [h (x, .east) (by simp), h ((x.1 + 1, x.2), .north) (supDist_east x),
    h ((x.1, x.2 + 1), .east) (supDist_north x), h (x, .north) (by simp)]

/-- The data on the ball of radius `s` about `x`. -/
def localize (x : Vertex n) (s : ℕ) (d : Vertex n → UnitAddCircle) : Vertex n → UnitAddCircle :=
  fun y => if supDist y x ≤ s then d y else 0

omit [NeZero n] in
lemma measurable_localize (x : Vertex n) (s : ℕ) : Measurable (localize x s) :=
  measurable_pi_iff.2 fun y => by
    by_cases h : supDist y x ≤ s
    · simp only [localize, h, if_true]; exact measurable_pi_apply y
    · simp only [localize, h, if_false]; exact measurable_const

omit [NeZero n] in
lemma localize_neg (x : Vertex n) (s : ℕ) (d : Vertex n → UnitAddCircle) :
    localize x s (-d) = -localize x s d := by
  funext y; by_cases h : supDist y x ≤ s <;> simp [localize, h]

/-- Smaller data are a function of larger data. -/
lemma localize_localize {x z : Vertex n} {s t : ℕ} (h : supDist x z + s ≤ t)
    (d : Vertex n → UnitAddCircle) : localize x s (localize z t d) = localize x s d := by
  funext y
  by_cases hy : supDist y x ≤ s
  · have := supDist_triangle y x z
    simp only [localize, hy, if_true]
    rw [if_pos (by omega)]
  · simp [localize, hy]

/-! ### Marks and tests -/

namespace ScaleState

variable {r : ℕ} (S : ScaleState n r)

/-- `M_x`: some face in the closed ball `B_r(x)` carries a charge. -/
def mark (m : Mask n) (x : Vertex n) : Set (Edge n → ℝ) := {ξ | ∃ y, supDist y x ≤ r ∧ S.k m ξ y ≠ 0}

/-- `A_x = E √P(M_x | D_x)`, where `D_x` are the data on `B_{3r}(x)`. -/
def markCost (ν : Edge n → Bool → Measure ℝ) (m : Mask n) (x : Vertex n) : ℝ :=
  rootCost (errorMeasure ν m) (fun ξ => localize x (3 * r) (faceData ξ)) (S.mark m x)

end ScaleState

/-- The cutoff that is one within radius `a r` of `z`, zero from radius `b r` on, and linear in
between. -/
def cutoff (r a b : ℕ) (z x : Vertex n) : ℝ :=
  max 0 (min 1 (((b : ℝ) * r - supDist x z) / ((b - a) * r)))

namespace ScaleState

variable {r : ℕ} (S : ScaleState n r)

/-- The noise `⟨h_z, dE⟩` in the test with radii `a r` and `b r`. -/
def testNoise (a b : ℕ) (m : Mask n) (z : Vertex n) (ξ : Edge n → ℝ) : ℝ :=
  ∑ x, cutoff r a b z x * curl (S.E m ξ) x

/-- `q_z = P(|⟨h_z, dE⟩| ≥ 1/2)`. -/
def testTail (ν : Edge n → Bool → Measure ℝ) (a b : ℕ) (m : Mask n) (z : Vertex n) : ℝ :=
  (errorMeasure ν m).real {ξ | 1 / 2 ≤ |S.testNoise a b m z ξ|}

end ScaleState

/-- The net: a set of faces at pairwise distance greater than `r` whose `r`-balls cover the torus. -/
structure IsNet (r : ℕ) (G : Finset (Vertex n)) : Prop where
  separated : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → r < supDist x y
  covers : ∀ x, ∃ z ∈ G, supDist z x ≤ r

/-- `G_z(b)`: the net faces within distance `b r` of `z`. -/
def netBall (G : Finset (Vertex n)) (r : ℕ) (z : Vertex n) (b : ℕ) : Finset (Vertex n) :=
  G.filter fun x => supDist x z ≤ b * r

/-- `U_z(b)`: the sum of `A_x` over `G_z(b)`. -/
def netSum (G : Finset (Vertex n)) (r : ℕ) (A : Vertex n → ℝ) (z : Vertex n) (b : ℕ) : ℝ :=
  ∑ x ∈ netBall G r z b, A x

/-- The bracket in (3.1): the cost of an error at the center `z`. -/
def errorCost (G : Finset (Vertex n)) (r : ℕ) (η : ℝ) (A q₁ q₂ q₃ : Vertex n → ℝ) (z : Vertex n) :
    ℝ :=
  (∑ x ∈ netBall G r z 301, ∑ x' ∈ (netBall G r z 301).filter (fun x' => 10 * r < supDist x x'),
      A x * A x') +
    √η / (1 - η) * netSum G r A z 301 +
    2 * (√(q₁ z) + √(q₂ z)) / √η * netSum G r A z 5 +
    √(q₃ z) * netSum G r A z 97

/-- **Lemma 3.1 (one step of local correction), statement.** From the fields at scale `r` one obtains
an observable integer field `c` on the net and a hidden integer edge field `J` such that `v + c`,
`E - J`, `k - c - dJ` are fields at scale `2048 r`, with the bound (3.1) for the new marks. The field
`J` is odd, and a nonzero entry needs an old mark or a vote nearby. -/
def LocalCorrection (n : ℕ) [NeZero n] : Prop :=
  ∀ (σ : ℝ) (ν : Edge n → Bool → Measure ℝ), ErrorLaw σ ν → ∀ r : ℕ, 4 ≤ r → 4 * (2048 * r) ≤ n →
  ∀ (S : ScaleState n r) (G : Finset (Vertex n)), IsNet r G → ∀ η : ℝ, 0 < η → η < 1 / 2 →
  ∃ (S' : ScaleState n (2048 * r)) (c : Mask n → (Vertex n → UnitAddCircle) → Vertex n → ℤ)
    (J : Mask n → (Edge n → ℝ) → Edge n → ℤ) (vote : Mask n → Vertex n → Set (Edge n → ℝ)),
    (∀ m d z, c m d z ≠ 0 → z ∈ G) ∧
    (∀ m d x, S'.v m d x = S.v m d x + c m d x) ∧
    (∀ m ξ e, S'.E m ξ e = S.E m ξ e - J m ξ e) ∧
    (∀ m ξ x, S'.k m ξ x = S.k m ξ x - c m (faceData ξ) x - curl (J m ξ) x) ∧
    (∀ m ξ, J m (-ξ) = -J m ξ) ∧
    (∀ m m' ξ ξ' (e : Edge n), AgreeNear e.1 (2048 * r) m m' ξ ξ' → J m ξ e = J m' ξ' e) ∧
    (∀ m y, S'.markCost ν m y ≤ ∑ z ∈ netBall G r y 2648, errorCost G r η (S.markCost ν m)
      (S.testTail ν 24 32 m) (S.testTail ν 72 80 m) (S.testTail ν 120 128 m) z) ∧
    (∀ m, ∀ z ∈ G, (errorMeasure ν m).real (vote m z) ≤
      netSum G r (S.markCost ν m) z 301 / (1 - η)) ∧
    ∀ m ξ e, J m ξ e ≠ 0 →
      ∃ y, supDist y e.1 ≤ 257 * r ∧ (S.k m ξ y ≠ 0 ∨ (y ∈ G ∧ ξ ∈ vote m y))

end BoseGas2D.Planar
