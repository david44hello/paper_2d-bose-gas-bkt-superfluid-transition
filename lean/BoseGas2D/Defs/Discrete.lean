-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section
noncomputable section

namespace BoseGas2D

/-- Turn-unit complex exponential `e(s) = exp(2π i s)`. -/
def eTurn (s : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))

/-- Oriented edge directions on the square torus `(ℤ / nℤ)²`. -/
inductive EdgeDir : Type
  | east
  | north
  deriving DecidableEq, Repr

instance : Fintype EdgeDir where
  elems := {.east, .north}
  complete x := by cases x <;> simp

/-- Vertices of the square torus `(ℤ / nℤ)²`. -/
abbrev TorusVert (n : ℕ) : Type := ZMod n × ZMod n

/-- Faces of the square torus `(ℤ / nℤ)²`, indexed by their southwest vertex. -/
abbrev TorusFace (n : ℕ) : Type := ZMod n × ZMod n

/-- Oriented edges of the square torus `(ℤ / nℤ)²`. -/
abbrev TorusEdge (n : ℕ) : Type := TorusVert n × EdgeDir

/-- Source vertex of an oriented torus edge. -/
def edgeSrc {n : ℕ} (e : TorusEdge n) : TorusVert n := e.1

/-- Target vertex of an oriented torus edge. -/
def edgeDst {n : ℕ} (e : TorusEdge n) : TorusVert n :=
  match e.2 with
  | .east => (e.1.1 + 1, e.1.2)
  | .north => (e.1.1, e.1.2 + 1)

/-- Discrete gradient `(∇θ)(e) = θ(dst e) - θ(src e)`. -/
def gradField {n : ℕ} (θ : TorusVert n → ℝ) (e : TorusEdge n) : ℝ :=
  θ (edgeDst e) - θ (edgeSrc e)

/-- Unit horizontal twist field `h`: `1 / n` on eastward edges and `0` on northward edges. -/
def twistField (n : ℕ) (e : TorusEdge n) : ℝ :=
  match e.2 with
  | .east => (1 : ℝ) / (n : ℝ)
  | .north => 0

/-- Counterclockwise discrete curl `dE` around a face `(x, y)`. -/
def curlField {n : ℕ} (E : TorusEdge n → ℝ) (f : TorusFace n) : ℝ :=
  E ((f.1, f.2), .east) + E ((f.1 + 1, f.2), .north)
    - E ((f.1, f.2 + 1), .east) - E ((f.1, f.2), .north)

/-- Transpose discrete curl `d* φ` mapping face functions to edge fields. -/
def curlTranspose {n : ℕ} (φ : TorusFace n → ℝ) (e : TorusEdge n) : ℝ :=
  match e.2 with
  | .east => φ e.1 - φ (e.1.1, e.1.2 - 1)
  | .north => φ (e.1.1 - 1, e.1.2) - φ e.1

/-- Discrete divergence `(div X)(v)`: outgoing minus incoming edge sums at `v`. -/
def divField {n : ℕ} (X : TorusEdge n → ℝ) (v : TorusVert n) : ℝ :=
  X (v, .east) + X (v, .north) - X ((v.1 - 1, v.2), .east) - X ((v.1, v.2 - 1), .north)

/-- Circular distance on `ℤ / nℤ`. -/
def circDist (n : ℕ) (a b : ZMod n) : ℕ :=
  min (a - b).val (b - a).val

/-- Sup-norm distance on the square torus `(ℤ / nℤ)²`. -/
def torusSupDist {n : ℕ} (u v : TorusVert n) : ℕ :=
  max (circDist n u.1 v.1) (circDist n u.2 v.2)

/-- Indicator monomial `∏_{e ∈ S} m_e` for a boolean mask `m : E → Bool`. -/
def monomialProd {E : Type*} (S : Finset E) (m : E → Bool) : ℝ :=
  ∏ e ∈ S, if m e then (1 : ℝ) else 0

/-- Pointwise nonnegative monomial upper bound on a function of mask bits. -/
def IsMaskBound {E : Type*} [Fintype E] [DecidableEq E]
    (f : (E → Bool) → ℝ) (a : Finset E → ℝ) : Prop :=
  (∀ S, 0 ≤ a S) ∧ ∀ m, f m ≤ ∑ S : Finset E, a S * monomialProd S m

/-- The mask-cost functional `C(f)` from Section 4.1. -/
def maskCost {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (f : (E → Bool) → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ a : Finset E → ℝ, IsMaskBound f a ∧ c = ∑ S : Finset E, a S * p ^ S.card }

/-- A function of mask bits depends only on a specified subset `B` of bits. -/
def DependsOnlyOn {E : Type*} (B : Finset E) (f : (E → Bool) → ℝ) : Prop :=
  ∀ m₁ m₂ : E → Bool, (∀ e ∈ B, m₁ e = m₂ e) → f m₁ = f m₂

/-- Abstract finite-mask expectation law with deletion dominance `P(m_e = 1 ∀ e ∈ S) ≤ p^|S|`. -/
structure MaskLaw (E : Type*) [Fintype E] [DecidableEq E] (p : ℝ) where
  prob : (E → Bool) → ℝ
  prob_nonneg : ∀ m, 0 ≤ prob m
  prob_sum_one : ∑ m : E → Bool, prob m = 1
  p_nonneg : 0 ≤ p
  dominates : ∀ S : Finset E, ∑ m : E → Bool, prob m * monomialProd S m ≤ p ^ S.card

/-- Expectation of a real function under a `MaskLaw`. -/
def MaskLaw.expect {E : Type*} [Fintype E] [DecidableEq E] {p : ℝ}
    (μ : MaskLaw E p) (f : (E → Bool) → ℝ) : ℝ :=
  ∑ m : E → Bool, μ.prob m * f m

/-- Event probability under a `MaskLaw`. -/
def MaskLaw.probEvent {E : Type*} [Fintype E] [DecidableEq E] {p : ℝ}
    (μ : MaskLaw E p) (P : (E → Bool) → Prop) [DecidablePred P] : ℝ :=
  ∑ m : E → Bool, if P m then μ.prob m else 0

end BoseGas2D
