-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Berezinskii-Kosterlitz-Thouless Superfluid Transition Proven for Dilute 2D Continuum Bose Gases

The definitions and the statements of the main results, with Mathlib as the only import.

* Theorem 1.1, both parts, and the endpoints of the two phases: `Gas.two_phases`, `Gas.endpoint_bounds`.
* Theorem 2.1, two-dimensional synchronization: `Planar.planar_synchronization`.
* Corollary 10.1, the planar XY model on the Nishimori line: `Planar.nishimori_line`.

None of the four statements has a hypothesis that stands for a result of the paper or of the literature.
-/

@[expose] public section
noncomputable section

/-!
# Phase observations on the square torus

The objects of Theorem 2.1: the torus `(ℤ/nℤ)²` with edges oriented east and north, gradients,
the sup distance, random erasure masks, and symmetric errors on the edges that are independent given the
mask.
All phases are measured in turns, so they live in `ℝ/ℤ`.
-/

section

open MeasureTheory

namespace BoseGas2D.Planar

/-- The two positive coordinate directions. -/
inductive Dir : Type
  | east
  | north
  deriving DecidableEq

instance : Fintype Dir where
  elems := {.east, .north}
  complete x := by cases x <;> simp

/-- Vertices of the square torus. A face is named by its south-west corner. -/
abbrev Vertex (n : ℕ) : Type := ZMod n × ZMod n

/-- An edge is given by its starting point and its direction. -/
abbrev Edge (n : ℕ) : Type := Vertex n × Dir

variable {n : ℕ}

/-- The end point of an edge. -/
def target (e : Edge n) : Vertex n :=
  match e.2 with
  | .east => (e.1.1 + 1, e.1.2)
  | .north => (e.1.1, e.1.2 + 1)

/-- The gradient `θ_v - θ_u` on an edge `(u,v)`. -/
def grad {A : Type*} [AddCommGroup A] (θ : Vertex n → A) (e : Edge n) : A :=
  θ (target e) - θ e.1

/-- The field `h`: `1/n` on eastward edges and zero on northward edges. -/
def twist (n : ℕ) (e : Edge n) : ℝ :=
  match e.2 with
  | .east => 1 / (n : ℝ)
  | .north => 0

/-- The sup distance on the torus. -/
def supDist (x y : Vertex n) : ℕ :=
  max (x.1 - y.1).valMinAbs.natAbs (x.2 - y.2).valMinAbs.natAbs

/-- The function `e(s) = exp(2πis)` on phases measured in turns. -/
def eTurn (s : UnitAddCircle) : ℂ := (AddCircle.toCircle s : ℂ)

/-- A mask marks the erased edges by `true`. -/
abbrev Mask (n : ℕ) : Type := Edge n → Bool

/-- Condition (2.1): a prescribed set `S` of edges is erased with probability at most `p^|S|`.
The entries of the mask need not be independent. -/
def ErasureBound (p : ℝ) (μ : Measure (Mask n)) : Prop :=
  ∀ S : Finset (Edge n), μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ S.card

/-- The laws `ν e b` of the error on the edge `e` with mask entry `b`: symmetric, with a density,
carried by `[-1/2,1/2]`, and with second moment at most `σ²` on edges that are not erased. -/
structure ErrorLaw (σ : ℝ) (ν : Edge n → Bool → Measure ℝ) : Prop where
  prob : ∀ e b, IsProbabilityMeasure (ν e b)
  density : ∀ e b, ν e b ≪ volume
  support : ∀ e b, ν e b (Set.Icc (-1 / 2) (1 / 2))ᶜ = 0
  symm : ∀ e b, (ν e b).map (fun s => -s) = ν e b
  second_moment : ∀ e, ∫ s, s ^ 2 ∂(ν e false) ≤ σ ^ 2

/-- Given the mask, the errors on the edges are independent. -/
def errorMeasure [NeZero n] (ν : Edge n → Bool → Measure ℝ) (m : Mask n) : Measure (Edge n → ℝ) :=
  Measure.pi fun e => ν e (m e)

/-- The observation `Y = ∇θ + t h + ξ` modulo one. -/
def observation (θ : Vertex n → UnitAddCircle) (t : ℝ) (ξ : Edge n → ℝ) (e : Edge n) :
    UnitAddCircle :=
  grad θ e + ((t * twist n e : ℝ) : UnitAddCircle) + (ξ e : UnitAddCircle)

/-- The expectation of a test over the mask and the errors, at given phases and twist. -/
def expectation [NeZero n] (μ : Measure (Mask n)) (ν : Edge n → Bool → Measure ℝ)
    (θ : Vertex n → UnitAddCircle) (t : ℝ) (W : (Edge n → UnitAddCircle) → Mask n → ℂ) : ℂ :=
  ∫ m, ∫ ξ, W (observation θ t ξ) m ∂(errorMeasure ν m) ∂μ

end BoseGas2D.Planar

end

/-!
# The two conclusions of Theorem 2.1
-/

section

open MeasureTheory

namespace BoseGas2D.Planar

/-- The conclusion of the first part of Theorem 2.1: a test `W` of modulus at most one, invariant
under gradients and turning with the twist, whose mean is `w e(t)` with a real `w ≥ 1/2`. -/
def HasWindingTest {n : ℕ} [NeZero n] (μ : Measure (Mask n)) (ν : Edge n → Bool → Measure ℝ) :
    Prop :=
  ∃ W : (Edge n → UnitAddCircle) → Mask n → ℂ,
    (∀ m, Measurable fun Y => W Y m) ∧ (∀ Y m, ‖W Y m‖ ≤ 1) ∧
    (∀ φ Y m, W (Y + grad φ) m = W Y m) ∧
    (∀ (t : ℝ) Y m, W (fun e => Y e + ((t * twist n e : ℝ) : UnitAddCircle)) m =
      eTurn (t : UnitAddCircle) * W Y m) ∧
    ∃ w : ℝ, 1 / 2 ≤ w ∧ ∀ θ t, expectation μ ν θ t W = w * eTurn (t : UnitAddCircle)

/-- The conclusion of the second part of Theorem 2.1 for the sites `a`, `b`: a test `U` of modulus at
most one that turns with the phase difference, uses only observations and mask in the ball of radius
`C (1 + dist(a,b))` about `a`, and has, without twist, the mean `u e(θ_b - θ_a)` with a real
`u ≥ c (1 + dist(a,b))^(-α)`. An edge is in the ball if its starting point is. -/
def HasOpenTest {n : ℕ} [NeZero n] (μ : Measure (Mask n)) (ν : Edge n → Bool → Measure ℝ)
    (α c C : ℝ) (a b : Vertex n) : Prop :=
  ∃ U : (Edge n → UnitAddCircle) → Mask n → ℂ,
    (∀ m, Measurable fun Y => U Y m) ∧ (∀ Y m, ‖U Y m‖ ≤ 1) ∧
    (∀ φ Y m, U (Y + grad φ) m = eTurn (φ b - φ a) * U Y m) ∧
    (∀ Y Y' m m', (∀ e : Edge n, (supDist e.1 a : ℝ) ≤ C * (1 + supDist a b) →
      Y e = Y' e ∧ m e = m' e) → U Y m = U Y' m') ∧
    ∃ u : ℝ, c * (1 + (supDist a b : ℝ)) ^ (-α) ≤ u ∧
      ∀ θ, expectation μ ν θ 0 U = u * eTurn (θ b - θ a)

end BoseGas2D.Planar

end

/-!
# The planar XY model on the Nishimori line

Spins live on the vertices of a finite oriented graph, given by the start and the end of each edge,
and the oriented edges carry independent shifts with a density `w` on the circle. The case of the
paper is `w = vonMises β`, on the square torus or on a finite part of `ℤ²` with free boundary.
-/

section

open MeasureTheory

namespace BoseGas2D.Planar

/-- The density `w_β(u)`, proportional to `exp(β cos(2πu))`. -/
def vonMises (β : ℝ) (u : UnitAddCircle) : ℝ :=
  Real.exp (β * (eTurn u).re) / ∫ s : UnitAddCircle, Real.exp (β * (eTurn s).re)

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] (src tgt : E → V) (w : UnitAddCircle → ℝ)

/-- The weight `∏_e w(ω_e - (∇σ)_e)` of a spin configuration `σ` at the disorder `ω`. -/
def spinWeight (ω : E → UnitAddCircle) (σ : V → UnitAddCircle) : ℝ :=
  ∏ e, w (ω e - (σ (tgt e) - σ (src e)))

/-- The partition function `Z(ω)`, with respect to the product uniform measure. -/
def partition (ω : E → UnitAddCircle) : ℝ := ∫ σ : V → UnitAddCircle, spinWeight src tgt w ω σ

/-- The Gibbs expectation `C_ab(ω)` of `e(σ_b - σ_a)`, for a positive smooth probability density `w`. -/
def gibbsCorr (a b : V) (ω : E → UnitAddCircle) : ℂ :=
  (∫ σ : V → UnitAddCircle, eTurn (σ b - σ a) * (spinWeight src tgt w ω σ : ℂ)) /
    (partition src tgt w ω : ℂ)

/-- The disorder average of `C_ab(ω)`, over independent shifts with density `w`. -/
def averageCorr (a b : V) : ℂ :=
  ∫ ω : E → UnitAddCircle, gibbsCorr src tgt w a b ω * ((∏ e, w (ω e) : ℝ) : ℂ)

/-- The shift of the disorder by `-τ h`. -/
def shiftBy (h : E → ℝ) (τ : ℝ) (ω : E → UnitAddCircle) : E → UnitAddCircle :=
  fun e => ω e - ((τ * h e : ℝ) : UnitAddCircle)

/-- The averaged curvature `-E_ω ∂_t² log Z_t(ω)` at `t = 0`, where `Z_t(ω) = Z(ω - t h)`, for a positive smooth
probability density `w`. -/
def curvature (h : E → ℝ) : ℝ :=
  -∫ ω : E → UnitAddCircle,
    iteratedDeriv 2 (fun τ : ℝ => Real.log (partition src tgt w (shiftBy h τ ω))) 0 * ∏ e, w (ω e)

end Graph

/-! ### Finite parts of the plane with free boundary -/

/-- The sites of the square lattice. -/
abbrev Site : Type := ℤ × ℤ

/-- The end of an oriented bond of the square lattice. -/
def siteTarget (e : Site × Dir) : Site :=
  match e.2 with
  | .east => (e.1.1 + 1, e.1.2)
  | .north => (e.1.1, e.1.2 + 1)

/-- The sup distance on the square lattice. -/
def siteDist (a b : Site) : ℕ := max (a.1 - b.1).natAbs (a.2 - b.2).natAbs

/-- The bonds with both ends in `Λ`. -/
abbrev BoxEdge (Λ : Finset Site) : Type := {e : Site × Dir // e.1 ∈ Λ ∧ siteTarget e ∈ Λ}

instance (Λ : Finset Site) : Fintype (BoxEdge Λ) :=
  Fintype.ofInjective (fun e : BoxEdge Λ => ((⟨e.1.1, e.2.1⟩ : {x // x ∈ Λ}), e.1.2))
    (by
      rintro ⟨⟨x, d⟩, h⟩ ⟨⟨y, d'⟩, h'⟩ hh
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hh
      simp [hh.1, hh.2])

/-- The start of a bond in `Λ`. -/
def boxSrc (Λ : Finset Site) (e : BoxEdge Λ) : {x // x ∈ Λ} := ⟨e.1.1, e.2.1⟩

/-- The end of a bond in `Λ`. -/
def boxTgt (Λ : Finset Site) (e : BoxEdge Λ) : {x // x ∈ Λ} := ⟨siteTarget e.1, e.2.2⟩

open Classical in
/-- The disorder average of the correlation in `Λ` with free boundary, zero if a site is missing. -/
def boxAverageCorr (Λ : Finset Site) (w : UnitAddCircle → ℝ) (a b : Site) : ℂ :=
  if h : a ∈ Λ ∧ b ∈ Λ then averageCorr (boxSrc Λ) (boxTgt Λ) w ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- The start of an edge of the torus. -/
def torusSrc {n : ℕ} (e : Edge n) : Vertex n := e.1

end BoseGas2D.Planar

end

/-!
# The two-dimensional Bose gas on a torus

The canonical Gibbs state of `N` bosons on the square torus of side `L`, with a repulsive radial
pair potential `v` of finite range that may take the value `+∞`, in units `ħ = 2m = k_B = 1`. The
Hamiltonian with twist `θ` is

`H_N(θ) = ∑_j (-i∇_j - θ e₁/L)² + ∑_{i<j} v(x_i - x_j)`.

Points of the torus are represented by points of the plane, and functions of them are periodic.

* For `t > 0` and a bounded measurable potential energy `U` the kernel of `exp(-t(-Δ + U))` on the plane is
  the sum of the Dyson series `boundedKernel`.
* For an unbounded `v` it is the decreasing limit over the truncations `min(v, m)`.
* The kernel of `exp(-t H_N(θ))` on the torus sums over the lifts of the end points. The constant
  vector potential `θ e₁/L` is removed by a gauge transformation, which leaves a phase.
* Traces over the symmetric space are sums over permutations.
-/

section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The vector `L u` of the lattice `L ℤ²`. -/
def period (L : ℝ) (u : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun i => L * (u i : ℝ)

/-- The fundamental cell `[0,L)²`. -/
def cell (L : ℝ) : Set Plane := {x | ∀ i, x i ∈ Ico 0 L}

/-- The shortest Euclidean length `|z|_L` of a displacement on the torus of side `L`. -/
def torusNorm (L : ℝ) (z : Plane) : ℝ := ⨅ u : Fin 2 → ℤ, ‖z + period L u‖

/-- The kernel `(4πt)⁻¹ exp(-|z|²/(4t))` of `exp(tΔ)`, `t > 0`, on the plane. -/
def heat (t : ℝ) (z : Plane) : ℝ := (4 * Real.pi * t)⁻¹ * Real.exp (-‖z‖ ^ 2 / (4 * t))

/-- The interactions of the paper: measurable, nonnegative, radial, of finite range, nonzero on a set
of positive area. The value `+∞` is allowed, as for a hard disk. `Measurable` means Borel measurable: a
Lebesgue measurable interaction agrees with a Borel one outside a set of area zero, and this gives the
same gas. -/
structure IsRepulsive (v : ℝ → ℝ≥0∞) : Prop where
  measurable : Measurable v
  finite_range : ∃ R : ℝ, ∀ r, R < r → v r = 0
  nonzero : volume {x : Plane | v ‖x‖ ≠ 0} ≠ 0

section Kernels

variable {ι : Type*} [Fintype ι]

/-- The potential energy `∑_{i<j} min(v,m)(x_i - x_j)` with the shortest distances on the torus. -/
def energy [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Plane) : ℝ :=
  2⁻¹ * ∑ i, ∑ j, if i = j then 0 else (min (v (torusNorm L (X i - X j))) m).toReal

/-- The kernel of `exp(tΔ)`, `t > 0`, for several particles on the plane. -/
def freeKernel (t : ℝ) (X Y : ι → Plane) : ℝ := ∏ i, heat t (Y i - X i)

/-- The terms of the Dyson series of `exp(-t(-Δ + U))`, `t > 0`, for a bounded measurable function `U`:
`D₀(t) = exp(tΔ)` and `D_{k+1}(t) = -∫₀ᵗ exp(sΔ) U D_k(t-s) ds`. -/
def dyson (U : (ι → Plane) → ℝ) : ℕ → ℝ → (ι → Plane) → (ι → Plane) → ℝ
  | 0, t, X, Y => freeKernel t X Y
  | k + 1, t, X, Y => -∫ s in (0 : ℝ)..t, ∫ Q, freeKernel s X Q * U Q * dyson U k (t - s) Q Y

/-- The kernel of `exp(-t(-Δ + U))`, `t > 0`, on the plane for a bounded measurable function `U`. -/
def boundedKernel (U : (ι → Plane) → ℝ) (t : ℝ) (X Y : ι → Plane) : ℝ := ∑' k, dyson U k t X Y

/-- The interacting kernel on the plane, with the periodic interaction: the limit of the decreasing
kernels of the truncated potentials `min(v,m)`. -/
def planeKernel [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L t : ℝ) (X Y : ι → Plane) : ℝ :=
  ⨅ m : ℕ, boundedKernel (energy v L m) t X Y

/-- The kernel of `exp(-t H(θ))` on the torus of side `L` for labelled particles, before the projection to
symmetric states. -/
def gibbsKernel [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L t θ : ℝ) (X Y : ι → Plane) : ℂ :=
  ∑' u : ι → Fin 2 → ℤ,
    Complex.exp (Complex.I * (θ * ∑ i, (X i - (Y i + period L (u i))) 0 / L : ℝ)) *
      (planeKernel v L t X (fun i => Y i + period L (u i)) : ℂ)

end Kernels

/-- The partition function `Z_N(θ) = Tr exp(-H_N(θ)/T)` on the symmetric space. -/
def partitionFunction (v : ℝ → ℝ≥0∞) (L T : ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  (N ! : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
    ∫ X in {X : Fin N → Plane | ∀ i, X i ∈ cell L}, gibbsKernel v L (1 / T) θ X (X ∘ π)

/-- The kernel `γ(x,y)` of the one-particle density matrix `N Tr_{2,…,N} Γ` at `N = n + 1`, normalized to trace
`N` where the partition function without twist is positive. -/
def densityMatrix (v : ℝ → ℝ≥0∞) (L T : ℝ) (n : ℕ) (x y : Plane) : ℂ :=
  (n + 1 : ℂ) * ((n + 1)! : ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin (n + 1)),
    ∫ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
      gibbsKernel v L (1 / T) 0 (Fin.cons x X : Fin (n + 1) → Plane)
        ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π)) / partitionFunction v L T (n + 1) 0

/-- The superfluid fraction `f_s = L²/(2N) · ∂_θ²(-T log Z_N(θ))` at `θ = 0`, with the real part of `Z_N(θ)`,
which is real by symmetry. -/
def superfluidFraction (v : ℝ → ℝ≥0∞) (L T : ℝ) (N : ℕ) : ℝ :=
  L ^ 2 / (2 * N) *
    iteratedDeriv 2 (fun θ => -T * Real.log (partitionFunction v L T N θ).re) 0

/-- The number `log ℓ - log log ℓ - C` with `ℓ = log(1/ρ)`. -/
def diluteLog (C ρ : ℝ) : ℝ :=
  Real.log (Real.log (1 / ρ)) - Real.log (Real.log (Real.log (1 / ρ))) - C

end BoseGas2D.Gas

end

/-!
# The two phases and the endpoints `T_-(ρ)` and `T_+(ρ)`
-/

section

namespace BoseGas2D.Gas

/-- The estimates of the low-temperature phase at the density `ρ` and the temperature `T`: a positive
partition function, a positive lower bound for the superfluid fraction, and inverse-power bounds with positive exponents for the
one-particle density matrix, uniformly in all large samples of density close to `ρ`. -/
def IsSuperfluidPhase (v : ℝ → ENNReal) (ρ T : ℝ) : Prop :=
  ∃ a c C μ ν δ L₀ : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < μ ∧ 0 < ν ∧ 0 < δ ∧ 0 < L₀ ∧
    ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
      0 < (partitionFunction v L T (n + 1) 0).re ∧ a ≤ superfluidFraction v L T (n + 1) ∧
      ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
        c * (1 + torusNorm L z) ^ (-μ) ≤ (densityMatrix v L T n x (x + z)).re ∧
        (densityMatrix v L T n x (x + z)).re ≤ C * (1 + torusNorm L z) ^ (-ν)

/-- The estimates of the high-temperature phase: a positive partition function, and exponential decay of the
superfluid fraction in the size of the sample and of the one-particle density matrix in the distance. -/
def IsNormalPhase (v : ℝ → ENNReal) (ρ T : ℝ) : Prop :=
  ∃ C c δ L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 0 < L₀ ∧
    ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
      0 < (partitionFunction v L T (n + 1) 0).re ∧ 0 ≤ superfluidFraction v L T (n + 1) ∧
      superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
      ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
        0 ≤ (densityMatrix v L T n x (x + z)).re ∧
        (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z)

/-- `T_-(ρ)`: the supremum of the `t > 0` such that the low-temperature estimates hold at every
temperature `0 < T < t`. -/
def lowerEndpoint (v : ℝ → ENNReal) (ρ : ℝ) : EReal :=
  sSup {t : EReal | ∃ s : ℝ, t = s ∧ 0 < s ∧ ∀ T, 0 < T → T < s → IsSuperfluidPhase v ρ T}

/-- `T_+(ρ)`: the infimum of the `t > 0` such that the high-temperature estimates hold at every
temperature `T > t`. -/
def upperEndpoint (v : ℝ → ENNReal) (ρ : ℝ) : EReal :=
  sInf {t : EReal | ∃ s : ℝ, t = s ∧ 0 < s ∧ ∀ T, s < T → IsNormalPhase v ρ T}

end BoseGas2D.Gas

end

section

open MeasureTheory

namespace BoseGas2D.Planar

/-- **Theorem 2.1 (two-dimensional synchronization).** For every `α > 0` there are positive `p₀`, `σ₀`, `c`,
`C` and a size `n₀` such that for all `n ≥ n₀`, `p ≤ p₀` and `0 ≤ σ ≤ σ₀` the following holds on the torus
`(ℤ/nℤ)²`. Let `μ` be a law of masks that erases each set `S` of edges with probability at most `p^|S|`
(`ErasureBound`). Given the mask, let the errors on the edges be independent, symmetric, with densities,
carried by `[-1/2, 1/2]`, and with second moment at most `σ²` on the edges that are not erased (`ErrorLaw`).
The law of each error depends only on its edge and on whether this edge is erased. Then

* there is a test of modulus at most one, invariant under gradients, that recovers the twist `t`: its mean
  is `w e(t)` with a real `w ≥ 1/2` (`HasWindingTest`),
* for all vertices `a`, `b` there is a test of modulus at most one, depending only on the observations and the
  mask in the ball of radius `C (1 + dist(a,b))` about `a`, that recovers the phase difference: without twist
  its mean is `u e(θ_b - θ_a)` with a real `u ≥ c (1 + dist(a,b))^(-α)` (`HasOpenTest`). An edge is in the
  ball if its starting point is. -/
theorem planar_synchronization (α : ℝ) (hα : 0 < α) :
    ∃ p₀ σ₀ c C : ℝ, 0 < p₀ ∧ 0 < σ₀ ∧ 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∀ p σ : ℝ, p ≤ p₀ → 0 ≤ σ → σ ≤ σ₀ →
      ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
      ∀ ν : Edge n → Bool → Measure ℝ, ErrorLaw σ ν →
        HasWindingTest μ ν ∧ ∀ a b : Vertex n, HasOpenTest μ ν α c C a b := by
  sorry

end BoseGas2D.Planar

end

section

open MeasureTheory Filter Topology Set

namespace BoseGas2D.Planar

/-- **Corollary 10.1 (the planar XY model on the Nishimori line).** The disorder average of the
correlation is `averageCorr` on the torus of side `n` and `boxAverageCorr Λ` on a finite part `Λ` of
`ℤ²` with free boundary. The curvature is `I_n(β)`. In order, for `β ≥ 0`:

1. on every torus the correlation is real, nonnegative and nondecreasing in `β`,
2. its limit `L` along finite parts exhausting `ℤ²` exists and has the same properties,
3. for every `ε > 0`, at all `β ≥ β₀(ε)` both lie between two powers of the distance; the lower one
   has the exponent `ε` and a constant that depends on `ε` only,
4. the curvature is nonnegative and nondecreasing in `β`,
5. at large `β` it has a strictly positive lower limit,
6. at small `β > 0` the correlations decay exponentially in the distance, and the curvature in `n`.

The bounds for tori in 3 and 6 hold for all large `n`. -/
theorem nishimori_line :
    (∀ (n : ℕ) [NeZero n] (a b : Vertex n),
      (∀ β, 0 ≤ β → (averageCorr torusSrc target (vonMises β) a b).im = 0 ∧
        0 ≤ (averageCorr torusSrc target (vonMises β) a b).re) ∧
      MonotoneOn (fun β => (averageCorr torusSrc target (vonMises β) a b).re) (Ici 0)) ∧
    ∃ L : ℝ → Site → Site → ℝ,
      (∀ β, 0 ≤ β → ∀ a b, 0 ≤ L β a b ∧
        Tendsto (fun Λ : Finset Site => boxAverageCorr Λ (vonMises β) a b) atTop
          (𝓝 (L β a b : ℂ))) ∧
      (∀ a b, MonotoneOn (fun β => L β a b) (Ici 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ β, β₀ ≤ β →
        ∃ (C c' : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c' ∧
          (∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ a b : Vertex n,
            c * (1 + (supDist a b : ℝ)) ^ (-ε) ≤
              (averageCorr torusSrc target (vonMises β) a b).re ∧
            (averageCorr torusSrc target (vonMises β) a b).re ≤
              C * (1 + (supDist a b : ℝ)) ^ (-c')) ∧
          ∀ a b : Site, c * (1 + (siteDist a b : ℝ)) ^ (-ε) ≤ L β a b ∧
            L β a b ≤ C * (1 + (siteDist a b : ℝ)) ^ (-c')) ∧
      (∀ (n : ℕ) [NeZero n],
        (∀ β, 0 ≤ β → 0 ≤ curvature torusSrc target (vonMises β) (twist n)) ∧
        MonotoneOn (fun β => curvature torusSrc target (vonMises β) (twist n)) (Ici 0)) ∧
      (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
        ∀ (n : ℕ) [NeZero n], n₀ ≤ n → c ≤ curvature torusSrc target (vonMises β) (twist n)) ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∃ (C c : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c ∧
        (∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ a b : Vertex n,
          (averageCorr torusSrc target (vonMises β) a b).re ≤ C * Real.exp (-c * supDist a b)) ∧
        (∀ a b : Site, L β a b ≤ C * Real.exp (-c * siteDist a b)) ∧
        ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
          curvature torusSrc target (vonMises β) (twist n) ≤ C * Real.exp (-c * n) := by
  sorry

end BoseGas2D.Planar

end

section

open Filter Topology

namespace BoseGas2D.Gas

/-- **Theorem 1.1**, both parts with the same threshold `ρ₀`. Let `v` be measurable and radial, with values
in `[0, ∞]`, of finite range and nonzero on a set of positive area (`IsRepulsive`). There are `ρ₀`, `Cs` and
`c`, positive and depending on `v` only, such that for every density `0 < ρ < ρ₀`, with `ℓ = log (1/ρ)`:

* (a) at every temperature `0 < T ≤ ρ / (ℓ log ℓ)` the superfluid fraction is at least `c T / ρ`, and the
  one-particle density matrix between `x` and `x + z` lies between `c' (1 + |z|_L)^(-1/2)` and
  `C (1 + |z|_L)^(-ν)` with `ν > 0`,
* (b) at every temperature `T ≥ 4πρ / (log ℓ - log log ℓ - Cs)` the superfluid fraction lies between `0` and
  `C exp (-c L)`, and the density matrix between `0` and `C exp (-c |z|_L)`.

Both hold for all numbers of particles `N = n + 1` and sides `L ≥ L₀` with `|N / L² - ρ| ≤ δ`, and all `x`,
`z`. The partition function without twist is positive there. The constants `c'`, `C`, `ν`, `δ`, `L₀`, and `c` in (b), may
depend on `v`, `ρ` and `T`, not on `N`, `L`, `x`, `z`. -/
theorem two_phases {v : ℝ → ENNReal} (hv : IsRepulsive v) :
    ∃ ρ₀ Cs c : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ 0 < Cs ∧ 0 < c ∧
      ∀ ρ, 0 < ρ → ρ < ρ₀ → 1 < diluteLog Cs ρ ∧
        (∀ T, 0 < T → T ≤ ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) →
          ∃ c' C ν δ L₀ : ℝ, 0 < c' ∧ 0 < C ∧ 0 < ν ∧ 0 < δ ∧ 0 < L₀ ∧
            ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
              0 < (partitionFunction v L T (n + 1) 0).re ∧
              c * T / ρ ≤ superfluidFraction v L T (n + 1) ∧
              ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
                c' * (1 + torusNorm L z) ^ (-(1 / 2) : ℝ) ≤ (densityMatrix v L T n x (x + z)).re ∧
                (densityMatrix v L T n x (x + z)).re ≤ C * (1 + torusNorm L z) ^ (-ν)) ∧
        ∀ T, 4 * Real.pi * ρ / diluteLog Cs ρ ≤ T →
          ∃ C c δ L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 0 < L₀ ∧
            ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
              0 < (partitionFunction v L T (n + 1) 0).re ∧
              0 ≤ superfluidFraction v L T (n + 1) ∧
              superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
              ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
                0 ≤ (densityMatrix v L T n x (x + z)).re ∧
                (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by
  sorry

/-- **The endpoints.** Let `v` be as in Theorem 1.1. There are `ρ₀` and `Cs`, positive and depending on `v`
only, such that for every density `0 < ρ < ρ₀`, with `ℓ = log (1/ρ)`,
`0 < ρ / (ℓ log ℓ) ≤ T_-(ρ) ≤ T_+(ρ) ≤ 4πρ / (log ℓ - log log ℓ - Cs)`, and the last denominator is larger than
one. Also `limsup T_+(ρ) log ℓ / (4πρ) ≤ 1` as `ρ ↓ 0`. -/
theorem endpoint_bounds {v : ℝ → ENNReal} (hv : IsRepulsive v) :
    (∃ ρ₀ Cs : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ 0 < Cs ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ →
      0 < ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) ∧ 1 < diluteLog Cs ρ ∧
      ((ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) : ℝ) : EReal) ≤ lowerEndpoint v ρ ∧
      lowerEndpoint v ρ ≤ upperEndpoint v ρ ∧
      upperEndpoint v ρ ≤ ((4 * Real.pi * ρ / diluteLog Cs ρ : ℝ) : EReal)) ∧
    limsup (fun ρ : ℝ => upperEndpoint v ρ *
      ((Real.log (Real.log (1 / ρ)) / (4 * Real.pi * ρ) : ℝ) : EReal)) (𝓝[>] 0) ≤ 1 := by
  sorry

end BoseGas2D.Gas

end
