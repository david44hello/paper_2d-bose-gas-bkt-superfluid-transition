-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import BoseGas2D.Defs.Discrete

@[expose] public section
noncomputable section

namespace BoseGas2D

/-- Input package for one scale-renormalization step (Lemma 3.1).
Captures the update identities, net cover, local posterior error decomposition,
and clean-region cancellation; construction of `c, J`, oddness, and local
conditional-probability measurability reside in the external probabilistic model. -/
structure LocalCorrectionInput (n : ℕ) [NeZero n] where
  r : ℕ
  hr : 4 ≤ r
  hn : 4 * (2048 * r) ≤ n
  η : ℝ
  hη_pos : 0 < η
  hη_lt : η < 1 / 2
  /-- Scale-`r` real error, integer charge, and real observable lift fields. -/
  E : TorusEdge n → ℝ
  k : TorusFace n → ℤ
  v : TorusFace n → ℝ
  hv_eq : ∀ f, v f = curlField E f - (k f : ℝ)
  /-- Maximal net `G` of faces at pairwise distance `> r`. -/
  G : Finset (TorusFace n)
  hG_cover : ∀ f : TorusFace n, ∃ x ∈ G, torusSupDist f x ≤ r
  hG_sep : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → r < torusSupDist x y
  /-- Local error cost `A_x` and test tail probabilities `q_{z,i}` (`i = 1, 2, 3`). -/
  A : TorusFace n → ℝ
  hA_nonneg : ∀ x, 0 ≤ A x
  q1 : TorusFace n → ℝ
  q2 : TorusFace n → ℝ
  q3 : TorusFace n → ℝ
  hq1_nonneg : ∀ z, 0 ≤ q1 z
  hq2_nonneg : ∀ z, 0 ≤ q2 z
  hq3_nonneg : ∀ z, 0 ≤ q3 z
  /-- Vote field `c` supported on `G` and hidden transport field `J`. -/
  c : TorusFace n → ℤ
  J : TorusEdge n → ℤ
  hc_supp : ∀ f, c f ≠ 0 → f ∈ G
  /-- Next-scale error cost `A_y^+` and vote probability `P(V_z)`. -/
  A_next : TorusFace n → ℝ
  voteProb : TorusFace n → ℝ
  /-- Error indicator `F_z` (grouping failure, missed vote, false vote, or wrong rounding). -/
  errorAt : TorusFace n → Prop
  /-- Vote probability bound `(1 - η) P(V_z) ≤ U_z(301)`. -/
  hvote_raw : ∀ z ∈ G, (1 - η) * voteProb z ≤
    ∑ x ∈ G.filter (fun x => torusSupDist x z ≤ 301 * r), A x
  /-- Per-center local error cost `a_{F_z}(F_z)` decomposed into the four events. -/
  aD : TorusFace n → ℝ
  aFalseVote : TorusFace n → ℝ
  aMissVote : TorusFace n → ℝ
  aWrongRound : TorusFace n → ℝ
  haD_bound : ∀ z ∈ G, aD z ≤
    ∑ x ∈ G.filter (fun x => torusSupDist x z ≤ 301 * r),
      ∑ x' ∈ G.filter (fun x' => torusSupDist x' z ≤ 301 * r),
        if 10 * r < torusSupDist x x' then A x * A x' else 0
  haFalseVote_bound : ∀ z ∈ G, aFalseVote z ≤ Real.sqrt η * voteProb z
  haMissVote_bound : ∀ z ∈ G, aMissVote z ≤
    (2 * (Real.sqrt (q1 z) + Real.sqrt (q2 z)) / Real.sqrt η) *
      ∑ x ∈ G.filter (fun x => torusSupDist x z ≤ 5 * r), A x
  haWrongRound_bound : ∀ z ∈ G, aWrongRound z ≤
    Real.sqrt (q3 z) * ∑ x ∈ G.filter (fun x => torusSupDist x z ≤ 97 * r), A x
  /-- Subadditivity and conditional Jensen from `M_y^+ ⊆ ⋃_{z ∈ G_y(2648)} F_z`. -/
  hA_next_subadd : ∀ y : TorusFace n, A_next y ≤
    ∑ z ∈ G.filter (fun z => torusSupDist z y ≤ 2648 * r),
      (aD z + aFalseVote z + aMissVote z + aWrongRound z)
  /-- Election and neutral-component transport guarantee: away from errors, `k^+` vanishes. -/
  hclean_cancel : ∀ w : TorusFace n,
    (∀ z ∈ G, torusSupDist z w ≤ 600 * r → ¬ errorAt z) →
    k w - c w -
      (J ((w.1, w.2), .east) + J ((w.1 + 1, w.2), .north)
        - J ((w.1, w.2 + 1), .east) - J ((w.1, w.2), .north)) = 0

/-- Net ball `G_z(b) = G ∩ B_{br}(z)`. -/
def LocalCorrectionInput.netBall {n : ℕ} [NeZero n] (I : LocalCorrectionInput n)
    (z : TorusFace n) (b : ℕ) : Finset (TorusFace n) :=
  I.G.filter (fun x => torusSupDist x z ≤ b * I.r)

/-- Aggregate local error `U_z(b) = ∑_{x ∈ G_z(b)} A_x`. -/
def LocalCorrectionInput.U {n : ℕ} [NeZero n] (I : LocalCorrectionInput n)
    (z : TorusFace n) (b : ℕ) : ℝ :=
  ∑ x ∈ I.netBall z b, I.A x

/-- Updated observable lift `v^+ = v + c`. -/
def LocalCorrectionInput.vNext {n : ℕ} [NeZero n] (I : LocalCorrectionInput n)
    (f : TorusFace n) : ℝ :=
  I.v f + (I.c f : ℝ)

/-- Updated error field `E^+ = E - J`. -/
def LocalCorrectionInput.ENext {n : ℕ} [NeZero n] (I : LocalCorrectionInput n)
    (e : TorusEdge n) : ℝ :=
  I.E e - (I.J e : ℝ)

/-- Updated integer charge field `k^+ = k - c - dJ`. -/
def LocalCorrectionInput.kNext {n : ℕ} [NeZero n] (I : LocalCorrectionInput n)
    (f : TorusFace n) : ℤ :=
  I.k f - I.c f -
    (I.J ((f.1, f.2), .east) + I.J ((f.1 + 1, f.2), .north)
      - I.J ((f.1, f.2 + 1), .east) - I.J ((f.1, f.2), .north))

/-- Input package for the multiscale iteration (Lemma 4.1). -/
structure ScaleIterationInput where
  P : ℕ
  H : ℝ
  hH : 2 * (P : ℝ) + 20 < H
  C_B : ℝ
  hCB_pos : 1 ≤ C_B
  C_0 : ℝ
  hC0_pos : 1 ≤ C_0
  /-- Scale-`j` maximal mask cost `A_j^*` and averaged noise cost for admissible test fields. -/
  Astar : ℝ → ℝ → ℝ → ℕ → ℝ
  noiseCost : ℝ → ℝ → ℝ → ℕ → ℝ
  hA_nonneg : ∀ η p σ j, 0 ≤ Astar η p σ j
  hA0 : ∀ η p σ, 0 < η → η < 1 / 2 → 0 ≤ p → 0 ≤ σ →
    Astar η p σ 0 ≤ C_0 * (σ + Real.sqrt p)
  /-- Transport second-moment bound (4.4) summed over scales `i < j`. -/
  hnoise_step : ∀ η p σ ε j, 0 < η → η < 1 / 2 → 0 ≤ p → 0 ≤ σ → 0 < ε →
    (∀ i < j, Astar η p σ i ≤ ε * ((4 * (2048 : ℝ) ^ i) ^ (-H))) →
    noiseCost η p σ j ≤ C_B * C_0 * (σ + Real.sqrt p + Real.sqrt ε)
  /-- One-step recursion for `A_{j+1}^*` derived from Lemma 3.1 and disjoint mask bits. -/
  hA_step : ∀ η p σ ε j, 0 < η → η < 1 / 2 → 0 ≤ p → 0 ≤ σ → 0 < ε →
    (∀ i ≤ j, Astar η p σ i ≤ ε * ((4 * (2048 : ℝ) ^ i) ^ (-H))) →
    Astar η p σ (j + 1) ≤
      C_B * Astar η p σ j *
        (Astar η p σ j + Real.sqrt η + Real.sqrt (C_B * (σ ^ 2 + p + ε) / η))

/-- Input package for the shell-product lower bound (Lemma 5.1).
The word-expansion defect inequality encodes the residue-class independence and
Cauchy–Schwarz factorization from Section 5.2; `Z 0 = 1` represents `Z_{-1} = 1`. -/
structure ShellProductInput (K : ℕ) (t₀ δ : ℝ) where
  m₀ : ℕ
  Z : ℕ → ℝ
  hZ0 : Z 0 = 1
  /-- Word-expansion defect bound with explicit integer division `Nat.div` before real cast. -/
  hword_expand : ∀ m ≤ m₀,
    (∀ k < m, t₀ * Z k ≤ Z (k + 1)) →
    0 < Z m →
    |Z (m + 1) - Z m| / Z m ≤
      ∑ s ∈ Finset.Icc 1 (m + 1),
        ((3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ))
          + (3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (1 + ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ))
              * ((2 : ℝ) ^ (-4 : ℤ) / t₀) ^ (m + 1 - s))

/-- Observable synchronization test on `(ℤ / nℤ)²`: measurable in edge observations
for each fixed finite mask, periodic modulo `1`, and bounded by `1` in modulus. -/
structure SyncTest (n : ℕ) where
  eval : (TorusEdge n → ℝ) → (TorusEdge n → Bool) → ℂ
  measurable_eval : ∀ m : TorusEdge n → Bool, Measurable (fun Y : TorusEdge n → ℝ => eval Y m)
  norm_le_one : ∀ Y m, ‖eval Y m‖ ≤ 1
  periodic_int : ∀ Y (k : TorusEdge n → ℤ) m,
    eval (fun e => Y e + (k e : ℝ)) m = eval Y m

/-- Synchronization model tying Sections 3–5 to Theorem 2.1, parameterized by an explicit
deletion-dominated `MaskLaw` on `TorusEdge n` and conditional noise bound `σ ≥ 0`. -/
structure SyncModel where
  /-- Expected value of a test `T` under a deletion-dominated mask law `μ : MaskLaw (TorusEdge n) p`,
  conditionally independent symmetric edge errors with variance `≤ σ²` on unerased edges,
  vertex phases `θ`, and twist `t`. -/
  expect : ∀ (n : ℕ) [NeZero n] (p : ℝ),
    MaskLaw (TorusEdge n) p → ℝ → (TorusVert n → ℝ) → ℝ → SyncTest n → ℂ
  /-- Multiscale curl-corrected winding test `T_{j,f}` from Section 5.1. -/
  windingCandidate : ∀ (n : ℕ) [NeZero n] (p : ℝ), MaskLaw (TorusEdge n) p → ℝ → SyncTest n
  /-- Real sign-symmetric amplitude `w` of the winding test (independent of `θ, t`). -/
  windingWeight : ∀ (n : ℕ) [NeZero n] (p : ℝ), MaskLaw (TorusEdge n) p → ℝ → ℝ
  hwinding_grad_inv : ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ)
    (Y : TorusEdge n → ℝ) (φ : TorusVert n → ℝ) (m : TorusEdge n → Bool),
    (windingCandidate n p μ σ).eval (fun e => Y e + gradField φ e) m =
      (windingCandidate n p μ σ).eval Y m
  hwinding_twist_equiv : ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ)
    (Y : TorusEdge n → ℝ) (t' : ℝ) (m : TorusEdge n → Bool),
    (windingCandidate n p μ σ).eval (fun e => Y e + t' * twistField n e) m =
      eTurn t' * (windingCandidate n p μ σ).eval Y m
  hwinding_expect : ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ)
    (θ : TorusVert n → ℝ) (t : ℝ),
    expect n p μ σ θ t (windingCandidate n p μ σ) = (windingWeight n p μ σ : ℂ) * eTurn t
  /-- Section 5.1 expectation bound via `cos(2πx) ≥ 1 - 2π² x²` and Lemma 4.1,
  uniform over all admissible mask laws `μ` and samples `n ≥ n₁`. -/
  C_w : ℝ
  hCw_pos : 0 < C_w
  hwinding_lower : ∀ ε : ℝ, 0 < ε → ∃ p₁ > 0, ∃ σ₁ > 0, ∃ n₁ : ℕ,
    ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ),
      p ≤ p₁ → 0 ≤ σ → σ ≤ σ₁ → n₁ ≤ n →
      1 - 2 * Real.pi ^ 2 * (C_w * (σ + Real.sqrt p + Real.sqrt ε)) ^ 2 - 2 * C_w * ε ≤
        windingWeight n p μ σ
  /-- Localized open spread-flow test `U_{ab}` from Sections 5.1–5.3. -/
  openCandidate : ∀ (n : ℕ) [NeZero n] (p : ℝ),
    MaskLaw (TorusEdge n) p → ℝ → ℝ → TorusVert n → TorusVert n → SyncTest n
  /-- Real sign-symmetric amplitude `u` of the open test at `t = 0` (independent of `θ`). -/
  openWeight : ∀ (n : ℕ) [NeZero n] (p : ℝ),
    MaskLaw (TorusEdge n) p → ℝ → ℝ → TorusVert n → TorusVert n → ℝ
  C_loc : ℝ
  hC_loc_pos : 0 < C_loc
  hopen_local : ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ α : ℝ)
    (a b : TorusVert n) (Y₁ Y₂ : TorusEdge n → ℝ) (m₁ m₂ : TorusEdge n → Bool),
    (∀ e : TorusEdge n, (torusSupDist (edgeSrc e) a : ℝ) ≤ C_loc * (1 + (torusSupDist a b : ℝ)) →
      Y₁ e = Y₂ e ∧ m₁ e = m₂ e) →
    (openCandidate n p μ σ α a b).eval Y₁ m₁ = (openCandidate n p μ σ α a b).eval Y₂ m₂
  hopen_grad_equiv : ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ α : ℝ)
    (a b : TorusVert n) (Y : TorusEdge n → ℝ) (φ : TorusVert n → ℝ) (m : TorusEdge n → Bool),
    (openCandidate n p μ σ α a b).eval (fun e => Y e + gradField φ e) m =
      eTurn (φ b - φ a) * (openCandidate n p μ σ α a b).eval Y m
  hopen_expect : ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ α : ℝ)
    (θ : TorusVert n → ℝ) (a b : TorusVert n), 0 < α →
    expect n p μ σ θ 0 (openCandidate n p μ σ α a b) =
      (openWeight n p μ σ α a b : ℂ) * eTurn (θ b - θ a)
  /-- Section 5.3 lower bound from Lemma 5.1 shell product minus charge error,
  uniform over all admissible mask laws `μ`, samples `n ≥ n₁`, and sites `a, b`. -/
  hopen_lower : ∀ α : ℝ, 0 < α → ∀ t₀ : ℝ, 3 / 4 < t₀ → t₀ < 1 →
    ∃ C_open : ℝ, 0 < C_open ∧ ∃ H_open : ℝ, 1 < H_open ∧ ∀ ε : ℝ, 0 < ε →
      ∃ p₁ > 0, ∃ σ₁ > 0, ∃ n₁ : ℕ,
      ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ) (a b : TorusVert n),
        p ≤ p₁ → 0 ≤ σ → σ ≤ σ₁ → n₁ ≤ n →
        (3 / 4 : ℝ) * t₀ ^ (Nat.ceil (Real.log (C_open * (1 + (torusSupDist a b : ℝ))) / Real.log 2) + 1)
          - C_open * ε * (1 + (torusSupDist a b : ℝ)) ^ (-H_open) ≤
            openWeight n p μ σ α a b

end BoseGas2D
