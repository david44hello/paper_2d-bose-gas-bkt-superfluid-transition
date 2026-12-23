-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
import BoseGas2D.Gas.SurviveSum

/-!
# Marked legs that survive against a frozen environment

At given anchors the density of the middle points is a mixture of pieces. In each piece the arms of
all legs outside a random set of marked legs are fixed, and the middle points of the legs in this set
have a product density with an exclusion.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

open Planar (Vertex)

/-- **Survivors.** -/
theorem exists_survivor_pieces (ν B : ℝ) (hν : 0 < ν) (hB : 1 ≤ B) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (M₁ K : ℕ) (q₁ : ℝ), 0 < q₁ → ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
      ∀ (v : ℝ → ℝ≥0∞) (N n m j' : ℕ) [NeZero N] (s h r₀ α : ℝ), IsRepulsive v →
        IsArmScale v N s h r₀ B ε η m j' → 0 ≤ α → α ≤ 1 →
        ∃ (κ : Type) (_ : Fintype κ) (Θ : κ → Type) (_ : ∀ t, MeasurableSpace (Θ t))
          (μ : ∀ t, Measure (Θ t)) (_ : ∀ t, SigmaFinite (μ t))
          (P : ∀ t, ((Fin n → Plane) × (Fin n → Plane)) × Θ t → Piece (Fin n) N),
          (∀ t, Measurable fun x : (((Fin n → Plane) × (Fin n → Plane)) × Θ t) × (Fin n → Plane) =>
            (P t x.1).density (N * s) r₀ x.2) ∧
          (∀ t F, MeasurableSet {x : (((Fin n → Plane) × (Fin n → Plane)) × Θ t) × (Fin n → Plane) |
            (P t x.1).flag x.2 = F}) ∧
          (∀ t A b θ, IsPiece K M₁ s r₀ ν lam (fun i => squareOf s (A i)) (P t ((A, b), θ))) ∧
          (∀ A b y, cutDensity v (N * s) h m j' A b y =
            ∑ t, ∫⁻ θ, (P t ((A, b), θ)).density (N * s) r₀ y ∂μ t) ∧
          ∀ A b (V : Finset (Vertex N)),
            ∑ t, ∫⁻ θ, ∑ F with V ⊆ F, (P t ((A, b), θ)).mass (N * s) r₀ F ∂μ t ≤
              armsMean v (N * s) h m j' A b fun P Q =>
                flagBound v N s h r₀ (ν / 2) α q₁ m K M₁ V P Q b := by
  refine ⟨Survive.lowerConst B, Survive.lowerConst_pos hB, fun M₁ K q₁ hq₁ => ?_⟩
  have hq : 0 < q₁ / (2 * K + 1) := by positivity
  have hqK : 2 * K * (q₁ / (2 * K + 1)) ≤ q₁ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η, hη, H⟩ := Survive.exists_isExpansion K (q₁ / (2 * K + 1)) hq
  refine ⟨1 / 10, η, by norm_num, hη, fun v N n m j' _ s h r₀ α hv hs hα hα' => ?_⟩
  choose U hU using H v N n m j' s h r₀ B (1 / 10) hv hs
  let X : Survive.Par := ⟨v, N, s, h, r₀, ν, Survive.lowerConst B, α, m, K, M₁⟩
  haveI : NeZero X.N := inferInstanceAs (NeZero N)
  have hX : Survive.Scales X B j' := ⟨hB, hs.side, hs.step, hs.time_lower, hs.time_upper, rfl⟩
  have hvm : Measurable X.v := hv.measurable
  have hU' : ∀ G, Survive.IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K (q₁ / (2 * K + 1)) G (U G) := hU
  refine ⟨Survive.Index n, inferInstance,
    fun t => (t.1.2ᶜ : Finset (Fin n)) → (Fin j' → Plane) × (Fin j' → Plane), fun _ => inferInstance,
    fun _ => volume, fun _ => inferInstance,
    fun t x => Survive.piece X (U t.1.2) t.1.1 t.1.2 t.2.1 t.2.2 x.1.1 x.1.2 (Survive.outer t.1.2 x.2),
    fun t => ?_, fun t F => ?_, fun t A b θ => ?_, fun A b y => ?_, fun A b V => ?_⟩
  · exact Survive.measurable_density_data hvm (hU' t.1.2) t.1.1 t.2.1 t.2.2
  · exact Survive.measurableSet_flag_data hvm (U t.1.2) t.1.1 t.2.1 t.2.2 F
  · exact Survive.isPiece hX hvm (hU' t.1.2)
  · refine (Survive.cutDensity_eq hX hvm hα hα' hU' A b y).trans ?_
    exact (Survive.sum_index fun p S => ∫⁻ θ,
      (Survive.piece X (U p.2) p.1 p.2 S.1 S.2 A b (Survive.outer p.2 θ)).density X.L X.r₀ y).symm
  · refine le_trans (le_of_eq ?_) (Survive.sum_mass_le hX hvm hν.le hq.le hqK hU' A b V)
    rw [← Survive.sum_index fun p S => ∫⁻ θ, ∫⁻ y, Survive.flagged X (U p.2) V A b p.1 p.2 S.1 S.2 θ y]
    refine Finset.sum_congr rfl fun t _ => lintegral_congr fun θ => ?_
    rw [← Survive.sum_mass_piece hvm (hU' t.1.2)]

end BoseGas2D.Gas
