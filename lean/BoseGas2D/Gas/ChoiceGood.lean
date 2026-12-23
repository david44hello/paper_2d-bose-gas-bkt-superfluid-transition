-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceOverlap

/-!
# Densities with a law of the mask

The three properties of a density that are used at the end are stable under sums. A piece has them.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Choice

open Planar

variable {n N : ℕ} [NeZero N]

open Classical in
/-- The weight of a mask in the bound for the overlap. -/
def overlapWeight (M : ℕ) (b b' : Vertex N) (m : Mask N) : ℝ≥0∞ :=
  if b = b' then (if m (b, .east) = false then 1 else 0) else ENNReal.ofReal (currentAffinity M m b b')

/-- The overlap of a density with itself after moving one point. -/
def selfOverlap (N : ℕ) (s : ℝ) (b b' : Vertex N) (z : Plane) (D : (Fin (n + 1) → Plane) → ℝ≥0∞) :
    ℝ≥0∞ :=
  twice N s b b' z fun x Y => (fold (N * s) D (Fin.cons x Y : Fin (n + 1) → Plane) *
    fold (N * s) D (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ)

/-- The masses `ρ` of the masks belong to the density `D`. -/
structure IsGood (M : ℕ) (s : ℝ) (D : (Fin (n + 1) → Plane) → ℝ≥0∞) (ρ : Mask N → ℝ≥0∞) : Prop where
  measurable : Measurable D
  mass : ∑ m, ρ m = ∫⁻ y, D y
  wind : ∀ g : (Fin (n + 1) → Plane) → ℝ, Measurable g → (∀ y (σ : Equiv.Perm (Fin (n + 1)))
    (u : Fin (n + 1) → Fin 2 → ℤ), g (fun i => y (σ i) + period (N * s) (u i)) = g y) →
      ∑ m, ρ m * ENNReal.ofReal (condVariance M m) ≤
        ∫⁻ y, D y * ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2)
  overlap : ∀ (b b' : Vertex N) (z : Plane), ENNReal.ofReal (s ^ 2 / 4) ≤ volume (region N s b b' z) →
    ENNReal.ofReal (1 / 32) * (n ! * ∑ m, ρ m * overlapWeight M b b' m) ≤ selfOverlap N s b b' z D

theorem IsGood.const_mul {M : ℕ} {s : ℝ} {D : (Fin (n + 1) → Plane) → ℝ≥0∞} {ρ : Mask N → ℝ≥0∞}
    (h : IsGood M s D ρ) (w : ℝ≥0∞) : IsGood M s (fun y => w * D y) fun m => w * ρ m where
  measurable := h.measurable.const_mul w
  mass := by rw [lintegral_const_mul _ h.measurable, ← h.mass, Finset.mul_sum]
  wind g hg hgp := by
    calc _ = w * ∑ m, ρ m * ENNReal.ofReal (condVariance M m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ ≤ w * _ := mul_le_mul_right (h.wind g hg hgp) w
      _ ≤ _ := (lintegral_const_mul_le _ _).trans (le_of_eq (lintegral_congr fun y =>
          (mul_assoc _ _ _).symm))
  overlap b b' z hz := by
    calc _ = w * (ENNReal.ofReal (1 / 32) * (n ! * ∑ m, ρ m * overlapWeight M b b' m)) := by
          have : ∑ m, w * ρ m * overlapWeight M b b' m = w * ∑ m, ρ m * overlapWeight M b b' m := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
          rw [this]; ring
      _ ≤ w * _ := mul_le_mul_right (h.overlap b b' z hz) w
      _ ≤ _ := mul_twice_le _ _
      _ = _ := by
          unfold selfOverlap
          congr 1
          funext x Y
          rw [fold_const_mul, fold_const_mul, mul_mul_mul_comm,
            ENNReal.mul_rpow_of_nonneg (w * w) _ (by norm_num : (0 : ℝ) ≤ 1 / 2), sqrt_mul_self]

theorem IsGood.sum {A : Type*} (S : Finset A) {M : ℕ} {s : ℝ} {D : A → (Fin (n + 1) → Plane) → ℝ≥0∞}
    {ρ : A → Mask N → ℝ≥0∞} (h : ∀ α, IsGood M s (D α) (ρ α)) :
    IsGood M s (fun y => ∑ α ∈ S, D α y) fun m => ∑ α ∈ S, ρ α m where
  measurable := Finset.measurable_sum _ fun α _ => (h α).measurable
  mass := by
    rw [lintegral_finsetSum _ fun α _ => (h α).measurable, Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => (h α).mass
  wind g hg hgp := by
    calc _ = ∑ α ∈ S, ∑ m, ρ α m * ENNReal.ofReal (condVariance M m) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_mul S (fun α => ρ α m) _
      _ ≤ _ := Finset.sum_le_sum fun α _ => (h α).wind g hg hgp
      _ ≤ _ := sum_lintegral_le _ _ _
      _ = _ := lintegral_congr fun y => (Finset.sum_mul _ _ _).symm
  overlap b b' z hz := by
    calc _ = ∑ α ∈ S, ENNReal.ofReal (1 / 32) * (n ! * ∑ m, ρ α m * overlapWeight M b b' m) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          congr 3
          funext m
          exact Finset.sum_mul S (fun α => ρ α m) _
      _ ≤ _ := Finset.sum_le_sum fun α _ => (h α).overlap b b' z hz
      _ ≤ _ := sum_twice_le _ _
      _ ≤ _ := twice_mono fun x Y => by
          rw [fold_sum, fold_sum]
          exact sum_sqrt_mul_le _ _ _

/-! ### A piece -/

namespace IsPiece

variable {M : ℕ} {m₀ : Mask N} {K : ℕ}
  {s r₀ τ η : ℝ} {P : Vertex N → Set Plane} {h f : Fin (n + 1) → Plane → ℝ≥0∞}
  {a : Fin (n + 1) → Fin 2 → ℤ} {κ : Kept m₀ M ↪ Fin (n + 1)}

open Classical in
/-- The masses of the masks for a piece. -/
def _root_.BoseGas2D.Gas.Choice.pieceWeight (s r₀ η : ℝ) (P : Vertex N → Set Plane)
    (f : Fin (n + 1) → Plane → ℝ≥0∞) (a : Fin (n + 1) → Fin 2 → ℤ) (κ : Kept m₀ M ↪ Fin (n + 1))
    (m : Mask N) : ℝ≥0∞ :=
  ∑ X, if maskOf m₀ X = m then
    ∑ c, exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X else 0

theorem sum_pieceWeight_mul (F : Mask N → ℝ≥0∞) :
    ∑ m, pieceWeight s r₀ η P f a κ m * F m = ∑ X, (∑ c, exceptional s r₀ P κ f
      (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X) * F (maskOf m₀ X) := by
  classical
  unfold pieceWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single_of_mem (maskOf m₀ X) (Finset.mem_univ _) fun m _ hm => by
    rw [if_neg (Ne.symm hm), zero_mul], if_pos rfl, Finset.sum_mul]

variable (H : IsPiece K s r₀ τ η P h f a κ)

include H

theorem isGood (hη : η ≤ 1 / 16) : IsGood M s (fun y => ∑ c, coinDensity s r₀ P f a κ c y)
    (pieceWeight s r₀ η P f a κ) where
  measurable := Finset.measurable_sum _ fun c _ => H.measurable_coinDensity c
  mass := by
    have h1 := sum_pieceWeight_mul (s := s) (r₀ := r₀) (η := η) (P := P) (f := f) (a := a) (κ := κ)
      fun _ => 1
    simp only [mul_one] at h1
    rw [h1, lintegral_finsetSum _ fun c _ => H.measurable_coinDensity c, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => H.sum_exceptional c
  wind g hg hgp := by
    rw [sum_pieceWeight_mul]
    exact H.sum_condVariance_le hg hgp
  overlap b b' z hz := by
    rw [sum_pieceWeight_mul]
    have hle : ∀ {x : ℝ} (A : ℝ≥0∞), 1 / 32 ≤ x →
        ENNReal.ofReal (1 / 32) * A ≤ ENNReal.ofReal x * A := fun A hx =>
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hx) A
    by_cases hb : b = b'
    · subst hb
      simp only [overlapWeight, if_true]
      exact (hle _ (by norm_num)).trans (H.sum_mask_le hη hz)
    · simp only [overlapWeight, hb, if_false]
      exact (hle _ (by norm_num)).trans (H.sum_affinity_le hη hb hz)

open Classical in
theorem sum_pieceWeight_erased_le {θ : ℝ≥0∞} (hθ : θ ≤ 1)
    (hb : 1 - ENNReal.ofReal (1 - η) ^ (4 * M) ≤ θ ^ 4) (S : Finset (Edge N))
    (hS : ∀ e ∈ S, m₀ e = false) :
    ∑ m, pieceWeight s r₀ η P f a κ m * (if ∀ e ∈ S, m e = true then 1 else 0) ≤
      (2 * θ) ^ S.card * ∫⁻ y, ∑ c, coinDensity s r₀ P f a κ c y := by
  rw [sum_pieceWeight_mul fun m => if ∀ e ∈ S, m e = true then 1 else 0,
    lintegral_finsetSum _ fun c _ => H.measurable_coinDensity c, Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => le_trans (le_of_eq (Finset.sum_congr rfl fun X _ => ?_))
    (H.sum_erased_le hθ hb S hS c)
  split_ifs <;> simp

end IsPiece

/-! ### The sum over the coins -/

section Expand

variable {M : ℕ} {m₀ : Mask N} {s r₀ : ℝ} {P : Vertex N → Set Plane}
  {f : Fin (n + 1) → Plane → ℝ≥0∞} {a : Fin (n + 1) → Fin 2 → ℤ} {κ : Kept m₀ M ↪ Fin (n + 1)}

/-- The number of outcomes of the coins of the erased edges. -/
def idle (m₀ : Mask N) (M : ℕ) : ℕ :=
  Fintype.card ({k : Edge N × Fin M // ¬m₀ k.1 = false} → Bool)

theorem sum_coins (F : (Kept m₀ M → Bool) → ℝ≥0∞) :
    ∑ c : Coins N M, F (fun k => c k.1.1 k.1.2) = idle m₀ M * ∑ c, F c := by
  let e : Coins N M ≃ (Kept m₀ M → Bool) × ({k : Edge N × Fin M // ¬m₀ k.1 = false} → Bool) :=
    (Equiv.curry (Edge N) (Fin M) Bool).symm.trans
      (Equiv.piEquivPiSubtypeProd (fun k : Edge N × Fin M => m₀ k.1 = false) fun _ => Bool)
  have h1 : ∑ c : Coins N M, F (fun k => c k.1.1 k.1.2) = ∑ c : Coins N M, F (e c).1 := rfl
  rw [h1, Equiv.sum_comp e fun q => F q.1, Fintype.sum_prod_type_right]
  simp [idle]

/-- The density where the placed points have a fair choice between two cells. -/
theorem idle_mul_exclusionDensity {g : Fin (n + 1) → Plane → ℝ≥0∞} {w : ℝ≥0∞}
    (h1 : ∀ k x, g (κ k) x = w * ∑ c : Bool, block s P (a (κ k) + cellStep k.1.1.2 c) x)
    (h2 : ∀ i ∉ Set.range κ, g i = f i) (y : Fin (n + 1) → Plane) :
    idle m₀ M * exclusionDensity (N * s) r₀ g y =
      w ^ Fintype.card (Kept m₀ M) * ∑ c, coinDensity s r₀ P f a κ c y := by
  classical
  have hsplit : ∀ F : Fin (n + 1) → ℝ≥0∞, ∏ i, F i = (∏ i ∈ others κ, F i) * ∏ k, F (κ k) :=
    fun F => by rw [← Finset.prod_compl_mul_prod (Finset.univ.map κ), Finset.prod_map]; rfl
  let q : (Kept m₀ M → Bool) → Kept m₀ M → Fin 2 → ℤ := fun c k => a (κ k) + cellStep k.1.1.2 (c k)
  have h3 : ∑ c, coinDensity s r₀ P f a κ c y =
      idle m₀ M * ∑ c : Kept m₀ M → Bool, exclusionDensity (N * s) r₀ (placed s P κ f (q c)) y := by
    rw [← sum_coins]
    rfl
  have h4 : ∀ q, exclusionDensity (N * s) r₀ (placed s P κ f q) y =
      apart (N * s) r₀ (fun i i' => i ≠ i') y * (∏ i ∈ others κ, f i (y i)) *
        ∏ k, block s P (q k) (y (κ k)) := fun q => by
    rw [exclusionDensity_eq, hsplit, mul_assoc]
    congr 2
    · exact Finset.prod_congr rfl fun i hi => by rw [placed_of_notMem _ (mem_others.1 hi)]
    · exact Finset.prod_congr rfl fun k _ => by rw [placed_apply]
  have h5 : exclusionDensity (N * s) r₀ g y = apart (N * s) r₀ (fun i i' => i ≠ i') y *
      (∏ i ∈ others κ, f i (y i)) * (w ^ Fintype.card (Kept m₀ M) *
        ∑ c : Kept m₀ M → Bool, ∏ k, block s P (q c k) (y (κ k))) := by
    rw [exclusionDensity_eq, hsplit, mul_assoc]
    congr 2
    · exact Finset.prod_congr rfl fun i hi => by rw [h2 _ (mem_others.1 hi)]
    · simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h3, h5]
  simp only [h4, ← Finset.mul_sum]
  ring

end Expand

end BoseGas2D.Gas.Choice
