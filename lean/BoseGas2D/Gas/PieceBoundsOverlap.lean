-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PieceBoundsSum
import BoseGas2D.Gas.PieceBoundsMask
import BoseGas2D.Gas.LoopGasSplit
import BoseGas2D.Gas.UnfoldLegs
import BoseGas2D.Gas.PeierlsLattice

/-!
# The overlap of a piece

The sum over the shifts of the spectators unfolds the integral over their positions to the plane.
The choice lemma bounds the integral over the positions of the free points at given spectators.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.PieceBounds

open Planar (Edge Dir Mask Vertex)

/-! ### Integrals over the cell -/

theorem restrict_cells {ι : Type} [Fintype ι] (L : ℝ) :
    (volume : Measure (ι → Plane)).restrict {Y | ∀ i, Y i ∈ cell L} =
      Measure.pi fun _ => volume.restrict (cell L) := by
  have h : {Y : ι → Plane | ∀ i, Y i ∈ cell L} = univ.pi fun _ => cell L := by
    ext Y; simp
  rw [h, volume_pi, Measure.restrict_pi_pi]

theorem lintegral_cells_split {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] (L : ℝ)
    (χ : κ ⊕ τ ≃ ι) {H : (κ → Plane) → (τ → Plane) → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ Y in {Y : ι → Plane | ∀ i, Y i ∈ cell L},
        H (fun j => Y (χ (.inl j))) (fun j => Y (χ (.inr j))) =
      ∫⁻ η in {η : τ → Plane | ∀ i, η i ∈ cell L}, ∫⁻ Q in {Q : κ → Plane | ∀ i, Q i ∈ cell L},
        H Q η := by
  rw [restrict_cells, restrict_cells, restrict_cells]
  have h1 := lintegral_comp_relabel (ν := (volume : Measure Plane).restrict (cell L)) χ
    fun w : κ ⊕ τ → Plane => H (fun j => w (.inl j)) fun j => w (.inr j)
  have hm : Measurable fun w : κ ⊕ τ → Plane =>
      ((fun j => w (.inl j), fun j => w (.inr j)) : (κ → Plane) × (τ → Plane)) := by fun_prop
  have h2 := lintegral_sum_type (ν := (volume : Measure Plane).restrict (cell L)) (ι := κ) (κ := τ)
    (h := fun w : κ ⊕ τ → Plane => H (fun j => w (.inl j)) fun j => w (.inr j)) (hH.comp hm)
  exact h1.trans h2

/-- The sum over the shifts of the spectators. -/
theorem lintegral_cells_unfold {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {L : ℝ}
    (hL : 0 < L) (χ : κ ⊕ τ ≃ ι) {H : (κ → Plane) → (τ → Plane) → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ Y in {Y : ι → Plane | ∀ i, Y i ∈ cell L}, ∑' u : τ → Fin 2 → ℤ,
        H (fun j => Y (χ (.inl j))) (fun j => Y (χ (.inr j)) + period L (u j)) =
      ∫⁻ η, ∫⁻ Q in {Q : κ → Plane | ∀ i, Q i ∈ cell L}, H Q η := by
  have hs : ∀ u : τ → Fin 2 → ℤ, Measurable (Function.uncurry fun (Q : κ → Plane)
      (η : τ → Plane) => H Q fun j => η j + period L (u j)) := fun u =>
    hH.comp (f := fun q : (κ → Plane) × (τ → Plane) => (q.1, fun j => q.2 j + period L (u j)))
      (by fun_prop)
  have hs' : ∀ u : τ → Fin 2 → ℤ, Measurable fun Y : ι → Plane =>
      H (fun j => Y (χ (.inl j))) (fun j => Y (χ (.inr j)) + period L (u j)) := fun u =>
    hH.comp (f := fun Y : ι → Plane => ((fun j => Y (χ (.inl j)),
      fun j => Y (χ (.inr j)) + period L (u j)) : (κ → Plane) × (τ → Plane))) (by fun_prop)
  refine (lintegral_tsum fun u => (hs' u).aemeasurable).trans ?_
  rw [Peierls.lintegral_unfold hL]
  exact tsum_congr fun u => lintegral_cells_split L χ (hs u)

/-! ### Measurability -/

theorem measurable_foldedDensity {κ : Type} [Fintype κ] [DecidableEq κ] {γ : Type*}
    [MeasurableSpace γ] (L ρ : ℝ) {h : γ → κ → Plane → ℝ≥0∞}
    (hh : ∀ j, Measurable fun q : γ × Plane => h q.1 j q.2) :
    Measurable fun q : γ × (κ → Plane) => foldedDensity L ρ (h q.1) q.2 := by
  unfold foldedDensity
  refine Finset.measurable_fun_sum _ fun σ _ => Measurable.tsum fun u => ?_
  exact (measurable_exclusionDensity L ρ hh).comp
    (f := fun q : γ × (κ → Plane) => (q.1, fun i => q.2 (σ i) + period L (u i))) (by fun_prop)

theorem measurable_foldedDensity_at {κ : Type} [Fintype κ] [DecidableEq κ] (L ρ : ℝ)
    {h : κ → Plane → ℝ≥0∞} (hh : ∀ j, Measurable (h j)) : Measurable (foldedDensity L ρ h) := by
  have h1 : ∀ (σ : Equiv.Perm κ) (u : κ → Fin 2 → ℤ), Measurable fun Y : κ → Plane =>
      exclusionDensity L ρ h fun i => Y (σ i) + period L (u i) := fun σ u =>
    (measurable_exclusionDensity_at L ρ hh).comp
      (f := fun (Y : κ → Plane) i => Y (σ i) + period L (u i)) (by fun_prop)
  unfold foldedDensity
  exact Finset.measurable_fun_sum _ fun σ _ => Measurable.tsum fun u => h1 σ u

theorem measurable_pairAt {τ : Type} {γ : Type*} [MeasurableSpace γ] {m : ℕ} (L ρ : ℝ)
    {W : (τ → Plane) → ℝ≥0∞} {h : (τ → Plane) → Fin (m + 1) → Plane → ℝ≥0∞} (hW : Measurable W)
    (hh : ∀ j, Measurable fun q : (τ → Plane) × Plane => h q.1 j q.2) {x x' : γ → Plane}
    {Q : γ → Fin m → Plane} {η : γ → τ → Plane} (hx : Measurable x) (hx' : Measurable x')
    (hQ : Measurable Q) (hη : Measurable η) :
    Measurable fun c => pairAt L ρ W h (x c) (x' c) (Q c) (η c) := by
  unfold pairAt
  have hF := measurable_foldedDensity L ρ hh
  exact (hW.comp hη).mul (((hF.comp (hη.prodMk (Unfold.measurable_cons hx hQ))).mul
    (hF.comp (hη.prodMk (Unfold.measurable_cons hx' hQ)))).pow_const _)

/-! ### The integral over the spectators -/

theorem card_places {m n : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (e : Fin (m + 1) ⊕ τ ≃ Fin (n + 1)) : Fintype.card (Fin m ⊕ τ ≃ Fin n) = n ! := by
  have h1 := Fintype.card_congr e
  have h2 : Fintype.card (Fin m ⊕ τ) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 ⊢
    omega
  rw [Fintype.card_equiv (Fintype.equivOfCardEq h2), h2, Fintype.card_fin]

/-- All places of the spectators give the same integral. -/
theorem lintegral_sum_places {m n : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] {L : ℝ} (hL : 0 < L)
    (e : Fin (m + 1) ⊕ τ ≃ Fin (n + 1)) {H : (Fin m → Plane) → (τ → Plane) → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L}, ∑ χ : Fin m ⊕ τ ≃ Fin n,
        ∑' u : τ → Fin 2 → ℤ, H (fun j => Y (χ (.inl j)))
          (fun j => Y (χ (.inr j)) + period L (u j)) =
      (n ! : ℝ≥0∞) * ∫⁻ η, ∫⁻ Q in {Q : Fin m → Plane | ∀ i, Q i ∈ cell L}, H Q η := by
  have hm : ∀ χ : Fin m ⊕ τ ≃ Fin n, Measurable fun Y : Fin n → Plane =>
      ∑' u : τ → Fin 2 → ℤ, H (fun j => Y (χ (.inl j)))
        (fun j => Y (χ (.inr j)) + period L (u j)) := fun χ =>
    Measurable.tsum fun u => hH.comp (f := fun Y : Fin n → Plane =>
      ((fun j => Y (χ (.inl j)), fun j => Y (χ (.inr j)) + period L (u j)) :
        (Fin m → Plane) × (τ → Plane))) (by fun_prop)
  rw [lintegral_finsetSum _ fun χ _ => hm χ,
    Finset.sum_congr rfl fun χ _ => lintegral_cells_unfold hL χ hH, Finset.sum_const,
    Finset.card_univ, card_places e, nsmul_eq_mul]

/-- The integral of the overlap, sorted by the places of the spectators. -/
theorem lintegral_pairAt_le {m n : ℕ} {τ : Type} [Fintype τ] {L : ℝ} (hL : 0 < L) (ρ : ℝ)
    (e : Fin (m + 1) ⊕ τ ≃ Fin (n + 1)) {D : (Fin (n + 1) → Plane) → ℝ≥0∞}
    {W : (τ → Plane) → ℝ≥0∞} {h : (τ → Plane) → Fin (m + 1) → Plane → ℝ≥0∞}
    (hD : ∀ x η, D (glue e x η) = W η * exclusionDensity L ρ (h η) x) (hW : Measurable W)
    (hh : ∀ j, Measurable fun q : (τ → Plane) × Plane => h q.1 j q.2) (x x' : Plane) :
    (n ! : ℝ≥0∞) * ∫⁻ η, ∫⁻ Q in {Q : Fin m → Plane | ∀ i, Q i ∈ cell L},
        pairAt L ρ W h x x' Q η ≤
      (m ! : ℝ≥0∞) * ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
        (unlabelled L D (Fin.cons x Y : Fin (n + 1) → Plane) *
          unlabelled L D (Fin.cons x' Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ) := by
  classical
  have hH : Measurable (Function.uncurry fun (Q : Fin m → Plane) (η : τ → Plane) =>
      pairAt L ρ W h x x' Q η) :=
    measurable_pairAt L ρ hW hh measurable_const measurable_const measurable_fst measurable_snd
  rw [← lintegral_sum_places hL e hH, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun Y => sum_pairAt_le L ρ e hD x x' Y

/-! ### The overlap -/

/-- The bound at given spectators with the weight `w`. -/
theorem overlap_at {m : ℕ} {Φ : Plane → (Fin m → Plane) → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) (w I : ℝ≥0∞) {c c' : ℝ} (hc : c ≤ c') (B : Set Plane)
    (C : Set (Fin m → Plane))
    (h : ENNReal.ofReal (c' / 32) * (m ! * I) ≤ ∫⁻ x in B, ∫⁻ Q in C, Φ x Q) :
    ENNReal.ofReal (1 / 32) * ((m ! : ℝ≥0∞) * (w * (ENNReal.ofReal c * I))) ≤
      ∫⁻ x in B, ∫⁻ Q in C, w * Φ x Q := by
  have hx : ∀ x, Measurable (Φ x) := fun x => hΦ.comp (measurable_const.prodMk measurable_id)
  calc ENNReal.ofReal (1 / 32) * ((m ! : ℝ≥0∞) * (w * (ENNReal.ofReal c * I)))
      = w * (ENNReal.ofReal (1 / 32) * ENNReal.ofReal c * (m ! * I)) := by ring
    _ ≤ w * (ENNReal.ofReal (c' / 32) * (m ! * I)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        gcongr
        linarith
    _ ≤ w * ∫⁻ x in B, ∫⁻ Q in C, Φ x Q := by gcongr
    _ = ∫⁻ x in B, ∫⁻ Q in C, w * Φ x Q := by
        have h1 : Measurable fun x => ∫⁻ Q in C, Φ x Q :=
          Measurable.lintegral_prod_right' (f := Function.uncurry Φ) hΦ
        rw [← lintegral_const_mul _ h1]
        exact lintegral_congr fun x => (lintegral_const_mul _ (hx x)).symm

/-- The integrals over the spectators and over the first position. -/
theorem overlap_combine {m n : ℕ} {τ : Type} [Fintype τ] {A : (τ → Plane) → ℝ≥0∞}
    {R : Plane → (τ → Plane) → ℝ≥0∞} (hR : Measurable (Function.uncurry R)) {U : Plane → ℝ≥0∞}
    (B : Set Plane)
    (h2 : ∀ η, ENNReal.ofReal (1 / 32) * ((m ! : ℝ≥0∞) * A η) ≤ ∫⁻ x in B, R x η)
    (h3 : ∀ x, (n ! : ℝ≥0∞) * ∫⁻ η, R x η ≤ (m ! : ℝ≥0∞) * U x) :
    ENNReal.ofReal (1 / 32) * ((n ! : ℝ≥0∞) * ∫⁻ η, A η) ≤ ∫⁻ x in B, U x := by
  have hfac : (m ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  refine (ENNReal.mul_le_mul_iff_right hfac (ENNReal.natCast_ne_top _)).1 ?_
  calc (m ! : ℝ≥0∞) * (ENNReal.ofReal (1 / 32) * ((n ! : ℝ≥0∞) * ∫⁻ η, A η))
      = (n ! : ℝ≥0∞) * ∫⁻ η, ENNReal.ofReal (1 / 32) * ((m ! : ℝ≥0∞) * A η) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
        ring
    _ ≤ (n ! : ℝ≥0∞) * ∫⁻ η, ∫⁻ x in B, R x η :=
        mul_le_mul_right (lintegral_mono h2) _
    _ = ∫⁻ x in B, (n ! : ℝ≥0∞) * ∫⁻ η, R x η := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
          lintegral_lintegral_swap hR.aemeasurable]
    _ ≤ ∫⁻ x in B, (m ! : ℝ≥0∞) * U x := lintegral_mono h3
    _ = _ := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)

/-- The mean value of a function of the flags, sorted by the spectators. -/
theorem IsSplit.sum_mass_eq {n N K M₁ : ℕ} [NeZero N] {κ τ : Type} [Fintype κ] [Fintype τ]
    {P : Piece (Fin n) N} {s r₀ ν lam : ℝ} {a : Fin n → Fin 2 → ℤ}
    {e : κ ⊕ τ ≃ Fin n} (hsp : IsSplit P e) (hP : IsPiece K M₁ s r₀ ν lam a P) (L ρ : ℝ)
    (c : Finset (Vertex N) → ℝ≥0∞) :
    ∑ F, P.mass L ρ F * c F = ∫⁻ η, specWeight P e η *
      (c (specFlag P e η) * ∫⁻ x, exclusionDensity L ρ (specLaw P e η) x) := by
  have hE : ∀ η, Measurable (exclusionDensity L ρ (specLaw P e η)) := fun η =>
    measurable_exclusionDensity_at L ρ (measurable_specLaw_at hP e η)
  have hm : Measurable fun y => P.density L ρ y * c (P.flag y) :=
    (measurable_density hP L ρ).mul (measurable_flag_comp hP c)
  rw [sum_mass_mul hP L ρ c, lintegral_glue e hm]
  refine lintegral_congr fun η => ?_
  simp only [hsp.density_glue hP, (hsp.outside hP _ η).2.2]
  rw [lintegral_mul_const _ ((hE η).const_mul _), lintegral_const_mul _ (hE η), mul_assoc,
    mul_comm (∫⁻ x, _)]

/-- The overlap of a piece with free points. -/
theorem IsSplit.overlap {m n N K M₁ : ℕ} [NeZero N] {τ : Type} [Fintype τ]
    {P : Piece (Fin (n + 1)) N} {s r₀ ν lam : ℝ} {a : Fin (n + 1) → Fin 2 → ℤ}
    {e : Fin (m + 1) ⊕ τ ≃ Fin (n + 1)} (hsp : IsSplit P e)
    (hP : IsPiece K M₁ s r₀ ν lam a P) {L : ℝ} (hL : 0 < L) (ρ p : ℝ) {f : Mask N → ℝ}
    (h0 : ∀ k, 0 ≤ f k) (B : Set Plane) (z : Plane)
    (hA : ∀ η, specWeight P e η ≠ 0 → ∃ μ : Measure (Mask N), IsFlagLaw p (specFlag P e η) μ ∧
      ENNReal.ofReal ((∫ k, f k ∂μ) / 32) *
          (m ! * ∫⁻ y, exclusionDensity L ρ (specLaw P e η) y) ≤
        ∫⁻ x in B, ∫⁻ Q in {Q : Fin m → Plane | ∀ i, Q i ∈ cell L},
          (foldedDensity L ρ (specLaw P e η) (Fin.cons x Q : Fin (m + 1) → Plane) *
            foldedDensity L ρ (specLaw P e η) (Fin.cons (x + z) Q : Fin (m + 1) → Plane)) ^
              (1 / 2 : ℝ)) :
    ENNReal.ofReal (1 / 32) *
        (n ! * ∑ F, P.mass L ρ F * ENNReal.ofReal (worstMean p F f)) ≤
      ∫⁻ x in B, ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
        (unlabelled L (P.density L ρ) (Fin.cons x Y : Fin (n + 1) → Plane) *
          unlabelled L (P.density L ρ) (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^
            (1 / 2 : ℝ) := by
  have hW := measurable_specWeight hP e
  have hh := measurable_specLaw hP e
  rw [hsp.sum_mass_eq hP L ρ fun F => ENNReal.ofReal (worstMean p F f)]
  have hjoint : Measurable (Function.uncurry fun (x : Plane) (η : τ → Plane) =>
      ∫⁻ Q in {Q : Fin m → Plane | ∀ i, Q i ∈ cell L},
        pairAt L ρ (specWeight P e) (specLaw P e) x (x + z) Q η) :=
    Measurable.lintegral_prod_right' (f := fun q : (Plane × (τ → Plane)) × (Fin m → Plane) =>
      pairAt L ρ (specWeight P e) (specLaw P e) q.1.1 (q.1.1 + z) q.2 q.1.2)
      (measurable_pairAt L ρ hW hh (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  refine overlap_combine (m := m) hjoint B (fun η => ?_) fun x => lintegral_pairAt_le hL ρ e
    (fun y η => hsp.density_glue hP L ρ y η) hW hh x (x + z)
  by_cases hη : specWeight P e η = 0
  · simp only [hη, zero_mul, mul_zero, zero_le]
  obtain ⟨μ, hμ, hov⟩ := hA η hη
  have hF : Measurable (foldedDensity L ρ (specLaw P e η)) :=
    measurable_foldedDensity_at L ρ (measurable_specLaw_at hP e η)
  have hm2 : Measurable (Function.uncurry fun (x : Plane) (Q : Fin m → Plane) =>
      (foldedDensity L ρ (specLaw P e η) (Fin.cons x Q : Fin (m + 1) → Plane) *
        foldedDensity L ρ (specLaw P e η) (Fin.cons (x + z) Q : Fin (m + 1) → Plane)) ^
          (1 / 2 : ℝ)) :=
    ((hF.comp (Unfold.measurable_cons measurable_fst measurable_snd)).mul
      (hF.comp (Unfold.measurable_cons (measurable_fst.add_const z) measurable_snd))).pow_const _
  exact overlap_at hm2 (specWeight P e η) _ (worstMean_le h0 hμ) B _ hov

end BoseGas2D.Gas.PieceBounds
