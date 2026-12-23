-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoicePiece
public import BoseGas2D.Gas.ChoiceWind

/-!
# The overlap of the densities without names after moving one point
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Choice

open Planar

/-- The integral over one more point. -/
theorem lintegral_exclusionDensity_le_succAbove {n : ℕ} (L r₀ : ℝ) {h : Fin (n + 1) → Plane → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) (i₀ : Fin (n + 1)) (h1 : ∫⁻ x, h i₀ x ≤ 1) :
    ∫⁻ y, exclusionDensity L r₀ h y ≤
      ∫⁻ y, exclusionDensity L r₀ (fun l => h (i₀.succAbove l)) y := by
  have hm := measurable_exclusionDensity L r₀ hh
  have hB := measurable_exclusionDensity L r₀ fun l => hh (i₀.succAbove l)
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Plane) i₀).symm
  rw [← e.lintegral_comp hm]
  calc _ = ∫⁻ q : Plane × (Fin n → Plane), exclusionDensity L r₀ h (i₀.insertNth q.1 q.2) := rfl
    _ ≤ ∫⁻ q : Plane × (Fin n → Plane),
          h i₀ q.1 * exclusionDensity L r₀ (fun l => h (i₀.succAbove l)) q.2 := by
        refine lintegral_mono fun q => ?_
        rw [exclusionDensity_insertNth]
        exact mul_le_mul_left (mul_le_of_le_one_right' (clear_le_one L r₀ _ _)) _
    _ = (∫⁻ x, h i₀ x) * ∫⁻ y, exclusionDensity L r₀ (fun l => h (i₀.succAbove l)) y :=
        lintegral_prod_mul (hh i₀).aemeasurable hB.aemeasurable
    _ ≤ _ := mul_le_of_le_one_left' h1

theorem lintegral_exclusionDensity_le_one (L r₀ : ℝ) {n : ℕ} {h : Fin n → Plane → ℝ≥0∞}
    (hh : ∀ i, Measurable (h i)) (h1 : ∀ i, ∫⁻ x, h i x ≤ 1) :
    ∫⁻ y, exclusionDensity L r₀ h y ≤ 1 := by
  induction n with
  | zero =>
    calc ∫⁻ y, exclusionDensity L r₀ h y ≤ ∫⁻ _ : Fin 0 → Plane, 1 := lintegral_mono fun y => by
          rw [exclusionDensity_eq]
          exact mul_le_one' (apart_le_one _ _ _ _) (by simp)
      _ = 1 := by simp [volume_pi]
  | succ n ih =>
    exact (lintegral_exclusionDensity_le_succAbove L r₀ hh 0 (h1 0)).trans
      (ih (fun l => hh _) fun l => h1 _)

theorem IsSparse.succAbove {n N K : ℕ} {s : ℝ} {h : Fin (n + 1) → Plane → ℝ≥0∞} (hK : IsSparse N K s h)
    (i₀ : Fin (n + 1)) : IsSparse N K s fun l => h (i₀.succAbove l) := fun x => by
  refine le_trans ?_ (hK x)
  rw [← Set.ncard_image_of_injective _ (Fin.succAbove_right_injective (p := i₀))]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨l, hl, rfl⟩
  exact hl

theorem sum_lintegral_le {A X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Finset A)
    (F : A → X → ℝ≥0∞) : ∑ d ∈ S, ∫⁻ x, F d x ∂μ ≤ ∫⁻ x, ∑ d ∈ S, F d x ∂μ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert d S hd ih =>
    simp only [Finset.sum_insert hd]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

/-- The region of the overlap. -/
def region (N : ℕ) (s : ℝ) (b b' : Vertex N) (z : Plane) : Set Plane :=
  {x | x ∈ cell (N * s) ∧ boxOf (N * s) N x = vertexBox b ∧ boxOf (N * s) N (x + z) = vertexBox b'}

/-- The integral over the region of the overlap and over the other points. -/
def twice {n : ℕ} (N : ℕ) (s : ℝ) (b b' : Vertex N) (z : Plane)
    (F : Plane → (Fin n → Plane) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in region N s b b' z, ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell (N * s)}, F x Y

theorem twice_mono {n N : ℕ} {s : ℝ} {b b' : Vertex N} {z : Plane}
    {F G : Plane → (Fin n → Plane) → ℝ≥0∞} (h : ∀ x Y, F x Y ≤ G x Y) :
    twice N s b b' z F ≤ twice N s b b' z G :=
  lintegral_mono fun x => lintegral_mono fun Y => h x Y

theorem mul_twice_le {n N : ℕ} {s : ℝ} {b b' : Vertex N} {z : Plane} (w : ℝ≥0∞)
    (F : Plane → (Fin n → Plane) → ℝ≥0∞) :
    w * twice N s b b' z F ≤ twice N s b b' z fun x Y => w * F x Y :=
  (lintegral_const_mul_le _ _).trans (lintegral_mono fun _ => lintegral_const_mul_le _ _)

theorem sum_twice_le {A : Type*} {n N : ℕ} {s : ℝ} {b b' : Vertex N} {z : Plane} (S : Finset A)
    (F : A → Plane → (Fin n → Plane) → ℝ≥0∞) :
    ∑ d ∈ S, twice N s b b' z (F d) ≤ twice N s b b' z fun x Y => ∑ d ∈ S, F d x Y :=
  (sum_lintegral_le _ S _).trans (lintegral_mono fun _ => sum_lintegral_le _ S _)

namespace IsPiece

variable {n N M : ℕ} {m₀ : Mask N} [NeZero N] {K : ℕ}
  {s r₀ τ η : ℝ} {P : Vertex N → Set Plane} {h f : Fin (n + 1) → Plane → ℝ≥0∞}
  {a : Fin (n + 1) → Fin 2 → ℤ} {κ : Kept m₀ M ↪ Fin (n + 1)} (H : IsPiece K s r₀ τ η P h f a κ)

include H

omit [NeZero N] in
theorem lintegral_placed_le_one (q : Kept m₀ M → Fin 2 → ℤ) (k : Kept m₀ M) :
    ∫⁻ x, placed s P κ f q (κ k) x ≤ 1 := by
  rw [placed_apply]
  exact lintegral_block_le_one H.side H.shape.measurable
    (fun v => (H.shape.subset v).trans (core_subset_cell H.range)) _

theorem fold_eq_of_relabel {q q' : Kept m₀ M → Fin 2 → ℤ} (π : Equiv.Perm (Kept m₀ M))
    (hπ : ∀ k, boxClass N (q' k) = boxClass N (q (π k))) :
    fold (N * s) (exclusionDensity (N * s) r₀ (placed s P κ f q')) =
      fold (N * s) (exclusionDensity (N * s) r₀ (placed s P κ f q)) ∧
    ∫⁻ y, exclusionDensity (N * s) r₀ (placed s P κ f q') y =
      ∫⁻ y, exclusionDensity (N * s) r₀ (placed s P κ f q) y := by
  obtain ⟨σ, u, h1, -⟩ := exists_relabel (s := s) (P := P) (κ := κ) (f := f) q q' π hπ
  refine ⟨fold_relabel σ u fun y => h1 _ r₀ rfl y, ?_⟩
  rw [← (measurePreserving_relabel σ fun i => period (N * s) (u i)).lintegral_comp
    (measurable_exclusionDensity _ _ (measurable_placed H.shape.measurable H.measurable q'))]
  exact lintegral_congr (h1 _ r₀ rfl)

/-- The overlap for two choices that differ in the cell of one point. -/
theorem exists_pair_overlap (hη : η ≤ 1 / 16) {b b' : Vertex N} {z : Plane}
    (hz : ENNReal.ofReal (s ^ 2 / 4) ≤ volume (region N s b b' z)) {c c' : Coins N M}
    {j : Kept m₀ M} (hj : cellOf c j = b) (π : Equiv.Perm (Kept m₀ M))
    (hπ : ∀ k, Function.update (cellOf c) j b' (π k) = cellOf c' k) :
    ∃ I : ℝ≥0∞, coinMass s r₀ P f a κ c ≤ I ∧ coinMass s r₀ P f a κ c' ≤ I ∧
      ENNReal.ofReal (1 / 8) * (n ! * I) ≤ twice N s b b' z fun x Y =>
        (fold (N * s) (coinDensity s r₀ P f a κ c) (Fin.cons x Y : Fin (n + 1) → Plane) *
          fold (N * s) (coinDensity s r₀ P f a κ c') (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^
            (1 / 2 : ℝ) := by
  classical
  have hs := H.side
  have hne : (region N s b b' z).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) (ne_of_gt (lt_of_lt_of_le ?_ hz))
    exact ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨q₁, q₂, hq₁, hq₂, hC⟩ := exists_lifts H.four_le hs b b' z (C := region N s b b' z) rfl hne
  set Q := Function.update (place κ a c) j q₁ with hQ
  set Q' := Function.update (place κ a c) j q₂ with hQ'
  have e1 : ∀ k, boxClass N (place κ a c k) = boxClass N (Q k) := fun k => by
    by_cases hk : k = j
    · subst hk; rw [hQ, Function.update_self, H.boxClass_place, hj, hq₁]
    · rw [hQ, Function.update_of_ne hk]
  have e2 : ∀ k, boxClass N (place κ a c' k) = boxClass N (Q' (π k)) := fun k => by
    rw [H.boxClass_place, ← hπ]
    by_cases hk : π k = j
    · rw [hk, hQ', Function.update_self, Function.update_self, hq₂]
    · rw [hQ', Function.update_of_ne hk, Function.update_of_ne hk, H.boxClass_place]
  obtain ⟨f1, m1⟩ := H.fold_eq_of_relabel (1 : Equiv.Perm (Kept m₀ M)) e1
  obtain ⟨f2, m2⟩ := H.fold_eq_of_relabel π e2
  have hmQ := measurable_placed (s := s) (κ := κ) H.shape.measurable H.measurable Q
  have hmQ' := measurable_placed (s := s) (κ := κ) H.shape.measurable H.measurable Q'
  have hQQ : ∀ i, i ≠ κ j → placed s P κ f Q' i = placed s P κ f Q i ∧
      placed s P κ f Q i = placed s P κ f (place κ a c) i := fun i hi => by
    by_cases hr : i ∈ Set.range κ
    · obtain ⟨k, rfl⟩ := hr
      have hk : k ≠ j := fun h => hi (by rw [h])
      simp only [placed_apply, hQ, hQ', Function.update_of_ne hk, and_self]
    · simp only [placed_of_notMem _ hr, and_self]
  have hsame : (fun l => placed s P κ f Q' ((κ j).succAbove l)) =
      fun l => placed s P κ f Q ((κ j).succAbove l) :=
    funext fun l => (hQQ _ (Fin.succAbove_ne _ l)).1
  refine ⟨∫⁻ y, exclusionDensity (N * s) r₀ (fun l => placed s P κ f Q ((κ j).succAbove l)) y,
    ?_, ?_, ?_⟩
  · refine (le_of_eq m1).trans ?_
    exact lintegral_exclusionDensity_le_succAbove _ _ hmQ (κ j) (H.lintegral_placed_le_one Q j)
  · refine (le_of_eq m2).trans ?_
    rw [← hsame]
    exact lintegral_exclusionDensity_le_succAbove _ _ hmQ' (κ j) (H.lintegral_placed_le_one Q' j)
  · have hN : 1 ≤ N := NeZero.one_le
    have hL : 0 < N * s := mul_pos (by exact_mod_cast hN) hs
    unfold coinDensity twice
    rw [f1, f2]
    refine overlap_le hL hmQ hmQ' (fun i hi => (hQQ i hi).1) z fun y hy => ?_
    have hK := H.sparse.succAbove (κ j)
    have g1 : placed s P κ f Q (κ j) = block s P q₁ := by
      rw [placed_apply, hQ, Function.update_self]
    have g2 : placed s P κ f Q' (κ j) = block s P q₂ := by
      rw [placed_apply, hQ', Function.update_self]
    rw [g1, g2]
    refine le_lintegral_two_blocks hN hs H.range H.range_le H.loss H.shape hK H.total hη y
      (fun l => H.support c _ _ ?_) q₁ q₂ z (measurableSet_overlapRegion N s b b' z) hC hz
    rw [← (hQQ _ (Fin.succAbove_ne _ l)).2]
    exact hy l

/-- The density of the piece, without weights. -/
theorem fold_sum_coins (Y : Fin (n + 1) → Plane) :
    fold (N * s) (fun y => ∑ c, coinDensity s r₀ P f a κ c y) Y =
      ∑ c, fold (N * s) (coinDensity s r₀ P f a κ c) Y := fold_sum _ _ _ _

open Classical in
/-- The overlap at one divergence. -/
theorem sector_overlap (hη : η ≤ 1 / 16) {b b' : Vertex N} (hb : b ≠ b') {z : Plane}
    (hz : ENNReal.ofReal (s ^ 2 / 4) ≤ volume (region N s b b' z)) {d d' : Vertex N → ℤ}
    (hd : d' = d + Pi.single b 1 - Pi.single b' 1) :
    ENNReal.ofReal (1 / 8) * (n ! * (sector m₀ (coinMass s r₀ P f a κ) d *
      sector m₀ (coinMass s r₀ P f a κ) d') ^ (1 / 2 : ℝ)) ≤ twice N s b b' z fun x Y =>
        ((∑ c : Coins N M, if divergence (current m₀ c) = d then
            fold (N * s) (coinDensity s r₀ P f a κ c) (Fin.cons x Y : Fin (n + 1) → Plane) else 0) *
          ∑ c : Coins N M, if divergence (current m₀ c) = d' then
            fold (N * s) (coinDensity s r₀ P f a κ c) (Fin.cons (x + z) Y : Fin (n + 1) → Plane)
              else 0) ^ (1 / 2 : ℝ) := by
  have hzero : ∀ d : Vertex N → ℤ, (¬∃ c : Coins N M, divergence (current m₀ c) = d) →
      sector m₀ (coinMass s r₀ P f a κ) d = 0 := fun d h => by
    push Not at h
    exact Finset.sum_eq_zero fun c _ => if_neg (h c)
  by_cases h1 : ∃ c : Coins N M, divergence (current m₀ c) = d
  swap
  · rw [hzero d h1, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, mul_zero]
    exact zero_le
  by_cases h2 : ∃ c : Coins N M, divergence (current m₀ c) = d'
  swap
  · rw [hzero d' h2, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, mul_zero]
    exact zero_le
  obtain ⟨c₀, h1⟩ := h1
  obtain ⟨c₁, h2⟩ := h2
  obtain ⟨j, hj, π, hπ⟩ := exists_perm_of_divergence_add (m := m₀) (c := c₀) (c' := c₁) hb
    (by rw [h1, h2, hd])
  obtain ⟨I, hI1, hI2, hI⟩ := H.exists_pair_overlap hη hz hj π hπ
  have key : ∀ (d : Vertex N → ℤ) (c₀ : Coins N M), divergence (current m₀ c₀) = d →
      (∀ A : Coins N M → ℝ≥0∞, (∀ c, divergence (current m₀ c) = d → A c = A c₀) →
        ∑ c, (if divergence (current m₀ c) = d then A c else 0) =
          (Finset.univ.filter fun c : Coins N M => divergence (current m₀ c) = d).card * A c₀) := by
    intro d c₀ _ A hA
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun c hc => hA c (Finset.mem_filter.1 hc).2,
      Finset.sum_const, nsmul_eq_mul]
  have hfold : ∀ (d : Vertex N → ℤ) (c₀ : Coins N M), divergence (current m₀ c₀) = d → ∀ c,
      divergence (current m₀ c) = d → fold (N * s) (coinDensity s r₀ P f a κ c) =
        fold (N * s) (coinDensity s r₀ P f a κ c₀) := fun d c₀ h0 c hc => by
    obtain ⟨σ, u, h3, -⟩ := H.exists_relabel_coins (hc.trans h0.symm)
    exact fold_relabel σ u h3
  have hmass : ∀ (d : Vertex N → ℤ) (c₀ : Coins N M), divergence (current m₀ c₀) = d → ∀ c,
      divergence (current m₀ c) = d → coinMass s r₀ P f a κ c = coinMass s r₀ P f a κ c₀ :=
    fun d c₀ h0 c hc => H.coinMass_congr (hc.trans h0.symm)
  set n₁ : ℝ≥0∞ :=
    ((Finset.univ.filter fun c : Coins N M => divergence (current m₀ c) = d).card : ℝ≥0∞)
  set n₂ : ℝ≥0∞ :=
    ((Finset.univ.filter fun c : Coins N M => divergence (current m₀ c) = d').card : ℝ≥0∞)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have g1 : (sector m₀ (coinMass s r₀ P f a κ) d *
      sector m₀ (coinMass s r₀ P f a κ) d') ^ (1 / 2 : ℝ) ≤ (n₁ * n₂) ^ (1 / 2 : ℝ) * I := by
    rw [sector, sector, key d c₀ h1 _ (hmass d c₀ h1), key d' c₁ h2 _ (hmass d' c₁ h2),
      mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hhalf]
    gcongr
    rw [← sqrt_mul_self I]
    gcongr
  calc _ ≤ ENNReal.ofReal (1 / 8) * (n ! * ((n₁ * n₂) ^ (1 / 2 : ℝ) * I)) := by gcongr
    _ = (n₁ * n₂) ^ (1 / 2 : ℝ) * (ENNReal.ofReal (1 / 8) * (n ! * I)) := by ring
    _ ≤ _ := mul_le_mul_right hI _
    _ ≤ _ := mul_twice_le _ _
    _ ≤ _ := twice_mono fun x Y => by
        rw [key d c₀ h1 (fun c => fold (N * s) (coinDensity s r₀ P f a κ c)
            (Fin.cons x Y : Fin (n + 1) → Plane)) fun c hc => by rw [hfold d c₀ h1 c hc],
          key d' c₁ h2 (fun c => fold (N * s) (coinDensity s r₀ P f a κ c)
            (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) fun c hc => by rw [hfold d' c₁ h2 c hc],
          mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg (n₁ * n₂) _ hhalf]

/-- The mean weight of the mask with the exceptional cells `X`. -/
def _root_.BoseGas2D.Gas.Choice.maskWeight (s r₀ η : ℝ) (P : Vertex N → Set Plane)
    (f : Fin (n + 1) → Plane → ℝ≥0∞) (a : Fin (n + 1) → Fin 2 → ℤ) (κ : Kept m₀ M ↪ Fin (n + 1))
    (X : Finset (Vertex N)) : ℝ≥0∞ :=
  ∑ c, exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X

/-- **The overlap on a piece**, for different cells. -/
theorem sum_affinity_le (hη : η ≤ 1 / 16) {b b' : Vertex N} (hb : b ≠ b') {z : Plane}
    (hz : ENNReal.ofReal (s ^ 2 / 4) ≤ volume (region N s b b' z)) :
    ENNReal.ofReal (1 / 8) * (n ! * ∑ X, (∑ c, exceptional s r₀ P κ f
      (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X) *
        ENNReal.ofReal (currentAffinity M (maskOf m₀ X) b b')) ≤ twice N s b b' z fun x Y =>
        (fold (N * s) (fun y => ∑ c, coinDensity s r₀ P f a κ c y)
            (Fin.cons x Y : Fin (n + 1) → Plane) *
          fold (N * s) (fun y => ∑ c, coinDensity s r₀ P f a κ c y)
            (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ) := by
  classical
  set δ : Vertex N → ℤ := Pi.single b 1 - Pi.single b' 1 with hδ
  set Im := Finset.univ.image fun l : Coins N M => divergence (current m₀ l) with hIm
  set u : Finset (Vertex N) → Coins N M → ℝ≥0∞ := fun X c =>
    exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X with hu
  have hsec : ∀ d, ∑ X, sector m₀ (u X) d = sector m₀ (coinMass s r₀ P f a κ) d := fun d => by
    unfold sector
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs
    · exact H.sum_exceptional c
    · simp
  have h1 : ∑ X, (∑ c, u X c) * ENNReal.ofReal (currentAffinity M (maskOf m₀ X) b b') ≤
      ∑ d ∈ Im, (sector m₀ (coinMass s r₀ P f a κ) d *
        sector m₀ (coinMass s r₀ P f a κ) (d + Pi.single b 1 - Pi.single b' 1)) ^ (1 / 2 : ℝ) := by
    refine (Finset.sum_le_sum fun X _ => (H.isLocal_exceptional X).affinity_le
      (fun e he => maskOf_eq_true.2 (.inl he)) b b').trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← hsec, ← hsec]
    exact sum_sqrt_mul_le _ _ _
  calc _ ≤ ENNReal.ofReal (1 / 8) * (n ! * ∑ d ∈ Im, (sector m₀ (coinMass s r₀ P f a κ) d *
        sector m₀ (coinMass s r₀ P f a κ) (d + Pi.single b 1 - Pi.single b' 1)) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = ∑ d ∈ Im, ENNReal.ofReal (1 / 8) * (n ! * (sector m₀ (coinMass s r₀ P f a κ) d *
        sector m₀ (coinMass s r₀ P f a κ) (d + Pi.single b 1 - Pi.single b' 1)) ^ (1 / 2 : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun d _ => H.sector_overlap hη hb hz rfl
    _ ≤ _ := sum_twice_le _ _
    _ ≤ _ := twice_mono fun x Y => by
        refine (sum_sqrt_mul_le _ _ _).trans ?_
        rw [fold_sum, fold_sum]
        have k1 : ∀ (g : (Vertex N → ℤ) → Vertex N → ℤ), Function.Injective g →
            ∀ F : Coins N M → ℝ≥0∞, ∑ d ∈ Im, ∑ c : Coins N M,
              (if divergence (current m₀ c) = g d then F c else 0) ≤ ∑ c, F c := fun g hg F => by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases hc : ∃ d ∈ Im, divergence (current m₀ c) = g d
          · obtain ⟨d, hd, hdc⟩ := hc
            rw [Finset.sum_eq_single_of_mem d hd fun d' _ hne => if_neg fun h =>
              hne (hg (h.symm.trans hdc)), if_pos hdc]
          · push Not at hc
            rw [Finset.sum_eq_zero fun d hd => if_neg (hc d hd)]
            exact zero_le
        gcongr
        · exact k1 id Function.injective_id _
        · refine k1 (fun d => d + Pi.single b 1 - Pi.single b' 1) (fun d d' h => ?_) _
          simpa using h

/-- **The overlap on a piece**, for a translation inside of a cell. -/
theorem sum_mask_le (hη : η ≤ 1 / 16) {b : Vertex N} {z : Plane}
    (hz : ENNReal.ofReal (s ^ 2 / 4) ≤ volume (region N s b b z)) :
    ENNReal.ofReal (1 / 16) * (n ! * ∑ X, (∑ c, exceptional s r₀ P κ f
      (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X) *
        (if maskOf m₀ X (b, .east) = false then 1 else 0)) ≤ twice N s b b z fun x Y =>
        (fold (N * s) (fun y => ∑ c, coinDensity s r₀ P f a κ c y)
            (Fin.cons x Y : Fin (n + 1) → Plane) *
          fold (N * s) (fun y => ∑ c, coinDensity s r₀ P f a κ c y)
            (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ) := by
  classical
  set A := Finset.univ.filter fun c : Coins N M => ∃ j : Kept m₀ M, cellOf c j = b with hA
  set u : Finset (Vertex N) → Coins N M → ℝ≥0∞ := fun X c =>
    exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X with hu
  have h1 : ∑ X, (∑ c, u X c) * (if maskOf m₀ X (b, .east) = false then 1 else 0) ≤
      2 * ∑ c ∈ A, coinMass s r₀ P f a κ c := by
    have : ∑ c ∈ A, coinMass s r₀ P f a κ c = ∑ X, ∑ c ∈ A, u X c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => (H.sum_exceptional c).symm
    rw [this, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    split_ifs with hX
    · rw [mul_one]
      refine ((H.isLocal_exceptional X).sum_le_two_mul H.one_le hX).trans ?_
      gcongr
      intro c hc
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hc).2
      have hm : m₀ (b, .east) = false := by
        by_contra hm
        rw [maskOf_eq_true.2 (.inl (by simpa using hm))] at hX
        exact absurd hX (by simp)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ c, ⟨((b, .east), j), hm⟩, ?_⟩
      simp [cellOf, endOf, hj]
    · simp
  have h2 : ENNReal.ofReal (1 / 16) * 2 = ENNReal.ofReal (1 / 8) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc _ ≤ ENNReal.ofReal (1 / 16) * (n ! * (2 * ∑ c ∈ A, coinMass s r₀ P f a κ c)) := by gcongr
    _ = ∑ c ∈ A, ENNReal.ofReal (1 / 8) * (n ! * coinMass s r₀ P f a κ c) := by
        rw [← h2, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ ∑ c ∈ A, twice N s b b z fun x Y =>
          (fold (N * s) (coinDensity s r₀ P f a κ c) (Fin.cons x Y : Fin (n + 1) → Plane) *
            fold (N * s) (coinDensity s r₀ P f a κ c) (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^
              (1 / 2 : ℝ) := by
        refine Finset.sum_le_sum fun c hc => ?_
        obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hc).2
        obtain ⟨I, hI, -, hle⟩ := H.exists_pair_overlap hη hz (c' := c) hj 1 fun k => by
          rw [Equiv.Perm.one_apply, ← hj, Function.update_eq_self]
        refine le_trans ?_ hle
        gcongr
    _ ≤ _ := sum_twice_le _ _
    _ ≤ _ := twice_mono fun x Y => by
        refine (sum_sqrt_mul_le _ _ _).trans ?_
        rw [fold_sum, fold_sum]
        gcongr <;> exact Finset.subset_univ _

end IsPiece

end BoseGas2D.Gas.Choice
