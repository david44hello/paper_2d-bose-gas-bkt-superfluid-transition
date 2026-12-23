-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
import BoseGas2D.Gas.Survive
import BoseGas2D.Gas.Piece
import BoseGas2D.Gas.CutAbstract

/-!
# Extraction of independent choices at given anchors
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

open Planar (Edge Dir Mask Vertex condVariance currentAffinity)

namespace Extraction

/-! ### The parts of a piece at given flags -/

section Mass

variable {ι : Type} [Fintype ι] {N : ℕ}

/-- The mass at given flags as an integral over all points. -/
lemma mass_eq (P : Piece ι N) (L r₀ : ℝ) {F : Finset (Vertex N)}
    (hF : MeasurableSet {y | P.flag y = F}) :
    P.mass L r₀ F = ∫⁻ y, {y | P.flag y = F}.indicator (P.density L r₀) y :=
  (lintegral_indicator hF _).symm

/-- The flags divide the density into parts. -/
lemma sum_mass [NeZero N] (P : Piece ι N) (L r₀ : ℝ) (hd : Measurable (P.density L r₀))
    (hF : ∀ F, MeasurableSet {y | P.flag y = F}) :
    ∑ F, P.mass L r₀ F = ∫⁻ y, P.density L r₀ y := by
  classical
  simp only [mass_eq P L r₀ (hF _)]
  rw [← lintegral_finsetSum _ fun F _ => hd.indicator (hF F)]
  refine lintegral_congr fun y => ?_
  simp only [Set.indicator_apply, mem_ofPred_eq]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- The mass is measurable in the parameters of a piece. -/
lemma measurable_mass {X : Type*} [MeasurableSpace X] (Q : X → Piece ι N) (L r₀ : ℝ)
    (hd : Measurable fun x : X × (ι → Plane) => (Q x.1).density L r₀ x.2)
    (hF : ∀ F, MeasurableSet {x : X × (ι → Plane) | (Q x.1).flag x.2 = F}) (F : Finset (Vertex N)) :
    Measurable fun x => (Q x).mass L r₀ F := by
  have h : ∀ x, (Q x).mass L r₀ F = ∫⁻ y, {x : X × (ι → Plane) | (Q x.1).flag x.2 = F}.indicator
      (fun x => (Q x.1).density L r₀ x.2) (x, y) := fun x => by
    rw [mass_eq (Q x) L r₀ ((hF F).preimage measurable_prodMk_left)]
    rfl
  simp only [h]
  exact (hd.indicator (hF F)).lintegral_prod_right'

end Mass

/-! ### The Cauchy-Schwarz inequality for mixtures -/

/-- The Cauchy-Schwarz inequality for the integral of a square root. -/
lemma lintegral_sqrt_mul_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ θ, (f θ * g θ) ^ (1 / 2 : ℝ) ∂μ ≤ ((∫⁻ θ, f θ ∂μ) * ∫⁻ θ, g θ ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf.pow_const (1 / 2 : ℝ)).aemeasurable (hg.pow_const (1 / 2 : ℝ)).aemeasurable
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply, h2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  exact h

variable {κ : Type} [Fintype κ] {Θ : κ → Type} [∀ t, MeasurableSpace (Θ t)]

/-- The same inequality for a finite sum of integrals. -/
lemma sum_lintegral_sqrt_mul_le (μ : ∀ t, Measure (Θ t)) {f g : ∀ t, Θ t → ℝ≥0∞}
    (hf : ∀ t, Measurable (f t)) (hg : ∀ t, Measurable (g t)) :
    ∑ t, ∫⁻ θ, (f t θ * g t θ) ^ (1 / 2 : ℝ) ∂μ t ≤
      ((∑ t, ∫⁻ θ, f t θ ∂μ t) * ∑ t, ∫⁻ θ, g t θ ∂μ t) ^ (1 / 2 : ℝ) := by
  refine (Finset.sum_le_sum fun t _ => lintegral_sqrt_mul_le (μ t) (hf t) (hg t)).trans ?_
  have h := Cut.tsum_sqrt_mul_le (fun t => ∫⁻ θ, f t θ ∂μ t) fun t => ∫⁻ θ, g t θ ∂μ t
  simpa only [tsum_fintype] using h

/-! ### Densities without labels -/

lemma measurable_unlabelled {X : Type*} [MeasurableSpace X] (L : ℝ) {n : ℕ}
    {D : X → (Fin n → Plane) → ℝ≥0∞} (hD : Measurable (Function.uncurry D)) :
    Measurable fun x : X × (Fin n → Plane) => unlabelled L (D x.1) x.2 := by
  unfold unlabelled
  refine Finset.measurable_sum _ fun σ _ => Measurable.tsum fun u => ?_
  have h : Measurable fun x : X × (Fin n → Plane) => fun i => x.2 (σ i) + period L (u i) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply (σ i)).comp measurable_snd).add_const _
  exact hD.comp (measurable_fst.prodMk h)

/-- The density without labels of a mixture. -/
lemma unlabelled_mix (μ : ∀ t, Measure (Θ t)) (L : ℝ) {n : ℕ}
    {D : ∀ t, Θ t → (Fin n → Plane) → ℝ≥0∞} (hD : ∀ t, Measurable (Function.uncurry (D t)))
    (Y : Fin n → Plane) :
    unlabelled L (fun y => ∑ t, ∫⁻ θ, D t θ y ∂μ t) Y =
      ∑ t, ∫⁻ θ, unlabelled L (D t θ) Y ∂μ t := by
  have hm : ∀ t (y : Fin n → Plane), Measurable fun θ => D t θ y := fun t y =>
    (hD t).comp measurable_prodMk_right
  unfold unlabelled
  simp_rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lintegral_finsetSum _ fun σ _ => Measurable.tsum fun u => hm t _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [lintegral_tsum fun u => (hm t _).aemeasurable]

/-- The overlap of a mixture is at least the mixture of the overlaps. -/
lemma mix_overlap_le (μ : ∀ t, Measure (Θ t)) (L : ℝ) {n : ℕ}
    {D : ∀ t, Θ t → (Fin n → Plane) → ℝ≥0∞} (hD : ∀ t, Measurable (Function.uncurry (D t)))
    (Y Y' : Fin n → Plane) :
    ∑ t, ∫⁻ θ, (unlabelled L (D t θ) Y * unlabelled L (D t θ) Y') ^ (1 / 2 : ℝ) ∂μ t ≤
      (unlabelled L (fun y => ∑ t, ∫⁻ θ, D t θ y ∂μ t) Y *
        unlabelled L (fun y => ∑ t, ∫⁻ θ, D t θ y ∂μ t) Y') ^ (1 / 2 : ℝ) := by
  rw [unlabelled_mix μ L hD, unlabelled_mix μ L hD]
  exact sum_lintegral_sqrt_mul_le μ
    (fun t => (measurable_unlabelled L (hD t)).comp measurable_prodMk_right)
    fun t => (measurable_unlabelled L (hD t)).comp measurable_prodMk_right

/-! ### Sums over the flags -/

/-- The mean of a function of the flags in a mixture. -/
lemma sum_mix_mul {F : Type*} [Fintype F] (μ : ∀ t, Measure (Θ t)) {a : ∀ t, Θ t → F → ℝ≥0∞}
    (ha : ∀ t i, Measurable fun θ => a t θ i) (c : F → ℝ≥0∞) :
    ∑ i, (∑ t, ∫⁻ θ, a t θ i ∂μ t) * c i = ∑ t, ∫⁻ θ, ∑ i, a t θ i * c i ∂μ t := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lintegral_finsetSum _ fun i _ => (ha t i).mul_const _]
  exact Finset.sum_congr rfl fun i _ => (lintegral_mul_const _ (ha t i)).symm

/-- Tonelli for a mixture. -/
lemma lintegral_mix {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    (μ : ∀ t, Measure (Θ t)) [∀ t, SFinite (μ t)] {f : ∀ t, Θ t → E → ℝ≥0∞}
    (hf : ∀ t, Measurable (Function.uncurry (f t))) :
    ∫⁻ y, ∑ t, ∫⁻ θ, f t θ y ∂μ t ∂ν = ∑ t, ∫⁻ θ, ∫⁻ y, f t θ y ∂ν ∂μ t := by
  have h : ∀ t, Measurable fun y => ∫⁻ θ, f t θ y ∂μ t := fun t => (hf t).lintegral_prod_left'
  rw [lintegral_finsetSum _ fun t _ => h t]
  exact Finset.sum_congr rfl fun t _ => (lintegral_lintegral_swap (hf t).aemeasurable).symm
/-! ### Mixtures of pieces -/

section Mixture

variable {N n : ℕ} (μ : ∀ t, Measure (Θ t)) {L r₀ : ℝ}

/-- The weights of the flags add up to the integral of the density. -/
lemma sum_mix_mass [NeZero N] [∀ t, SFinite (μ t)] {Q : ∀ t, Θ t → Piece (Fin n) N}
    (hD : ∀ t, Measurable (Function.uncurry fun θ y => (Q t θ).density L r₀ y))
    (hm : ∀ t F, Measurable fun θ => (Q t θ).mass L r₀ F)
    (hF : ∀ t θ F, MeasurableSet {y | (Q t θ).flag y = F}) :
    ∑ F, ∑ t, ∫⁻ θ, (Q t θ).mass L r₀ F ∂μ t =
      ∫⁻ y, ∑ t, ∫⁻ θ, (Q t θ).density L r₀ y ∂μ t := by
  rw [lintegral_mix volume μ hD, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← lintegral_finsetSum _ fun F _ => hm t F]
  exact lintegral_congr fun θ =>
    sum_mass _ _ _ ((hD t).comp measurable_prodMk_left) (hF t θ)

/-- A lower bound for the mean of a function `G` of the positions passes to mixtures. -/
lemma mix_mean_le [NeZero N] [∀ t, SFinite (μ t)] {Q : ∀ t, Θ t → Piece (Fin n) N}
    (hD : ∀ t, Measurable (Function.uncurry fun θ y => (Q t θ).density L r₀ y))
    (hm : ∀ t F, Measurable fun θ => (Q t θ).mass L r₀ F)
    (c : Finset (Vertex N) → ℝ≥0∞) {G : (Fin n → Plane) → ℝ≥0∞} (hG : Measurable G)
    (h : ∀ t θ, ∑ F, (Q t θ).mass L r₀ F * c F ≤ ∫⁻ y, (Q t θ).density L r₀ y * G y) :
    ∑ F, (∑ t, ∫⁻ θ, (Q t θ).mass L r₀ F ∂μ t) * c F ≤
      ∫⁻ y, (∑ t, ∫⁻ θ, (Q t θ).density L r₀ y ∂μ t) * G y := by
  rw [sum_mix_mul μ hm]
  refine (Finset.sum_le_sum fun t _ => lintegral_mono fun θ => h t θ).trans (le_of_eq ?_)
  rw [← lintegral_mix volume μ (f := fun t θ y => (Q t θ).density L r₀ y * G y)
    fun t => (hD t).mul (hG.comp measurable_snd)]
  refine lintegral_congr fun y => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ =>
    lintegral_mul_const _ ((hD t).comp measurable_prodMk_right)

lemma measurable_cons (n : ℕ) : Measurable fun x : Plane × (Fin n → Plane) =>
    (Fin.cons x.1 x.2 : Fin (n + 1) → Plane) :=
  measurable_pi_iff.2 fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd

/-- The square root of the product of two densities without labels. -/
noncomputable def rootOverlap (L : ℝ) (D : (Fin (n + 1) → Plane) → ℝ≥0∞) (z a : Plane)
    (Y : Fin n → Plane) : ℝ≥0∞ :=
  (unlabelled L D (Fin.cons a Y : Fin (n + 1) → Plane) *
    unlabelled L D (Fin.cons (a + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ)

lemma measurable_rootOverlap {X : Type*} [MeasurableSpace X] (L : ℝ)
    {D : X → (Fin (n + 1) → Plane) → ℝ≥0∞} (hD : Measurable (Function.uncurry D)) (z : Plane) :
    Measurable fun x : (X × Plane) × (Fin n → Plane) => rootOverlap L (D x.1.1) z x.1.2 x.2 := by
  have hU := measurable_unlabelled L hD
  have hX : Measurable fun x : (X × Plane) × (Fin n → Plane) => x.1.1 :=
    measurable_fst.comp measurable_fst
  have ha : Measurable fun x : (X × Plane) × (Fin n → Plane) => x.1.2 :=
    measurable_snd.comp measurable_fst
  have h₁ : Measurable fun x : (X × Plane) × (Fin n → Plane) =>
      (Fin.cons x.1.2 x.2 : Fin (n + 1) → Plane) :=
    (measurable_cons n).comp (ha.prodMk measurable_snd)
  have h₂ : Measurable fun x : (X × Plane) × (Fin n → Plane) =>
      (Fin.cons (x.1.2 + z) x.2 : Fin (n + 1) → Plane) :=
    (measurable_cons n).comp ((ha.add_const z).prodMk measurable_snd)
  exact ((hU.comp (hX.prodMk h₁)).mul (hU.comp (hX.prodMk h₂))).pow_const _

/-- The mixture of the integrated overlaps is at most the integrated overlap of the mixture. -/
lemma mix_lintegral_rootOverlap_le [∀ t, SFinite (μ t)]
    {D : ∀ t, Θ t → (Fin (n + 1) → Plane) → ℝ≥0∞} (hD : ∀ t, Measurable (Function.uncurry (D t)))
    (z : Plane) (S : Set Plane) (T : Set (Fin n → Plane)) :
    ∑ t, ∫⁻ θ, (∫⁻ a in S, ∫⁻ Y in T, rootOverlap L (D t θ) z a Y) ∂μ t ≤
      ∫⁻ a in S, ∫⁻ Y in T, rootOverlap L (fun y => ∑ t, ∫⁻ θ, D t θ y ∂μ t) z a Y := by
  have hR := fun t => measurable_rootOverlap L (hD t) z
  rw [← lintegral_mix (volume.restrict S) μ
    (f := fun t θ a => ∫⁻ Y in T, rootOverlap L (D t θ) z a Y) fun t => (hR t).lintegral_prod_right']
  refine lintegral_mono fun a => ?_
  rw [← lintegral_mix (volume.restrict T) μ (f := fun t θ Y => rootOverlap L (D t θ) z a Y)
    fun t => (hR t).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)]
  exact lintegral_mono fun Y => mix_overlap_le μ L hD _ _

/-- A lower bound for the overlap passes to mixtures. -/
lemma mix_root_le [NeZero N] [∀ t, SFinite (μ t)] {Q : ∀ t, Θ t → Piece (Fin (n + 1)) N}
    (hD : ∀ t, Measurable (Function.uncurry fun θ y => (Q t θ).density L r₀ y))
    (hm : ∀ t F, Measurable fun θ => (Q t θ).mass L r₀ F)
    (c : Finset (Vertex N) → ℝ≥0∞) (k k' : ℝ≥0∞) (z : Plane) (S : Set Plane)
    (T : Set (Fin n → Plane))
    (h : ∀ t θ, k * (k' * ∑ F, (Q t θ).mass L r₀ F * c F) ≤
      ∫⁻ a in S, ∫⁻ Y in T, rootOverlap L ((Q t θ).density L r₀) z a Y) :
    k * (k' * ∑ F, (∑ t, ∫⁻ θ, (Q t θ).mass L r₀ F ∂μ t) * c F) ≤
      ∫⁻ a in S, ∫⁻ Y in T,
        rootOverlap L (fun y => ∑ t, ∫⁻ θ, (Q t θ).density L r₀ y ∂μ t) z a Y := by
  have hs : ∀ t, Measurable fun θ => ∑ F, (Q t θ).mass L r₀ F * c F := fun t =>
    Finset.measurable_sum _ fun F _ => (hm t F).mul_const _
  have h₁ : k * (k' * ∑ F, (∑ t, ∫⁻ θ, (Q t θ).mass L r₀ F ∂μ t) * c F) =
      ∑ t, ∫⁻ θ, k * (k' * ∑ F, (Q t θ).mass L r₀ F * c F) ∂μ t := by
    rw [sum_mix_mul μ hm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [lintegral_const_mul _ ((hs t).const_mul _), lintegral_const_mul _ (hs t)]
  rw [h₁]
  exact (Finset.sum_le_sum fun t _ => lintegral_mono fun θ => h t θ).trans
    (mix_lintegral_rootOverlap_le μ hD z S T)

end Mixture

end Extraction

/-- **Extraction.** The weights `w F` of the sets of flagged vertices, at given anchors. -/
theorem exists_extraction (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ B : ℝ, 1 ≤ B → ∃ M₁ : ℕ, 1 ≤ M₁ ∧ ∀ (K : ℕ) (q₁ : ℝ), 0 < q₁ →
      ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧
        ∀ (v : ℝ → ℝ≥0∞) (N n m j' : ℕ) [NeZero N] (s h r₀ α : ℝ), IsRepulsive v →
          IsArmScale v N s h r₀ B ε η m j' → 0 ≤ α → α ≤ 1 →
          ∃ w : Finset (Vertex N) → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞,
            (∀ F, Measurable (Function.uncurry (w F))) ∧ ∀ A b : Fin (n + 1) → Plane,
              ∑ F, w F A b = ∫⁻ y, cutDensity v (N * s) h m j' A b y ∧
              (∀ g : (Fin (n + 1) → Plane) → ℝ, Measurable g → (∀ y (σ : Equiv.Perm (Fin (n + 1)))
                (u : Fin (n + 1) → Fin 2 → ℤ), g (fun i => y (σ i) + period (N * s) (u i)) = g y) →
                  ∑ F, w F A b * ENNReal.ofReal (worstMean p F (condVariance M)) ≤
                    ∫⁻ y, cutDensity v (N * s) h m j' A b y *
                      ENNReal.ofReal ((∑ i, (y i 0 - A i 0) / (N * s) - g y) ^ 2)) ∧
              (∀ (x x' : Vertex N) (z : Plane), ENNReal.ofReal (s ^ 2 / 4) ≤
                  volume {a | a ∈ cell (N * s) ∧ boxOf (N * s) N a = vertexBox x ∧
                    boxOf (N * s) N (a + z) = vertexBox x'} →
                ENNReal.ofReal (1 / 32) * (n ! * ∑ F, w F A b * ENNReal.ofReal
                    (worstMean p F (if x = x' then eastPresent x else
                      fun m => currentAffinity M m x x'))) ≤
                  ∫⁻ a in {a | a ∈ cell (N * s) ∧ boxOf (N * s) N a = vertexBox x ∧
                      boxOf (N * s) N (a + z) = vertexBox x'},
                    ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell (N * s)},
                      (unlabelled (N * s) (cutDensity v (N * s) h m j' A b)
                          (Fin.cons a Y : Fin (n + 1) → Plane) *
                        unlabelled (N * s) (cutDensity v (N * s) h m j' A b)
                          (Fin.cons (a + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ)) ∧
              ∀ V : Finset (Vertex N), ∑ F with V ⊆ F, w F A b ≤
                armsMean v (N * s) h m j' A b fun P Q =>
                  flagBound v N s h r₀ (ν / 2) α q₁ m K M₁ V P Q b := by
  obtain ⟨ν, hν, H⟩ := exists_piece_bounds M hM p hp hp1
  refine ⟨ν, hν, fun B hB => ?_⟩
  obtain ⟨lam, hlam, HS⟩ := exists_survivor_pieces ν B hν hB
  obtain ⟨M₁, hM₁, HP⟩ := H lam hlam
  refine ⟨M₁, hM₁, fun K q₁ hq₁ => ?_⟩
  obtain ⟨ε₁, hε₁, HP⟩ := HP K
  obtain ⟨ε₂, η, hε₂, hη, HS⟩ := HS M₁ K q₁ hq₁
  refine ⟨min ε₁ ε₂, η, lt_min hε₁ hε₂, hη, fun v N n m j' _ s h r₀ α hv hsc hα hα' => ?_⟩
  have hr₁ : r₀ ≤ ε₁ * s :=
    hsc.guard_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hsc.side.le)
  have hsc' : IsArmScale v N s h r₀ B ε₂ η m j' :=
    { hsc with
      guard_le := hsc.guard_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hsc.side.le) }
  have hN : 4 ≤ N := le_trans (by norm_num) hsc.cells
  obtain ⟨κ, _, Θ, _, μ, _, P, hd, hF, hP, hcut, hflag⟩ :=
    HS v N (n + 1) m j' s h r₀ α hv hsc' hα hα'
  have hmass : ∀ t F, Measurable fun x => (P t x).mass (N * s) r₀ F := fun t F =>
    Extraction.measurable_mass (P t) _ _ (hd t) (hF t) F
  refine ⟨fun F A b => ∑ t, ∫⁻ θ, (P t ((A, b), θ)).mass (N * s) r₀ F ∂μ t, fun F =>
    Finset.measurable_sum _ fun t _ => (hmass t F).lintegral_prod_right', fun A b => ?_⟩
  -- the pieces at the given anchors
  have hD : ∀ t, Measurable (Function.uncurry fun θ y => (P t ((A, b), θ)).density (N * s) r₀ y) :=
    fun t => (hd t).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hm : ∀ t F, Measurable fun θ => (P t ((A, b), θ)).mass (N * s) r₀ F := fun t F =>
    (hmass t F).comp measurable_prodMk_left
  have hfl : ∀ t θ F, MeasurableSet {y | (P t ((A, b), θ)).flag y = F} := fun t θ F =>
    (hF t F).preimage measurable_prodMk_left
  have hc : cutDensity v (N * s) h m j' A b =
      fun y => ∑ t, ∫⁻ θ, (P t ((A, b), θ)).density (N * s) r₀ y ∂μ t := funext (hcut A b)
  rw [hc]
  refine ⟨Extraction.sum_mix_mass μ hD hm hfl, fun g hg hinv => ?_, fun x x' z hz => ?_,
    fun V => ?_⟩
  · -- the variance, with the anchors moved into the function `g`
    refine Extraction.mix_mean_le μ hD hm _ (by fun_prop) fun t θ => ?_
    refine ((HP N (n + 1) s r₀ hN hsc.side hsc.guard hr₁).1 _ _ (hP t A b θ)
      (fun y => g y + ∑ i, A i 0 / (N * s)) (hg.add_const _) fun y σ u => by
        simp only [hinv y σ u]).trans (le_of_eq (lintegral_congr fun y => ?_))
    simp only [sub_div, Finset.sum_sub_distrib]
    congr 3
    ring
  · exact Extraction.mix_root_le μ hD hm _ _ _ z _ _ fun t θ =>
      (HP N n s r₀ hN hsc.side hsc.guard hr₁).2 _ _ (hP t A b θ) x x' z hz
  · refine le_trans (le_of_eq ?_) (hflag A b V)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => (lintegral_finsetSum _ fun F _ => hm t F).symm

end BoseGas2D.Gas
