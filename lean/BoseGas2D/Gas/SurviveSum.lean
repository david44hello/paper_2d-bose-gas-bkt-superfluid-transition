-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveFlag

/-!
# The mixture of the pieces

The density of the middle points is the sum over the marks, the greatest good set and the two subsets
of the expansions, and the integral over the arms outside the greatest good set. The weight of the
pieces with flagged vertices is bounded by a mean over all arms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

open Planar (Vertex Dir)

variable {n j : ℕ} {X : Par} {B q : ℝ}

/-! ### One greatest good set -/

section Inner

variable {σ G : Finset (Fin n)} {A b y : Fin n → Plane}
  {θ : (Gᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane)} {U : Weights n j}

theorem envWeight_of_not {ω : Inner (Fin n) j} (H : ¬Cond X σ G A b y ω) :
    envWeight X σ G A b y ω = 0 := by
  classical
  unfold envWeight
  rw [if_neg H]

open Classical in
/-- The integral over the arms in `G` gives the sum of the densities of the pieces. -/
theorem lintegral_inner [NeZero X.N] (hX : Scales X B j) (hv : Measurable X.v)
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) :
    ∫⁻ ξ, (if surv X σ A b y (join G θ ξ) = G then full X A b y (join G θ ξ) else 0) *
        (ENNReal.ofReal (markWeight X.α σ) * 1) =
      ∑ S₁ ∈ G.powerset, ∑ S₂ ∈ G.powerset,
        (piece X U σ G S₁ S₂ A b (outer G θ)).density X.L X.r₀ y := by
  have h1 : ∑ S₁ ∈ G.powerset, ∑ S₂ ∈ G.powerset,
        (piece X U σ G S₁ S₂ A b (outer G θ)).density X.L X.r₀ y =
      common X σ G A b y (outer G θ) *
        (sumFst G U A y (outer G θ) * sumSnd G U b y (outer G θ)) := by
    unfold sumFst sumSnd
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S₂ hS₂ =>
      density_piece hX (Finset.mem_powerset.1 hS₁) (Finset.mem_powerset.1 hS₂)
  have h2 : Measurable fun ξ : G → (Fin j → Plane) × (Fin j → Plane) =>
      inFst X G A y (outer G θ) (fun i => (ξ i).1) * inSnd X G b y (outer G θ) fun i => (ξ i).2 :=
    ((measurable_inFst hv _).comp (by fun_prop)).mul ((measurable_inSnd hv _).comp (by fun_prop))
  rw [h1, common_eq]
  simp_rw [full_join hX.step.le]
  rw [lintegral_mul_const _ (h2.const_mul _), lintegral_const_mul _ h2]
  by_cases H : Cond X σ G A b y (outer G θ)
  · rw [lintegral_in hv hU H]; ring
  · rw [envWeight_of_not H]; simp

theorem armPair_ne_zero (hX : Scales X B j) {ω : Inner (Fin n) j} {i : Fin n} {z : Plane}
    (H : Tested X G A b y ω i z) : armPair X G A b y ω i z ≠ 0 := by
  have h1 : ∀ x : Plane, 0 < ENNReal.ofReal (heat ((j + 1) * X.h) x / 2) := fun x =>
    ENNReal.ofReal_pos.2 (half_pos (Sausage.heat_pos hX.time_pos x))
  exact mul_ne_zero ((h1 _).trans_le H.first).ne' ((h1 _).trans_le H.second).ne'

/-- Cancellation of the total weight. -/
theorem mul_le_of_forall_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {I f : α → ℝ≥0∞}
    {k x z : ℝ≥0∞} (hk : k ≠ 0) (hI : ∫⁻ a, I a ∂μ = k * z) (hI' : ∫⁻ a, I a ∂μ ≠ ∞) (hx : x ≤ z)
    (h : ∀ a, I a * x ≤ I a * (f a * z)) : k * x ≤ ∫⁻ a, I a * f a ∂μ := by
  rcases eq_or_ne z 0 with hz | hz
  · have h1 : x = 0 := le_antisymm (hx.trans_eq hz) zero_le
    rw [h1, mul_zero]; exact zero_le
  have hz' : z ≠ ∞ := by
    rintro rfl
    rw [hI, ENNReal.mul_top hk] at hI'
    exact hI' rfl
  refine (ENNReal.mul_le_mul_iff_right hz hz').1 ?_
  calc z * (k * x) = x * ∫⁻ a, I a ∂μ := by rw [hI]; ring
    _ = ∫⁻ a, x * I a ∂μ := (lintegral_const_mul' _ _ (ne_top_of_le_ne_top hz' hx)).symm
    _ ≤ ∫⁻ a, z * (I a * f a) ∂μ := lintegral_mono fun a => by
        have := h a
        calc x * I a = I a * x := mul_comm _ _
          _ ≤ I a * (f a * z) := this
          _ = z * (I a * f a) := by ring
    _ = z * ∫⁻ a, I a * f a ∂μ := lintegral_const_mul' _ _ hz'

open Classical in
/-- **The weight of the pieces with flagged vertices**, for one greatest good set. -/
theorem sum_flagged_le [NeZero X.N] (hX : Scales X B j) (hv : Measurable X.v) (hν : 0 ≤ X.ν) {q₁ : ℝ}
    (hq : 0 ≤ q) (hq₁ : 2 * X.K * q ≤ q₁) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (V : Finset (Vertex X.N)) :
    ∑ S₁ ∈ G.powerset, ∑ S₂ ∈ G.powerset, (if V ⊆ flag X G (S₁ ∪ S₂) A b y (outer G θ) then
        (piece X U σ G S₁ S₂ A b (outer G θ)).density X.L X.r₀ y else 0) ≤
      ∫⁻ ξ, (if surv X σ A b y (join G θ ξ) = G then full X A b y (join G θ ξ) else 0) *
        (ENNReal.ofReal (markWeight X.α σ) *
          flagSum X q₁ V b σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ))) := by
  set x : ℝ≥0∞ := ∑ S₁ ∈ G.powerset, ∑ S₂ ∈ G.powerset,
    (if V ⊆ flag X G (S₁ ∪ S₂) A b y (outer G θ) then
      U S₁ (fstArm A (outer G θ)) A y * U S₂ (sndArm y (outer G θ)) y b else 0) with hx
  have h1 : ∑ S₁ ∈ G.powerset, ∑ S₂ ∈ G.powerset, (if V ⊆ flag X G (S₁ ∪ S₂) A b y (outer G θ) then
        (piece X U σ G S₁ S₂ A b (outer G θ)).density X.L X.r₀ y else 0) =
      common X σ G A b y (outer G θ) * x := by
    rw [hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₂ hS₂ => ?_
    rw [density_piece hX (Finset.mem_powerset.1 hS₁) (Finset.mem_powerset.1 hS₂), mul_ite, mul_zero]
  rw [h1, common_eq]
  by_cases H : Cond X σ G A b y (outer G θ)
  swap
  · rw [envWeight_of_not H]; simp
  rcases eq_or_ne (envWeight X σ G A b y (outer G θ)) 0 with he | he
  · rw [he]; simp
  simp_rw [full_join hX.step.le]
  have h2 : (∏ i ∈ G, armPair X G A b y (outer G θ) i (y i)) * x ≤
      ∫⁻ ξ : G → (Fin j → Plane) × (Fin j → Plane),
        inFst X G A y (outer G θ) (fun i => (ξ i).1) * inSnd X G b y (outer G θ) (fun i => (ξ i).2) *
          flagSum X q₁ V b σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) := by
    refine mul_le_of_forall_mul_le (Finset.prod_ne_zero_iff.2 fun i hi => armPair_ne_zero hX (H.2.1 i hi))
      (lintegral_in hv hU H) (lintegral_in_ne_top hv hX.step) ?_ fun ξ => ?_
    · unfold sumFst sumSnd
      rw [Finset.sum_mul_sum, hx]
      refine Finset.sum_le_sum fun S₁ _ => Finset.sum_le_sum fun S₂ _ => ?_
      split_ifs
      exacts [le_rfl, zero_le]
    · rcases eq_or_ne (inFst X G A y (outer G θ) (fun i => (ξ i).1) *
        inSnd X G b y (outer G θ) (fun i => (ξ i).2)) 0 with h3 | h3
      · rw [h3, zero_mul, zero_mul]
      · have h4 : surv X σ A b y (join G θ ξ) = G := by
          by_contra h5
          have h6 := full_join (X := X) (σ := σ) (A := A) (b := b) (y := y) (θ := θ) (ξ := ξ) hX.step.le
          rw [if_neg h5] at h6
          exact mul_ne_zero he h3 h6.symm
        exact mul_le_mul_right (sum_flag_le hX hν hq hq₁ hU V h4) _
  calc _ = ENNReal.ofReal (markWeight X.α σ) * envWeight X σ G A b y (outer G θ) *
        ((∏ i ∈ G, armPair X G A b y (outer G θ) i (y i)) * x) := by ring
    _ ≤ _ := (mul_le_mul_right h2 _).trans (lintegral_const_mul_le _ _)
    _ = _ := lintegral_congr fun ξ => by ring

end Inner

/-! ### The sum over all pieces -/

/-- The index set of the pieces: the marks, the greatest good set and the two subsets. -/
abbrev Index (n : ℕ) : Type :=
  Σ p : Finset (Fin n) × Finset (Fin n), (p.2.powerset : Finset _) × (p.2.powerset : Finset _)

theorem sum_index {M : Type*} [AddCommMonoid M]
    (f : ∀ p : Finset (Fin n) × Finset (Fin n), Finset (Fin n) × Finset (Fin n) → M) :
    ∑ t : Index n, f t.1 (t.2.1, t.2.2) = ∑ p, ∑ S ∈ p.2.powerset ×ˢ p.2.powerset, f p S := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_product, ← Finset.sum_coe_sort p.2.powerset]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  rw [← Finset.sum_coe_sort p.2.powerset]

theorem measurable_density [NeZero X.N] (hv : Measurable X.v) {G : Finset (Fin n)} {U : Weights n j}
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (σ S₁ S₂ : Finset (Fin n)) {γ : Type*}
    [MeasurableSpace γ] {A b y : γ → Fin n → Plane} {ω : γ → Inner (Fin n) j} (hA : Measurable A)
    (hb : Measurable b) (hy : Measurable y) (hω : Measurable ω) :
    Measurable fun x => (piece X U σ G S₁ S₂ (A x) (b x) (ω x)).density X.L X.r₀ (y x) := by
  unfold Piece.density
  refine Measurable.ite (measurableSet_sep X.L X.r₀ hy (G \ (S₁ ∪ S₂))) ?_ measurable_const
  exact (measurable_weight hv hA hb hy hω hU σ S₁ S₂).mul (Finset.measurable_fun_prod _ fun i _ =>
    measurable_law hv hA hb hy hω (measurable_pi_iff.1 hy i) G _ i)

theorem sum_markWeight (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∑ σ : Finset (Fin n), ENNReal.ofReal (markWeight α σ) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => Marks.markWeight_nonneg hα hα' σ]
  have h := Marks.sum_markWeight_mul_prod α (fun _ : Fin n => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  simp

/-- **The density of the middle points as a mixture.** -/
theorem cutDensity_eq [NeZero X.N] (hX : Scales X B j) (hv : Measurable X.v) (hα : 0 ≤ X.α)
    (hα' : X.α ≤ 1) {U : Finset (Fin n) → Weights n j}
    (hU : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (U G)) (A b y : Fin n → Plane) :
    cutDensity X.v X.L X.h X.m j A b y =
      ∑ p : Finset (Fin n) × Finset (Fin n), ∑ S ∈ p.2.powerset ×ˢ p.2.powerset,
        ∫⁻ θ, (piece X (U p.2) p.1 p.2 S.1 S.2 A b (outer p.2 θ)).density X.L X.r₀ y := by
  classical
  have hE := Unfold.measurable_energy (ι := Fin n) hv X.L X.m
  have hE0 := Unfold.energy_nonneg X.v X.L X.m (ι := Fin n)
  have h1 := pathInt_pathInt (j := j) hv A b y (Φ := fun _ _ => 1) measurable_const
  simp_rw [Cut.pathInt_const hE hE0 hX.step, mul_one] at h1
  have h2 := lintegral_full_mul (j := j) hv hX.step.le A b y (Ψ := fun _ _ _ => 1)
    fun _ => measurable_const
  simp_rw [mul_one, sum_markWeight X.α hα hα', mul_one] at h2
  unfold cutDensity
  rw [h1, h2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun G _ => ?_
  dsimp only
  rw [Finset.sum_product]
  have h3 : ∀ S₁ S₂, Measurable fun θ : (Gᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane) =>
      (piece X (U G) σ G S₁ S₂ A b (outer G θ)).density X.L X.r₀ y := fun S₁ S₂ =>
    measurable_density hv (hU G) σ S₁ S₂ (A := fun _ => A) (b := fun _ => b) (y := fun _ => y)
      measurable_const measurable_const measurable_const (measurable_outer G)
  simp_rw [← lintegral_finset_sum _ fun S₂ _ => h3 _ S₂]
  rw [← lintegral_finset_sum _ fun S₁ _ => Finset.measurable_fun_sum _ fun S₂ _ => h3 S₁ S₂]
  refine lintegral_congr fun θ => ?_
  have h4 := lintegral_inner (σ := σ) (A := A) (b := b) (y := y) (θ := θ) hX hv (hU G)
  simp_rw [mul_one] at h4
  exact h4

open Classical in
/-- The mass of the parts of a piece in which all vertices in `V` are flagged. -/
theorem sum_mass {N : ℕ} [NeZero N] (P : Piece (Fin n) N) (L r₀ : ℝ)
    (hP : ∀ F, MeasurableSet {y | P.flag y = F}) (hd : Measurable (P.density L r₀))
    (V : Finset (Vertex N)) : ∑ F with V ⊆ F, P.mass L r₀ F =
      ∫⁻ y, if V ⊆ P.flag y then P.density L r₀ y else 0 := by
  unfold Piece.mass
  simp_rw [← lintegral_indicator (hP _)]
  rw [← lintegral_finset_sum _ fun F _ => hd.indicator (hP F)]
  refine lintegral_congr fun y => ?_
  simp only [indicator_apply, mem_setOf_eq]
  rw [Finset.sum_filter]
  have h1 : ∀ F : Finset (Vertex N), (if V ⊆ F then if P.flag y = F then P.density L r₀ y else 0 else 0) =
      if P.flag y = F then (if V ⊆ P.flag y then P.density L r₀ y else 0) else 0 := by
    intro F
    by_cases h2 : P.flag y = F
    · subst h2; simp
    · simp [h2]
  simp_rw [h1]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem measurableSet_subset_flag [NeZero X.N] (hv : Measurable X.v) {γ : Type*} [MeasurableSpace γ]
    {A b y : γ → Fin n → Plane} {ω : γ → Inner (Fin n) j} (hA : Measurable A)
    (hb : Measurable b) (hy : Measurable y) (hω : Measurable ω) (G T : Finset (Fin n))
    (V : Finset (Vertex X.N)) : MeasurableSet {x | V ⊆ flag X G T (A x) (b x) (y x) (ω x)} := by
  classical
  have h1 : {x | V ⊆ flag X G T (A x) (b x) (y x) (ω x)} =
      ⋃ F ∈ Finset.univ.filter (fun F : Finset (Vertex X.N) => V ⊆ F),
        {x | flag X G T (A x) (b x) (y x) (ω x) = F} := by
    ext x; simp
  rw [h1]
  exact Finset.measurableSet_biUnion _ fun F _ => measurableSet_flag hv hA hb hy hω G T F

/-- Tonelli for a finite family of functions of `θ` and `y`. -/
theorem sum_lintegral_swap {ι Y : Type*} [Fintype ι] {Θ : ι → Type*} [MeasurableSpace Y]
    [∀ i, MeasurableSpace (Θ i)] {μ : ∀ i, Measure (Θ i)} [∀ i, SFinite (μ i)] {ν : Measure Y}
    [SFinite ν] {κ : ι → Type*} (s : ∀ i, Finset (κ i)) (f : ∀ i, κ i → Θ i → Y → ℝ≥0∞)
    (hf : ∀ i k, Measurable (Function.uncurry (f i k))) :
    ∑ i, ∑ k ∈ s i, ∫⁻ θ, ∫⁻ y, f i k θ y ∂ν ∂μ i = ∫⁻ y, ∑ i, ∫⁻ θ, ∑ k ∈ s i, f i k θ y ∂μ i ∂ν := by
  have h1 : ∀ i k, Measurable fun y => ∫⁻ θ, f i k θ y ∂μ i := fun i k =>
    (hf i k).lintegral_prod_left'
  have h2 : ∀ i y, ∫⁻ θ, ∑ k ∈ s i, f i k θ y ∂μ i = ∑ k ∈ s i, ∫⁻ θ, f i k θ y ∂μ i := fun i y =>
    lintegral_finset_sum _ fun k _ => (hf i k).comp measurable_prodMk_right
  simp_rw [h2]
  rw [lintegral_finset_sum _ fun i _ => Finset.measurable_fun_sum _ fun k _ => h1 i k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finset_sum _ fun k _ => h1 i k]
  exact Finset.sum_congr rfl fun k _ => lintegral_lintegral_swap (hf i k).aemeasurable

open Classical in
/-- The density of a piece on the event that all vertices in `V` are flagged. -/
def flagged (X : Par) [NeZero X.N] (U : Weights n j) (V : Finset (Vertex X.N)) (A b : Fin n → Plane)
    (σ G S₁ S₂ : Finset (Fin n)) (θ : (Gᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane))
    (y : Fin n → Plane) : ℝ≥0∞ :=
  if V ⊆ flag X G (S₁ ∪ S₂) A b y (outer G θ) then
    (piece X U σ G S₁ S₂ A b (outer G θ)).density X.L X.r₀ y else 0

theorem measurable_flagged_comp [NeZero X.N] (hv : Measurable X.v) {G : Finset (Fin n)}
    {U : Weights n j} (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (V : Finset (Vertex X.N))
    (A b : Fin n → Plane) (σ S₁ S₂ : Finset (Fin n)) {γ : Type*} [MeasurableSpace γ]
    {θ : γ → (Gᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane)} (hθ : Measurable θ)
    {y : γ → Fin n → Plane} (hy : Measurable y) :
    Measurable fun x => flagged X U V A b σ G S₁ S₂ (θ x) (y x) := by
  classical
  have hω : Measurable fun x => outer G (θ x) := (measurable_outer G).comp hθ
  have hA : Measurable fun _ : γ => A := measurable_const
  have hb : Measurable fun _ : γ => b := measurable_const
  have h1 := measurableSet_subset_flag hv hA hb hy hω G (S₁ ∪ S₂) V
  have h2 := measurable_density hv hU σ S₁ S₂ hA hb hy hω
  unfold flagged
  exact Measurable.ite h1 h2 measurable_const

theorem measurable_flagged [NeZero X.N] (hv : Measurable X.v) {G : Finset (Fin n)} {U : Weights n j}
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (V : Finset (Vertex X.N))
    (A b : Fin n → Plane) (σ S₁ S₂ : Finset (Fin n)) :
    Measurable (Function.uncurry (flagged X U V A b σ G S₁ S₂)) :=
  measurable_flagged_comp hv hU V A b σ S₁ S₂ measurable_fst measurable_snd

theorem sum_mass_piece [NeZero X.N] (hv : Measurable X.v) {G : Finset (Fin n)} {U : Weights n j}
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (V : Finset (Vertex X.N))
    (A b : Fin n → Plane) (σ S₁ S₂ : Finset (Fin n))
    (θ : (Gᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane)) :
    ∑ F ∈ Finset.univ.filter (fun F => V ⊆ F),
        (piece X U σ G S₁ S₂ A b (outer G θ)).mass X.L X.r₀ F =
      ∫⁻ y, flagged X U V A b σ G S₁ S₂ θ y := by
  classical
  refine Eq.trans (Finset.sum_congr (by ext F; simp) fun _ _ => rfl) (sum_mass _ _ _
      (fun F => measurableSet_flag hv (A := fun _ => A) (b := fun _ => b) (ω := fun _ => outer G θ)
        measurable_const measurable_const measurable_id measurable_const G _ F)
      (measurable_density hv hU σ S₁ S₂ (A := fun _ => A) (b := fun _ => b) (y := fun y => y)
        (ω := fun _ => outer G θ) measurable_const measurable_const measurable_id measurable_const) V)

/-- The mean over all arms as a sum over the marks and the greatest good set. -/
theorem armsMean_flagBound (hX : Scales X B j) (hv : Measurable X.v) (q₁ : ℝ) (A b : Fin n → Plane)
    (V : Finset (Vertex X.N)) : armsMean X.v X.L X.h X.m j A b (fun P Q =>
        flagBound X.v X.N X.s X.h X.r₀ (X.ν / 2) X.α q₁ X.m X.K X.M₁ V P Q b) =
      ∫⁻ y, ∫⁻ ω : Inner (Fin n) j, full X A b y ω *
        ∑ σ, ENNReal.ofReal (markWeight X.α σ) * flagSum X q₁ V b σ (fstArm A ω) (sndArm y ω) := by
  unfold armsMean
  refine lintegral_congr fun y => ?_
  have h2 : Measurable (Function.uncurry fun P Q : Fin n → Fin (j + 1) → Plane =>
      ∑ σ, ENNReal.ofReal (markWeight X.α σ) * flagSum X q₁ V b σ P Q) :=
    Finset.measurable_fun_sum _ fun σ _ => (measurable_flagSum hv q₁ V b σ).const_mul _
  exact pathInt_pathInt hv A b y h2

/-- **The weight of all pieces with flagged vertices.** -/
theorem sum_mass_le [NeZero X.N] (hX : Scales X B j) (hv : Measurable X.v) (hν : 0 ≤ X.ν) {q₁ : ℝ}
    (hq : 0 ≤ q) (hq₁ : 2 * X.K * q ≤ q₁) {U : Finset (Fin n) → Weights n j}
    (hU : ∀ G, IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G (U G)) (A b : Fin n → Plane)
    (V : Finset (Vertex X.N)) :
    ∑ p : Finset (Fin n) × Finset (Fin n), ∑ S ∈ p.2.powerset ×ˢ p.2.powerset,
        ∫⁻ θ, ∫⁻ y, flagged X (U p.2) V A b p.1 p.2 S.1 S.2 θ y ≤
      armsMean X.v X.L X.h X.m j A b fun P Q =>
        flagBound X.v X.N X.s X.h X.r₀ (X.ν / 2) X.α q₁ X.m X.K X.M₁ V P Q b := by
  classical
  rw [armsMean_flagBound hX hv]
  refine (sum_lintegral_swap (ι := Finset (Fin n) × Finset (Fin n))
    (Θ := fun p => (p.2ᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane))
    (μ := fun _ => volume) (ν := volume) (κ := fun _ => Finset (Fin n) × Finset (Fin n))
    (fun p => p.2.powerset ×ˢ p.2.powerset)
    (fun p S θ y => flagged X (U p.2) V A b p.1 p.2 S.1 S.2 θ y)
    fun p S => measurable_flagged hv (hU p.2) V A b p.1 S.1 S.2).trans_le ?_
  refine lintegral_mono fun y => ?_
  dsimp only
  rw [lintegral_full_mul hv hX.step.le A b y fun σ => measurable_flagSum hv q₁ V b σ,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun G _ => lintegral_mono fun θ => ?_
  dsimp only
  rw [Finset.sum_product]
  exact sum_flagged_le hX hv hν hq hq₁ (hU G) V

/-! ### Joint measurability in the anchors, the arms outside `G` and the middle points -/

/-- The anchors, the inner points of the arms outside `G`, and the middle points. -/
abbrev Data (n j : ℕ) (G : Finset (Fin n)) : Type :=
  (((Fin n → Plane) × (Fin n → Plane)) × ((Gᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane))) ×
    (Fin n → Plane)

theorem measurable_data (G : Finset (Fin n)) : (Measurable fun x : Data n j G => x.1.1.1) ∧
    (Measurable fun x : Data n j G => x.1.1.2) ∧ (Measurable fun x : Data n j G => outer G x.1.2) ∧
      Measurable fun x : Data n j G => x.2 := by
  have h1 : Measurable fun x : Data n j G => x.1 := measurable_fst
  have h2 : Measurable fun x : Data n j G => x.1.1 := measurable_fst.comp h1
  exact ⟨measurable_fst.comp h2, measurable_snd.comp h2, (measurable_outer G).comp (measurable_snd.comp h1),
    measurable_snd⟩

theorem measurable_density_data [NeZero X.N] (hv : Measurable X.v) {G : Finset (Fin n)}
    {U : Weights n j} (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (σ S₁ S₂ : Finset (Fin n)) :
    Measurable fun x : Data n j G =>
      (piece X U σ G S₁ S₂ x.1.1.1 x.1.1.2 (outer G x.1.2)).density X.L X.r₀ x.2 := by
  obtain ⟨hA, hb, hω, hy⟩ := measurable_data (j := j) G
  exact measurable_density hv hU σ S₁ S₂ hA hb hy hω

theorem measurableSet_flag_data [NeZero X.N] (hv : Measurable X.v) {G : Finset (Fin n)}
    (U : Weights n j) (σ S₁ S₂ : Finset (Fin n)) (F : Finset (Vertex X.N)) :
    MeasurableSet {x : Data n j G |
      (piece X U σ G S₁ S₂ x.1.1.1 x.1.1.2 (outer G x.1.2)).flag x.2 = F} := by
  obtain ⟨hA, hb, hω, hy⟩ := measurable_data (j := j) G
  exact measurableSet_flag hv hA hb hy hω G (S₁ ∪ S₂) F

end BoseGas2D.Gas.Survive
