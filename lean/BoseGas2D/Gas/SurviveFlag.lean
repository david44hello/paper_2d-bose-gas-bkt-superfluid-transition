-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveSplit
public import BoseGas2D.Gas.SurviveUnion

/-!
# The bound for flagged vertices

If a vertex has enough strongly good marked legs and is flagged, then one of these legs lies in one of
the two subsets of the expansions. This has a small weight, uniformly in the inner points of the arms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

open Planar (Vertex Dir)

/-! ### Boxes -/

theorem box_coord {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) (a : ℝ) : a * N / (N * s) = a / s := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  field_simp

theorem squareOf_eq {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) (x : Plane) :
    (fun l => (squareOf s x l : ZMod N)) = boxOf (N * s) N x := by
  funext l
  simp only [squareOf, boxOf, box_coord hN hs]

/-- Points in the same box of the torus are close to each other. -/
theorem near_of_boxOf {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s) {x x' : Plane}
    (h : boxOf (N * s) N x = boxOf (N * s) N x') : torusNorm (N * s) (x - x') ≤ 2 * s := by
  have h1 : ∀ l, ∃ k : ℤ, ⌊x' l / s⌋ - ⌊x l / s⌋ = N * k := by
    intro l
    have h2 := congrFun h l
    simp only [boxOf, box_coord hN hs] at h2
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
  choose k hk using h1
  refine (ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ k).trans ?_
  have h3 : ∀ l, |(x - x' + period (N * s) k) l| ≤ s := by
    intro l
    have h4 : (x - x' + period (N * s) k) l = x l - x' l + N * s * k l := by simp [period]
    have h5 : ((⌊x' l / s⌋ : ℝ)) - ⌊x l / s⌋ = N * k l := by exact_mod_cast hk l
    have h6 : x l = s * (⌊x l / s⌋ + Int.fract (x l / s)) := by
      rw [Int.floor_add_fract]; field_simp
    have h7 : x' l = s * (⌊x' l / s⌋ + Int.fract (x' l / s)) := by
      rw [Int.floor_add_fract]; field_simp
    have h8 : x l - x' l + N * s * k l = s * (Int.fract (x l / s) - Int.fract (x' l / s)) := by
      linear_combination h6 - h7 - s * h5
    have h9 := Int.fract_nonneg (x l / s)
    have h10 := Int.fract_nonneg (x' l / s)
    have h11 := (Int.fract_lt_one (x l / s)).le
    have h12 := (Int.fract_lt_one (x' l / s)).le
    rw [h4, h8, abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  have h4 := pow_le_pow_left₀ (abs_nonneg _) (h3 0) 2
  have h5 := pow_le_pow_left₀ (abs_nonneg _) (h3 1) 2
  nlinarith

theorem vertexBox_injective {N : ℕ} : Function.Injective (vertexBox (N := N)) := by
  intro x x' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [vertexBox, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

/-! ### Strongly good marked legs -/

variable {n j : ℕ} {X : Par}

/-- The strongly good marked legs of the vertex `x`. -/
abbrev strong (X : Par) (P Q : Fin n → Fin (j + 1) → Plane) (b : Fin n → Plane) (σ : Finset (Fin n))
    (x : Vertex X.N) : Finset (Fin n) :=
  strongMarked X.v X.N X.s X.h X.r₀ (X.ν / 2) X.m X.K P Q b σ x

theorem mem_strong {P Q : Fin n → Fin (j + 1) → Plane} {b : Fin n → Plane} {σ : Finset (Fin n)}
    {x : Vertex X.N} {i : Fin n} : i ∈ strong X P Q b σ x ↔ i ∈ σ ∧
      boxOf (X.N * X.s) X.N (P i 0) = vertexBox x ∧
        IsStrong X.v (X.N * X.s) X.h X.m X.s X.r₀ (X.ν / 2) P Q b i ∧
          IsCapped (X.N * X.s) X.s X.K (fun i => P i 0) b σ i := by
  classical
  unfold strong strongMarked
  rw [Finset.mem_filter]

theorem strong_disjoint {P Q : Fin n → Fin (j + 1) → Plane} {b : Fin n → Plane} {σ : Finset (Fin n)}
    {x x' : Vertex X.N} (h : x ≠ x') : Disjoint (strong X P Q b σ x) (strong X P Q b σ x') :=
  Finset.disjoint_left.2 fun _ hi hi' =>
    h (vertexBox_injective ((mem_strong.1 hi).2.1.symm.trans (mem_strong.1 hi').2.1))

theorem card_strong_le (hN : 0 < X.N) (hs : 0 < X.s) {P Q : Fin n → Fin (j + 1) → Plane}
    {b : Fin n → Plane} {σ : Finset (Fin n)} {x : Vertex X.N} : (strong X P Q b σ x).card ≤ X.K := by
  classical
  rcases (strong X P Q b σ x).eq_empty_or_nonempty with h | ⟨i₀, h₀⟩
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  · have h1 := mem_strong.1 h₀
    refine le_trans (Finset.card_le_card fun i hi => ?_) h1.2.2.2.1
    have h2 := mem_strong.1 hi
    refine Finset.mem_filter.2 ⟨h2.1, ?_⟩
    exact (near_of_boxOf hN hs (h1.2.1.trans h2.2.1.symm)).trans (by linarith)

variable {σ G T : Finset (Fin n)} {A b y : Fin n → Plane}
  {θ : (Gᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane)}
  {ξ : G → (Fin j → Plane) × (Fin j → Plane)} {B : ℝ}

/-- A strongly good marked leg outside `T` can choose. -/
theorem strong_mem_suppliers (hX : Scales X B j) (hN : 0 < X.N) (hν : 0 ≤ X.ν) (hT : T ⊆ G)
    {i : Fin n} (hi : i ∈ G) (hiT : i ∉ T) {x : Vertex X.N}
    (H : i ∈ strong X (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) b σ x) :
    i ∈ suppliers X G T A b y (outer G θ) x := by
  classical
  have hω : ∀ i ∉ G, join G θ ξ i = outer G θ i := fun i hi => join_of_notMem θ ξ hi
  obtain ⟨_, h1, h2, _⟩ := mem_strong.1 H
  unfold suppliers
  refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hi, hiT⟩, ?_, fun d c => ?_⟩
  · rw [squareOf_eq hN hX.side]; exact h1
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ((h2.supply d c).trans (measure_mono ?_))
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith
    · rintro z ⟨hz, h3⟩
      refine ⟨hz, lam_le_law hX ?_ fun i' hi' => ?_⟩
      · refine (tested_congr (y := y) (y' := y) (fun _ _ => rfl) hω i z).1 (passesTests_mono hX.step.le ?_ h3)
        intro i' hi'
        refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
        exact Finset.mem_compl.1 hi' (h ▸ hi)
      · exact h3.separated i' (Finset.mem_erase.2 ⟨fun h => hiT (h ▸ hi'), Finset.mem_univ _⟩)

/-- If a vertex with enough strongly good marked legs is flagged, one of these legs is in `T`. -/
theorem exists_mem_of_flag [NeZero X.N] (hX : Scales X B j) (hν : 0 ≤ X.ν) (hT : T ⊆ G)
    (hG : surv X σ A b y (join G θ ξ) = G) {x : Vertex X.N} (hx : x ∈ flag X G T A b y (outer G θ))
    (hc : ¬(strong X (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) b σ x).card < 2 * X.M₁) :
    ∃ i ∈ strong X (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) b σ x, i ∈ T := by
  by_contra h
  push Not at h
  have h1 : (suppliers X G T A b y (outer G θ) x).card < 2 * X.M₁ := (Finset.mem_filter.1 hx).2
  refine hc (lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) h1)
  have h2 : i ∈ G := by
    rw [← hG]
    exact strongMarked_subset_survivors hX.step.le x hi
  exact strong_mem_suppliers hX (NeZero.pos _) hν hT h2 (h i hi) hi

open Classical in
/-- The sum in the bound for the flagged vertices. -/
def flagSum (X : Par) (q₁ : ℝ) (V : Finset (Vertex X.N)) (b : Fin n → Plane) (σ : Finset (Fin n))
    (P Q : Fin n → Fin (j + 1) → Plane) : ℝ≥0∞ :=
  ∑ V' ∈ V.powerset, if ∀ x ∈ V', (strong X P Q b σ x).card < 2 * X.M₁ then
    ENNReal.ofReal (q₁ ^ (V.card - V'.card)) else 0

theorem le_flagSum {q₁ : ℝ} {V V' : Finset (Vertex X.N)} {b : Fin n → Plane} {σ : Finset (Fin n)}
    {P Q : Fin n → Fin (j + 1) → Plane} (hV : V' ⊆ V)
    (h : ∀ x ∈ V', (strong X P Q b σ x).card < 2 * X.M₁) :
    ENNReal.ofReal (q₁ ^ (V.card - V'.card)) ≤ flagSum X q₁ V b σ P Q := by
  unfold flagSum
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_powerset.2 hV))
  rw [if_pos h]

theorem flagBound_eq (q₁ : ℝ) (V : Finset (Vertex X.N)) (b : Fin n → Plane)
    (P Q : Fin n → Fin (j + 1) → Plane) :
    flagBound X.v X.N X.s X.h X.r₀ (X.ν / 2) X.α q₁ X.m X.K X.M₁ V P Q b =
      ∑ σ, ENNReal.ofReal (markWeight X.α σ) * flagSum X q₁ V b σ P Q := rfl

theorem measurableSet_isStrong {γ : Type*} [MeasurableSpace γ] {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (L h : ℝ) (m : ℕ) (s r₀ ν : ℝ) {P Q : γ → Fin n → Fin (j + 1) → Plane} (hP : Measurable P)
    (hQ : Measurable Q) (b : Fin n → Plane) (i : Fin n) :
    MeasurableSet {x | IsStrong v L h m s r₀ ν (P x) (Q x) b i} := by
  have h1 : {x | IsStrong v L h m s r₀ ν (P x) (Q x) b i} =
      ({x | Confined (10 * s) (P x i)} ∩ {x | Confined (10 * s) (Q x i)}) ∩
        ({x | ∀ i', i' ≠ i → r₀ < torusNorm L (P x i 0 - P x i' 0) ∧ r₀ < torusNorm L (b i - b i')} ∩
          ({x | PassesTests v L h m s r₀ (P x) (Q x) b (Finset.univ.erase i) i (Q x i 0)} ∩
            {x | ∀ (d : Dir) (e : Bool), ENNReal.ofReal ((1 - ν) * s ^ 2) ≤
              volume {z | z ∈ planeBox s (squareOf s (P x i 0) + cellStep d e) ∧
                PassesTests v L h m s r₀ (P x) (Q x) b (Finset.univ.erase i) i z}})) := by
    ext x
    exact ⟨fun H => ⟨H.1, H.2, H.3, H.4⟩, fun H => ⟨H.1, H.2.1, H.2.2.1, H.2.2.2⟩⟩
  rw [h1]
  refine ((measurableSet_confined _ (by fun_prop)).inter (measurableSet_confined _ (by fun_prop))).inter
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_forall_fin fun i' => measurableSet_imp
      ((measurableSet_far L r₀ (by fun_prop) (by fun_prop)).inter (MeasurableSet.const _))
  · exact measurableSet_passesTests hv L h m s r₀ hP hQ (b := fun _ => b) measurable_const _ i
      (by fun_prop)
  · refine measurableSet_squares s _ (f := fun x => P x i 0) (by fun_prop)
      (p := fun x z => PassesTests v L h m s r₀ (P x) (Q x) b (Finset.univ.erase i) i z) ?_
    exact measurableSet_passesTests hv L h m s r₀ (hP.comp measurable_fst) (hQ.comp measurable_fst)
      (b := fun _ => b) measurable_const _ i measurable_snd

theorem measurableSet_boxVertex {γ : Type*} [MeasurableSpace γ] (L : ℝ) (N : ℕ) (x : Vertex N)
    {f : γ → Plane} (hf : Measurable f) : MeasurableSet {p | boxOf L N (f p) = vertexBox x} :=
  (FieldBound.measurableSet_boxOf L N {vertexBox x}).preimage hf

theorem measurable_card_strong {γ : Type*} [MeasurableSpace γ] (hv : Measurable X.v)
    {P Q : γ → Fin n → Fin (j + 1) → Plane} (hP : Measurable P) (hQ : Measurable Q) (b : Fin n → Plane)
    (σ : Finset (Fin n)) (x : Vertex X.N) : Measurable fun p => (strong X (P p) (Q p) b σ x).card := by
  classical
  have h1 : ∀ i, MeasurableSet {p | boxOf (X.N * X.s) X.N (P p i 0) = vertexBox x} := fun i =>
    measurableSet_boxVertex X.L X.N x (by fun_prop)
  have h2 : ∀ i, MeasurableSet {p | IsStrong X.v (X.N * X.s) X.h X.m X.s X.r₀ (X.ν / 2) (P p) (Q p) b i} :=
    fun i => measurableSet_isStrong hv _ _ _ _ _ _ hP hQ b i
  have h3 : ∀ i, MeasurableSet {p | IsCapped (X.N * X.s) X.s X.K (fun i => P p i 0) b σ i} := fun i =>
    measurableSet_isCapped (A := fun p i => P p i 0) (b := fun _ => b) _ _ _ (by fun_prop)
      measurable_const σ i
  exact measurable_card_filter σ
    (p := fun i p => boxOf (X.N * X.s) X.N (P p i 0) = vertexBox x ∧
      IsStrong X.v (X.N * X.s) X.h X.m X.s X.r₀ (X.ν / 2) (P p) (Q p) b i ∧
        IsCapped (X.N * X.s) X.s X.K (fun i => P p i 0) b σ i) fun i => (h1 i).inter ((h2 i).inter (h3 i))

theorem measurable_flagSum (hv : Measurable X.v) (q₁ : ℝ) (V : Finset (Vertex X.N))
    (b : Fin n → Plane) (σ : Finset (Fin n)) :
    Measurable (Function.uncurry (flagSum (j := j) X q₁ V b σ)) := by
  classical
  unfold flagSum Function.uncurry
  refine Finset.measurable_fun_sum _ fun V' _ => Measurable.ite
    (measurableSet_forall_mem V' fun x => ?_) measurable_const measurable_const
  exact measurable_card_strong hv measurable_fst measurable_snd b σ x
    (measurableSet_Iio (a := 2 * X.M₁))

/-! ### The conditional bound -/

open Classical in
/-- **The weight of the subsets of the expansions for which all vertices in `V` are flagged.** -/
theorem sum_flag_le [NeZero X.N] (hX : Scales X B j) (hν : 0 ≤ X.ν) {q q₁ : ℝ} (hq : 0 ≤ q)
    (hq₁ : 2 * X.K * q ≤ q₁) {U : Weights n j} (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (V : Finset (Vertex X.N)) (hG : surv X σ A b y (join G θ ξ) = G) :
    ∑ S₁ ∈ G.powerset, ∑ S₂ ∈ G.powerset, (if V ⊆ flag X G (S₁ ∪ S₂) A b y (outer G θ) then
        U S₁ (fstArm A (outer G θ)) A y * U S₂ (sndArm y (outer G θ)) y b else 0) ≤
      flagSum X q₁ V b σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) *
        (sumFst G U A y (outer G θ) * sumSnd G U b y (outer G θ)) := by
  have hc : Cond X σ G A b y (outer G θ) := cond_join.1 ((surv_eq_iff hX.step.le _).1 hG).1
  set C : Vertex X.N → Finset (Fin n) := fun x =>
    strong X (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ)) b σ x with hC
  set V' := V.filter fun x => (C x).card < 2 * X.M₁ with hV'
  set W := V \ V' with hW
  have h1 := sum_meet_le (G := G) (PP := G.powerset) (q := ENNReal.ofReal q)
    (U₁ := fun S => U S (fstArm A (outer G θ)) A y) (U₂ := fun S => U S (sndArm y (outer G θ)) y b)
    (fun D hD => by
      rw [← ENNReal.ofReal_pow hq]
      exact (expansion_fst hU hc).2 D hD _ fun S => by rw [Finset.mem_filter, Finset.mem_powerset])
    (fun D hD => by
      rw [← ENNReal.ofReal_pow hq]
      exact (expansion_snd hU hc).2 D hD _ fun S => by rw [Finset.mem_filter, Finset.mem_powerset])
    (C := C) (K := X.K) W
    (fun x _ i hi => by rw [← hG]; exact strongMarked_subset_survivors hX.step.le x hi)
    (fun x _ => card_strong_le (NeZero.pos _) hX.side) fun x _ x' _ hne => strong_disjoint hne
  refine le_trans (Finset.sum_le_sum fun S₁ hS₁ => Finset.sum_le_sum fun S₂ hS₂ => ?_) (h1.trans ?_)
  · by_cases h2 : V ⊆ flag X G (S₁ ∪ S₂) A b y (outer G θ)
    · rw [if_pos h2, if_pos fun x hx => ?_]
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      exact exists_mem_of_flag hX hν (Finset.union_subset (Finset.mem_powerset.1 hS₁)
        (Finset.mem_powerset.1 hS₂)) hG (h2 hx1) fun h3 => hx2 (Finset.mem_filter.2 ⟨hx1, h3⟩)
    · rw [if_neg h2]; exact zero_le
  · refine mul_le_mul_left ?_ _
    have h3 : W.card = V.card - V'.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h4 : (2 * X.K * ENNReal.ofReal q) ^ W.card ≤ ENNReal.ofReal (q₁ ^ (V.card - V'.card)) := by
      have h5 : (2 * X.K * ENNReal.ofReal q : ℝ≥0∞) = ENNReal.ofReal (2 * X.K * q) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
      rw [h5, ← ENNReal.ofReal_pow (by positivity), h3]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hq₁ _)
    exact h4.trans (le_flagSum (Finset.filter_subset _ _) fun x hx => (Finset.mem_filter.1 hx).2)

end BoseGas2D.Gas.Survive
