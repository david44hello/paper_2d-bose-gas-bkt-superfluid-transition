-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
import BoseGas2D.Gas.FieldBoundBoxes
import BoseGas2D.Gas.UnfoldLegs

/-!
# The bound for the flags is measurable

All tests for the arms are measurable functions of the arms and their ends.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.GridLower

open Planar (Vertex)

variable {γ : Type*} [MeasurableSpace γ] {v : ℝ → ℝ≥0∞} {n j : ℕ}

/-! ### Single tests -/

theorem measurableSet_confined (R : ℝ) {f : γ → Fin (j + 1) → Plane} (hf : Measurable f) :
    MeasurableSet {c | Confined R (f c)} := by
  simp only [Confined, ofPred_forall]
  exact .iInter fun k => measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_torusNorm_lt (L r : ℝ) {f g : γ → Plane} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {c | r < torusNorm L (f c - g c)} :=
  measurableSet_lt measurable_const ((Unfold.measurable_torusNorm L).comp (hf.sub hg))

theorem measurable_legEnergy_comp (hv : Measurable v) (L h : ℝ) (m : ℕ)
    {f g : γ → Fin (j + 1) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => legEnergy v L h m (f c) (g c) := by
  unfold legEnergy
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ => ?_) h
  exact ((hv.comp ((Unfold.measurable_torusNorm L).comp (by fun_prop))).min
    measurable_const).ennreal_toReal

/-- The integrand of the kernel of an arm. -/
theorem measurable_armIntegrand (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset (Fin n))
    {w : γ → Fin (j + 1) → Plane} {z : γ → Plane} {P : γ → Fin n → Fin (j + 1) → Plane}
    (hw : Measurable w) (hz : Measurable z) (hP : Measurable P)
    [∀ c, Decidable (Confined (10 * s) (w c))] :
    Measurable fun c => legKernel (heat h) (w c) (fun _ => z c) *
      if Confined (10 * s) (w c) then
        ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w c) (P c i))) else 0 := by
  refine (Unfold.measurable_legKernel_heat h hw (by fun_prop)).mul
    (Measurable.ite (measurableSet_confined _ hw) ?_ measurable_const)
  refine Finset.measurable_fun_prod _ fun i _ => ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (Measurable.neg ?_))
  exact measurable_legEnergy_comp hv L h m hw ((measurable_pi_apply i).comp hP)

/-- The kernel of an arm is a measurable function of its ends and of the other arms. -/
theorem measurable_armKernel (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset (Fin n))
    {a z : γ → Plane} {P : γ → Fin n → Fin (j + 1) → Plane} (ha : Measurable a) (hz : Measurable z)
    (hP : Measurable P) : Measurable fun c => armKernel v L h m s O (P c) (a c) (z c) := by
  classical
  have h1 : ∀ c, armKernel v L h m s O (P c) (a c) (z c) = ∫⁻ Q : Fin j → Plane,
      legKernel (heat h) (Fin.cons (a c) Q : Fin (j + 1) → Plane) (fun _ => z c) *
        if Confined (10 * s) (Fin.cons (a c) Q : Fin (j + 1) → Plane) then
          ∏ i ∈ O, ENNReal.ofReal
            (Real.exp (-legEnergy v L h m (Fin.cons (a c) Q : Fin (j + 1) → Plane) (P c i)))
        else 0 := fun c => by
    unfold armKernel armIntegral
    rw [Unfold.lintegral_startLegs (a c) j]
    exact measurable_armIntegrand hv L h m s O measurable_id measurable_const measurable_const
  simp_rw [h1]
  refine Measurable.lintegral_prod_right' (f := fun p : γ × (Fin j → Plane) =>
    legKernel (heat h) (Fin.cons (a p.1) p.2 : Fin (j + 1) → Plane) (fun _ => z p.1) *
      if Confined (10 * s) (Fin.cons (a p.1) p.2 : Fin (j + 1) → Plane) then
        ∏ i ∈ O, ENNReal.ofReal
          (Real.exp (-legEnergy v L h m (Fin.cons (a p.1) p.2 : Fin (j + 1) → Plane) (P p.1 i)))
      else 0) ?_
  exact measurable_armIntegrand hv L h m s O (Unfold.measurable_cons (ha.comp measurable_fst) measurable_snd)
    (hz.comp measurable_fst) (hP.comp measurable_fst)

/-- The tests of a middle point. -/
theorem measurableSet_passesTests (hv : Measurable v) (L h : ℝ) (m : ℕ) (s r₀ : ℝ)
    (O : Finset (Fin n)) (i : Fin n) {P Q : γ → Fin n → Fin (j + 1) → Plane} {b : γ → Fin n → Plane}
    {z : γ → Plane} (hP : Measurable P) (hQ : Measurable Q) (hb : Measurable b) (hz : Measurable z) :
    MeasurableSet {c | PassesTests v L h m s r₀ (P c) (Q c) (b c) O i (z c)} := by
  have h1 : {c | PassesTests v L h m s r₀ (P c) (Q c) (b c) O i (z c)} =
      {c | ‖z c - P c i 0‖ ≤ 6 * s} ∩ {c | ‖b c i - z c‖ ≤ 6 * s} ∩
      {c | ∀ i' ∈ O, r₀ < torusNorm L (z c - Q c i' 0)} ∩
      {c | ENNReal.ofReal (heat ((j + 1) * h) (z c - P c i 0) / 2) ≤
        armKernel v L h m s O (P c) (P c i 0) (z c)} ∩
      {c | ENNReal.ofReal (heat ((j + 1) * h) (b c i - z c) / 2) ≤
        armKernel v L h m s O (Q c) (z c) (b c i)} := by
    ext c
    exact ⟨fun H => ⟨⟨⟨⟨H.near_start, H.near_end⟩, H.separated⟩, H.first⟩, H.second⟩,
      fun H => ⟨H.1.1.1.1, H.1.1.1.2, H.1.1.2, H.1.2, H.2⟩⟩
  have hheat : ∀ {f : γ → Plane}, Measurable f →
      Measurable fun c => ENNReal.ofReal (heat ((j + 1) * h) (f c) / 2) := fun hf => by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
    unfold heat
    fun_prop
  rw [h1]
  refine (((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurableSet_le (by fun_prop) measurable_const
  · simp only [ofPred_forall]
    exact .iInter fun i' => .iInter fun _ => measurableSet_torusNorm_lt L r₀ hz (by fun_prop)
  · exact measurableSet_le (hheat (by fun_prop)) (measurable_armKernel hv L h m s O (by fun_prop) hz hP)
  · exact measurableSet_le (hheat (by fun_prop)) (measurable_armKernel hv L h m s O hz (by fun_prop) hQ)

theorem measurable_squareOf (s : ℝ) : Measurable (squareOf s) := by
  unfold squareOf
  exact measurable_pi_iff.2 fun l => Int.measurable_floor.comp (by fun_prop)

theorem measurableSet_mem_planeBox (s : ℝ) (q : Fin 2 → ℤ) {x z : γ → Plane} (hx : Measurable x)
    (hz : Measurable z) : MeasurableSet {c | z c ∈ planeBox s (squareOf s (x c) + q)} := by
  have h2 : ∀ l, Measurable fun c => ((squareOf s (x c) + q) l : ℝ) := fun l => by
    have : Measurable fun a : Fin 2 → ℤ => (((a + q) l : ℤ) : ℝ) := measurable_of_countable _
    exact this.comp ((measurable_squareOf s).comp hx)
  have h1 : {c | z c ∈ planeBox s (squareOf s (x c) + q)} =
      ⋂ l, {c | s * ((squareOf s (x c) + q) l : ℝ) ≤ z c l} ∩
        {c | z c l < s * ((squareOf s (x c) + q) l + 1 : ℝ)} := by
    ext c
    simp only [planeBox, mem_ofPred_eq, mem_Ico, mem_iInter, mem_inter_iff]
  rw [h1]
  exact .iInter fun l => (measurableSet_le ((h2 l).const_mul s) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (((h2 l).add_const 1).const_mul s))

/-- Strongly good legs. -/
theorem measurableSet_isStrong (hv : Measurable v) (L h : ℝ) (m : ℕ) (s r₀ ν : ℝ) (i : Fin n)
    {P Q : γ → Fin n → Fin (j + 1) → Plane} {b : γ → Fin n → Plane} (hP : Measurable P)
    (hQ : Measurable Q) (hb : Measurable b) :
    MeasurableSet {c | IsStrong v L h m s r₀ ν (P c) (Q c) (b c) i} := by
  have h1 : {c | IsStrong v L h m s r₀ ν (P c) (Q c) (b c) i} =
      (({c | Confined (10 * s) (P c i)} ∩ {c | Confined (10 * s) (Q c i)}) ∩
      {c | ∀ i', i' ≠ i → r₀ < torusNorm L (P c i 0 - P c i' 0) ∧ r₀ < torusNorm L (b c i - b c i')}) ∩
      {c | PassesTests v L h m s r₀ (P c) (Q c) (b c) (Finset.univ.erase i) i (Q c i 0)} ∩
      {c | ∀ (d : Planar.Dir) (e : Bool), ENNReal.ofReal ((1 - ν) * s ^ 2) ≤
        volume {z | z ∈ planeBox s (squareOf s (P c i 0) + cellStep d e) ∧
          PassesTests v L h m s r₀ (P c) (Q c) (b c) (Finset.univ.erase i) i z}} := by
    ext c
    exact ⟨fun H => ⟨⟨⟨H.confined, H.separated⟩, H.passes⟩, H.supply⟩,
      fun H => ⟨H.1.1.1, H.1.1.2, H.1.2, H.2⟩⟩
  rw [h1]
  refine ((((measurableSet_confined _ (by fun_prop)).inter
    (measurableSet_confined _ (by fun_prop))).inter ?_).inter
      (measurableSet_passesTests hv L h m s r₀ _ i hP hQ hb (by fun_prop))).inter ?_
  · simp only [ofPred_forall]
    exact .iInter fun i' => .iInter fun _ => (measurableSet_torusNorm_lt L r₀ (by fun_prop)
      (by fun_prop)).inter (measurableSet_torusNorm_lt L r₀ (by fun_prop) (by fun_prop))
  · simp only [ofPred_forall]
    refine .iInter fun d => .iInter fun e => measurableSet_le measurable_const ?_
    have h2 : MeasurableSet {p : γ × Plane |
        p.2 ∈ planeBox s (squareOf s (P p.1 i 0) + cellStep d e) ∧
          PassesTests v L h m s r₀ (P p.1) (Q p.1) (b p.1) (Finset.univ.erase i) i p.2} :=
      (measurableSet_mem_planeBox s _ (x := fun p : γ × Plane => P p.1 i 0) (by fun_prop)
        measurable_snd).inter (measurableSet_passesTests hv L h m s r₀ _ i (hP.comp measurable_fst)
          (hQ.comp measurable_fst) (hb.comp measurable_fst) measurable_snd)
    exact measurable_measure_prodMk_left h2

/-! ### Counts -/

theorem measurable_card_filter {ι : Type*} (σ : Finset ι) {p : γ → ι → Prop}
    {_ : ∀ c i, Decidable (p c i)}
    (hp : ∀ i, MeasurableSet {c | p c i}) : Measurable fun c => (σ.filter (p c)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (hp i) measurable_const measurable_const

theorem measurableSet_isCapped (L s : ℝ) (K : ℕ) (σ : Finset (Fin n)) (i : Fin n)
    {A b : γ → Fin n → Plane} (hA : Measurable A) (hb : Measurable b) :
    MeasurableSet {c | IsCapped L s K (A c) (b c) σ i} := by
  classical
  have h1 : ∀ {f : γ → Fin n → Plane}, Measurable f → MeasurableSet
      {c | (σ.filter fun i' => torusNorm L (f c i - f c i') ≤ 50 * s).card ≤ K} := fun {f} hf => by
    refine measurableSet_le (measurable_card_filter σ fun i' => ?_) measurable_const
    exact measurableSet_le ((Unfold.measurable_torusNorm L).comp (by fun_prop)) measurable_const
  unfold IsCapped
  have h2 := (h1 hA).inter (h1 hb)
  convert! h2

/-- The bound for the flags is measurable. -/
theorem measurable_flagBound (hv : Measurable v) (N : ℕ) (s h r₀ ν α q₁ : ℝ) (m K M₁ : ℕ)
    (V : Finset (Vertex N)) {P Q : γ → Fin n → Fin (j + 1) → Plane} {b : γ → Fin n → Plane}
    (hP : Measurable P) (hQ : Measurable Q) (hb : Measurable b) :
    Measurable fun c => flagBound v N s h r₀ ν α q₁ m K M₁ V (P c) (Q c) (b c) := by
  classical
  unfold flagBound
  refine Finset.measurable_fun_sum _ fun σ _ => Measurable.const_mul
    (Finset.measurable_fun_sum _ fun V' _ => Measurable.ite ?_ measurable_const measurable_const) _
  have h1 : ∀ p : γ → Vertex N → Prop, {c | ∀ x ∈ V', p c x} = ⋂ x ∈ V', {c | p c x} := fun p => by
    ext c
    simp
  rw [h1]
  refine V'.measurableSet_biInter fun x _ => measurableSet_lt ?_ measurable_const
  unfold strongMarked
  refine measurable_card_filter (γ := γ) σ fun i => ?_
  have h2 : MeasurableSet {c | boxOf (N * s) N (P c i 0) = vertexBox x} :=
    (FieldBound.measurableSet_boxOf (N * s) N {vertexBox x}).preimage
      (by fun_prop : Measurable fun c => P c i 0)
  have h3 : MeasurableSet {c | IsStrong v (N * s) h m s r₀ ν (P c) (Q c) (b c) i} :=
    measurableSet_isStrong hv _ h m s r₀ ν i hP hQ hb
  have h4 : MeasurableSet {c | IsCapped (N * s) s K (fun i => P c i 0) (b c) σ i} :=
    measurableSet_isCapped _ s K σ i (by fun_prop) hb
  exact h2.inter (h3.inter h4)

/-- The same as a function on the product space. -/
theorem measurable_flagBound_prod (hv : Measurable v) (N : ℕ) (s h r₀ ν α q₁ : ℝ) (m K M₁ : ℕ)
    (V : Finset (Vertex N)) :
    Measurable fun x : (Fin n → Fin (j + 1) → Plane) × (Fin n → Fin (j + 1) → Plane) ×
      (Fin n → Plane) => flagBound v N s h r₀ ν α q₁ m K M₁ V x.1 x.2.1 x.2.2 :=
  measurable_flagBound (P := fun x : (Fin n → Fin (j + 1) → Plane) ×
      (Fin n → Fin (j + 1) → Plane) × (Fin n → Plane) => x.1) (Q := fun x => x.2.1)
    (b := fun x => x.2.2) hv N s h r₀ ν α q₁ m K M₁ V (by fun_prop) (by fun_prop) (by fun_prop)

end BoseGas2D.Gas.GridLower
