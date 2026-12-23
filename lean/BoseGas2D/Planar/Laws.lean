-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.State

/-!
# The law of the errors at a fixed mask

Symmetry, genericity, and summation by parts for the face tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

/-- The edges that start within distance `s` of `x`. -/
def edgeBall (x : Vertex n) (s : ℕ) : Set (Edge n) := {e | supDist e.1 x ≤ s}

variable {σ : ℝ} {ν : Edge n → Bool → Measure ℝ}

omit [NeZero n] in
lemma ErrorLaw.isProb (hν : ErrorLaw σ ν) (m : Mask n) (e : Edge n) :
    IsProbabilityMeasure (ν e (m e)) := hν.prob e (m e)

lemma ErrorLaw.isProbability (hν : ErrorLaw σ ν) (m : Mask n) :
    IsProbabilityMeasure (errorMeasure ν m) := by
  have := hν.isProb m
  unfold errorMeasure; infer_instance

lemma ErrorLaw.measurePreserving_neg (hν : ErrorLaw σ ν) (m : Mask n) :
    MeasurePreserving (fun ξ : Edge n → ℝ => -ξ) (errorMeasure ν m) (errorMeasure ν m) := by
  have := hν.isProb m
  exact measurePreserving_neg_pi fun e => hν.symm e (m e)

/-- Integrals of local functions only involve the local mask. -/
lemma ErrorLaw.integral_congr_mask (hν : ErrorLaw σ ν) {m m' : Mask n} {T : Set (Edge n)}
    (h : ∀ e ∈ T, m e = m' e) {F : (Edge n → ℝ) → ℝ} (hF : Measurable F) (hFT : DependsOn F T) :
    ∫ ξ, F ξ ∂(errorMeasure ν m) = ∫ ξ, F ξ ∂(errorMeasure ν m') := by
  have := hν.isProb m
  have := hν.isProb m'
  exact integral_congr_law (fun e he => by rw [h e he]) hF.stronglyMeasurable hFT

/-! ### Generic errors -/

private lemma countable_half : {s : ℝ | (s : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)}.Countable := by
  refine (countable_range fun q : ℤ => (1 / 2 : ℝ) + q).mono fun s hs => ?_
  have h : ((s - 1 / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]; exact hs
  obtain ⟨q, hq⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  refine ⟨q, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hq
  simp only
  linarith

private lemma ae_faceData_ne (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (m : Mask n) (x : Vertex n) :
    ∀ᵐ ξ ∂(errorMeasure ν m), faceData ξ x ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
  classical
  have hp := hν.isProb m
  have hP := hν.isProbability m
  set H : Set ℝ := {s : ℝ | (s : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)} with hH
  have hHc : H.Countable := countable_half
  have hHm : MeasurableSet H := hHc.measurableSet
  have h10 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨hn⟩
    exact one_ne_zero
  let e₀ : Edge n := (x, .east)
  let g : (Edge n → ℝ) → ℝ := fun ξ =>
    ξ ((x.1 + 1, x.2), .north) - ξ ((x.1, x.2 + 1), .east) - ξ (x, .north)
  have hg : Measurable g := by fun_prop
  have hf : Measurable fun ξ : Edge n → ℝ => ξ e₀ := measurable_pi_apply _
  have hind : IndepFun g (fun ξ : Edge n → ℝ => ξ e₀) (errorMeasure ν m) := by
    refine indepFun_of_dependsOn (S := {e₀}ᶜ) (T := {e₀}) (by simp [Set.disjoint_left]) hg hf ?_ ?_
    · intro ξ ξ' h
      simp only [g]
      rw [h _ (by simp [e₀]), h ((x.1, x.2 + 1), .east) (by simp [e₀, Prod.ext_iff, h10]),
        h _ (by simp [e₀])]
    · intro ξ ξ' h; exact h e₀ rfl
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hf.aemeasurable).1 hind
  set T : Set (ℝ × ℝ) := {q | q.1 + q.2 ∈ H} with hT
  have hTm : MeasurableSet T := (measurable_fst.add measurable_snd) hHm
  have hzero : (errorMeasure ν m) {ξ | g ξ + ξ e₀ ∈ H} = 0 := by
    have h₁ : {ξ : Edge n → ℝ | g ξ + ξ e₀ ∈ H} = (fun ξ => (g ξ, ξ e₀)) ⁻¹' T := rfl
    have : IsProbabilityMeasure ((errorMeasure ν m).map fun ξ => ξ e₀) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
    rw [h₁, ← Measure.map_apply (hg.prodMk hf) hTm, hmap, Measure.measure_prod_null hTm]
    refine Filter.Eventually.of_forall fun s => ?_
    have h₂ : (Prod.mk s ⁻¹' T).Countable := by
      have : Prod.mk s ⁻¹' T = (fun t => s + t) ⁻¹' H := rfl
      rw [this]
      exact hHc.preimage (add_right_injective s)
    have h₃ : ((errorMeasure ν m).map fun ξ => ξ e₀) = ν e₀ (m e₀) :=
      (measurePreserving_eval (fun e => ν e (m e)) e₀).map_eq
    simp only [Pi.zero_apply]
    rw [h₃]
    exact hν.density e₀ (m e₀) (h₂.measure_zero volume)
  rw [ae_iff]
  refine measure_mono_null (fun ξ hξ => ?_) hzero
  simp only [ne_eq, not_not, mem_setOf_eq] at hξ
  rw [faceData_eq_coe] at hξ
  have : g ξ + ξ e₀ = curl ξ x := by simp only [g, e₀, curl]; ring
  simp only [mem_setOf_eq, this]
  exact hξ

/-- Almost all errors are generic. -/
theorem ErrorLaw.ae_generic (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (m : Mask n) :
    ∀ᵐ ξ ∂(errorMeasure ν m), ξ ∈ Generic n := by
  have hp := hν.isProb m
  have h₁ : ∀ᵐ ξ ∂(errorMeasure ν m), ∀ x, faceData ξ x ≠ ((1 / 2 : ℝ) : UnitAddCircle) :=
    ae_all_iff.2 fun x => ae_faceData_ne hν hn m x
  have h₂ : ∀ᵐ ξ ∂(errorMeasure ν m), ∀ e : Edge n, |ξ e| ≤ 1 / 2 := by
    refine ae_all_iff.2 fun e => ?_
    rw [ae_iff]
    refine measure_mono_null (fun ξ hξ => ?_)
      (Measure.pi_eval_preimage_null (fun e => ν e (m e)) (hν.support e (m e)))
    simp only [mem_setOf_eq, abs_le, not_and_or, not_le] at hξ
    simp only [mem_preimage, Function.eval, mem_compl_iff, mem_Icc, not_and_or, not_le]
    rcases hξ with h | h
    · left; linarith
    · right; exact h
  filter_upwards [h₁, h₂] with ξ a b using ⟨a, b⟩

/-! ### Summation by parts -/

/-- The transpose of the curl. -/
def cocurl (h : Vertex n → ℝ) (e : Edge n) : ℝ :=
  match e.2 with
  | .east => h e.1 - h (e.1.1, e.1.2 - 1)
  | .north => h (e.1.1 - 1, e.1.2) - h e.1

lemma sum_edge {A : Type*} [AddCommMonoid A] (F : Edge n → A) :
    ∑ e, F e = (∑ x, F (x, .east)) + ∑ x, F (x, .north) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (Finset.univ : Finset Dir) = {.east, .north} from rfl]
  exact Finset.sum_pair (by simp)

theorem sum_mul_curl (h : Vertex n → ℝ) (E : Edge n → ℝ) :
    ∑ x, h x * curl E x = ∑ e, cocurl h e * E e := by
  have s₁ : ∑ x : Vertex n, h x * E ((x.1 + 1, x.2), .north) =
      ∑ x : Vertex n, h (x.1 - 1, x.2) * E (x, .north) :=
    Fintype.sum_equiv (Equiv.addRight ((1, 0) : Vertex n)) _ _ fun x => by simp [Prod.add_def]
  have s₂ : ∑ x : Vertex n, h x * E ((x.1, x.2 + 1), .east) =
      ∑ x : Vertex n, h (x.1, x.2 - 1) * E (x, .east) :=
    Fintype.sum_equiv (Equiv.addRight ((0, 1) : Vertex n)) _ _ fun x => by simp [Prod.add_def]
  rw [sum_edge]
  simp only [cocurl, curl, mul_sub, mul_add, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, s₁, s₂]
  ring

end BoseGas2D.Planar
