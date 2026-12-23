-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.RareArmsBound
public import BoseGas2D.Gas.RareArmsBoxes
public import BoseGas2D.Gas.TrialBasic

/-!
# Partition functions with a sum of fields

A sum of fields on regions, with weights that add up to at most one, is treated with Hölder's inequality.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open LoopBounds

/-- Fields of one position that are admitted. -/
structure IsField (L : ℝ) (w : Plane → ℝ) : Prop where
  measurable : Measurable w
  bounded : ∃ B, ∀ x, |w x| ≤ B
  periodic : ∀ x (u : Fin 2 → ℤ), w (x + period L u) = w x

/-- The energy of `n` particles in the attractive field `w`. -/
def fieldEnergy (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (w : Plane → ℝ) (X : Fin n → Plane) : ℝ :=
  energy v L m X - ∑ i, w (X i)

theorem isPotential_fieldEnergy {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L : ℝ} (m n : ℕ)
    {w : Plane → ℝ} (hw : IsField L w) :
    IsPotential L (fieldEnergy v L m w : (Fin n → Plane) → ℝ) where
  measurable := (Limit.measurable_energy hv L m).sub
    (Finset.measurable_fun_sum _ fun i _ => hw.measurable.comp (measurable_pi_apply i))
  bounded := by
    obtain ⟨B, hB⟩ := Limit.exists_energy_le (ι := Fin n) v L m
    obtain ⟨B', hB'⟩ := hw.bounded
    refine ⟨B + ∑ _i : Fin n, B', fun X => ?_⟩
    refine (abs_sub _ _).trans (add_le_add (hB X) ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    exact Finset.sum_le_sum fun i _ => hB' _
  periodic X u := by
    unfold fieldEnergy energy
    simp_rw [hw.periodic]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have h1 : X i + period L (u i) - (X k + period L (u k)) =
        X i - X k + period L (u i - u k) := by rw [Unfold.period_sub]; abel
    rw [h1, Unfold.torusNorm_add_period]
  symm π X := by
    unfold fieldEnergy
    congr 1
    · exact pairSum_comp (E := fun x y => (min (v (torusNorm L (x - y))) m).toReal) π X
    · exact Equiv.sum_comp π fun i => w (X i)

theorem isField_zero (L : ℝ) : IsField L fun _ => 0 :=
  ⟨measurable_const, ⟨0, by simp⟩, fun _ _ => rfl⟩

open Classical in
/-- The field of strength `g` on a set of boxes. -/
def boxField (L : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) (g : ℝ) (x : Plane) : ℝ :=
  g * if boxOf L k x ∈ B then 1 else 0

theorem isField_boxField {L : ℝ} (hL : 0 < L) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) (g : ℝ) :
    IsField L (boxField L k B g) where
  measurable := by
    classical
    unfold boxField
    exact (Measurable.ite (measurableSet_boxOf L k B) measurable_const measurable_const).const_mul _
  bounded := ⟨|g|, fun x => by unfold boxField; split_ifs <;> simp⟩
  periodic x u := by unfold boxField; rw [boxOf_add_period hL]

theorem IsField.sum {L : ℝ} {ι : Type*} (s : Finset ι) {w : ι → Plane → ℝ} (θ : ι → ℝ)
    (hw : ∀ i, IsField L (w i)) : IsField L fun x => ∑ i ∈ s, θ i * w i x where
  measurable := Finset.measurable_fun_sum _ fun i _ => (hw i).measurable.const_mul _
  bounded := by
    choose B hB using fun i => (hw i).bounded
    refine ⟨∑ i ∈ s, |θ i| * B i, fun x => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB i x) (abs_nonneg _)
  periodic x u := Finset.sum_congr rfl fun i _ => by rw [(hw i).periodic]

theorem boseTrace_zero_field (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n : ℕ) :
    boseTrace L n (fieldEnergy v L m fun _ => 0) (1 / T) = fieldTrace v L T m n 0 := by
  unfold fieldTrace fieldEnergy
  simp

theorem boseTrace_boxField (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n k : ℕ) (B : Finset (Fin 2 → ZMod k))
    (g : ℝ) : boseTrace L n (fieldEnergy v L m (boxField L k B g)) (1 / T) =
      fieldTrace v L T m n fun X => g * boxCount L k B X := by
  classical
  unfold fieldTrace
  congr 1
  funext X
  have h1 : (boxCount L k B X : ℝ) = ∑ i, if boxOf L k (X i) ∈ B then (1 : ℝ) else 0 := by
    unfold boxCount
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by congr
  beta_reduce
  rw [h1]
  unfold fieldEnergy boxField
  rw [← Finset.mul_sum]

/-- **Hölder's inequality** for a sum of fields on regions. -/
theorem boseTrace_fields_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n k : ℕ) {D : ℕ} (Ω : Fin D → Finset (Fin 2 → ZMod k)) (g : ℝ) {θ : Fin D → ℝ}
    (hθ : ∀ d, 0 ≤ θ d) (hθ1 : ∑ d, θ d ≤ 1) {E : Fin D → ℝ}
    (hE : ∀ d, fieldTrace v L T m n (fun X => g * boxCount L k (Ω d) X) ≤
      Real.exp (E d) * fieldTrace v L T m n 0) :
    boseTrace L n (fieldEnergy v L m fun x => ∑ d, θ d * boxField L k (Ω d) g x) (1 / T) ≤
      Real.exp (∑ d, θ d * E d) * fieldTrace v L T m n 0 := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  set Z := fieldTrace v L T m n 0 with hZ
  have hZ0 : 0 < Z := by
    rw [hZ, ← boseTrace_zero_field]
    exact boseTrace_pos hL (isPotential_fieldEnergy hv m n (isField_zero L)) ht
  let w : Option (Fin D) → Plane → ℝ := fun a => a.elim (fun _ => 0) fun d => boxField L k (Ω d) g
  let Θ : Option (Fin D) → ℝ := fun a => a.elim (1 - ∑ d, θ d) θ
  have hw : ∀ a, IsField L (w a) := by
    rintro (_ | d)
    · exact isField_zero L
    · exact isField_boxField hL k (Ω d) g
  have hΘ0 : ∀ a, 0 ≤ Θ a := by
    rintro (_ | d)
    · exact sub_nonneg.2 hθ1
    · exact hθ d
  have hΘ1 : ∑ a, Θ a = 1 := by simp [Θ, Fintype.sum_option]
  have h1 := boseTrace_convex hL (U := fun a => (fieldEnergy v L m (w a) : (Fin n → Plane) → ℝ))
    (fun a => isPotential_fieldEnergy hv m n (hw a)) ht hΘ0 hΘ1
  have h2 : (fun X : Fin n → Plane => ∑ a, Θ a * fieldEnergy v L m (w a) X) =
      fieldEnergy v L m fun x => ∑ d, θ d * boxField L k (Ω d) g x := by
    funext X
    unfold fieldEnergy
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hΘ1, one_mul]
    congr 1
    rw [Fintype.sum_option]
    simp only [Θ, w, Option.elim, Finset.sum_const_zero, mul_zero, zero_add]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : ∀ a, boseTrace L n (fieldEnergy v L m (w a) : (Fin n → Plane) → ℝ) (1 / T) ≤
      Real.exp (a.elim 0 E) * Z := by
    rintro (_ | d)
    · simp only [Option.elim, Real.exp_zero, one_mul, w]
      exact (boseTrace_zero_field v L T m n).le
    · simp only [Option.elim, w]
      rw [boseTrace_boxField]
      exact hE d
  calc ∏ a, boseTrace L n (fieldEnergy v L m (w a) : (Fin n → Plane) → ℝ) (1 / T) ^ Θ a
      ≤ ∏ a : Option (Fin D), (Real.exp (a.elim 0 E) * Z) ^ Θ a := by
        refine Finset.prod_le_prod₀ (fun a _ => Real.rpow_nonneg ?_ _) fun a _ => ?_
        · exact (boseTrace_pos hL (isPotential_fieldEnergy hv m n (hw a)) ht).le
        · exact Real.rpow_le_rpow (boseTrace_pos hL (isPotential_fieldEnergy hv m n (hw a)) ht).le
            (h3 a) (hΘ0 a)
    _ = ∏ a : Option (Fin D), Real.exp (Θ a * a.elim 0 E) * Z ^ Θ a := by
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Real.mul_rpow (Real.exp_pos _).le hZ0.le, ← Real.exp_mul, mul_comm (a.elim 0 E)]
    _ = _ := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.rpow_sum_of_pos hZ0, hΘ1, Real.rpow_one,
          Fintype.sum_option]
        simp [Θ]

/-! ### The time grid -/

theorem gridPart_eq_fieldGrid {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m j n : ℕ) :
    gridPart v L T m j n = fieldGrid L (1 / T) (fieldEnergy v L m fun _ => 0 : (Fin n → Plane) → ℝ) j := by
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  unfold gridPart fieldGrid
  rw [Unfold.part_planeLegs_eq v hv hL hh]
  unfold part fieldEnergy
  simp_rw [Unfold.pairSum_legEnergy]
  simp

theorem tendsto_gridPart {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) : Tendsto (fun j => gridPart v L T m j n) atTop
      (𝓝 (ENNReal.ofReal (fieldTrace v L T m n 0))) := by
  simp_rw [gridPart_eq_fieldGrid hv hL hT, ← boseTrace_zero_field]
  exact tendsto_fieldGrid hL (isPotential_fieldEnergy hv m n (isField_zero L)) (one_div_pos.2 hT)

/-- A product of factors close to one. -/
theorem prod_one_add_le {ι : Type*} (s : Finset ι) {y : ι → ℝ≥0∞} {S : ℝ} (hS : 0 ≤ S)
    (h : ∑ i ∈ s, y i ≤ ENNReal.ofReal S) : ∏ i ∈ s, (1 + y i) ≤ ENNReal.ofReal (Real.exp S) := by
  have hy : ∀ i ∈ s, y i ≠ ∞ := fun i hi =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Finset.single_le_sum (fun _ _ => zero_le) hi).trans h)
  calc ∏ i ∈ s, (1 + y i) ≤ ∏ i ∈ s, ENNReal.ofReal (Real.exp (y i).toReal) := by
        refine Finset.prod_le_prod fun i hi => ?_
        calc 1 + y i = ENNReal.ofReal (1 + (y i).toReal) := by
              rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
                ENNReal.ofReal_toReal (hy i hi)]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by
              have := Real.add_one_le_exp (y i).toReal; linarith)
    _ = ENNReal.ofReal (Real.exp (∑ i ∈ s, (y i).toReal)) := by
        rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        rw [← ENNReal.toReal_sum hy]
        exact ENNReal.toReal_le_of_le_ofReal hS h

end BoseGas2D.Gas.RareArms
