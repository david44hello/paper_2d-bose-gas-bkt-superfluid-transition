-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FieldBoundStep
import BoseGas2D.Gas.FieldBoundScale
import BoseGas2D.Gas.LegsBasic

/-!
# The best constant of the field bound

The step is repeated, so that the constant of the first bound disappears. The two fields of the main
statements satisfy the hypotheses of the step.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.FieldBound

open Unfold

/-! ### The best constant -/

/-- A first bound, with a constant that may depend on everything. -/
theorem exists_hasField {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T u ρ : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hu : 0 < u) (hρ : 0 < ρ) (m k n : ℕ) [NeZero k] :
    ∃ G, 0 ≤ G ∧ HasField v L T u ρ m k n G := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  let g : Fin (n + 1) × Finset (Fin 2 → ZMod k) → ℝ := fun p =>
    |Real.log (fieldTrace v L T m p.1 (fun X => u * boxCount L k p.2 X) /
      fieldTrace v L T m p.1 0)| / (u / T * (ρ * p.2.card * (L / k) ^ 2))
  obtain ⟨G, hG⟩ := (finite_range g).bddAbove
  refine ⟨max G 0, le_max_right _ _, fun j hj B hB => ?_⟩
  have h1 : g (⟨j, by omega⟩, B) ≤ max G 0 := (hG ⟨_, rfl⟩).trans (le_max_left _ _)
  have hB' : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hX : 0 < u / T * (ρ * B.card * (L / k) ^ 2) := by positivity
  have hZ : 0 < fieldTrace v L T m j 0 := fieldTrace_pos hv hL hT m j (isPotential_const L j 0)
  have hZ1 : 0 < fieldTrace v L T m j (fun X => u * boxCount L k B X) :=
    fieldTrace_pos hv hL hT m j (isPotential_const_mul (isPotential_boxCount hL k B j) u)
  simp only [g] at h1
  rw [div_le_iff₀ hX] at h1
  rw [← div_le_iff₀ hZ, ← Real.log_le_iff_le_exp (div_pos hZ1 hZ)]
  exact (le_abs_self _).trans h1

theorem HasField.mono {v : ℝ → ℝ≥0∞} {L T u ρ G : ℝ} {m k n n' : ℕ} (h : HasField v L T u ρ m k n G)
    (hn : n' ≤ n) : HasField v L T u ρ m k n' G := fun j hj => h j (hj.trans hn)

/-- **The best constant.** The step `G ↦ C + G/2` leads to the constant `2C`. -/
theorem hasField_of_step {v : ℝ → ℝ≥0∞} {L T u ρ C G : ℝ} {m k n : ℕ} (hC : 0 ≤ C) (hG0 : 0 ≤ G)
    (hG : HasField v L T u ρ m k n G)
    (h : ∀ G, 0 ≤ G → HasField v L T u ρ m k n G → HasField v L T u ρ m k n (C + G / 2)) :
    HasField v L T u ρ m k n (2 * C) := by
  have h1 : ∀ r : ℕ, HasField v L T u ρ m k n (2 * C + (G - 2 * C) * (1 / 2) ^ r) := by
    intro r
    induction r with
    | zero => rwa [pow_zero, mul_one, add_sub_cancel]
    | succ r ih =>
      have h0 : (0 : ℝ) < (1 / 2) ^ r := by positivity
      have h3 : ((1 : ℝ) / 2) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 := h _ (by nlinarith) ih
      rwa [show C + (2 * C + (G - 2 * C) * (1 / 2) ^ r) / 2 =
        2 * C + (G - 2 * C) * (1 / 2) ^ (r + 1) by ring] at h2
  intro j hj B hB
  have h2 : Tendsto (fun r : ℕ => 2 * C + (G - 2 * C) * (1 / 2 : ℝ) ^ r) atTop (𝓝 (2 * C)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (G - 2 * C)
    simpa using this.const_add (2 * C)
  exact ge_of_tendsto' (((Real.continuous_exp.tendsto _).comp (h2.mul_const _)).mul_const _)
    fun r => h1 r j hj B hB

/-! ### The field on boxes -/

theorem boxCount_local (L : ℝ) {k i n : ℕ} (B : Finset (Fin 2 → ZMod k)) (e : Fin i → Fin n)
    (X : Fin n → Plane) (hX : ∀ a ∉ range e, boxOf L k (X a) ∉ B) :
    boxCount L k B X ≤ boxCount L k B (X ∘ e) := by
  classical
  unfold boxCount
  refine (Finset.card_le_card (t := (Finset.univ.filter fun a =>
    boxOf L k ((X ∘ e) a) ∈ B).image e) fun a ha => ?_).trans Finset.card_image_le
  have ha := (Finset.mem_filter.1 ha).2
  by_cases h : a ∈ range e
  · obtain ⟨b, rfl⟩ := h
    exact Finset.mem_image_of_mem e (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
  · exact absurd ha (hX a h)

theorem formEnergy_nonneg {v : ℝ → ℝ≥0∞} (L : ℝ) (m : ℕ) {n : ℕ} (f : (Fin n → Plane) → ℝ) :
    0 ≤ formEnergy L (energy v L m) f :=
  integral_nonneg fun X => add_nonneg (gradSq_nonneg f X)
    (mul_nonneg (energy_nonneg v L m X) (sq_nonneg _))

theorem boxCount_form {v : ℝ → ℝ≥0∞} {L w : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (m k : ℕ)
    (B : Finset (Fin 2 → ZMod k)) (i : ℕ) {f : (Fin i → Plane) → ℝ} (hf : IsNice L f) :
    ∫ X in cells (Fin i) L, w * boxCount L k B X * f X ^ 2 ≤
      4⁻¹ * formEnergy L (energy v L m) f + w * i * ∫ X in cells (Fin i) L, f X ^ 2 := by
  have h1 := formEnergy_nonneg (v := v) L m f
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun X => by positivity)
    ((hf.sq.integrableOn hL).const_mul _) (ae_of_all _ fun X => ?_)
  have h2 : (boxCount L k B X : ℝ) ≤ i := by
    unfold boxCount
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  simp only
  gcongr

/-! ### The field on close pairs -/

theorem nearCount_local {L r : ℝ} (hL : 0 < L) {k i n : ℕ} [NeZero k] (hr : r < L / k)
    (B : Finset (Fin 2 → ZMod k)) (e : Fin i → Fin n) (X : Fin n → Plane)
    (hX : ∀ a ∉ range e, boxOf L k (X a) ∉ boxNear 1 B) :
    nearCount L r k B X ≤ nearCount L r k B (X ∘ e) := by
  classical
  unfold nearCount
  refine (Finset.card_le_card (t := (Finset.univ.filter fun a => boxOf L k ((X ∘ e) a) ∈ B ∧
    ∃ a', a' ≠ a ∧ torusNorm L ((X ∘ e) a - (X ∘ e) a') ≤ r).image e) fun a ha => ?_).trans
      Finset.card_image_le
  obtain ⟨ha, a', hne, hd⟩ := (Finset.mem_filter.1 ha).2
  have h1 : a ∈ range e := by
    by_contra h
    exact hX a h (subset_boxNear 1 B ha)
  have h2 : a' ∈ range e := by
    by_contra h
    refine hX a' h (boxOf_mem_boxNear hL ha ?_)
    have h3 : torusNorm L (X a' - X a) = torusNorm L (X a - X a') := by
      rw [← neg_sub, torusNorm_neg]
    rw [h3]
    exact hd.trans_lt hr
  obtain ⟨b, rfl⟩ := h1
  obtain ⟨b', rfl⟩ := h2
  exact Finset.mem_image_of_mem e (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, b',
    fun h => hne (by rw [h]), hd⟩)

theorem nearCount_form {v : ℝ → ℝ≥0∞} {L r c' : ℝ} (hL : 0 < L) (hc' : 0 ≤ c') {m k k' i : ℕ}
    (hk' : 0 < k') (hr : r < 1 / 2 * (L / k')) (B : Finset (Fin 2 → ZMod k))
    (hloc : ∀ f : (Fin i → Plane) → ℝ, ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin i) L, c' * crowded L k' X * f X ^ 2 ≤
        ∫ X in cells (Fin i) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    {f : (Fin i → Plane) → ℝ} (hf : IsNice L f) :
    ∫ X in cells (Fin i) L, c' / 8 * nearCount L r k B X * f X ^ 2 ≤
      4⁻¹ * formEnergy L (energy v L m) f := by
  have hint : ∀ e : Fin 2 → Bool, IntegrableOn
      (fun X => c' / 8 * (crowded L k' (X + fun _ => halfShift L k' e) * f X ^ 2)) (cells (Fin i) L) :=
    fun e => (hf.sq.integrableOn_mul hL ((measurable_crowded L k' i).comp (by fun_prop))
      fun X => crowded_le L k' _).const_mul _
  have h1 : ∫ X in cells (Fin i) L, c' / 8 * nearCount L r k B X * f X ^ 2 ≤
      ∫ X in cells (Fin i) L, ∑ e : Fin 2 → Bool,
        c' / 8 * (crowded L k' (X + fun _ => halfShift L k' e) * f X ^ 2) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun X => by positivity)
      (integrable_finsetSum _ fun e _ => hint e) (ae_of_all _ fun X => ?_)
    have h2 : (nearCount L r k B X : ℝ) ≤
        ∑ e : Fin 2 → Bool, (crowded L k' (X + fun _ => halfShift L k' e) : ℝ) := by
      exact_mod_cast nearCount_le_sum_crowded hL hk' hr B X
    simp only
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    gcongr
  refine h1.trans ?_
  rw [integral_finsetSum _ fun e _ => hint e]
  calc _ ≤ ∑ _e : Fin 2 → Bool, 8⁻¹ * (2⁻¹ * formEnergy L (energy v L m) f) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have h2 := crowded_energy_le hL hloc hf (halfShift L k' e)
        rw [integral_const_mul]
        linarith
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ]
        simp
        ring

/-! ### The general statement -/

/-- **Fields that a quarter of the energy and the order `u` per particle can pay.** -/
theorem exists_general_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) : ∃ K : ℝ, 1 ≤ K ∧ ∀ Λ, 0 ≤ Λ →
    ∃ C ρ₁ : ℝ, 0 < C ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ (L : ℝ) (m n k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k))
        (W : ∀ i, (Fin i → Plane) → ℝ), L₁ ≤ L → 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 →
          K ≤ (L / k) ^ 2 * energyScale ρ → B.Nonempty → (∀ i, IsPotential L (W i)) →
          (∀ (i : ℕ) (e : Fin i → Fin n) (X : Fin n → Plane), Function.Injective e →
            (∀ a ∉ range e, boxOf L k (X a) ∉ B) → W n X ≤ W i (X ∘ e)) →
          (∀ (i : ℕ) (f : (Fin i → Plane) → ℝ), IsNice L f →
            ∫ X in cells (Fin i) L, W i X * f X ^ 2 ≤ 4⁻¹ * formEnergy L (energy v L m) f +
              Λ * energyScale ρ * i * ∫ X in cells (Fin i) L, f X ^ 2) →
          fieldTrace v L T m n (W n) ≤
            Real.exp (C * (energyScale ρ / T * (ρ * B.card * (L / k) ^ 2))) *
              fieldTrace v L T m n 0 := by
  obtain ⟨C₀, hC₀, hstep⟩ := exists_step hv
  obtain ⟨C₁, ρa, hC₁, hρa, h1⟩ := hstep 1 zero_le_one
  refine ⟨max 1 (50 * C₀), le_max_left _ _, fun Λ hΛ => ?_⟩
  obtain ⟨C₂, ρb, hC₂, hρb, h2⟩ := hstep Λ hΛ
  refine ⟨C₂ + C₁, min (Real.exp (-3)) (min ρa ρb), by positivity, by positivity,
    fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨hu, -, -⟩ := low_facts hρ (hρ1.trans_le (min_le_left _ _)) hT
  obtain ⟨La, hLa, h1⟩ := h1 ρ T hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  obtain ⟨Lb, hLb, h2⟩ := h2 ρ T hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  refine ⟨max La Lb, by positivity, fun L m n k _ B W hL hm hn hK hB hW hloc hform => ?_⟩
  have hL0 : 0 < L := hLa.trans_le ((le_max_left _ _).trans hL)
  have hK1 : 1 ≤ (L / k) ^ 2 * energyScale ρ := (le_max_left _ _).trans hK
  have hK2 : C₀ ≤ 1 / 50 * ((L / k) ^ 2 * energyScale ρ) := by
    linarith [(le_max_right 1 (50 * C₀)).trans hK]
  have hbest : HasField v L T (energyScale ρ) ρ m k n (2 * C₁) := by
    obtain ⟨G₀, hG₀, hG⟩ := exists_hasField hv.measurable hL0 hT.1 hu hρ m k n
    refine hasField_of_step hC₁.le hG₀ hG fun G hG0 hG j hj B hB => ?_
    have h3 := h1 L (1 / 50) G m j k B
      (fun i X => 1 * energyScale ρ * boxCount L k B X) ((le_max_left _ _).trans hL) hm
      (le_trans (by exact_mod_cast hj) hn) (by norm_num) (by norm_num) hK2 hK1 hB hG0 (hG.mono hj)
      (fun i => isPotential_const_mul (isPotential_boxCount hL0 k B i) _)
      (fun i e X _ hX => mul_le_mul_of_nonneg_left
        (by exact_mod_cast boxCount_local L B e X hX) (by positivity))
      (fun i f hf => boxCount_form hL0 (by positivity) m k B i hf)
    simp only [one_mul] at h3
    rwa [show C₁ + 25 * (1 / 50) * G = C₁ + G / 2 by ring] at h3
  have h4 := h2 L (1 / 50) (2 * C₁) m n k B W ((le_max_right _ _).trans hL) hm hn (by norm_num)
    (by norm_num) hK2 hK1 hB (by positivity) hbest hW hloc hform
  rwa [show C₂ + 25 * (1 / 50) * (2 * C₁) = C₂ + C₁ by ring] at h4

end BoseGas2D.Gas.FieldBound
