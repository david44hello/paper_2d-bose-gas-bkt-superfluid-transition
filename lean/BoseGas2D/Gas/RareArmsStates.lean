-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsBoxes
public import BoseGas2D.Gas.RareArmsBound

/-!
# The states of a waiting particle

A state consists of the number `d` of a region and of two fine boxes in this region, the one that the
particle leaves and the one to which it returns. The amplitudes and the decay rates depend on the
distance of the boxes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open LoopBounds

/-- The number of a region and two boxes. -/
def WaitState (D k : ℕ) : Type := Fin D × (Fin 2 → ZMod k) × (Fin 2 → ZMod k)

instance (D k : ℕ) [NeZero k] : Fintype (WaitState D k) :=
  inferInstanceAs (Fintype (Fin D × (Fin 2 → ZMod k) × (Fin 2 → ZMod k)))

instance (D k : ℕ) : DecidableEq (WaitState D k) :=
  inferInstanceAs (DecidableEq (Fin D × (Fin 2 → ZMod k) × (Fin 2 → ZMod k)))

instance (D k : ℕ) : MeasurableSpace (WaitState D k) := ⊤

instance (D k : ℕ) : DiscreteMeasurableSpace (WaitState D k) := ⟨fun _ => trivial⟩

theorem sum_waitState {D k : ℕ} [NeZero k] {β : Type*} [AddCommMonoid β] (f : WaitState D k → β) :
    ∑ s, f s = ∑ d, ∑ c, ∑ c', f (d, c, c') :=
  (Fintype.sum_prod_type fun s : Fin D × (Fin 2 → ZMod k) × (Fin 2 → ZMod k) => (f s : β)).trans
    (Finset.sum_congr rfl fun d _ => Fintype.sum_prod_type
      fun s : (Fin 2 → ZMod k) × (Fin 2 → ZMod k) => (f (d, s) : β))

variable {D k M : ℕ} (Ω : Fin D → Finset (Fin 2 → ZMod k)) (L h τ C : ℝ) (b : Fin D → ℝ)

/-- Both boxes lie in the region. -/
def Admitted (s : WaitState D (k * M)) : Prop :=
  (fun i => coarse k M (s.2.1 i)) ∈ Ω s.1 ∧ (fun i => coarse k M (s.2.2 i)) ∈ Ω s.1

/-- The decay rate. -/
def rate (s : WaitState D (k * M)) : ℝ := (b s.1 / 20 + Real.log (boxDist s.2.1 s.2.2)) / τ

/-- The amplitude. -/
def ampl (s : WaitState D (k * M)) : ℝ :=
  √(C / τ ^ 3) * Real.exp (-(7 * b s.1 / 8)) * (boxDist s.2.1 s.2.2)⁻¹

open Classical in
/-- The indicator functions of the two boxes. -/
def boxInd (s : WaitState D (k * M)) (x : Plane) : ℝ≥0∞ :=
  (if boxOf L (k * M) x = s.2.1 then 1 else 0) + if boxOf L (k * M) x = s.2.2 then 1 else 0

open Classical in
/-- The amplitude to go to the state `s` in one step. -/
def stateG (s : WaitState D (k * M)) (x : Plane) : ℝ≥0∞ :=
  if Admitted Ω s then ENNReal.ofReal (h * ampl τ C b s) * boxInd L s x else 0

open Classical in
/-- The root of the weight for one step in the state, with the rate multiplied by `q`. -/
def stateC (q : ℝ) (s : WaitState D (k * M)) : ℝ≥0∞ :=
  if Admitted Ω s then ENNReal.ofReal (Real.exp (-(h * rate τ b s * q / 2))) else 0

open Classical in
/-- The weights in the completion of the square. -/
def stateR (s : WaitState D (k * M)) : ℝ≥0∞ :=
  if Admitted Ω s then ENNReal.ofReal √(16 * τ * ampl τ C b s / rate τ b s) else 1

variable (M) in
open Classical in
/-- The field after the completion of the square. -/
def stateW [NeZero (k * M)] (x : Plane) : ℝ≥0∞ :=
  ∑ s : WaitState D (k * M), if Admitted Ω s then
    ENNReal.ofReal (16 * τ * ampl τ C b s ^ 2 / rate τ b s) * boxInd L s x else 0

section Basic

variable {Ω L h τ C b}

theorem boxDist_pos {k : ℕ} (c c' : Fin 2 → ZMod k) : 0 < boxDist c c' :=
  zero_lt_one.trans_le (one_le_boxDist c c')

theorem rate_pos (hτ : 0 < τ) (hb : ∀ d, 1 ≤ b d) (s : WaitState D (k * M)) : 0 < rate τ b s := by
  unfold rate
  have h1 := Real.log_nonneg (one_le_boxDist s.2.1 s.2.2)
  have h2 := hb s.1
  positivity

theorem ampl_pos (hτ : 0 < τ) (hC : 0 < C) (s : WaitState D (k * M)) : 0 < ampl τ C b s := by
  unfold ampl
  have h1 := boxDist_pos s.2.1 s.2.2
  positivity

theorem ampl_sq (hτ : 0 < τ) (hC : 0 < C) (s : WaitState D (k * M)) :
    ampl τ C b s ^ 2 = C / τ ^ 3 * Real.exp (-(7 * b s.1 / 4)) * (boxDist s.2.1 s.2.2 ^ 2)⁻¹ := by
  unfold ampl
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, inv_pow]
  congr 3
  push_cast
  ring

theorem measurable_boxInd (s : WaitState D (k * M)) : Measurable (boxInd L s) := by
  classical
  unfold boxInd
  exact (Measurable.ite (measurableSet_boxOf L (k * M) {s.2.1}) measurable_const
    measurable_const).add (Measurable.ite (measurableSet_boxOf L (k * M) {s.2.2}) measurable_const
      measurable_const)

theorem boxInd_le (s : WaitState D (k * M)) (x : Plane) : boxInd L s x ≤ 2 := by
  classical
  unfold boxInd
  calc _ ≤ (1 : ℝ≥0∞) + 1 := by gcongr <;> split_ifs <;> simp
    _ = 2 := one_add_one_eq_two

theorem periodic_boxInd (hL : 0 < L) (s : WaitState D (k * M)) : Periodic L (boxInd L s) := by
  intro u x
  unfold boxInd
  rw [boxOf_add_period hL]

theorem lintegral_boxInd_le (hL : 0 < L) (hkM : 0 < k * M) (s : WaitState D (k * M)) :
    ∫⁻ x in cell L, boxInd L s x ≤ 2 * ENNReal.ofReal ((L / (k * M : ℕ)) ^ 2) := by
  classical
  unfold boxInd
  have h1 : ∀ c : Fin 2 → ZMod (k * M),
      ∫⁻ x in cell L, (if boxOf L (k * M) x = c then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal ((L / (k * M : ℕ)) ^ 2) := by
    intro c
    have hm : MeasurableSet {x : Plane | boxOf L (k * M) x = c} := measurableSet_boxOf L (k * M) {c}
    calc ∫⁻ x in cell L, (if boxOf L (k * M) x = c then (1 : ℝ≥0∞) else 0)
        = ∫⁻ x in cell L, {x : Plane | boxOf L (k * M) x = c}.indicator 1 x := by
          refine lintegral_congr fun x => ?_
          by_cases hx : boxOf L (k * M) x = c <;> simp [hx, indicator]
      _ = _ := lintegral_indicator_one hm
      _ ≤ _ := volume_box_le hL hkM c
  have hm1 : Measurable fun x : Plane => if boxOf L (k * M) x = s.2.1 then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite (measurableSet_boxOf L (k * M) {s.2.1}) measurable_const measurable_const
  rw [lintegral_add_left hm1, two_mul]
  exact add_le_add (h1 _) (h1 _)

theorem measurable_stateG (s : WaitState D (k * M)) : Measurable (stateG Ω L h τ C b s) := by
  unfold stateG
  split_ifs
  · exact (measurable_boxInd s).const_mul _
  · exact measurable_const

theorem periodic_stateG (hL : 0 < L) (s : WaitState D (k * M)) :
    Periodic L (stateG Ω L h τ C b s) := by
  intro u x
  unfold stateG
  rw [periodic_boxInd hL s u x]

theorem stateC_le_one (hh : 0 ≤ h) (hτ : 0 < τ) (hb : ∀ d, 1 ≤ b d) {q : ℝ} (hq : 0 ≤ q)
    (s : WaitState D (k * M)) : stateC Ω h τ b q s ≤ 1 := by
  unfold stateC
  split_ifs
  · refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
    have := (rate_pos hτ hb s).le
    positivity
  · exact zero_le_one

theorem stateC_pow (q : ℝ) (s : WaitState D (k * M)) (hs : Admitted Ω s) (n : ℕ) :
    stateC Ω h τ b q s ^ n = ENNReal.ofReal (Real.exp (-(n * (h * rate τ b s * q / 2)))) := by
  unfold stateC
  rw [ite_eq_left hs, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  ring

theorem stateR_mul_inv (hτ : 0 < τ) (hC : 0 < C) (hb : ∀ d, 1 ≤ b d) (s : WaitState D (k * M)) :
    stateR Ω τ C b s * (stateR Ω τ C b s)⁻¹ = 1 := by
  unfold stateR
  split_ifs
  · have h1 : 0 < 16 * τ * ampl τ C b s / rate τ b s := by
      have := ampl_pos (b := b) hτ hC s
      have := rate_pos hτ hb s
      positivity
    exact ENNReal.mul_inv_cancel (by simpa using h1) ENNReal.ofReal_ne_top
  · simp

theorem sum_stateR [NeZero (k * M)] (hh : 0 ≤ h) (hτ : 0 < τ) (hC : 0 < C) (hb : ∀ d, 1 ≤ b d)
    (x : Plane) : ∑ s : WaitState D (k * M), stateR Ω τ C b s ^ 2 * stateG Ω L h τ C b s x =
      ENNReal.ofReal h * stateW M Ω L τ C b x := by
  unfold stateW
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold stateR stateG
  split_ifs
  · have h1 := ampl_pos (b := b) hτ hC s
    have h2 := rate_pos hτ hb s
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), ← mul_assoc,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hh]
    congr 2
    field_simp
  · simp

end Basic

/-! ### The conditions for the decoupling -/

theorem exp_gap {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x) + x / 4 ≤ Real.exp (-(x / 2)) := by
  set a := Real.exp (-(x / 2)) with ha
  have h1 : Real.exp (-x) = a * a := by rw [ha, ← Real.exp_add]; congr 1; ring
  have h2 : 1 - x / 2 ≤ a := by have := Real.add_one_le_exp (-(x / 2)); linarith
  have h3 : a * (1 + x / 2) ≤ 1 := by
    have h4 : 1 + x / 2 ≤ Real.exp (x / 2) := by have := Real.add_one_le_exp (x / 2); linarith
    calc a * (1 + x / 2) ≤ a * Real.exp (x / 2) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = 1 := by rw [ha, ← Real.exp_add]; simp
  rw [h1]
  nlinarith [mul_nonneg hx (sub_nonneg.2 h2), mul_nonneg hx hx]

variable {Ω L h τ C b}

theorem state_condition [NeZero (k * M)] (hL : 0 < L) (hh : 0 < h) (hτ : 0 < τ) (hC : 0 < C)
    (hb : ∀ d, 1 ≤ b d) (hl : (L / (k * M : ℕ)) ^ 2 ≤ τ)
    (h1 : ∀ s : WaitState D (k * M), h * rate τ b s ≤ 1 / 2)
    (h2 : ∀ s : WaitState D (k * M),
      h * (64 * Fintype.card (WaitState D (k * M)) * ampl τ C b s ^ 2 * τ) ≤ rate τ b s)
    (s : WaitState D (k * M)) :
    stateC Ω h τ b 1 s ^ 2 + ((stateR Ω τ C b s)⁻¹ ^ 2 * (∫⁻ x in cell L, stateG Ω L h τ C b s x) +
      2 * Fintype.card (WaitState D (k * M)) * ∫⁻ x in cell L, stateG Ω L h τ C b s x ^ 2) ≤
        stateC Ω h τ b (1 / 2) s ^ 2 := by
  classical
  by_cases hs : Admitted Ω s
  swap
  · simp [stateC, stateG, hs]
  set N := (Fintype.card (WaitState D (k * M)) : ℝ) with hN
  have hr := rate_pos hτ hb s
  have ha := ampl_pos (b := b) hτ hC s
  have hG : ∀ x, stateG Ω L h τ C b s x = ENNReal.ofReal (h * ampl τ C b s) * boxInd L s x := fun x => by
    unfold stateG; rw [ite_eq_left hs]
  have hI : ∫⁻ x in cell L, boxInd L s x ≤ ENNReal.ofReal (2 * τ) := by
    refine (lintegral_boxInd_le hL (Nat.pos_of_ne_zero (NeZero.ne _)) s).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hl) _
  have hI1 : ∫⁻ x in cell L, stateG Ω L h τ C b s x ≤
      ENNReal.ofReal (h * ampl τ C b s * (2 * τ)) := by
    simp_rw [hG]
    rw [lintegral_const_mul _ (measurable_boxInd s),
      ENNReal.ofReal_mul (by positivity : 0 ≤ h * ampl τ C b s) (q := 2 * τ)]
    exact mul_le_mul_right hI _
  have hI2 : ∫⁻ x in cell L, stateG Ω L h τ C b s x ^ 2 ≤
      ENNReal.ofReal ((h * ampl τ C b s) ^ 2 * (4 * τ)) := by
    have h3 : ∀ x, stateG Ω L h τ C b s x ^ 2 ≤
        ENNReal.ofReal ((h * ampl τ C b s) ^ 2 * 2) * boxInd L s x := by
      intro x
      rw [hG, mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (h * ampl τ C b s) ^ 2) (q := 2),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, mul_assoc, sq (boxInd L s x)]
      exact mul_le_mul_right (mul_le_mul_left (boxInd_le s x) _) _
    refine (lintegral_mono h3).trans ?_
    rw [lintegral_const_mul _ (measurable_boxInd s)]
    refine (mul_le_mul_right hI _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hR : (stateR Ω τ C b s)⁻¹ ^ 2 = ENNReal.ofReal (rate τ b s / (16 * τ * ampl τ C b s)) := by
    unfold stateR
    rw [ite_eq_left hs, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
      inv_pow, Real.sq_sqrt (by positivity), inv_div]
  have hNc : (2 * Fintype.card (WaitState D (k * M)) : ℝ≥0∞) = ENNReal.ofReal (2 * N) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hN, ENNReal.ofReal_natCast]
  rw [stateC_pow 1 s hs, stateC_pow (1 / 2) s hs, hR, hNc]
  calc _ ≤ ENNReal.ofReal (Real.exp (-(((2 : ℕ) : ℝ) * (h * rate τ b s * 1 / 2)))) +
        (ENNReal.ofReal (rate τ b s / (16 * τ * ampl τ C b s)) *
          ENNReal.ofReal (h * ampl τ C b s * (2 * τ)) +
            ENNReal.ofReal (2 * N) * ENNReal.ofReal ((h * ampl τ C b s) ^ 2 * (4 * τ))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(h * rate τ b s)) + (h * rate τ b s / 8 +
          h * (h * (64 * N * ampl τ C b s ^ 2 * τ)) / 8)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        congr 1
        · congr 1; push_cast; ring
        · field_simp
          ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := exp_gap (by positivity : 0 ≤ h * rate τ b s) (h1 s)
        have h4 := mul_le_mul_of_nonneg_left (h2 s) hh.le
        have h5 : -(((2 : ℕ) : ℝ) * (h * rate τ b s * (1 / 2) / 2)) = -(h * rate τ b s / 2) := by
          push_cast; ring
        rw [h5]
        linarith

/-! ### The tested bridges -/

theorem bridge_le_states [NeZero (k * M)] (hk : 0 < k) (hM : 0 < M) {c₁ C : ℝ} (hc₁ : 1 ≤ c₁)
    (hC : 0 < C) (hheat : ∀ (L τ t : ℝ) (k : ℕ) (x x' : Plane), 0 < L → 0 < k → 0 < τ →
      τ / 4 ≤ (L / k) ^ 2 → τ ≤ t → t ≤ 5 * c₁ * τ → pheat L t (x' - x) ≤
        ENNReal.ofReal (C / τ * (boxDist (boxOf L k x) (boxOf L k x') ^ 7)⁻¹))
    (hL : 0 < L) (hh : 0 < h) (hτ : 0 < τ) (hl : τ / 4 ≤ (L / (k * M : ℕ)) ^ 2) {r r₀ : ℕ}
    (hr : r * h = τ) {f : (Fin (r₀ + 1) → Plane) → ℝ≥0∞} {σ₁ σ₂ τ₀ : ℝ} (hσ₁ : τ ≤ σ₁)
    (hσ₁' : σ₁ ≤ 2 * τ) (hσ₂ : τ ≤ σ₂) (hσ₂' : σ₂ ≤ 2 * τ) (hτ₀ : 0 ≤ τ₀) (hτ₀' : τ₀ ≤ τ)
    (hf : ∀ x x', bridgeIntegral h σ₁ σ₂ r₀ f x x' ≤ ENNReal.ofReal (∑ d, Real.exp (-2 * b d) *
      {x | boxOf L k x ∈ Ω d}.indicator 1 x * {x | boxOf L k x ∈ Ω d}.indicator 1 x' *
        heat (c₁ * (σ₁ + τ₀ + σ₂)) (x' - x))) {F : Plane → ℝ≥0∞} (hF : Measurable F)
    (hFp : Periodic L F) (q : Plane) :
    ∫⁻ x', bridgeIntegral h σ₁ σ₂ r₀ f q x' * F x' ≤
      (r : ℝ≥0∞) ^ 2 * ∑ s : WaitState D (k * M), stateG Ω L h τ C b s q *
        (stateC Ω h τ b 1 s ^ (2 * (5 * r)) * ∫⁻ x' in cell L, stateG Ω L h τ C b s x' * F x') := by
  classical
  set t := c₁ * (σ₁ + τ₀ + σ₂) with ht
  have ht1 : τ ≤ t := by rw [ht]; nlinarith
  have ht2 : t ≤ 5 * c₁ * τ := by rw [ht]; nlinarith
  have ht0 : 0 < t := hτ.trans_le ht1
  let I : Fin D → Plane → ℝ≥0∞ := fun d x => if boxOf L k x ∈ Ω d then 1 else 0
  have hIm : ∀ d, Measurable (I d) := fun d =>
    Measurable.ite (measurableSet_boxOf L k (Ω d)) measurable_const measurable_const
  have hIp : ∀ d, Periodic L (I d) := fun d u x => by simp only [I, boxOf_add_period hL]
  let A : Plane → ℝ≥0∞ := fun x' => ∑ d, ENNReal.ofReal (Real.exp (-2 * b d)) * I d q * I d x'
  have hAm : Measurable A := Finset.measurable_fun_sum _ fun d _ => (hIm d).const_mul _
  have hAp : Periodic L A := fun u x => Finset.sum_congr rfl fun d _ => by rw [hIp d u x]
  -- the bridges are bounded by free paths
  have h1 : ∀ x', bridgeIntegral h σ₁ σ₂ r₀ f q x' * F x' ≤
      ENNReal.ofReal (heat t (x' - q)) * (A x' * F x') := by
    intro x'
    rw [← mul_assoc]
    refine mul_le_mul_left ((hf q x').trans ?_) _
    have hind : ∀ d x, ({x | boxOf L k x ∈ Ω d}.indicator (1 : Plane → ℝ) x) =
        if boxOf L k x ∈ Ω d then 1 else 0 := fun d x => by
      by_cases hx : boxOf L k x ∈ Ω d <;> simp [hx]
    simp only [hind]
    have hh0 := heat_nonneg ht0.le (x' - q)
    rw [ENNReal.ofReal_sum_of_nonneg fun d _ => by split_ifs <;> positivity, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    simp only [I]
    split_ifs
    · rw [mul_one, mul_one, mul_one, mul_one, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    all_goals simp
  refine (lintegral_mono h1).trans ?_
  have hfold := lintegral_cell_pheat_mul hL t q (F := fun x => A x * F x) (hAm.mul hF)
    fun u x => by beta_reduce; rw [hAp u x, hFp u x]
  rw [← hfold]
  -- the pointwise bound
  have h2 : ∀ x', pheat L t (x' - q) * A x' ≤ (r : ℝ≥0∞) ^ 2 * ∑ s : WaitState D (k * M),
      stateG Ω L h τ C b s q * (stateC Ω h τ b 1 s ^ (2 * (5 * r)) * stateG Ω L h τ C b s x') := by
    intro x'
    simp only [A]
    rw [Finset.mul_sum, sum_waitState, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    set s : WaitState D (k * M) := (d, boxOf L (k * M) q, boxOf L (k * M) x') with hs
    refine le_trans ?_ (mul_le_mul_right ((Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ (boxOf L (k * M) x'))).trans (Finset.single_le_sum (f := fun c => ∑ c',
        stateG Ω L h τ C b (d, c, c') q * (stateC Ω h τ b 1 (d, c, c') ^ (2 * (5 * r)) *
          stateG Ω L h τ C b (d, c, c') x')) (fun _ _ => zero_le)
            (Finset.mem_univ (boxOf L (k * M) q)))) _)
    change _ ≤ (r : ℝ≥0∞) ^ 2 * (stateG Ω L h τ C b s q *
      (stateC Ω h τ b 1 s ^ (2 * (5 * r)) * stateG Ω L h τ C b s x'))
    by_cases hq : boxOf L k q ∈ Ω d
    swap
    · simp [I, hq]
    by_cases hx' : boxOf L k x' ∈ Ω d
    swap
    · simp [I, hx']
    have hadm : Admitted Ω s := by
      refine ⟨?_, ?_⟩
      · have h3 : (fun i => coarse k M (s.2.1 i)) = boxOf L k q :=
          funext fun i => coarse_boxOf L hk hM q i
        rw [h3]; exact hq
      · have h3 : (fun i => coarse k M (s.2.2 i)) = boxOf L k x' :=
          funext fun i => coarse_boxOf L hk hM x' i
        rw [h3]; exact hx'
    have hi1 : 1 ≤ boxInd L s q := by
      unfold boxInd; rw [ite_eq_left rfl]; exact le_self_add
    have hi2 : 1 ≤ boxInd L s x' := by
      unfold boxInd; rw [ite_eq_left (show boxOf L (k * M) x' = s.2.2 from rfl)]; exact le_add_self
    have ha := ampl_pos (b := b) hτ hC s
    have hρ := boxDist_pos s.2.1 s.2.2
    have hG : ∀ x, 1 ≤ boxInd L s x → ENNReal.ofReal (h * ampl τ C b s) ≤ stateG Ω L h τ C b s x := by
      intro x hx
      unfold stateG
      rw [ite_eq_left hadm]
      exact le_mul_of_one_le_right' hx
    simp only [I, hq, hx', ite_true, mul_one]
    calc pheat L t (x' - q) * ENNReal.ofReal (Real.exp (-2 * b d))
        ≤ ENNReal.ofReal (C / τ * (boxDist s.2.1 s.2.2 ^ 7)⁻¹) *
            ENNReal.ofReal (Real.exp (-2 * b d)) :=
          mul_le_mul_left (hheat L τ t (k * M) q x' hL (Nat.mul_pos hk hM) hτ hl ht1 ht2) _
      _ = (r : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (h * ampl τ C b s) *
            (stateC Ω h τ b 1 s ^ (2 * (5 * r)) * ENNReal.ofReal (h * ampl τ C b s))) := by
          rw [stateC_pow 1 s hadm, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h4 : Real.exp (-(((2 * (5 * r) : ℕ) : ℝ) * (h * rate τ b s * 1 / 2))) =
              Real.exp (-(b d / 4)) * (boxDist s.2.1 s.2.2 ^ 5)⁻¹ := by
            have h5 : -(((2 * (5 * r) : ℕ) : ℝ) * (h * rate τ b s * 1 / 2)) =
                -(b d / 4) + -(5 * Real.log (boxDist s.2.1 s.2.2)) := by
              have h6 : ((2 * (5 * r) : ℕ) : ℝ) * (h * rate τ b s * 1 / 2) =
                  5 * (r * h) * rate τ b s := by push_cast; ring
              rw [h6, hr, rate]
              field_simp
              have h10 : b s.1 = b d := rfl
              rw [h10]
              ring
            rw [h5, Real.exp_add]
            congr 1
            rw [Real.exp_neg]
            congr 1
            rw [show (5 : ℝ) * Real.log (boxDist s.2.1 s.2.2) =
              ((5 : ℕ) : ℝ) * Real.log (boxDist s.2.1 s.2.2) by norm_num, Real.exp_nat_mul,
              Real.exp_log hρ]
          have h7 : (r : ℝ) ^ 2 * (h * ampl τ C b s * (Real.exp (-(((2 * (5 * r) : ℕ) : ℝ) *
              (h * rate τ b s * 1 / 2))) * (h * ampl τ C b s))) = (r * h) ^ 2 * ampl τ C b s ^ 2 *
                (Real.exp (-(b d / 4)) * (boxDist s.2.1 s.2.2 ^ 5)⁻¹) := by rw [h4]; ring
          rw [h7, hr, ampl_sq hτ hC]
          have h8 : Real.exp (-2 * b d) = Real.exp (-(7 * b d / 4)) * Real.exp (-(b d / 4)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h8]
          change _ = τ ^ 2 * (C / τ ^ 3 * Real.exp (-(7 * b d / 4)) * _) * _
          field_simp
      _ ≤ _ := by
          gcongr
          · exact hG q hi1
          · exact hG x' hi2
  have hGF : ∀ s : WaitState D (k * M), Measurable fun x' => stateG Ω L h τ C b s x' * F x' := fun s =>
    (measurable_stateG s).mul hF
  calc ∫⁻ x' in cell L, pheat L t (x' - q) * (A x' * F x')
      ≤ ∫⁻ x' in cell L, (r : ℝ≥0∞) ^ 2 * ∑ s : WaitState D (k * M), stateG Ω L h τ C b s q *
          (stateC Ω h τ b 1 s ^ (2 * (5 * r)) * (stateG Ω L h τ C b s x' * F x')) := by
        refine lintegral_mono fun x' => ?_
        rw [← mul_assoc]
        refine (mul_le_mul_left (h2 x') (F x')).trans (le_of_eq ?_)
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by
        have hm : ∀ s : WaitState D (k * M), Measurable fun x' => stateG Ω L h τ C b s q *
            (stateC Ω h τ b 1 s ^ (2 * (5 * r)) * (stateG Ω L h τ C b s x' * F x')) := fun s =>
          ((hGF s).const_mul _).const_mul _
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun s _ => hm s),
          lintegral_finsetSum _ fun s _ => hm s]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [lintegral_const_mul _ ((hGF s).const_mul _), lintegral_const_mul _ (hGF s)]

/-! ### The field and the sum over the states -/

theorem sum_admitted_le [NeZero (k * M)] (hM : 0 < M) {g : Fin D → ℝ}
    (hg : ∀ d, 0 ≤ g d) {X : WaitState D (k * M) → ℝ≥0∞} (hX0 : ∀ s, ¬Admitted Ω s → X s = 0)
    (hX : ∀ s, Admitted Ω s → X s ≤ ENNReal.ofReal (g s.1 * (boxDist s.2.1 s.2.2 ^ 2)⁻¹)) :
    ∑ s, X s ≤ ENNReal.ofReal (lineSum ^ 2 * M ^ 2 * ∑ d, g d * (Ω d).card) := by
  rw [sum_waitState, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun d _ => by
    have := hg d; positivity]
  refine Finset.sum_le_sum fun d _ => ?_
  have h1 : ∀ c : Fin 2 → ZMod (k * M), ∑ c', X (d, c, c') ≤
      if c ∈ fineBoxes k M (Ω d) then ENNReal.ofReal (g d * lineSum ^ 2) else 0 := by
    intro c
    split_ifs with hc
    · calc ∑ c', X (d, c, c') ≤ ∑ c', ENNReal.ofReal (g d * (boxDist c c' ^ 2)⁻¹) := by
            refine Finset.sum_le_sum fun c' _ => ?_
            by_cases hs : Admitted Ω (d, c, c')
            · exact hX _ hs
            · rw [hX0 _ hs]; exact zero_le
        _ = ENNReal.ofReal (g d * ∑ c', (boxDist c c' ^ 2)⁻¹) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun c' _ => by
              have := hg d; have := boxDist_pos c c'; positivity, Finset.mul_sum]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_inv_boxDist_le c) (hg d))
    · refine le_of_eq (Finset.sum_eq_zero fun c' _ => hX0 _ fun hs => hc ?_)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs.1⟩
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : ((fineBoxes k M (Ω d)).card : ℝ) ≤ (Ω d).card * M ^ 2 := by
    exact_mod_cast card_fineBoxes_le hM (Ω d)
  have h3 : 0 ≤ g d * lineSum ^ 2 := mul_nonneg (hg d) (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

open Classical in
/-- **The field** is of the order `1/τ` in the regions. -/
theorem stateW_le [NeZero (k * M)] (hk : 0 < k) (hM : 0 < M) (hτ : 0 < τ) (hC : 0 < C)
    (hb : ∀ d, 1 ≤ b d) (x : Plane) : stateW M Ω L τ C b x ≤ ENNReal.ofReal
      (640 * C * lineSum ^ 2 / τ * ∑ d, Real.exp (-b d) * if boxOf L k x ∈ Ω d then 1 else 0) := by
  set c₀ := boxOf L (k * M) x with hc₀
  have hc₀' : (fun i => coarse k M (c₀ i)) = boxOf L k x := funext fun i => coarse_boxOf L hk hM x i
  have hterm : ∀ s : WaitState D (k * M),
      16 * τ * ampl τ C b s ^ 2 / rate τ b s ≤
        320 * C / τ * Real.exp (-b s.1) * (boxDist s.2.1 s.2.2 ^ 2)⁻¹ := by
    intro s
    have h1 := boxDist_pos s.2.1 s.2.2
    have h2 := Real.log_nonneg (one_le_boxDist s.2.1 s.2.2)
    have h3 := hb s.1
    have h4 : 1 / 20 / τ ≤ rate τ b s := by
      unfold rate
      gcongr
      linarith
    rw [ampl_sq hτ hC]
    calc _ ≤ 16 * τ * (C / τ ^ 3 * Real.exp (-(7 * b s.1 / 4)) * (boxDist s.2.1 s.2.2 ^ 2)⁻¹) /
          (1 / 20 / τ) := by gcongr
      _ = 320 * C / τ * Real.exp (-(7 * b s.1 / 4)) * (boxDist s.2.1 s.2.2 ^ 2)⁻¹ := by
          field_simp; ring
      _ ≤ _ := by gcongr; linarith
  unfold stateW
  rw [sum_waitState, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun d _ => by
    have := lineSum_pos; split_ifs <;> positivity]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hx : boxOf L k x ∈ Ω d
  swap
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_) zero_le
    split_ifs with hs
    · have h1 : boxInd L (d, c, c') x = 0 := by
        unfold boxInd
        rw [ite_eq_right, ite_eq_right, add_zero]
        · rintro h
          exact hx (hc₀' ▸ (show c₀ = c' from h) ▸ hs.2)
        · rintro h
          exact hx (hc₀' ▸ (show c₀ = c from h) ▸ hs.1)
      rw [h1, mul_zero]
    · rfl
  rw [ite_eq_left hx, mul_one]
  set e := 320 * C / τ * Real.exp (-b d) with he
  have he0 : 0 ≤ e := by positivity
  let J : (Fin 2 → ZMod (k * M)) → (Fin 2 → ZMod (k * M)) → ℝ≥0∞ := fun c c' =>
    ENNReal.ofReal (e * (boxDist c c' ^ 2)⁻¹)
  have h5 : ∀ c c' : Fin 2 → ZMod (k * M), (if Admitted Ω (d, c, c') then
      ENNReal.ofReal (16 * τ * ampl τ C b (d, c, c') ^ 2 / rate τ b (d, c, c')) *
        boxInd L (d, c, c') x else 0) ≤ (if c₀ = c then J c c' else 0) + if c₀ = c' then J c c' else 0 := by
    intro c c'
    by_cases hs : Admitted Ω (d, c, c')
    · rw [ite_eq_left hs]
      unfold boxInd
      rw [mul_add]
      have h6 : ENNReal.ofReal (16 * τ * ampl τ C b (d, c, c') ^ 2 / rate τ b (d, c, c')) ≤ J c c' :=
        ENNReal.ofReal_le_ofReal (hterm (d, c, c'))
      refine add_le_add ?_ ?_
      · change _ * (if c₀ = c then 1 else 0) ≤ _
        by_cases h0 : c₀ = c
        · rw [ite_eq_left h0, ite_eq_left h0, mul_one]; exact h6
        · rw [ite_eq_right h0, ite_eq_right h0, mul_zero]
      · change _ * (if c₀ = c' then 1 else 0) ≤ _
        by_cases h0 : c₀ = c'
        · rw [ite_eq_left h0, ite_eq_left h0, mul_one]; exact h6
        · rw [ite_eq_right h0, ite_eq_right h0, mul_zero]
    · rw [ite_eq_right hs]; exact zero_le
  have h7 : ∀ c : Fin 2 → ZMod (k * M), ∑ c', J c c' ≤ ENNReal.ofReal (e * lineSum ^ 2) := by
    intro c
    simp only [J]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c' _ => by
      have := boxDist_pos c c'; positivity, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_inv_boxDist_le c) he0)
  calc _ ≤ ∑ c, ∑ c', ((if c₀ = c then J c c' else 0) + if c₀ = c' then J c c' else 0) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => h5 c c'
    _ = ∑ c', J c₀ c' + ∑ c, J c c₀ := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c' _ => by rw [Finset.sum_ite_eq]; simp
        · exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_ite_eq]; simp
    _ = ∑ c', J c₀ c' + ∑ c, J c₀ c := by
        congr 1
        exact Finset.sum_congr rfl fun c _ => by simp only [J]; rw [boxDist_comm]
    _ ≤ ENNReal.ofReal (e * lineSum ^ 2) + ENNReal.ofReal (e * lineSum ^ 2) :=
        add_le_add (h7 _) (h7 _)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [he]
        ring

end BoseGas2D.Gas.RareArms
