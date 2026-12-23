-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Contact
import BoseGas2D.Gas.FreePaths
import BoseGas2D.Gas.DefectBoundMean
import BoseGas2D.Gas.DefectBoundScale
import BoseGas2D.Gas.LegsBasic

/-!
# Contact of two free arms

Two independent free arms with starts and ends at distance larger than `r₀` rarely meet.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

namespace DefectBound

theorem measurableSet_contact (L R s : ℝ) (j : ℕ) :
    MeasurableSet {p : (Fin (j + 1) → Plane) × (Fin (j + 1) → Plane) |
      Confined s p.1 ∧ Contact L R p.1 p.2} := by
  have h1 : MeasurableSet {p : (Fin (j + 1) → Plane) × (Fin (j + 1) → Plane) | Confined s p.1} := by
    unfold Confined
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  have h2 : MeasurableSet {p : (Fin (j + 1) → Plane) × (Fin (j + 1) → Plane) |
      Contact L R p.1 p.2} := by
    unfold Contact
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_le ((measurable_torusNorm L).comp (by fun_prop)) measurable_const
  exact h1.inter h2

/-- The two integrals are exchanged, and the second arm is an obstacle for the first one. Irregular
obstacles are counted with the full weight of the first arm. -/
theorem armIntegral_contact_le {R ρ ε c₀ C₀ C L h s q e S I : ℝ} {j : ℕ} {a a' z z' : Plane}
    (hh : 0 < h) (hC : 0 < C) (hq : 0 ≤ q) (he : 0 ≤ e) (hS : 0 ≤ S)
    (hcon : ∀ l : Fin (j + 2) → Plane, IsRegularArm ρ ε c₀ C₀ h l → l 0 = a' →
      l (Fin.last _) = z' → armIntegral h a z ({w | Confined s w ∧
          Contact L R w fun i => l i.castSucc}.indicator 1) ≤
        ENNReal.ofReal (heat ((j + 1) * h) (z - a) * (q * occupation ρ ε L h C a z l + e)))
    (hirr : armIntegral h a' z' ({w : Fin (j + 1) → Plane |
      ¬IsRegularArm ρ ε c₀ C₀ h (withEnd w z')}.indicator 1) ≤ ENNReal.ofReal I)
    (hocc : armIntegral h a' z' (fun w : Fin (j + 1) → Plane =>
        ENNReal.ofReal (occupation ρ ε L h C a z (withEnd w z'))) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z' - a')) * ENNReal.ofReal S) :
    armIntegral h a z (fun w : Fin (j + 1) → Plane => armIntegral h a' z'
        ({w' | Confined s w ∧ Contact L R w w'}.indicator 1)) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) * (ENNReal.ofReal I +
        ENNReal.ofReal (heat ((j + 1) * h) (z' - a')) * ENNReal.ofReal (q * S + e)) := by
  classical
  set H := heat ((j + 1) * h) (z - a) with hH
  have hH0 : 0 ≤ H := heat_nonneg (by positivity) _
  set f : (Fin (j + 1) → Plane) → (Fin (j + 1) → Plane) → ℝ≥0∞ := fun w w' =>
    {w' | Confined s w ∧ Contact L R w w'}.indicator 1 w' with hf
  have hfm : Measurable (Function.uncurry f) := by
    have h1 : Function.uncurry f = {p : (Fin (j + 1) → Plane) × (Fin (j + 1) → Plane) |
        Confined s p.1 ∧ Contact L R p.1 p.2}.indicator 1 := by
      funext p
      simp only [Function.uncurry, hf, indicator_apply, mem_setOf_eq, Pi.one_apply]
    rw [h1]
    exact measurable_one.indicator (measurableSet_contact L R s j)
  set occ : (Fin (j + 1) → Plane) → ℝ := fun w => occupation ρ ε L h C a z (withEnd w z') with hoccdef
  have hocc0 : ∀ w, 0 ≤ occ w := fun w => occupation_nonneg hh hC a z _
  have hoccm : Measurable occ := measurable_occupation a z z'
  set J : (Fin (j + 1) → Plane) → ℝ≥0∞ :=
    {w : Fin (j + 1) → Plane | ¬IsRegularArm ρ ε c₀ C₀ h (withEnd w z')}.indicator 1 with hJ
  -- the first arm for a given obstacle
  have hinner : ∀ᵐ w' ∂startLegs a' j, armIntegral h a z (fun w => f w w') ≤
      ENNReal.ofReal H * (J w' + ENNReal.ofReal (q * occ w' + e)) := by
    filter_upwards [ae_startLegs a' j] with w' hw'
    by_cases hreg : IsRegularArm ρ ε c₀ C₀ h (withEnd w' z')
    · have hcast : ∀ i : Fin (j + 1), withEnd w' z' i.castSucc = w' i := fun i =>
        Fin.snoc_castSucc (α := fun _ => Plane) z' w' i
      have h0 : withEnd w' z' 0 = a' := (hcast 0).trans hw'
      have hlast : withEnd w' z' (Fin.last _) = z' := Fin.snoc_last (α := fun _ => Plane) z' w'
      have h1 := hcon _ hreg h0 hlast
      simp_rw [hcast] at h1
      have h2 : (fun w => f w w') = {w | Confined s w ∧ Contact L R w fun i => w' i}.indicator 1 := by
        funext w
        simp only [hf, indicator_apply, mem_setOf_eq, Pi.one_apply]
      rw [h2]
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul hH0]
      gcongr
      exact le_add_self
    · have h1 : armIntegral h a z (fun w => f w w') ≤ ENNReal.ofReal H := by
        rw [hH, ← armIntegral_one hh]
        refine armIntegral_mono (Filter.Eventually.of_forall fun w => ?_)
        exact indicator_le_self' (fun _ _ => zero_le) _
      have h2 : J w' = 1 := by
        rw [hJ]; exact indicator_of_mem (s := {w | ¬IsRegularArm ρ ε c₀ C₀ h (withEnd w z')}) hreg _
      rw [h2]
      calc armIntegral h a z (fun w => f w w') ≤ ENNReal.ofReal H * 1 := by rwa [mul_one]
        _ ≤ _ := by gcongr; exact le_self_add
  have hswap := armIntegral_comm (h := h) a a' z z' hfm
  have hmean : armIntegral h a' z' (fun w => ENNReal.ofReal (q * occ w + e)) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z' - a')) * ENNReal.ofReal (q * S + e) := by
    have h1 : ∀ w, ENNReal.ofReal (q * occ w + e) =
        ENNReal.ofReal q * ENNReal.ofReal (occ w) + ENNReal.ofReal e := fun w => by
      rw [ENNReal.ofReal_add (mul_nonneg hq (hocc0 w)) he, ENNReal.ofReal_mul hq]
    simp_rw [h1]
    rw [armIntegral_add a' z' _ measurable_const, armIntegral_const_mul a' z' ENNReal.ofReal_ne_top,
      armIntegral_const hh, ENNReal.ofReal_add (mul_nonneg hq hS) he, ENNReal.ofReal_mul hq, mul_add]
    refine add_le_add ((mul_le_mul_right hocc (ENNReal.ofReal q)).trans (le_of_eq ?_)) le_rfl
    exact mul_left_comm _ _ _
  calc armIntegral h a z (fun w : Fin (j + 1) → Plane => armIntegral h a' z' (f w))
      = armIntegral h a' z' (fun w' => armIntegral h a z fun w => f w w') := hswap
    _ ≤ armIntegral h a' z' (fun w' => ENNReal.ofReal H *
          (J w' + ENNReal.ofReal (q * occ w' + e))) := armIntegral_mono hinner
    _ = ENNReal.ofReal H * (armIntegral h a' z' J +
          armIntegral h a' z' fun w => ENNReal.ofReal (q * occ w + e)) := by
        rw [armIntegral_const_mul a' z' ENNReal.ofReal_ne_top,
          armIntegral_add a' z' J ((hoccm.const_mul q).add_const e).ennreal_ofReal]
    _ ≤ _ := by gcongr

end DefectBound

open DefectBound in
/-- **Two free arms.** -/
theorem exists_defect_bound (R K B η : ℝ) (hR : 0 < R) (hK : 1 ≤ K) (hB : 1 ≤ B) (hη : 0 < η) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ (L h : ℝ) (k j : ℕ), 0 < L → 0 < h → h ≤ 1 →
      100 ≤ k → IsScale ρ L K B k ((j + 1) * h) → ∀ a a' z z' : Plane,
        ‖z - a‖ ≤ 6 * (L / k) → ‖z' - a'‖ ≤ 6 * (L / k) →
        guardRadius ρ < torusNorm L (a - a') → guardRadius ρ < torusNorm L (z - z') →
          armIntegral h a z (fun w : Fin (j + 1) → Plane => armIntegral h a' z'
              ({w' | Confined (10 * (L / k)) w ∧ Contact L R w w'}.indicator 1)) ≤
            ENNReal.ofReal (η * (heat ((j + 1) * h) (z - a) * heat ((j + 1) * h) (z' - a'))) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hrare⟩ := exists_isRareTest_irregular
  obtain ⟨C, hC, hcontact⟩ := exists_contact_bound R c₀ C₀ hR hc₀ hC₀
  obtain ⟨ρa, ha0, ha1, hrare⟩ := hrare (1 / 8) (by norm_num) le_rfl
  obtain ⟨ρb, hb0, hb1, hcontact⟩ := hcontact (1 / 8) K B (by norm_num) le_rfl hK hB
  set D := max C 8 with hD
  have hCD : C ≤ D := le_max_left _ _
  have hD8 : 8 ≤ D := le_max_right _ _
  obtain ⟨Λ, hΛ1, herr⟩ := exists_error_le (A := Real.exp (9 * B)) (C := 4 * C)
    (K := 8 * D + 1 + 8 * K) (Real.exp_pos _).le (by positivity) (by positivity) hη
  set Λ' := max Λ (max (24 * B) (16 * K)) with hΛ'
  refine ⟨min (min ρa ρb) (Real.exp (-Λ')), lt_min (lt_min ha0 hb0) (Real.exp_pos _),
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt ha1), ?_⟩
  intro ρ hρ hρ₁ L h k j hL hh hh1 hk hs a a' z z' hz hz' hra hrz
  have hρa : ρ < ρa := hρ₁.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρb : ρ < ρb := hρ₁.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlog : Λ' ≤ Real.log (1 / ρ) := by
    have h1 := Real.log_lt_log hρ (hρ₁.trans_le (min_le_right _ _))
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlΛ : Λ ≤ Real.log (1 / ρ) := (le_max_left _ _).trans hlog
  have hlB : 24 * B ≤ Real.log (1 / ρ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hlog
  have hlK : 16 * K ≤ Real.log (1 / ρ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hlog
  have hl1 : 1 ≤ Real.log (1 / ρ) := hΛ1.trans hlΛ
  have hl0 : 0 < Real.log (1 / ρ) := by linarith
  have hδ : 0 < ((j : ℝ) + 1) * h := by positivity
  have hH0 : 0 ≤ heat ((j + 1) * h) (z - a) := heat_nonneg hδ.le _
  have hH0' : 0 ≤ heat ((j + 1) * h) (z' - a') := heat_nonneg hδ.le _
  have hr0 := guardRadius_pos hρ hl0
  have hrδ := guardRadius_sq_le hρ hL hl1 hK hB hlB hs
  -- irregular obstacles
  have hirr : armIntegral h a' z' ({w : Fin (j + 1) → Plane |
      ¬IsRegularArm ρ (1 / 8) c₀ C₀ h (withEnd w z')}.indicator 1) ≤
      ENNReal.ofReal (ρ ^ 8 * (Real.exp (9 * B) * heat ((j + 1) * h) (z' - a'))) := by
    refine ((hrare ρ hρ hρa L h hL hh hh1).2 j (inv_le_time hρ hl1 hK hB (by linarith) hs)
      (time_le_inv_sq hρ hl1 hK hB hlK hs) a' z').trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (heat_two_mul_le hB hδ (side_sq_le hB hs) hz') (by positivity)
  -- the mean occupation
  have hocc := armIntegral_occupation_le (ε := 1 / 8) (D := D) hρ hh hC hCD hD8 hr0 (side_pos hL hs)
    (side_mul_guardRadius_le hρ hL hl1 hK hB hlB hs) hrδ hz hz' hra hrz
  have hlogle := log_time_div_le hρ hL hl1 hK hB hs
  have hlog0 : 0 ≤ Real.log ((j + 1) * h / guardRadius ρ ^ 2) :=
    Real.log_nonneg ((one_le_div (by positivity)).2 hrδ)
  set S := 4 * (8 * D + 1 + Real.log ((j + 1) * h / guardRadius ρ ^ 2)) with hS
  have hS0 : 0 ≤ S := by positivity
  have hmain := armIntegral_contact_le (R := R) (L := L) (s := 10 * (L / k)) (a := a) (z := z)
    (q := C / Real.log (1 / ρ)) (e := ρ ^ 4) hh hC (by positivity) (by positivity) hS0
    (fun l hl h0 hlast => hcontact ρ hρ hρb L h k j hL hh hh1 hk hs a z l hz hl
      (by rw [h0]; exact hra) (by rw [hlast]; exact hrz)) hirr hocc
  refine hmain.trans ?_
  rw [← ENNReal.ofReal_mul hH0', ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hH0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ρ ^ 8 * Real.exp (9 * B) + (C / Real.log (1 / ρ) * S + ρ ^ 4) ≤ η := by
    refine le_trans ?_ (herr ρ hρ hlΛ)
    have h2 : C / Real.log (1 / ρ) * S ≤
        4 * C / Real.log (1 / ρ) * (8 * D + 1 + 8 * K + 10 * √(Real.log (1 / ρ))) := by
      have h3 : S ≤ 4 * (8 * D + 1 + 8 * K + 10 * √(Real.log (1 / ρ))) := by rw [hS]; linarith
      calc C / Real.log (1 / ρ) * S ≤ C / Real.log (1 / ρ) *
            (4 * (8 * D + 1 + 8 * K + 10 * √(Real.log (1 / ρ)))) := by gcongr
        _ = _ := by ring
    linarith
  calc heat ((j + 1) * h) (z - a) * (ρ ^ 8 * (Real.exp (9 * B) * heat ((j + 1) * h) (z' - a')) +
        heat ((j + 1) * h) (z' - a') * (C / Real.log (1 / ρ) * S + ρ ^ 4))
      = (ρ ^ 8 * Real.exp (9 * B) + (C / Real.log (1 / ρ) * S + ρ ^ 4)) *
          (heat ((j + 1) * h) (z - a) * heat ((j + 1) * h) (z' - a')) := by ring
    _ ≤ η * (heat ((j + 1) * h) (z - a) * heat ((j + 1) * h) (z' - a')) := by gcongr

end BoseGas2D.Gas
