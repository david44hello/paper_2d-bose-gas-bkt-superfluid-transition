-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ContactBoundReturn
public import BoseGas2D.Gas.ContactBoundReflect
import BoseGas2D.Gas.InsertionPeriodic

/-!
# Contacts during the first half of the time

A contact at a very early time needs a large displacement in a short time. For a later contact the
time
that is spent near the obstacle afterwards is at least of the order of the number of the good
scales.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ContactBound

variable {h : ℝ} {j : ℕ}

/-- The paths with a contact at a time in `[t₀, t₁]` at a distance at most `b` from `a`. -/
def contactSet (L R h b t₀ t₁ : ℝ) (j : ℕ) (a : Plane) (l : ℕ → Plane) :
    Set (Fin (j + 1) → Plane) :=
  {w | ∃ k : Fin (j + 1), w k ∈ {x : Plane | (t₀ ≤ ((k : ℕ) : ℝ) * h ∧ ((k : ℕ) : ℝ) * h ≤ t₁) ∧
    ‖x - a‖ ≤ b ∧ torusNorm L (x - l k) ≤ R}}

theorem measurableSet_contactPoint (L R h b t₀ t₁ : ℝ) (a : Plane) (l : ℕ → Plane) (k : ℕ) :
    MeasurableSet {x : Plane | (t₀ ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ t₁) ∧
      ‖x - a‖ ≤ b ∧ torusNorm L (x - l k) ≤ R} := by
  rw [ofPred_and, ofPred_and (p := fun x : Plane => ‖x - a‖ ≤ b)]
  exact (MeasurableSet.const _).inter ((measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le ((Unfold.measurable_torusNorm L).comp (measurable_id.sub_const _))
      measurable_const))

theorem measurableSet_contactSet (L R h b t₀ t₁ : ℝ) (j : ℕ) (a : Plane) (l : ℕ → Plane) :
    MeasurableSet (contactSet L R h b t₀ t₁ j a l) :=
  measurableSet_hit (A := fun k => {x : Plane | (t₀ ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ t₁) ∧
    ‖x - a‖ ≤ b ∧ torusNorm L (x - l k) ≤ R})
    (fun k => measurableSet_contactPoint L R h b t₀ t₁ a l k) j

/-- The part of `occupation` that is counted from the start. -/
def halfOcc (L h t₀ C : ℝ) (j : ℕ) (a z : Plane) (l : ℕ → Plane) : ℝ :=
  ∑ k ∈ Finset.range (j + 2), if t₀ ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ 3 / 4 * ((j + 1) * h) then
    (k : ℝ)⁻¹ * Real.exp (-torusNorm L (l k - meanPoint j a z k) ^ 2 / (C * (k * h))) else 0

theorem halfOcc_nonneg (L h t₀ C : ℝ) (j : ℕ) (a z : Plane) (l : ℕ → Plane) :
    0 ≤ halfOcc L h t₀ C j a z l := by
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs <;> positivity

theorem halfOcc_mono {L t₀ C C' : ℝ} (hh : 0 < h) (hC : 0 < C) (hCC : C ≤ C') (j : ℕ) (a z : Plane)
    (l : ℕ → Plane) : halfOcc L h t₀ C j a z l ≤ halfOcc L h t₀ C' j a z l := by
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [neg_div, neg_div, neg_le_neg_iff]
      gcongr
  · exact le_rfl

/-- The expected time near the obstacle, before any contact. -/
theorem bridgeMean_nearTime_le {L t₀ : ℝ} (hh : 0 < h) (hL : 0 < L) (ht₀ : 1 ≤ t₀)
    (hδL : 2 * ((j + 1) * h) ≤ L ^ 2) (a z : Plane) (l : ℕ → Plane) {i : ℕ} (hi : i < j) :
    bridgeMean h j i a z (nearTime L h l t₀ (3 / 4 * ((j + 1) * h)) (i + 1)) ≤
      ENNReal.ofReal (32 * Real.pi *
        if t₀ ≤ ((i + 1 : ℕ) : ℝ) * h ∧ ((i + 1 : ℕ) : ℝ) * h ≤ 3 / 4 * ((j + 1) * h) then
          ((i + 1 : ℕ) : ℝ)⁻¹ * Real.exp (-torusNorm L (l (i + 1) - meanPoint j a z (i + 1)) ^ 2 /
            (16 * (((i + 1 : ℕ) : ℝ) * h))) else 0) := by
  by_cases hJ : t₀ ≤ ((i + 1 : ℕ) : ℝ) * h ∧ ((i + 1 : ℕ) : ℝ) * h ≤ 3 / 4 * ((j + 1) * h)
  · rw [ite_eq_left hJ]
    have hn : nearTime L h l t₀ (3 / 4 * ((j + 1) * h)) (i + 1) =
        fun y => ENNReal.ofReal h * (unitDisk L (l (i + 1))).indicator 1 y := by
      funext y
      unfold nearTime
      rw [ite_eq_left hJ]
    rw [hn]
    unfold bridgeMean
    simp_rw [mul_left_comm _ (ENNReal.ofReal h)]
    rw [lintegral_const_mul _
      (Unfold.measurable_mul (by fun_prop) (measurable_indicator_unitDisk L _))]
    obtain ⟨hJ1, hJ2⟩ := hJ
    push_cast at hJ1 hJ2 ⊢
    set t : ℝ := ((i : ℝ) + 1) * h with ht
    set δ : ℝ := ((j : ℝ) + 1) * h with hδ
    have ht1 : 1 ≤ t := ht₀.trans hJ1
    have ht0 : 0 < t := by linarith
    have hδ0 : 0 < δ := by positivity
    have hσ : t * (((j : ℝ) - i) * h) / δ = t * (1 - t / δ) := by
      have : ((j : ℝ) - i) * h = δ - t := by rw [ht, hδ]; ring
      rw [this]
      field_simp
    have hq1 : t / δ ≤ 3 / 4 := by rwa [div_le_iff₀ hδ0]
    have hq0 : 0 ≤ t / δ := by positivity
    have hup := tube_upper (σ := t * (((j : ℝ) - i) * h) / δ) hL ht1 (by rw [hσ]; nlinarith)
      (by rw [hσ]; nlinarith) (by linarith) (l (i + 1)) (meanPoint j a z (i + 1))
    refine (mul_le_mul_right hup _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hh.le]
    congr 1
    rw [ht]
    field_simp
  · rw [ite_eq_right hJ]
    have hn : nearTime L h l t₀ (3 / 4 * ((j + 1) * h)) (i + 1) = fun _ => 0 := by
      funext y
      unfold nearTime
      rw [ite_eq_right hJ]
    rw [hn]
    unfold bridgeMean
    simp

/-- **Contacts at intermediate times.** -/
theorem middle_le {L R C₀ D b t₀ lam : ℝ} (hh : 0 < h) (hL : 0 < L) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀)
    (ht₀ : 1 ≤ t₀) (hδL : 2 * ((j + 1) * h) ≤ L ^ 2) (a z : Plane) (hD : b + ‖z - a‖ ≤ D)
    (l : ℕ → Plane) (hlam : 0 < lam)
    (hG : ∀ k : ℕ, 2 * k ≤ j + 1 → ∃ G : Finset ℕ, lam ≤ G.card ∧ ∀ i ∈ G,
      2 * h ≤ 2 ^ i ∧ (R + 1) ^ 2 ≤ 2 ^ i ∧ 2 * 2 ^ i ≤ (j + 1) * h / 4 ∧
      √(2 * 2 ^ i) * D ≤ (j + 1) * h ∧ ∀ m : ℕ, k + m ≤ j + 1 → (m : ℝ) * h ≤ 4 * 2 ^ i →
        ‖l (k + m) - l k‖ ≤ C₀ * √(2 ^ i)) :
    armIntegral h a z ((contactSet L R h b t₀ ((j + 1) * h / 2) j a l).indicator 1) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z - a) *
        (512 * Real.pi * Real.exp ((C₀ + 3) ^ 2 / 2) / lam * halfOcc L h t₀ 16 j a z l)) := by
  set δ : ℝ := (j + 1) * h with hδ
  have hδ0 : 0 < δ := by positivity
  have hpi := Real.pi_pos
  set c : ℝ := lam * (Real.exp (-((C₀ + 3) ^ 2 / 2)) / 16) with hc
  have hc0 : 0 < c := by positivity
  set g := nearTime L h l t₀ (3 / 4 * δ) with hg
  have hgm : ∀ k, Measurable (g k) := measurable_nearTime L h l t₀ _
  have hcne : ENNReal.ofReal c ≠ 0 := by simpa using hc0
  have hct : ENNReal.ofReal c ≠ ∞ := ENNReal.ofReal_ne_top
  have hmain := hit_le hh z j (fun k => {x : Plane | (t₀ ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ δ / 2) ∧
      ‖x - a‖ ≤ b ∧ torusNorm L (x - l k) ≤ R})
    (fun k x => (ENNReal.ofReal c)⁻¹ * expectedTime h g z (j - k) k x)
    (fun k => measurableSet_contactPoint L R h b t₀ _ a l k) (fun k hk x => ?_)
    (fun k hk x hx => ?_) a
  · refine hmain.trans ?_
    rw [Nat.sub_zero, expectedTime_eq hh hgm]
    have h0 : g 0 a = 0 := by
      rw [hg]
      unfold nearTime
      rw [ite_eq_right]
      rintro ⟨h1, -⟩
      norm_num at h1
      linarith
    rw [h0, zero_add, ← ENNReal.ofReal_inv_of_pos hc0, mul_left_comm,
      ENNReal.ofReal_mul (Unfold.heat_nonneg hδ0 _)]
    refine mul_le_mul_right ?_ _
    have h1 : ∑ i ∈ Finset.range j, bridgeMean h j i a z (g (0 + (i + 1))) ≤
        ENNReal.ofReal (32 * Real.pi * halfOcc L h t₀ 16 j a z l) := by
      simp_rw [zero_add]
      refine (Finset.sum_le_sum fun i hi => bridgeMean_nearTime_le hh hL ht₀ hδL a z l
        (Finset.mem_range.1 hi)).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> positivity, ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      unfold halfOcc
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h2 : ∀ k : ℕ, 0 ≤ if t₀ ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ 3 / 4 * ((j + 1) * h) then
          (k : ℝ)⁻¹ * Real.exp (-torusNorm L (l k - meanPoint j a z k) ^ 2 / (16 * (k * h)))
            else 0 := fun k => by split_ifs <;> positivity
      have h3 := h2 0
      have h4 := h2 (j + 1)
      linarith
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hc, Real.exp_neg]
    field_simp
    ring
  · have hn : j - k = (j - (k + 1)) + 1 := by omega
    simp_rw [mul_left_comm _ (ENNReal.ofReal c)⁻¹]
    have hm : Measurable fun y => expectedTime h g z (j - (k + 1)) (k + 1) y :=
      measurable_arm h z (measurable_sum_positions hgm _ _)
    rw [lintegral_const_mul _ (Unfold.measurable_mul (by fun_prop) hm)]
    refine mul_le_mul_right ?_ _
    rw [hn]
    exact expectedTime_super hgm z _ k x
  · obtain ⟨⟨hx1, hx2⟩, hx3, hx4⟩ := hx
    have hcast : ((j - k : ℕ) : ℝ) + 1 = j + 1 - k := by rw [Nat.cast_sub hk]; ring
    have h2k : 2 * k ≤ j + 1 := by
      have h1 : (2 * k : ℝ) * h ≤ (j + 1) * h := by linarith
      have h2 := le_of_mul_le_mul_right h1 hh
      exact_mod_cast h2
    obtain ⟨G, hG1, hG2⟩ := hG k h2k
    have hsum : k * h + (((j - k : ℕ) : ℝ) + 1) * h = δ := by rw [hcast, hδ]; ring
    have hzx : ‖z - x‖ ≤ D := by
      rw [show z - x = (z - a) - (x - a) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hlow := return_lower (n := j - k) hh hL hR hC₀ (by linarith) hsum hx1 hzx hx4 G
      fun i hi => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hG2 i hi
        exact ⟨h1, h2, h3, h4, fun m hm => h5 m (by omega)⟩
    change _ ≤ (ENNReal.ofReal c)⁻¹ * expectedTime h g z (j - k) k x
    rw [expectedTime_eq hh hgm, ← hcast]
    set X := ENNReal.ofReal (heat ((((j - k : ℕ) : ℝ) + 1) * h) (z - x)) with hX
    calc X = (ENNReal.ofReal c)⁻¹ * (X * ENNReal.ofReal c) := by
          rw [mul_comm X, ← mul_assoc, ENNReal.inv_mul_cancel hcne hct, one_mul]
      _ ≤ _ := by
          refine mul_le_mul_right (mul_le_mul_right ?_ _) _
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlow.trans le_add_self)
          rw [hc]
          exact mul_le_mul_of_nonneg_right hG1 (by positivity)

/-- **Contacts at early times.** -/
theorem early_le {L R b b' t₀ r₀ : ℝ} (hh : 0 < h) (ht₀ : 0 < t₀) (hδ : 2 * t₀ ≤ (j + 1) * h)
    (a z : Plane) (hz : ‖z - a‖ ≤ b') (l : ℕ → Plane) (hr₀ : 0 < r₀) (hR : R ≤ 2 / 5 * r₀)
    (hl0 : r₀ < torusNorm L (a - l 0))
    (hl : ∀ k : ℕ, k ≤ j + 1 → (k : ℝ) * h ≤ t₀ → ‖l k - l 0‖ ≤ r₀ / 10) :
    armIntegral h a z ((contactSet L R h b 0 t₀ j a l).indicator 1) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z - a) *
        (4 * Real.exp (-((r₀ / 3) ^ 2 / (8 * t₀)) +
          r₀ / 3 * (r₀ / 3 + b') / (2 * ((j + 1) * h))))) := by
  have hδ0 : 0 < ((j : ℝ) + 1) * h := by positivity
  refine (arm_union_le h a z Finset.univ (measurableSet_contactSet L R h b 0 t₀ j a l)
    (fun p => measurableSet_halfPlane h a (direction p) t₀ (r₀ / 3) j) fun w hw hE => ?_).trans ?_
  · obtain ⟨k, ⟨-, hk1⟩, -, hk2⟩ := hE
    have h1 : torusNorm L (a - l 0) ≤ torusNorm L (w k - l k) + ‖(a - l 0) - (w k - l k)‖ := by
      have h2 := (Insertion.lipschitz_torusNorm L).dist_le_mul (a - l 0) (w k - l k)
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at h2
      linarith [(abs_le.1 h2).2]
    have h3 : ‖(a - l 0) - (w k - l k)‖ ≤ ‖w k - a‖ + ‖l k - l 0‖ := by
      rw [show (a - l 0) - (w k - l k) = (l k - l 0) - (w k - a) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have h4 := hl k (by omega) hk1
    obtain ⟨p, hp⟩ := exists_direction (r := r₀ / 2) (by positivity) (v := w k - a) (by linarith)
    exact ⟨p, Finset.mem_univ _, k, hk1, by linarith⟩
  · refine (Finset.sum_le_sum fun p _ => halfPlane_short_le hh a z (direction p) (norm_direction p)
      (show 0 < r₀ / 3 by positivity) ht₀ hz hδ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    have h4 : ∀ x y : ℝ, ((2 * 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (x * y) =
        ENNReal.ofReal (y * (4 * x)) := by
      intro x y
      rw [show y * (4 * x) = 4 * (x * y) by ring, ENNReal.ofReal_mul (p := 4) (by norm_num)]
      norm_num
    exact h4 _ _

/-- Contacts during the first half of the time. -/
theorem contactSet_split {L R b t₀ t₁ : ℝ} (a z : Plane) (l : ℕ → Plane) :
    armIntegral h a z ((contactSet L R h b 0 t₁ j a l).indicator 1) ≤
      armIntegral h a z ((contactSet L R h b 0 t₀ j a l).indicator 1) +
        armIntegral h a z ((contactSet L R h b t₀ t₁ j a l).indicator 1) := by
  have h1 := arm_union_le h a z (Finset.univ : Finset Bool)
    (measurableSet_contactSet L R h b 0 t₁ j a l)
    (F := fun p => if p then contactSet L R h b 0 t₀ j a l else contactSet L R h b t₀ t₁ j a l)
    (fun p => by split_ifs <;> exact measurableSet_contactSet _ _ _ _ _ _ _ _ _) fun w _ hE => by
      obtain ⟨k, ⟨hk0, hk1⟩, hk⟩ := hE
      rcases le_total (((k : ℕ) : ℝ) * h) t₀ with h2 | h2
      · exact ⟨true, Finset.mem_univ _, by rw [ite_eq_left rfl]; exact ⟨k, ⟨hk0, h2⟩, hk⟩⟩
      · exact ⟨false, Finset.mem_univ _, by
          rw [ite_eq_right (by simp)]; exact ⟨k, ⟨h2, hk1⟩, hk⟩⟩
  simpa using h1

end BoseGas2D.Gas.ContactBound
