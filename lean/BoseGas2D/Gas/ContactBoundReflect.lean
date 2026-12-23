-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ContactBoundArm

/-!
# The maximum of a free arm

The free weight to a shifted end point solves the same heat flow. With a suitable shift it lies
above
the free weight in a half plane, as in the reflection principle. So the maximum principle bounds the
weight of the arms that enter the half plane, during the whole time or during a short time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ContactBound

variable {h : ℝ} {j : ℕ}

theorem heat_shift (t : ℝ) (e z x : Plane) (γ : ℝ) (he : ‖e‖ = 1) :
    heat t (z + γ • e - x) =
      heat t (z - x) * Real.exp (-(2 * γ * inner ℝ e (z - x) + γ ^ 2) / (4 * t)) := by
  unfold heat
  rw [mul_assoc (4 * Real.pi * t)⁻¹, ← Real.exp_add]
  congr 2
  rw [show z + γ • e - x = (z - x) + γ • e by abel, norm_add_sq_real, inner_smul_right,
    real_inner_comm, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The weight of the arms that enter a half plane before the time `t₀`. -/
theorem tilt_le (hh : 0 < h) (a z e : Plane) (t₀ q γ κ : ℝ) (hκ : 0 ≤ κ)
    (H : ∀ k : ℕ, k ≤ j → (k : ℝ) * h ≤ t₀ → ∀ x, q ≤ inner ℝ e (x - a) →
      heat ((j + 1 - k) * h) (z - x) ≤ κ * heat ((j + 1 - k) * h) (z + γ • e - x)) :
    armIntegral h a z ({w : Fin (j + 1) → Plane | ∃ k : Fin (j + 1), ((k : ℕ) : ℝ) * h ≤ t₀ ∧
        q ≤ inner ℝ e (w k - a)}.indicator 1) ≤
      ENNReal.ofReal (κ * heat ((j + 1) * h) (z + γ • e - a)) := by
  have h1 := hit_le hh z j (fun k => {x | (k : ℝ) * h ≤ t₀ ∧ q ≤ inner ℝ e (x - a)})
    (fun k x => ENNReal.ofReal (κ * heat ((j + 1 - k) * h) (z + γ • e - x))) (fun k => ?_)
    (fun k hk x => ?_) (fun k hk x hx => ENNReal.ofReal_le_ofReal (H k hk hx.1 x hx.2)) a
  · simpa using h1
  · rw [ofPred_and]
    exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (by fun_prop))
  · have hk' : (0 : ℝ) < j - k := by
      have : (k : ℝ) < j := by exact_mod_cast hk
      linarith
    have h2 : ∀ y, ENNReal.ofReal (heat h (y - x)) *
        ENNReal.ofReal (κ * heat ((j + 1 - (k + 1 : ℕ)) * h) (z + γ • e - y)) =
        ENNReal.ofReal κ * (ENNReal.ofReal (heat h (y - x)) *
          ENNReal.ofReal (heat ((j - k) * h) (z + γ • e - y))) := by
      intro y
      rw [ENNReal.ofReal_mul hκ, show (j : ℝ) + 1 - (k + 1 : ℕ) = j - k by push_cast; ring]
      ring
    simp_rw [h2]
    rw [lintegral_const_mul _ (by fun_prop),
      Unfold.lintegral_heat_mul_heat hh (by positivity), ENNReal.ofReal_mul hκ]
    refine le_of_eq ?_
    congr 3
    ring

/-- The whole time: the bound of the reflection principle. -/
theorem halfPlane_le (hh : 0 < h) (a z e : Plane) (he : ‖e‖ = 1) (q : ℝ)
    (hq : inner ℝ e (z - a) ≤ q) :
    armIntegral h a z ({w : Fin (j + 1) → Plane | ∃ k : Fin (j + 1),
        q ≤ inner ℝ e (w k - a)}.indicator 1) ≤
      ENNReal.ofReal (Real.exp (-(q * (q - inner ℝ e (z - a))) / ((j + 1) * h)) *
        heat ((j + 1) * h) (z - a)) := by
  set β : ℝ := inner ℝ e (z - a) with hβ
  have hset : {w : Fin (j + 1) → Plane | ∃ k : Fin (j + 1), q ≤ inner ℝ e (w k - a)} =
      {w : Fin (j + 1) → Plane | ∃ k : Fin (j + 1), ((k : ℕ) : ℝ) * h ≤ j * h ∧
        q ≤ inner ℝ e (w k - a)} := by
    ext w
    refine exists_congr fun k => ⟨fun hk => ⟨?_, hk⟩, fun hk => hk.2⟩
    have : ((k : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    exact mul_le_mul_of_nonneg_right this hh.le
  rw [hset]
  refine (tilt_le hh a z e _ q (2 * (q - β)) 1 zero_le_one fun k hk _ x hx => ?_).trans
    (le_of_eq ?_)
  · have hk' : (0 : ℝ) < j + 1 - k := by
      have : (k : ℝ) ≤ j := by exact_mod_cast hk
      linarith
    have ht : 0 < ((j : ℝ) + 1 - k) * h := by positivity
    rw [one_mul, heat_shift _ e z x _ he]
    refine le_mul_of_one_le_right (Unfold.heat_nonneg ht _) (Real.one_le_exp ?_)
    refine div_nonneg ?_ (by positivity)
    have h1 : inner ℝ e (z - x) = β - inner ℝ e (x - a) := by
      rw [hβ, ← inner_sub_right]
      congr 1
      abel
    have h2 : (2 * (2 * (q - β))) * inner ℝ e (z - x) ≤ (2 * (2 * (q - β))) * (β - q) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · rw [one_mul, heat_shift _ e z a _ he, mul_comm]
    congr 3
    have : ((j : ℝ) + 1) * h ≠ 0 := by positivity
    rw [← hβ]
    field_simp
    ring

/-- A short time: the drift of the arm does not matter. -/
theorem halfPlane_short_le (hh : 0 < h) (a z e : Plane) (he : ‖e‖ = 1) {q t₀ b : ℝ} (hq : 0 < q)
    (ht₀ : 0 < t₀) (hb : ‖z - a‖ ≤ b) (hδ : 2 * t₀ ≤ (j + 1) * h) :
    armIntegral h a z ({w : Fin (j + 1) → Plane | ∃ k : Fin (j + 1), ((k : ℕ) : ℝ) * h ≤ t₀ ∧
        q ≤ inner ℝ e (w k - a)}.indicator 1) ≤
      ENNReal.ofReal (Real.exp (-(q ^ 2 / (8 * t₀)) + q * (q + b) / (2 * ((j + 1) * h))) *
        heat ((j + 1) * h) (z - a)) := by
  set β : ℝ := inner ℝ e (z - a) with hβ
  set δ : ℝ := (j + 1) * h with hδ'
  have hδ0 : 0 < δ := by positivity
  have hβb : |β| ≤ b := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [he, one_mul]
  set γ : ℝ := q * δ / (2 * t₀) with hγ
  have hγ0 : 0 < γ := by positivity
  set X : ℝ := 2 * γ * (q - β) - γ ^ 2 with hX
  refine (tilt_le hh a z e t₀ q γ (Real.exp (-X / (4 * δ) + |X| * t₀ / (2 * δ ^ 2)))
    (Real.exp_pos _).le fun k hk hkt x hx => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · set t : ℝ := (j + 1 - k) * h with ht
    have ht' : t = δ - k * h := by rw [ht, hδ']; ring
    have ht1 : δ / 2 ≤ t := by linarith
    have ht2 : t ≤ δ := by
      have : 0 ≤ (k : ℝ) * h := by positivity
      linarith
    have ht0 : 0 < t := by linarith
    rw [heat_shift _ e z x _ he, mul_left_comm, ← Real.exp_add]
    refine le_mul_of_one_le_right (Unfold.heat_nonneg ht0 _) (Real.one_le_exp ?_)
    have h1 : inner ℝ e (z - x) = β - inner ℝ e (x - a) := by
      rw [hβ, ← inner_sub_right]
      congr 1
      abel
    have h2 : X ≤ -(2 * γ * inner ℝ e (z - x) + γ ^ 2) := by
      have : 2 * γ * inner ℝ e (z - x) ≤ 2 * γ * (β - q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [hX]
      nlinarith
    have h3 : X / (4 * t) ≤ -(2 * γ * inner ℝ e (z - x) + γ ^ 2) / (4 * t) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : -X / (4 * δ) + X / (4 * t) = X * ((δ - t) / (4 * t * δ)) := by
      field_simp
      ring
    have h5 : (δ - t) / (4 * t * δ) ≤ t₀ / (2 * δ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : δ - t ≤ t₀ := by linarith
      have h7 : t₀ * (2 * δ * δ) ≤ t₀ * (4 * t * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ ht₀.le
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h6 (show 0 ≤ 2 * δ ^ 2 by positivity)]
    have h8 : 0 ≤ (δ - t) / (4 * t * δ) := div_nonneg (by linarith) (by positivity)
    have h9 : -(|X| * (t₀ / (2 * δ ^ 2))) ≤ X * ((δ - t) / (4 * t * δ)) := by
      have h10 : |X * ((δ - t) / (4 * t * δ))| ≤ |X| * (t₀ / (2 * δ ^ 2)) := by
        rw [abs_mul, abs_of_nonneg h8]
        exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      exact (abs_le.1 h10).1
    rw [← mul_div_assoc] at h9
    linarith
  · rw [heat_shift _ e z a _ he, mul_left_comm, ← Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Unfold.heat_nonneg hδ0 _)
    rw [← hβ]
    have h1 : |X| ≤ 2 * γ * (q + b) + γ ^ 2 := by
      have hβ' := abs_le.1 hβb
      rw [hX, abs_le]
      constructor
      · have : 2 * γ * (q - β) ≥ - (2 * γ * (q + b)) := by
          have : 0 ≤ γ * ((q - β) + (q + b)) := by
            refine mul_nonneg hγ0.le ?_
            linarith
          nlinarith
        linarith
      · have : 2 * γ * (q - β) ≤ 2 * γ * (q + b) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have : 0 ≤ γ ^ 2 := by positivity
        linarith
    have h2 : |X| * t₀ / (2 * δ ^ 2) ≤ (2 * γ * (q + b) + γ ^ 2) * t₀ / (2 * δ ^ 2) := by gcongr
    have h3 : (2 * γ * (q + b) + γ ^ 2) * t₀ / (2 * δ ^ 2) =
        q ^ 2 / (8 * t₀) + q * (q + b) / (2 * δ) := by
      rw [hγ]
      field_simp
      ring
    have h4 : -X / (4 * δ) + -(2 * γ * β + γ ^ 2) / (4 * δ) = -(q ^ 2 / (4 * t₀)) := by
      rw [hX, hγ]
      field_simp
      ring
    have h5 : q ^ 2 / (4 * t₀) = q ^ 2 / (8 * t₀) + q ^ 2 / (8 * t₀) := by
      field_simp
      ring
    linarith

/-! ### Four directions -/

/-- The four unit vectors along the axes. -/
def direction (p : Fin 2 × Bool) : Plane := EuclideanSpace.single p.1 (if p.2 then 1 else -1)

theorem norm_direction (p : Fin 2 × Bool) : ‖direction p‖ = 1 := by
  have h1 : ‖direction p‖ ^ 2 = 1 := by
    rw [Unfold.norm_sq_plane]
    obtain ⟨i, b⟩ := p
    fin_cases i <;> cases b <;> simp [direction]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

theorem inner_direction (p : Fin 2 × Bool) (v : Plane) :
    inner ℝ (direction p) v = (if p.2 then 1 else -1) * v p.1 := by
  unfold direction
  rw [EuclideanSpace.inner_single_left]
  split_ifs <;> simp

theorem exists_direction {r : ℝ} (hr : 0 ≤ r) {v : Plane} (hv : r ≤ ‖v‖) :
    ∃ p, 7 / 10 * r ≤ inner ℝ (direction p) v := by
  have h1 : ∃ i, 7 / 10 * r ≤ |v i| := by
    by_contra hcon
    push Not at hcon
    have h2 := Unfold.norm_sq_plane v
    have h3 : r ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hr hv 2
    have h4 : v 0 ^ 2 ≤ (7 / 10 * r) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcon 0).le 2
    have h5 : v 1 ^ 2 ≤ (7 / 10 * r) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcon 1).le 2
    have h6 : 0 < r := by
      have := (abs_nonneg _).trans_lt (hcon 0)
      linarith
    nlinarith
  obtain ⟨i, hi⟩ := h1
  rcases le_total 0 (v i) with h2 | h2
  · refine ⟨(i, true), ?_⟩
    rw [inner_direction]
    simpa [abs_of_nonneg h2] using hi
  · refine ⟨(i, false), ?_⟩
    rw [inner_direction]
    simpa [abs_of_nonpos h2] using hi

/-- The weight of a union of events. -/
theorem arm_union_le (h : ℝ) (a z : Plane) {ι : Type*} (s : Finset ι)
    {E : Set (Fin (j + 1) → Plane)} {F : ι → Set (Fin (j + 1) → Plane)} (hE : MeasurableSet E)
    (hF : ∀ i, MeasurableSet (F i)) (hEF : ∀ w, w 0 = a → w ∈ E → ∃ i ∈ s, w ∈ F i) :
    armIntegral h a z (E.indicator 1) ≤ ∑ i ∈ s, armIntegral h a z ((F i).indicator 1) := by
  rw [← arm_sum h a z s fun i => measurable_one.indicator (hF i)]
  refine arm_mono h a z (measurable_one.indicator hE)
    (Finset.measurable_fun_sum _ fun i _ => measurable_one.indicator (hF i)) fun w hw => ?_
  by_cases hwE : w ∈ E
  · obtain ⟨i, hi, hwi⟩ := hEF w hw hwE
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => zero_le) hi)
    rw [indicator_of_mem hwE, indicator_of_mem hwi]
  · rw [indicator_of_notMem hwE]
    exact zero_le

theorem measurableSet_halfPlane (h a) (e : Plane) (t₀ q : ℝ) (j : ℕ) :
    MeasurableSet {w : Fin (j + 1) → Plane | ∃ k : Fin (j + 1), ((k : ℕ) : ℝ) * h ≤ t₀ ∧
        q ≤ inner ℝ e (w k - a)} := by
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun k => ?_
  rw [ofPred_and]
  exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (by fun_prop))

theorem measurableSet_confined (r : ℝ) (j : ℕ) :
    MeasurableSet {w : Fin (j + 1) → Plane | Confined r w} := by
  unfold Confined
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const

/-- **Escape.** -/
theorem escape_le (hh : 0 < h) {s : ℝ} (hs : 0 < s) (a z : Plane) (hz : ‖z - a‖ ≤ 6 * s) :
    armIntegral h a z ({w : Fin (j + 1) → Plane | ¬Confined (10 * s) w}.indicator 1) ≤
      ENNReal.ofReal (4 * Real.exp (-7 * s ^ 2 / ((j + 1) * h)) * heat ((j + 1) * h) (z - a)) := by
  have hδ : 0 < ((j : ℝ) + 1) * h := by positivity
  have hF : ∀ p, MeasurableSet {w : Fin (j + 1) → Plane | ∃ k : Fin (j + 1),
      7 * s ≤ inner ℝ (direction p) (w k - a)} := fun p => by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const (by fun_prop)
  refine (arm_union_le h a z Finset.univ (measurableSet_confined _ _).compl hF
    fun w hw hE => ?_).trans ?_
  · have hE' : ¬Confined (10 * s) w := hE
    unfold Confined at hE'
    push Not at hE'
    obtain ⟨k, hk⟩ := hE'
    obtain ⟨p, hp⟩ := exists_direction (by positivity) hk.le
    exact ⟨p, Finset.mem_univ _, k, by rw [hw] at hp; linarith⟩
  · have hb : ∀ p, armIntegral h a z ({w : Fin (j + 1) → Plane | ∃ k : Fin (j + 1),
        7 * s ≤ inner ℝ (direction p) (w k - a)}.indicator 1) ≤
        ENNReal.ofReal (Real.exp (-7 * s ^ 2 / ((j + 1) * h)) * heat ((j + 1) * h) (z - a)) := by
      intro p
      have hβ : inner ℝ (direction p) (z - a) ≤ 6 * s := by
        refine (real_inner_le_norm _ _).trans ?_
        rwa [norm_direction, one_mul]
      refine (halfPlane_le hh a z _ (norm_direction p) (7 * s) (by linarith)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Unfold.heat_nonneg hδ _)
      refine div_le_div_of_nonneg_right ?_ hδ.le
      nlinarith
    refine (Finset.sum_le_sum fun p _ => hb p).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    rw [mul_assoc, ENNReal.ofReal_mul (p := 4) (by norm_num)]
    norm_num

end BoseGas2D.Gas.ContactBound
