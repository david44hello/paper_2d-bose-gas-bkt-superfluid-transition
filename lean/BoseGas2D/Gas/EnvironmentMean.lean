-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.SlabMean
import BoseGas2D.Gas.RemovalBoxes

/-!
# Failures of several kinds near many boxes

Sums and monotonicity of the mean over the paths. If for each of finitely many kinds of failure the
probability that all boxes of a set `U` fail is at most `q'^{|U|}`, then the probability that every box of
`V` has a failure of some kind nearby is at most `q^{|V|}`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Environment

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {m n j : ℕ}

theorem measurable_legsWeight (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m n j : ℕ) :
    Measurable fun w : Legs n j => legsWeight v L T m w := by
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  simp_rw [Slab.legsWeight_eq hL m hh]
  exact (Slab.measurable_pathWeight hL hh (fun _ => (Slab.isPotential_energy hv L m).measurable_exp _)
    j).comp (Slab.swap_measurable n j)

theorem gridMean_mono {F G : Legs n j → ℝ≥0∞} (h : ∀ w, F w ≤ G w) :
    gridMean v L T m F ≤ gridMean v L T m G := by
  unfold gridMean
  gcongr with w
  exact h w

theorem gridMean_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (F : Legs n j → ℝ≥0∞) :
    gridMean v L T m (fun w => c * F w) = c * gridMean v L T m F := by
  unfold gridMean
  simp_rw [mul_left_comm _ c]
  rw [lintegral_const_mul' _ _ hc, mul_left_comm]

theorem gridMean_sum (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) {α : Type*} (I : Finset α)
    {F : α → Legs n j → ℝ≥0∞} (hF : ∀ a, Measurable (F a)) :
    gridMean v L T m (fun w => ∑ a ∈ I, F a w) = ∑ a ∈ I, gridMean v L T m (F a) := by
  unfold gridMean
  simp_rw [Finset.mul_sum]
  have h : ∀ a ∈ I, Measurable fun w : Legs n j => legsWeight v L T m w * F a w := fun a _ =>
    (measurable_legsWeight hv hL hT m n j).mul (hF a)
  rw [lintegral_finsetSum _ h,
    Finset.mul_sum]

/-! ### Neighbouring boxes -/

theorem mem_boxNear_singleton {k : ℕ} [NeZero k] {r : ℕ} {x y : Fin 2 → ZMod k} :
    y ∈ boxNear r {x} ↔ ∀ i, (y i - x i).valMinAbs.natAbs ≤ r := by
  simp [boxNear]

theorem boxNear_symm {k : ℕ} [NeZero k] {r : ℕ} {x y : Fin 2 → ZMod k} (h : y ∈ boxNear r {x}) :
    x ∈ boxNear r {y} := by
  rw [mem_boxNear_singleton] at h ⊢
  intro i
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  exact h i

theorem mem_boxNear_of_mem {k : ℕ} [NeZero k] {r : ℕ} {V : Finset (Fin 2 → ZMod k)}
    {x y : Fin 2 → ZMod k} (hx : x ∈ V) (h : y ∈ boxNear r {x}) : y ∈ boxNear r V := by
  rw [mem_boxNear_singleton] at h
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, hx, h⟩

/-- If every `x ∈ V` has a failure of some kind nearby, then for one kind many boxes fail. -/
theorem exists_many_failures {κ : Type} [Fintype κ] {k : ℕ} [NeZero k] (r : ℕ)
    (F : κ → Finset (Fin 2 → ZMod k)) {V : Finset (Fin 2 → ZMod k)} (hV : V.Nonempty)
    (h : ∀ x ∈ V, ∃ t, ∃ y ∈ boxNear r {x}, y ∈ F t) :
    ∃ t, V.card ≤ Fintype.card κ * (2 * r + 1) ^ 2 * (F t).card := by
  classical
  by_contra! hcon
  have h1 : V ⊆ Finset.univ.biUnion fun t => boxNear r (F t) := by
    intro x hx
    obtain ⟨t, y, hy, hyF⟩ := h x hx
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, mem_boxNear_of_mem hyF (boxNear_symm hy)⟩
  have h2 : V.card ≤ ∑ t, (F t).card * (2 * r + 1) ^ 2 :=
    (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun t _ => Removal.card_boxNear_le r (F t)))
  obtain ⟨x, hx⟩ := hV
  obtain ⟨t₀, -⟩ := h x hx
  have h3 : Fintype.card κ * ∑ t, (F t).card * (2 * r + 1) ^ 2 < Fintype.card κ * V.card := by
    calc _ = ∑ t, Fintype.card κ * (2 * r + 1) ^ 2 * (F t).card := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ < ∑ _t : κ, V.card := Finset.sum_lt_sum_of_nonempty ⟨t₀, Finset.mem_univ _⟩ fun t _ => hcon t
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact absurd (Nat.mul_le_mul_left (Fintype.card κ) h2) (not_le.2 h3)

/-! ### The union bound -/

open Classical in
theorem gridMean_failures_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) {κ : Type} [Fintype κ]
    {k : ℕ} [NeZero k] (r : ℕ) (E : κ → (Fin 2 → ZMod k) → Set (Legs n j))
    (hE : ∀ t y, MeasurableSet (E t y)) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hp : ∀ t (U : Finset (Fin 2 → ZMod k)), U.Nonempty →
      gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, w ∈ E t y then 1 else 0) ≤
        ENNReal.ofReal ((q ^ (Fintype.card κ * (2 * r + 1) ^ 2)) ^ U.card))
    {V : Finset (Fin 2 → ZMod k)} (hV : V.Nonempty) {G : Legs n j → Prop}
    (hG : ∀ w, G w → ∀ x ∈ V, ∃ t, ∃ y ∈ boxNear r {x}, w ∈ E t y) :
    gridMean v L T m (fun w : Legs n j => if G w then 1 else 0) ≤
      ENNReal.ofReal ((Fintype.card κ * 2 ^ ((2 * r + 1) ^ 2) * q) ^ V.card) := by
  set M := Fintype.card κ * (2 * r + 1) ^ 2 with hM
  set I : Finset (κ × Finset (Fin 2 → ZMod k)) :=
    (Finset.univ ×ˢ (boxNear r V).powerset).filter fun a => V.card ≤ M * a.2.card with hI
  have hmeas : ∀ a : κ × Finset (Fin 2 → ZMod k),
      Measurable fun w : Legs n j => if ∀ y ∈ a.2, w ∈ E a.1 y then (1 : ℝ≥0∞) else 0 := by
    intro a
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {w : Legs n j | ∀ y ∈ a.2, w ∈ E a.1 y} = ⋂ y ∈ a.2, E a.1 y := by
      ext w
      simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun y _ => hE _ y
  have hstep : ∀ w : Legs n j, (if G w then (1 : ℝ≥0∞) else 0) ≤
      ∑ a ∈ I, if ∀ y ∈ a.2, w ∈ E a.1 y then (1 : ℝ≥0∞) else 0 := by
    intro w
    split_ifs with hw
    · obtain ⟨t, ht⟩ := exists_many_failures r (fun t => (boxNear r V).filter fun y => w ∈ E t y) hV
        fun x hx => by
          obtain ⟨t, y, hy, hyE⟩ := hG w hw x hx
          exact ⟨t, y, hy, Finset.mem_filter.2 ⟨mem_boxNear_of_mem hx hy, hyE⟩⟩
      have hmem : (t, (boxNear r V).filter fun y => w ∈ E t y) ∈ I := by
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, ht⟩
        exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
      refine le_trans ?_ (Finset.single_le_sum (fun a _ => zero_le) hmem)
      rw [ite_eq_left]
      exact fun y hy => (Finset.mem_filter.1 hy).2
    · exact zero_le
  have hterm : ∀ a ∈ I, gridMean v L T m (fun w : Legs n j =>
      if ∀ y ∈ a.2, w ∈ E a.1 y then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (q ^ V.card) := by
    intro a ha
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 : a.2.Nonempty := by
      rw [← Finset.card_pos]
      by_contra h3
      have h4 : a.2.card = 0 := by omega
      rw [h4, mul_zero] at h1
      exact absurd (Finset.card_pos.2 hV) (by omega)
    refine (hp a.1 a.2 h2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hq hq1 h1
  have hcard : I.card ≤ Fintype.card κ * 2 ^ (V.card * (2 * r + 1) ^ 2) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_univ, Finset.card_powerset]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Removal.card_boxNear_le r V))
  calc _ ≤ gridMean v L T m (fun w : Legs n j =>
        ∑ a ∈ I, if ∀ y ∈ a.2, w ∈ E a.1 y then (1 : ℝ≥0∞) else 0) := gridMean_mono hstep
    _ = ∑ a ∈ I, gridMean v L T m (fun w : Legs n j =>
        if ∀ y ∈ a.2, w ∈ E a.1 y then (1 : ℝ≥0∞) else 0) :=
        gridMean_sum hv.measurable hL hT I hmeas
    _ ≤ I.card • ENNReal.ofReal (q ^ V.card) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ ENNReal.ofReal ((Fintype.card κ * 2 ^ (V.card * (2 * r + 1) ^ 2) : ℕ) * q ^ V.card) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        gcongr
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hκ : (Fintype.card κ : ℝ) ≤ (Fintype.card κ : ℝ) ^ V.card := by
          rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
          · rw [h]
            rw [Nat.cast_zero]
            positivity
          · exact le_self_pow₀ (by exact_mod_cast h) (Finset.card_pos.2 hV).ne'
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm ((2 * r + 1) ^ 2) V.card]
        push_cast
        gcongr

open Classical in
/-- **Union bound.** The number `q'` depends on `q`, on the number of kinds and on the radius only. -/
theorem exists_union_bound (κ : Type) [Fintype κ] [Nonempty κ] (r : ℕ) (q : ℝ) (hq : 0 < q) :
    ∃ q' : ℝ, 0 < q' ∧ q' ≤ 1 ∧ ∀ {v : ℝ → ℝ≥0∞} (_ : IsRepulsive v) {L T : ℝ} (_ : 0 < L) (_ : 0 < T)
      (m n j k : ℕ) [NeZero k] (E : κ → (Fin 2 → ZMod k) → Set (Legs n j)),
      (∀ t y, MeasurableSet (E t y)) →
      (∀ t (U : Finset (Fin 2 → ZMod k)), U.Nonempty →
        gridMean v L T m (fun w : Legs n j => if ∀ y ∈ U, w ∈ E t y then 1 else 0) ≤
          ENNReal.ofReal (q' ^ U.card)) →
      ∀ (V : Finset (Fin 2 → ZMod k)) (G : Legs n j → Prop),
        (∀ w, G w → ∀ x ∈ V, ∃ t, ∃ y ∈ boxNear r {x}, w ∈ E t y) →
        gridMean v L T m (fun w : Legs n j => if G w then 1 else 0) ≤ ENNReal.ofReal (q ^ V.card) := by
  set c : ℝ := Fintype.card κ * 2 ^ ((2 * r + 1) ^ 2) with hc
  have hκ : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le hκ (one_le_pow₀ (by norm_num))
  have hc0 : 0 < c := by linarith
  have hm : 0 < min q 1 := lt_min hq one_pos
  set p := min q 1 / c with hp
  have hp0 : 0 < p := div_pos hm hc0
  have hp1 : p ≤ 1 := (div_le_one hc0).2 ((min_le_right _ _).trans hc1)
  refine ⟨p ^ (Fintype.card κ * (2 * r + 1) ^ 2), pow_pos hp0 _, pow_le_one₀ hp0.le hp1, ?_⟩
  intro v hv L T hL hT m n j k _ E hE hU V G hG
  rcases V.eq_empty_or_nonempty with rfl | hV
  · rw [Finset.card_empty, pow_zero, ENNReal.ofReal_one]
    refine (gridMean_mono (G := fun _ => 1) fun w => ?_).trans (gridMean_one hv hL hT m n j).le
    split_ifs <;> simp
  · refine (gridMean_failures_le hv hL hT r E hE hp0.le hp1 hU hV hG).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hc]
    have h1 : c * p = min q 1 := by rw [hp]; field_simp
    rw [h1]
    exact pow_le_pow_left₀ hm.le (min_le_left _ _) _

end BoseGas2D.Gas.Environment
