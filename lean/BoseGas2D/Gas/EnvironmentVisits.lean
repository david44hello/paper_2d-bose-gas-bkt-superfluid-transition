-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.EnvironmentMean
import BoseGas2D.Gas.Visits
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.RemovalBoxes

/-!
# Boxes with many visitors of a rare class

The probability that all boxes of a set are visited by many arms of a rare class, for arms that begin
at any time of the period.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Environment

/-- The positions of a leg at the times `a, …, a + r`. -/
def armAt {j r : ℕ} (a : ℕ) (ha : a + r ≤ j) (w : Fin (j + 1) → Plane) : Fin (r + 1) → Plane :=
  fun k => w ⟨a + k, by omega⟩

open Classical in
/-- The number of paths of the class `S` that visit the `A`-neighbourhood of the box `c`. -/
noncomputable def visitors (L : ℝ) {k : ℕ} [NeZero k] (A : ℕ) {n r : ℕ} (S : Set (Fin (r + 1) → Plane))
    (l : Fin n → Fin (r + 1) → Plane) (c : Fin 2 → ZMod k) : ℕ :=
  (Finset.univ.filter fun i => l i ∈ S ∧ Visits L A c (l i)).card

theorem one_le_visitors {L : ℝ} {k : ℕ} [NeZero k] {A n r : ℕ} {S : Set (Fin (r + 1) → Plane)}
    {l : Fin n → Fin (r + 1) → Plane} {c : Fin 2 → ZMod k} {i : Fin n} (h : l i ∈ S)
    (hv : Visits L A c (l i)) : 1 ≤ visitors L A S l c := by
  classical
  unfold visitors
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hv⟩⟩

theorem measurable_card_filter{α ι : Type*} [MeasurableSpace α] [Fintype ι] (P : ι → α → Prop)
    [∀ x, DecidablePred fun i => P i x] (h : ∀ i, MeasurableSet {x | P i x}) :
    Measurable fun x => ((Finset.univ.filter fun i => P i x).card : ℝ) := by
  simp_rw [Finset.card_filter]
  push_cast
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (h i) measurable_const measurable_const

theorem measurableSet_visits (L : ℝ) {k : ℕ} [NeZero k] (A : ℕ) (c : Fin 2 → ZMod k) (r : ℕ) :
    MeasurableSet {l : Fin (r + 1) → Plane | Visits L A c l} := by
  have : {l : Fin (r + 1) → Plane | Visits L A c l} =
      ⋃ i, (fun l : Fin (r + 1) → Plane => l i) ⁻¹' {x | boxOf L k x ∈ (boxNear A {c} : Set _)} := by
    ext l
    simp [Visits]
  rw [this]
  exact MeasurableSet.iUnion fun i => measurable_pi_apply i (Removal.measurableSet_boxOf L k _)

theorem visits_add_period {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (A : ℕ) (c : Fin 2 → ZMod k) {r : ℕ}
    (l : Fin (r + 1) → Plane) (u : Fin 2 → ℤ) :
    Visits L A c (fun k' => l k' + period L u) ↔ Visits L A c l := by
  unfold Visits
  simp_rw [Removal.boxOf_add_period hL]

theorem measurable_visitors (L : ℝ) {k : ℕ} [NeZero k] (A : ℕ) (n : ℕ) {r : ℕ}
    {S : Set (Fin (r + 1) → Plane)} (hS : MeasurableSet S) (c : Fin 2 → ZMod k) :
    Measurable fun l : Fin n → Fin (r + 1) → Plane => (visitors L A S l c : ℝ) := by
  classical
  unfold visitors
  refine measurable_card_filter
    (fun i (l : Fin n → Fin (r + 1) → Plane) => l i ∈ S ∧ Visits L A c (l i)) fun i => ?_
  have h1 : Measurable fun l : Fin n → Fin (r + 1) → Plane => l i := measurable_pi_apply i
  have h2 : MeasurableSet ((fun l : Fin n → Fin (r + 1) → Plane => l i) ⁻¹'
      (S ∩ {l | Visits L A c l})) := h1 (hS.inter (measurableSet_visits L A c r))
  exact h2

theorem visitors_add_period {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (A : ℕ) {n r : ℕ}
    {S : Set (Fin (r + 1) → Plane)} (hS : ∀ w (u : Fin 2 → ℤ), (fun k => w k + period L u) ∈ S ↔ w ∈ S)
    (l : Fin n → Fin (r + 1) → Plane) (u : Fin n → Fin 2 → ℤ) (c : Fin 2 → ZMod k) :
    visitors L A S (fun i k => l i k + period L (u i)) c = visitors L A S l c := by
  classical
  unfold visitors
  simp_rw [hS, visits_add_period hL]

theorem visitors_perm (L : ℝ) {k : ℕ} [NeZero k] (A : ℕ) {n r : ℕ} (S : Set (Fin (r + 1) → Plane))
    (l : Fin n → Fin (r + 1) → Plane) (π : Equiv.Perm (Fin n)) (c : Fin 2 → ZMod k) :
    visitors L A S (fun i => l (π i)) c = visitors L A S l c := by
  classical
  unfold visitors
  simp_rw [Finset.card_filter]
  exact Equiv.sum_comp π fun i => if l i ∈ S ∧ Visits L A c (l i) then 1 else 0

/-- The visits counted by boxes and by paths. -/
theorem sum_visitors (L : ℝ) {k : ℕ} [NeZero k] (A : ℕ) {n r : ℕ} (S : Set (Fin (r + 1) → Plane))
    (l : Fin n → Fin (r + 1) → Plane) (U : Finset (Fin 2 → ZMod k)) (P : Fin n → (Fin 2 → ZMod k) → Prop)
    [∀ i, DecidablePred (P i)] (hP : ∀ i c, P i c ↔ l i ∈ S ∧ Visits L A c (l i)) :
    ∑ c ∈ U, (visitors L A S l c : ℝ) = ∑ i, ((U.filter fun c => P i c).card : ℝ) := by
  classical
  unfold visitors
  simp_rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [hP]

theorem exp_bound {lam θ X q' : ℝ} (h : 2 * Real.exp (-(lam * θ) + X) ≤ q') {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (-(lam * (N * θ))) * (2 * Real.exp (N * X)) ≤ q' ^ N := by
  have h2 : (2 : ℝ) ≤ 2 ^ N := le_self_pow₀ (by norm_num) (by omega)
  calc _ = 2 * Real.exp (-(lam * θ) + X) ^ N := by
        rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ 2 ^ N * Real.exp (-(lam * θ) + X) ^ N := by gcongr
    _ = (2 * Real.exp (-(lam * θ) + X)) ^ N := (mul_pow _ _ _).symm
    _ ≤ _ := by gcongr

open Classical in
/-- The event that all boxes in `U` have at least `θ` visitors does not depend on the beginning of the
arms. -/
theorem gridMean_visitors_rotate {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) {j r k : ℕ} [NeZero k] (A : ℕ) {S : Set (Fin (r + 1) → Plane)} (hS : MeasurableSet S)
    (hper : ∀ w (u : Fin 2 → ℤ), (fun k => w k + period L u) ∈ S ↔ w ∈ S)
    (U : Finset (Fin 2 → ZMod k)) (θ : ℝ) (a : ℕ) (ha : a + r ≤ j) :
    gridMean v L T m (fun w : Legs n j =>
      if ∀ c ∈ U, θ ≤ visitors L A S (fun i => armAt a ha (w i)) c then 1 else 0) =
    gridMean v L T m (fun w : Legs n j =>
      if ∀ c ∈ U, θ ≤ visitors L A S (fun i (k : Fin (r + 1)) => w i ⟨k, by omega⟩) c then 1 else 0) := by
  have hFm : Measurable fun l : Fin n → Fin (r + 1) → Plane =>
      if ∀ c ∈ U, θ ≤ visitors L A S l c then (1 : ℝ≥0∞) else 0 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have : {l : Fin n → Fin (r + 1) → Plane | ∀ c ∈ U, θ ≤ visitors L A S l c} =
        ⋂ c ∈ U, {l | θ ≤ visitors L A S l c} := by
      ext l
      simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun c _ =>
      measurableSet_le measurable_const (measurable_visitors L A n hS c)
  exact gridMean_rotate hv hL hT m n a ha _ hFm
    (fun w u => by simp only [visitors_add_period hL A hper])
    (fun w π => by simp only [visitors_perm])

open Classical in
theorem indicator_visitors_le (L : ℝ) {k : ℕ} [NeZero k] (A : ℕ) {n r : ℕ} (S : Set (Fin (r + 1) → Plane))
    (l : Fin n → Fin (r + 1) → Plane) (U : Finset (Fin 2 → ZMod k)) {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    (if ∀ c ∈ U, θ ≤ visitors L A S l c then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (Real.exp (-(lam * (U.card * θ)))) * ENNReal.ofReal (Real.exp (lam *
          ∑ i, ((U.filter fun c => l i ∈ S ∧ Visits L A c (l i)).card : ℝ))) := by
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    rw [← sum_visitors L A S l U _ fun i c => Iff.rfl]
    have h1 : (U.card : ℝ) * θ ≤ ∑ c ∈ U, (visitors L A S l c : ℝ) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ h
    have h2 := mul_le_mul_of_nonneg_left h1 hlam
    linarith
  · exact zero_le

open Classical in
/-- **Boxes with many visitors.** -/
theorem exists_visitors_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) (A : ℕ) :
    ∃ κ C K g₀ ρ₁ : ℝ, 0 < κ ∧ 0 < C ∧ 1 ≤ K ∧ 0 < g₀ ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k q' q : ℕ) [NeZero k] (g lam θ p' : ℝ),
        L₁ ≤ L → 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 → K ≤ (L / k) ^ 2 * energyScale ρ →
        3 ≤ q' → q' ≤ q → 1 ≤ 1 / T / 2 ^ q' * energyScale ρ → 1 / T / 2 ^ q' * energyScale ρ ≤ 2 →
        g₀ ≤ g → 0 ≤ lam → lam ≤ κ * g → lam * (1 / T / 2 ^ q) ≤ κ * (L / k) ^ 2 →
        2 * Real.exp (-(lam * θ) + C * (ρ * (L / k) ^ 2) * Real.exp (-κ * g)) ≤ p' →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p → ∀ (U : Finset (Fin 2 → ZMod k)), U.Nonempty →
            ∀ r : ℕ, r = 2 ^ (p - q) → ∀ S : Set (Fin (r + 1) → Plane), IsRareTest L (1 / T / 2 ^ p) g S →
              ∀ (a : ℕ) (ha : a + r ≤ 2 ^ p - 1),
                gridMean v L T m (fun w : Legs n (2 ^ p - 1) =>
                  if ∀ c ∈ U, θ ≤ visitors L A S (fun i => armAt a ha (w i)) c then 1 else 0) ≤
                    ENNReal.ofReal (p' ^ U.card) := by
  obtain ⟨κ, C, K, g₀, ρ₁, hκ, hC, hK, hg₀, hρ₁, H⟩ := exists_visit_bound hv A
  refine ⟨κ, C, K, g₀, ρ₁, hκ, hC, hK, hg₀, hρ₁, fun ρ T hρ hρ' hT => ?_⟩
  obtain ⟨L₁, hL₁, H⟩ := H ρ T hρ hρ' hT
  refine ⟨L₁, hL₁, fun L m n k q' q _ g lam θ p' hL hm hn hK' hq3 hqq hu hu' hg hlam hlam' hlamδ hp' => ?_⟩
  have hLpos : 0 < L := hL₁.trans_le hL
  have hall : ∀ U : Finset (Fin 2 → ZMod k), ∃ p₀ : ℕ, ∀ p ≥ p₀, U.Nonempty → q ≤ p →
      ∀ S : Set (Fin (2 ^ (p - q) + 1) → Plane), IsRareTest L (1 / T / 2 ^ p) g S →
        gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp (lam *
          ∑ i, ((U.filter fun c =>
            (fun k' : Fin (2 ^ (p - q) + 1) => w i ⟨min k' (2 ^ p - 1), by omega⟩) ∈ S ∧
            Visits L A c fun k' : Fin (2 ^ (p - q) + 1) =>
              w i ⟨min k' (2 ^ p - 1), by omega⟩).card : ℝ)))) ≤
          ENNReal.ofReal (2 * Real.exp (C * (ρ * U.card * (L / k) ^ 2) * Real.exp (-κ * g))) := by
    intro U
    by_cases hU : U.Nonempty
    · obtain ⟨p₀, h⟩ := H L m n k q' q U g lam hL hm hn hK' hq3 hqq hu hu' hg hlam hlam' hlamδ hU
      exact ⟨p₀, fun p hp _ => h p hp⟩
    · exact ⟨0, fun p _ h => absurd h hU⟩
  obtain ⟨p₀, hp₀⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun U => Filter.eventually_atTop.2 (hall U))
  refine ⟨p₀, fun p hp hqp U hU r hr S hS a ha => ?_⟩
  subst hr
  have hmain := hp₀ p hp U hU hqp S hS
  have hpath : ∀ (w : Legs n (2 ^ p - 1)) (i : Fin n),
      (fun k' : Fin (2 ^ (p - q) + 1) => w i ⟨min k' (2 ^ p - 1), by omega⟩) =
        fun k : Fin (2 ^ (p - q) + 1) => w i ⟨k, by omega⟩ := by
    intro w i
    funext k'
    congr 1
    refine Fin.ext (min_eq_left ?_)
    have := k'.2
    omega
  simp only [hpath] at hmain
  rw [gridMean_visitors_rotate hv hLpos hT.1 m n A hS.measurable hS.periodic U θ a ha]
  have hN : 1 ≤ U.card := Finset.card_pos.2 hU
  refine (gridMean_mono fun w => indicator_visitors_le L A S
    (fun i (k : Fin (2 ^ (p - q) + 1)) => w i ⟨k, by omega⟩) U hlam θ).trans ?_
  rw [gridMean_const_mul ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hmain _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := exp_bound hp' hN
  rwa [show (U.card : ℝ) * (C * (ρ * (L / k) ^ 2) * Real.exp (-κ * g)) =
    C * (ρ * U.card * (L / k) ^ 2) * Real.exp (-κ * g) by ring] at h3

end BoseGas2D.Gas.Environment
