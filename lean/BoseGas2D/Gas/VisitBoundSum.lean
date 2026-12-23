-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.UnfoldHeat
import BoseGas2D.Gas.FieldBoundBoxes
import BoseGas2D.Gas.VisitBoundBoxes
import BoseGas2D.Gas.VisitBoundBridge
import BoseGas2D.Gas.VisitBoundPoint

/-!
# The bridge bound for the number of visits

The weighted number of visits of one path, and the bound of its bridge integral, summed over the bins of
the diameter.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.VisitBound

/-! ### Two sums -/

theorem exp_neg_sq_le {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Real.exp (-κ * (n : ℝ) ^ 2) ≤ Real.exp (-κ * n) := by
  refine Real.exp_le_exp.2 ?_
  have h : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  nlinarith

theorem summable_colour {κ : ℝ} (hκ : 0 < κ) :
    Summable fun n : ℕ => (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-κ * (n : ℝ) ^ 2) := by
  have h2 := (Real.summable_pow_mul_exp_neg_nat_mul 2 hκ).mul_left 4
  have h1 := (Real.summable_pow_mul_exp_neg_nat_mul 1 hκ).mul_left 4
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hκ
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((h2.add h1).add h0)
  calc _ ≤ (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-κ * n) :=
        mul_le_mul_of_nonneg_left (exp_neg_sq_le hκ n) (by positivity)
    _ = _ := by ring

theorem summable_bin {κ : ℝ} (hκ : 0 < κ) :
    Summable fun n : ℕ => Real.exp (-κ * (n : ℝ) ^ 2) := by
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hκ
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) h0
  rw [pow_zero, one_mul]
  exact exp_neg_sq_le hκ n

theorem exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by linarith [Real.add_one_le_exp x])

/-! ### The weighted number of visits -/

variable {k : ℕ} [NeZero k]

open Classical in
/-- The weighted number of visits of a path of the class `S`. -/
@[expose] noncomputable def visitFun (L : ℝ) (A : ℕ) (U : Finset (Fin 2 → ZMod k)) (lam : ℝ) {r : ℕ}
    (S : Set (Fin (r + 1) → Plane)) (w : Fin (r + 1) → Plane) : ℝ :=
  lam * ((U.filter fun c => w ∈ S ∧ Visits L A c w).card : ℝ)

theorem visitFun_nonneg (L : ℝ) (A : ℕ) (U : Finset (Fin 2 → ZMod k)) {lam : ℝ} (hlam : 0 ≤ lam)
    {r : ℕ} (S : Set (Fin (r + 1) → Plane)) (w : Fin (r + 1) → Plane) :
    0 ≤ visitFun L A U lam S w :=
  mul_nonneg hlam (Nat.cast_nonneg _)

theorem measurable_visitFun (L : ℝ) (A : ℕ) (U : Finset (Fin 2 → ZMod k)) (lam : ℝ) {r : ℕ}
    {S : Set (Fin (r + 1) → Plane)} (hS : MeasurableSet S) : Measurable (visitFun L A U lam S) := by
  classical
  have h : visitFun L A U lam S = fun w => lam * ∑ c ∈ U,
      (S ∩ {w | Visits L A c w}).indicator (fun _ => (1 : ℝ)) w := by
    funext w
    rw [visitFun, Finset.card_filter]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : w ∈ S ∧ Visits L A c w
    · rw [indicator_of_mem (show w ∈ S ∩ {w | Visits L A c w} from h1)]
      simp [h1]
    · rw [indicator_of_notMem (show w ∉ S ∩ {w | Visits L A c w} from h1)]
      simp [h1]
  rw [h]
  exact (Finset.measurable_sum _ fun c _ =>
    measurable_const.indicator (hS.inter (measurableSet_visits L A c r))).const_mul lam

theorem visitFun_add_period {L : ℝ} (hL : 0 < L) (A : ℕ) (U : Finset (Fin 2 → ZMod k)) (lam : ℝ)
    {r : ℕ} {S : Set (Fin (r + 1) → Plane)}
    (hS : ∀ w (u : Fin 2 → ℤ), (fun i => w i + period L u) ∈ S ↔ w ∈ S)
    (w : Fin (r + 1) → Plane) (u : Fin 2 → ℤ) :
    visitFun L A U lam S (fun i => w i + period L u) = visitFun L A U lam S w := by
  unfold visitFun
  classical
  refine congrArg (fun n : ℕ => lam * (n : ℝ)) (congrArg Finset.card (Finset.ext fun c => ?_))
  rw [Finset.mem_filter, Finset.mem_filter, hS, visits_add_period hL]

theorem visitFun_eq_zero (L : ℝ) (A : ℕ) (U : Finset (Fin 2 → ZMod k)) (lam : ℝ) {r : ℕ}
    {S : Set (Fin (r + 1) → Plane)} {w : Fin (r + 1) → Plane}
    (h : ¬(w ∈ S ∧ ∃ c ∈ U, Visits L A c w)) : visitFun L A U lam S w = 0 := by
  classical
  have h1 : (U.filter fun c => w ∈ S ∧ Visits L A c w) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun c hc hcw => h ⟨hcw.1, c, hc, hcw.2⟩
  rw [visitFun, h1]
  simp

open Classical in
theorem visitFun_of_mem (L : ℝ) (A : ℕ) (U : Finset (Fin 2 → ZMod k)) (lam : ℝ) {r : ℕ}
    {S : Set (Fin (r + 1) → Plane)} {w : Fin (r + 1) → Plane} (h : w ∈ S) :
    visitFun L A U lam S w = lam * ((U.filter fun c => Visits L A c w).card : ℝ) := by
  simp only [visitFun, h, true_and]

/-! ### The bridge bound -/

/-- **The bridge bound.** `M` is the distance in boxes from `x` and `x'` to `U`. -/
theorem bridge_visitFun_le {L h g lam κ κ₁ κ₂ C₁ σ₁ σ₂ : ℝ} {A r M : ℕ}
    {U : Finset (Fin 2 → ZMod k)} {S : Set (Fin (r + 1) → Plane)} {x x' : Plane} (hL : 0 < L)
    (hh : 0 < h) (hr : 1 ≤ r) (hS : IsRareTest L h g S)
    (hlong : ∀ i : ℕ, IsRareTest L h (κ₁ * (i : ℝ) ^ 2 - C₁)
      {w : Fin (r + 1) → Plane | IsLong (i * √(r * h)) w})
    (hM : ∀ n, boxOf L k x ∈ boxNear n U → boxOf L k x' ∈ boxNear n U → M ≤ n)
    (hδs : r * h ≤ 2 * (L / k) ^ 2) (hσ₁ : 0 < σ₁) (hσ₁s : σ₁ ≤ 4 * (L / k) ^ 2)
    (hσ₂ : 0 < σ₂) (hσ₂s : σ₂ ≤ 4 * (L / k) ^ 2) (hg : 0 ≤ g) (hlam : 0 ≤ lam)
    (hlamg : lam ≤ κ * g) (hlamδ : lam * (r * h) ≤ κ * (L / k) ^ 2)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκA : 16 * (2 * (A : ℝ) + 3) ^ 2 * κ ≤ 1) (hκκ₁ : 256 * κ ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hκ₂1 : 256 * κ₂ ≤ 1) (hκ₂κ₁ : 512 * κ₂ ≤ κ₁) (hκ₁ : 0 < κ₁) (hC₁ : 0 ≤ C₁)
    (hbig : 4 * Real.exp (((A : ℝ) + 1) ^ 2 + 17 + C₁ / 2) * Real.exp (-(g / 4)) *
      ∑' i : ℕ, Real.exp (-(κ₁ / 4) * (i : ℝ) ^ 2) ≤ 1) :
    bridgeIntegral h σ₁ σ₂ r (fun w => ENNReal.ofReal (Real.exp (visitFun L A U lam S w) - 1)) x x' ≤
      ENNReal.ofReal (Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
        heat (2 * (σ₁ + r * h + σ₂)) (x' - x)) := by
  classical
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hδ : 0 < r * h := by positivity
  set H := heat (2 * (σ₁ + r * h + σ₂)) (x' - x)
  have hH : 0 ≤ H := Unfold.heat_nonneg (by positivity) _
  set E := Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  let a : ℕ → ℝ := fun i =>
    E * (4 * Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)))
  have ha : ∀ i, 0 ≤ a i := fun i => by positivity
  have h1 : bridgeIntegral h σ₁ σ₂ r
      (fun w => ENNReal.ofReal (Real.exp (visitFun L A U lam S w) - 1)) x x' ≤
        ∑' i, ENNReal.ofReal (a i) *
          bridgeIntegral h (2 * σ₁) (2 * σ₂) r ((S ∩ longSet (r * h) r i).indicator 1) x x' := by
    refine bridgeIntegral_le_tsum (S := fun i => S ∩ longSet (r * h) r i)
      (fun i => hS.measurable.inter (measurableSet_longSet (hlong i).measurable)) fun w => ?_
    by_cases hw : w ∈ S ∧ ∃ c ∈ U, Visits L A c w
    · obtain ⟨i, hi, hd⟩ := exists_bin hδ w
      refine le_trans ?_ (ENNReal.le_tsum i)
      rw [indicator_of_mem (show w ∈ S ∩ longSet (r * h) r i from ⟨hw.1, hi⟩), Pi.one_apply, mul_one,
        ← ENNReal.ofReal_mul (Unfold.heat_nonneg hσ₁ _),
        ← ENNReal.ofReal_mul (mul_nonneg (Unfold.heat_nonneg hσ₁ _) (Unfold.heat_nonneg hσ₂ _)),
        ← ENNReal.ofReal_mul (Unfold.heat_nonneg (by positivity) _), ← ENNReal.ofReal_mul (ha i)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := weight_le (κ₁ := κ₁) (κ₂ := κ₂) hL hM hd hw.2 hδ hδs hσ₁ hσ₁s hσ₂ hσ₂s hg hlam hlamg
        hlamδ hκ hκ1 hκA hκκ₁ hκ₂ hκ₂1 hκ₂κ₁
      rw [visitFun_of_mem L A U lam hw.1]
      refine le_trans ?_ h2
      rw [mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (Unfold.heat_nonneg hσ₁ _) (Unfold.heat_nonneg hσ₂ _))
    · rw [visitFun_eq_zero L A U lam hw]
      simp
  have h2 : ∀ i : ℕ, ENNReal.ofReal (a i) *
      bridgeIntegral h (2 * σ₁) (2 * σ₂) r ((S ∩ longSet (r * h) r i).indicator 1) x x' ≤
        ENNReal.ofReal (E * H * (4 * Real.exp (((A : ℝ) + 1) ^ 2 + 17 + C₁ / 2) *
          Real.exp (-(g / 4))) * Real.exp (-(κ₁ / 4) * (i : ℝ) ^ 2)) := by
    intro i
    refine (mul_le_mul_right (bridgeIntegral_bin_le hS hg hC₁ i (hlong i) hh hr
      (σ₁ := 2 * σ₁) (σ₂ := 2 * σ₂) (by positivity) (by positivity) x x') _).trans ?_
    rw [← ENNReal.ofReal_mul (ha i)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : heat (2 * σ₁ + 2 * (r * h) + 2 * σ₂) (x' - x) = H := by
      simp only [H]
      congr 1
      ring
    rw [h3]
    have h4 : Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) *
        Real.exp (-((g + κ₁ * (i : ℝ) ^ 2 - C₁) / 2)) ≤
          Real.exp (((A : ℝ) + 1) ^ 2 + 17 + C₁ / 2) * Real.exp (-(g / 4)) *
            Real.exp (-(κ₁ / 4) * (i : ℝ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ κ₁ * (i : ℝ) ^ 2 := by positivity
      linarith
    calc _ = E * H * 4 * (Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) *
          Real.exp (-((g + κ₁ * (i : ℝ) ^ 2 - C₁) / 2))) := by simp only [a]; ring
      _ ≤ E * H * 4 * (Real.exp (((A : ℝ) + 1) ^ 2 + 17 + C₁ / 2) * Real.exp (-(g / 4)) *
            Real.exp (-(κ₁ / 4) * (i : ℝ) ^ 2)) := by gcongr
      _ = _ := by ring
  refine h1.trans ((ENNReal.tsum_le_tsum h2).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
    ((summable_bin (by positivity : 0 < κ₁ / 4)).mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = E * H * (4 * Real.exp (((A : ℝ) + 1) ^ 2 + 17 + C₁ / 2) * Real.exp (-(g / 4)) *
        ∑' i : ℕ, Real.exp (-(κ₁ / 4) * (i : ℝ) ^ 2)) := by ring
    _ ≤ E * H * 1 := by gcongr
    _ = _ := mul_one _

/-! ### The sums over the colours -/

theorem sum_colours_le {κ g : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∑ d : Fin n, (2 * (d : ℝ) + 1) ^ 2 * Real.exp (-(g / 16 + κ * (d : ℝ) ^ 2)) ≤
      Real.exp (-(g / 16)) * ∑' i : ℕ, (2 * (i : ℝ) + 1) ^ 2 * Real.exp (-κ * (i : ℝ) ^ 2) := by
  have h1 : ∀ i : ℕ, (2 * (i : ℝ) + 1) ^ 2 * Real.exp (-(g / 16 + κ * (i : ℝ) ^ 2)) =
      Real.exp (-(g / 16)) * ((2 * (i : ℝ) + 1) ^ 2 * Real.exp (-κ * (i : ℝ) ^ 2)) := by
    intro i
    rw [neg_add, Real.exp_add, neg_mul]
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (2 * (i : ℝ) + 1) ^ 2 * Real.exp (-κ * (i : ℝ) ^ 2))]
  gcongr
  exact (summable_colour hκ).sum_le_tsum _ fun i _ => by positivity

theorem sum_exp_colours_le {κ g : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∑ d : Fin n, Real.exp (-(g / 16 + κ * (d : ℝ) ^ 2)) ≤
      Real.exp (-(g / 16)) * ∑' i : ℕ, (2 * (i : ℝ) + 1) ^ 2 * Real.exp (-κ * (i : ℝ) ^ 2) := by
  refine (Finset.sum_le_sum fun d _ => ?_).trans (sum_colours_le hκ n)
  refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
  have : (0 : ℝ) ≤ (d : ℕ) := Nat.cast_nonneg _
  nlinarith

theorem sum_area_le {κ g a : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (U : Finset (Fin 2 → ZMod k)) (n : ℕ) :
    ∑ d : Fin n, a * ((boxNear (d : ℕ) U).card : ℝ) * Real.exp (-(g / 16 + κ * (d : ℝ) ^ 2)) ≤
      a * U.card * (Real.exp (-(g / 16)) *
        ∑' i : ℕ, (2 * (i : ℝ) + 1) ^ 2 * Real.exp (-κ * (i : ℝ) ^ 2)) := by
  calc _ ≤ ∑ d : Fin n, a * U.card *
        ((2 * (d : ℝ) + 1) ^ 2 * Real.exp (-(g / 16 + κ * (d : ℝ) ^ 2))) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have h : ((boxNear (d : ℕ) U).card : ℝ) ≤ U.card * (2 * (d : ℝ) + 1) ^ 2 := by
          exact_mod_cast FieldBound.card_boxNear_le (d : ℕ) U
        calc _ ≤ a * (U.card * (2 * (d : ℝ) + 1) ^ 2) *
              Real.exp (-(g / 16 + κ * (d : ℝ) ^ 2)) := by gcongr
          _ = _ := by ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_colours_le hκ n

end BoseGas2D.Gas.VisitBound
