-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trotter

/-!
# The kernel of the Schrödinger semigroup on the plane

Bound by the free kernel, joint measurability, symmetry, the semigroup property at half the time and
the invariance under measure preserving symmetries of the potential.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Nat

namespace BoseGas2D.Gas.Galerkin

open BoseGas2D.Gas.Trotter

variable {ι : Type*} [Fintype ι] {U : (ι → Plane) → ℝ} {B : ℝ}

/-! ### The terms of the Dyson series -/

theorem abs_dyson_le (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Plane) : |dyson U k t X Y| ≤ (2 * B * t) ^ k / k ! * freeKernel t X Y := by
  have h0 : ∀ j : ℕ, 0 < t / ((j : ℝ) + 1) := fun j => by positivity
  have hm : ∀ j : ℕ, ((j : ℝ) + 1) * (t / ((j : ℝ) + 1)) = t := fun j => by field_simp
  have hs1 : ∀ᶠ j : ℕ in atTop, t / ((j : ℝ) + 1) * B ≤ 1 := by
    have : Tendsto (fun j : ℕ => t / ((j : ℝ) + 1) * B) atTop (𝓝 0) := by
      simpa using (tendsto_step t).mul_const B
    exact this.eventually (Iic_mem_nhds one_pos)
  have hl : Tendsto (fun j : ℕ => gridTerm (stepW U (t / (j + 1))) (t / (j + 1)) k j X Y) atTop
      (𝓝 (dyson U k t X Y)) := by
    refine tendsto_gridTerm hU hB k ht h0 (tendsto_step t) ?_ X Y
    simp_rw [hm]
    exact tendsto_const_nhds
  refine le_of_tendsto hl.abs ?_
  filter_upwards [hs1] with j hj
  have := (dominated_gridTerm_stepW hU hB (h0 j) hj j k (hm j).le).le X Y
  rwa [hm j] at this

theorem measurable_freeKernel_time : Measurable fun p : ℝ × (ι → Plane) × (ι → Plane) =>
    freeKernel p.1 p.2.1 p.2.2 := by
  unfold freeKernel heat
  fun_prop

theorem measurable_intervalIntegral {S : Type*} [MeasurableSpace S] {f : S × ℝ → ℝ}
    (hf : Measurable f) {b : S → ℝ} (hb : Measurable b) :
    Measurable fun x => ∫ s in (0 : ℝ)..b x, f (x, s) := by
  have h1 : Measurable fun p : S × ℝ => (Ioc 0 (b p.1)).indicator (fun s => f (p.1, s)) p.2 := by
    have : MeasurableSet {p : S × ℝ | p.2 ∈ Ioc 0 (b p.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
    exact hf.indicator this
  have h2 : Measurable fun p : S × ℝ => (Ioc (b p.1) 0).indicator (fun s => f (p.1, s)) p.2 := by
    have : MeasurableSet {p : S × ℝ | p.2 ∈ Ioc (b p.1) 0} :=
      (measurableSet_lt (hb.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact hf.indicator this
  have h3 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have h4 := (h2.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have : (fun x => ∫ s in (0 : ℝ)..b x, f (x, s)) = fun x =>
      (∫ s, (Ioc 0 (b x)).indicator (fun s => f (x, s)) s) -
        ∫ s, (Ioc (b x) 0).indicator (fun s => f (x, s)) s := by
    funext x
    rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
    rfl
  rw [this]
  exact h3.sub h4

theorem measurable_dyson (hU : Measurable U) (k : ℕ) :
    Measurable fun p : ℝ × (ι → Plane) × (ι → Plane) => dyson U k p.1 p.2.1 p.2.2 := by
  induction k with
  | zero => exact measurable_freeKernel_time
  | succ k ih =>
    have h1 : Measurable fun q : ((ℝ × (ι → Plane) × (ι → Plane)) × ℝ) × (ι → Plane) =>
        freeKernel q.1.2 q.1.1.2.1 q.2 * U q.2 * dyson U k (q.1.1.1 - q.1.2) q.2 q.1.1.2.2 := by
      refine Measurable.mul (Measurable.mul ?_ (hU.comp measurable_snd)) ?_
      · exact measurable_freeKernel_time.comp (by fun_prop :
          Measurable fun q : ((ℝ × (ι → Plane) × (ι → Plane)) × ℝ) × (ι → Plane) =>
            (q.1.2, q.1.1.2.1, q.2))
      · exact ih.comp (by fun_prop :
          Measurable fun q : ((ℝ × (ι → Plane) × (ι → Plane)) × ℝ) × (ι → Plane) =>
            (q.1.1.1 - q.1.2, q.2, q.1.1.2.2))
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    exact (measurable_intervalIntegral h2 measurable_fst).neg

/-! ### The sum -/

theorem hasSum_dyson (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Plane) : HasSum (fun k => dyson U k t X Y) (boundedKernel U t X Y) := by
  refine (Summable.of_norm_bounded ((Real.summable_pow_div_factorial (2 * B * t)).mul_right
    (freeKernel t X Y)) fun k => ?_).hasSum
  rw [Real.norm_eq_abs]
  exact abs_dyson_le hU hB k ht X Y

theorem tsum_pow_div (x : ℝ) : ∑' k : ℕ, x ^ k / k ! = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem abs_boundedKernel_le (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Plane) : |boundedKernel U t X Y| ≤ Real.exp (2 * B * t) * freeKernel t X Y := by
  have hs := (Real.summable_pow_div_factorial (2 * B * t)).mul_right (freeKernel t X Y)
  have := tsum_of_norm_bounded (f := fun k => dyson U k t X Y) hs.hasSum
    fun k => abs_dyson_le hU hB k ht X Y
  rwa [tsum_mul_right, tsum_pow_div] at this

theorem measurable_boundedKernel_time (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) :
    Measurable fun p : ℝ × (ι → Plane) × (ι → Plane) =>
      if 0 < p.1 then boundedKernel U p.1 p.2.1 p.2.2 else 0 := by
  have hs : MeasurableSet {p : ℝ × (ι → Plane) × (ι → Plane) | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  refine measurable_of_tendsto_metrizable (f := fun n (p : ℝ × (ι → Plane) × (ι → Plane)) =>
    ∑ k ∈ Finset.range n, if 0 < p.1 then dyson U k p.1 p.2.1 p.2.2 else 0) (fun n => ?_) ?_
  · exact Finset.measurable_sum _ fun k _ =>
      Measurable.ite hs (measurable_dyson hU k) measurable_const
  · refine tendsto_pi_nhds.2 fun p => ?_
    by_cases hp : 0 < p.1
    · simpa [hp] using (hasSum_dyson hU hB hp p.2.1 p.2.2).tendsto_sum_nat
    · simp [hp]

theorem measurable_boundedKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry (boundedKernel U t)) := by
  change Measurable fun q : (ι → Plane) × (ι → Plane) => boundedKernel U t q.1 q.2
  have h := (measurable_boundedKernel_time hU hB).comp (measurable_const.prodMk measurable_id :
    Measurable fun q : (ι → Plane) × (ι → Plane) => (t, q))
  simpa [Function.comp_def, ht] using h

theorem dominated_boundedKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t) :
    Dominated (Real.exp (2 * B * t)) t (boundedKernel U t) :=
  ⟨measurable_boundedKernel hU hB ht, abs_boundedKernel_le hU hB ht⟩

/-! ### Symmetry -/

theorem freeKernel_comm (t : ℝ) (X Y : ι → Plane) : freeKernel t X Y = freeKernel t Y X := by
  unfold freeKernel heat
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_sub_rev]

omit [Fintype ι] in
theorem measurable_stepExp (hU : Measurable U) (h : ℝ) :
    Measurable fun X => Real.exp (-h * U X) := by fun_prop

omit [Fintype ι] in
theorem abs_stepExp_le (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h) (X : ι → Plane) :
    |Real.exp (-h * U X)| ≤ Real.exp (h * B) := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have := (abs_le.1 (hB X)).1
  nlinarith

theorem dominated_gridKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h)
    (j : ℕ) : Dominated (Real.exp (h * B) ^ (j + 1)) (((j : ℝ) + 1) * h) (gridKernel U h j) := by
  induction j with
  | zero =>
    have := (Dominated.free (ι := ι) hh).lmul (measurable_stepExp hU h) (abs_stepExp_le hB hh)
    rw [mul_one] at this
    rw [Nat.cast_zero, zero_add, zero_add, one_mul, pow_one]
    exact this
  | succ j ih =>
    have h1 := ((Dominated.free hh).comp ih hh (by positivity)).lmul (measurable_stepExp hU h)
      (abs_stepExp_le hB hh)
    have ht : ((j + 1 : ℕ) + 1 : ℝ) * h = h + ((j : ℝ) + 1) * h := by push_cast; ring
    rw [ht, pow_succ']
    rwa [one_mul] at h1

theorem dominated_innerKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h)
    (j : ℕ) : Dominated (Real.exp (h * B) ^ j) (((j : ℝ) + 1) * h) (innerKernel U h j) := by
  cases j with
  | zero => simpa [innerKernel] using Dominated.free (ι := ι) hh
  | succ j =>
    have h1 := (Dominated.free hh).comp (dominated_gridKernel hU hB hh j) hh (by positivity)
    have ht : ((j + 1 : ℕ) + 1 : ℝ) * h = h + ((j : ℝ) + 1) * h := by push_cast; ring
    rw [ht]
    rwa [one_mul] at h1

/-- The factors of the inner kernel can also be split off on the right. -/
theorem innerKernel_succ_right (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h)
    (j : ℕ) : innerKernel U h (j + 1) =
      comp (innerKernel U h j) (lmul (fun X => Real.exp (-h * U X)) (freeKernel h)) := by
  have hF := (Dominated.free (ι := ι) hh).lmul (measurable_stepExp hU h) (abs_stepExp_le hB hh)
  have he : ∀ j, gridKernel U h j = lmul (fun X => Real.exp (-h * U X)) (innerKernel U h j) :=
    fun j => by funext X Y; exact gridKernel_eq U h j X Y
  induction j with
  | zero => rfl
  | succ j ih =>
    funext X Y
    have h1 : gridKernel U h (j + 1) = comp (gridKernel U h j)
        (lmul (fun X => Real.exp (-h * U X)) (freeKernel h)) := by
      rw [he, he, ih]
      funext X Y
      unfold lmul comp
      rw [← integral_const_mul]
      congr 1 with Q
      ring
    change comp (freeKernel h) (gridKernel U h (j + 1)) X Y =
      comp (comp (freeKernel h) (gridKernel U h j)) _ X Y
    rw [h1]
    exact (Dominated.free hh).comp_assoc (dominated_gridKernel hU hB hh j) hF hh (by positivity)
      hh X Y

theorem innerKernel_comm (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h) (j : ℕ)
    (X Y : ι → Plane) : innerKernel U h j X Y = innerKernel U h j Y X := by
  induction j generalizing X Y with
  | zero => exact freeKernel_comm h X Y
  | succ j ih =>
    conv_lhs => rw [innerKernel_succ_right hU hB hh j]
    change _ = ∫ Q, freeKernel h Y Q * gridKernel U h j Q X
    unfold comp lmul
    congr 1 with Q
    rw [gridKernel_eq, ih X Q, freeKernel_comm h Q Y]
    ring

theorem boundedKernel_comm (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Plane) : boundedKernel U t X Y = boundedKernel U t Y X := by
  refine tendsto_nhds_unique (tendsto_innerKernel hU hB ht X Y) ?_
  refine (tendsto_innerKernel hU hB ht Y X).congr fun j => ?_
  exact innerKernel_comm hU hB (by positivity) j Y X

/-! ### The semigroup property at half the time -/

theorem comp_gridKernel (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h) (i j : ℕ) :
    comp (gridKernel U h i) (gridKernel U h j) = gridKernel U h (i + j + 1) := by
  have hl : ∀ K K' : (ι → Plane) → (ι → Plane) → ℝ, comp (lmul (fun X => Real.exp (-h * U X)) K)
      K' = lmul (fun X => Real.exp (-h * U X)) (comp K K') := by
    intro K K'
    funext X Y
    unfold lmul comp
    rw [← integral_const_mul]
    congr 1 with Q
    ring
  induction i with
  | zero =>
    rw [zero_add]
    exact hl (freeKernel h) (gridKernel U h j)
  | succ i ih =>
    have h1 : gridKernel U h (i + 1) =
        lmul (fun X => Real.exp (-h * U X)) (comp (freeKernel h) (gridKernel U h i)) := rfl
    have h2 : gridKernel U h (i + 1 + j + 1) =
        lmul (fun X => Real.exp (-h * U X)) (comp (freeKernel h) (gridKernel U h (i + j + 1))) := by
      rw [show i + 1 + j + 1 = (i + j + 1) + 1 by ring]
      rfl
    rw [h1, h2, hl, ← ih]
    congr 1
    funext X Y
    exact ((Dominated.free hh).comp_assoc (dominated_gridKernel hU hB hh i)
      (dominated_gridKernel hU hB hh j) hh (by positivity) (by positivity) X Y).symm

theorem integral_boundedKernel_mul (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {τ : ℝ} (hτ : 0 < τ)
    (X Y : ι → Plane) :
    ∫ Q, boundedKernel U τ X Q * boundedKernel U τ Q Y = boundedKernel U (2 * τ) X Y := by
  have hstep : ∀ j : ℕ, 0 < τ / ((j : ℝ) + 1) := fun j => by positivity
  have hm : ∀ j : ℕ, ((j : ℝ) + 1) * (τ / ((j : ℝ) + 1)) = τ := fun j => by field_simp
  have hdom : ∀ j : ℕ, Dominated (Real.exp (τ * B)) τ (gridKernel U (τ / (j + 1)) j) := by
    intro j
    have h := dominated_gridKernel hU hB (hstep j) j
    rw [hm j, ← Real.exp_nat_mul] at h
    have he : ((j + 1 : ℕ) : ℝ) * (τ / (j + 1) * B) = τ * B := by
      push_cast
      rw [← mul_assoc, hm j]
    rwa [he] at h
  have h1 : Tendsto (fun j : ℕ => ∫ Q, gridKernel U (τ / (j + 1)) j X Q *
      gridKernel U (τ / (j + 1)) j Q Y) atTop
      (𝓝 (∫ Q, boundedKernel U τ X Q * boundedKernel U τ Q Y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun Q => Real.exp (τ * B) * Real.exp (τ * B) * (freeKernel τ X Q * freeKernel τ Q Y))
      (fun j => ((hdom j).measurable_right X |>.mul
        ((hdom j).measurable_left Y)).aestronglyMeasurable)
      ((integrable_freeKernel_mul hτ hτ X Y).const_mul _)
      (fun j => ae_of_all _ fun Q => (hdom j).mul_le (hdom j) hτ X Q Y)
      (ae_of_all _ fun Q => ?_)
    exact (tendsto_gridKernel hU hB hτ X Q).mul (tendsto_gridKernel hU hB hτ Q Y)
  have hn : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id
  have h2 := (tendsto_gridKernel hU hB (by positivity : 0 < 2 * τ) X Y).comp hn
  refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
  have hh : 2 * τ / (((2 * j + 1 : ℕ) : ℝ) + 1) = τ / (j + 1) := by
    push_cast
    field_simp
    ring
  have hc := congrFun (congrFun (comp_gridKernel hU hB (hstep j) j j) X) Y
  simp only [Function.comp_apply]
  rw [hh, show 2 * j + 1 = j + j + 1 by ring, ← hc]
  rfl

/-! ### Invariance -/

theorem dyson_equiv (T : (ι → Plane) ≃ᵐ (ι → Plane)) (hT : MeasurePreserving T)
    (hF : ∀ s X Y, freeKernel s (T X) (T Y) = freeKernel s X Y) (hUT : ∀ X, U (T X) = U X) (k : ℕ)
    (t : ℝ) (X Y : ι → Plane) : dyson U k t (T X) (T Y) = dyson U k t X Y := by
  induction k generalizing t X Y with
  | zero => exact hF t X Y
  | succ k ih =>
    simp only [dyson]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← hT.integral_comp']
    congr 1 with Q
    rw [hF, hUT, ih]

theorem boundedKernel_equiv (T : (ι → Plane) ≃ᵐ (ι → Plane)) (hT : MeasurePreserving T)
    (hF : ∀ s X Y, freeKernel s (T X) (T Y) = freeKernel s X Y) (hUT : ∀ X, U (T X) = U X)
    (t : ℝ) (X Y : ι → Plane) : boundedKernel U t (T X) (T Y) = boundedKernel U t X Y := by
  unfold boundedKernel
  simp_rw [dyson_equiv T hT hF hUT]

theorem boundedKernel_add {V : ι → Plane} (hUV : ∀ X, U (X + V) = U X) (t : ℝ)
    (X Y : ι → Plane) : boundedKernel U t (X + V) (Y + V) = boundedKernel U t X Y := by
  refine boundedKernel_equiv (MeasurableEquiv.addRight V) (measurePreserving_add_right volume V)
    (fun s X Y => ?_) hUV t X Y
  unfold freeKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- The permutation of the points as a measurable equivalence. -/
def permEquiv (π : Equiv.Perm ι) : (ι → Plane) ≃ᵐ (ι → Plane) :=
  MeasurableEquiv.piCongrLeft (fun _ => Plane) π.symm

omit [Fintype ι] in
theorem permEquiv_apply (π : Equiv.Perm ι) (X : ι → Plane) : permEquiv π X = X ∘ π := by
  funext i
  obtain ⟨j, rfl⟩ := π.symm.surjective i
  simp [permEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

theorem measurePreserving_permEquiv (π : Equiv.Perm ι) :
    MeasurePreserving (permEquiv (ι := ι) π) :=
  volume_measurePreserving_piCongrLeft (fun _ => Plane) π.symm

theorem freeKernel_perm (t : ℝ) (π : Equiv.Perm ι) (X Y : ι → Plane) :
    freeKernel t (X ∘ π) (Y ∘ π) = freeKernel t X Y := by
  unfold freeKernel
  exact Equiv.prod_comp π fun i => heat t (Y i - X i)

theorem boundedKernel_perm {π : Equiv.Perm ι} (hUπ : ∀ X, U (X ∘ π) = U X) (t : ℝ)
    (X Y : ι → Plane) : boundedKernel U t (X ∘ π) (Y ∘ π) = boundedKernel U t X Y := by
  have := boundedKernel_equiv (U := U) (permEquiv π) (measurePreserving_permEquiv π)
    (fun s X Y => by rw [permEquiv_apply, permEquiv_apply, freeKernel_perm])
    (fun X => by rw [permEquiv_apply, hUπ]) t X Y
  rwa [permEquiv_apply, permEquiv_apply] at this

end BoseGas2D.Gas.Galerkin
