-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions
public import BoseGas2D.Gas.SausageHeat
public import BoseGas2D.Gas.SausageWalk

/-!
# The area swept out by a Gaussian walk in the plane
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The law of the steps of a Gaussian walk: `r` independent steps with density `heat τ`. -/
def stepLaw (τ : ℝ) (r : ℕ) : Measure (Fin r → Plane) :=
  Measure.pi fun _ => volume.withDensity fun z => ENNReal.ofReal (heat τ z)

/-- The position of the walk after `k` steps. -/
def walkAt {r : ℕ} (ζ : Fin r → Plane) (k : ℕ) : Plane :=
  ∑ i : Fin r, if (i : ℕ) < k then ζ i else 0

/-- The area of the union of the disks of radius `R` around the first `r` positions of the walk. -/
def sweptArea (R : ℝ) {r : ℕ} (ζ : Fin r → Plane) : ℝ≥0∞ :=
  volume (⋃ k : Fin r, Metric.closedBall (walkAt ζ k) R)

/-! ### The Gaussian walk as a walk with infinitely many steps -/

namespace Sausage

variable (ν : Measure Plane) [IsProbabilityMeasure ν] {τ : ℝ}

/-- The first `r` steps of a sequence. -/
def firstSteps (r : ℕ) (ω : ℕ → Plane) : Fin r → Plane := fun i => ω i

theorem measurable_firstSteps (r : ℕ) : Measurable (firstSteps r) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

theorem map_firstSteps (hν : ν = heatLaw τ) (r : ℕ) :
    (walkLaw ν).map (firstSteps r) = stepLaw τ r := by
  have hstep : stepLaw τ r = Measure.pi fun _ => ν := by rw [hν]; rfl
  rw [hstep]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_firstSteps r) (MeasurableSet.univ_pi hs)]
  have hpre : firstSteps r ⁻¹' (Set.pi univ s) =
      Set.pi (Finset.range r : Finset ℕ) fun i => if h : i < r then s ⟨i, h⟩ else univ := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, Finset.mem_coe,
      Finset.mem_range, firstSteps]
    constructor
    · intro h i hi
      simpa [hi] using h ⟨i, hi⟩
    · intro h i
      simpa using h i i.2
  rw [hpre, walkLaw, Measure.infinitePi_pi, Finset.prod_range]
  · simp
  · intro i hi
    simpa [Finset.mem_range.1 hi] using hs ⟨i, Finset.mem_range.1 hi⟩

theorem walkAt_firstSteps {r k : ℕ} (hk : k ≤ r) (ω : ℕ → Plane) :
    walkAt (firstSteps r ω) k = walkPos ω k := by
  unfold walkAt firstSteps walkPos
  rw [← Finset.sum_range fun i => if i < k then ω i else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sweptArea_firstSteps (R : ℝ) (r : ℕ) (ω : ℕ → Plane) :
    sweptArea R (firstSteps r ω) = walkArea R r ω := by
  unfold sweptArea walkArea walkDisks
  congr 1
  ext z
  simp only [mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, k.2, by rwa [walkAt_firstSteps k.2.le] at hk⟩
  · rintro ⟨k, hkr, hk⟩
    exact ⟨⟨k, hkr⟩, by rwa [walkAt_firstSteps hkr.le]⟩

/-! ### The time that the walk spends near its start -/

/-- After `k + 1` steps the position has the density `heat ((k + 1) τ)`. -/
theorem map_walkPos_heat (hν : ν = heatLaw τ) (hτ : 0 < τ) (k : ℕ) :
    (walkLaw ν).map (fun ω => walkPos ω (k + 1)) = heatLaw ((k + 1 : ℕ) * τ) := by
  induction k with
  | zero =>
    have h : (fun ω : ℕ → Plane => walkPos ω (0 + 1)) = fun ω => ω 0 := by
      funext ω; simp [walkPos]
    rw [h]
    refine (Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0).trans ?_
    rw [hν]; simp
  | succ k ih =>
    rw [map_walkPos_succ, ih, hν, heatLaw_conv_heatLaw (by positivity) hτ]
    congr 1
    push_cast
    ring

theorem le_map_walkPos_closedBall (hν : ν = heatLaw τ) (hτ : 0 < τ) {R : ℝ} (hR : 0 < R)
    (j : ℕ) : ENNReal.ofReal (diskConst R * (1 / (1 + j * τ))) ≤
      (walkLaw ν).map (fun ω => walkPos ω j) (Metric.closedBall 0 R) := by
  cases j with
  | zero =>
    have h : (fun ω : ℕ → Plane => walkPos ω 0) = fun _ => 0 := by funext ω; simp [walkPos]
    rw [h, Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem (by simp [hR.le])]
    exact ENNReal.ofReal_le_one.2 (by simpa using diskConst_le_one R)
  | succ k =>
    rw [map_walkPos_heat ν hν hτ k, mul_one_div]
    exact le_heatLaw_closedBall hR (by positivity)

theorem lintegral_occupation (R : ℝ) (r : ℕ) :
    ∫⁻ ω, occupation R r ω ∂(walkLaw ν) = ∑ j ∈ Finset.range r,
      (walkLaw ν).map (fun ω => walkPos ω j) (Metric.closedBall 0 R) := by
  have hball : MeasurableSet (Metric.closedBall (0 : Plane) R) :=
    Metric.isClosed_closedBall.measurableSet
  have hmeas : ∀ j, Measurable fun ω : ℕ → Plane =>
      (Metric.closedBall (0 : Plane) R).indicator (1 : Plane → ℝ≥0∞) (walkPos ω j) :=
    fun j => (measurable_one.indicator hball).comp (measurable_walkPos j)
  unfold occupation
  rw [lintegral_finsetSum _ fun j _ => hmeas j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← lintegral_map (measurable_one.indicator hball) (measurable_walkPos j),
    lintegral_indicator_one hball]

/-- The expected number of returns is at least of the order `log(1 + r τ) / τ`. -/
theorem le_lintegral_occupation (hν : ν = heatLaw τ) (hτ : 0 < τ) {R : ℝ} (hR : 0 < R) (r : ℕ) :
    ENNReal.ofReal (diskConst R * (Real.log (1 + r * τ) / τ)) ≤
      ∫⁻ ω, occupation R r ω ∂(walkLaw ν) := by
  have hc := (diskConst_pos hR).le
  calc ENNReal.ofReal (diskConst R * (Real.log (1 + r * τ) / τ))
      ≤ ENNReal.ofReal (∑ j ∈ Finset.range r, diskConst R * (1 / (1 + j * τ))) := by
        rw [← Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (log_div_le_sum hτ r) hc)
    _ = ∑ j ∈ Finset.range r, ENNReal.ofReal (diskConst R * (1 / (1 + j * τ))) :=
        ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity
    _ ≤ _ := by
        rw [lintegral_occupation]
        exact Finset.sum_le_sum fun j _ => le_map_walkPos_closedBall ν hν hτ hR j

/-- The expected swept area is at most of the order `t / log(1 + t)`, `t = r τ`. -/
theorem lintegral_walkArea_le (hν : ν = heatLaw τ) (hτ : 0 < τ) {R : ℝ} (hR : 0 < R) {r : ℕ}
    (hr : 1 ≤ r) :
    ENNReal.ofReal (diskConst R / (16 * Real.pi * R ^ 2) * (Real.log (1 + r * τ) / (r * τ))) *
      ∫⁻ ω, walkArea R r ω ∂(walkLaw ν) ≤ 2⁻¹ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set E := ∫⁻ ω, walkArea R r ω ∂(walkLaw ν) with hE
  set g := diskConst R * (Real.log (1 + r * τ) / τ) with hg
  set a := (16 * Real.pi * R ^ 2 * r)⁻¹ with ha
  have ha0 : 0 ≤ a := by positivity
  have hsplit : diskConst R / (16 * Real.pi * R ^ 2) * (Real.log (1 + r * τ) / (r * τ)) = a * g := by
    rw [ha, hg]; field_simp
  have hvol : ((2 * r : ℕ) : ℝ≥0∞) * volume (Metric.closedBall (0 : Plane) (2 * R)) =
      ENNReal.ofReal (2 * r * ((2 * R) ^ 2 * Real.pi)) := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_mul (p := 2 * (r : ℝ))
      (by positivity), ENNReal.ofReal_mul (p := (2 * R) ^ 2) (by positivity),
      ENNReal.ofReal_pow (p := 2 * R) (by positivity), ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  calc ENNReal.ofReal (diskConst R / (16 * Real.pi * R ^ 2) *
        (Real.log (1 + r * τ) / (r * τ))) * E
      = ENNReal.ofReal a * (E * ENNReal.ofReal g) := by
        rw [hsplit, ENNReal.ofReal_mul ha0]; ring
    _ ≤ ENNReal.ofReal a * (E * ∫⁻ ω, occupation R r ω ∂(walkLaw ν)) := by
        gcongr
        exact le_lintegral_occupation ν hν hτ hR r
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (2 * r * ((2 * R) ^ 2 * Real.pi)) := by
        rw [← hvol]
        exact mul_le_mul' le_rfl (lintegral_walkArea_mul_occupation_le ν R r)
    _ = 2⁻¹ := by
        rw [← ENNReal.ofReal_mul ha0]
        have : a * (2 * r * ((2 * R) ^ 2 * Real.pi)) = 2⁻¹ := by
          rw [ha]; field_simp; norm_num
        rw [this, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

end Sausage

open Sausage

/-- **The swept area has exponential moments on the scale `t / log(1+t)`**, `t = r τ`, uniformly in
the time step. -/
theorem exists_sweptArea_exp_moment {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (τ : ℝ) (r : ℕ), 0 < τ → 1 ≤ r →
      ∫⁻ ζ, ENNReal.ofReal (Real.exp (c * (Real.log (1 + r * τ) / (r * τ)) *
        (sweptArea R ζ).toReal)) ∂(stepLaw τ r) ≤ 2 := by
  have hc := diskConst_pos hR
  refine ⟨diskConst R / (16 * Real.pi * R ^ 2), by positivity, fun τ r hτ hr => ?_⟩
  have := isProbabilityMeasure_heatLaw hτ
  have hlog : 0 ≤ Real.log (1 + r * τ) := Real.log_nonneg (by
    have : 0 ≤ r * τ := by positivity
    linarith)
  rw [← map_firstSteps (heatLaw τ) rfl r]
  refine (lintegral_map_le _ (measurable_firstSteps r).aemeasurable).trans ?_
  simp only [sweptArea_firstSteps]
  exact lintegral_expArea_le_two (heatLaw τ) (by positivity) R r
    (lintegral_walkArea_le (heatLaw τ) rfl hτ hR hr)

end BoseGas2D.Gas
