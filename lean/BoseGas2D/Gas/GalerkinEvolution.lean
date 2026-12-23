-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GalerkinParseval

/-!
# The evolution of the waves in the Hilbert space of the cell

The functions `S_s e_n`, where `e_n` is a wave, form a continuous path in `L²` of the cell, and their
scalar products with the waves solve the evolution equation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace BoseGas2D.Gas.Galerkin

open BoseGas2D.Gas.Trotter

variable {ι : Type*} [Fintype ι] {L : ℝ} {U : (ι → Plane) → ℝ} {B : ℝ}

/-- The Hilbert space of the square integrable functions on the cell. -/
abbrev CellSpace (ι : Type*) [Fintype ι] (L : ℝ) : Type _ :=
  Lp ℝ 2 ((volume : Measure (ι → Plane)).restrict (cells ι L))

theorem memLp_cells {g : (ι → Plane) → ℝ} {b : ℝ} (hg : Measurable g) (hb : ∀ X, |g X| ≤ b) :
    MemLp g 2 (volume.restrict (cells ι L)) :=
  MemLp.of_bound hg.aestronglyMeasurable b (ae_of_all _ hb)

theorem inner_toLp {f g : (ι → Plane) → ℝ} (hf : MemLp f 2 (volume.restrict (cells ι L)))
    (hg : MemLp g 2 (volume.restrict (cells ι L))) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ X in cells ι L, f X * g X := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with X h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-! ### The multiplication by the potential -/

theorem memLp_potential_mul (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (f : CellSpace ι L) :
    MemLp (fun X => U X * f X) 2 (volume.restrict (cells ι L)) := by
  refine (Lp.memLp f).of_le_mul (c := B)
    (hU.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (ae_of_all _ fun X => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB X) (norm_nonneg _)

/-- The multiplication by the potential as a bounded operator. -/
def potential (L : ℝ) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) :
    CellSpace ι L →L[ℝ] CellSpace ι L :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_potential_mul hU hB f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [(memLp_potential_mul hU hB (f + g)).coeFn_toLp,
          (memLp_potential_mul hU hB f).coeFn_toLp, (memLp_potential_mul hU hB g).coeFn_toLp,
          Lp.coeFn_add f g, Lp.coeFn_add ((memLp_potential_mul hU hB f).toLp _)
            ((memLp_potential_mul hU hB g).toLp _)] with X h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]
        ring
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [(memLp_potential_mul hU hB (c • f)).coeFn_toLp,
          (memLp_potential_mul hU hB f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_potential_mul hU hB f).toLp _)] with X h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring } B fun f => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_potential_mul hU hB f).coeFn_toLp] with X h1
    change ‖(memLp_potential_mul hU hB f).toLp _ X‖ ≤ _
    rw [h1, norm_mul]
    exact mul_le_mul_of_nonneg_right (hB X) (norm_nonneg _)

theorem coeFn_potential (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (f : CellSpace ι L) :
    potential L hU hB f =ᵐ[volume.restrict (cells ι L)] fun X => U X * f X :=
  (memLp_potential_mul hU hB f).coeFn_toLp

theorem norm_potential_le (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (f : CellSpace ι L) :
    ‖potential L hU hB f‖ ≤ B * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_potential hU hB f] with X h1
  rw [h1, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB X) (norm_nonneg _)

theorem inner_potential (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (f g : CellSpace ι L) :
    ⟪potential L hU hB f, g⟫ = ⟪f, potential L hU hB g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_potential hU hB f, coeFn_potential hU hB g] with X h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem potential_toLp (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {f : (ι → Plane) → ℝ}
    (hf : MemLp f 2 (volume.restrict (cells ι L)))
    (hUf : MemLp (fun X => U X * f X) 2 (volume.restrict (cells ι L))) :
    potential L hU hB (hf.toLp f) = hUf.toLp _ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_potential hU hB (hf.toLp f), hf.coeFn_toLp, hUf.coeFn_toLp] with X h1 h2 h3
  rw [h1, h2, h3]

/-! ### The path of a wave -/

/-- The integrand of the Duhamel formula. -/
def source (U : (ι → Plane) → ℝ) (L : ℝ) (n : ι → Fin 2 → ℤ) (r : ℝ) (X : ι → Plane) : ℝ :=
  if 0 < r then evolve U r (fun Y => U Y * wave L n Y) X else 0

/-- The function `S_s e_n`, continued by `e_n` to negative times. -/
def path (U : (ι → Plane) → ℝ) (L : ℝ) (n : ι → Fin 2 → ℤ) (s : ℝ) (X : ι → Plane) : ℝ :=
  Real.exp (-eigen L n * max s 0) *
    (wave L n X - ∫ r in (0 : ℝ)..max s 0, Real.exp (eigen L n * r) * source U L n r X)

theorem path_of_nonpos (U : (ι → Plane) → ℝ) (L : ℝ) (n : ι → Fin 2 → ℤ) {s : ℝ} (hs : s ≤ 0) :
    path U L n s = wave L n := by
  funext X
  simp [path, max_eq_right hs]

theorem measurable_mul_wave (hU : Measurable U) (L : ℝ) (n : ι → Fin 2 → ℤ) :
    Measurable fun Y => U Y * wave L n Y := hU.mul (measurable_wave L n)

theorem abs_mul_wave_le (hL : 0 < L) (hB : ∀ X, |U X| ≤ B) (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    |U X * wave L n X| ≤ B * (2 * norming ι L) :=
  abs_mul_potential_le hB (abs_wave_le hL n) X

theorem measurable_source (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (L : ℝ)
    (n : ι → Fin 2 → ℤ) : Measurable fun p : ℝ × (ι → Plane) => source U L n p.1 p.2 :=
  measurable_evolve_time hU hB (measurable_mul_wave hU L n)

theorem abs_source_le (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (n : ι → Fin 2 → ℤ)
    {r T : ℝ} (hr : r ≤ T) (X : ι → Plane) :
    |source U L n r X| ≤ Real.exp (2 * B * T) * (B * (2 * norming ι L)) := by
  have hB0 := bound_nonneg hB
  have hN := norming_pos (ι := ι) hL
  unfold source
  split_ifs with h
  · refine (abs_evolve_le hU hB (abs_mul_wave_le hL hB n) h X).trans ?_
    gcongr
  · rw [abs_zero]
    positivity

theorem path_of_pos (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (n : ι → Fin 2 → ℤ)
    {s : ℝ} (hs : 0 < s) : path U L n s = evolve U s (wave L n) := by
  funext X
  have h := evolve_eq hU hB (measurable_wave L n) (abs_wave_le hL n) (eigen_nonneg L n)
    (fun r hr X => integral_freeKernel_mul_wave hr n X) hs X
  have h1 : ∫ r in (0 : ℝ)..s, Real.exp (-eigen L n * r) *
      evolve U (s - r) (fun Y => U Y * wave L n Y) X =
      ∫ r in (0 : ℝ)..s, Real.exp (-eigen L n * (s - r)) * source U L n r X := by
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
      (fun r => Real.exp (-eigen L n * (s - r)) * source U L n r X) s
    rw [sub_self, sub_zero] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ r : ℝ, r ≠ s := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with r hr hrs
    rw [uIoc_of_le hs.le] at hrs
    have : 0 < s - r := sub_pos.2 (lt_of_le_of_ne hrs.2 hr)
    rw [sub_sub_cancel, source, ite_eq_left this]
  rw [h, h1, path, max_eq_left hs.le, mul_sub, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem measurable_path (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) (s : ℝ) : Measurable (path U L n s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [path_of_nonpos U L n hs]
    exact measurable_wave L n
  · rw [path_of_pos hL hU hB n hs]
    exact measurable_evolve hU hB (measurable_wave L n) hs

theorem abs_path_le (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) (s : ℝ) (X : ι → Plane) :
    |path U L n s X| ≤ Real.exp (2 * B * |s|) * (2 * norming ι L) := by
  have hB0 := bound_nonneg hB
  have hN := norming_pos (ι := ι) hL
  rcases le_or_gt s 0 with hs | hs
  · rw [path_of_nonpos U L n hs]
    refine (abs_wave_le hL n X).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Real.one_le_exp (by positivity)
  · rw [path_of_pos hL hU hB n hs, abs_of_pos hs]
    exact abs_evolve_le hU hB (abs_wave_le hL n) hs X

theorem memLp_path (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) (s : ℝ) : MemLp (path U L n s) 2 (volume.restrict (cells ι L)) :=
  memLp_cells (measurable_path hL hU hB n s) (abs_path_le hL hU hB n s)

theorem memLp_wave (hL : 0 < L) (n : ι → Fin 2 → ℤ) :
    MemLp (wave L n) 2 (volume.restrict (cells ι L)) :=
  memLp_cells (measurable_wave L n) (abs_wave_le hL n)

/-- The wave as a vector. -/
def waveVec (hL : 0 < L) (n : ι → Fin 2 → ℤ) : CellSpace ι L := (memLp_wave hL n).toLp _

/-- The path of a wave as a path in the Hilbert space. -/
def pathVec (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (n : ι → Fin 2 → ℤ) (s : ℝ) :
    CellSpace ι L := (memLp_path hL hU hB n s).toLp _

theorem pathVec_of_nonpos (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) {s : ℝ} (hs : s ≤ 0) : pathVec hL hU hB n s = waveVec hL n := by
  unfold pathVec waveVec
  congr 1
  exact path_of_nonpos U L n hs

/-! ### Continuity -/

theorem intervalIntegrable_source (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) (X : ι → Plane) (a b : ℝ) :
    IntervalIntegrable (fun r => Real.exp (eigen L n * r) * source U L n r X) volume a b := by
  have hm : Measurable fun r => source U L n r X :=
    (measurable_source hU hB L n).comp (measurable_id.prodMk measurable_const)
  have h1 : IntervalIntegrable (fun r => source U L n r X) volume a b := by
    refine (intervalIntegrable_const (c := Real.exp (2 * B * max a b) *
      (B * (2 * norming ι L)))).mono_fun hm.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
    refine (abs_source_le hL hU hB n hr.2 X).trans ?_
    exact le_abs_self _
  exact h1.continuousOn_mul (by fun_prop)

/-- The bound for the difference of a path at two times. -/
theorem abs_path_sub_le (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ T, ∀ s₀ ≤ T, ∀ X,
      |path U L n s X - path U L n s₀ X| ≤
        |Real.exp (-eigen L n * max s 0) - Real.exp (-eigen L n * max s₀ 0)| * C +
          C * |max s 0 - max s₀ 0| := by
  have hB0 := bound_nonneg hB
  have hN := norming_pos (ι := ι) hL
  have hl := eigen_nonneg L n
  set T' := max T 0
  have hT' : 0 ≤ T' := le_max_right _ _
  set D := Real.exp (eigen L n * T') * (Real.exp (2 * B * T') * (B * (2 * norming ι L)))
  have hD : 0 ≤ D := by positivity
  have hbd : ∀ X, ∀ r ≤ T', ‖Real.exp (eigen L n * r) * source U L n r X‖ ≤ D := by
    intro X r hr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul ?_ (abs_source_le hL hU hB n hr X) (norm_nonneg _) (Real.exp_pos _).le
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr hl)
  refine ⟨2 * norming ι L + D * T' + D, by positivity, fun s hs s₀ hs₀ X => ?_⟩
  set σ := max s 0
  set σ₀ := max s₀ 0
  have hσ : 0 ≤ σ ∧ σ ≤ T' := ⟨le_max_right _ _, max_le_max_right 0 hs⟩
  have hσ₀ : 0 ≤ σ₀ ∧ σ₀ ≤ T' := ⟨le_max_right _ _, max_le_max_right 0 hs₀⟩
  let I : ℝ → ℝ := fun σ => ∫ r in (0 : ℝ)..σ, Real.exp (eigen L n * r) * source U L n r X
  have h1 : |I σ₀| ≤ D * T' := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ₀) (C := D)
      (f := fun r => Real.exp (eigen L n * r) * source U L n r X) fun r hr => by
        rw [uIoc_of_le hσ₀.1] at hr
        exact hbd X r (hr.2.trans hσ₀.2)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [sub_zero, abs_of_nonneg hσ₀.1]
    exact hσ₀.2
  have h2 : |I σ₀ - I σ| ≤ D * |σ - σ₀| := by
    have h3 : I σ₀ - I σ = ∫ r in σ..σ₀, Real.exp (eigen L n * r) * source U L n r X :=
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_source hL hU hB n X _ _)
        (intervalIntegrable_source hL hU hB n X _ _)
    rw [h3, abs_sub_comm σ σ₀]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
      hbd X r (hr.2.trans (max_le hσ.2 hσ₀.2))
  have h4 : path U L n s X - path U L n s₀ X =
      (Real.exp (-eigen L n * σ) - Real.exp (-eigen L n * σ₀)) * (wave L n X - I σ₀) +
        Real.exp (-eigen L n * σ) * (I σ₀ - I σ) := by
    simp only [path, I, σ, σ₀]
    ring
  have h5 : Real.exp (-eigen L n * σ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hσ.1])
  have h6 : |wave L n X - I σ₀| ≤ 2 * norming ι L + D * T' + D := by
    have := (abs_sub (wave L n X) (I σ₀)).trans (add_le_add (abs_wave_le hL n X) h1)
    linarith
  rw [h4]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ 1 * (D * |σ - σ₀|) := mul_le_mul h5 h2 (abs_nonneg _) zero_le_one
      _ ≤ _ := by
        rw [one_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have : 0 ≤ D * T' := by positivity
        linarith

theorem continuous_pathVec (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) : Continuous (pathVec hL hU hB n) := by
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  obtain ⟨C, hC, hle⟩ := abs_path_sub_le hL hU hB n (s₀ + 1)
  set m : ℝ := (measureUnivNNReal ((volume : Measure (ι → Plane)).restrict (cells ι L)) : ℝ) ^
    (2 : ℝ≥0∞).toReal⁻¹
  let R : ℝ → ℝ := fun s => |Real.exp (-eigen L n * max s 0) - Real.exp (-eigen L n * max s₀ 0)| *
    C + C * |max s 0 - max s₀ 0|
  have hR0 : ∀ s, 0 ≤ R s := fun s => by positivity
  have hR : Tendsto (fun s => m * R s) (𝓝 s₀) (𝓝 0) := by
    have : Continuous fun s => m * R s := by
      simp only [R]
      fun_prop
    have h := this.tendsto s₀
    simpa [R] using h
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hR
  filter_upwards [Iic_mem_nhds (lt_add_one s₀)] with s hs
  unfold pathVec
  rw [← MemLp.toLp_sub]
  refine Lp.norm_le_of_ae_bound (hR0 s) ?_
  filter_upwards [((memLp_path hL hU hB n s).sub (memLp_path hL hU hB n s₀)).coeFn_toLp] with X hX
  rw [hX]
  exact hle s hs s₀ (by linarith) X

/-! ### The evolution equation -/

theorem inner_pathVec_potential (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) (n m : ι → Fin 2 → ℤ) {r : ℝ} (hr : 0 < r) :
    ⟪pathVec hL hU hB n r, potential L hU hB (waveVec hL m)⟫ =
      ∫ X in cells ι L, wave L n X * source U L m r X := by
  have hUw := measurable_mul_wave hU L m
  have hUb := abs_mul_wave_le hL hB m
  unfold pathVec waveVec
  rw [potential_toLp hU hB (memLp_wave hL m) (memLp_cells hUw hUb), inner_toLp,
    path_of_pos hL hU hB n hr]
  have hp : IsPeriodic L fun Y => U Y * wave L m Y := fun X u => by
    simp only
    rw [hUp X u, wave_periodic hL.ne' m X u]
  rw [← integral_mul_evolve hL hU hB hUp hr (measurable_wave L n) (abs_wave_le hL n)
    (wave_periodic hL.ne' n) hUw hUb hp]
  simp only [source, ite_eq_left hr]

theorem inner_pathVec_wave (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) (n m : ι → Fin 2 → ℤ) {s : ℝ} (hs : 0 < s) :
    ⟪pathVec hL hU hB n s, waveVec hL m⟫ = Real.exp (-eigen L m * s) *
      (⟪waveVec hL n, waveVec hL m⟫ - ∫ r in (0 : ℝ)..s, Real.exp (eigen L m * r) *
        ⟪pathVec hL hU hB n r, potential L hU hB (waveVec hL m)⟫) := by
  have hN := norming_pos (ι := ι) hL
  have hB0 := bound_nonneg hB
  have h1 : ⟪pathVec hL hU hB n s, waveVec hL m⟫ =
      ∫ X in cells ι L, wave L n X * path U L m s X := by
    unfold pathVec waveVec
    rw [inner_toLp, path_of_pos hL hU hB n hs, path_of_pos hL hU hB m hs]
    exact (integral_mul_evolve hL hU hB hUp hs (measurable_wave L n) (abs_wave_le hL n)
      (wave_periodic hL.ne' n) (measurable_wave L m) (abs_wave_le hL m)
      (wave_periodic hL.ne' m)).symm
  let G : (ι → Plane) → ℝ → ℝ := fun X r =>
    wave L n X * (Real.exp (eigen L m * r) * source U L m r X)
  have hGm : Measurable (Function.uncurry G) :=
    ((measurable_wave L n).comp measurable_fst).mul
      ((by fun_prop : Measurable fun p : (ι → Plane) × ℝ => Real.exp (eigen L m * p.2)).mul
        ((measurable_source hU hB L m).comp measurable_swap))
  have hGi : Integrable (Function.uncurry G)
      ((volume.restrict (cells ι L)).prod (volume.restrict (Ioc 0 s))) := by
    refine Integrable.of_bound (C := 2 * norming ι L * (Real.exp (eigen L m * s) *
      (Real.exp (2 * B * s) * (B * (2 * norming ι L))))) hGm.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : (ι → Plane) × ℝ ∂((volume.restrict (cells ι L)).prod
        (volume.restrict (Ioc 0 s))), p.2 ∈ Ioc 0 s :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    simp only [Function.uncurry, G, norm_mul]
    refine mul_le_mul (abs_wave_le hL n _) (mul_le_mul ?_ (abs_source_le hL hU hB m hp.2 _)
      (norm_nonneg _) (Real.exp_pos _).le) (by positivity) (by positivity)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hp.2 (eigen_nonneg L m))
  have h2 : ∫ X in cells ι L, ∫ r in Ioc 0 s, G X r =
      ∫ r in (0 : ℝ)..s, Real.exp (eigen L m * r) *
        ⟪pathVec hL hU hB n r, potential L hU hB (waveVec hL m)⟫ := by
    rw [integral_integral_swap hGi, intervalIntegral.integral_of_le hs.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [inner_pathVec_potential hL hU hB hUp n m hr.1, ← integral_const_mul]
    congr 1 with X
    simp only [G]
    ring
  have h3 : ∀ X, wave L n X * path U L m s X = Real.exp (-eigen L m * s) *
      (wave L n X * wave L m X - ∫ r in Ioc 0 s, G X r) := by
    intro X
    simp only [G]
    rw [path, max_eq_left hs.le, integral_const_mul, intervalIntegral.integral_of_le hs.le]
    ring
  have hww : Integrable (fun X => wave L n X * wave L m X) (volume.restrict (cells ι L)) := by
    refine integrable_cells_of_continuous ((continuous_wave L n).mul (continuous_wave L m))
      (c := 2 * norming ι L * (2 * norming ι L)) fun X => ?_
    rw [norm_mul]
    exact mul_le_mul (abs_wave_le hL n X) (abs_wave_le hL m X) (norm_nonneg _) (by positivity)
  have hGi' : Integrable (fun X => ∫ r in Ioc 0 s, G X r) (volume.restrict (cells ι L)) :=
    hGi.integral_prod_left
  rw [h1]
  simp_rw [h3]
  rw [integral_const_mul, integral_sub hww hGi', h2]
  congr 2
  unfold waveVec
  rw [inner_toLp]

/-- The evolution equation for the scalar products with the waves. -/
theorem hasDerivAt_inner_pathVec (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) (n m : ι → Fin 2 → ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => ⟪pathVec hL hU hB n s, waveVec hL m⟫)
      (-⟪pathVec hL hU hB n s, eigen L m • waveVec hL m + potential L hU hB (waveVec hL m)⟫) s := by
  let β : ℝ → ℝ := fun r => ⟪pathVec hL hU hB n r, potential L hU hB (waveVec hL m)⟫
  have hβ : Continuous β := (continuous_pathVec hL hU hB n).inner continuous_const
  have hf : Continuous fun r => Real.exp (eigen L m * r) * β r := by fun_prop
  have h1 : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, Real.exp (eigen L m * r) * β r)
      (Real.exp (eigen L m * s) * β s) s := hf.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have h2 : HasDerivAt (fun s => Real.exp (-eigen L m * s))
      (Real.exp (-eigen L m * s) * (-eigen L m)) s := by
    have := ((hasDerivAt_id s).const_mul (-eigen L m)).exp
    simpa using this
  have h3 := h2.mul ((hasDerivAt_const s ⟪waveVec hL n, waveVec hL m⟫).sub h1)
  have h4 : (fun s => ⟪pathVec hL hU hB n s, waveVec hL m⟫) =ᶠ[𝓝 s] fun s =>
      Real.exp (-eigen L m * s) * (⟪waveVec hL n, waveVec hL m⟫ -
        ∫ r in (0 : ℝ)..s, Real.exp (eigen L m * r) * β r) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact inner_pathVec_wave hL hU hB hUp n m hr
  refine (h3.congr_of_eventuallyEq h4).congr_deriv ?_
  have h5 : Real.exp (-eigen L m * s) * Real.exp (eigen L m * s) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [inner_add_right, inner_smul_right, inner_pathVec_wave hL hU hB hUp n m hs]
  change _ = -(eigen L m * (Real.exp (-eigen L m * s) * (⟪waveVec hL n, waveVec hL m⟫ -
        ∫ r in (0 : ℝ)..s, Real.exp (eigen L m * r) * β r)) + β s)
  simp only [Pi.sub_apply]
  linear_combination (-β s) * h5

end BoseGas2D.Gas.Galerkin
