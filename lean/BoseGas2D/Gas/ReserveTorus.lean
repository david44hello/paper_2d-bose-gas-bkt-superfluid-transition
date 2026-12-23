-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceTorus
public import BoseGas2D.Gas.InsertionPeriodic
public import BoseGas2D.Gas.LocalEnergyBox
public import BoseGas2D.Gas.RemovalBlock
public import BoseGas2D.Gas.TrotterHeat

/-!
# Separated points on the torus

Gaussian sums over separated points, and the Gaussian mean over a cell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

open Choice

/-! ### Distances -/

theorem torusNorm_nonneg (L : ℝ) (z : Plane) : 0 ≤ torusNorm L z :=
  Real.iInf_nonneg fun _ => norm_nonneg _

theorem torusNorm_le_norm (L : ℝ) (z : Plane) : torusNorm L z ≤ ‖z‖ := by
  have h := torusNorm_le L z 0
  rwa [LoopBounds.period_zero, add_zero] at h

theorem torusNorm_eq_of_norm_le {L : ℝ} (hL : 0 < L) {z : Plane} (hz : ‖z‖ ≤ L / 2) :
    torusNorm L z = ‖z‖ :=
  LocalEnergy.torusNorm_eq_norm hL fun i => (PiLp.norm_apply_le z i).trans hz

/-- A lattice vector that is shorter than the side vanishes. -/
theorem eq_zero_of_norm_period_lt {L : ℝ} (hL : 0 < L) {u : Fin 2 → ℤ} (h : ‖period L u‖ < L) : u = 0 := by
  funext i
  have h1 : ‖(period L u) i‖ < L := (PiLp.norm_apply_le (period L u) i).trans_lt h
  have h2 : (period L u) i = L * u i := rfl
  rw [h2, norm_mul, Real.norm_of_nonneg hL.le, Real.norm_eq_abs] at h1
  have h3 : |(u i : ℝ)| < 1 := by
    by_contra h4
    push Not at h4
    nlinarith
  have h4 : |u i| < 1 := by exact_mod_cast h3
  simpa using Int.abs_lt_one_iff.1 h4

/-! ### Boxes -/

theorem boxOf_mem_boxNear_of_lt {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] {x y : Plane} (r : ℕ)
    (h : torusNorm L (x - y) < r * (L / k)) : boxOf L k x ∈ boxNear r {boxOf L k y} := by
  obtain ⟨u, hu⟩ := Removal.exists_floor_shift hL (NeZero.pos k) h
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    exists_eq_left]
  intro i
  have h1 := hu i
  set s := x i * k / L
  set t := y i * k / L
  have h2 : boxOf L k x i - boxOf L k y i = ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ZMod k) := by
    rw [Int.floor_sub_intCast]
    simp only [boxOf]
    push_cast
    simp [s, t]
  rw [h2]
  refine (Removal.natAbs_valMinAbs_intCast_le k _).trans ?_
  have h3 := Int.floor_le s
  have h4 := Int.lt_floor_add_one s
  have h5 := Int.floor_le (t - (u i * k : ℤ))
  have h6 := Int.lt_floor_add_one (t - (u i * k : ℤ))
  obtain ⟨h7, h8⟩ := abs_lt.1 h1
  have h9 : ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ℝ) < (r + 1 : ℤ) := by push_cast at *; linarith
  have h10 : ((-(r + 1 : ℤ) : ℤ) : ℝ) < ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ℝ) := by
    push_cast at *; linarith
  have h11 : ⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ < r + 1 := by exact_mod_cast h9
  have h12 : -(r + 1 : ℤ) < ⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ := by exact_mod_cast h10
  omega

/-- Two points of one box differ by a lattice vector and a displacement within the box. -/
theorem exists_period_of_boxOf_eq {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] {x y : Plane}
    (h : boxOf L k x = boxOf L k y) : ∃ u : Fin 2 → ℤ,
      corner (L / k) (fun l => ⌊x l / (L / k)⌋) = corner (L / k) (fun l => ⌊y l / (L / k)⌋) + period L u ∧
        ‖x - y - period L u‖ ≤ 2 * (L / k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hs : 0 < L / k := by positivity
  have h1 : ∀ l, ∃ d : ℤ, ⌊x l / (L / k)⌋ = ⌊y l / (L / k)⌋ + k * d := fun l => by
    have h2 := congrFun h l
    simp only [boxOf] at h2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    obtain ⟨d, hd⟩ := h2
    have e : ∀ a : ℝ, a * k / L = a / (L / k) := fun a => by field_simp
    rw [e, e] at hd
    exact ⟨-d, by linear_combination -hd⟩
  choose u hu using h1
  refine ⟨u, ?_, ?_⟩
  · ext l
    rw [PiLp.add_apply, corner_apply, corner_apply, hu l]
    have : (period L u) l = L * u l := rfl
    rw [this]
    push_cast
    field_simp
  · rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : ∀ l, ‖(x - y - period L u) l‖ ^ 2 ≤ (L / k) ^ 2 := fun l => by
      rw [Real.norm_eq_abs, sq_abs]
      have e : (x - y - period L u) l = x l - y l - L * u l := rfl
      have h4 := Int.floor_le (x l / (L / k))
      have h5 := Int.lt_floor_add_one (x l / (L / k))
      have h6 := Int.floor_le (y l / (L / k))
      have h7 := Int.lt_floor_add_one (y l / (L / k))
      rw [hu l] at h4 h5
      push_cast at h4 h5
      rw [le_div_iff₀ hs] at h4 h6
      rw [div_lt_iff₀ hs] at h5 h7
      have h8 : (k : ℝ) * u l * (L / k) = L * u l := by field_simp
      rw [e]
      refine sq_le_sq' ?_ ?_ <;> nlinarith
    rw [Fin.sum_univ_two]
    have := h3 0
    have := h3 1
    nlinarith [sq_nonneg (L / k)]

/-! ### Gaussian sums -/

theorem lintegral_gauss {T : ℝ} (hT : 0 < T) (c : Plane) :
    ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-‖x - c‖ ^ 2 / T)) = ENNReal.ofReal (Real.pi * T) := by
  have h := Trotter.integral_gauss (inv_pos.2 hT) c
  have e : (fun Q : Plane => Real.exp (-T⁻¹ * ‖Q - c‖ ^ 2)) = fun x => Real.exp (-‖x - c‖ ^ 2 / T) := by
    funext x; congr 1; field_simp
  rw [e, div_inv_eq_mul] at h
  have hi : Integrable fun x : Plane => Real.exp (-‖x - c‖ ^ 2 / T) := by
    refine not_not.1 fun hn => ?_
    rw [integral_undef hn] at h
    have := Real.pi_pos
    nlinarith [mul_pos this hT]
  rw [← h, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]

/-- Gaussian sums over points in the plane with distances at least `r`, for a width of at least `r`. -/
theorem sum_gauss_le_aux {ι : Type*} (S : Finset ι) (p : ι → Plane) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hrT : r ^ 2 ≤ T) (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ ‖p i - p i'‖) (y : Plane) :
    ∑ i ∈ S, Real.exp (-‖p i - y‖ ^ 2 / T) ≤ 11 * (T / r ^ 2) := by
  have hpi := Real.pi_pos
  have hdisj : (S : Set ι).PairwiseDisjoint fun i => Metric.ball (p i) (r / 2) := by
    intro i hi i' hi' hne
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [hsep i hi i' hi' hne]
  have h1 : ∀ i, ENNReal.ofReal (Real.exp (-‖p i - y‖ ^ 2 / T)) * ENNReal.ofReal (Real.pi * (r / 2) ^ 2) ≤
      ENNReal.ofReal (Real.exp (1 / 4)) *
        ∫⁻ x in Metric.ball (p i) (r / 2), ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * T))) := by
    intro i
    have hv : volume (Metric.ball (p i) (r / 2)) = ENNReal.ofReal (Real.pi * (r / 2) ^ 2) := by
      rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
    rw [← hv, ← setLIntegral_const, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono (by fun_prop) fun x hx => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h2 : ‖x - y‖ ≤ ‖x - p i‖ + ‖p i - y‖ := by
      calc ‖x - y‖ = ‖(x - p i) + (p i - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h3 : ‖x - y‖ ^ 2 ≤ 2 * ‖p i - y‖ ^ 2 + r ^ 2 / 2 := by
      have := norm_nonneg (x - y)
      have := norm_nonneg (x - p i)
      nlinarith [sq_nonneg (‖x - p i‖ - ‖p i - y‖)]
    have h4 : 1 / 4 + -‖x - y‖ ^ 2 / (2 * T) - -‖p i - y‖ ^ 2 / T =
        (T - 2 * ‖x - y‖ ^ 2 + 4 * ‖p i - y‖ ^ 2) / (4 * T) := by field_simp; ring
    have h5 : 0 ≤ (T - 2 * ‖x - y‖ ^ 2 + 4 * ‖p i - y‖ ^ 2) / (4 * T) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have h2 : ENNReal.ofReal ((∑ i ∈ S, Real.exp (-‖p i - y‖ ^ 2 / T)) * (Real.pi * (r / 2) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (1 / 4) * (Real.pi * (2 * T))) := by
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, Finset.sum_mul,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ← lintegral_gauss (by positivity : 0 < 2 * T) y]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [← Finset.mul_sum, ← lintegral_biUnion_finset hdisj fun _ _ => Metric.isOpen_ball.measurableSet]
    gcongr
    exact Measure.restrict_le_self
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : Real.exp (1 / 4) ≤ 11 / 8 := by
    have h4 : Real.exp (1 / 4) ^ 4 ≤ (11 / 8 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
      have := Real.exp_one_lt_d9
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h4
  have h5 : (∑ i ∈ S, Real.exp (-‖p i - y‖ ^ 2 / T)) * r ^ 2 ≤ 11 * T := by
    have h6 : (∑ i ∈ S, Real.exp (-‖p i - y‖ ^ 2 / T)) * r ^ 2 * (Real.pi / 4) ≤ 11 * T * (Real.pi / 4) := by
      have h7 : Real.exp (1 / 4) * (Real.pi * (2 * T)) ≤ 11 / 8 * (Real.pi * (2 * T)) := by gcongr
      nlinarith
    exact le_of_mul_le_mul_right h6 (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h5

theorem sum_gauss_le {ι : Type*} (S : Finset ι) (p : ι → Plane) {r T : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ ‖p i - p i'‖) (y : Plane) :
    ∑ i ∈ S, Real.exp (-‖p i - y‖ ^ 2 / T) ≤ 11 * (1 + T / r ^ 2) := by
  rcases le_total (r ^ 2) T with h | h
  · have := sum_gauss_le_aux S p hr hT h hsep y
    linarith
  · have h1 : √T ≤ r := Real.sqrt_le_iff.2 ⟨hr.le, h⟩
    have h2 := sum_gauss_le_aux S p (Real.sqrt_pos.2 hT) hT (Real.sq_sqrt hT.le).le
      (fun i hi i' hi' hne => h1.trans (hsep i hi i' hi' hne)) y
    rw [Real.sq_sqrt hT.le, div_self hT.ne'] at h2
    have : 0 ≤ T / r ^ 2 := by positivity
    linarith

/-- **Packing.** Gaussian sums on the torus over points `q i` near separated points `p i`. -/
theorem sum_torus_gauss_le {ι : Type*} {L : ℝ} (hL : 0 < L) (S : Finset ι) (p q : ι → Plane) {r T d : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → r ≤ torusNorm L (p i - p i'))
    (hq : ∀ i ∈ S, ‖q i - p i‖ ≤ d) (y : Plane) :
    ∑ i ∈ S, Real.exp (-torusNorm L (y - q i) ^ 2 / T) ≤
      11 * Real.exp (d ^ 2 / T) * (1 + 2 * T / r ^ 2) := by
  choose u hu using fun i => Insertion.exists_torusNorm_eq hL (y - q i)
  have h1 : ∀ i ∈ S, Real.exp (-torusNorm L (y - q i) ^ 2 / T) ≤ Real.exp (d ^ 2 / T) *
      Real.exp (-‖(p i - period L (u i)) - y‖ ^ 2 / (2 * T)) := fun i hi => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : ‖(p i - period L (u i)) - y‖ ≤ torusNorm L (y - q i) + d := by
      calc ‖(p i - period L (u i)) - y‖ = ‖-(y - q i + period L (u i)) - (q i - p i)‖ := by
            congr 1; abel
        _ ≤ ‖y - q i + period L (u i)‖ + ‖q i - p i‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_neg]
        _ ≤ _ := by rw [hu i]; gcongr; exact hq i hi
    have h3 : ‖(p i - period L (u i)) - y‖ ^ 2 ≤ 2 * torusNorm L (y - q i) ^ 2 + 2 * d ^ 2 := by
      have := norm_nonneg ((p i - period L (u i)) - y)
      nlinarith [sq_nonneg (torusNorm L (y - q i) - d)]
    have h4 : d ^ 2 / T + -‖(p i - period L (u i)) - y‖ ^ 2 / (2 * T) - -torusNorm L (y - q i) ^ 2 / T =
        (2 * d ^ 2 - ‖(p i - period L (u i)) - y‖ ^ 2 + 2 * torusNorm L (y - q i) ^ 2) / (2 * T) := by
      field_simp; ring
    have h5 : 0 ≤ (2 * d ^ 2 - ‖(p i - period L (u i)) - y‖ ^ 2 + 2 * torusNorm L (y - q i) ^ 2) / (2 * T) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have h2 := sum_gauss_le S (fun i => p i - period L (u i)) hr (by positivity : 0 < 2 * T)
    (fun i hi i' hi' hne => by
      refine (hsep i hi i' hi' hne).trans ?_
      refine (torusNorm_le L _ (u i' - u i)).trans (le_of_eq ?_)
      congr 1
      rw [sub_eq_add_neg (u i'), LoopBounds.period_add, LoopBounds.period_neg]
      abel) y
  calc _ ≤ ∑ i ∈ S, Real.exp (d ^ 2 / T) * Real.exp (-‖(p i - period L (u i)) - y‖ ^ 2 / (2 * T)) :=
        Finset.sum_le_sum h1
    _ ≤ Real.exp (d ^ 2 / T) * (11 * (1 + 2 * T / r ^ 2)) := by
        rw [← Finset.mul_sum]; gcongr
    _ = _ := by ring

/-- **Averaging.** The Gaussian mean over a cell of side `s` for a point that moves with the factor `θ`. -/
theorem lintegral_torus_gauss_le {L s T θ : ℝ} (hs : 0 < s) (hL : 20 * s ≤ L) (hT : 0 < T)
    (hθ : 1 / 4 ≤ θ) (hθ1 : θ ≤ 1) (q : Fin 2 → ℤ) (y : Plane) :
    ∫⁻ z in planeBox s q, ENNReal.ofReal (Real.exp (-torusNorm L (y - θ • z) ^ 2 / T)) ≤
      ENNReal.ofReal (52 * T) := by
  have hL0 : 0 < L := by linarith
  have hpi := Real.pi_pos
  have hvol : volume (planeBox s q) = ENNReal.ofReal (s ^ 2) := by
    have : planeBox s q = (fun x => x - corner s q) ⁻¹' cell s := by ext; simp [mem_planeBox_iff]
    rw [this, (measurePreserving_sub_right volume (corner s q)).measure_preimage
      (LoopBounds.measurableSet_cell s).nullMeasurableSet, LoopBounds.volume_cell hs]
  set z₀ := corner s q with hz₀
  obtain ⟨u₀, hu₀⟩ := Insertion.exists_torusNorm_eq hL0 (y - θ • z₀)
  have h1 : ∀ z ∈ planeBox s q, Real.exp (-torusNorm L (y - θ • z) ^ 2 / T) ≤
      T / s ^ 2 + Real.exp (-‖z - θ⁻¹ • (y + period L u₀)‖ ^ 2 / (16 * T)) := by
    intro z hz
    have hzz : ‖θ • (z₀ - z)‖ ≤ 2 * s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
      have h2 := norm_le_of_mem_cell hs (mem_planeBox_iff.1 hz)
      have := norm_nonneg (z - corner s q)
      rw [hz₀]
      nlinarith
    rcases le_or_gt s (torusNorm L (y - θ • z)) with h | h
    · refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
      have h3 : 0 < s ^ 2 / T := by positivity
      calc Real.exp (-torusNorm L (y - θ • z) ^ 2 / T) ≤ Real.exp (-(s ^ 2 / T)) := by
            refine Real.exp_le_exp.2 ?_
            rw [neg_div]
            gcongr
        _ ≤ (s ^ 2 / T)⁻¹ := by
            rw [Real.exp_neg]
            exact inv_anti₀ h3 (by linarith [Real.add_one_le_exp (s ^ 2 / T)])
        _ = _ := by rw [inv_div]
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      obtain ⟨u, hu⟩ := Insertion.exists_torusNorm_eq hL0 (y - θ • z)
      have h3 : torusNorm L (y - θ • z₀) ≤ 3 * s := by
        calc torusNorm L (y - θ • z₀) = torusNorm L ((y - θ • z) + -(θ • (z₀ - z))) := by
              congr 1; rw [smul_sub]; abel
          _ ≤ torusNorm L (y - θ • z) + ‖-(θ • (z₀ - z))‖ := torusNorm_triangle _ _ _
          _ ≤ _ := by rw [norm_neg]; linarith
      have h4 : u = u₀ := by
        have h5 : ‖period L (u - u₀)‖ < L := by
          calc ‖period L (u - u₀)‖ =
                ‖((y - θ • z) + period L u) - ((y - θ • z₀) + period L u₀) - θ • (z₀ - z)‖ := by
                congr 1
                rw [sub_eq_add_neg u, LoopBounds.period_add, LoopBounds.period_neg, smul_sub]
                abel
            _ ≤ ‖(y - θ • z) + period L u‖ + ‖(y - θ • z₀) + period L u₀‖ + ‖θ • (z₀ - z)‖ :=
                (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
            _ < _ := by rw [← hu, ← hu₀]; linarith
        exact sub_eq_zero.1 (eq_zero_of_norm_period_lt hL0 h5)
      rw [hu, h4]
      refine Real.exp_le_exp.2 ?_
      have h6 : y - θ • z + period L u₀ = -(θ • (z - θ⁻¹ • (y + period L u₀))) := by
        rw [smul_sub, smul_inv_smul₀ (by linarith)]
        abel
      rw [h6, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), neg_div, neg_div, neg_le_neg_iff,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 : 1 ≤ 16 * θ ^ 2 := by nlinarith
      have h8 := mul_le_mul_of_nonneg_right h7
        (by positivity : 0 ≤ ‖z - θ⁻¹ • (y + period L u₀)‖ ^ 2 * T)
      nlinarith
  calc _ ≤ ∫⁻ z in planeBox s q, (ENNReal.ofReal (T / s ^ 2) +
        ENNReal.ofReal (Real.exp (-‖z - θ⁻¹ • (y + period L u₀)‖ ^ 2 / (16 * T)))) := by
        refine setLIntegral_mono (by fun_prop) fun z hz => ?_
        rw [← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (h1 z hz)
    _ = ENNReal.ofReal (T / s ^ 2) * ENNReal.ofReal (s ^ 2) + ∫⁻ z in planeBox s q,
        ENNReal.ofReal (Real.exp (-‖z - θ⁻¹ • (y + period L u₀)‖ ^ 2 / (16 * T))) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, hvol]
    _ ≤ ENNReal.ofReal T + ENNReal.ofReal (Real.pi * (16 * T)) := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        · rw [← lintegral_gauss (by positivity : 0 < 16 * T) (θ⁻¹ • (y + period L u₀))]
          exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add hT.le (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := Real.pi_lt_d2
        nlinarith

end BoseGas2D.Gas.Reserve
