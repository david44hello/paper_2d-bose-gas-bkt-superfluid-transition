-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.TiltPrice
import BoseGas2D.Gas.UnfoldLegs

/-!
# Sums over pairs of boxes

The distance of boxes on the torus, its relation to the distance of points, and the sum of a power of the
distance of two boxes against Gaussian factors.
-/

public section

open MeasureTheory Set

namespace BoseGas2D.Gas.GridUpper

/-! ### The distance of boxes -/

theorem le_boxDist {k : ℕ} (c c' : Fin 2 → ZMod k) (i : Fin 2) :
    (c i - c' i).valMinAbs.natAbs ≤ boxDist c c' :=
  Finset.le_sup (f := fun i => (c i - c' i).valMinAbs.natAbs) (Finset.mem_univ i)

theorem exists_eq_boxDist {k : ℕ} (c c' : Fin 2 → ZMod k) :
    ∃ i, boxDist c c' = (c i - c' i).valMinAbs.natAbs := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => (c i - c' i).valMinAbs.natAbs
  exact ⟨i, hi⟩

theorem boxDist_comm {k : ℕ} (c c' : Fin 2 → ZMod k) : boxDist c c' = boxDist c' c := by
  unfold boxDist
  congr 1
  funext i
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem boxDist_triangle {k : ℕ} (a b c : Fin 2 → ZMod k) :
    boxDist a c ≤ boxDist a b + boxDist b c := by
  obtain ⟨i, hi⟩ := exists_eq_boxDist a c
  rw [hi, ← sub_add_sub_cancel (a i) (b i) (c i)]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (le_boxDist a b i) (le_boxDist b c i)))

/-- One coordinate: the distance of two points up to periods. -/
theorem exists_coordinate {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    ∃ u : ℤ, |y - x + L * u| ≤
      L / k * ((((⌊x * k / L⌋ : ℤ) : ZMod k) - ((⌊y * k / L⌋ : ℤ) : ZMod k)).valMinAbs.natAbs + 1) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  set s := x * k / L with hs
  set t := y * k / L with ht
  set e := (((⌊s⌋ : ℤ) : ZMod k) - ((⌊t⌋ : ℤ) : ZMod k)).valMinAbs with he
  have h1 : ((e : ℤ) : ZMod k) = ((⌊s⌋ - ⌊t⌋ : ℤ) : ZMod k) := by
    rw [he, ZMod.coe_valMinAbs]
    push_cast
    rfl
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hm' : (⌊s⌋ : ℝ) - ⌊t⌋ - e = k * m := by exact_mod_cast hm
  have h2 : ((e.natAbs : ℕ) : ℝ) = |(e : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨m, ?_⟩
  have h3 : y - x + L * m = L / k * (-e + (Int.fract t - Int.fract s)) := by
    have hx : x = L / k * s := by rw [hs]; field_simp
    have hy : y = L / k * t := by rw [ht]; field_simp
    have hLm : L * m = L / k * (k * m) := by field_simp
    rw [hLm, ← hm', hy, hx, Int.fract, Int.fract]
    ring
  rw [h3, abs_mul, abs_of_pos (div_pos hL hk), h2]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (div_pos hL hk).le
  rw [abs_neg]
  gcongr
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg s, (Int.fract_lt_one s).le, Int.fract_nonneg t,
    (Int.fract_lt_one t).le]

/-- The distance of two points is bounded by the distance of their boxes. -/
theorem torusNorm_le_boxDist {k : ℕ} [NeZero k] {L : ℝ} (hL : 0 < L) (x z : Plane) :
    torusNorm L z ≤ 2 * (L / k) * (1 + boxDist (boxOf L k x) (boxOf L k (x + z))) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  choose u hu using fun i : Fin 2 => exists_coordinate (k := k) hL (x i) ((x + z) i)
  set D : ℝ := ((boxDist (boxOf L k x) (boxOf L k (x + z)) : ℕ) : ℝ) with hD
  have h1 : ∀ i, |(z + period L u) i| ≤ L / k * (1 + D) := fun i => by
    have h2 := hu i
    have h3 : (x + z) i - x i + L * u i = (z + period L u) i := by
      rw [PiLp.add_apply, PiLp.add_apply, Unfold.period_apply]
      ring
    rw [h3] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (div_pos hL hk).le)
    have h4 : ((boxOf L k x i - boxOf L k (x + z) i).valMinAbs.natAbs : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast le_boxDist _ _ i
    rw [add_comm]
    exact add_le_add le_rfl h4
  have h0 : 0 ≤ L / k * (1 + D) := by positivity
  refine (ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u).trans ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h5 := sq_le_sq' (abs_le.1 (h1 0)).1 (abs_le.1 (h1 0)).2
  have h6 := sq_le_sq' (abs_le.1 (h1 1)).1 (abs_le.1 (h1 1)).2
  nlinarith

/-! ### Gaussian sums -/

/-- The summand for one coordinate. -/
@[expose] noncomputable def bump (γ : ℝ) (a : ℤ) : ℝ := (1 + |(a : ℝ)|) * Real.exp (-(γ / 2) * (a : ℝ) ^ 2)

theorem bump_pos (γ : ℝ) (a : ℤ) : 0 < bump γ a := by
  unfold bump
  positivity

theorem summable_bump {γ : ℝ} (hγ : 0 < γ) : Summable (bump γ) := by
  have h1 : Summable fun n : ℕ => (1 + (n : ℝ)) * Real.exp (-(γ / 2) * n) := by
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 0 (half_pos hγ)
    have h3 := Real.summable_pow_mul_exp_neg_nat_mul 1 (half_pos hγ)
    refine (h2.add h3).congr fun n => ?_
    ring
  have h4 : ∀ n : ℕ, (1 + (n : ℝ)) * Real.exp (-(γ / 2) * (n : ℝ) ^ 2) ≤
      (1 + (n : ℝ)) * Real.exp (-(γ / 2) * n) := fun n => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h5 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith
  have h6 : Summable fun n : ℕ => (1 + (n : ℝ)) * Real.exp (-(γ / 2) * (n : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => by positivity) h4 h1
  refine Summable.of_nat_of_neg (h6.congr fun n => ?_) (h6.congr fun n => ?_)
  · simp [bump]
  · simp [bump]

theorem sum_bump_le {γ : ℝ} (hγ : 0 < γ) {k : ℕ} [NeZero k] (b : ZMod k) :
    ∑ a : ZMod k, bump γ (b - a).valMinAbs ≤ ∑' a, bump γ a := by
  have h1 : ∑ a : ZMod k, bump γ (b - a).valMinAbs = ∑ a : ZMod k, bump γ a.valMinAbs :=
    Fintype.sum_equiv (Equiv.subLeft b) _ _ fun a => rfl
  rw [h1, ← Finset.sum_image (f := bump γ) (g := fun a : ZMod k => a.valMinAbs)
    fun a _ a' _ h => ZMod.injective_valMinAbs h]
  exact (summable_bump hγ).sum_le_tsum _ fun a _ => (bump_pos γ a).le

theorem summand_le {γ : ℝ} (hγ : 0 < γ) {k : ℕ} (b c : Fin 2 → ZMod k) :
    Real.exp (-γ * (boxDist b c : ℝ) ^ 2) * (1 + boxDist b c) ≤ ∏ i, bump γ (b i - c i).valMinAbs := by
  set e : Fin 2 → ℤ := fun i => (b i - c i).valMinAbs with he
  have hc : ∀ i, |(e i : ℝ)| = ((e i).natAbs : ℕ) := fun i => by rw [Nat.cast_natAbs, Int.cast_abs]
  have h1 : ∀ i, |(e i : ℝ)| ≤ boxDist b c := fun i => by
    rw [hc]
    exact_mod_cast le_boxDist b c i
  have h2 : (boxDist b c : ℝ) ≤ |(e 0 : ℝ)| + |(e 1 : ℝ)| := by
    obtain ⟨i, hi⟩ := exists_eq_boxDist b c
    have h3 : (boxDist b c : ℝ) = |(e i : ℝ)| := by rw [hc, hi]
    rw [h3]
    fin_cases i
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have h4 : ∀ i, (e i : ℝ) ^ 2 ≤ (boxDist b c : ℝ) ^ 2 := fun i => by
    rw [← sq_abs (e i : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
  have h5 : ∏ i, bump γ (b i - c i).valMinAbs = Real.exp (-(γ / 2) * ((e 0 : ℝ) ^ 2 + (e 1 : ℝ) ^ 2)) *
      ((1 + |(e 0 : ℝ)|) * (1 + |(e 1 : ℝ)|)) := by
    rw [Fin.prod_univ_two, mul_add, Real.exp_add]
    simp only [bump, he]
    ring
  rw [h5]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (by positivity) (Real.exp_pos _).le
  · nlinarith [h4 0, h4 1]
  · nlinarith [abs_nonneg (e 0 : ℝ), abs_nonneg (e 1 : ℝ),
      mul_nonneg (abs_nonneg (e 0 : ℝ)) (abs_nonneg (e 1 : ℝ))]

/-- The sum over all boxes, uniformly in their number. -/
theorem exists_sum_box_le {γ : ℝ} (hγ : 0 < γ) : ∃ S : ℝ, 0 < S ∧ ∀ (k : ℕ) [NeZero k]
    (b : Fin 2 → ZMod k), ∑ c, Real.exp (-γ * (boxDist b c : ℝ) ^ 2) * (1 + boxDist b c) ≤ S := by
  classical
  have hS : 0 < ∑' a, bump γ a := (summable_bump hγ).tsum_pos (fun a => (bump_pos γ a).le) 0 (bump_pos γ 0)
  refine ⟨(∑' a, bump γ a) ^ 2, by positivity, fun k _ b => ?_⟩
  calc _ ≤ ∑ c : Fin 2 → ZMod k, ∏ i, bump γ (b i - c i).valMinAbs :=
        Finset.sum_le_sum fun c _ => summand_le hγ b c
    _ = ∏ i, ∑ a : ZMod k, bump γ (b i - a).valMinAbs := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ (∑' a, bump γ a) ^ 2 := by
        rw [Fin.prod_univ_two, sq]
        exact mul_le_mul (sum_bump_le hγ (b 0)) (sum_bump_le hγ (b 1))
          (Finset.sum_nonneg fun a _ => (bump_pos γ _).le) hS.le

/-- The power of the distance passes from the pair `(c, c')` to the pair `(b, b')`. -/
theorem rpow_boxDist_le {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {k : ℕ} (b b' c c' : Fin 2 → ZMod k) :
    (1 + boxDist c c' : ℝ) ^ (-ν) ≤
      (1 + boxDist b b' : ℝ) ^ (-ν) * ((1 + boxDist b c) * (1 + boxDist b' c')) := by
  have h1 : (1 + boxDist b b' : ℝ) ≤ (1 + boxDist c c') * ((1 + boxDist b c) * (1 + boxDist b' c')) := by
    have h2 : boxDist b b' ≤ boxDist b c + (boxDist c c' + boxDist b' c') := by
      rw [boxDist_comm b' c']
      exact (boxDist_triangle b c b').trans (Nat.add_le_add_left (boxDist_triangle c c' b') _)
    have h3 : (boxDist b b' : ℝ) ≤ boxDist b c + (boxDist c c' + boxDist b' c') := by exact_mod_cast h2
    have x0 : (0 : ℝ) ≤ boxDist b c := Nat.cast_nonneg _
    have y0 : (0 : ℝ) ≤ boxDist c c' := Nat.cast_nonneg _
    have z0 : (0 : ℝ) ≤ boxDist b' c' := Nat.cast_nonneg _
    have := mul_nonneg x0 y0
    have := mul_nonneg y0 z0
    have := mul_nonneg x0 z0
    have := mul_nonneg (mul_nonneg x0 y0) z0
    nlinarith
  have h4 : (1 : ℝ) ≤ (1 + boxDist b c) * (1 + boxDist b' c') :=
    one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have h5 := Real.rpow_le_rpow (by positivity) h1 hν
  rw [Real.mul_rpow (by positivity) (by positivity)] at h5
  have h6 : ((1 + boxDist b c : ℝ) * (1 + boxDist b' c')) ^ ν ≤ (1 + boxDist b c) * (1 + boxDist b' c') := by
    simpa using Real.rpow_le_rpow_of_exponent_le h4 hν1
  have p1 : (0 : ℝ) < (1 + boxDist b b' : ℝ) ^ ν := by positivity
  have p2 : (0 : ℝ) < (1 + boxDist c c' : ℝ) ^ ν := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_mul_eq_div,
    inv_le_comm₀ p2 (by positivity), inv_div, div_le_iff₀ (by positivity)]
  exact h5.trans (mul_le_mul_of_nonneg_left h6 p2.le)

/-- **The sum over the pairs of boxes.** -/
theorem exists_sum_pair_le {γ : ℝ} (hγ : 0 < γ) : ∃ S : ℝ, 0 < S ∧ ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
    ∀ (k : ℕ) [NeZero k] (b b' : Fin 2 → ZMod k), ∑ c, ∑ c',
      Real.exp (-γ * ((boxDist b c : ℝ) ^ 2 + (boxDist b' c' : ℝ) ^ 2)) * (1 + boxDist c c' : ℝ) ^ (-ν) ≤
        S * (1 + boxDist b b' : ℝ) ^ (-ν) := by
  obtain ⟨S, hS, h⟩ := exists_sum_box_le hγ
  refine ⟨S * S, by positivity, fun ν hν hν1 k _ b b' => ?_⟩
  set P := (1 + boxDist b b' : ℝ) ^ (-ν) with hP
  have hP0 : 0 ≤ P := by positivity
  calc _ ≤ ∑ c, ∑ c', P * ((Real.exp (-γ * (boxDist b c : ℝ) ^ 2) * (1 + boxDist b c)) *
          (Real.exp (-γ * (boxDist b' c' : ℝ) ^ 2) * (1 + boxDist b' c'))) := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
        refine (mul_le_mul_of_nonneg_left (rpow_boxDist_le hν hν1 b b' c c') (Real.exp_pos _).le).trans_eq ?_
        rw [mul_add, Real.exp_add]
        ring
    _ = P * ((∑ c, Real.exp (-γ * (boxDist b c : ℝ) ^ 2) * (1 + boxDist b c)) *
          ∑ c', Real.exp (-γ * (boxDist b' c' : ℝ) ^ 2) * (1 + boxDist b' c')) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    _ ≤ P * (S * S) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (h k b) (h k b') ?_ hS.le) hP0
        exact Finset.sum_nonneg fun c _ => by positivity
    _ = _ := mul_comm _ _

/-- The power of the distance of the boxes against the power of the distance of the points. -/
theorem rpow_boxDist_le_torusNorm {ν s : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {k : ℕ} [NeZero k] {L : ℝ}
    (hL : 0 < L) (hs : L / k ≤ s) (x z : Plane) :
    (1 + boxDist (boxOf L k x) (boxOf L k (x + z)) : ℝ) ^ (-ν) ≤
      (1 + 2 * s) * (1 + torusNorm L z) ^ (-ν) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hs0 : 0 < s := (div_pos hL hk).trans_le hs
  have h0 : 0 ≤ torusNorm L z := Unfold.torusNorm_nonneg L z
  have h1 := torusNorm_le_boxDist (k := k) hL x z
  set D : ℝ := ((boxDist (boxOf L k x) (boxOf L k (x + z)) : ℕ) : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have h2 : 1 + torusNorm L z ≤ (1 + 2 * s) * (1 + D) := by
    have h3 : 2 * (L / k) * (1 + D) ≤ 2 * s * (1 + D) := by gcongr
    linarith
  have h5 := Real.rpow_le_rpow (by positivity) h2 hν
  rw [Real.mul_rpow (by positivity) (by positivity)] at h5
  have h6 : (1 + 2 * s) ^ ν ≤ 1 + 2 * s := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + 2 * s) hν1
  have p1 : (0 : ℝ) < (1 + torusNorm L z) ^ ν := by positivity
  have p2 : (0 : ℝ) < (1 + D) ^ ν := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    inv_le_comm₀ p2 (by positivity), inv_div, div_le_iff₀ (by positivity), mul_comm]
  exact h5.trans (mul_le_mul_of_nonneg_right h6 p2.le)

end BoseGas2D.Gas.GridUpper
