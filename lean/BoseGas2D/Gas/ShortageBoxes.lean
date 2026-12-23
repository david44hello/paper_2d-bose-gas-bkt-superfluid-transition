-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.UnfoldLegs

/-!
# Shortage: boxes and the windows in their middle

Every box is divided into `24 × 24` small boxes. A window is the set of small boxes with numbers from `a`
to `b` in each direction, in the boxes of a given set.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

open Unfold

/-! ### Labels -/

theorem measurable_floors (L : ℝ) (k : ℕ) :
    Measurable fun x : Plane => fun i : Fin 2 => ⌊x i * k / L⌋ :=
  measurable_pi_iff.2 fun i => Int.measurable_floor.comp (by fun_prop)

theorem measurableSet_boxOf (L : ℝ) (k : ℕ) (S : Set (Fin 2 → ZMod k)) :
    MeasurableSet {x : Plane | boxOf L k x ∈ S} :=
  measurable_floors L k (MeasurableSet.of_discrete
    (s := {m : Fin 2 → ℤ | (fun i => (m i : ZMod k)) ∈ S}))

theorem boxOf_add_period {L : ℝ} (hL : 0 < L) (k : ℕ) (x : Plane) (u : Fin 2 → ℤ) :
    boxOf L k (x + period L u) = boxOf L k x := by
  funext i
  have h : (x + period L u) i * k / L = x i * k / L + ((u i * k : ℤ) : ℝ) := by
    rw [PiLp.add_apply, period_apply]
    push_cast
    field_simp
  simp only [boxOf]
  rw [h, Int.floor_add_intCast]
  push_cast
  simp

theorem exists_shift_lt {L r : ℝ} {z : Plane} (h : torusNorm L z < r) :
    ∃ u : Fin 2 → ℤ, ∀ i, |z i + L * u i| < r := by
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt h
  refine ⟨u, fun i => lt_of_le_of_lt ?_ hu⟩
  have h1 := PiLp.norm_apply_le (z + period L u) i
  rwa [PiLp.add_apply, period_apply, Real.norm_eq_abs] at h1

/-- Scaled coordinates of two points at a short distance. -/
theorem exists_floor_shift {L r : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) {x y : Plane}
    (h : torusNorm L (x - y) < r * (L / k)) :
    ∃ u : Fin 2 → ℤ, ∀ i, |x i * k / L - (y i * k / L - (u i * k : ℤ))| < r := by
  obtain ⟨u, hu⟩ := exists_shift_lt h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨u, fun i => ?_⟩
  have h1 : x i * k / L - (y i * k / L - (u i * k : ℤ)) = ((x - y) i + L * u i) * (k / L) := by
    rw [PiLp.sub_apply]
    push_cast
    field_simp
    ring
  rw [h1, abs_mul, abs_of_pos (div_pos hk' hL)]
  calc _ < r * (L / k) * (k / L) := by gcongr; exact hu i
    _ = r := by field_simp

/-! ### The area of a set of boxes -/

theorem volume_square {a : ℝ} (ha : 0 < a) (q : Fin 2 → ℝ) :
    volume {x : Plane | ∀ i, x i ∈ Ico (q i) (q i + a)} = ENNReal.ofReal (a ^ 2) := by
  have h : {x : Plane | ∀ i, x i ∈ Ico (q i) (q i + a)} =
      (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' (univ.pi fun i => Ico (q i) (q i + a)) := by
    ext x; simp
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico, ENNReal.ofReal_pow ha.le]

theorem volume_boxes_le {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) :
    volume ({x | boxOf L k x ∈ B} ∩ cell L) ≤ ENNReal.ofReal (B.card * (L / k) ^ 2) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have h : {x | boxOf L k x ∈ B} ∩ cell L ⊆ ⋃ b ∈ B, {x : Plane | ∀ i,
      x i ∈ Ico ((b i).val * (L / k)) ((b i).val * (L / k) + L / k)} := by
    rintro x ⟨hx, hc⟩
    refine mem_iUnion₂.2 ⟨_, hx, fun i => ?_⟩
    have h0 : 0 ≤ ⌊x i * k / L⌋ :=
      Int.floor_nonneg.2 (div_nonneg (mul_nonneg (hc i).1 hk.le) hL.le)
    have h1 : ⌊x i * k / L⌋ < k := by
      rw [Int.floor_lt, div_lt_iff₀ hL]
      push_cast
      nlinarith [(hc i).2]
    have h2 : ((boxOf L k x i).val : ℤ) = ⌊x i * k / L⌋ := by
      simp only [boxOf]
      rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]
    have h3 : ((boxOf L k x i).val : ℝ) = ⌊x i * k / L⌋ := by exact_mod_cast h2
    have h4 := Int.floor_le (x i * k / L)
    have h5 := Int.lt_floor_add_one (x i * k / L)
    have h6 : x i = x i * k / L * (L / k) := by field_simp
    have h7 : 0 < L / k := by positivity
    rw [h3, mem_Ico]
    constructor
    · calc _ ≤ x i * k / L * (L / k) := by gcongr
        _ = x i := h6.symm
    · calc x i = x i * k / L * (L / k) := h6
        _ < (⌊x i * k / L⌋ + 1) * (L / k) := by gcongr
        _ = _ := by ring
  refine (measure_mono h).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [Finset.sum_congr rfl fun b _ => volume_square (by positivity : 0 < L / k)
    fun i => ((b i).val : ℝ) * (L / k), Finset.sum_const, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

theorem floor_div {L : ℝ} (k : ℕ) {s : ℕ} (hs : 0 < s) (x : ℝ) :
    ⌊x * k / L⌋ = ⌊x * (k * s : ℕ) / L⌋ / s := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [← Int.floor_div_natCast]
  congr 1
  push_cast
  field_simp

/-! ### Windows -/

/-- The small boxes with numbers from `a` to `b` in the boxes of `B`. -/
def window {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) (a b : ℤ) :
    Finset (Fin 2 → ZMod (k * 24)) :=
  Finset.univ.filter fun c => (fun i => (((c i).val / 24 : ℕ) : ZMod k)) ∈ B ∧
    ∀ i, a ≤ ((c i).val % 24 : ℕ) ∧ (((c i).val % 24 : ℕ) : ℤ) ≤ b

section Windows

variable {k : ℕ} [NeZero k] {B : Finset (Fin 2 → ZMod k)} {a b : ℤ}

/-- Windows in terms of integer numbers. -/
theorem intCast_mem_window (N : Fin 2 → ℤ) :
    (fun i => (N i : ZMod (k * 24))) ∈ window B a b ↔
      (fun i => ((N i / 24 : ℤ) : ZMod k)) ∈ B ∧ ∀ i, a ≤ N i % 24 ∧ N i % 24 ≤ b := by
  have h1 : ∀ i, (((N i : ZMod (k * 24)).val : ℕ) : ℤ) = N i % ((k * 24 : ℕ) : ℤ) := fun i =>
    ZMod.val_intCast _
  have h2 : ∀ i, (((N i : ZMod (k * 24)).val % 24 : ℕ) : ℤ) = N i % 24 := fun i => by
    push_cast
    rw [h1]
    exact Int.emod_emod_of_dvd _ ⟨k, by push_cast; ring⟩
  have h3 : ∀ i, ((((N i : ZMod (k * 24)).val / 24 : ℕ)) : ZMod k) = ((N i / 24 : ℤ) : ZMod k) := by
    intro i
    have h4 : (((N i : ZMod (k * 24)).val / 24 : ℕ) : ℤ) = N i / 24 - k * (N i / (k * 24 : ℕ)) := by
      push_cast
      rw [h1]
      have h5 := Int.emod_add_mul_ediv (N i) ((k * 24 : ℕ) : ℤ)
      push_cast at h5 ⊢
      set q := N i / (k * 24 : ℤ)
      set r := N i % (k * 24 : ℤ)
      have h6 : N i = r + k * q * 24 := by linarith
      rw [h6, Int.add_mul_ediv_right _ _ (by norm_num)]
      ring
    have h5 := congrArg (Int.cast : ℤ → ZMod k) h4
    rw [Int.cast_natCast] at h5
    rw [h5]
    push_cast
    simp
  simp only [window, Finset.mem_filter, Finset.mem_univ, true_and, h2, h3]

/-- The number of the small box of a point. -/
def num (L : ℝ) (k : ℕ) (x : Plane) (i : Fin 2) : ℤ := ⌊x i * (k * 24 : ℕ) / L⌋

omit [NeZero k] in
theorem boxOf_eq_num (L : ℝ) (k : ℕ) (x : Plane) :
    boxOf L k x = fun i => ((num L k x i / 24 : ℤ) : ZMod k) :=
  funext fun i => congrArg (Int.cast : ℤ → ZMod k) (floor_div k (by norm_num) (x i))

theorem mem_window (L : ℝ) (x : Plane) : boxOf L (k * 24) x ∈ window B a b ↔
    boxOf L k x ∈ B ∧ ∀ i, a ≤ num L k x i % 24 ∧ num L k x i % 24 ≤ b := by
  rw [boxOf_eq_num L k x]
  exact intCast_mem_window (num L k x)

/-- The neighbours of a window. -/
theorem mem_window_of_near {r : ℕ} (ha : r ≤ a) (hb : b + r ≤ 23) {N N' : Fin 2 → ℤ}
    (h : (fun i => (N' i : ZMod (k * 24))) ∈ window B a b) (hN : ∀ i, |N i - N' i| ≤ r) :
    (fun i => ((N i / 24 : ℤ) : ZMod k)) ∈ B ∧ ∀ i, a - r ≤ N i % 24 ∧ N i % 24 ≤ b + r := by
  obtain ⟨h1, h2⟩ := (intCast_mem_window N').1 h
  have h3 : ∀ i, N i / 24 = N' i / 24 ∧ a - r ≤ N i % 24 ∧ N i % 24 ≤ b + r := fun i => by
    have h4 := h2 i
    have h5 := abs_le.1 (hN i)
    omega
  refine ⟨?_, fun i => (h3 i).2⟩
  simp_rw [fun i => (h3 i).1]
  exact h1

theorem mem_of_mem_boxNear {r : ℕ} (ha : r ≤ a) (hb : b + r ≤ 23) {L : ℝ} {x : Plane}
    (h : boxOf L (k * 24) x ∈ boxNear r (window B a b)) :
    boxOf L k x ∈ B ∧ ∀ i, a - r ≤ num L k x i % 24 ∧ num L k x i % 24 ≤ b + r := by
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨c, hc, hd⟩ := h
  set d : Fin 2 → ℤ := fun i => (boxOf L (k * 24) x i - c i).valMinAbs with hd'
  have h1 : c = fun i => ((num L k x i - d i : ℤ) : ZMod (k * 24)) := by
    funext i
    push_cast
    rw [hd', ZMod.coe_valMinAbs]
    simp [boxOf, num]
  rw [h1] at hc
  rw [boxOf_eq_num]
  refine mem_window_of_near ha hb hc fun i => ?_
  rw [sub_sub_cancel, Int.abs_eq_natAbs]
  exact_mod_cast hd i

/-- Points at a short distance from a window. -/
theorem mem_window_of_dist {r : ℕ} (ha : r ≤ a) (hb : b + r ≤ 23) {L : ℝ} (hL : 0 < L)
    {x y : Plane} (hx : boxOf L (k * 24) x ∈ window B a b)
    (h : torusNorm L (y - x) < r * (L / (k * 24 : ℕ))) :
    boxOf L (k * 24) y ∈ window B (a - r) (b + r) := by
  obtain ⟨u, hu⟩ := exists_floor_shift hL (NeZero.pos (k * 24)) h
  have h1 : ∀ i, ⌊x i * (k * 24 : ℕ) / L - (u i * (k * 24 : ℕ) : ℤ)⌋ =
      num L k x i - u i * (k * 24 : ℕ) := fun i => Int.floor_sub_intCast _ _
  have h2 : (fun i => ((num L k x i - u i * (k * 24 : ℕ) : ℤ) : ZMod (k * 24))) ∈
      window B a b := by
    convert hx using 1
    funext i
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero]
    rfl
  rw [mem_window, boxOf_eq_num]
  refine mem_window_of_near ha hb h2 fun i => ?_
  rw [← h1]
  have h3 := abs_lt.1 (hu i)
  set s := y i * (k * 24 : ℕ) / L with hs
  set t := x i * (k * 24 : ℕ) / L - (u i * (k * 24 : ℕ) : ℤ)
  have h4 : num L k y i = ⌊s⌋ := rfl
  rw [h4]
  have h5 := Int.floor_le s
  have h6 := Int.lt_floor_add_one s
  have h7 := Int.floor_le t
  have h8 := Int.lt_floor_add_one t
  have h9 : ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) < ((r + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h10 : ((-(r + 1) : ℤ) : ℝ) < ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith
  have h11 : ⌊s⌋ - ⌊t⌋ < r + 1 := by exact_mod_cast h9
  have h12 : -(r + 1 : ℤ) < ⌊s⌋ - ⌊t⌋ := by exact_mod_cast h10
  rw [abs_le]
  omega

omit [NeZero k] in
/-- The middle of a box in terms of the numbers of the small boxes. -/
theorem mem_boxCore {L : ℝ} {x : Plane} (h : ∀ i, 4 ≤ num L k x i % 24 ∧ num L k x i % 24 ≤ 19) :
    x ∈ boxCore L k := by
  intro i
  have h1 : x i * k / L = x i * (k * 24 : ℕ) / L / 24 := by push_cast; ring
  have h2 : ⌊x i * k / L⌋ = num L k x i / 24 := floor_div k (by norm_num) (x i)
  have h3 := Int.floor_le (x i * (k * 24 : ℕ) / L)
  have h4 := Int.lt_floor_add_one (x i * (k * 24 : ℕ) / L)
  have h5 : num L k x i = ⌊x i * (k * 24 : ℕ) / L⌋ := rfl
  rw [← h5] at h3 h4
  have h6 := Int.emod_add_mul_ediv (num L k x i) 24
  have h7 : (num L k x i : ℝ) = (num L k x i % 24 : ℤ) + 24 * (num L k x i / 24 : ℤ) := by
    exact_mod_cast h6.symm
  have h8 : (4 : ℝ) ≤ (num L k x i % 24 : ℤ) := by exact_mod_cast (h i).1
  have h9 : ((num L k x i % 24 : ℤ) : ℝ) ≤ 19 := by exact_mod_cast (h i).2
  rw [Int.fract, h2, h1, mem_Icc]
  constructor <;> linarith

/-- The area of the inner windows. -/
theorem le_volume_window {L : ℝ} (hL : 0 < L) (B : Finset (Fin 2 → ZMod k)) :
    ENNReal.ofReal (B.card * (L / k) ^ 2 / 144) ≤
      volume ({x | boxOf L (k * 24) x ∈ window B 11 12} ∩ cell L) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hs : 0 < L / k := by positivity
  let Q : (Fin 2 → ZMod k) → Set Plane := fun b => {x : Plane | ∀ i,
    x i ∈ Ico ((b i).val * (L / k) + 11 / 24 * (L / k))
      ((b i).val * (L / k) + 11 / 24 * (L / k) + L / k / 12)}
  have hnum : ∀ b, ∀ x ∈ Q b, ∀ i, 11 ≤ num L k x i % 24 ∧ num L k x i % 24 ≤ 12 ∧
      num L k x i / 24 = (b i).val := by
    intro b x hx i
    obtain ⟨h1, h2⟩ := hx i
    have h3 : x i = x i * (k * 24 : ℕ) / L * (L / k / 24) := by push_cast; field_simp
    have h4 : ((24 * (b i).val + 11 : ℤ) : ℝ) ≤ x i * (k * 24 : ℕ) / L := by
      rw [le_div_iff₀ hL]
      push_cast
      have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (k : ℝ) * 24)
      have h6 : ((b i).val * (L / k) + 11 / 24 * (L / k)) * ((k : ℝ) * 24) =
        (24 * (b i).val + 11) * L := by field_simp
      linarith
    have h5 : x i * (k * 24 : ℕ) / L < ((24 * (b i).val + 13 : ℤ) : ℝ) := by
      rw [div_lt_iff₀ hL]
      push_cast
      have h5 := mul_lt_mul_of_pos_right h2 (by positivity : 0 < (k : ℝ) * 24)
      have h6 : ((b i).val * (L / k) + 11 / 24 * (L / k) + L / k / 12) * ((k : ℝ) * 24) =
        (24 * (b i).val + 13) * L := by field_simp; ring
      linarith
    have h6 : (24 * (b i).val + 11 : ℤ) ≤ num L k x i := Int.le_floor.2 h4
    have h7 : num L k x i < (24 * (b i).val + 13 : ℤ) := Int.floor_lt.2 h5
    omega
  have hbox : ∀ b, ∀ x ∈ Q b, boxOf L k x = b := fun b x hx => by
    rw [boxOf_eq_num]
    funext i
    rw [(hnum b x hx i).2.2]
    simp
  have hsub : (⋃ b ∈ B, Q b) ⊆ {x | boxOf L (k * 24) x ∈ window B 11 12} ∩ cell L := by
    refine iUnion₂_subset fun b hb x hx => ⟨?_, fun i => ?_⟩
    · refine (mem_window L x).2 ⟨by rw [hbox b x hx]; exact hb, fun i => ?_⟩
      exact ⟨(hnum b x hx i).1, (hnum b x hx i).2.1⟩
    · obtain ⟨h1, h2⟩ := hx i
      have h3 : ((b i).val : ℝ) + 1 ≤ k := by exact_mod_cast (ZMod.val_lt (b i))
      have h4 := mul_le_mul_of_nonneg_right h3 hs.le
      have h5 : (k : ℝ) * (L / k) = L := by field_simp
      rw [mem_Ico]
      constructor
      · exact le_trans (by positivity) h1
      · linarith
  have hQm : ∀ b, MeasurableSet (Q b) := fun b => by
    have : Q b = ⋂ i, (fun x : Plane => x i) ⁻¹' Ico ((b i).val * (L / k) + 11 / 24 * (L / k))
        ((b i).val * (L / k) + 11 / 24 * (L / k) + L / k / 12) := by ext x; simp [Q]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [measure_biUnion_finset (fun b _ b' _ hbb => ?_) fun b _ => hQm b]
  · rw [Finset.sum_congr rfl fun b _ => volume_square (by positivity : 0 < L / k / 12)
      fun i => ((b i).val : ℝ) * (L / k) + 11 / 24 * (L / k), Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · refine Set.disjoint_left.2 fun x hx hx' => hbb ?_
    rw [← hbox b x hx, ← hbox b' x hx']

end Windows

end BoseGas2D.Gas.Shortage
