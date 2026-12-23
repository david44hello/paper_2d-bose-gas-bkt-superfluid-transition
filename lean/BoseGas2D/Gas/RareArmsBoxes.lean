-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial
public import BoseGas2D.Gas.LoopBoundsHeat
public import BoseGas2D.Gas.UnfoldLegs

/-!
# Fine boxes and the heat kernel between them

The boxes of the grid of `k M × k M` boxes refine those of the grid of `k × k` boxes. The periodic heat
kernel between two fine boxes decreases like a power of their distance.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open LoopBounds

/-! ### Boxes -/

theorem boxOf_add_period {L : ℝ} (hL : 0 < L) (k : ℕ) (x : Plane) (u : Fin 2 → ℤ) :
    boxOf L k (x + period L u) = boxOf L k x := by
  funext i
  unfold boxOf
  have h1 : (x + period L u) i * k / L = x i * k / L + ((k * u i : ℤ) : ℝ) := by
    rw [PiLp.add_apply, Unfold.period_apply]
    push_cast
    field_simp
  rw [h1, Int.floor_add_intCast]
  push_cast
  simp

theorem measurableSet_boxOf (L : ℝ) (k : ℕ) (S : Set (Fin 2 → ZMod k)) :
    MeasurableSet {x : Plane | boxOf L k x ∈ S} := by
  have h1 : Measurable fun (x : Plane) (i : Fin 2) => ⌊x i * k / L⌋ :=
    measurable_pi_iff.2 fun i => Int.measurable_floor.comp (by fun_prop)
  exact h1 ((Set.to_countable {N : Fin 2 → ℤ | (fun i => ((N i : ℤ) : ZMod k)) ∈ S}).measurableSet)

/-- The box of the coarse grid that contains a box of the fine grid. -/
def coarse (k M : ℕ) (z : ZMod (k * M)) : ZMod k := ((z.val / M : ℕ) : ZMod k)

theorem floor_mul_ediv {M : ℕ} (hM : 0 < M) (a : ℝ) : ⌊a * M⌋ / (M : ℤ) = ⌊a⌋ := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine le_antisymm (Int.lt_add_one_iff.1 ?_) ?_
  · rw [Int.ediv_lt_iff_lt_mul hM', Int.floor_lt]
    push_cast
    exact mul_lt_mul_of_pos_right (Int.lt_floor_add_one a) hMr
  · rw [Int.le_ediv_iff_mul_le hM', Int.le_floor]
    push_cast
    exact mul_le_mul_of_nonneg_right (Int.floor_le a) hMr.le

theorem coarse_boxOf (L : ℝ) {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (x : Plane) (i : Fin 2) :
    coarse k M (boxOf L (k * M) x i) = boxOf L k x i := by
  have : NeZero (k * M) := ⟨(Nat.mul_pos hk hM).ne'⟩
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold coarse boxOf
  set N := ⌊x i * ((k * M : ℕ) : ℝ) / L⌋ with hN
  have h1 : N / (M : ℤ) = ⌊x i * k / L⌋ := by
    rw [← floor_mul_ediv hM, hN]
    congr 2
    push_cast
    ring
  have h2 : (((N : ZMod (k * M)).val / M : ℕ) : ℤ) = N % ((k * M : ℕ) : ℤ) / M := by
    rw [Int.natCast_ediv, ZMod.val_intCast]
  have h3 : N / (M : ℤ) = N % ((k * M : ℕ) : ℤ) / M + k * (N / ((k * M : ℕ) : ℤ)) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv N ((k * M : ℕ) : ℤ)]
    rw [show ((k * M : ℕ) : ℤ) * (N / ((k * M : ℕ) : ℤ)) = M * (k * (N / ((k * M : ℕ) : ℤ))) by
      push_cast; ring, Int.add_mul_ediv_left _ _ hM']
  rw [← h1, h3, ← Int.cast_natCast, h2]
  push_cast
  simp

/-- The fine boxes in a set of coarse boxes. -/
def fineBoxes (k M : ℕ) [NeZero (k * M)] (Ω : Finset (Fin 2 → ZMod k)) :
    Finset (Fin 2 → ZMod (k * M)) :=
  Finset.univ.filter fun c => (fun i => coarse k M (c i)) ∈ Ω

theorem card_fineBoxes_le {k M : ℕ} (hM : 0 < M) [NeZero (k * M)]
    (Ω : Finset (Fin 2 → ZMod k)) : (fineBoxes k M Ω).card ≤ Ω.card * M ^ 2 := by
  classical
  let f : (Fin 2 → ZMod (k * M)) → (Fin 2 → ZMod k) × (Fin 2 → Fin M) := fun c =>
    (fun i => coarse k M (c i), fun i => ⟨(c i).val % M, Nat.mod_lt _ hM⟩)
  have h1 : (fineBoxes k M Ω).card ≤ (Ω ×ˢ (Finset.univ : Finset (Fin 2 → Fin M))).card := by
    refine Finset.card_le_card_of_injOn f (fun c hc => ?_) fun c _ c' _ hcc => ?_
    · have := (Finset.mem_filter.1 hc).2
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨this, Finset.mem_univ _⟩)
    · funext i
      have h2 : coarse k M (c i) = coarse k M (c' i) := congrFun (congrArg Prod.fst hcc) i
      have h3 : (c i).val % M = (c' i).val % M :=
        congrArg Fin.val (congrFun (congrArg Prod.snd hcc) i)
      have h4 : ∀ z : ZMod (k * M), z.val / M < k := fun z =>
        Nat.div_lt_of_lt_mul ((ZMod.val_lt z).trans_eq (mul_comm k M))
      have h5 : (c i).val / M = (c' i).val / M := by
        have h6 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2
        rwa [Nat.mod_eq_of_lt (h4 _), Nat.mod_eq_of_lt (h4 _)] at h6
      refine ZMod.val_injective _ ?_
      rw [← Nat.div_add_mod (c i).val M, h5, h3, Nat.div_add_mod]
  rw [Finset.card_product] at h1
  simpa using h1

theorem volume_box_le {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) (c : Fin 2 → ZMod k) :
    (volume.restrict (cell L)) {x : Plane | boxOf L k x = c} ≤ ENNReal.ofReal ((L / k) ^ 2) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : 0 < L / k := by positivity
  have hm : MeasurableSet {x : Plane | boxOf L k x = c} := measurableSet_boxOf L k {c}
  rw [Measure.restrict_apply hm]
  let a : Plane := WithLp.toLp 2 fun i => L / k * ((c i).val : ℝ)
  have hsub : {x : Plane | boxOf L k x = c} ∩ cell L ⊆ (fun x => x - a) ⁻¹' cell (L / k) := by
    rintro x ⟨hx, hxc⟩ i
    have h1 := hxc i
    have h2 : ((⌊x i * k / L⌋ : ℤ) : ZMod k) = c i := congrFun hx i
    have h3 : 0 ≤ ⌊x i * k / L⌋ := Int.floor_nonneg.2 (by have := h1.1; positivity)
    have h4 : ⌊x i * k / L⌋ < k := by
      rw [Int.floor_lt, div_lt_iff₀ hL]
      push_cast
      nlinarith [h1.2]
    have h5 : ((c i).val : ℤ) = ⌊x i * k / L⌋ := by
      rw [← h2, ZMod.val_intCast, Int.emod_eq_of_lt h3 h4]
    have h6 : ((c i).val : ℝ) = (⌊x i * k / L⌋ : ℝ) := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h5
    have h7 := Int.floor_le (x i * k / L)
    have h8 := Int.lt_floor_add_one (x i * k / L)
    rw [← h6] at h7 h8
    have h9 : x i = L / k * (x i * k / L) := by field_simp
    change x i - L / k * ((c i).val : ℝ) ∈ Ico 0 (L / k)
    constructor
    · rw [h9]
      nlinarith [mul_le_mul_of_nonneg_left h7 hl.le]
    · nlinarith [mul_lt_mul_of_pos_left h8 hl]
  refine (measure_mono hsub).trans ?_
  have h10 := (measurePreserving_sub_right (volume : Measure Plane) a).measure_preimage
    (measurableSet_cell (L / k)).nullMeasurableSet
  rw [h10, volume_cell hl]

/-! ### Distances of boxes -/

theorem abs_valMinAbs_le {n : ℕ} (hn : 0 < n) (N : ℤ) : |((N : ZMod n)).valMinAbs| ≤ |N| := by
  have : NeZero n := ⟨hn.ne'⟩
  set a := (N : ZMod n).valMinAbs with ha
  have h1 := ZMod.valMinAbs_mem_Ioc (N : ZMod n)
  rw [← ha] at h1
  have h2 : ((a : ℤ) : ZMod n) = (N : ZMod n) := ZMod.coe_valMinAbs _
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2
  have hN : N = a + n * q := by linarith
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨h3, h4⟩ := h1
  rcases lt_trichotomy q 0 with h | h | h
  · have : (n : ℤ) * q ≤ -n := by nlinarith
    rw [abs_of_nonpos (by linarith : N ≤ 0)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [hN, h]; simp
  · have : (n : ℤ) ≤ n * q := by nlinarith
    rw [abs_of_nonneg (by linarith : 0 ≤ N)]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A distance of two boxes, at least one. -/
def boxDist {k : ℕ} (c c' : Fin 2 → ZMod k) : ℝ := ∏ i, (1 + |((c' i - c i).valMinAbs : ℝ)|)

theorem one_le_boxDist {k : ℕ} (c c' : Fin 2 → ZMod k) : 1 ≤ boxDist c c' :=
  Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (abs_nonneg _)

theorem boxDist_comm {k : ℕ} (c c' : Fin 2 → ZMod k) : boxDist c c' = boxDist c' c := by
  unfold boxDist
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := ZMod.natAbs_valMinAbs_neg (c' i - c i)
  rw [neg_sub] at h1
  have h2 : |((c i - c' i).valMinAbs : ℝ)| = |((c' i - c i).valMinAbs : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h1]
  rw [h2]

/-- The weights `(1 + |n|)⁻²`. -/
def lineW (n : ℤ) : ℝ := ((1 + |(n : ℝ)|) ^ 2)⁻¹

theorem lineW_pos (n : ℤ) : 0 < lineW n := by unfold lineW; positivity

theorem summable_lineW : Summable lineW := by
  have h1 : Summable fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    refine this.congr fun n => ?_
    push_cast
    rfl
  refine Summable.of_nat_of_neg ?_ ?_ <;>
  · refine h1.congr fun n => ?_
    unfold lineW
    simp [add_comm]

/-- The sum of the weights. -/
def lineSum : ℝ := ∑' n, lineW n

theorem lineSum_pos : 0 < lineSum := summable_lineW.tsum_pos (fun n => (lineW_pos n).le) 0 (lineW_pos 0)

theorem sum_inv_boxDist_le {k : ℕ} [NeZero k] (c : Fin 2 → ZMod k) :
    ∑ c', (boxDist c c' ^ 2)⁻¹ ≤ lineSum ^ 2 := by
  classical
  have h1 : ∀ c' : Fin 2 → ZMod k, (boxDist c c' ^ 2)⁻¹ = ∏ i, lineW (c' i - c i).valMinAbs := by
    intro c'
    unfold boxDist lineW
    rw [← Finset.prod_pow, Finset.prod_inv_distrib]
  have h2 : ∀ a : ZMod k, ∑ z, lineW (z - a).valMinAbs ≤ lineSum := by
    intro a
    have h3 : ∑ z, lineW (z - a).valMinAbs = ∑ z : ZMod k, lineW z.valMinAbs :=
      Equiv.sum_comp (Equiv.subRight a) fun z : ZMod k => lineW z.valMinAbs
    rw [h3]
    calc ∑ z : ZMod k, lineW z.valMinAbs
        = ∑ n ∈ Finset.univ.image (fun z : ZMod k => z.valMinAbs), lineW n :=
          (Finset.sum_image fun z _ z' _ h => ZMod.injective_valMinAbs h).symm
      _ ≤ _ := summable_lineW.sum_le_tsum _ fun n _ => (lineW_pos n).le
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    fun i z => lineW (z - c i).valMinAbs]
  calc ∏ i, ∑ z, lineW (z - c i).valMinAbs ≤ ∏ _i : Fin 2, lineSum :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun z _ => (lineW_pos _).le)
          fun i _ => h2 (c i)
    _ = _ := by simp

/-! ### The heat kernel between boxes -/

theorem exists_gauss_le {β : ℝ} (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧ ∀ d y : ℝ, 0 ≤ d → d - 1 ≤ y →
    Real.exp (-(β * y ^ 2)) ≤ C * ((1 + d) ^ 9)⁻¹ := by
  refine ⟨Real.exp (1 / (4 * β) + 2) * (Nat.factorial 9 : ℕ), by positivity, fun d y hd hy => ?_⟩
  have h1 : y - 1 / (4 * β) ≤ β * y ^ 2 := by
    have h2 : β * y ^ 2 - (y - 1 / (4 * β)) = β * (y - 1 / (2 * β)) ^ 2 := by field_simp; ring
    have h3 : 0 ≤ β * (y - 1 / (2 * β)) ^ 2 := by positivity
    linarith
  have h4 : (1 + d) ^ 9 / (Nat.factorial 9 : ℕ) ≤ Real.exp (1 + d) :=
    Real.pow_div_factorial_le_exp _ (by linarith) 9
  have h5 : Real.exp (-(1 + d)) ≤ (Nat.factorial 9 : ℕ) * ((1 + d) ^ 9)⁻¹ := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), mul_inv, inv_inv]
    calc _ = (1 + d) ^ 9 / (Nat.factorial 9 : ℕ) := by ring
      _ ≤ _ := h4
  calc Real.exp (-(β * y ^ 2)) ≤ Real.exp (1 / (4 * β) + 2 + -(1 + d)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / (4 * β) + 2) * Real.exp (-(1 + d)) := Real.exp_add _ _
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- **The heat kernel between boxes** of side of the order of the square root of the time. -/
theorem exists_pheat_box_le {c₁ : ℝ} (hc₁ : 1 ≤ c₁) : ∃ C : ℝ, 0 < C ∧
    ∀ (L τ t : ℝ) (k : ℕ) (x x' : Plane), 0 < L → 0 < k → 0 < τ → τ / 4 ≤ (L / k) ^ 2 → τ ≤ t →
      t ≤ 5 * c₁ * τ → pheat L t (x' - x) ≤
        ENNReal.ofReal (C / τ * (boxDist (boxOf L k x) (boxOf L k x') ^ 7)⁻¹) := by
  obtain ⟨C, hC, hgauss⟩ := exists_gauss_le (β := 1 / (80 * c₁)) (by positivity)
  refine ⟨C ^ 2 * lineSum ^ 2, by have := lineSum_pos; positivity, ?_⟩
  intro L τ t k x x' hL hk hτ hl ht1 ht2
  have : NeZero k := ⟨hk.ne'⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ht : 0 < t := hτ.trans_le ht1
  have hlp : 0 < L / k := by positivity
  set δ : Fin 2 → ℝ := fun i => |((boxOf L k x' i - boxOf L k x i).valMinAbs : ℝ)| with hδ
  set N₀ : Fin 2 → ℤ := fun i => ⌊x' i * k / L⌋ - ⌊x i * k / L⌋ with hN₀
  -- one coordinate
  have hone : ∀ (i : Fin 2) (a : ℤ), Real.exp (-((x' i - x i + L * a) ^ 2 / (4 * t))) ≤
      C * ((1 + δ i) ^ 7)⁻¹ * lineW (N₀ i + k * a) := by
    intro i a
    set N := N₀ i + k * a with hN
    set y := |(x' i - x i + L * a) * k / L| with hy
    have h1 : (1 / (80 * c₁)) * y ^ 2 ≤ (x' i - x i + L * a) ^ 2 / (4 * t) := by
      have h2 : (x' i - x i + L * a) ^ 2 = (L / k) ^ 2 * y ^ 2 := by
        rw [hy, sq_abs]; field_simp
      rw [h2, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 80 * c₁)]
    have h3 : |(N : ℝ)| - 1 ≤ y := by
      have h4 : (x' i - x i + L * a) * k / L = x' i * k / L - x i * k / L + k * a := by field_simp
      have h5 := Int.floor_le (x' i * k / L)
      have h6 := Int.lt_floor_add_one (x' i * k / L)
      have h7 := Int.floor_le (x i * k / L)
      have h8 := Int.lt_floor_add_one (x i * k / L)
      have h9 : |(N : ℝ) - (x' i - x i + L * a) * k / L| ≤ 1 := by
        rw [h4, hN, hN₀]
        push_cast
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have h10 := abs_sub_abs_le_abs_sub (N : ℝ) ((x' i - x i + L * a) * k / L)
      linarith
    have h11 : δ i ≤ |(N : ℝ)| := by
      have h12 : boxOf L k x' i - boxOf L k x i = ((N : ℤ) : ZMod k) := by
        rw [hN, hN₀]; unfold boxOf; push_cast; simp
      rw [hδ]
      simp only
      rw [h12, ← Int.cast_abs, ← Int.cast_abs]
      exact_mod_cast abs_valMinAbs_le hk N
    have hδ0 : 0 ≤ δ i := abs_nonneg _
    calc Real.exp (-((x' i - x i + L * a) ^ 2 / (4 * t))) ≤ Real.exp (-(1 / (80 * c₁) * y ^ 2)) :=
          Real.exp_le_exp.2 (neg_le_neg h1)
      _ ≤ C * ((1 + |(N : ℝ)|) ^ 9)⁻¹ := hgauss _ _ (abs_nonneg _) h3
      _ = C * ((1 + |(N : ℝ)|) ^ 7)⁻¹ * ((1 + |(N : ℝ)|) ^ 2)⁻¹ := by
          rw [mul_assoc, ← mul_inv, ← pow_add]
      _ ≤ C * ((1 + δ i) ^ 7)⁻¹ * lineW N := by unfold lineW; gcongr
  -- all lifts
  have hterm : ∀ u : Fin 2 → ℤ, ENNReal.ofReal (heat t (x' - x + period L u)) ≤
      ENNReal.ofReal (τ⁻¹ * C ^ 2 * (boxDist (boxOf L k x) (boxOf L k x') ^ 7)⁻¹) *
        ∏ i, ENNReal.ofReal (lineW (N₀ i + k * u i)) := by
    intro u
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (lineW_pos _).le, ← ENNReal.ofReal_mul (by
      have := one_le_boxDist (boxOf L k x) (boxOf L k x'); positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-‖x' - x + period L u‖ ^ 2 / (4 * t)) =
        ∏ i, Real.exp (-((x' i - x i + L * u i) ^ 2 / (4 * t))) := by
      rw [← Real.exp_sum, Fin.sum_univ_two, Unfold.norm_sq_plane]
      congr 1
      simp only [PiLp.add_apply, PiLp.sub_apply, Unfold.period_apply]
      ring
    unfold heat
    rw [h1]
    calc (4 * Real.pi * t)⁻¹ * ∏ i, Real.exp (-((x' i - x i + L * u i) ^ 2 / (4 * t)))
        ≤ τ⁻¹ * ∏ i, (C * ((1 + δ i) ^ 7)⁻¹ * lineW (N₀ i + k * u i)) := by
          refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
            fun i _ => hone i (u i)) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
            (by positivity)
          refine inv_anti₀ hτ ?_
          nlinarith [Real.pi_gt_three]
      _ = _ := by
          unfold boxDist
          simp only [Fin.prod_univ_two, hδ]
          rw [mul_pow, mul_inv]
          ring
  have hinj : ∀ i, Function.Injective fun a : ℤ => N₀ i + k * a := by
    intro i a a' h
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    exact mul_left_cancel₀ hk0 (add_left_cancel h)
  have hS : ∑' n : ℤ, ENNReal.ofReal (lineW n) = ENNReal.ofReal lineSum :=
    (ENNReal.ofReal_tsum_of_nonneg (fun n => (lineW_pos n).le) summable_lineW).symm
  unfold pheat
  calc ∑' u : Fin 2 → ℤ, ENNReal.ofReal (heat t (x' - x + period L u))
      ≤ ∑' u : Fin 2 → ℤ, ENNReal.ofReal (τ⁻¹ * C ^ 2 *
          (boxDist (boxOf L k x) (boxOf L k x') ^ 7)⁻¹) *
            ∏ i, ENNReal.ofReal (lineW (N₀ i + k * u i)) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (τ⁻¹ * C ^ 2 * (boxDist (boxOf L k x) (boxOf L k x') ^ 7)⁻¹) *
          ∏ i, ∑' a : ℤ, ENNReal.ofReal (lineW (N₀ i + k * a)) := by
        rw [ENNReal.tsum_mul_left, Unfold.prod_tsum fun (i : Fin 2) (a : ℤ) =>
          ENNReal.ofReal (lineW (N₀ i + k * a))]
    _ ≤ ENNReal.ofReal (τ⁻¹ * C ^ 2 * (boxDist (boxOf L k x) (boxOf L k x') ^ 7)⁻¹) *
          ∏ _i : Fin 2, ENNReal.ofReal lineSum := by
        gcongr with i
        rw [← hS]
        exact ENNReal.tsum_comp_le_tsum_of_injective (hinj i) fun n => ENNReal.ofReal (lineW n)
    _ = _ := by
        have h1 := one_le_boxDist (boxOf L k x) (boxOf L k x')
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => lineSum_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

end BoseGas2D.Gas.RareArms
