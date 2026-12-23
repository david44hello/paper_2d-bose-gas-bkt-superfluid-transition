-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.VariationalDefs
public import BoseGas2D.Gas.GalerkinDuhamel

/-!
# The kernel on the torus

The plane is tiled by the translates of the cell. The sum of the kernel over the lattice is bounded,
symmetric and periodic, and the kernel at the time `2τ` is the square of the kernel at the time `τ`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoseGas2D.Gas.Galerkin

open BoseGas2D.Gas.Trotter

/-! ### The lattice -/

section Lattice

variable {ι : Type*} {L : ℝ}

/-- The lattice vector of all particles. -/
def lift (L : ℝ) (u : ι → Fin 2 → ℤ) : ι → Plane := fun i => period L (u i)

theorem lift_apply (L : ℝ) (u : ι → Fin 2 → ℤ) (i : ι) (k : Fin 2) :
    lift L u i k = L * (u i k : ℝ) := rfl

theorem lift_add (L : ℝ) (u v : ι → Fin 2 → ℤ) : lift L (u + v) = lift L u + lift L v := by
  funext i
  ext k
  simp [lift_apply, mul_add]

theorem lift_neg (L : ℝ) (u : ι → Fin 2 → ℤ) : lift L (-u) = -lift L u := by
  funext i
  ext k
  simp [lift_apply]

theorem periodic_add_lift {f : (ι → Plane) → ℝ} (hf : IsPeriodic L f) (X : ι → Plane)
    (u : ι → Fin 2 → ℤ) : f (X + lift L u) = f X := hf X u

variable [Fintype ι]

theorem measurableSet_cell (L : ℝ) : MeasurableSet (cell L) := by
  have : cell L = ⋂ i, (fun x : Plane => x i) ⁻¹' Ico 0 L := by
    ext x
    simp [cell]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

omit [Fintype ι] in
theorem cells_eq_pi (L : ℝ) : cells ι L = univ.pi fun _ => cell L := by
  ext X
  simp [cells]

theorem measurableSet_cells (L : ℝ) : MeasurableSet (cells ι L) := by
  rw [cells_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_cell L

theorem volume_cell (L : ℝ) : volume (cell L) = ENNReal.ofReal L ^ 2 := by
  have h : cell L = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (univ.pi fun _ => Ico 0 L) := by
    ext x
    simp [cell]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

theorem volume_cells (L : ℝ) :
    volume (cells ι L) = (ENNReal.ofReal L ^ 2) ^ Fintype.card ι := by
  rw [cells_eq_pi, volume_pi_pi]
  simp [volume_cell]

theorem volume_cells_ne_top (L : ℝ) : volume (cells ι L) ≠ ⊤ := by
  rw [volume_cells]
  exact ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

instance isFiniteMeasure_cells (L : ℝ) : IsFiniteMeasure (volume.restrict (cells ι L)) :=
  ⟨by simpa using (volume_cells_ne_top (ι := ι) L).lt_top⟩

theorem volume_real_cells (hL : 0 < L) :
    (volume : Measure (ι → Plane)).real (cells ι L) = (L ^ 2) ^ Fintype.card ι := by
  rw [measureReal_def, volume_cells, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hL.le]

/-- The translate of the cell by a lattice vector. -/
def tile (L : ℝ) (u : ι → Fin 2 → ℤ) : Set (ι → Plane) := {X | X - lift L u ∈ cells ι L}

omit [Fintype ι] in
theorem mem_tile_iff (hL : 0 < L) (u : ι → Fin 2 → ℤ) (X : ι → Plane) :
    X ∈ tile L u ↔ ∀ i k, ⌊X i k / L⌋ = u i k := by
  have h : ∀ i k, (X i k - L * u i k ∈ Ico 0 L ↔ ⌊X i k / L⌋ = u i k) := by
    intro i k
    rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  simp only [← h]
  rfl

omit [Fintype ι] in
theorem iUnion_tile (hL : 0 < L) : ⋃ u : ι → Fin 2 → ℤ, tile L u = univ := by
  refine eq_univ_of_forall fun X => mem_iUnion.2 ⟨fun i k => ⌊X i k / L⌋, ?_⟩
  exact (mem_tile_iff hL _ X).2 fun _ _ => rfl

omit [Fintype ι] in
theorem disjoint_tile (hL : 0 < L) : Pairwise (Function.onFun Disjoint
    fun u : ι → Fin 2 → ℤ => tile L u) := by
  intro u v huv
  refine Set.disjoint_left.2 fun X h1 h2 => huv ?_
  funext i k
  rw [← (mem_tile_iff hL u X).1 h1 i k, (mem_tile_iff hL v X).1 h2 i k]

theorem measurableSet_tile (L : ℝ) (u : ι → Fin 2 → ℤ) : MeasurableSet (tile L u) :=
  (measurableSet_cells L).preimage (measurable_id.sub_const _)

theorem integral_tile (u : ι → Fin 2 → ℤ) (h : (ι → Plane) → ℝ) :
    ∫ X in tile L u, h X = ∫ X in cells ι L, h (X + lift L u) := by
  have hm := (measurePreserving_add_right (volume : Measure (ι → Plane)) (lift L u))
  have := hm.setIntegral_preimage_emb (measurableEmbedding_addRight _) h (tile L u)
  rw [← this]
  congr 2
  ext X
  simp [tile]

/-- An integral over the plane is a sum of integrals over the cell. -/
theorem hasSum_cells (hL : 0 < L) {h : (ι → Plane) → ℝ} (hi : Integrable h) :
    HasSum (fun u : ι → Fin 2 → ℤ => ∫ X in cells ι L, h (X + lift L u)) (∫ X, h X) := by
  have := hasSum_integral_iUnion (f := h) (μ := volume) (measurableSet_tile (ι := ι) L)
    (disjoint_tile hL) hi.integrableOn
  rw [iUnion_tile hL, setIntegral_univ] at this
  simpa only [integral_tile] using this

theorem norm_sq_le_of_mem_cell {x : Plane} (hx : x ∈ cell L) : ‖x‖ ^ 2 ≤ 2 * L ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 := hx 0
  have h1 := hx 1
  nlinarith [h0.1, h0.2, h1.1, h1.2]

end Lattice

/-! ### Sums of the free kernel over the lattice -/

variable {ι : Type*} [Fintype ι] {L : ℝ}

theorem heat_le_shift {s : ℝ} (hs : 0 < s) {R : ℝ} (z v : Plane) (hv : ‖v‖ ^ 2 ≤ R) :
    heat s z ≤ 2 * Real.exp (R / (4 * s)) * heat (2 * s) (z + v) := by
  have hpi := Real.pi_pos
  have h1 : ‖z + v‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * R := by
    have h := norm_add_le z v
    nlinarith [norm_nonneg (z + v), sq_nonneg (‖z‖ - ‖v‖), norm_nonneg z, norm_nonneg v]
  have h2 : Real.exp (-‖z‖ ^ 2 / (4 * s)) ≤
      Real.exp (R / (4 * s)) * Real.exp (-‖z + v‖ ^ 2 / (4 * (2 * s))) := by
    rw [← Real.exp_add, Real.exp_le_exp, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < s ^ 3 := by positivity
    have h3 : 0 ≤ s ^ 2 * (2 * ‖z‖ ^ 2 + 2 * R - ‖z + v‖ ^ 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  unfold heat
  calc _ ≤ (4 * Real.pi * s)⁻¹ *
        (Real.exp (R / (4 * s)) * Real.exp (-‖z + v‖ ^ 2 / (4 * (2 * s)))) := by gcongr
    _ = _ := by field_simp

theorem freeKernel_le_shift {s : ℝ} (hs : 0 < s) (X Y V : ι → Plane) (hV : V ∈ cells ι L) :
    freeKernel s X Y ≤ (2 * Real.exp (2 * L ^ 2 / (4 * s))) ^ Fintype.card ι *
      freeKernel (2 * s) X (V + Y) := by
  unfold freeKernel
  calc _ ≤ ∏ i, 2 * Real.exp (2 * L ^ 2 / (4 * s)) * heat (2 * s) ((V + Y) i - X i) := by
        gcongr with i
        · exact fun i _ => (heat_pos hs _).le
        have h := heat_le_shift hs (Y i - X i) (V i) (norm_sq_le_of_mem_cell (hV i))
        have he : (V + Y) i - X i = Y i - X i + V i := by
          rw [Pi.add_apply]
          abel
        rwa [he]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- The sums of the free kernel over the lattice are bounded. -/
theorem exists_lattice_sum_le (ι : Type*) [Fintype ι] (hL : 0 < L) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X Y : ι → Plane,
      (Summable fun u : ι → Fin 2 → ℤ => freeKernel s X (Y + lift L u)) ∧
        ∑' u : ι → Fin 2 → ℤ, freeKernel s X (Y + lift L u) ≤ c := by
  set a : ℝ := (2 * Real.exp (2 * L ^ 2 / (4 * s))) ^ Fintype.card ι
  have ha : 0 < a := by positivity
  set v : ℝ := (L ^ 2) ^ Fintype.card ι
  have hv : 0 < v := by positivity
  have h2s : 0 < 2 * s := by positivity
  refine ⟨v⁻¹ * a, by positivity, fun X Y => ?_⟩
  have hi : Integrable fun Q => freeKernel (2 * s) X (Q + Y) :=
    (integrable_freeKernel h2s X).comp_add_right Y
  have hsum := (hasSum_cells hL hi).mul_left (v⁻¹ * a)
  rw [integral_add_right_eq_self (fun Q => freeKernel (2 * s) X Q) Y, integral_freeKernel h2s,
    mul_one] at hsum
  have hle : ∀ u : ι → Fin 2 → ℤ, freeKernel s X (Y + lift L u) ≤
      v⁻¹ * a * ∫ V in cells ι L, freeKernel (2 * s) X (V + lift L u + Y) := by
    intro u
    have h1 : ∫ _V in cells ι L, freeKernel s X (Y + lift L u) ≤
        ∫ V in cells ι L, a * freeKernel (2 * s) X (V + lift L u + Y) := by
      refine setIntegral_mono_on (integrableOn_const (volume_cells_ne_top L)) ?_ (measurableSet_cells L) fun V hV => ?_
      · exact ((hi.comp_add_right (lift L u)).const_mul a).integrableOn
      · have := freeKernel_le_shift hs X (Y + lift L u) V hV
        rwa [show V + (Y + lift L u) = V + lift L u + Y by abel] at this
    rw [setIntegral_const, volume_real_cells hL, integral_const_mul, smul_eq_mul] at h1
    calc _ = v⁻¹ * (v * freeKernel s X (Y + lift L u)) := by field_simp
      _ ≤ v⁻¹ * (a * ∫ V in cells ι L, freeKernel (2 * s) X (V + lift L u + Y)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hs1 : Summable fun u : ι → Fin 2 → ℤ => freeKernel s X (Y + lift L u) :=
    hsum.summable.of_nonneg_of_le (fun u => (freeKernel_pos hs _ _).le) hle
  exact ⟨hs1, (hs1.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq⟩

theorem integrable_lattice_sum (hL : 0 < L) {s : ℝ} (hs : 0 < s) (X : ι → Plane) :
    Integrable (fun Y => ∑' u : ι → Fin 2 → ℤ, freeKernel s X (Y + lift L u))
      (volume.restrict (cells ι L)) := by
  obtain ⟨c, _, hc⟩ := exists_lattice_sum_le ι hL hs
  have hX : Measurable fun Q => freeKernel s X Q := (Dominated.free hs).measurable_right X
  have hm : ∀ u : ι → Fin 2 → ℤ, Measurable fun Y => freeKernel s X (Y + lift L u) := fun u =>
    hX.comp (measurable_id.add_const (lift L u))
  have hM : Measurable fun Y => ∑' u : ι → Fin 2 → ℤ, freeKernel s X (Y + lift L u) := by
    refine measurable_of_tendsto_metrizable' atTop
      (f := fun (S : Finset (ι → Fin 2 → ℤ)) (Y : ι → Plane) =>
        ∑ u ∈ S, freeKernel s X (Y + lift L u)) (fun S => ?_) ?_
    · exact Finset.measurable_sum _ fun u _ => hm u
    · exact tendsto_pi_nhds.2 fun Y => (hc X Y).1.hasSum
  refine Integrable.of_bound (C := c) hM.aestronglyMeasurable (ae_of_all _ fun Y => ?_)
  have h0 : 0 ≤ ∑' u : ι → Fin 2 → ℤ, freeKernel s X (Y + lift L u) :=
    tsum_nonneg fun u => (freeKernel_pos hs X (Y + lift L u)).le
  rw [Real.norm_of_nonneg h0]
  exact (hc X Y).2

/-! ### The kernel on the torus -/

/-- The kernel on the torus. -/
def torusKernel (U : (ι → Plane) → ℝ) (L t : ℝ) (X Y : ι → Plane) : ℝ :=
  ∑' u : ι → Fin 2 → ℤ, boundedKernel U t X (Y + lift L u)

variable {U : (ι → Plane) → ℝ} {B : ℝ}

theorem summable_torusKernel (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ}
    (ht : 0 < t) (X Y : ι → Plane) :
    Summable fun u : ι → Fin 2 → ℤ => boundedKernel U t X (Y + lift L u) := by
  obtain ⟨c, _, hc⟩ := exists_lattice_sum_le ι hL ht
  refine Summable.of_norm_bounded ((hc X Y).1.mul_left (Real.exp (2 * B * t))) fun u => ?_
  rw [Real.norm_eq_abs]
  exact abs_boundedKernel_le hU hB ht _ _

theorem exists_torusKernel_le (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ}
    (ht : 0 < t) : ∃ c : ℝ, 0 ≤ c ∧ ∀ X Y : ι → Plane, |torusKernel U L t X Y| ≤ c := by
  obtain ⟨c, hc0, hc⟩ := exists_lattice_sum_le ι hL ht
  refine ⟨Real.exp (2 * B * t) * c, by positivity, fun X Y => ?_⟩
  have h := tsum_of_norm_bounded (f := fun u : ι → Fin 2 → ℤ => boundedKernel U t X (Y + lift L u))
    ((hc X Y).1.mul_left (Real.exp (2 * B * t))).hasSum
    fun u => abs_boundedKernel_le hU hB ht _ _
  rw [tsum_mul_left] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hc X Y).2 (Real.exp_pos _).le)

theorem measurable_torusKernel (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ}
    (ht : 0 < t) : Measurable (Function.uncurry (torusKernel U L t)) := by
  refine measurable_of_tendsto_metrizable' atTop
    (f := fun (s : Finset (ι → Fin 2 → ℤ)) (p : (ι → Plane) × (ι → Plane)) =>
      ∑ u ∈ s, boundedKernel U t p.1 (p.2 + lift L u)) (fun s => ?_) ?_
  · refine Finset.measurable_sum _ fun u _ => ?_
    exact (measurable_boundedKernel hU hB ht).comp (by fun_prop :
      Measurable fun p : (ι → Plane) × (ι → Plane) => (p.1, p.2 + lift L u))
  · exact tendsto_pi_nhds.2 fun p => (summable_torusKernel hL hU hB ht p.1 p.2).hasSum

theorem torusKernel_comm (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U) {t : ℝ}
    (ht : 0 < t) (X Y : ι → Plane) : torusKernel U L t X Y = torusKernel U L t Y X := by
  unfold torusKernel
  rw [← (Equiv.neg (ι → Fin 2 → ℤ)).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Equiv.neg_apply, lift_neg, boundedKernel_comm hU hB ht Y,
    ← boundedKernel_add (V := lift L u) (fun X => periodic_add_lift hUp X u)]
  congr 1
  abel

theorem torusKernel_periodic (U : (ι → Plane) → ℝ) (L t : ℝ) (X : ι → Plane) :
    IsPeriodic L (torusKernel U L t X) := by
  intro Y v
  change torusKernel U L t X (Y + lift L v) = _
  unfold torusKernel
  rw [← (Equiv.addLeft v).tsum_eq fun u => boundedKernel U t X (Y + lift L u)]
  refine tsum_congr fun u => ?_
  rw [Equiv.coe_addLeft, lift_add, add_assoc]

theorem torusKernel_perm {π : Equiv.Perm ι} (hUπ : ∀ X, U (X ∘ π) = U X) (L t : ℝ)
    (X Y : ι → Plane) : torusKernel U L t (X ∘ π) (Y ∘ π) = torusKernel U L t X Y := by
  unfold torusKernel
  rw [← (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2 → ℤ))).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← boundedKernel_perm hUπ t X (Y + lift L u)]
  rfl

/-- The action on periodic functions through the kernel on the torus. -/
theorem evolve_eq_setIntegral (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {t : ℝ}
    (ht : 0 < t) {g : (ι → Plane) → ℝ} {b : ℝ} (hg : Measurable g) (hb : ∀ X, |g X| ≤ b)
    (hgp : IsPeriodic L g) (X : ι → Plane) :
    evolve U t g X = ∫ Y in cells ι L, torusKernel U L t X Y * g Y := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb X)
  obtain ⟨c, hc0, hc⟩ := exists_lattice_sum_le ι hL ht
  have hK := dominated_boundedKernel hU hB ht
  have h1 := hasSum_cells hL (integrable_mul_right hK ht hg hb X)
  simp_rw [periodic_add_lift hgp] at h1
  refine h1.unique ?_
  refine hasSum_integral_of_dominated_convergence
    (fun u Y => Real.exp (2 * B * t) * b * freeKernel t X (Y + lift L u)) (fun u => ?_)
    (fun u => ae_of_all _ fun Y => ?_) (ae_of_all _ fun Y => (hc X Y).1.mul_left _) ?_
    (ae_of_all _ fun Y => ((summable_torusKernel hL hU hB ht X Y).hasSum.mul_right _))
  · exact (((hK.measurable_right X).comp (measurable_id.add_const _)).mul hg).aestronglyMeasurable
  · have := abs_mul_le_right hK ht hb X (Y + lift L u)
    rwa [periodic_add_lift hgp] at this
  · simp_rw [tsum_mul_left]
    exact (integrable_lattice_sum hL ht X).const_mul _

/-- The operators are symmetric on the periodic functions. -/
theorem integral_mul_evolve (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) {t : ℝ} (ht : 0 < t) {f g : (ι → Plane) → ℝ} {a b : ℝ}
    (hf : Measurable f) (ha : ∀ X, |f X| ≤ a) (hfp : IsPeriodic L f) (hg : Measurable g)
    (hb : ∀ X, |g X| ≤ b) (hgp : IsPeriodic L g) :
    ∫ X in cells ι L, f X * evolve U t g X = ∫ X in cells ι L, evolve U t f X * g X := by
  obtain ⟨c, hc0, hc⟩ := exists_torusKernel_le (ι := ι) hL hU hB ht
  simp_rw [evolve_eq_setIntegral hL hU hB ht hg hb hgp, evolve_eq_setIntegral hL hU hB ht hf ha hfp]
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap]
  · congr 1 with X
    congr 1 with Y
    rw [torusKernel_comm hU hB hUp ht Y X]
    ring
  · have hm : Measurable (Function.uncurry fun X Y : ι → Plane =>
        f X * (torusKernel U L t X Y * g Y)) :=
      (hf.comp measurable_fst).mul ((measurable_torusKernel hL hU hB ht).mul
        (hg.comp measurable_snd))
    refine Integrable.of_bound (C := a * (c * b)) hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha p.1)
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (ha _) (mul_le_mul (hc _ _) (hb _) (abs_nonneg _) hc0) (by positivity) ha0

/-- The kernel on the torus at the time `2τ`. -/
theorem torusKernel_two_mul (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) {τ : ℝ} (hτ : 0 < τ) (X Z : ι → Plane) :
    torusKernel U L (2 * τ) X Z =
      ∫ Q in cells ι L, torusKernel U L τ X Q * torusKernel U L τ Z Q := by
  obtain ⟨c, hc0, hc⟩ := exists_torusKernel_le (ι := ι) hL hU hB hτ
  have hZm : Measurable (torusKernel U L τ Z) :=
    (measurable_torusKernel hL hU hB hτ).comp (measurable_const.prodMk measurable_id)
  rw [← evolve_eq_setIntegral hL hU hB hτ hZm (hc Z) (torusKernel_periodic U L τ Z) X]
  have hK := dominated_boundedKernel hU hB hτ
  obtain ⟨c₂, _, hc₂⟩ := exists_lattice_sum_le ι hL (by positivity : 0 < 2 * τ)
  set M := Real.exp (2 * B * τ) * Real.exp (2 * B * τ)
  have hle : ∀ (u : ι → Fin 2 → ℤ) Q, |boundedKernel U τ X Q * boundedKernel U τ Q (Z + lift L u)| ≤
      M * (freeKernel τ X Q * freeKernel τ Q (Z + lift L u)) := fun u Q =>
    hK.mul_le hK hτ X Q (Z + lift L u)
  have hint : ∀ u : ι → Fin 2 → ℤ, Integrable fun Q =>
      boundedKernel U τ X Q * boundedKernel U τ Q (Z + lift L u) := fun u =>
    hK.integrable hK hτ hτ X (Z + lift L u)
  have hsum : Summable fun u : ι → Fin 2 → ℤ =>
      ∫ Q, ‖boundedKernel U τ X Q * boundedKernel U τ Q (Z + lift L u)‖ := by
    refine ((hc₂ X Z).1.mul_left M).of_nonneg_of_le
      (fun u => integral_nonneg fun _ => norm_nonneg _) fun u => ?_
    refine (integral_mono (hint u).norm ((integrable_freeKernel_mul hτ hτ X _).const_mul M)
      (hle u)).trans_eq ?_
    rw [integral_const_mul, integral_freeKernel_mul hτ hτ, two_mul]
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  simp_rw [integral_boundedKernel_mul hU hB hτ, tsum_mul_left] at h
  rw [torusKernel, h.tsum_eq]
  unfold evolve
  congr 1 with Q
  congr 1
  exact torusKernel_comm hU hB hUp hτ Q Z

end BoseGas2D.Gas.Galerkin
