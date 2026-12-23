-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopBoundsHeat
public import BoseGas2D.Gas.LoopBoundsChain

/-!
# Loops of blocks of Gaussian steps on the torus

A block is a path of `n + 1` points on the torus with the weight of its `n` inner steps. In a loop of
blocks all blocks except one, two, or a half of them are integrated out. The arcs that remain are
periodic heat kernels, and they are bounded by their values at the origin.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.LoopBounds

instance (L : ℝ) (j : ℕ) : SigmaFinite (cellLegs L j) := by
  unfold cellLegs; infer_instance

/-- The density of a displacement on the torus in the time `t`. -/
def hop (L t : ℝ) (x y : Plane) : ℝ≥0∞ := pheat L t (y - x)

@[fun_prop]
theorem measurable_hop {T : Type*} [MeasurableSpace T] (L t : ℝ) {f g : T → Plane}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => hop L t (f a) (g a) := by
  unfold hop
  exact (measurable_pheat L t).comp (hg.sub hf)

theorem hop_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (x y : Plane) : hop L t x y ≤ pheat L t 0 :=
  pheat_le_zero hL ht _

theorem hop_self (L t : ℝ) (x : Plane) : hop L t x x = pheat L t 0 := by simp [hop]

theorem lintegral_hop_mul_hop {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t) (x z : Plane) :
    ∫⁻ y in cell L, hop L s x y * hop L t y z = hop L (s + t) x z :=
  lintegral_pheat_mul_pheat hL hs ht x z

theorem lintegral_hop {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (x : Plane) :
    ∫⁻ y in cell L, hop L t x y = 1 := lintegral_cell_pheat hL ht x

theorem steps_hop {L h t : ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t) (n : ℕ) (x z : Plane) :
    steps (volume.restrict (cell L)) (fun _ => hop L h) n (fun y => hop L t y z) x =
      hop L (n * h + t) x z := by
  induction n generalizing x with
  | zero => simp [steps]
  | succ n ih =>
    simp only [steps, step]
    simp_rw [ih]
    rw [lintegral_hop_mul_hop hL hh (by positivity)]
    congr 1
    push_cast
    ring

/-! ### Blocks -/

/-- The weight of the inner steps of a block. -/
def inner (L h : ℝ) {n : ℕ} (y : Fin (n + 1) → Plane) : ℝ≥0∞ :=
  ∏ i : Fin n, hop L h (y i.castSucc) (y i.succ)

@[fun_prop]
theorem measurable_inner (L h : ℝ) {n : ℕ} : Measurable (inner L h (n := n)) := by
  unfold inner; fun_prop

/-- The weight of a block that is continued in the time `t` to the point `z`. -/
def arc (L h t : ℝ) {n : ℕ} (z : Plane) (y : Fin (n + 1) → Plane) : ℝ≥0∞ :=
  inner L h y * hop L t (y (Fin.last n)) z

@[fun_prop]
theorem measurable_arc {T : Type*} [MeasurableSpace T] (L h t : ℝ) {n : ℕ} {f : T → Plane}
    {g : T → Fin (n + 1) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => arc L h t (f a) (g a) := by
  unfold arc; fun_prop

theorem arc_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (h : ℝ) {n : ℕ} (z : Plane)
    (y : Fin (n + 1) → Plane) : arc L h t z y ≤ inner L h y * pheat L t 0 := by
  unfold arc
  gcongr
  exact hop_le hL ht _ _

theorem blockKernel_eq_arc (L h : ℝ) {n : ℕ} (y y' : Fin (n + 1) → Plane) :
    blockKernel (hop L h) y y' = arc L h h (y' 0) y := by
  unfold blockKernel arc inner
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    unfold blockNext
    rw [dite_eq_left (by simp)]
    rfl
  · unfold blockNext
    rw [dite_eq_right (by simp)]

theorem blockKernel_left (L h : ℝ) {n : ℕ} (y' : Fin (n + 1) → Plane) :
    (fun y => blockKernel (hop L h) y y') = arc L h h (y' 0) :=
  funext fun y => blockKernel_eq_arc L h y y'

theorem measurable_blockKernel (L h : ℝ) {n : ℕ} :
    Measurable (Function.uncurry (blockKernel (hop L h) (m := n + 1))) := by
  have : Function.uncurry (blockKernel (hop L h) (m := n + 1)) =
      fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) => arc L h h (p.2 0) p.1 := by
    funext p; exact blockKernel_eq_arc L h p.1 p.2
  rw [this]
  fun_prop

theorem legKernel_eq_blockKernel {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (j : ℕ) :
    legKernel (periodicHeat L h) (j := j) = blockKernel (hop L h) := by
  funext w w'
  unfold legKernel blockKernel
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [ofReal_periodicHeat hL hh]
  unfold hop
  congr 2
  unfold nextPoint blockNext
  by_cases hl : (l : ℕ) < j
  · rw [dite_eq_left hl, dite_eq_left (by omega)]
  · rw [dite_eq_right hl, dite_eq_right (by omega)]

theorem lintegral_cellLegs (L : ℝ) {n : ℕ} {F : (Fin (n + 1) → Plane) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(cellLegs L n) = ∫⁻ x in cell L, ∫⁻ w : Fin n → Plane, F (Fin.cons x w)
      ∂(Measure.pi fun _ => volume.restrict (cell L)) :=
  lintegral_pi_succ hF

/-- The inner points of a block, integrated out for a given first point. -/
theorem lintegral_arc_cons {L h t : ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t) (n : ℕ)
    (x z : Plane) :
    ∫⁻ w : Fin n → Plane, arc L h t z (Fin.cons x w : Fin (n + 1) → Plane)
      ∂(Measure.pi fun _ => volume.restrict (cell L)) = hop L (n * h + t) x z := by
  rw [← steps_hop hL hh ht, ← lintegral_chain (fun _ => by unfold Function.uncurry; fun_prop)
    (by fun_prop)]
  rfl

/-- A block between two points, integrated out. -/
theorem lintegral_hop_mul_arc {L h s t : ℝ} (hL : 0 < L) (hh : 0 < h) (hs : 0 < s) (ht : 0 < t)
    (n : ℕ) (x z : Plane) :
    ∫⁻ y : Fin (n + 1) → Plane, hop L s x (y 0) * arc L h t z y ∂(cellLegs L n) =
      hop L (s + (n * h + t)) x z := by
  rw [lintegral_cellLegs L (by fun_prop), ← lintegral_hop_mul_hop hL hs (by positivity)]
  refine lintegral_congr fun x' => ?_
  simp only [Fin.cons_zero]
  rw [lintegral_const_mul _ (by
    refine (measurable_arc L h t measurable_const ?_)
    exact measurable_pi_iff.2 fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using measurable_pi_apply i), lintegral_arc_cons hL hh ht]

/-- A closed block, integrated out. -/
theorem lintegral_arc_self {L h t : ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t) (n : ℕ) :
    ∫⁻ y : Fin (n + 1) → Plane, arc L h t (y 0) y ∂(cellLegs L n) =
      ENNReal.ofReal (L ^ 2) * pheat L (n * h + t) 0 := by
  rw [lintegral_cellLegs L (by fun_prop)]
  simp only [Fin.cons_zero]
  simp_rw [lintegral_arc_cons hL hh ht, hop_self]
  rw [setLIntegral_const, volume_cell hL, mul_comm]

/-- One block in a chain, integrated out. -/
theorem step_arc {L h t : ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t) {n : ℕ} (z : Plane)
    (y : Fin (n + 1) → Plane) :
    step (cellLegs L n) (blockKernel (hop L h)) (arc L h t z) y =
      arc L h ((n + 1 : ℕ) * h + t) z y := by
  unfold step
  simp_rw [blockKernel_eq_arc]
  have h1 : ∀ y' : Fin (n + 1) → Plane, arc L h h (y' 0) y * arc L h t z y' =
      inner L h y * (hop L h (y (Fin.last n)) (y' 0) * arc L h t z y') := by
    intro y'
    rw [← mul_assoc]
    rfl
  simp_rw [h1]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_hop_mul_arc hL hh hh ht]
  unfold arc
  congr 2
  push_cast
  ring

theorem steps_arc {L h t : ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t) {n : ℕ} (k : ℕ) (z : Plane) :
    steps (cellLegs L n) (fun _ => blockKernel (hop L h)) k (arc L h t z) =
      arc L h (k * ((n + 1 : ℕ) * h) + t) z := by
  induction k with
  | zero => simp [steps]
  | succ k ih =>
    funext y
    simp only [steps]
    rw [ih, step_arc hL hh (by positivity)]
    congr 1
    push_cast
    ring

/-- A chain of blocks as an integral operator. -/
theorem steps_succ_eq {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n : ℕ} (k : ℕ)
    {φ : (Fin (n + 1) → Plane) → ℝ≥0∞} (hφ : Measurable φ) (y : Fin (n + 1) → Plane) :
    steps (cellLegs L n) (fun _ => blockKernel (hop L h)) (k + 1) φ y =
      ∫⁻ y', φ y' * arc L h (k * ((n + 1 : ℕ) * h) + h) (y' 0) y ∂(cellLegs L n) := by
  induction k generalizing y with
  | zero =>
    simp only [steps, step]
    refine lintegral_congr fun y' => ?_
    rw [blockKernel_eq_arc, mul_comm]
    simp
  | succ k ih =>
    rw [steps]
    simp only [step]
    have hint : ∀ x : Fin (n + 1) → Plane, blockKernel (hop L h) y x *
        ∫⁻ y', φ y' * arc L h (k * ((n + 1 : ℕ) * h) + h) (y' 0) x ∂(cellLegs L n) =
        ∫⁻ y', blockKernel (hop L h) y x *
          (φ y' * arc L h (k * ((n + 1 : ℕ) * h) + h) (y' 0) x) ∂(cellLegs L n) := fun x =>
      (lintegral_const_mul _ (by fun_prop)).symm
    simp_rw [ih, hint]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun y' => ?_
      have h1 : ∀ x : Fin (n + 1) → Plane, blockKernel (hop L h) y x *
          (φ y' * arc L h (k * ((n + 1 : ℕ) * h) + h) (y' 0) x) =
          φ y' * (blockKernel (hop L h) y x * arc L h (k * ((n + 1 : ℕ) * h) + h) (y' 0) x) := by
        intro x; ring
      simp_rw [h1]
      rw [lintegral_const_mul]
      · congr 1
        refine (step_arc hL hh (by positivity) (y' 0) y).trans ?_
        congr 1
        push_cast
        ring
      · simp_rw [blockKernel_eq_arc]
        fun_prop
    · simp_rw [blockKernel_eq_arc]
      unfold Function.uncurry
      fun_prop

/-! ### One block of a loop -/

/-- The weight of a loop with a factor for one of its blocks. -/
theorem lintegral_links_one_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n k : ℕ}
    {D : (Fin (n + 1) → Plane) → ℝ≥0∞} (hD : Measurable D) (m : Fin (k + 1)) :
    ∫⁻ y : Fin (k + 1) → Fin (n + 1) → Plane,
        links (blockKernel (hop L h)) (finRotate (k + 1)) y * D (y m)
          ∂(Measure.pi fun _ => cellLegs L n) ≤
      pheat L (k * ((n + 1 : ℕ) * h) + h) 0 * ∫⁻ y, inner L h y * D y ∂(cellLegs L n) := by
  have h1 := lintegral_links_rotate (ν := cellLegs L n) (blockKernel (hop L h)) m fun y => D (y 0)
  simp only [zero_add] at h1
  have h2 := lintegral_loop (ν := cellLegs L n)
    (M := fun _ _ => blockKernel (hop L h) (m := n + 1))
    (fun _ => (measurable_blockKernel L h).comp measurable_snd) hD k
  rw [h1]
  calc ∫⁻ y : Fin (k + 1) → Fin (n + 1) → Plane,
        links (blockKernel (hop L h)) (finRotate (k + 1)) y * D (y 0)
          ∂(Measure.pi fun _ => cellLegs L n)
      = ∫⁻ y, D y * arc L h (k * ((n + 1 : ℕ) * h) + h) (y 0) y ∂(cellLegs L n) := by
        refine (lintegral_congr fun w => mul_comm _ _).trans (h2.trans ?_)
        refine lintegral_congr fun y => ?_
        rw [blockKernel_left, steps_arc hL hh hh]
    _ ≤ ∫⁻ y, pheat L (k * ((n + 1 : ℕ) * h) + h) 0 * (inner L h y * D y) ∂(cellLegs L n) := by
        refine lintegral_mono fun y => ?_
        calc D y * arc L h (k * ((n + 1 : ℕ) * h) + h) (y 0) y
            ≤ D y * (inner L h y * pheat L (k * ((n + 1 : ℕ) * h) + h) 0) := by
              gcongr; exact arc_le hL (by positivity) h _ _
          _ = _ := by ring
    _ = _ := lintegral_const_mul _ (by fun_prop)

/-! ### Two blocks of a loop -/

/-- The weight of a loop of `l' + 1 + (b + 1) + 1` blocks with a factor for the first block and the
block with the number `l' + 1`. -/
theorem lintegral_links_two_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n : ℕ} (l' b : ℕ)
    {D : (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hD : Measurable (Function.uncurry D)) (l : Fin (l' + 1 + (b + 1) + 1)) (hl : (l : ℕ) = l' + 1) :
    ∫⁻ y : Fin (l' + 1 + (b + 1) + 1) → Fin (n + 1) → Plane,
        links (blockKernel (hop L h)) (finRotate _) y * D (y 0) (y l)
          ∂(Measure.pi fun _ => cellLegs L n) ≤
      pheat L (l' * ((n + 1 : ℕ) * h) + h) 0 * pheat L ((b + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 *
        ∫⁻ y', inner L h y' * ∫⁻ y, inner L h y * D y y' ∂(cellLegs L n) ∂(cellLegs L n) := by
  have hDx : ∀ x, Measurable (D x) := fun x => hD.comp (measurable_const.prodMk measurable_id)
  set H := blockKernel (hop L h) (m := n + 1) with hH
  have hHm : Measurable (Function.uncurry H) := measurable_blockKernel L h
  set p₁ := pheat L (l' * ((n + 1 : ℕ) * h) + h) 0 with hp₁
  set p₂ := pheat L ((b + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 with hp₂
  set M : (Fin (n + 1) → Plane) → ℕ → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞ :=
    fun x i y y' => if i = l' + 1 then D x y * H y y' else H y y' with hMdef
  have hM : ∀ i, Measurable fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) ×
      (Fin (n + 1) → Plane) => M p.1 i p.2.1 p.2.2 := by
    intro i
    have h1 : Measurable fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) ×
      (Fin (n + 1) → Plane) => H p.2.1 p.2.2 :=
      measurable_kernel_comp hHm (by fun_prop) (by fun_prop)
    have h2 : Measurable fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) ×
      (Fin (n + 1) → Plane) => D p.1 p.2.1 :=
      measurable_kernel_comp hD (by fun_prop) (by fun_prop)
    simp only [hMdef]
    split_ifs
    · exact h2.mul h1
    · exact h1
  have h2 := lintegral_loop (ν := cellLegs L n) hM (E := fun _ => 1) measurable_const
    (l' + 1 + (b + 1))
  have h3 : ∀ y : Fin (l' + 1 + (b + 1) + 1) → Fin (n + 1) → Plane,
      links H (finRotate _) y * D (y 0) (y l) =
        1 * ∏ i : Fin (l' + 1 + (b + 1) + 1), M (y 0) i (y i) (y (finRotate _ i)) := by
    intro y
    have h4 : ∀ i : Fin (l' + 1 + (b + 1) + 1), M (y 0) i (y i) (y (finRotate _ i)) =
        (if i = l then D (y 0) (y i) else 1) * H (y i) (y (finRotate _ i)) := by
      intro i
      simp only [hMdef, ← hl, Fin.val_inj]
      split_ifs <;> simp
    simp_rw [h4]
    rw [Finset.prod_mul_distrib, one_mul, mul_comm]
    unfold links
    congr 1
    simp
  rw [lintegral_congr h3, h2]
  have hpt : ∀ x, steps (cellLegs L n) (M x) (l' + 1 + (b + 1))
      (fun y => M x (l' + 1 + (b + 1)) y x) x ≤
        p₁ * p₂ * ∫⁻ y', inner L h x * D x y' * inner L h y' ∂(cellLegs L n) := by
    intro x
    have h5 : (fun y => M x (l' + 1 + (b + 1)) y x) = arc L h h (x 0) := by
      funext y
      simp only [hMdef, hH]
      rw [ite_eq_right (by omega), blockKernel_eq_arc]
    have h6 : steps (cellLegs L n) (M x) (l' + 1 + (b + 1)) (arc L h h (x 0)) =
        steps (cellLegs L n) (fun _ => H) (l' + 1)
          (fun y => D x y * arc L h ((b + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) (x 0) y) := by
      rw [steps_add]
      rw [steps_congr (M := M x) (M' := fun _ => H) (n := l' + 1)
        (by intro i hi; funext y y'; simp only [hMdef]; rw [ite_eq_right (by omega)])]
      congr 1
      funext y
      rw [steps]
      have h7 : steps (cellLegs L n) (fun i => M x (l' + 1 + (i + 1))) b (arc L h h (x 0)) =
          arc L h (b * ((n + 1 : ℕ) * h) + h) (x 0) := by
        rw [← steps_arc hL hh hh]
        refine steps_congr (fun i hi => ?_) _
        funext y y'
        simp only [hMdef]
        rw [ite_eq_right (by omega)]
      rw [h7]
      have h8 : step (cellLegs L n) (M x (l' + 1 + 0)) (arc L h (b * ((n + 1 : ℕ) * h) + h) (x 0)) y =
          D x y * step (cellLegs L n) H (arc L h (b * ((n + 1 : ℕ) * h) + h) (x 0)) y := by
        unfold step
        rw [← lintegral_const_mul]
        · refine lintegral_congr fun y' => ?_
          simp only [hMdef, add_zero, ite_true]
          rw [mul_assoc]
        · exact (measurable_kernel_comp hHm measurable_const measurable_id).mul (by fun_prop)
      rw [h8, hH, step_arc hL hh (by positivity)]
      congr 2
      push_cast
      ring
    have hDxx := hDx x
    have hm1 : Measurable fun y => D x y * arc L h ((b + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) (x 0) y := by
      fun_prop
    have hm2 : Measurable fun y' => inner L h x * D x y' * inner L h y' := by fun_prop
    rw [h5, h6, hH, steps_succ_eq hL hh l' hm1, ← lintegral_const_mul _ hm2]
    refine lintegral_mono fun y' => ?_
    calc D x y' * arc L h ((b + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) (x 0) y' *
          arc L h (l' * ((n + 1 : ℕ) * h) + h) (y' 0) x
        ≤ D x y' * (inner L h y' * p₂) * (inner L h x * p₁) := by
          gcongr
          · exact arc_le hL (by positivity) h _ _
          · exact arc_le hL (by positivity) h _ _
      _ = p₁ * p₂ * (inner L h x * D x y' * inner L h y') := by ring
  simp_rw [one_mul]
  refine (lintegral_mono hpt).trans ?_
  have hm3 : Measurable (Function.uncurry fun x y' : Fin (n + 1) → Plane =>
      inner L h x * D x y' * inner L h y') := by
    unfold Function.uncurry
    exact (((measurable_inner L h).comp measurable_fst).mul hD).mul
      ((measurable_inner L h).comp measurable_snd)
  rw [lintegral_const_mul _ hm3.lintegral_prod_right, lintegral_lintegral_swap hm3.aemeasurable]
  refine le_of_eq ?_
  congr 1
  refine lintegral_congr fun y' => ?_
  rw [mul_comm, ← lintegral_mul_const]
  exact ((measurable_inner L h).mul (hD.comp (measurable_id.prodMk measurable_const)))

/-! ### Half of the blocks of a loop -/

/-- A chain of blocks with factors. -/
theorem steps_factor_le {L h t : ℝ} (hL : 0 < L) (hh : 0 < h) (ht : 0 < t) {n : ℕ}
    {G : (Fin (n + 1) → Plane) → ℝ≥0∞} (hG : Measurable G)
    (hG2 : ∀ x, ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane) *
      G (Fin.cons x w) ∂(Measure.pi fun _ => volume.restrict (cell L)) ≤ 2) (k : ℕ) (z : Plane)
    (y : Fin (n + 1) → Plane) :
    steps (cellLegs L n) (fun _ y y' => G y * blockKernel (hop L h) y y') (k + 1) (arc L h t z) y ≤
      pheat L ((n + 1 : ℕ) * h + t) 0 * 2 ^ k * (inner L h y * G y) := by
  have hHm : ∀ y, Measurable fun y' => blockKernel (hop L h) (m := n + 1) y y' := fun y =>
    measurable_kernel_comp (measurable_blockKernel L h) measurable_const measurable_id
  induction k generalizing y with
  | zero =>
    simp only [steps, step]
    simp_rw [mul_assoc]
    have hHy := hHm y
    have hm1 : Measurable fun y' => blockKernel (hop L h) y y' * arc L h t z y' := by fun_prop
    rw [lintegral_const_mul _ hm1]
    simp_rw [← mul_assoc]
    calc G y * ∫⁻ y', blockKernel (hop L h) y y' * arc L h t z y' ∂(cellLegs L n)
        = G y * arc L h ((n + 1 : ℕ) * h + t) z y := by rw [← step_arc hL hh ht]; rfl
      _ ≤ G y * (inner L h y * pheat L ((n + 1 : ℕ) * h + t) 0) := by
          gcongr; exact arc_le hL (by positivity) h _ _
      _ = _ := by ring
  | succ k ih =>
    rw [steps]
    refine (step_mono (fun _ _ => le_rfl) ih y).trans ?_
    set c := pheat L ((n + 1 : ℕ) * h + t) 0 * 2 ^ k with hc
    have h1 : ∀ y' : Fin (n + 1) → Plane,
        G y * blockKernel (hop L h) y y' * (c * (inner L h y' * G y')) =
          c * (inner L h y * G y) * (hop L h (y (Fin.last n)) (y' 0) * (inner L h y' * G y')) := by
      intro y'
      rw [blockKernel_eq_arc]
      unfold arc
      ring
    unfold step
    simp_rw [h1]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_cellLegs L (by fun_prop)]
    have hcons : ∀ x, Measurable fun w : Fin n → Plane => (Fin.cons x w : Fin (n + 1) → Plane) :=
      fun x => measurable_pi_iff.2 fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simpa using measurable_pi_apply i
    calc c * (inner L h y * G y) * ∫⁻ x in cell L, ∫⁻ w : Fin n → Plane,
          hop L h (y (Fin.last n)) ((Fin.cons x w : Fin (n + 1) → Plane) 0) *
            (inner L h (Fin.cons x w : Fin (n + 1) → Plane) * G (Fin.cons x w))
              ∂(Measure.pi fun _ => volume.restrict (cell L))
        ≤ c * (inner L h y * G y) * ∫⁻ x in cell L, hop L h (y (Fin.last n)) x * 2 := by
          gcongr with x
          simp only [Fin.cons_zero]
          have hcx := hcons x
          have hm1 : Measurable fun w : Fin n → Plane =>
              inner L h (Fin.cons x w : Fin (n + 1) → Plane) * G (Fin.cons x w) := by fun_prop
          rw [lintegral_const_mul _ hm1]
          gcongr
          exact hG2 x
      _ = pheat L ((n + 1 : ℕ) * h + t) 0 * 2 ^ (k + 1) * (inner L h y * G y) := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_hop hL hh, hc, pow_succ]
          ring

theorem lintegral_inner_mul_le {L h : ℝ} (hL : 0 < L) {n : ℕ}
    {G : (Fin (n + 1) → Plane) → ℝ≥0∞} (hG : Measurable G)
    (hG2 : ∀ x, ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane) *
      G (Fin.cons x w) ∂(Measure.pi fun _ => volume.restrict (cell L)) ≤ 2) :
    ∫⁻ y, inner L h y * G y ∂(cellLegs L n) ≤ 2 * ENNReal.ofReal (L ^ 2) := by
  rw [lintegral_cellLegs L (by fun_prop)]
  refine (lintegral_mono hG2).trans ?_
  rw [setLIntegral_const, volume_cell hL]

/-- The weight of a loop of `k' + 1 + k' + 1` blocks with a factor for each of the first `k' + 1`. -/
theorem lintegral_links_half_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n : ℕ}
    {G : (Fin (n + 1) → Plane) → ℝ≥0∞} (hG : Measurable G)
    (hG2 : ∀ x, ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane) *
      G (Fin.cons x w) ∂(Measure.pi fun _ => volume.restrict (cell L)) ≤ 2) (k' : ℕ) :
    ∫⁻ y : Fin (k' + 1 + k' + 1) → Fin (n + 1) → Plane,
        links (blockKernel (hop L h)) (finRotate _) y *
          ∏ i : Fin (k' + 1 + k' + 1), (if (i : ℕ) < k' + 1 then G (y i) else 1)
            ∂(Measure.pi fun _ => cellLegs L n) ≤
      pheat L ((k' + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 * 2 ^ (k' + 1) * ENNReal.ofReal (L ^ 2) := by
  set H := blockKernel (hop L h) (m := n + 1) with hH
  have hHm : Measurable (Function.uncurry H) := measurable_blockKernel L h
  set M : ℕ → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞ :=
    fun i y y' => if i < k' + 1 then G y * H y y' else H y y' with hMdef
  have hM : ∀ i, Measurable fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) ×
      (Fin (n + 1) → Plane) => M i p.2.1 p.2.2 := by
    intro i
    have h1 : Measurable fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) ×
      (Fin (n + 1) → Plane) => H p.2.1 p.2.2 :=
      measurable_kernel_comp hHm (by fun_prop) (by fun_prop)
    simp only [hMdef]
    split_ifs
    · exact (by fun_prop : Measurable fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) ×
        (Fin (n + 1) → Plane) => G p.2.1).mul h1
    · exact h1
  have h2 := lintegral_loop (ν := cellLegs L n) (M := fun _ => M) hM (E := fun _ => 1)
    measurable_const (k' + 1 + k')
  have h3 : ∀ y : Fin (k' + 1 + k' + 1) → Fin (n + 1) → Plane,
      links H (finRotate _) y *
          ∏ i : Fin (k' + 1 + k' + 1), (if (i : ℕ) < k' + 1 then G (y i) else 1) =
        1 * ∏ i : Fin (k' + 1 + k' + 1), M i (y i) (y (finRotate _ i)) := by
    intro y
    have h4 : ∀ i : Fin (k' + 1 + k' + 1), M i (y i) (y (finRotate _ i)) =
        (if (i : ℕ) < k' + 1 then G (y i) else 1) * H (y i) (y (finRotate _ i)) := by
      intro i
      simp only [hMdef]
      split_ifs <;> simp
    simp_rw [h4]
    rw [Finset.prod_mul_distrib, one_mul, mul_comm]
    rfl
  rw [lintegral_congr h3, h2]
  set c := pheat L ((k' + 1 : ℕ) * ((n + 1 : ℕ) * h) + h) 0 with hc
  have hpt : ∀ x, steps (cellLegs L n) M (k' + 1 + k') (fun y => M (k' + 1 + k') y x) x ≤
      c * 2 ^ k' * (inner L h x * G x) := by
    intro x
    have h5 : (fun y => M (k' + 1 + k') y x) = arc L h h (x 0) := by
      funext y
      simp only [hMdef, hH]
      rw [ite_eq_right (by omega), blockKernel_eq_arc]
    have h7 : steps (cellLegs L n) (fun i => M (k' + 1 + i)) k' (arc L h h (x 0)) =
        arc L h (k' * ((n + 1 : ℕ) * h) + h) (x 0) := by
      rw [← steps_arc hL hh hh]
      refine steps_congr (fun i hi => ?_) _
      funext y y'
      simp only [hMdef]
      rw [ite_eq_right (by omega)]
    rw [h5, steps_add, h7, steps_congr (M' := fun _ y y' => G y * H y y')
      (by intro i hi; funext y y'; simp only [hMdef]; rw [ite_eq_left hi])]
    refine (steps_factor_le hL hh (by positivity) hG hG2 k' (x 0) x).trans (le_of_eq ?_)
    have h8 : ((n + 1 : ℕ) * h + (k' * ((n + 1 : ℕ) * h) + h) : ℝ) =
        (k' + 1 : ℕ) * ((n + 1 : ℕ) * h) + h := by
      push_cast
      ring
    rw [hc, h8]
  simp_rw [one_mul]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  calc c * 2 ^ k' * ∫⁻ y, inner L h y * G y ∂(cellLegs L n)
      ≤ c * 2 ^ k' * (2 * ENNReal.ofReal (L ^ 2)) := by
        gcongr; exact lintegral_inner_mul_le hL hG hG2
    _ = _ := by rw [pow_succ]; ring

end BoseGas2D.Gas.LoopBounds
