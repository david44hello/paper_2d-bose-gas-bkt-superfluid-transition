-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopDefs

/-!
# Integration along a chain and around a loop

A loop of points of a measure space is integrated out point by point. The result is a composition of
integral operators, evaluated on the diagonal. Loops can be rotated, and points can be collected to
blocks.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.LoopBounds

/-! ### Product measures -/

section Pi

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]

/-- Integration over the first coordinate and the other ones. -/
theorem lintegral_pi_cons (μ : ℕ → Measure S) [∀ i, SigmaFinite (μ i)] {n : ℕ}
    {F : (Fin (n + 1) → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂(Measure.pi fun i : Fin (n + 1) => μ i) =
      ∫⁻ y, ∫⁻ w, F (Fin.cons y w) ∂(Measure.pi fun i : Fin n => μ (i + 1)) ∂(μ 0) := by
  have h := (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) => μ i) 0).symm
  rw [← h.lintegral_comp hF]
  have hF' : Measurable (F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S) 0).symm) :=
    hF.comp (MeasurableEquiv.measurable _)
  refine (lintegral_prod _ hF'.aemeasurable).trans ?_
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_zero,
    Fin.val_succ, Fin.val_zero, Fin.insertNthEquiv_zero]
  exact lintegral_congr fun x => lintegral_congr fun y => congrArg F
    (funext (Fin.consEquiv_apply (fun _ : Fin (n + 1) => S) (x, y)))

theorem lintegral_pi_succ {n : ℕ} {F : (Fin (n + 1) → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w ∂(Measure.pi fun _ => ν) =
      ∫⁻ y, ∫⁻ w, F (Fin.cons y w) ∂(Measure.pi fun _ : Fin n => ν) ∂ν :=
  lintegral_pi_cons (fun _ => ν) hF

theorem lintegral_pi_zero (F : (Fin 0 → S) → ℝ≥0∞) :
    ∫⁻ w, F w ∂(Measure.pi fun _ => ν) = F Fin.elim0 := by
  rw [Measure.pi_of_empty (x := Fin.elim0), lintegral_dirac]

/-- Relabelling of the coordinates. -/
theorem lintegral_pi_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (F : (κ → S) → ℝ≥0∞) :
    ∫⁻ w : ι → S, F (fun i => w (e i)) ∂(Measure.pi fun _ => ν) =
      ∫⁻ w, F w ∂(Measure.pi fun _ => ν) := by
  have h := measurePreserving_piCongrLeft (fun _ : κ => ν) e.symm
  rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun w => ?_
  congr 1
  funext i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Points with two labels are blocks of points. -/
theorem measurePreserving_uncurry {ι κ : Type*} [Fintype ι] [Fintype κ] :
    MeasurePreserving (fun (w : ι → κ → S) (p : ι × κ) => w p.1 p.2)
      (Measure.pi fun _ => Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have hm : Measurable (fun (w : ι → κ → S) (p : ι × κ) => w p.1 p.2) := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have h : (fun (w : ι → κ → S) (p : ι × κ) => w p.1 p.2) ⁻¹' (univ.pi s) =
      univ.pi fun i => univ.pi fun j => s (i, j) := by
    ext w; simp [Set.mem_pi]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), h, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

theorem lintegral_pi_pi {ι κ : Type*} [Fintype ι] [Fintype κ] (F : (ι → κ → S) → ℝ≥0∞) :
    ∫⁻ w : ι → κ → S, F w ∂(Measure.pi fun _ => Measure.pi fun _ => ν) =
      ∫⁻ x : ι × κ → S, F (fun i j => x (i, j)) ∂(Measure.pi fun _ => ν) := by
  have h : MeasurePreserving (MeasurableEquiv.curry ι κ S).symm
      (Measure.pi fun _ => Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
    measurePreserving_uncurry
  rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rfl

end Pi

/-! ### Chains -/

theorem measurable_kernel_comp {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {M : S → S → ℝ≥0∞} (hM : Measurable (Function.uncurry M)) {f g : T → S} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun t => M (f t) (g t) :=
  hM.comp (hf.prodMk hg)

section Chain

variable {S : Type*} [MeasurableSpace S] (ν : Measure S)

/-- One integral operator. -/
def step (M : S → S → ℝ≥0∞) (f : S → ℝ≥0∞) (x : S) : ℝ≥0∞ := ∫⁻ y, M x y * f y ∂ν

/-- A composition of `n` integral operators. -/
def steps : (ℕ → S → S → ℝ≥0∞) → ℕ → (S → ℝ≥0∞) → S → ℝ≥0∞
  | _, 0, f => f
  | M, n + 1, f => step ν (M 0) (steps (fun i => M (i + 1)) n f)

variable {ν}

theorem step_mono {M M' : S → S → ℝ≥0∞} {f f' : S → ℝ≥0∞} (hM : ∀ x y, M x y ≤ M' x y)
    (hf : ∀ x, f x ≤ f' x) (x : S) : step ν M f x ≤ step ν M' f' x :=
  lintegral_mono fun y => mul_le_mul' (hM x y) (hf y)

theorem steps_mono {M : ℕ → S → S → ℝ≥0∞} {n : ℕ} {f f' : S → ℝ≥0∞} (hf : ∀ x, f x ≤ f' x) (x : S) :
    steps ν M n f x ≤ steps ν M n f' x := by
  induction n generalizing M x with
  | zero => exact hf x
  | succ n ih => exact step_mono (fun _ _ => le_rfl) (fun y => ih y) x

theorem steps_congr {M M' : ℕ → S → S → ℝ≥0∞} {n : ℕ} (h : ∀ i < n, M i = M' i) (f : S → ℝ≥0∞) :
    steps ν M n f = steps ν M' n f := by
  induction n generalizing M M' with
  | zero => rfl
  | succ n ih =>
    simp only [steps]
    rw [h 0 (by omega), ih fun i hi => h (i + 1) (by omega)]

theorem steps_add (M : ℕ → S → S → ℝ≥0∞) (n n' : ℕ) (f : S → ℝ≥0∞) :
    steps ν M (n + n') f = steps ν M n (steps ν (fun i => M (n + i)) n' f) := by
  induction n generalizing M with
  | zero => simp [steps]
  | succ n ih =>
    rw [show n + 1 + n' = (n + n') + 1 by omega]
    simp only [steps]
    rw [ih]
    simp_rw [show ∀ i, n + 1 + i = n + i + 1 by intro i; omega]

variable [SigmaFinite ν]

/-- A chain that starts at a fixed point, integrated out. -/
theorem lintegral_chain {M : ℕ → S → S → ℝ≥0∞} (hM : ∀ i, Measurable (Function.uncurry (M i)))
    {f : S → ℝ≥0∞} (hf : Measurable f) (n : ℕ) (x : S) :
    ∫⁻ w : Fin n → S, (∏ i : Fin n, M i ((Fin.cons x w : Fin (n + 1) → S) i.castSucc)
        ((Fin.cons x w : Fin (n + 1) → S) i.succ)) * f ((Fin.cons x w : Fin (n + 1) → S) (Fin.last n))
      ∂(Measure.pi fun _ => ν) = steps ν M n f x := by
  induction n generalizing M x with
  | zero => rw [lintegral_pi_zero]; simp [steps]
  | succ n ih =>
    have hc : ∀ i, Measurable fun w : Fin (n + 1) → S => (Fin.cons x w : Fin (n + 2) → S) i := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using measurable_pi_apply i
    have hcy : ∀ (y : S) (i), Measurable fun w : Fin n → S => (Fin.cons y w : Fin (n + 1) → S) i := by
      intro y i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using measurable_pi_apply i
    rw [lintegral_pi_succ]
    · simp only [steps, step]
      refine lintegral_congr fun y => ?_
      rw [← ih (M := fun i => M (i + 1)) (fun i => hM _), ← lintegral_const_mul]
      · refine lintegral_congr fun w => ?_
        rw [Fin.prod_univ_succ, mul_assoc]
        rfl
      · refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_) (hf.comp (hcy y _))
        exact measurable_kernel_comp (hM _) (hcy y _) (hcy y _)
    · refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_) (hf.comp (hc _))
      exact measurable_kernel_comp (hM _) (hc _) (hc _)

/-- A loop, integrated out. The weights may depend on the first point. -/
theorem lintegral_loop {M : S → ℕ → S → S → ℝ≥0∞}
    (hM : ∀ i, Measurable fun p : S × S × S => M p.1 i p.2.1 p.2.2)
    {E : S → ℝ≥0∞} (hE : Measurable E) (n : ℕ) :
    ∫⁻ w : Fin (n + 1) → S, E (w 0) * ∏ i : Fin (n + 1),
        M (w 0) i (w i) (w (finRotate (n + 1) i))
      ∂(Measure.pi fun _ => ν) =
      ∫⁻ x, E x * steps ν (M x) n (fun y => M x n y x) x ∂ν := by
  rw [lintegral_pi_succ]
  · refine lintegral_congr fun x => ?_
    have hMx : ∀ i, Measurable (Function.uncurry (M x i)) := fun i =>
      (hM i).comp (measurable_const.prodMk measurable_id)
    have hc : ∀ i, Measurable fun w : Fin n → S => (Fin.cons x w : Fin (n + 1) → S) i := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using measurable_pi_apply i
    have hlast : Measurable fun y => M x n y x := (hMx n).comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_chain hMx hlast, ← lintegral_const_mul]
    · refine lintegral_congr fun w => ?_
      rw [Fin.prod_univ_castSucc]
      congr 2
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [finRotate_apply, Fin.coeSucc_eq_succ]
        simp
      · rw [finRotate_last]
        simp
    · refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_) (hlast.comp (hc _))
      exact measurable_kernel_comp (hMx _) (hc _) (hc _)
  · refine (hE.comp (measurable_pi_apply 0)).mul (Finset.measurable_prod _ fun i _ => ?_)
    exact (hM i).comp (f := fun w : Fin (n + 1) → S => (w 0, w i, w (finRotate (n + 1) i)))
      (by fun_prop)

end Chain

/-! ### Rotation of a loop -/

section Rotation

variable {S : Type*}

theorem links_rotate (M : S → S → ℝ≥0∞) {n : ℕ} (m : Fin (n + 1)) (w : Fin (n + 1) → S) :
    links M (finRotate (n + 1)) (fun i => w (i + m)) = links M (finRotate (n + 1)) w := by
  unfold links
  rw [← Equiv.prod_comp (Equiv.addRight m) fun i => M (w i) (w (finRotate (n + 1) i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [finRotate_apply, Equiv.coe_addRight]
  rw [add_right_comm]

variable [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]

/-- Any point of a loop can be moved to the first place. -/
theorem lintegral_links_rotate (M : S → S → ℝ≥0∞) {n : ℕ} (m : Fin (n + 1))
    (F : (Fin (n + 1) → S) → ℝ≥0∞) :
    ∫⁻ w, links M (finRotate (n + 1)) w * F (fun i => w (i + m)) ∂(Measure.pi fun _ => ν) =
      ∫⁻ w, links M (finRotate (n + 1)) w * F w ∂(Measure.pi fun _ => ν) := by
  rw [← lintegral_pi_comp_equiv (Equiv.addRight m)
    fun w => links M (finRotate (n + 1)) w * F w]
  refine lintegral_congr fun w => ?_
  simp only [Equiv.coe_addRight]
  rw [links_rotate]

end Rotation

/-! ### Blocks -/

section Blocks

variable {P : Type*}

/-- The point after `w l` in a block, which is the first point of the next block `w'` at the end. -/
def blockNext {m : ℕ} [NeZero m] (w w' : Fin m → P) (l : Fin m) : P :=
  if h : (l : ℕ) + 1 < m then w ⟨l + 1, h⟩ else w' 0

/-- The weight of a block that is followed by the block `w'`. -/
def blockKernel (Q : P → P → ℝ≥0∞) {m : ℕ} [NeZero m] (w w' : Fin m → P) : ℝ≥0∞ :=
  ∏ l, Q (w l) (blockNext w w' l)

/-- The blocks of length `m` in a row of `N = k m` points. -/
def blocks {N k m : ℕ} (hN : N = k * m) (x : Fin N → P) (a : Fin k) (l : Fin m) : P :=
  x (Fin.cast hN.symm (finProdFinEquiv (a, l)))

theorem links_blocks (Q : P → P → ℝ≥0∞) {N k m : ℕ} [NeZero m] (hN : N = k * m) (x : Fin N → P) :
    links (blockKernel Q) (finRotate k) (blocks hN x) = links Q (finRotate N) x := by
  subst hN
  unfold links blockKernel
  rw [← Fintype.prod_prod_type', ← finProdFinEquiv.prod_comp]
  refine Finset.prod_congr rfl fun p _ => ?_
  obtain ⟨a, l⟩ := p
  have hm : 0 < m := Nat.pos_of_neZero m
  have hk : 0 < k := a.pos
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  congr 1
  unfold blockNext blocks
  have hv : ∀ (N : ℕ) (i : Fin N), ((finRotate N i : Fin N) : ℕ) =
      if (i : ℕ) + 1 = N then (0 : ℕ) else (i : ℕ) + 1 := by
    intro N i
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := i.pos; omega⟩
    rw [coe_finRotate]
    simp [Fin.ext_iff]
  split_ifs with h
  · congr 1
    apply Fin.ext
    rw [hv]
    simp only [Fin.val_cast, finProdFinEquiv_apply_val]
    have ha := a.isLt
    have : (l : ℕ) + (m + 1) * a + 1 ≠ (k + 1) * (m + 1) := by nlinarith
    rw [ite_eq_right this]
    ring
  · congr 1
    apply Fin.ext
    rw [hv]
    simp only [Fin.val_cast, finProdFinEquiv_apply_val]
    have hl : (l : ℕ) = m := by
      have h1 := l.isLt
      have h2 : ¬((l : ℕ) + 1 < m + 1) := h
      omega
    have ha := a.isLt
    rw [hv]
    by_cases hak : (a : ℕ) = k
    · rw [ite_eq_left (by rw [hak]), ite_eq_left (by rw [hak, hl]; ring)]
      simp
    · have : (l : ℕ) + (m + 1) * a + 1 ≠ (k + 1) * (m + 1) := by
        rw [hl]; intro h; apply hak; nlinarith
      rw [ite_eq_right (by omega), ite_eq_right this, hl]
      simp
      ring

variable [MeasurableSpace P] {ν : Measure P} [SigmaFinite ν]

/-- Integration over blocks is integration over all points. -/
theorem lintegral_blocks {N k m : ℕ} (hN : N = k * m) (F : (Fin k → Fin m → P) → ℝ≥0∞) :
    ∫⁻ w : Fin k → Fin m → P, F w ∂(Measure.pi fun _ => Measure.pi fun _ => ν) =
      ∫⁻ x : Fin N → P, F (blocks hN x) ∂(Measure.pi fun _ => ν) := by
  subst hN
  rw [lintegral_pi_pi, ← lintegral_pi_comp_equiv (ν := ν) finProdFinEquiv
    fun x : Fin k × Fin m → P => F fun i j => x (i, j)]
  rfl

/-- A loop of blocks is a loop of points. -/
theorem lintegral_links_blocks (Q : P → P → ℝ≥0∞) {N k m : ℕ} [NeZero m] (hN : N = k * m)
    (F : (Fin k → Fin m → P) → ℝ≥0∞) :
    ∫⁻ w : Fin k → Fin m → P, links (blockKernel Q) (finRotate k) w * F w
        ∂(Measure.pi fun _ => Measure.pi fun _ => ν) =
      ∫⁻ x : Fin N → P, links Q (finRotate N) x * F (blocks hN x) ∂(Measure.pi fun _ => ν) := by
  rw [lintegral_blocks hN]
  refine lintegral_congr fun x => ?_
  rw [links_blocks]

end Blocks

end BoseGas2D.Gas.LoopBounds
