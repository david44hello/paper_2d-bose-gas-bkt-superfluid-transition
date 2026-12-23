-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsPi

/-!
# Chains of steps

A chain of steps `g k` with weights `φ k` at the times between, written as one integral over the path
and as an iterated integral from the end to the beginning.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

variable {Y : Type*}

/-- The last point of the path `ζ` that starts at `x`. -/
def lastP (x : Y) {j : ℕ} (ζ : Fin j → Y) : Y := (Fin.cons x ζ : Fin (j + 1) → Y) (Fin.last j)

/-- The weight of the path `ζ` that starts at `x` at the time `k`. -/
def pathW (g : ℕ → Y → Y → ℝ≥0∞) (φ : ℕ → Y → ℝ≥0∞) (k : ℕ) (x : Y) {j : ℕ} (ζ : Fin j → Y) :
    ℝ≥0∞ :=
  ∏ i : Fin j, g (k + i) ((Fin.cons x ζ : Fin (j + 1) → Y) i.castSucc) (ζ i) * φ (k + i + 1) (ζ i)

theorem lastP_cons (x x₁ : Y) {j : ℕ} (ζ : Fin j → Y) :
    lastP x (Fin.cons x₁ ζ : Fin (j + 1) → Y) = lastP x₁ ζ := by
  unfold lastP
  rw [← Fin.succ_last, Fin.cons_succ]

theorem lastP_snoc (x : Y) {j : ℕ} (ζ : Fin j → Y) (z : Y) :
    lastP x (Fin.snoc ζ z : Fin (j + 1) → Y) = z := by
  unfold lastP
  rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem pathW_cons (g : ℕ → Y → Y → ℝ≥0∞) (φ : ℕ → Y → ℝ≥0∞) (k : ℕ) (x x₁ : Y) {j : ℕ}
    (ζ : Fin j → Y) : pathW g φ k x (Fin.cons x₁ ζ : Fin (j + 1) → Y) =
      g k x x₁ * φ (k + 1) x₁ * pathW g φ (k + 1) x₁ ζ := by
  unfold pathW
  rw [Fin.prod_univ_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.val_succ, show k + ((i : ℕ) + 1) = k + 1 + i by ring, ← Fin.succ_castSucc, Fin.cons_succ,
    Fin.cons_succ]

theorem pathW_snoc (g : ℕ → Y → Y → ℝ≥0∞) (φ : ℕ → Y → ℝ≥0∞) (k : ℕ) (x : Y) {j : ℕ}
    (ζ : Fin j → Y) (z : Y) : pathW g φ k x (Fin.snoc ζ z : Fin (j + 1) → Y) =
      pathW g φ k x ζ * (g (k + j) (lastP x ζ) z * φ (k + j + 1) z) := by
  unfold pathW
  rw [Fin.prod_univ_castSucc]
  have h1 : ∀ i : Fin (j + 1), (Fin.cons x (Fin.snoc ζ z : Fin (j + 1) → Y) : Fin (j + 1 + 1) → Y)
      i.castSucc = (Fin.cons x ζ : Fin (j + 1) → Y) i := by
    intro i
    rw [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc]
  simp only [h1, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rfl

variable [MeasurableSpace Y]

@[fun_prop]
theorem measurable_lastP {X : Type*} [MeasurableSpace X] {j : ℕ} {f : X → Y} {q : X → Fin j → Y}
    (hf : Measurable f) (hq : Measurable q) : Measurable fun c => lastP (f c) (q c) := by
  unfold lastP
  exact (measurable_pi_apply _).comp (Unfold.measurable_cons hf hq)

theorem measurable_pathW {g : ℕ → Y → Y → ℝ≥0∞} (hg : ∀ k, Measurable (Function.uncurry (g k)))
    {φ : ℕ → Y → ℝ≥0∞} (hφ : ∀ k, Measurable (φ k)) (k : ℕ) {X : Type*} [MeasurableSpace X] {j : ℕ}
    {f : X → Y} {q : X → Fin j → Y} (hf : Measurable f) (hq : Measurable q) :
    Measurable fun c => pathW g φ k (f c) (q c) := by
  unfold pathW
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have h1 : Measurable fun c => q c i := (measurable_pi_apply i).comp hq
  have h2 : Measurable fun c => (Fin.cons (f c) (q c) : Fin (j + 1) → Y) i.castSucc :=
    (measurable_pi_apply _).comp (Unfold.measurable_cons hf hq)
  exact ((hg (k + i)).comp (h2.prodMk h1)).mul ((hφ _).comp h1)

/-- The chain of `m` steps from the time `k` on, applied to `ψ`. -/
def back (ν : Measure Y) (g : ℕ → Y → Y → ℝ≥0∞) (φ : ℕ → Y → ℝ≥0∞) (ψ : Y → ℝ≥0∞) :
    ℕ → ℕ → Y → ℝ≥0∞
  | 0, _ => ψ
  | m + 1, k => fun ζ => ∫⁻ η, g k ζ η * (φ (k + 1) η * back ν g φ ψ m (k + 1) η) ∂ν

variable {ν : Measure Y} [SigmaFinite ν] {g : ℕ → Y → Y → ℝ≥0∞} {φ : ℕ → Y → ℝ≥0∞} {ψ : Y → ℝ≥0∞}

theorem measurable_back (hg : ∀ k, Measurable (Function.uncurry (g k))) (hφ : ∀ k, Measurable (φ k))
    (hψ : Measurable ψ) (m k : ℕ) : Measurable (back ν g φ ψ m k) := by
  induction m generalizing k with
  | zero => exact hψ
  | succ m ih =>
    exact Measurable.lintegral_prod_right' (f := fun p : Y × Y =>
      g k p.1 p.2 * (φ (k + 1) p.2 * back ν g φ ψ m (k + 1) p.2))
      ((hg k).mul (((hφ _).comp measurable_snd).mul ((ih _).comp measurable_snd)))

theorem measurable_back_step (hg : ∀ k, Measurable (Function.uncurry (g k)))
    (hφ : ∀ k, Measurable (φ k)) (hψ : Measurable ψ) (m k : ℕ) (ζ : Y) :
    Measurable fun η => g k ζ η * (φ (k + 1) η * back ν g φ ψ m (k + 1) η) :=
  ((hg k).comp measurable_prodMk_left).mul ((hφ _).mul (measurable_back hg hφ hψ m _))

omit [SigmaFinite ν] in
theorem back_mono {ψ' : Y → ℝ≥0∞} (h : ∀ x, ψ x ≤ ψ' x) (m k : ℕ) (x : Y) :
    back ν g φ ψ m k x ≤ back ν g φ ψ' m k x := by
  induction m generalizing k x with
  | zero => exact h x
  | succ m ih =>
    exact lintegral_mono fun η => mul_le_mul_right (mul_le_mul_right (ih _ _) _) _

omit [SigmaFinite ν] in
theorem back_add (m m' k : ℕ) :
    back ν g φ ψ (m + m') k = back ν g φ (back ν g φ ψ m' (k + m)) m k := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [show m + 1 + m' = m + m' + 1 by ring]
    funext x
    change ∫⁻ η, g k x η * (φ (k + 1) η * back ν g φ ψ (m + m') (k + 1) η) ∂ν = _
    rw [ih, show k + 1 + m = k + (m + 1) by ring]
    rfl

theorem back_finsum (hg : ∀ k, Measurable (Function.uncurry (g k))) (hφ : ∀ k, Measurable (φ k))
    {τ : Type*} (T : Finset τ) {Ψ : τ → Y → ℝ≥0∞} (hΨ : ∀ i, Measurable (Ψ i)) (m k : ℕ) (x : Y) :
    back ν g φ (fun q => ∑ i ∈ T, Ψ i q) m k x = ∑ i ∈ T, back ν g φ (Ψ i) m k x := by
  induction m generalizing k x with
  | zero => rfl
  | succ m ih =>
    change ∫⁻ η, g k x η * (φ (k + 1) η * back ν g φ (fun q => ∑ i ∈ T, Ψ i q) m (k + 1) η) ∂ν = _
    simp_rw [ih, Finset.mul_sum]
    rw [lintegral_finsetSum _ fun i _ => measurable_back_step hg hφ (hΨ i) m k x]
    rfl

theorem back_const_mul (hg : ∀ k, Measurable (Function.uncurry (g k))) (hφ : ∀ k, Measurable (φ k))
    (hψ : Measurable ψ) (c : ℝ≥0∞) (m k : ℕ) (x : Y) :
    back ν g φ (fun q => c * ψ q) m k x = c * back ν g φ ψ m k x := by
  induction m generalizing k x with
  | zero => rfl
  | succ m ih =>
    change ∫⁻ η, g k x η * (φ (k + 1) η * back ν g φ (fun q => c * ψ q) m (k + 1) η) ∂ν =
      c * ∫⁻ η, g k x η * (φ (k + 1) η * back ν g φ ψ m (k + 1) η) ∂ν
    rw [← lintegral_const_mul _ (measurable_back_step hg hφ hψ m k x)]
    refine lintegral_congr fun η => ?_
    rw [ih]
    ring

/-- The first part of a path is integrated out, against a function of the rest. -/
theorem lintegral_prefix (hg : ∀ k, Measurable (Function.uncurry (g k)))
    (hφ : ∀ k, Measurable (φ k)) {R : ℕ} {F : (Fin R → Y) → ℝ≥0∞} (hF : Measurable F) :
    ∀ (m : ℕ) {N : ℕ} (hN : N = m + R) (k : ℕ) (x : Y),
      ∫⁻ Q : Fin N → Y, pathW g φ k x Q * F (fun i => Q ⟨m + i, by omega⟩) ∂(Measure.pi fun _ => ν) =
        back ν g φ (fun q => ∫⁻ Q : Fin R → Y, pathW g φ (k + m) q Q * F Q
          ∂(Measure.pi fun _ => ν)) m k x
  | 0, N, hN, k, x => by
    obtain rfl : N = R := by omega
    simp only [back, Nat.add_zero, Nat.zero_add, Fin.eta]
  | m + 1, N, hN, k, x => by
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨m + R, by omega⟩
    have hN' : N = m + R := by omega
    have hFm : Measurable fun Q : Fin (N + 1) → Y => F fun i => Q ⟨m + 1 + i, by omega⟩ :=
      hF.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    have hm : Measurable fun Q : Fin (N + 1) → Y =>
        pathW g φ k x Q * F fun i => Q ⟨m + 1 + i, by omega⟩ :=
      (measurable_pathW hg hφ k measurable_const measurable_id).mul hFm
    have hFm' : Measurable fun Q : Fin N → Y => F fun i => Q ⟨m + i, by omega⟩ :=
      hF.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    rw [Unfold.lintegral_pi_cons _ hm]
    refine lintegral_congr fun x₁ => ?_
    rw [show k + (m + 1) = k + 1 + m by ring, ← lintegral_prefix hg hφ hF m hN' (k + 1) x₁]
    have hm' : Measurable fun Q : Fin N → Y =>
        pathW g φ (k + 1) x₁ Q * F fun i => Q ⟨m + i, by omega⟩ :=
      (measurable_pathW hg hφ (k + 1) measurable_const measurable_id).mul hFm'
    rw [← mul_assoc, ← lintegral_const_mul _ hm']
    refine lintegral_congr fun Q => ?_
    rw [pathW_cons, mul_assoc]
    congr 3
    funext i
    have h1 : (⟨m + 1 + i, by omega⟩ : Fin (N + 1)) = Fin.succ ⟨m + i, by omega⟩ :=
      Fin.ext (by simp; ring)
    rw [h1, Fin.cons_succ]

/-- The last part of a path is integrated out. -/
theorem lintegral_suffix (hg : ∀ k, Measurable (Function.uncurry (g k)))
    (hφ : ∀ k, Measurable (φ k)) {R : ℕ} {F : (Fin R → Y) → ℝ≥0∞} (hF : Measurable F) :
    ∀ (m : ℕ) {N : ℕ} (hN : N = R + m) (k : ℕ) (x : Y) {ψ : Y → ℝ≥0∞}, Measurable ψ →
      ∫⁻ Q : Fin N → Y, pathW g φ k x Q * F (fun i => Q ⟨i, by omega⟩) * ψ (lastP x Q)
          ∂(Measure.pi fun _ => ν) =
        ∫⁻ Q : Fin R → Y, pathW g φ k x Q * F Q * back ν g φ ψ m (k + R) (lastP x Q)
          ∂(Measure.pi fun _ => ν)
  | 0, N, hN, k, x, ψ, _ => by
    obtain rfl : N = R := by omega
    simp only [back, Fin.eta]
  | m + 1, N, hN, k, x, ψ, hψ => by
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨R + m, by omega⟩
    have hN' : N = R + m := by omega
    have hFm : Measurable fun Q : Fin (N + 1) → Y => F fun i => Q ⟨i, by omega⟩ :=
      hF.comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
    have hm : Measurable fun Q : Fin (N + 1) → Y =>
        pathW g φ k x Q * F (fun i => Q ⟨i, by omega⟩) * ψ (lastP x Q) :=
      ((measurable_pathW hg hφ k measurable_const measurable_id).mul hFm).mul
        (hψ.comp (measurable_lastP measurable_const measurable_id))
    rw [Unfold.lintegral_pi_snoc _ hm, back_add m 1 (k + R),
      ← lintegral_suffix hg hφ hF m hN' k x (measurable_back hg hφ hψ 1 _)]
    refine lintegral_congr fun Q => ?_
    change _ = _ * ∫⁻ η, g (k + R + m) (lastP x Q) η * (φ (k + R + m + 1) η * ψ η) ∂ν
    have hms : Measurable fun η => g (k + R + m) (lastP x Q) η * (φ (k + R + m + 1) η * ψ η) :=
      ((hg _).comp measurable_prodMk_left).mul ((hφ _).mul hψ)
    rw [← lintegral_const_mul _ hms]
    refine lintegral_congr fun z => ?_
    rw [pathW_snoc, lastP_snoc]
    have h1 : (fun i : Fin R => (Fin.snoc Q z : Fin (N + 1) → Y) ⟨i, by omega⟩) =
        fun i : Fin R => Q ⟨i, by omega⟩ := by
      funext i
      have h2 : (⟨i, by omega⟩ : Fin (N + 1)) = Fin.castSucc ⟨i, by omega⟩ := rfl
      rw [h2, Fin.snoc_castSucc]
    rw [h1, show k + R + m = k + N by omega]
    ring

/-- **The integral over a path** as an iterated integral. -/
theorem lintegral_path (hg : ∀ k, Measurable (Function.uncurry (g k)))
    (hφ : ∀ k, Measurable (φ k)) (hψ : Measurable ψ) (j k : ℕ) (x : Y) :
    ∫⁻ Q : Fin j → Y, pathW g φ k x Q * ψ (lastP x Q) ∂(Measure.pi fun _ => ν) =
      back ν g φ ψ j k x := by
  have h := lintegral_suffix (ν := ν) hg hφ (R := 0) (F := fun _ => 1) measurable_const j
    (N := j) (by omega) k x hψ
  simp only [mul_one] at h
  rw [h, Unfold.lintegral_pi_isEmpty _ _ Fin.elim0]
  simp [pathW, lastP]

end BoseGas2D.Gas.RareArms
