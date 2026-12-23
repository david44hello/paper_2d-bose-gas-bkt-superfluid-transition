-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitLowerSector
public import BoseGas2D.Gas.WaitLowerHeat
import BoseGas2D.Gas.FieldBoundBoxes

/-!
# The sums over the boxes and over the length of the waiting interval

The two free steps of the open leg are replaced by the amplitudes of the boxes, and the bounds for all
lengths of the waiting interval are added.
-/

public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitLower

open Chessboard
open LoopBounds (pheat measurable_pheat)

variable {v : ℝ → ℝ≥0∞} {L h : ℝ} {m n k : ℕ}

theorem measurable_boxAmplitude (L : ℝ) (k : ℕ) (c : Fin 2 → ZMod k) (a : ℝ) :
    Measurable (boxAmplitude L k c a) := by
  classical
  unfold boxAmplitude
  exact Measurable.ite (FieldBound.measurableSet_boxOf L k {c}) measurable_const measurable_const

/-- The heat kernel as a sum over the boxes. -/
theorem pheat_le_sum_box {t t₀ : ℝ} (hL : 0 < L) (ht₀ : 0 < t₀) (htL : t₀ ≤ L ^ 2) (h1 : t₀ ≤ t)
    (h2 : t ≤ 2 * t₀) [NeZero k] (K : (Fin 2 → ZMod k) → ℝ) (hK : ∀ c, 0 < K c) (x x' : Plane) :
    pheat L t (x' - x) ≤ ∑ c : Fin 2 → ZMod k,
      ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k x) c) / K c) *
        boxAmplitude L k c (K c) x' := by
  refine le_trans ?_ (Finset.single_le_sum (fun c _ => zero_le) (Finset.mem_univ (boxOf L k x')))
  rw [boxAmplitude, ite_eq_left rfl, ← ENNReal.ofReal_mul (div_nonneg (boxWeight_nonneg ht₀) (hK _).le),
    div_mul_cancel₀ _ (hK _).ne']
  exact pheat_le_boxWeight hL ht₀ htL h1 h2 k x x'

/-- The heat kernel after one more step as a sum over the boxes. -/
theorem pheat_le_sum_startAmp {t t₀ : ℝ} (hL : 0 < L) (hh : 0 < h) (ht₀ : 0 < t₀) (htL : t₀ ≤ L ^ 2)
    (h1 : t₀ ≤ t) (h2 : t ≤ 2 * t₀) [NeZero k] (K : (Fin 2 → ZMod k) → ℝ) (hK : ∀ c, 0 < K c)
    (x q : Plane) :
    pheat L (t + h) (q - x) ≤ ∑ c : Fin 2 → ZMod k,
      ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k x) c) / K c) *
        startAmp L h (boxAmplitude L k c (K c)) q := by
  have hm : ∀ c : Fin 2 → ZMod k, Measurable fun y : Plane =>
      boxAmplitude L k c (K c) y * pheat L h (q - y) := fun c =>
    (measurable_boxAmplitude L k c (K c)).mul (by fun_prop)
  rw [← LoopBounds.lintegral_pheat_mul_pheat hL (ht₀.trans_le h1) hh]
  unfold startAmp
  simp_rw [← lintegral_const_mul _ (hm _)]
  rw [← lintegral_finsetSum _ fun c _ => (hm c).const_mul _]
  refine lintegral_mono fun y => ?_
  refine (mul_le_mul_left (pheat_le_sum_box hL ht₀ htL h1 h2 K hK x y) _).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc]

/-- The coefficient of a pair of boxes. -/
@[expose] noncomputable def coef (L t₀ : ℝ) (k : ℕ) (x y : Plane) (K₁ : ℝ)
    (K₂ : (Fin 2 → ZMod k) → (Fin 2 → ZMod k) → ℝ) (c c' : Fin 2 → ZMod k) : ℝ≥0∞ :=
  ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k y) c') / K₁) *
    ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k x) c) / K₂ c c')

/-- The open system with free ends as a sum over the pairs of boxes. -/
theorem phi_le_sum {t t₀ : ℝ} (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (ht₀ : 0 < t₀)
    (htL : t₀ ≤ L ^ 2) (h1 : t₀ ≤ t) (h2 : t + h ≤ 2 * t₀) [NeZero k] {K₁ : ℝ}
    {K₂ : (Fin 2 → ZMod k) → (Fin 2 → ZMod k) → ℝ} (hK₁ : 0 < K₁) (hK₂ : ∀ c c', 0 < K₂ c c')
    (x y : Plane) (π : Equiv.Perm (Fin (n + 1))) (M α : ℕ) :
    phi hv L h m π M α (fun q => pheat L (t + h) (y - q)) (fun q => pheat L (t + h) (q - x)) ≤
      ∑ c : Fin 2 → ZMod k, ∑ c' : Fin 2 → ZMod k, coef L t₀ k x y K₁ K₂ c c' *
        phi hv L h m π M α (boxAmplitude L k c' K₁)
          (startAmp L h (boxAmplitude L k c (K₂ c c'))) := by
  have hperm0 : Measurable fun Q : Fin (n + 1) → Plane => (Q ∘ ⇑π⁻¹) 0 :=
    (measurable_pi_apply 0).comp (measurable_comp_perm π⁻¹)
  have hm : ∀ c c' : Fin 2 → ZMod k, Measurable fun z : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) =>
      startAmp L h (boxAmplitude L k c (K₂ c c')) (z.1 0) *
        boxAmplitude L k c' K₁ ((z.2 ∘ ⇑π⁻¹) 0) * midW hv L h m π M α z := fun c c' =>
    (((measurable_startAmp L h (measurable_boxAmplitude L k c _)).comp
      ((measurable_pi_apply 0).comp measurable_fst)).mul
        ((measurable_boxAmplitude L k c' K₁).comp (hperm0.comp measurable_snd))).mul
          (measurable_midW hv L h m π M α)
  unfold phi
  simp_rw [← lintegral_const_mul _ (hm _ _)]
  simp_rw [← lintegral_finsetSum _ fun c' _ => (hm _ c').const_mul _]
  rw [← lintegral_finsetSum _ fun c _ => Finset.measurable_fun_sum _ fun c' _ =>
    (hm c c').const_mul _]
  refine lintegral_mono fun z => ?_
  set q := z.1 0
  set q' := (z.2 ∘ ⇑π⁻¹) 0
  set w := midW hv L h m π M α z
  have h3 : pheat L (t + h) (y - q') ≤ ∑ c' : Fin 2 → ZMod k,
      ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k y) c') / K₁) *
        boxAmplitude L k c' K₁ q' := by
    rw [LoopBounds.pheat_sub_comm]
    exact pheat_le_sum_box hL ht₀ htL (by linarith) h2 (fun _ => K₁) (fun _ => hK₁) y q'
  have h4 : ∀ c' : Fin 2 → ZMod k, pheat L (t + h) (q - x) ≤ ∑ c : Fin 2 → ZMod k,
      ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k x) c) / K₂ c c') *
        startAmp L h (boxAmplitude L k c (K₂ c c')) q := fun c' =>
    pheat_le_sum_startAmp hL hh ht₀ htL h1 (by linarith) (fun c => K₂ c c') (fun c => hK₂ c c') x q
  calc pheat L (t + h) (q - x) * pheat L (t + h) (y - q') * w
      ≤ pheat L (t + h) (q - x) * (∑ c' : Fin 2 → ZMod k,
          ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k y) c') / K₁) *
            boxAmplitude L k c' K₁ q') * w := by gcongr
    _ = ∑ c' : Fin 2 → ZMod k, pheat L (t + h) (q - x) *
          (ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k y) c') / K₁) *
            boxAmplitude L k c' K₁ q' * w) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c' _ => by ring
    _ ≤ ∑ c' : Fin 2 → ZMod k, (∑ c : Fin 2 → ZMod k,
          ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k x) c) / K₂ c c') *
            startAmp L h (boxAmplitude L k c (K₂ c c')) q) *
          (ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k y) c') / K₁) *
            boxAmplitude L k c' K₁ q' * w) :=
        Finset.sum_le_sum fun c' _ => mul_le_mul_left (h4 c') _
    _ = _ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        rw [coef]
        ring

/-- The index of the length `2 (e + 2) - 1` of the waiting interval. -/
@[expose] def len (e : ℕ) : ℕ := e + (e + 1) + 1

theorem len_injective : Function.Injective len := fun e e' h => by
  simp only [len] at h
  omega

/-- **The bound before the constants are collected.** `t₀ = a₀ h`, and there are `j + 1` steps. -/
theorem sum_open_le (hv : Measurable v) {T E : ℝ} (hL : 0 < L) (hT : 0 < T) (hE : 0 ≤ E) {j a₀ : ℕ}
    (hh : h = 1 / T / (j + 1)) (ha₀ : 1 ≤ a₀) (hj : 8 * a₀ ≤ j + 1) (htL : a₀ * h ≤ L ^ 2) [NeZero k]
    {K₁ : ℝ} {K₂ : (Fin 2 → ZMod k) → (Fin 2 → ZMod k) → ℝ} (hK₁ : 0 < K₁)
    (hK₂ : ∀ c c', 0 < K₂ c c') (x y : Plane) :
    ENNReal.ofReal (a₀ * ((j + 1) / 2 * Real.exp (-(4 * (a₀ * h) * E)))) * gridOpen v L T m j n x y ≤
      ∑ c : Fin 2 → ZMod k, ∑ c' : Fin 2 → ZMod k, coef L (a₀ * h) k x y K₁ K₂ c c' *
        waitTrace v L h (Real.exp (-h * E)) (boxAmplitude L k c' K₁) (boxAmplitude L k c (K₂ c c'))
          m (n + 1) j := by
  have hh0 : 0 < h := by rw [hh]; positivity
  have ha : (1 : ℝ) ≤ a₀ := by exact_mod_cast ha₀
  have hjr : 8 * (a₀ : ℝ) ≤ j + 1 := by exact_mod_cast hj
  have ht₀ : 0 < a₀ * h := by positivity
  set I := Finset.Ico (a₀ - 1) (2 * a₀ - 1) with hI
  have hcard : I.card = a₀ := by rw [hI, Nat.card_Ico]; omega
  set M : ℕ → ℕ := fun α => j - α - 2 with hMdef
  have hM : ∀ e ∈ I, M (len e) + len e + 2 = j := by
    intro e he
    rw [hI, Finset.mem_Ico] at he
    simp only [hMdef, len]
    omega
  have D : ∀ c c' : Fin 2 → ZMod k,
      StepData v L h (boxAmplitude L k c' K₁) (boxAmplitude L k c (K₂ c c')) := fun c c' =>
    ⟨hv, hL, hh0, measurable_boxAmplitude L k c' K₁, measurable_boxAmplitude L k c _⟩
  -- the open system with the amplitudes of the boxes
  set X : ℕ → (Fin 2 → ZMod k) → (Fin 2 → ZMod k) → ℝ≥0∞ := fun e c c' => (n ! : ℝ≥0∞)⁻¹ *
    ∑ π : Equiv.Perm (Fin (n + 1)), phi hv L h m π (M (len e)) (len e) (boxAmplitude L k c' K₁)
      (startAmp L h (boxAmplitude L k c (K₂ c c'))) with hX
  have hA : ∀ e ∈ I, gridOpen v L T m j n x y ≤ ∑ c : Fin 2 → ZMod k, ∑ c' : Fin 2 → ZMod k,
      coef L (a₀ * h) k x y K₁ K₂ c c' * X e c c' := by
    intro e he
    have h1 := hM e he
    rw [hI, Finset.mem_Ico] at he
    have he1 : (a₀ : ℝ) ≤ e + 1 := by exact_mod_cast (by omega : a₀ ≤ e + 1)
    have he2 : (e : ℝ) + 2 ≤ 2 * a₀ := by exact_mod_cast (by omega : e + 2 ≤ 2 * a₀)
    have h2 : j = (e + 1) + (M (len e) + (e + 1) + 1) + 1 := by
      simp only [len] at h1 ⊢
      omega
    have h3 : ∀ π : Equiv.Perm (Fin (n + 1)),
        ∫⁻ X, (kp (gk hv L h m (n + 1)) j).1 (Fin.cons x X : Fin (n + 1) → Plane)
          ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π) ∂confM L n ≤
        ∑ c : Fin 2 → ZMod k, ∑ c' : Fin 2 → ZMod k, coef L (a₀ * h) k x y K₁ K₂ c c' *
          phi hv L h m π (M (len e)) (len e) (boxAmplitude L k c' K₁)
            (startAmp L h (boxAmplitude L k c (K₂ c c'))) := by
      intro π
      have h4 := lintegral_open_le (m := m) hv hL hh0 π (M (len e)) e x y
      rw [← h2] at h4
      refine h4.trans ?_
      rw [show ((e : ℝ) + 2) * h = (e + 1) * h + h by ring]
      refine phi_le_sum hv hL hh0 ht₀ htL ?_ ?_ hK₁ hK₂ x y π _ _
      · exact mul_le_mul_of_nonneg_right he1 hh0.le
      · have h5 := mul_le_mul_of_nonneg_right he2 hh0.le
        linarith
    rw [gridOpen_eq hv hL hT, ← hh]
    refine (mul_le_mul_right (Finset.sum_le_sum fun π _ => h3 π) _).trans (le_of_eq ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
  -- the system with one waiting interval
  have hB : ∀ c c' : Fin 2 → ZMod k,
      ENNReal.ofReal ((j + 1) / 2 * Real.exp (-(4 * (a₀ * h) * E))) * ∑ e ∈ I, X e c c' ≤
        waitTrace v L h (Real.exp (-h * E)) (boxAmplitude L k c' K₁) (boxAmplitude L k c (K₂ c c'))
          m (n + 1) j := by
    intro c c'
    have h1 := le_waitTrace (D c c') (Real.exp (-h * E)) m n j (I.image len) M (by
      intro α hα
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hα
      exact hM e he)
    rw [Finset.sum_image fun e _ e' _ hee => len_injective hee] at h1
    refine le_trans ?_ h1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    suffices hs : ENNReal.ofReal ((j + 1) / 2 * Real.exp (-(4 * (a₀ * h) * E))) ≤
        ((M (len e) + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-h * E)) ^ (len e + 1) from
      (mul_le_mul_left hs (X e c c')).trans (le_of_eq (mul_assoc _ _ _))
    have h2 := hM e he
    rw [hI, Finset.mem_Ico] at he
    have h3 : j + 1 ≤ 2 * (M (len e) + 1) := by
      simp only [len] at h2 ⊢
      omega
    have h4 : len e + 1 ≤ 4 * a₀ := by
      simp only [len]
      omega
    have h3r : ((j : ℝ) + 1) / 2 ≤ ((M (len e) + 1 : ℕ) : ℝ) := by
      have : ((j + 1 : ℕ) : ℝ) ≤ ((2 * (M (len e) + 1) : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at this ⊢
      linarith
    have h4r : ((len e + 1 : ℕ) : ℝ) ≤ 4 * a₀ := by exact_mod_cast h4
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul h3r (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (Nat.cast_nonneg _))
    have h5 := mul_le_mul_of_nonneg_right h4r (mul_nonneg hh0.le hE)
    linarith
  -- the sum over the lengths
  have hsum : (a₀ : ℝ≥0∞) * gridOpen v L T m j n x y ≤ ∑ c : Fin 2 → ZMod k, ∑ c' : Fin 2 → ZMod k,
      coef L (a₀ * h) k x y K₁ K₂ c c' * ∑ e ∈ I, X e c c' := by
    calc (a₀ : ℝ≥0∞) * gridOpen v L T m j n x y = ∑ _e ∈ I, gridOpen v L T m j n x y := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hA
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c' _ => (Finset.mul_sum _ _ _).symm
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_right_comm, mul_comm]
  refine (mul_le_mul_right hsum _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c' _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (hB c c') _

end BoseGas2D.Gas.WaitLower
