-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ReserveCount
public import BoseGas2D.Gas.ReserveLoss

/-!
# A small loss implies the tests of a middle point
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

open Choice

/-- The bounds for one obstacle and for the escape from the ball, at fixed scales. -/
structure IsContactScale (ρ ε L h c₀ C₀ R C₁ e : ℝ) (k j' : ℕ) : Prop where
  density : 0 < ρ
  density_lt : ρ < 1
  side : 0 < L
  step : 0 < h
  boxes : 1000 ≤ k
  range : R ≤ L / k
  const : 0 < C₁
  escape_nonneg : 0 ≤ e
  contact : ∀ (a z : Plane) (l : Fin (j' + 2) → Plane), ‖z - a‖ ≤ 6 * (L / k) →
    IsRegularArm ρ ε c₀ C₀ h l → guardRadius ρ < torusNorm L (a - l 0) →
      guardRadius ρ < torusNorm L (z - l (Fin.last _)) →
        armIntegral h a z ({w | Confined (10 * (L / k)) w ∧ Contact L R w fun i => l i.castSucc}.indicator 1) ≤
          ENNReal.ofReal (heat ((j' + 1) * h) (z - a) *
            (C₁ / Real.log (1 / ρ) * occupation ρ ε L h C₁ a z l + ρ ^ 4))
  escape : ∀ a z : Plane, ‖z - a‖ ≤ 6 * (L / k) →
    armIntegral h a z ({w : Fin (j' + 1) → Plane | ¬Confined (10 * (L / k)) w}.indicator 1) ≤
      ENNReal.ofReal (e * heat ((j' + 1) * h) (z - a))

section

variable {v : ℝ → ℝ≥0∞} {ρ ε L h c₀ C₀ R C₁ e : ℝ} {k n j' : ℕ} [NeZero k]

theorem IsContactScale.side_pos (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') : 0 < L / k :=
  div_pos H.side (by exact_mod_cast NeZero.pos k)

theorem IsContactScale.log_pos (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') :
    0 < Real.log (1 / ρ) :=
  Real.log_pos ((one_lt_div H.density).2 H.density_lt)

/-- The obstacles that visit the neighbourhood of the box `x`. -/
def visitors (L : ℝ) {k : ℕ} [NeZero k] {n j' : ℕ} (P : Fin n → Fin (j' + 1) → Plane) (f : Fin n → Plane)
    (x : Fin 2 → ZMod k) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun i => Visits L 150 x (withEnd (P i) (f i))

/-- One arm of the leg `i` with a small loss. -/
theorem arm_passes (hv : IsRepulsive v) (hR : ∀ r, R < r → v r = 0)
    (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (m : ℕ) (c : Fin n → Fin (j' + 1) → Plane)
    (f : Fin n → Plane) (x : Fin 2 → ZMod k) (i : Fin n) (a z : Plane)
    (hreg : ∀ i', Visits L 150 x (withEnd (c i') (f i')) → IsRegularArm ρ ε c₀ C₀ h (withEnd (c i') (f i')))
    (ha : ∃ p : Plane, boxOf L k p = x ∧ ‖a - p‖ ≤ 6 * (L / k)) (haz : ‖z - a‖ ≤ 6 * (L / k))
    (hsa : ∀ i', i' ≠ i → guardRadius ρ < torusNorm L (a - c i' 0))
    (hsz : ∀ i', i' ≠ i → guardRadius ρ < torusNorm L (z - f i'))
    (hloss : e + ∑ i' ∈ visitors L c f x, (C₁ / Real.log (1 / ρ) *
      occupation ρ ε L h C₁ a z (withEnd (c i') (f i')) + ρ ^ 4) ≤ 1 / 2) :
    ENNReal.ofReal (heat ((j' + 1) * h) (z - a) / 2) ≤
      armKernel v L h m (L / k) (Finset.univ.erase i) c a z := by
  have hs := H.side_pos
  have hρ := H.density
  have hC := H.const
  have hℓ := H.log_pos
  refine armKernel_ge hv.measurable hR H.step m _ (visitors L c f x) c a z ?_ H.escape_nonneg
    (κ := fun i' => C₁ / Real.log (1 / ρ) * occupation ρ ε L h C₁ a z (withEnd (c i') (f i')) + ρ ^ 4)
    (fun i' => ?_) (H.escape a z haz) ?_ hloss
  · intro i' _ hi'V w hwa hw hcontact
    refine hi'V ?_
    obtain ⟨p, hp, hap⟩ := ha
    obtain ⟨k', hk'⟩ := hcontact
    simp only [visitors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨k'.castSucc, ?_⟩
    rw [withEnd_castSucc]
    have h1 : torusNorm L (c i' k' - p) < (18 : ℕ) * (L / k) := by
      calc torusNorm L (c i' k' - p) = torusNorm L ((c i' k' - w k') + ((w k' - w 0) + (a - p))) := by
            rw [hwa]; congr 1; abel
        _ ≤ torusNorm L (c i' k' - w k') + ‖(w k' - w 0) + (a - p)‖ := torusNorm_triangle _ _ _
        _ ≤ L / k + (10 * (L / k) + 6 * (L / k)) := by
            rw [torusNorm_sub_comm]
            refine add_le_add (hk'.trans H.range) ((norm_add_le _ _).trans (add_le_add (hw k') hap))
        _ < _ := by push_cast; linarith
    have h2 := mem_boxNear_of_norm H.side (r := 0) (x := x) (by rw [hp]; exact self_mem_boxNear 0 x) h1
    exact Removal.boxNear_mono (by norm_num) _ h2
  · have := occupation_nonneg ρ ε L h C₁ a z (withEnd (c i') (f i'))
    positivity
  · intro i' hi' hi'V
    have h1 : i' ≠ i := Finset.ne_of_mem_erase hi'
    simp only [visitors, Finset.mem_filter, Finset.mem_univ, true_and] at hi'V
    have h2 := H.contact a z (withEnd (c i') (f i')) haz (hreg i' hi'V)
      (by rw [withEnd_zero]; exact hsa i' h1) (by rw [withEnd_last]; exact hsz i' h1)
    simp only [withEnd_castSucc] at h2
    exact h2

/-- The bound for the loss of both arms of the leg `i` with the middle point `z`. -/
def loss (ρ ε L h C₁ e : ℝ) {k : ℕ} [NeZero k] {n j' : ℕ} (P Q : Fin n → Fin (j' + 1) → Plane)
    (b : Fin n → Plane) (x : Fin 2 → ZMod k) (i : Fin n) (z : Plane) : ℝ :=
  2 * e + (((visitors L P (fun i => Q i 0) x).card + (visitors L Q b x).card : ℕ) : ℝ) * ρ ^ 4 +
    C₁ / Real.log (1 / ρ) *
      (∑ l ∈ visitors L P (fun i => Q i 0) x, occupation ρ ε L h C₁ (P i 0) z (withEnd (P l) (Q l 0)) +
        ∑ l ∈ visitors L Q b x, occupation ρ ε L h C₁ z (b i) (withEnd (Q l) (b l)))

theorem loss_nonneg (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (P Q : Fin n → Fin (j' + 1) → Plane)
    (b : Fin n → Plane) (x : Fin 2 → ZMod k) (i : Fin n) (z : Plane) :
    0 ≤ loss ρ ε L h C₁ e P Q b x i z := by
  have hρ := H.density
  have hC := H.const
  have hℓ := H.log_pos
  have he := H.escape_nonneg
  have h1 := Finset.sum_nonneg fun l (_ : l ∈ visitors L P (fun i => Q i 0) x) =>
    occupation_nonneg ρ ε L h C₁ (P i 0) z (withEnd (P l) (Q l 0))
  have h2 := Finset.sum_nonneg fun l (_ : l ∈ visitors L Q b x) =>
    occupation_nonneg ρ ε L h C₁ z (b i) (withEnd (Q l) (b l))
  unfold loss
  positivity

/-- **Tests.** A middle point with a small loss passes the tests. -/
theorem passesTests_of_loss (hv : IsRepulsive v) (hR : ∀ r, R < r → v r = 0)
    (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (m : ℕ) {P Q : Fin n → Fin (j' + 1) → Plane}
    {b : Fin n → Plane} {x : Fin 2 → ZMod k} {i : Fin n} {r d : ℝ} (hr : guardRadius ρ ≤ r)
    (hi : IsCandidate L r d P Q b x i)
    (hreg : ∀ i', Visits L 150 x (withEnd (P i') (Q i' 0)) →
      IsRegularArm ρ ε c₀ C₀ h (withEnd (P i') (Q i' 0)))
    (hreg' : ∀ i', Visits L 150 x (withEnd (Q i') (b i')) →
      IsRegularArm ρ ε c₀ C₀ h (withEnd (Q i') (b i')))
    {z : Plane} (h1 : ‖z - P i 0‖ ≤ 6 * (L / k)) (h2 : ‖b i - z‖ ≤ 6 * (L / k))
    (hsep : ∀ i', i' ≠ i → guardRadius ρ < torusNorm L (z - Q i' 0))
    (hloss : loss ρ ε L h C₁ e P Q b x i z ≤ 1 / 2) :
    PassesTests v L h m (L / k) (guardRadius ρ) P Q b (Finset.univ.erase i) i z := by
  have hs := H.side_pos
  have hρ := H.density
  have hC := H.const
  have hℓ := H.log_pos
  have he := H.escape_nonneg
  have h3 := Finset.sum_nonneg fun l (_ : l ∈ visitors L P (fun i => Q i 0) x) =>
    occupation_nonneg ρ ε L h C₁ (P i 0) z (withEnd (P l) (Q l 0))
  have h4 := Finset.sum_nonneg fun l (_ : l ∈ visitors L Q b x) =>
    occupation_nonneg ρ ε L h C₁ z (b i) (withEnd (Q l) (b l))
  have h5 : 0 < ρ ^ 4 := by positivity
  have hκ : 0 < C₁ / Real.log (1 / ρ) := by positivity
  unfold loss at hloss
  push_cast at hloss
  refine ⟨h1, h2, fun i' hi' => hsep i' (Finset.ne_of_mem_erase hi'), ?_, ?_⟩
  · refine arm_passes hv hR H m P (fun i => Q i 0) x i (P i 0) z hreg
      ⟨P i 0, hi.box, by rw [sub_self, norm_zero]; positivity⟩ h1
      (fun i' hi' => hr.trans_lt (hi.isolated_first i' hi')) hsep ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h6 : 0 ≤ ((visitors L Q b x).card : ℝ) * ρ ^ 4 := by positivity
    have h7 := mul_nonneg hκ.le h4
    rw [mul_add] at hloss
    linarith
  · refine arm_passes hv hR H m Q b x i z (b i) hreg' ⟨P i 0, hi.box, h1⟩ h2 hsep
      (fun i' hi' => hr.trans_lt (hi.isolated_last i' hi')) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h6 : 0 ≤ ((visitors L P (fun i => Q i 0) x).card : ℝ) * ρ ^ 4 := by positivity
    have h7 := mul_nonneg hκ.le h3
    rw [mul_add] at hloss
    linarith

end

end BoseGas2D.Gas.Reserve
