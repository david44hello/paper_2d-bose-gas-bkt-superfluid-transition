-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ReservePass

/-!
# The mean loss of the candidates

The loss at the realized middle point and the mean losses over the cells near the anchor, summed over
all candidates.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

open Choice

variable {ρ ε L h c₀ C₀ R C₁ e D r : ℝ} {k n j' : ℕ} [NeZero k]

/-- The part of the loss that does not depend on the arm. -/
def baseLoss (ρ e : ℝ) (N : ℕ) : ℝ := 2 * e + N * ρ ^ 4

/-- The bound for the sum over the candidates of the realized occupation of one obstacle. -/
def realBound (ρ ε C₁ D r δ : ℝ) : ℝ :=
  22 * Real.exp (D ^ 2 / C₁) * (1 + Real.log (δ / ρ ^ (-1 + ε)) + 4 * C₁ * δ / r ^ 2)

/-- The bound for the sum over `M` candidates of the integral over a cell. -/
def cellBound (ρ ε C₁ r δ s : ℝ) (M : ℕ) : ℝ :=
  s ^ 2 * (11 * (1 + Real.log (δ / ρ ^ (-1 + ε)) + 64 * C₁ * δ / r ^ 2)) + M * (104 * C₁ * δ)

/-- The number of all visiting arms. -/
def visitorCount (L : ℝ) {k : ℕ} [NeZero k] {n j' : ℕ} (P Q : Fin n → Fin (j' + 1) → Plane)
    (b : Fin n → Plane) (x : Fin 2 → ZMod k) : ℕ :=
  (visitors L P (fun i => Q i 0) x).card + (visitors L Q b x).card

variable {P Q : Fin n → Fin (j' + 1) → Plane} {b : Fin n → Plane} {x : Fin 2 → ZMod k}

theorem sum_loss_real (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (hD : 0 < D) (hr : 0 < r)
    (h1 : ρ ^ (-1 + ε) ≤ (j' + 1) * h) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, IsCandidate L r (D * √((j' + 1) * h)) P Q b x i) :
    ∑ i ∈ S, loss ρ ε L h C₁ e P Q b x i (Q i 0) ≤ S.card * baseLoss ρ e (visitorCount L P Q b x) +
      C₁ / Real.log (1 / ρ) * (visitorCount L P Q b x * realBound ρ ε C₁ D r ((j' + 1) * h)) := by
  have hC := H.const
  have hℓ := H.log_pos
  have hκ : 0 < C₁ / Real.log (1 / ρ) := by positivity
  unfold loss
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h2 : ∑ i ∈ S, ∑ l ∈ visitors L P (fun i => Q i 0) x,
      occupation ρ ε L h C₁ (P i 0) (Q i 0) (withEnd (P l) (Q l 0)) ≤
        (visitors L P (fun i => Q i 0) x).card * realBound ρ ε C₁ D r ((j' + 1) * h) := by
    rw [Finset.sum_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
    exact sum_occupation_short S H.density H.side H.step h1 hC hD hr (fun i => P i 0) (fun i => Q i 0)
      (fun i hi i' _ hne => ((hS i hi).isolated_first i' hne.symm).le)
      (fun i hi i' _ hne => ((hS i hi).isolated_middle i' hne.symm).le)
      (fun i hi => (hS i hi).middle) _
  have h3 : ∑ i ∈ S, ∑ l ∈ visitors L Q b x,
      occupation ρ ε L h C₁ (Q i 0) (b i) (withEnd (Q l) (b l)) ≤
        (visitors L Q b x).card * realBound ρ ε C₁ D r ((j' + 1) * h) := by
    rw [Finset.sum_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
    exact sum_occupation_short S H.density H.side H.step h1 hC hD hr (fun i => Q i 0) b
      (fun i hi i' _ hne => ((hS i hi).isolated_middle i' hne.symm).le)
      (fun i hi i' _ hne => ((hS i hi).isolated_last i' hne.symm).le)
      (fun i hi => (hS i hi).last) _
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((add_le_add h2 h3).trans (le_of_eq ?_)) hκ.le)
  unfold visitorCount
  push_cast
  ring

/-- The loss as a number in `[0,∞]`. -/
theorem ofReal_loss (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (i : Fin n) (z : Plane) :
    ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i z) =
      ENNReal.ofReal (baseLoss ρ e (visitorCount L P Q b x)) + ENNReal.ofReal (C₁ / Real.log (1 / ρ)) *
        ((∑ l ∈ visitors L P (fun i => Q i 0) x,
            ENNReal.ofReal (occupation ρ ε L h C₁ (P i 0) z (withEnd (P l) (Q l 0)))) +
          ∑ l ∈ visitors L Q b x,
            ENNReal.ofReal (occupation ρ ε L h C₁ (b i) z fun k => withEnd (Q l) (b l) k.rev)) := by
  have hρ := H.density
  have hC := H.const
  have hℓ := H.log_pos
  have he := H.escape_nonneg
  have h1 := Finset.sum_nonneg fun l (_ : l ∈ visitors L P (fun i => Q i 0) x) =>
    occupation_nonneg ρ ε L h C₁ (P i 0) z (withEnd (P l) (Q l 0))
  have h2 := Finset.sum_nonneg fun l (_ : l ∈ visitors L Q b x) =>
    occupation_nonneg ρ ε L h C₁ (b i) z fun k => withEnd (Q l) (b l) k.rev
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => occupation_nonneg ..,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => occupation_nonneg .., ← ENNReal.ofReal_add h1 h2,
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by unfold baseLoss; positivity) (by positivity)]
  unfold loss baseLoss visitorCount
  simp_rw [occupation_symm ρ ε L h C₁ z (b i)]

theorem measurable_occupation_end (ρ ε L h C₁ : ℝ) (a : Plane) (l : Fin (j' + 2) → Plane) :
    Measurable fun z => ENNReal.ofReal (occupation ρ ε L h C₁ a z l) := by
  have h1 : Measurable fun z => halfOcc (ρ ^ (-1 + ε)) L h C₁ a z l := by
    unfold halfOcc linePoint
    fun_prop
  have h2 : Measurable fun z => halfOcc (ρ ^ (-1 + ε)) L h C₁ z a fun k => l k.rev := by
    unfold halfOcc linePoint
    fun_prop
  simp_rw [occupation_eq]
  exact (h1.add h2).ennreal_ofReal

theorem measurable_ofReal_loss (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (i : Fin n) :
    Measurable fun z => ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i z) := by
  simp_rw [ofReal_loss H]
  have h1 : Measurable fun z => ∑ l ∈ visitors L P (fun i => Q i 0) x,
      ENNReal.ofReal (occupation ρ ε L h C₁ (P i 0) z (withEnd (P l) (Q l 0))) :=
    Finset.measurable_sum _ fun l _ => measurable_occupation_end ρ ε L h C₁ _ _
  have h2 : Measurable fun z => ∑ l ∈ visitors L Q b x,
      ENNReal.ofReal (occupation ρ ε L h C₁ (b i) z fun k => withEnd (Q l) (b l) k.rev) :=
    Finset.measurable_sum _ fun l _ => measurable_occupation_end ρ ε L h C₁ _ _
  exact measurable_const.add ((h1.add h2).const_mul _)

open Planar (Dir)

/-- The cells next to the anchor of the leg `i`. -/
def nextCell (s : ℝ) (p : Plane) (d : Dir) (c : Bool) : Fin 2 → ℤ := squareOf s p + cellStep d c

theorem exists_period_nextCell (hL : 0 < L) {p p' : Plane} (h : boxOf L k p = boxOf L k p') (d : Dir)
    (c : Bool) : ∃ u : Fin 2 → ℤ, corner (L / k) (nextCell (L / k) p d c) =
      corner (L / k) (nextCell (L / k) p' d c) + period L u ∧ ‖p - p' - period L u‖ ≤ 2 * (L / k) := by
  obtain ⟨u, h1, h2⟩ := exists_period_of_boxOf_eq hL h
  refine ⟨u, ?_, h2⟩
  unfold nextCell squareOf
  rw [corner_add, corner_add, h1]
  abel

theorem sum_loss_cell (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (hr : 0 < r)
    (h1 : ρ ^ (-1 + ε) ≤ (j' + 1) * h) {d : ℝ} (hd : d ≤ L / k / 4) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, IsCandidate L r d P Q b x i) (dd : Dir) (c : Bool) :
    ∑ i ∈ S, ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dd c),
        ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i z) ≤
      ENNReal.ofReal (S.card * (baseLoss ρ e (visitorCount L P Q b x) * (L / k) ^ 2) +
        C₁ / Real.log (1 / ρ) * (visitorCount L P Q b x *
          cellBound ρ ε C₁ r ((j' + 1) * h) (L / k) S.card)) := by
  have hρ := H.density
  have hC := H.const
  have hℓ := H.log_pos
  have he := H.escape_nonneg
  have hs := H.side_pos
  have hh := H.step
  have hL1 : 1000 * (L / k) ≤ L := by
    have h2 : (1000 : ℝ) ≤ k := by exact_mod_cast H.boxes
    have h3 : (k : ℝ) * (L / k) = L := by field_simp
    nlinarith
  have hκ : 0 < C₁ / Real.log (1 / ρ) := by positivity
  have ht : 0 < ρ ^ (-1 + ε) := Real.rpow_pos_of_pos hρ _
  have hlog : 0 ≤ Real.log ((j' + 1) * h / ρ ^ (-1 + ε)) := Real.log_nonneg ((one_le_div ht).2 h1)
  have hY : 0 ≤ cellBound ρ ε C₁ r ((j' + 1) * h) (L / k) S.card := by unfold cellBound; positivity
  have hB : 0 ≤ baseLoss ρ e (visitorCount L P Q b x) := by unfold baseLoss; positivity
  set Y := cellBound ρ ε C₁ r ((j' + 1) * h) (L / k) S.card with hYdef
  set V₁ := visitors L P (fun i => Q i 0) x with hV₁
  set V₂ := visitors L Q b x with hV₂
  have hbox : ∀ i ∈ S, ∀ i' ∈ S, boxOf L k (P i 0) = boxOf L k (P i' 0) := fun i hi i' hi' => by
    rw [(hS i hi).box, (hS i' hi').box]
  -- the first arms
  have h2 : ∀ l, ∑ i ∈ S, ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dd c),
      ENNReal.ofReal (occupation ρ ε L h C₁ (P i 0) z (withEnd (P l) (Q l 0))) ≤ ENNReal.ofReal Y :=
    fun l => sum_lintegral_occupation S hρ hs (by linarith) hh h1 hC hr (fun i => P i 0) _
      (fun i hi i' _ hne => ((hS i hi).isolated_first i' hne.symm).le)
      (fun i hi i' hi' => by
        obtain ⟨u, hu, hu'⟩ := exists_period_nextCell H.side (hbox i hi i' hi') dd c
        exact ⟨u, hu, hu'.trans (by linarith)⟩) _
  -- the second arms
  have h3 : ∀ l, ∑ i ∈ S, ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dd c),
      ENNReal.ofReal (occupation ρ ε L h C₁ (b i) z fun k => withEnd (Q l) (b l) k.rev) ≤
        ENNReal.ofReal Y :=
    fun l => sum_lintegral_occupation S hρ hs (by linarith) hh h1 hC hr b _
      (fun i hi i' _ hne => ((hS i hi).isolated_last i' hne.symm).le)
      (fun i hi i' hi' => by
        obtain ⟨u, hu, hu'⟩ := exists_period_nextCell H.side (hbox i hi i' hi') dd c
        refine ⟨u, hu, ?_⟩
        have g1 := (hS i hi).last
        have g2 := (hS i hi).middle
        have g3 := (hS i' hi').last
        have g4 := (hS i' hi').middle
        calc ‖b i - b i' - period L u‖ = ‖((P i 0 - P i' 0 - period L u) + ((b i - Q i 0) + (Q i 0 - P i 0))) -
              ((b i' - Q i' 0) + (Q i' 0 - P i' 0))‖ := by congr 1; abel
          _ ≤ (‖P i 0 - P i' 0 - period L u‖ + (‖b i - Q i 0‖ + ‖Q i 0 - P i 0‖)) +
              (‖b i' - Q i' 0‖ + ‖Q i' 0 - P i' 0‖) :=
            (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add le_rfl (norm_add_le _ _))) (norm_add_le _ _))
          _ ≤ L / 2 := by linarith) _
  have h4 : ∀ i, ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dd c),
      ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i z) =
        ENNReal.ofReal (baseLoss ρ e (visitorCount L P Q b x) * (L / k) ^ 2) +
          ENNReal.ofReal (C₁ / Real.log (1 / ρ)) *
            ((∑ l ∈ V₁, ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dd c),
                ENNReal.ofReal (occupation ρ ε L h C₁ (P i 0) z (withEnd (P l) (Q l 0)))) +
              ∑ l ∈ V₂, ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dd c),
                ENNReal.ofReal (occupation ρ ε L h C₁ (b i) z fun k => withEnd (Q l) (b l) k.rev)) := by
    intro i
    simp_rw [ofReal_loss H]
    rw [lintegral_add_left measurable_const, setLIntegral_const, volume_planeBox hs,
      ← ENNReal.ofReal_mul hB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (Finset.measurable_sum _ fun l _ => measurable_occupation_end ρ ε L h C₁ _ _),
      lintegral_finset_sum _ fun l _ => measurable_occupation_end ρ ε L h C₁ _ _,
      lintegral_finset_sum _ fun l _ => measurable_occupation_end ρ ε L h C₁ _ _]
  simp_rw [h4]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine add_le_add le_rfl (mul_le_mul_right ?_ _)
  rw [Finset.sum_comm, Finset.sum_comm (s := S) (t := V₂)]
  calc _ ≤ ∑ l ∈ V₁, ENNReal.ofReal Y + ∑ l ∈ V₂, ENNReal.ofReal Y :=
        add_le_add (Finset.sum_le_sum fun l _ => h2 l) (Finset.sum_le_sum fun l _ => h3 l)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul]
        unfold visitorCount
        push_cast
        rfl

/-- The sum of the realized loss and of the mean losses in the cells. -/
def totalLoss (ρ ε L h C₁ e : ℝ) {k : ℕ} [NeZero k] {n j' : ℕ} (P Q : Fin n → Fin (j' + 1) → Plane)
    (b : Fin n → Plane) (x : Fin 2 → ZMod k) (i : Fin n) : ℝ≥0∞ :=
  ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i (Q i 0)) +
    ∑ dc : Dir × Bool, ENNReal.ofReal (((L / k) ^ 2)⁻¹) *
      ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dc.1 dc.2),
        ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i z)

/-- **Mean loss.** -/
theorem sum_totalLoss_le (H : IsContactScale ρ ε L h c₀ C₀ R C₁ e k j') (hD : 0 < D) (hr : 0 < r)
    (h1 : ρ ^ (-1 + ε) ≤ (j' + 1) * h) (hd : D * √((j' + 1) * h) ≤ L / k / 4) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, IsCandidate L r (D * √((j' + 1) * h)) P Q b x i) :
    ∑ i ∈ S, totalLoss ρ ε L h C₁ e P Q b x i ≤
      ENNReal.ofReal (5 * (S.card * baseLoss ρ e (visitorCount L P Q b x)) +
        C₁ / Real.log (1 / ρ) * (visitorCount L P Q b x * (realBound ρ ε C₁ D r ((j' + 1) * h) +
          4 * (cellBound ρ ε C₁ r ((j' + 1) * h) (L / k) S.card / (L / k) ^ 2)))) := by
  have hρ := H.density
  have hC := H.const
  have hℓ := H.log_pos
  have he := H.escape_nonneg
  have hs := H.side_pos
  have hh := H.step
  have hκ : 0 < C₁ / Real.log (1 / ρ) := by positivity
  have ht : 0 < ρ ^ (-1 + ε) := Real.rpow_pos_of_pos hρ _
  have hlog : 0 ≤ Real.log ((j' + 1) * h / ρ ^ (-1 + ε)) := Real.log_nonneg ((one_le_div ht).2 h1)
  have hY : 0 ≤ cellBound ρ ε C₁ r ((j' + 1) * h) (L / k) S.card := by unfold cellBound; positivity
  have hX : 0 ≤ realBound ρ ε C₁ D r ((j' + 1) * h) := by unfold realBound; positivity
  have hB : 0 ≤ baseLoss ρ e (visitorCount L P Q b x) := by unfold baseLoss; positivity
  unfold totalLoss
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h2 : ∑ i ∈ S, ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i (Q i 0)) ≤
      ENNReal.ofReal (S.card * baseLoss ρ e (visitorCount L P Q b x) +
        C₁ / Real.log (1 / ρ) * (visitorCount L P Q b x * realBound ρ ε C₁ D r ((j' + 1) * h))) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => loss_nonneg H P Q b x i _]
    exact ENNReal.ofReal_le_ofReal (sum_loss_real H hD hr h1 S hS)
  set Z := S.card * (baseLoss ρ e (visitorCount L P Q b x) * (L / k) ^ 2) +
        C₁ / Real.log (1 / ρ) * (visitorCount L P Q b x *
          cellBound ρ ε C₁ r ((j' + 1) * h) (L / k) S.card) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have h3 : ∀ dc : Dir × Bool, ∑ i ∈ S, ENNReal.ofReal (((L / k) ^ 2)⁻¹) *
      ∫⁻ z in planeBox (L / k) (nextCell (L / k) (P i 0) dc.1 dc.2),
        ENNReal.ofReal (loss ρ ε L h C₁ e P Q b x i z) ≤ ENNReal.ofReal (((L / k) ^ 2)⁻¹ * Z) := by
    intro dc
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact sum_loss_cell H hr h1 hd S hS dc.1 dc.2
  have hcard : (Finset.univ : Finset (Dir × Bool)).card = 4 := by decide
  refine (add_le_add h2 (Finset.sum_le_sum fun dc _ => h3 dc)).trans ?_
  rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hZ]
  have hs' := hs.ne'
  generalize L / (k : ℝ) = s at hs' ⊢
  push_cast
  field_simp
  ring

end BoseGas2D.Gas.Reserve
