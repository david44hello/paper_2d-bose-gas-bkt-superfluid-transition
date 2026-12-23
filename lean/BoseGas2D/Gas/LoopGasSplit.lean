-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopDefs
import BoseGas2D.Gas.CycleSum

/-!
# Integrals over all particles, sorted by the loop through one particle
-/

public section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas

variable {S : Type*}

/-! ### The weight of the links -/

/-- Relabelling the particles of a permutation. -/
theorem links_permCongr {ι κ : Type} [Fintype ι] [Fintype κ] (M : S → S → ℝ≥0∞) (e : ι ≃ κ)
    (π : Equiv.Perm ι) (w : κ → S) : links M (e.permCongr π) w = links M π (w ∘ e) := by
  unfold links
  refine (Equiv.prod_comp e _).symm.trans ?_
  simp [Equiv.permCongr_apply]

/-- The links of two separate groups of particles. -/
theorem links_sumCongr {ι κ : Type} [Fintype ι] [Fintype κ] (M : S → S → ℝ≥0∞)
    (π : Equiv.Perm ι) (σ : Equiv.Perm κ) (u : ι → S) (v : κ → S) :
    links M (Equiv.sumCongr π σ) (Sum.elim u v) = links M π u * links M σ v := by
  simp [links, Fintype.prod_sum_type]

variable [MeasurableSpace S]

theorem measurable_links {ι : Type} [Fintype ι] {M : S → S → ℝ≥0∞}
    (hM : Measurable (Function.uncurry M)) (π : Equiv.Perm ι) :
    Measurable (fun w : ι → S => links M π w) := by
  unfold links
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  exact hM.comp (f := fun w : ι → S => (w i, w (π i)))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (π i)))

/-! ### Integrals over products -/

variable {ν : Measure S} [SigmaFinite ν]

/-- The integral over the paths of all particles does not see the labels. -/
theorem lintegral_comp_relabel {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (h : (ι → S) → ℝ≥0∞) :
    ∫⁻ w : κ → S, h (w ∘ e) ∂(Measure.pi fun _ => ν) =
      ∫⁻ v : ι → S, h v ∂(Measure.pi fun _ => ν) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : κ => ν) e
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun v => ?_
  congr 1
  ext i
  exact Equiv.piCongrLeft_apply_apply (fun _ : κ => S) e v i

/-- Fubini's theorem for two groups of particles. -/
theorem lintegral_sum_type {ι κ : Type} [Fintype ι] [Fintype κ] {h : (ι ⊕ κ → S) → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ w, h w ∂(Measure.pi fun _ : ι ⊕ κ => ν) =
      ∫⁻ v, ∫⁻ u, h (Sum.elim u v) ∂(Measure.pi fun _ : ι => ν) ∂(Measure.pi fun _ : κ => ν) := by
  have hmp := measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ => ν)
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine (lintegral_prod_symm _ (hh.comp (MeasurableEquiv.measurable _)).aemeasurable).trans ?_
  refine lintegral_congr fun v => lintegral_congr fun u => ?_
  refine congrArg h (funext fun i => ?_)
  cases i <;> rfl

/-! ### Sorting by the loop through one particle -/

/-- The weight of a permutation, integrated over all paths, for a weight `G` of the paths. -/
theorem lintegral_links_permCongr {M : S → S → ℝ≥0∞}
    {G : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (ι → S) → ℝ≥0∞}
    (hG : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
      (w : κ → S), G ι (w ∘ e) = G κ w)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (π : Equiv.Perm ι) :
    ∫⁻ w : κ → S, links M (e.permCongr π) w * G κ w ∂(Measure.pi fun _ => ν) =
      ∫⁻ w : ι → S, links M π w * G ι w ∂(Measure.pi fun _ => ν) := by
  rw [← lintegral_comp_relabel e]
  refine lintegral_congr fun w => ?_
  rw [links_permCongr, hG]

/-- The factors that count the ways to choose the other particles of the loop. -/
theorem factorial_mul_descFactorial_cast {m j : ℕ} (hj : j ≤ m) :
    ((m + 1 : ℕ) : ℝ≥0∞) * (((m + 1)! : ℕ) : ℝ≥0∞)⁻¹ * (m.descFactorial j : ℝ≥0∞) =
      (((m - j)! : ℕ) : ℝ≥0∞)⁻¹ := by
  have h1 : (((m - j)! : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : (((m + 1)! : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (((m + 1)! : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  have key : ((m + 1 : ℕ) : ℝ≥0∞) * (m.descFactorial j : ℝ≥0∞) * (((m - j)! : ℕ) : ℝ≥0∞) =
      (((m + 1)! : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.factorial_succ, ← Nat.factorial_mul_descFactorial hj]
    congr 1
    ring
  calc _ = (((m + 1)! : ℕ) : ℝ≥0∞)⁻¹ * (((m + 1 : ℕ) : ℝ≥0∞) * (m.descFactorial j : ℝ≥0∞) *
        (((m - j)! : ℕ) : ℝ≥0∞)) := by ring
    _ = 1 := by rw [key, ENNReal.inv_mul_cancel h2 h3]

/-- An integral over `n` particles, sorted by the length `k` of the loop through one of them. The
paths of this loop are integrated first. -/
theorem sorted_by_loop {M : S → S → ℝ≥0∞} (hM : Measurable (Function.uncurry M))
    (G : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (ι → S) → ℝ≥0∞)
    (hGm : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Measurable (G ι))
    (hG : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
      (w : κ → S), G ι (w ∘ e) = G κ w) (n : ℕ) :
    (n : ℝ≥0∞) * ((n ! : ℝ≥0∞)⁻¹ * ∫⁻ w : Fin n → S, (∑ π : Equiv.Perm (Fin n), links M π w) *
        G (Fin n) w ∂(Measure.pi fun _ => ν)) =
      ∑ k ∈ Finset.Icc 1 n, ((n - k)! : ℝ≥0∞)⁻¹ * ∫⁻ v : Fin (n - k) → S,
        (∑ σ : Equiv.Perm (Fin (n - k)), links M σ v) *
          ∫⁻ u : Fin k → S, links M (finRotate k) u * G (Fin k ⊕ Fin (n - k)) (Sum.elim u v)
            ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν) := by
  obtain _ | m := n
  · simp
  have hmeas : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι),
      Measurable fun w : ι → S => links M π w * G ι w := fun ι _ _ π =>
    (measurable_links hM π).mul (hGm ι)
  have hsum : ∫⁻ w : Fin (m + 1) → S, (∑ π : Equiv.Perm (Fin (m + 1)), links M π w) *
        G (Fin (m + 1)) w ∂(Measure.pi fun _ => ν) =
      ∑ π : Equiv.Perm (Fin (m + 1)), ∫⁻ w : Fin (m + 1) → S, links M π w * G (Fin (m + 1)) w
        ∂(Measure.pi fun _ => ν) := by
    rw [← lintegral_finset_sum _ fun π _ => hmeas _ π]
    exact lintegral_congr fun w => Finset.sum_mul _ _ _
  have hterm : ∀ k r : ℕ, ∑ σ : Equiv.Perm (Fin r), ∫⁻ w : Fin k ⊕ Fin r → S,
        links M (Equiv.sumCongr (finRotate k) σ) w * G (Fin k ⊕ Fin r) w
          ∂(Measure.pi fun _ => ν) =
      ∫⁻ v : Fin r → S, (∑ σ : Equiv.Perm (Fin r), links M σ v) *
          ∫⁻ u : Fin k → S, links M (finRotate k) u * G (Fin k ⊕ Fin r) (Sum.elim u v)
            ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν) := by
    intro k r
    have hel : Measurable fun p : (Fin r → S) × (Fin k → S) => (Sum.elim p.2 p.1 : _ → S) := by
      refine measurable_pi_iff.2 fun i => ?_
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_snd
      | inr i => exact (measurable_pi_apply i).comp measurable_fst
    have hin : Measurable fun p : (Fin r → S) × (Fin k → S) =>
        links M (finRotate k) p.2 * G (Fin k ⊕ Fin r) (Sum.elim p.2 p.1) :=
      ((measurable_links hM _).comp measurable_snd).mul ((hGm _).comp hel)
    have hin' : Measurable fun v : Fin r → S => ∫⁻ u : Fin k → S, links M (finRotate k) u *
        G (Fin k ⊕ Fin r) (Sum.elim u v) ∂(Measure.pi fun _ => ν) := hin.lintegral_prod_right'
    have hin2 : ∀ σ : Equiv.Perm (Fin r), Measurable fun v : Fin r → S => links M σ v *
        ∫⁻ u : Fin k → S, links M (finRotate k) u * G (Fin k ⊕ Fin r) (Sum.elim u v)
          ∂(Measure.pi fun _ => ν) := fun σ => (measurable_links hM σ).mul hin'
    simp_rw [Finset.sum_mul]
    rw [lintegral_finset_sum _ fun σ _ => hin2 σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [lintegral_sum_type (hmeas _ _)]
    refine lintegral_congr fun v => ?_
    have hin3 : Measurable fun u : Fin k → S => links M (finRotate k) u *
        G (Fin k ⊕ Fin r) (Sum.elim u v) := hin.comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hin3]
    refine lintegral_congr fun u => ?_
    rw [links_sumCongr]
    ring
  have hcyc := sum_perm_by_cycle (β := ℝ≥0∞)
    (fun ι _ _ _ π => ∫⁻ w : ι → S, links M π w * G ι w ∂(Measure.pi fun _ => ν))
    (fun ι κ _ _ _ _ e _ π => lintegral_links_permCongr hG e π) m
  rw [hsum, hcyc, Finset.mul_sum, Finset.mul_sum, Finset.range_eq_Ico,
    Finset.sum_Ico_eq_sum_range, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun j hj => ?_
  have hjm : j ≤ m := by
    have := Finset.mem_range.1 hj
    omega
  have e1 : m + 1 - (1 + j) = m - j := by omega
  rw [e1, Nat.zero_add, Nat.add_comm 1 j, hterm (j + 1) (m - j), nsmul_eq_mul,
    ← factorial_mul_descFactorial_cast hjm]
  ring

end BoseGas2D.Gas
