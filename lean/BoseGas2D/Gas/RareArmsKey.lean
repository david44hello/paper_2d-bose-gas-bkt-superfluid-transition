-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsWindow
public import BoseGas2D.Gas.RareArmsConf

/-!
# One tested particle and one particle with mixing

The integral over the paths of one particle in the field of the others, with a tested part, is at most
the integral over the paths of a particle that may wait in the states during a longer time.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open LoopBounds

variable {σ : Type} [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]

/-- Steps with mixing up to the time `K`, free steps later. -/
def windowStep (L h : ℝ) (G : σ → Plane → ℝ≥0∞) (c : σ → ℝ≥0∞) (K k : ℕ) (ξ η : Site σ) : ℝ≥0∞ :=
  if k < K then mixStep L h G c ξ η else freeStep L h ξ η

theorem measurable_windowStep {L h : ℝ} {G : σ → Plane → ℝ≥0∞} (hG : ∀ s, Measurable (G s))
    (c : σ → ℝ≥0∞) (K k : ℕ) : Measurable (Function.uncurry (windowStep L h G c K k)) := by
  unfold windowStep
  by_cases hk : k < K
  · simp only [hk, ite_true]; exact measurable_mixStep hG measurable_fst measurable_snd
  · simp only [hk, ite_false]; exact measurable_freeStep measurable_fst measurable_snd

section Recursion

variable {L h : ℝ} {G : σ → Plane → ℝ≥0∞} {c : σ → ℝ≥0∞} {K j : ℕ}
  {φ : ℕ → Site σ → ℝ≥0∞} {ψ : Site σ → ℝ≥0∞}

/-- The chain of the particle with mixing. -/
def siteBack (L h : ℝ) (G : σ → Plane → ℝ≥0∞) (c : σ → ℝ≥0∞) (K : ℕ) (φ : ℕ → Site σ → ℝ≥0∞)
    (ψ : Site σ → ℝ≥0∞) : ℕ → ℕ → Site σ → ℝ≥0∞ :=
  back (siteM L σ) (windowStep L h G c K) φ ψ

/-- The chain of the particle on the torus. -/
def torusBack (L h : ℝ) (φ : ℕ → Site σ → ℝ≥0∞) (Ψ : Plane → ℝ≥0∞) : ℕ → ℕ → Plane → ℝ≥0∞ :=
  back (volume.restrict (cell L)) (pheatS L h) (fun k x => φ k (Sum.inl x)) Ψ

theorem siteBack_succ (hG : ∀ s, Measurable (G s)) (hφ : ∀ k, Measurable (φ k)) (hψ : Measurable ψ)
    (hφ1 : ∀ k s, φ k (Sum.inr s) = 1) (m k : ℕ) (ξ : Site σ) :
    siteBack L h G c K φ ψ (m + 1) k ξ =
      (∫⁻ y in cell L, windowStep L h G c K k ξ (Sum.inl y) *
        (φ (k + 1) (Sum.inl y) * siteBack L h G c K φ ψ m (k + 1) (Sum.inl y))) +
        ∑ s, windowStep L h G c K k ξ (Sum.inr s) * siteBack L h G c K φ ψ m (k + 1) (Sum.inr s) := by
  refine (lintegral_siteM L (measurable_back_step (measurable_windowStep hG c K) hφ hψ m k ξ)).trans ?_
  simp_rw [hφ1, one_mul]
  rfl

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem torusBack_succ (Ψ : Plane → ℝ≥0∞) (m k : ℕ) (x : Plane) :
    torusBack L h φ Ψ (m + 1) k x = ∫⁻ y in cell L, pheat L h (y - x) *
      (φ (k + 1) (Sum.inl y) * torusBack L h φ Ψ m (k + 1) y) := rfl

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem measurable_torusBack (hφ : ∀ k, Measurable (φ k)) {Ψ : Plane → ℝ≥0∞} (hΨ : Measurable Ψ)
    (m k : ℕ) : Measurable (torusBack L h φ Ψ m k) :=
  measurable_back (measurable_pheatS L h) (fun k => (hφ k).comp measurable_inl) hΨ m k

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem pheat_le_windowStep (k : ℕ) (x y : Plane) :
    pheat L h (y - x) ≤ windowStep L h G c K k (Sum.inl x) (Sum.inl y) := by
  unfold windowStep
  split_ifs
  · rw [mixStep_inl_inl]; exact le_self_add
  · rw [freeStep_inl_inl]

/-- The part of the paths that never wait. -/
theorem torusBack_le (hG : ∀ s, Measurable (G s)) (hφ : ∀ k, Measurable (φ k)) (hψ : Measurable ψ)
    (hφ1 : ∀ k s, φ k (Sum.inr s) = 1) (m k : ℕ) (x : Plane) :
    torusBack L h φ (fun q => ψ (Sum.inl q)) m k x ≤ siteBack L h G c K φ ψ m k (Sum.inl x) := by
  induction m generalizing k x with
  | zero => exact le_rfl
  | succ m ih =>
    rw [torusBack_succ, siteBack_succ hG hφ hψ hφ1]
    refine le_add_right (lintegral_mono fun y => ?_)
    exact mul_le_mul' (pheat_le_windowStep k x y) (mul_le_mul_right (ih _ _) _)

/-- The weight for the return from the state `s` at the time `b`. -/
def returnW (L h : ℝ) (G : σ → Plane → ℝ≥0∞) (φ : ℕ → Site σ → ℝ≥0∞) (Ψ : Plane → ℝ≥0∞) (j : ℕ)
    (s : σ) (b : ℕ) : ℝ≥0∞ :=
  ∫⁻ y in cell L, G s y * (φ b (Sum.inl y) * torusBack L h φ Ψ (j - b) b y)

/-- The paths that begin in a state. -/
theorem returnW_le (hG : ∀ s, Measurable (G s)) (hφ : ∀ k, Measurable (φ k)) (hψ : Measurable ψ)
    (hφ1 : ∀ k s, φ k (Sum.inr s) = 1) (hK : K ≤ j) (s : σ) (m k : ℕ) (hk : k + m = j) :
    ∑ b ∈ Finset.Ioc k K, c s ^ (2 * (b - k) - 1) *
        returnW L h G φ (fun q => ψ (Sum.inl q)) j s b ≤ siteBack L h G c K φ ψ m k (Sum.inr s) := by
  induction m generalizing k with
  | zero =>
    rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact zero_le
  | succ m ih =>
    by_cases hkK : k < K
    · rw [siteBack_succ hG hφ hψ hφ1, ← Finset.insert_Ioc_succ_left_eq_Ioc hkK,
        Finset.sum_insert (by simp)]
      refine add_le_add ?_ ?_
      · have hr : Measurable fun y : Plane => G s y * (φ (k + 1) (Sum.inl y) *
            torusBack L h φ (fun q => ψ (Sum.inl q)) (j - (k + 1)) (k + 1) y) :=
          (hG s).mul (((hφ _).comp measurable_inl).mul
            (measurable_torusBack hφ (hψ.comp measurable_inl) _ _))
        have h1 : c s ^ (2 * (Order.succ k - k) - 1) * returnW L h G φ (fun q => ψ (Sum.inl q)) j s
            (Order.succ k) = ∫⁻ y in cell L, c s * (G s y * (φ (k + 1) (Sum.inl y) *
              torusBack L h φ (fun q => ψ (Sum.inl q)) (j - (k + 1)) (k + 1) y)) := by
          rw [lintegral_const_mul _ hr]
          simp [returnW]
        rw [h1]
        refine lintegral_mono fun y => ?_
        rw [← mul_assoc]
        refine mul_le_mul' ?_ (mul_le_mul_right ?_ _)
        · simp [windowStep, hkK]
        · rw [show j - (k + 1) = m by omega]
          exact torusBack_le hG hφ hψ hφ1 m (k + 1) y
      · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s))
        have h1 : windowStep L h G c K k (Sum.inr s) (Sum.inr s) = c s ^ 2 := by
          simp [windowStep, hkK]
        rw [h1]
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (ih (k + 1) (by omega)) _)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb' := Finset.mem_Ioc.1 hb
        have hb1 : k + 1 < b := hb'.1
        rw [← mul_assoc, ← pow_add]
        congr 2
        omega
    · rw [Finset.Ioc_eq_empty hkK, Finset.sum_empty]
      exact zero_le

/-- The weight for a change to a state after the time `a`. -/
def leaveW (L h : ℝ) (G : σ → Plane → ℝ≥0∞) (c : σ → ℝ≥0∞) (K : ℕ) (φ : ℕ → Site σ → ℝ≥0∞)
    (ψ : Site σ → ℝ≥0∞) (j a : ℕ) (q : Plane) : ℝ≥0∞ :=
  ∑ s, G s q * (c s * siteBack L h G c K φ ψ (j - (a + 1)) (a + 1) (Sum.inr s))

omit [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem measurable_leaveW' {G : σ → Plane → ℝ≥0∞} (hG : ∀ s, Measurable (G s)) (d : σ → ℝ≥0∞) :
    Measurable fun q => ∑ s, G s q * d s :=
  Finset.measurable_fun_sum _ fun s _ => (hG s).mul_const _

/-- The paths that begin on the torus. -/
theorem leaveW_le (hG : ∀ s, Measurable (G s)) (hφ : ∀ k, Measurable (φ k)) (hψ : Measurable ψ)
    (hφ1 : ∀ k s, φ k (Sum.inr s) = 1) (hK : K ≤ j) (m k : ℕ) (hk : k + m = j) (x : Plane) :
    torusBack L h φ (fun q => ψ (Sum.inl q)) m k x +
        ∑ a ∈ Finset.Ico k K, torusBack L h φ (leaveW L h G c K φ ψ j a) (a - k) k x ≤
      siteBack L h G c K φ ψ m k (Sum.inl x) := by
  induction m generalizing k x with
  | zero =>
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
    exact le_rfl
  | succ m ih =>
    by_cases hkK : k < K
    · have hlm : ∀ a, Measurable (leaveW L h G c K φ ψ j a) := fun a => measurable_leaveW' hG _
      have hTm : ∀ (Ψ : Plane → ℝ≥0∞) (_ : Measurable Ψ) (m' : ℕ), Measurable fun y : Plane =>
          pheat L h (y - x) * (φ (k + 1) (Sum.inl y) * torusBack L h φ Ψ m' (k + 1) y) :=
        fun Ψ hΨ m' => ((measurable_pheat L h).comp (measurable_id.sub_const x)).mul
          (((hφ _).comp measurable_inl).mul (measurable_torusBack hφ hΨ _ _))
      rw [siteBack_succ hG hφ hψ hφ1, Finset.sum_eq_sum_Ico_succ_bot hkK,
        add_left_comm, add_comm]
      refine add_le_add ?_ ?_
      · calc torusBack L h φ (fun q => ψ (Sum.inl q)) (m + 1) k x +
              ∑ a ∈ Finset.Ico (k + 1) K, torusBack L h φ (leaveW L h G c K φ ψ j a) (a - k) k x
            = ∫⁻ y in cell L, (pheat L h (y - x) * (φ (k + 1) (Sum.inl y) *
                torusBack L h φ (fun q => ψ (Sum.inl q)) m (k + 1) y) +
              ∑ a ∈ Finset.Ico (k + 1) K, pheat L h (y - x) * (φ (k + 1) (Sum.inl y) *
                torusBack L h φ (leaveW L h G c K φ ψ j a) (a - (k + 1)) (k + 1) y)) := by
              have hΨ : Measurable fun q : Plane => ψ (Sum.inl q) := hψ.comp measurable_inl
              rw [lintegral_add_left (hTm _ hΨ m),
                lintegral_finsetSum _ fun a _ => hTm _ (hlm a) _, torusBack_succ]
              congr 1
              refine Finset.sum_congr rfl fun a ha => ?_
              have ha' : k + 1 ≤ a := (Finset.mem_Ico.1 ha).1
              rw [show a - k = a - (k + 1) + 1 by omega, torusBack_succ]
          _ ≤ _ := by
              refine lintegral_mono fun y => ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
              exact mul_le_mul' (pheat_le_windowStep k x y)
                (mul_le_mul_right (ih (k + 1) (by omega) y) _)
      · rw [Nat.sub_self]
        change leaveW L h G c K φ ψ j k x ≤ _
        unfold leaveW
        refine Finset.sum_le_sum fun s _ => ?_
        rw [← mul_assoc, show j - (k + 1) = m by omega]
        refine mul_le_mul_left (le_of_eq ?_) _
        simp [windowStep, hkK]
    · rw [Finset.Ico_eq_empty hkK, Finset.sum_empty, add_zero]
      exact torusBack_le hG hφ hψ hφ1 (m + 1) k x

end Recursion

/-- **One tested particle.** The test concerns the times `2r, …, 2r + r₀`. -/
theorem tested_le_mixing {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {G : σ → Plane → ℝ≥0∞}
    (hG : ∀ s, Measurable (G s)) (hGp : ∀ s, Periodic L (G s)) {c : σ → ℝ≥0∞} (hc : ∀ s, c s ≤ 1)
    {K j r r₀ : ℕ} (hr : 0 < r) (hrK : 4 * r + r₀ ≤ K) (hKj : K ≤ j)
    {f : (Fin (r₀ + 1) → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hB : ∀ i i' : ℕ, r ≤ i → i ≤ 2 * r → r ≤ i' → i' ≤ 2 * r → ∀ F : Plane → ℝ≥0∞, Measurable F →
      Periodic L F → ∀ q, ∫⁻ x', bridgeIntegral h (i * h) (i' * h) r₀ f q x' * F x' ≤
        (r : ℝ≥0∞) ^ 2 * ∑ s, G s q * (c s ^ (2 * K) * ∫⁻ x' in cell L, G s x' * F x'))
    {φ : ℕ → Site σ → ℝ≥0∞} (hφ : ∀ k, Measurable (φ k)) (hφ1 : ∀ k ξ, φ k ξ ≤ 1)
    (hφs : ∀ k s, φ k (Sum.inr s) = 1) (hφp : ∀ k, Periodic L fun x => φ k (Sum.inl x))
    (x y : Plane) :
    ∫⁻ Q : Fin j → Plane, (∑' u, liftKernel L h u (Fin.cons x Q : Fin (j + 1) → Plane) fun _ => y) *
        (1 + f fun i => (Fin.cons x Q : Fin (j + 1) → Plane) ⟨2 * r + i, by omega⟩) *
          ∏ k : Fin j, φ (k + 1) (Sum.inl (Q k)) ≤
      ∫⁻ ζ : Fin j → Site σ, legProd (windowStep L h G c K)
        (Fin.cons (Sum.inl x) ζ : Fin (j + 1) → Site σ) (fun _ => Sum.inl y) *
          ∏ k : Fin j, φ (k + 1) (ζ k) ∂(Measure.pi fun _ => siteM L σ) := by
  set Φ : ℕ → Plane → ℝ≥0∞ := fun k x => φ k (Sum.inl x) with hΦdef
  have hΦ : ∀ k, Measurable (Φ k) := fun k => (hφ k).comp measurable_inl
  have hΦ1 : ∀ k x, Φ k x ≤ 1 := fun k x => hφ1 k _
  set ψ : Site σ → ℝ≥0∞ := fun η => freeStep L h η (Sum.inl y) with hψdef
  have hψ : Measurable ψ := measurable_freeStep measurable_id measurable_const
  set Ψ : Plane → ℝ≥0∞ := fun q => ψ (Sum.inl q) with hΨdef
  have hΨ : Measurable Ψ := hψ.comp measurable_inl
  have hΨv : ∀ q, Ψ q = pheat L h (y - q) := fun q => freeStep_inl_inl L h q y
  have hΨp : Periodic L Ψ := fun u q => by
    rw [hΨv, hΨv]; exact periodic_pheat_sub L h y u q
  have hg := measurable_heatS h
  have hgw := measurable_windowStep (L := L) (h := h) hG c K
  -- the integral over the paths with mixing
  have hright : ∫⁻ ζ : Fin j → Site σ, legProd (windowStep L h G c K)
        (Fin.cons (Sum.inl x) ζ : Fin (j + 1) → Site σ) (fun _ => Sum.inl y) *
          ∏ k : Fin j, φ (k + 1) (ζ k) ∂(Measure.pi fun _ => siteM L σ) =
      siteBack L h G c K φ ψ j 0 (Sum.inl x) := by
    refine Eq.trans (lintegral_congr fun ζ => ?_) (lintegral_path hgw hφ hψ j 0 (Sum.inl x))
    unfold legProd pathW lastP
    rw [Finset.prod_mul_distrib]
    simp only [Nat.zero_add, Fin.cons_succ, hψdef]
    have h1 : windowStep L h G c K j = freeStep L h := by
      funext ξ η; simp [windowStep, not_lt.2 hKj]
    rw [h1]
    ring
  -- the integral over the paths in the plane
  have hpath : ∀ Q : Fin j → Plane,
      (∑' u, liftKernel L h u (Fin.cons x Q : Fin (j + 1) → Plane) fun _ => y) *
        ∏ k : Fin j, φ (k + 1) (Sum.inl (Q k)) = pathW (heatS h) Φ 0 x Q * Ψ (lastP x Q) := by
    intro Q
    rw [Unfold.tsum_liftKernel hL hh, ofReal_periodicHeat hL hh, hΨv]
    unfold pathW lastP
    rw [Finset.prod_mul_distrib]
    simp only [Nat.zero_add, Fin.cons_succ, heatS, hΦdef]
    ring
  have hfr : Measurable fun Q : Fin j → Plane =>
      f fun i => (Fin.cons x Q : Fin (j + 1) → Plane) ⟨2 * r + i, by omega⟩ :=
    hf.comp (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp
      (Unfold.measurable_cons measurable_const measurable_id))
  have hWm : Measurable fun Q : Fin j → Plane => pathW (heatS h) Φ 0 x Q * Ψ (lastP x Q) :=
    (measurable_pathW hg hΦ 0 measurable_const measurable_id).mul
      (hΨ.comp (measurable_lastP measurable_const measurable_id))
  have hsplit : ∫⁻ Q : Fin j → Plane,
        (∑' u, liftKernel L h u (Fin.cons x Q : Fin (j + 1) → Plane) fun _ => y) *
        (1 + f fun i => (Fin.cons x Q : Fin (j + 1) → Plane) ⟨2 * r + i, by omega⟩) *
          ∏ k : Fin j, φ (k + 1) (Sum.inl (Q k)) =
      torusBack L h φ Ψ j 0 x + ∫⁻ Q : Fin j → Plane, pathW (heatS h) Φ 0 x Q *
        f (fun i => Q ⟨2 * r - 1 + i, by omega⟩) * Ψ (lastP x Q) := by
    have h1 : torusBack L h φ Ψ j 0 x =
        ∫⁻ Q : Fin j → Plane, pathW (heatS h) Φ 0 x Q * Ψ (lastP x Q) := by
      unfold torusBack
      rw [← back_fold hL hΦ hφp hΨ hΨp]
      exact (lintegral_path hg hΦ hΨ j 0 x).symm
    rw [h1, ← lintegral_add_left hWm]
    refine lintegral_congr fun Q => ?_
    have h2 : (fun i : Fin (r₀ + 1) => (Fin.cons x Q : Fin (j + 1) → Plane) ⟨2 * r + i, by omega⟩) =
        fun i : Fin (r₀ + 1) => Q ⟨2 * r - 1 + i, by omega⟩ := by
      funext i
      have h3 : (⟨2 * r + i, by omega⟩ : Fin (j + 1)) = Fin.succ ⟨2 * r - 1 + i, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [h3, Fin.cons_succ]
    rw [h2, mul_right_comm, hpath]
    ring
  -- the times of the return
  let bt : ℕ → ℕ := fun t => 2 * r - 1 + (r₀ + 1) + (r + t) + 1
  let κ : σ → ℝ≥0∞ := fun s => c s ^ (2 * K)
  let ret : ℕ → Plane → ℝ≥0∞ := fun t q => ∑ s, G s q * (κ s * returnW L h G φ Ψ j s (bt t))
  have hretm : ∀ t, Measurable (ret t) := fun t => measurable_leaveW' hG _
  have hretp : ∀ t, Periodic L (ret t) := fun t u q =>
    Finset.sum_congr rfl fun s _ => by rw [hGp s u q]
  -- the tested paths, for each choice of the times of the changes
  have hpair : ∀ a ∈ Finset.range r, ∀ t ∈ Finset.range r,
      ∫⁻ Q : Fin j → Plane, pathW (heatS h) Φ 0 x Q *
        f (fun i => Q ⟨2 * r - 1 + i, by omega⟩) * Ψ (lastP x Q) ≤
      (r : ℝ≥0∞) ^ 2 * torusBack L h φ (ret t) a 0 x := by
    intro a ha t ht
    have ha' := Finset.mem_range.1 ha
    have ht' := Finset.mem_range.1 ht
    refine (lintegral_tested_le hh hf hΦ hΦ1 hΨ (m := 2 * r - 1) (a := a) (t := r + t)
      (m₃ := j - bt t) (by simp only [bt]; omega) (by omega) x).trans ?_
    have h1 : ∀ q, ∫⁻ x', bridgeIntegral h (((2 * r - 1 - a : ℕ) + 1) * h) (((r + t : ℕ) + 1) * h) r₀ f
        q x' * (Φ (2 * r - 1 + (r₀ + 1) + (r + t) + 1) x' * back volume (heatS h) Φ Ψ (j - bt t)
          (2 * r - 1 + (r₀ + 1) + (r + t) + 1) x') ≤ (r : ℝ≥0∞) ^ 2 * ret t q := by
      intro q
      have h2 : back volume (heatS h) Φ Ψ (j - bt t) (bt t) = torusBack L h φ Ψ (j - bt t) (bt t) :=
        funext fun x' => back_fold hL hΦ hφp hΨ hΨp _ _ x'
      have h3 : Periodic L (torusBack L h φ Ψ (j - bt t) (bt t)) := periodic_back hΨp _ _ _
      have h4 := hB (2 * r - 1 - a + 1) (r + t + 1) (by omega) (by omega) (by omega) (by omega)
        (fun x' => Φ (bt t) x' * torusBack L h φ Ψ (j - bt t) (bt t) x')
        ((hΦ _).mul (measurable_torusBack hφ hΨ _ _)) (fun u x' => by
          have h5 : Φ (bt t) (x' + period L u) = Φ (bt t) x' := hφp (bt t) u x'
          simp only [h5, h3 u x']) q
      change ∫⁻ x', _ * (Φ (bt t) x' * back volume (heatS h) Φ Ψ (j - bt t) (bt t) x') ≤ _
      rw [h2]
      push_cast at h4 ⊢
      exact h4
    refine (back_mono h1 a 0 x).trans (le_of_eq ?_)
    rw [back_const_mul hg hΦ (hretm t), back_fold hL hΦ hφp (hretm t) (hretp t)]
    rfl
  -- sum over the times of the changes
  have hr0 : (r : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  have hrt : (r : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top r)
  have hsum : ∫⁻ Q : Fin j → Plane, pathW (heatS h) Φ 0 x Q *
        f (fun i => Q ⟨2 * r - 1 + i, by omega⟩) * Ψ (lastP x Q) ≤
      ∑ a ∈ Finset.range r, ∑ t ∈ Finset.range r, torusBack L h φ (ret t) a 0 x := by
    refine (ENNReal.mul_le_mul_iff_right hr0 hrt).1 ?_
    calc (r : ℝ≥0∞) ^ 2 * ∫⁻ Q : Fin j → Plane, pathW (heatS h) Φ 0 x Q *
          f (fun i => Q ⟨2 * r - 1 + i, by omega⟩) * Ψ (lastP x Q)
        = ∑ _a ∈ Finset.range r, ∑ _t ∈ Finset.range r, ∫⁻ Q : Fin j → Plane,
          pathW (heatS h) Φ 0 x Q * f (fun i => Q ⟨2 * r - 1 + i, by omega⟩) * Ψ (lastP x Q) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ ∑ a ∈ Finset.range r, ∑ t ∈ Finset.range r,
          (r : ℝ≥0∞) ^ 2 * torusBack L h φ (ret t) a 0 x :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun t ht => hpair a ha t ht
      _ = _ := by simp_rw [Finset.mul_sum]
  -- the paths that wait once
  have hleave : ∀ a ∈ Finset.range r, ∀ q,
      ∑ t ∈ Finset.range r, ret t q ≤ leaveW L h G c K φ ψ j a q := by
    intro a ha q
    have ha' := Finset.mem_range.1 ha
    unfold leaveW
    simp only [ret]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    have h1 := returnW_le (L := L) (h := h) (G := G) (c := c) (φ := φ) (ψ := ψ) hG hφ hψ hφs hKj s
      (j - (a + 1)) (a + 1) (by omega)
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [Finset.mul_sum]
    have hinj : Set.InjOn bt (Finset.range r : Set ℕ) := fun t _ t' _ htt => by
      simp only [bt] at htt; omega
    have hsub : (Finset.range r).image bt ⊆ Finset.Ioc (a + 1) K := by
      intro b hb
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
      have ht' := Finset.mem_range.1 ht
      simp only [Finset.mem_Ioc, bt]
      omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' := Finset.mem_range.1 ht
    rw [← mul_assoc, ← pow_succ']
    refine mul_le_mul_left (pow_le_pow_right_of_le_one' (hc s) ?_) _
    simp only [bt]
    omega
  rw [hright, hsplit]
  refine le_trans (add_le_add_right ?_ _)
    (leaveW_le (L := L) (h := h) (G := G) (c := c) hG hφ hψ hφs hKj j 0 (by omega) x)
  refine hsum.trans ?_
  have hsub : Finset.range r ⊆ Finset.Ico 0 K := fun a ha =>
    Finset.mem_Ico.2 ⟨Nat.zero_le _, by have := Finset.mem_range.1 ha; omega⟩
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) (Finset.sum_le_sum_of_subset hsub)
  rw [Nat.sub_zero]
  have h1 := back_finsum (ν := (volume : Measure Plane).restrict (cell L)) (measurable_pheatS L h)
    hΦ (Finset.range r) hretm a 0 x
  exact h1.symm.trans_le (back_mono (hleave a ha) a 0 x)

end BoseGas2D.Gas.RareArms
