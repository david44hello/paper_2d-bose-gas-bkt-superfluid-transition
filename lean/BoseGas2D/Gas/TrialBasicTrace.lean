-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TrialBasicPeriodic

/-!
# The trace of bosons and Peierls sums

The two bounds of the trace by sums over families, for admitted potentials. The energy as a function
of the potential.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TrialBasic

variable {ι : Type*} [Fintype ι] {L : ℝ}

/-- An orthonormal family has the Bessel bound one. -/
theorem isBessel_of_orthonormal (hL : 0 < L) {α : Type*} [Fintype α] [DecidableEq α]
    {φ : α → (ι → Plane) → ℝ} (hφ : ∀ a, IsNice L (φ a))
    (ho : ∀ a a', ∫ X in cells ι L, φ a X * φ a' X = if a = a' then 1 else 0) :
    IsBessel L φ := by
  intro c
  have h1 : ∀ X, (∑ a, c a * φ a X) ^ 2 = ∑ a, ∑ a', c a * c a' * (φ a X * φ a' X) := fun X => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
  have h2 : ∀ a a', IntegrableOn (fun X => c a * c a' * (φ a X * φ a' X)) (cells ι L) :=
    fun a a' => (((hφ a).mul (hφ a')).const_mul _).integrableOn hL
  simp_rw [h1]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => h2 a a']
  refine (Finset.sum_congr rfl fun a _ => ?_).le
  rw [integral_finsetSum _ fun a' _ => h2 a a']
  simp_rw [integral_const_mul, ho]
  simp [sq]

variable [DecidableEq ι]

theorem peierlsTerm_of_norm_one {U f : (ι → Plane) → ℝ} {t : ℝ}
    (hf : ∫ X in cells ι L, f X * f X = 1) :
    peierlsTerm L U t f = Real.exp (-t * formEnergy L U f) := by
  have h : ∫ X in cells ι L, f X ^ 2 = 1 := by simpa only [sq] using hf
  rw [peierlsTerm, h, one_mul, div_one]

/-- The energy increases in the potential, where the function lives. -/
theorem formEnergy_mono (hL : 0 < L) {U U' f : (ι → Plane) → ℝ} (hf : IsNice L f)
    (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hU' : Measurable U') {B' : ℝ}
    (hB' : ∀ X, |U' X| ≤ B') (h : ∀ X, f X ≠ 0 → U X ≤ U' X) :
    formEnergy L U f ≤ formEnergy L U' f := by
  refine integral_mono (hf.integrableOn_energy hL hU hB) (hf.integrableOn_energy hL hU' hB')
    fun X => ?_
  by_cases h0 : f X = 0
  · simp [h0]
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (h X h0) (sq_nonneg _))

omit [DecidableEq ι] in
theorem normSq_nonneg (L : ℝ) (f : (ι → Plane) → ℝ) : 0 ≤ ∫ X in cells ι L, f X ^ 2 :=
  integral_nonneg fun _ => sq_nonneg _

theorem peierlsTerm_nonneg (L : ℝ) (U : (ι → Plane) → ℝ) (t : ℝ) (f : (ι → Plane) → ℝ) :
    0 ≤ peierlsTerm L U t f :=
  mul_nonneg (normSq_nonneg L f) (Real.exp_pos _).le

theorem peierlsTerm_anti {U U' f : (ι → Plane) → ℝ} {t : ℝ} (ht : 0 < t)
    (h : formEnergy L U f ≤ formEnergy L U' f) : peierlsTerm L U' t f ≤ peierlsTerm L U t f := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (normSq_nonneg L f)
  have h1 := div_le_div_of_nonneg_right h (normSq_nonneg L f)
  nlinarith

/-- The energy is affine in the potential. -/
theorem formEnergy_convex (hL : 0 < L) {α : Type*} [Fintype α] {U : α → (ι → Plane) → ℝ}
    (hU : ∀ a, Measurable (U a)) (hB : ∀ a, ∃ B, ∀ X, |U a X| ≤ B) {θ : α → ℝ}
    (hθ1 : ∑ a, θ a = 1) {f : (ι → Plane) → ℝ} (hf : IsNice L f) :
    formEnergy L (fun X => ∑ a, θ a * U a X) f = ∑ a, θ a * formEnergy L (U a) f := by
  have h1 : ∀ X, gradSq f X + (∑ a, θ a * U a X) * f X ^ 2 =
      ∑ a, θ a * (gradSq f X + U a X * f X ^ 2) := fun X => by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hθ1, one_mul, Finset.sum_mul]
    simp_rw [mul_assoc]
  unfold formEnergy
  simp_rw [h1]
  rw [integral_finsetSum _ fun a _ => ?_]
  · simp_rw [integral_const_mul]
  · obtain ⟨B, hB⟩ := hB a
    exact (hf.integrableOn_energy hL (hU a) hB).const_mul _

/-! ### Suprema over families -/

theorem le_regionTrace {G : Subgroup (Equiv.Perm ι)} {D : ι → Set Plane} {U : (ι → Plane) → ℝ}
    {t : ℝ} {r : ℕ} {ξ : Fin r → (ι → Plane) → ℝ} (h : ∀ a, IsTrial L D (ξ a) ∧ IsInvariant G (ξ a))
    (hb : IsBessel L ξ) :
    ENNReal.ofReal (∑ a, peierlsTerm L U t (ξ a)) ≤ regionTrace L G D U t :=
  le_iSup_of_le r (le_iSup_of_le ξ (le_iSup_of_le h (le_iSup_of_le hb le_rfl)))

theorem regionTrace_le {G : Subgroup (Equiv.Perm ι)} {D : ι → Set Plane} {U : (ι → Plane) → ℝ}
    {t : ℝ} {C : ℝ≥0∞} (h : ∀ (r : ℕ) (ξ : Fin r → (ι → Plane) → ℝ),
      (∀ a, IsTrial L D (ξ a) ∧ IsInvariant G (ξ a)) → IsBessel L ξ →
        ENNReal.ofReal (∑ a, peierlsTerm L U t (ξ a)) ≤ C) :
    regionTrace L G D U t ≤ C :=
  iSup_le fun r => iSup_le fun ξ => iSup_le fun h1 => iSup_le fun h2 => h r ξ h1 h2

/-! ### Translations -/

theorem gradSq_translate (f : (ι → Plane) → ℝ) (Z X : ι → Plane) :
    gradSq (fun X => f (X + Z)) X = gradSq f (X + Z) := by
  simp only [gradSq, fderiv_comp_add_right]

/-- The energy of a translated function. -/
theorem formEnergy_translate (hL : 0 < L) {U f : (ι → Plane) → ℝ} (hf : IsNice L f)
    (hU : IsPeriodic L U) (Z : ι → Plane) :
    formEnergy L U (fun X => f (X + -Z)) = formEnergy L (fun X => U (X + Z)) f := by
  have h := hf.translate (-Z)
  have hp : IsPeriodic L fun X => gradSq (fun X => f (X + -Z)) X + U X * f (X + -Z) ^ 2 := by
    intro X u
    have h1 : f ((fun i => X i + period L (u i)) + -Z) = f (X + -Z) := h.periodic X u
    simp only [h.gradSq_periodic X u, hU X u, h1]
  unfold formEnergy
  rw [← setIntegral_translate hL hp Z]
  simp only [gradSq_translate, add_neg_cancel_right]

/-! ### Bosons -/

section Bosons

variable {n : ℕ} {U : (Fin n → Plane) → ℝ} {t : ℝ}

/-- The trace is at least every Peierls sum. -/
theorem sum_peierlsTerm_le (hL : 0 < L) (hU : IsPotential L U) (ht : 0 < t) {α : Type*} [Fintype α]
    {ξ : α → (Fin n → Plane) → ℝ} (hξ : ∀ a, IsNice L (ξ a))
    (hG : ∀ a, IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin n))) (ξ a)) (hb : IsBessel L ξ) :
    ∑ a, peierlsTerm L U t (ξ a) ≤ boseTrace L n U t := by
  classical
  obtain ⟨B, hB⟩ := hU.bounded
  have h := sum_exp_energy_le_symTrace hL (⊤ : Subgroup (Equiv.Perm (Fin n))) hU.measurable hB
    hU.periodic (fun π _ X => hU.symm π X) ht ξ (fun a => (hξ a).lipschitz hL)
    (fun a => (hξ a).periodic) hG (b := 1) zero_le_one (fun c => (hb c).trans_eq (one_mul _).symm)
  rw [one_mul] at h
  unfold boseTrace peierlsTerm
  convert h

/-- The trace is bounded by the sums over orthonormal families. -/
theorem boseTrace_le_of_family (hL : 0 < L) (hU : IsPotential L U) (ht : 0 < t) {C : ℝ}
    (h : ∀ (r : ℕ) (φ : Fin r → (Fin n → Plane) → ℝ), (∀ a, IsTrial L (fun _ => univ) (φ a)) →
      (∀ a, IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin n))) (φ a)) →
      (∀ a a', ∫ X in cells (Fin n) L, φ a X * φ a' X = if a = a' then 1 else 0) →
        ∑ a, Real.exp (-t * formEnergy L U (φ a)) ≤ C) :
    boseTrace L n U t ≤ C := by
  classical
  obtain ⟨B, hB⟩ := hU.bounded
  have h := symTrace_le_of_forall_family hL (⊤ : Subgroup (Equiv.Perm (Fin n))) hU.measurable hB
    hU.periodic (fun π _ X => hU.symm π X) ht (C := C)
    fun r φ h1 _ h3 h4 => h r φ (fun a => isTrial_of_isProductSum (h1 a)) h3 h4
  unfold boseTrace
  convert h

theorem sum_exp_le (hL : 0 < L) (hU : IsPotential L U) (ht : 0 < t) {r : ℕ}
    {φ : Fin r → (Fin n → Plane) → ℝ} (hφ : ∀ a, IsNice L (φ a))
    (hG : ∀ a, IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin n))) (φ a))
    (ho : ∀ a a', ∫ X in cells (Fin n) L, φ a X * φ a' X = if a = a' then 1 else 0) :
    ∑ a, Real.exp (-t * formEnergy L U (φ a)) ≤ boseTrace L n U t := by
  refine le_trans (Finset.sum_congr rfl fun a _ => ?_).le
    (sum_peierlsTerm_le hL hU ht hφ hG (isBessel_of_orthonormal hL hφ ho))
  exact (peierlsTerm_of_norm_one (by simpa using ho a a)).symm

theorem trace_pos (hL : 0 < L) (hU : IsPotential L U) (ht : 0 < t) : 0 < boseTrace L n U t := by
  have hV := volume_cells_real_pos (ι := Fin n) hL
  set V := volume.real (cells (Fin n) L) with hVdef
  have hsq : (√V)⁻¹ ^ 2 * V = 1 := by
    rw [inv_pow, Real.sq_sqrt hV.le, inv_mul_cancel₀ hV.ne']
  have hint : ∀ c : ℝ, ∫ _ in cells (Fin n) L, c = V * c := fun c => by
    rw [setIntegral_const, smul_eq_mul]
  have h := sum_exp_le (n := n) hL hU ht (r := 1) (φ := fun _ _ => (√V)⁻¹)
    (fun _ => IsNice.const L _) (fun _ _ _ _ => rfl) (fun a a' => by
      rw [ite_eq_left (Subsingleton.elim a a'), hint, ← sq, mul_comm]
      exact hsq)
  refine lt_of_lt_of_le ?_ h
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact Real.exp_pos _

theorem isPotential_translate (hU : IsPotential L U) (z : Plane) :
    IsPotential L (fun X => U fun i => X i + z) where
  measurable := hU.measurable.comp (by fun_prop)
  bounded := by
    obtain ⟨B, hB⟩ := hU.bounded
    exact ⟨B, fun X => hB _⟩
  periodic X u := by
    refine Eq.trans ?_ (hU.periodic (fun i => X i + z) u)
    refine congrArg U (funext fun i => ?_)
    exact add_right_comm _ _ _
  symm π X := hU.symm π fun i => X i + z

theorem trace_translate_le (hL : 0 < L) (hU : IsPotential L U) (ht : 0 < t) (z : Plane) :
    boseTrace L n (fun X => U fun i => X i + z) t ≤ boseTrace L n U t := by
  refine boseTrace_le_of_family hL (isPotential_translate hU z) ht fun r φ hφ hG ho => ?_
  have hn := fun a => isNice_of_isTrial (hφ a)
  have h := sum_exp_le hL hU ht (φ := fun a X => φ a (X + -fun _ => z))
    (fun a => (hn a).translate _)
    (fun a π hπ X => (hG a π hπ (X + -fun _ => z) :
      φ a ((X + -fun _ => z) ∘ π) = φ a (X + -fun _ => z))) fun a a' => ?_
  · refine le_trans (Finset.sum_congr rfl fun a _ => ?_).le h
    rw [formEnergy_translate hL (hn a) hU.periodic]
    rfl
  · rw [← ho a a']
    exact setIntegral_translate hL ((hn a).mul (hn a')).periodic _

theorem isPotential_convex {α : Type*} [Fintype α] {U : α → (Fin n → Plane) → ℝ}
    (hU : ∀ a, IsPotential L (U a)) (θ : α → ℝ) :
    IsPotential L (fun X => ∑ a, θ a * U a X) where
  measurable := Finset.measurable_fun_sum _ fun a _ => (hU a).measurable.const_mul _
  bounded := by
    choose B hB using fun a => (hU a).bounded
    refine ⟨∑ a, |θ a| * B a, fun X => (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB a X) (abs_nonneg _)
  periodic X u := Finset.sum_congr rfl fun a _ => by rw [(hU a).periodic X u]
  symm π X := Finset.sum_congr rfl fun a _ => by rw [(hU a).symm π X]

end Bosons

/-! ### Hölder's inequality for finite sums -/

theorem sum_prod_rpow_le {α β : Type*} [Fintype α] [Fintype β] {w : α → β → ℝ}
    (hw : ∀ a x, 0 < w a x) {θ : α → ℝ} (hθ : ∀ a, 0 ≤ θ a) (hθ1 : ∑ a, θ a = 1) :
    ∑ x, ∏ a, w a x ^ θ a ≤ ∏ a, (∑ x, w a x) ^ θ a := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.prod_nonneg fun a _ => Real.rpow_nonneg (by simp) _
  have hS : ∀ a, 0 < ∑ x, w a x := fun a =>
    Finset.sum_pos (fun x _ => hw a x) Finset.univ_nonempty
  have h1 : ∀ x, ∏ a, w a x ^ θ a ≤
      (∏ a, (∑ y, w a y) ^ θ a) * ∑ a, θ a * (w a x / ∑ y, w a y) := fun x => by
    have h2 := Real.geom_mean_le_arith_mean_weighted Finset.univ θ (fun a => w a x / ∑ y, w a y)
      (fun a _ => hθ a) hθ1 fun a _ => (div_pos (hw a x) (hS a)).le
    have h3 : ∏ a, w a x ^ θ a =
        (∏ a, (∑ y, w a y) ^ θ a) * ∏ a, (w a x / ∑ y, w a y) ^ θ a := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Real.mul_rpow (hS a).le (div_pos (hw a x) (hS a)).le, mul_div_cancel₀ _ (hS a).ne']
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun a _ => Real.rpow_nonneg (hS a).le _)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h4 : ∀ a, ∑ x, θ a * (w a x / ∑ y, w a y) = θ a := fun a => by
    rw [← Finset.mul_sum, ← Finset.sum_div, div_self (hS a).ne', mul_one]
  simp_rw [h4]
  rw [hθ1, mul_one]

end BoseGas2D.Gas.TrialBasic
