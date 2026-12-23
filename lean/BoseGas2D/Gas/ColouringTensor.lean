-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ColouringAlgebra
public import BoseGas2D.Gas.ColouringForms

/-!
# Products of regions

For two groups of particles in two regions, whose energies add up, a Peierls sum is at most the
product of the partition functions of the two regions. The particles of each group are labelled by any
finite type, and each group has its own symmetry.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Colouring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The span of the trial functions -/

/-- Products of functions of one position, in the regions `D i`. -/
def trialProds (L : ℝ) (D : ι → Set Plane) : Set ((ι → Plane) → ℝ) :=
  {f | ∃ g : ι → Plane → ℝ, (∀ i, ContDiff ℝ 1 (g i)) ∧
    (∀ i (x : Plane) (u : Fin 2 → ℤ), g i (x + period L u) = g i x) ∧
    (∀ i, ∀ x ∉ D i, g i x = 0) ∧ f = fun X => ∏ i, g i (X i)}

/-- The linear span of the trial functions. -/
def trialSpan (L : ℝ) (D : ι → Set Plane) : Submodule ℝ ((ι → Plane) → ℝ) :=
  Submodule.span ℝ (trialProds L D)

omit [DecidableEq ι] in
theorem isTrial_mem {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ} (hf : IsTrial L D f) :
    f ∈ trialSpan L D := by
  obtain ⟨r, g, h1, h2, h3, rfl⟩ := hf
  have : (fun X : ι → Plane => ∑ l, ∏ i, g l i (X i)) = ∑ l, fun X => ∏ i, g l i (X i) := by
    funext X; simp
  rw [this]
  exact Submodule.sum_mem _ fun l _ => Submodule.subset_span ⟨g l, h1 l, h2 l, h3 l, rfl⟩

omit [DecidableEq ι] in
theorem trialSpan_le_smooth (L : ℝ) (D : ι → Set Plane) : trialSpan L D ≤ smooth ι := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, h1, -, -, rfl⟩
  change ContDiff ℝ 1 fun X : ι → Plane => ∏ i, g i (X i)
  exact contDiff_prod fun i _ => (h1 i).comp (contDiff_pi.mp contDiff_id i)

omit [DecidableEq ι] in
theorem contDiff_of_mem {f : (ι → Plane) → ℝ} (hf : f ∈ smooth ι) : ContDiff ℝ 1 f := hf

omit [DecidableEq ι] in
theorem isPeriodic_of_mem {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ}
    (hf : f ∈ trialSpan L D) : IsPeriodic L f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, -, h2, -, rfl⟩ := hf
    intro X u
    simp only [h2]
  | zero => intro X u; rfl
  | add f g _ _ hf hg => intro X u; simp only [Pi.add_apply, hf X u, hg X u]
  | smul c f _ hf => intro X u; simp only [Pi.smul_apply, hf X u]

omit [DecidableEq ι] in
theorem eq_zero_of_mem {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ}
    (hf : f ∈ trialSpan L D) {X : ι → Plane} {i : ι} (hi : X i ∉ D i) : f X = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, -, -, h3, rfl⟩ := hf
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h3 i _ hi)
  | zero => rfl
  | add f g _ _ hf hg => simp only [Pi.add_apply, hf, hg, add_zero]
  | smul c f _ hf => simp only [Pi.smul_apply, hf, smul_zero]

omit [DecidableEq ι] in
theorem exists_sum_of_mem {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ}
    (hf : f ∈ trialSpan L D) : ∃ (r : ℕ) (c : Fin r → ℝ) (g : Fin r → ι → Plane → ℝ),
      (∀ l i, ContDiff ℝ 1 (g l i)) ∧
      (∀ l i (x : Plane) (u : Fin 2 → ℤ), g l i (x + period L u) = g l i x) ∧
      (∀ l i, ∀ x ∉ D i, g l i x = 0) ∧ f = fun X => ∑ l, c l * ∏ i, g l i (X i) := by
  obtain ⟨r, c, g, h⟩ := Submodule.mem_span_set'.1 hf
  choose g' h1 h2 h3 h4 using fun l => (g l).2
  refine ⟨r, c, g', h1, h2, h3, ?_⟩
  rw [← h]
  funext X
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h4]

omit [DecidableEq ι] in
/-- With at least one particle every element of the span is a trial function. -/
theorem isTrial_of_mem [Nonempty ι] {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ}
    (hf : f ∈ trialSpan L D) : IsTrial L D f := by
  classical
  obtain ⟨r, c, g, h1, h2, h3, rfl⟩ := exists_sum_of_mem hf
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨r, fun l i x => (if i = i₀ then c l else 1) * g l i x, fun l i => contDiff_const.mul (h1 l i),
    fun l i x u => by simp only [h2], fun l i x hx => by simp only [h3 l i x hx, mul_zero], ?_⟩
  funext X
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ _)]

omit [DecidableEq ι] in
/-- A normalized element of the span is a trial function up to its sign. The sign is needed when there
are no particles. -/
theorem exists_sign_isTrial {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ}
    (hf : f ∈ trialSpan L D) (h : ip L f f = 1) : ∃ s : ℝ, s ^ 2 = 1 ∧ IsTrial L D (s • f) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hc : cells ι L = univ := eq_univ_of_forall fun X i => isEmptyElim i
    have hv : (volume : Measure (ι → Plane)) = Measure.dirac isEmptyElim := by
      rw [volume_pi, Measure.pi_of_empty]
    have h1 : f isEmptyElim * f isEmptyElim = 1 := by
      rw [← h, ip, hc, Measure.restrict_univ, hv, integral_dirac]
    refine ⟨f isEmptyElim, by rw [sq, h1], 1, fun _ i => isEmptyElim i, fun _ i => isEmptyElim i,
      fun _ i => isEmptyElim i, fun _ i => isEmptyElim i, ?_⟩
    funext X
    have : X = isEmptyElim := Subsingleton.elim _ _
    simp [this, h1]
  · exact ⟨1, by norm_num, by rw [one_smul]; exact isTrial_of_mem hf⟩

/-! ### The symmetry -/

/-- The trial functions with the symmetry `G`. -/
def symSpan (L : ℝ) (G : Subgroup (Equiv.Perm ι)) (D : ι → Set Plane) :
    Submodule ℝ ((ι → Plane) → ℝ) where
  carrier := {f | f ∈ trialSpan L D ∧ IsInvariant G f}
  add_mem' {f g} hf hg := by
    simp only [mem_ofPred_eq] at hf hg ⊢
    exact ⟨add_mem hf.1 hg.1, fun π hπ X => by
      simp only [Pi.add_apply, hf.2 π hπ X, hg.2 π hπ X]⟩
  zero_mem' := by
    simp only [mem_ofPred_eq]
    exact ⟨zero_mem _, fun π _ X => rfl⟩
  smul_mem' c f hf := by
    simp only [mem_ofPred_eq] at hf ⊢
    exact ⟨Submodule.smul_mem _ c hf.1, fun π hπ X => by
      simp only [Pi.smul_apply, hf.2 π hπ X]⟩

omit [DecidableEq ι] in
theorem mem_symSpan {L : ℝ} {G : Subgroup (Equiv.Perm ι)} {D : ι → Set Plane}
    {f : (ι → Plane) → ℝ} : f ∈ symSpan L G D ↔ f ∈ trialSpan L D ∧ IsInvariant G f := Iff.rfl

/-- The average over a group of permutations. -/
def avg (G : Subgroup (Equiv.Perm ι)) [Fintype G] (f : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ π : G, f (X ∘ (π : Equiv.Perm ι))

omit [DecidableEq ι] in
theorem comp_perm_mem {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ} (hf : f ∈ trialSpan L D)
    {π : Equiv.Perm ι} (hπ : ∀ i, D (π i) = D i) :
    (fun X => f (X ∘ π)) ∈ trialSpan L D := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, h1, h2, h3, rfl⟩ := hf
    refine Submodule.subset_span ⟨fun i => g (π.symm i), fun i => h1 _, fun i => h2 _,
      fun i x hx => h3 _ x ?_, ?_⟩
    · rwa [← hπ, π.apply_symm_apply]
    · funext X
      rw [← Equiv.prod_comp π fun i => g (π.symm i) (X i)]
      simp
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

omit [DecidableEq ι] in
theorem avg_mem {L : ℝ} {G : Subgroup (Equiv.Perm ι)} [Fintype G] {D : ι → Set Plane}
    (hD : ∀ π ∈ G, ∀ i, D (π i) = D i) {f : (ι → Plane) → ℝ} (hf : f ∈ trialSpan L D) :
    avg G f ∈ symSpan L G D := by
  refine ⟨?_, ?_⟩
  · have : avg G f = (Fintype.card G : ℝ)⁻¹ • ∑ π : G, fun X => f (X ∘ (π : Equiv.Perm ι)) := by
      funext X; simp [avg]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => comp_perm_mem hf (hD π π.2))
  · intro π hπ X
    unfold avg
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨π, hπ⟩ : G)) _ _ fun ρ => rfl

/-! ### The product map -/

variable (ι κ) in
/-- The product of functions of two groups of particles, as a bilinear map. -/
def tensL : smooth ι →ₗ[ℝ] smooth κ →ₗ[ℝ] smooth (ι ⊕ κ) :=
  LinearMap.mk₂ ℝ (fun f g => ⟨tens (f : (ι → Plane) → ℝ) g, contDiff_tens f.2 g.2⟩)
    (fun f f' g => Subtype.ext (funext fun X => by simp [tens, add_mul]))
    (fun c f g => Subtype.ext (funext fun X => by simp [tens, mul_assoc]))
    (fun f g g' => Subtype.ext (funext fun X => by simp [tens, mul_add]))
    (fun c f g => Subtype.ext (funext fun X => by simp [tens, mul_left_comm]))

omit [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem tensL_apply (f : smooth ι) (g : smooth κ) :
    (tensL ι κ f g : (ι ⊕ κ → Plane) → ℝ) = tens (f : (ι → Plane) → ℝ) g := rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- A trial function of two groups is a finite sum of products. -/
theorem exists_tens {L : ℝ} {D₁ : ι → Set Plane} {D₂ : κ → Set Plane} {f : (ι ⊕ κ → Plane) → ℝ}
    (hf : f ∈ trialSpan L (Sum.elim D₁ D₂)) :
    ∃ (r : ℕ) (ψ : Fin r → (ι → Plane) → ℝ) (χ : Fin r → (κ → Plane) → ℝ),
      (∀ l, ψ l ∈ trialSpan L D₁) ∧ (∀ l, χ l ∈ trialSpan L D₂) ∧
      ∀ X, f X = ∑ l, ψ l (X ∘ Sum.inl) * χ l (X ∘ Sum.inr) := by
  obtain ⟨r, c, g, h1, h2, h3, rfl⟩ := exists_sum_of_mem hf
  refine ⟨r, fun l => c l • fun X => ∏ i, g l (Sum.inl i) (X i),
    fun l X => ∏ i, g l (Sum.inr i) (X i), fun l => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, fun i => h1 l _, fun i => h2 l _, fun i => h3 l (Sum.inl i), rfl⟩),
    fun l => Submodule.subset_span
      ⟨_, fun i => h1 l _, fun i => h2 l _, fun i => h3 l (Sum.inr i), rfl⟩, fun X => ?_⟩
  simp [Fintype.prod_sum_type, mul_assoc]

/-- An invariant trial function of two groups is a finite sum of products of invariant functions. -/
theorem exists_tens_symm {L : ℝ} {G : Subgroup (Equiv.Perm ι)} {H : Subgroup (Equiv.Perm κ)}
    {D₁ : ι → Set Plane} {D₂ : κ → Set Plane} (hD₁ : ∀ π ∈ G, ∀ i, D₁ (π i) = D₁ i)
    (hD₂ : ∀ π ∈ H, ∀ i, D₂ (π i) = D₂ i) {f : (ι ⊕ κ → Plane) → ℝ}
    (hf : f ∈ trialSpan L (Sum.elim D₁ D₂))
    (hinv : ∀ π₁ ∈ G, ∀ π₂ ∈ H, ∀ X, f (X ∘ Equiv.sumCongr π₁ π₂) = f X) :
    ∃ (r : ℕ) (ψ : Fin r → (ι → Plane) → ℝ) (χ : Fin r → (κ → Plane) → ℝ),
      (∀ l, ψ l ∈ symSpan L G D₁) ∧ (∀ l, χ l ∈ symSpan L H D₂) ∧
      ∀ X, f X = ∑ l, ψ l (X ∘ Sum.inl) * χ l (X ∘ Sum.inr) := by
  classical
  obtain ⟨r, ψ, χ, h1, h2, h⟩ := exists_tens hf
  refine ⟨r, fun l => avg G (ψ l), fun l => avg H (χ l), fun l => avg_mem hD₁ (h1 l),
    fun l => avg_mem hD₂ (h2 l), fun X => ?_⟩
  have h3 : ∀ (π₁ : G) (π₂ : H), ∑ l, ψ l ((X ∘ Sum.inl) ∘ (π₁ : Equiv.Perm ι)) *
      χ l ((X ∘ Sum.inr) ∘ (π₂ : Equiv.Perm κ)) = f X := fun π₁ π₂ => by
    rw [← hinv π₁ π₁.2 π₂ π₂.2 X, h]
    rfl
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h4 : ∑ l, (∑ π₁ : G, ψ l ((X ∘ Sum.inl) ∘ (π₁ : Equiv.Perm ι))) *
      ∑ π₂ : H, χ l ((X ∘ Sum.inr) ∘ (π₂ : Equiv.Perm κ)) =
      Fintype.card G * (Fintype.card H * f X) := by
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ π₁ : G, ∑ l, ∑ π₂ : H, ψ l ((X ∘ Sum.inl) ∘ (π₁ : Equiv.Perm ι)) *
        χ l ((X ∘ Sum.inr) ∘ (π₂ : Equiv.Perm κ)) = Fintype.card H * f X := fun π₁ => by
      rw [Finset.sum_comm]
      simp [h3]
    simp [this]
  simp only [avg]
  have h6 : ∀ l, (Fintype.card G : ℝ)⁻¹ * (∑ π₁ : G, ψ l ((X ∘ Sum.inl) ∘ (π₁ : Equiv.Perm ι))) *
      ((Fintype.card H : ℝ)⁻¹ * ∑ π₂ : H, χ l ((X ∘ Sum.inr) ∘ (π₂ : Equiv.Perm κ))) =
      (Fintype.card G : ℝ)⁻¹ * (Fintype.card H : ℝ)⁻¹ *
        ((∑ π₁ : G, ψ l ((X ∘ Sum.inl) ∘ (π₁ : Equiv.Perm ι))) *
          ∑ π₂ : H, χ l ((X ∘ Sum.inr) ∘ (π₂ : Equiv.Perm κ))) := fun l => by ring
  simp only [h6]
  rw [← Finset.mul_sum, h4]
  field_simp

/-! ### Peierls sums and region partition functions -/

theorem peierlsTerm_eq (L : ℝ) (U : (ι → Plane) → ℝ) (t : ℝ) (f : (ι → Plane) → ℝ) :
    peierlsTerm L U t f = pterm t (ip L f f) (en L U f f) := by
  rw [peierlsTerm, pterm, ip_self, en_self]

omit [DecidableEq ι] in
theorem coe_sum_smul {α : Type*} [Fintype α] (d : α → ℝ) (ξ : α → smooth ι) (X : ι → Plane) :
    ((∑ a, d a • ξ a : smooth ι) : (ι → Plane) → ℝ) X = ∑ a, d a * (ξ a : (ι → Plane) → ℝ) X := by
  simp [Finset.sum_apply]

omit [DecidableEq ι] in
theorem isBessel_iff {L : ℝ} (hL : 0 < L) {α : Type*} [Fintype α] (ξ : α → smooth ι) :
    IsBessel L (fun a => (ξ a : (ι → Plane) → ℝ)) ↔
      ∀ d : α → ℝ, ipL ι hL (∑ a, d a • ξ a) (∑ a, d a • ξ a) ≤ ∑ a, d a ^ 2 := by
  unfold IsBessel
  refine forall_congr' fun d => ?_
  rw [ipL_apply, ip_self]
  simp only [coe_sum_smul]

theorem en_smul_smul (L c : ℝ) (U : (ι → Plane) → ℝ) {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) :
    en L U (c • f) (c • f) = c ^ 2 * en L U f f := by
  rw [en_smul L c U hf, en_comm, en_smul L c U hf]
  ring

omit [DecidableEq ι] in
theorem ip_smul_smul (L c c' : ℝ) (f g : (ι → Plane) → ℝ) :
    ip L (c • f) (c' • g) = c * c' * ip L f g := by
  rw [ip_smul L c, ip_comm, ip_smul L c', ip_comm]
  ring

/-- The Peierls sum of an orthonormal family of invariant trial functions. -/
theorem sum_exp_le_regionTrace {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι))
    (D : ι → Set Plane) (U : (ι → Plane) → ℝ) (t : ℝ) {m : ℕ} (e : Fin m → (ι → Plane) → ℝ)
    (he : ∀ i, e i ∈ symSpan L G D) (ho : ∀ i j, ip L (e i) (e j) = if i = j then 1 else 0) :
    ENNReal.ofReal (∑ i, Real.exp (-t * en L U (e i) (e i))) ≤ regionTrace L G D U t := by
  choose s hs hT using fun i => exists_sign_isTrial (he i).1 (by simpa using ho i i)
  have hsm : ∀ i, e i ∈ smooth ι := fun i => trialSpan_le_smooth L D (he i).1
  let ξ : Fin m → smooth ι := fun i => s i • ⟨e i, hsm i⟩
  have hξ : ∀ i, (ξ i : (ι → Plane) → ℝ) = s i • e i := fun i => rfl
  have h1 : ∀ i j, ipL ι hL (ξ i) (ξ j) = if i = j then 1 else 0 := fun i j => by
    rw [ipL_apply, hξ, hξ, ip_smul_smul, ho]
    split_ifs with h
    · subst h; rw [mul_one, ← sq, hs]
    · rw [mul_zero]
  have hb : IsBessel L fun i => (ξ i : (ι → Plane) → ℝ) := by
    refine (isBessel_iff hL ξ).2 fun d => le_of_eq ?_
    rw [form_expand (ipL ι hL) ξ (fun _ => 1) h1]
    simp
  refine le_trans (le_of_eq ?_) (le_iSup_of_le m (le_iSup_of_le (fun i => (ξ i : (ι → Plane) → ℝ))
    (le_iSup_of_le (fun i => ⟨hT i, (Submodule.smul_mem _ (s i) (he i)).2⟩)
      (le_iSup_of_le hb le_rfl))))
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = peierlsTerm L U t (s i • e i)
  rw [peierlsTerm_eq, en_smul_smul L _ U (hsm i), ip_smul_smul, ho, ← sq, hs]
  simp [pterm]

/-- **Products of regions**, for two groups of particles with any labels and any symmetry. -/
theorem sum_peierlsTerm_le_mul {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι))
    (H : Subgroup (Equiv.Perm κ)) {D₁ : ι → Set Plane} {D₂ : κ → Set Plane}
    (hD₁ : ∀ π ∈ G, ∀ i, D₁ (π i) = D₁ i) (hD₂ : ∀ π ∈ H, ∀ i, D₂ (π i) = D₂ i)
    {U : (ι ⊕ κ → Plane) → ℝ} {U₁ : (ι → Plane) → ℝ} {U₂ : (κ → Plane) → ℝ} (hU : Measurable U)
    (hB : ∃ B, ∀ X, |U X| ≤ B) (hU₁ : Measurable U₁) (hB₁ : ∃ B, ∀ X, |U₁ X| ≤ B)
    (hU₂ : Measurable U₂) (hB₂ : ∃ B, ∀ X, |U₂ X| ≤ B)
    (hsum : ∀ X : ι ⊕ κ → Plane, (∀ a, X (Sum.inl a) ∈ D₁ a) → (∀ a, X (Sum.inr a) ∈ D₂ a) →
      U₁ (X ∘ Sum.inl) + U₂ (X ∘ Sum.inr) ≤ U X)
    {t : ℝ} (ht : 0 ≤ t) {α : Type*} [Fintype α] (ξ : α → (ι ⊕ κ → Plane) → ℝ)
    (hξ : ∀ a, ξ a ∈ trialSpan L (Sum.elim D₁ D₂)) (hb : IsBessel L ξ)
    (hinv : ∀ a, ∀ π₁ ∈ G, ∀ π₂ ∈ H, ∀ X, ξ a (X ∘ Equiv.sumCongr π₁ π₂) = ξ a X) :
    ENNReal.ofReal (∑ a, peierlsTerm L U t (ξ a)) ≤
      regionTrace L G D₁ U₁ t * regionTrace L H D₂ U₂ t := by
  have hsm : ∀ a, ξ a ∈ smooth (ι ⊕ κ) := fun a => trialSpan_le_smooth L _ (hξ a)
  let ξ' : α → smooth (ι ⊕ κ) := fun a => ⟨ξ a, hsm a⟩
  let U' : (ι ⊕ κ → Plane) → ℝ := fun X => U₁ (X ∘ Sum.inl) + U₂ (X ∘ Sum.inr)
  have hU' : Measurable U' := (hU₁.comp (resL Sum.inl).continuous.measurable).add
    (hU₂.comp (resL Sum.inr).continuous.measurable)
  have hB' : ∃ B, ∀ X, |U' X| ≤ B := by
    obtain ⟨B₁, h₁⟩ := hB₁
    obtain ⟨B₂, h₂⟩ := hB₂
    exact ⟨B₁ + B₂, fun X => (abs_add_le _ _).trans (add_le_add (h₁ _) (h₂ _))⟩
  -- the finite dimensional spaces of factors
  choose r ψ χ hψ hχ hdec using fun a => exists_tens_symm hD₁ hD₂ (hξ a) (hinv a)
  have hsψ : ∀ a l, ψ a l ∈ smooth ι := fun a l => trialSpan_le_smooth L _ (hψ a l).1
  have hsχ : ∀ a l, χ a l ∈ smooth κ := fun a l => trialSpan_le_smooth L _ (hχ a l).1
  let V₁ : Submodule ℝ (smooth ι) :=
    Submodule.span ℝ (range fun p : Σ a, Fin (r a) => (⟨ψ p.1 p.2, hsψ _ _⟩ : smooth ι))
  let V₂ : Submodule ℝ (smooth κ) :=
    Submodule.span ℝ (range fun p : Σ a, Fin (r a) => (⟨χ p.1 p.2, hsχ _ _⟩ : smooth κ))
  have :FiniteDimensional ℝ V₁ := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have :FiniteDimensional ℝ V₂ := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hV₁ : ∀ f ∈ V₁, (f : (ι → Plane) → ℝ) ∈ symSpan L G D₁ := by
    have : V₁ ≤ (symSpan L G D₁).comap (smooth ι).subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact hψ p.1 p.2
    exact fun f hf => this hf
  have hV₂ : ∀ f ∈ V₂, (f : (κ → Plane) → ℝ) ∈ symSpan L H D₂ := by
    have : V₂ ≤ (symSpan L H D₂).comap (smooth κ).subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact hχ p.1 p.2
    exact fun f hf => this hf
  obtain ⟨m₁, m₂, e₁, e₂, ho₁, ho₂, hmain⟩ := exists_families_of_tensor V₁ V₂ (tensL ι κ)
    (ipL ι hL) (enL hL hU₁ hB₁) (ipL κ hL) (enL hL hU₂ hB₂) (ipL (ι ⊕ κ) hL) (enL hL hU' hB')
    (fun x y => ip_comm L _ _) (fun x y => en_comm L _ _ _) (fun x => ip_self_nonneg L _)
    (fun x hx h => Subtype.ext (eq_zero_of_integral_sq hL (contDiff_of_mem x.2).continuous
      (isPeriodic_of_mem (hV₁ x hx).1) h))
    (fun x y => ip_comm L _ _) (fun x y => en_comm L _ _ _) (fun x => ip_self_nonneg L _)
    (fun x hx h => Subtype.ext (eq_zero_of_integral_sq hL (contDiff_of_mem x.2).continuous
      (isPeriodic_of_mem (hV₂ x hx).1) h))
    (fun x x' y y' => ip_tens L _ _ _ _)
    (fun x x' y y' => en_tens hL hU₁ hB₁ hU₂ hB₂ x.2 x'.2 y.2 y'.2) ξ'
    (fun a => ⟨r a, fun l => ⟨⟨ψ a l, hsψ a l⟩, Submodule.subset_span ⟨⟨a, l⟩, rfl⟩⟩,
      fun l => ⟨⟨χ a l, hsχ a l⟩, Submodule.subset_span ⟨⟨a, l⟩, rfl⟩⟩,
      Subtype.ext (funext fun X => by
        rw [show ((ξ' a : (ι ⊕ κ → Plane) → ℝ)) X = ξ a X from rfl, hdec a X]
        simp [Finset.sum_apply, tens])⟩)
    ((isBessel_iff hL ξ').1 hb) t
  have h1 : ∑ a, peierlsTerm L U t (ξ a) ≤ ∑ a, pterm t (ip L (ξ a) (ξ a)) (en L U' (ξ a) (ξ a)) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [peierlsTerm_eq]
    refine pterm_anti ht (ip_self_nonneg L _) (en_mono hL hU' hB' hU hB (hsm a) fun X hX => ?_)
    refine hsum X (fun i => ?_) fun i => ?_
    · by_contra hi
      exact hX (eq_zero_of_mem (hξ a) (i := Sum.inl i) hi)
    · by_contra hi
      exact hX (eq_zero_of_mem (hξ a) (i := Sum.inr i) hi)
  refine (ENNReal.ofReal_le_ofReal (h1.trans hmain)).trans ?_
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
  exact mul_le_mul'
    (sum_exp_le_regionTrace hL G D₁ U₁ t _ (fun i => hV₁ _ (e₁ i).2) ho₁)
    (sum_exp_le_regionTrace hL H D₂ U₂ t _ (fun i => hV₂ _ (e₂ i).2) ho₂)

end BoseGas2D.Gas.Colouring
