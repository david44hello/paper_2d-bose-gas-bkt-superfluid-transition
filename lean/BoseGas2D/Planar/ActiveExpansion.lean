-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.ActiveGraph
public import BoseGas2D.Planar.SpinCurvature

/-!
# Expansion over the active edges

If a density `w` on the circle is at least `1 - q`, it is the sum of the constant `1 - q` and a
nonnegative function of integral `q`. The product over the edges expands into a sum over the sets of
active edges. The correlation is at most the probability that the two sites are connected, and the
curvature is bounded by the probability that the twist is not a gradient on the active edges.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar.Active

/-! ### The circle -/

lemma eTurn_add (u v : UnitAddCircle) : eTurn (u + v) = eTurn u * eTurn v := by
  simp [eTurn, AddCircle.toCircle_add]

lemma norm_eTurn (u : UnitAddCircle) : ‖eTurn u‖ = 1 := by simp [eTurn]

lemma continuous_eTurn : Continuous eTurn :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

lemma eTurn_half : eTurn ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
  rw [eTurn, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  rw [← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

lemma isNoise_continuous {w : UnitAddCircle → ℝ} (hw : IsNoise w) : Continuous w :=
  isQuotientMap_quotient_mk'.continuous_iff.2 hw.smooth.continuous

/-- A smooth function on the circle is Lipschitz. -/
lemma isNoise_lipschitz {w : UnitAddCircle → ℝ} (hw : IsNoise w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : UnitAddCircle) (s : ℝ), w (u - (s : UnitAddCircle)) ≤ w u + M * |s| := by
  set f : ℝ → ℝ := fun s => w (s : UnitAddCircle) with hf
  have hper : ∀ s, f (s + 1) = f s := fun s => by simp [hf]
  have hd : ∀ s, deriv f (s + 1) = deriv f s := fun s => by
    rw [← deriv_comp_add_const f 1 s]
    congr 1
    funext t; exact hper t
  have hdc : Continuous (deriv f) := hw.smooth.continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hdc.continuousOn
  have hM' : ∀ s, ‖deriv f s‖ ≤ M := fun s => by
    obtain ⟨t, ht, hst⟩ := Function.Periodic.exists_mem_Ico₀ (f := deriv f) hd one_pos s
    rw [hst]; exact hM t ⟨ht.1, ht.2.le⟩
  refine ⟨M, (norm_nonneg _).trans (hM' 0), fun u s => ?_⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.univ) (x := t) (y := t - s)
    (fun x _ => (hw.smooth.differentiable (by norm_num)) x) (fun x _ => hM' x) convex_univ
    trivial trivial
  have h' : f (t - s) - f t ≤ M * |s| := by
    refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
    simp
  have e₁ : f (t - s) = w ((t : UnitAddCircle) - (s : UnitAddCircle)) := by
    simp only [hf, AddCircle.coe_sub]
  rw [e₁] at h'
  change w ((t : UnitAddCircle) - (s : UnitAddCircle)) ≤ w (t : UnitAddCircle) + M * |s|
  linarith

/-- Above a level that is not attained, a shift changes the density by a bounded factor. -/
lemma isNoise_exists_factor {w : UnitAddCircle → ℝ} (hw : IsNoise w) {c : ℝ} (hc : ∀ u, c < w u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : UnitAddCircle) (s : ℝ),
      w (u - (s : UnitAddCircle)) - c ≤ (1 + K * |s|) * (w u - c) := by
  obtain ⟨M, hM₀, hM⟩ := isNoise_lipschitz hw
  obtain ⟨v, -, hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (isNoise_continuous hw).continuousOn
  have hδ : 0 < w v - c := sub_pos.2 (hc v)
  refine ⟨M / (w v - c), by positivity, fun u s => ?_⟩
  have h₁ : w v - c ≤ w u - c := sub_le_sub_right (hv (Set.mem_univ u)) c
  have h₂ : M * |s| ≤ M / (w v - c) * |s| * (w u - c) := by
    calc M * |s| = M / (w v - c) * |s| * (w v - c) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have := hM u s
  linarith

lemma isProbabilityMeasure_circle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

attribute [local instance] isProbabilityMeasure_circle

/-- The excess of a density over the level `1 - q` has integral `q`. -/
lemma isNoise_integral_sub_level {w : UnitAddCircle → ℝ} (hw : IsNoise w) (q : ℝ) :
    ∫ u, (w u - (1 - q)) = q := by
  have hi : Integrable w :=
    (isNoise_continuous hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)
  rw [integral_sub hi (integrable_const _), hw.integral_eq_one]
  simp

/-! ### The parts of the partition function -/

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

lemma integrable_of_continuous {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {f : (ι → UnitAddCircle) → F} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

section Part

variable (src tgt : E → V) (G : UnitAddCircle → ℝ) (q : ℝ)

/-- The part of the weight with the set `A` of active edges. -/
def part (A : Finset E) (ω : E → UnitAddCircle) (σ : V → UnitAddCircle) : ℝ :=
  ∏ e, if e ∈ A then G (ω e - (σ (tgt e) - σ (src e))) else 1 - q

/-- The part of the partition function with the set `A` of active edges. -/
def partZ (A : Finset E) (ω : E → UnitAddCircle) : ℝ :=
  ∫ σ : V → UnitAddCircle, part src tgt G q A ω σ

open Classical in
/-- The part of the partition function on which the set of active edges has a property. -/
def eventZ (p : Finset E → Prop) (ω : E → UnitAddCircle) : ℝ :=
  ∑ A : Finset E, if p A then partZ src tgt G q A ω else 0

end Part

variable {src tgt : E → V} {G : UnitAddCircle → ℝ} {q : ℝ}

omit [Fintype V] in
lemma continuous_part (hG : Continuous G) (A : Finset E) :
    Continuous fun x : (E → UnitAddCircle) × (V → UnitAddCircle) =>
      part src tgt G q A x.1 x.2 := by
  unfold part
  refine continuous_finsetProd _ fun e _ => ?_
  split_ifs
  · exact hG.comp (by fun_prop)
  · exact continuous_const

omit [Fintype V] in
lemma continuous_part_right (hG : Continuous G) (A : Finset E) (ω : E → UnitAddCircle) :
    Continuous (part src tgt G q A ω) :=
  (continuous_part hG A).comp (by fun_prop : Continuous fun σ : V → UnitAddCircle => (ω, σ))

omit [Fintype V] in
lemma part_nonneg (hG₀ : ∀ u, 0 ≤ G u) (h₁ : q ≤ 1) (A : Finset E) (ω : E → UnitAddCircle)
    (σ : V → UnitAddCircle) : 0 ≤ part src tgt G q A ω σ :=
  Finset.prod_nonneg fun e _ => by
    split_ifs
    · exact hG₀ _
    · linarith

lemma partZ_nonneg (hG₀ : ∀ u, 0 ≤ G u) (h₁ : q ≤ 1) (A : Finset E) (ω : E → UnitAddCircle) :
    0 ≤ partZ src tgt G q A ω :=
  integral_nonneg fun σ => part_nonneg hG₀ h₁ A ω σ

lemma eventZ_nonneg (hG₀ : ∀ u, 0 ≤ G u) (h₁ : q ≤ 1) (p : Finset E → Prop)
    (ω : E → UnitAddCircle) : 0 ≤ eventZ src tgt G q p ω :=
  Finset.sum_nonneg fun A _ => by
    split_ifs
    · exact partZ_nonneg hG₀ h₁ A ω
    · exact le_rfl

omit [Fintype V] in
/-- At fixed spins, the integral over the disorder is the probability of the active set. -/
lemma integral_part (hGi : ∫ u, G u = q) (A : Finset E) (σ : V → UnitAddCircle) :
    ∫ ω : E → UnitAddCircle, part src tgt G q A ω σ = pr q A := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun _ : E => UnitAddCircle)
    fun e u => if e ∈ A then G (u - (σ (tgt e) - σ (src e))) else 1 - q
  refine h.trans (Finset.prod_congr rfl fun e _ => ?_)
  by_cases he : e ∈ A
  · simp only [he, ite_true]
    rw [integral_sub_right_eq_self G, hGi]
  · simp [he]

lemma integrable_partZ (hG : Continuous G) (A : Finset E) :
    Integrable (partZ src tgt G q A) := by
  have h : Integrable (fun x : (E → UnitAddCircle) × (V → UnitAddCircle) =>
      part src tgt G q A x.1 x.2) (volume.prod volume) :=
    (continuous_part hG A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact h.integral_prod_left

lemma integral_partZ (hG : Continuous G) (hGi : ∫ u, G u = q) (A : Finset E) :
    ∫ ω, partZ src tgt G q A ω = pr q A := by
  have h : Integrable (fun x : (E → UnitAddCircle) × (V → UnitAddCircle) =>
      part src tgt G q A x.1 x.2) (volume.prod volume) :=
    (continuous_part hG A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold partZ
  rw [integral_integral_swap h]
  simp [integral_part hGi]

lemma integrable_eventZ (hG : Continuous G) (p : Finset E → Prop) :
    Integrable (eventZ src tgt G q p) := by
  unfold eventZ
  refine integrable_finsetSum _ fun A _ => ?_
  by_cases hp : p A
  · simpa [hp] using integrable_partZ hG A
  · simp [hp]

lemma integral_eventZ (hG : Continuous G) (hGi : ∫ u, G u = q) (p : Finset E → Prop) :
    ∫ ω, eventZ src tgt G q p ω = prob q p := by
  unfold eventZ prob
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hp : p A
    · simpa [hp] using integral_partZ hG hGi A
    · simp [hp]
  · intro A _
    by_cases hp : p A
    · simpa [hp] using integrable_partZ hG A
    · simp [hp]

/-! ### The expansion -/

variable {w : UnitAddCircle → ℝ}

omit [Fintype V] in
lemma spinWeight_eq_sum (q : ℝ) (ω : E → UnitAddCircle) (σ : V → UnitAddCircle) :
    spinWeight src tgt w ω σ = ∑ A : Finset E, part src tgt (fun u => w u - (1 - q)) q A ω σ := by
  have h := Finset.prod_add (fun e => w (ω e - (σ (tgt e) - σ (src e))) - (1 - q))
    (fun _ => 1 - q) Finset.univ
  simp only [sub_add_cancel] at h
  rw [spinWeight, h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [part, ← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun e he => by simp [(Finset.mem_sdiff.1 he).2]
  · exact Finset.prod_congr rfl fun e he => by simp [he]

lemma partition_eq_sum (hw : Continuous w) (q : ℝ) (ω : E → UnitAddCircle) :
    partition src tgt w ω = ∑ A : Finset E, partZ src tgt (fun u => w u - (1 - q)) q A ω := by
  have hG : Continuous fun u => w u - (1 - q) := hw.sub continuous_const
  unfold partition partZ
  simp only [spinWeight_eq_sum q]
  exact integral_finsetSum _ fun A _ => integrable_of_continuous (continuous_part_right hG A ω)

lemma eventZ_le_partition (hw : Continuous w) (hq : ∀ u, 1 - q ≤ w u) (h₁ : q ≤ 1)
    (p : Finset E → Prop) (ω : E → UnitAddCircle) :
    eventZ src tgt (fun u => w u - (1 - q)) q p ω ≤ partition src tgt w ω := by
  rw [partition_eq_sum hw q, eventZ]
  refine Finset.sum_le_sum fun A _ => ?_
  split_ifs
  · exact le_rfl
  · exact partZ_nonneg (fun u => sub_nonneg.2 (hq u)) h₁ A ω

/-! ### Correlations -/

/-- If the two sites are not connected by active edges, rotating one component by half a turn
changes the sign of the correlation. -/
lemma integral_eTurn_mul_part (A : Finset E) {a b : V} (h : ¬ Conn src tgt A b a)
    (ω : E → UnitAddCircle) :
    ∫ σ : V → UnitAddCircle, eTurn (σ b - σ a) * (part src tgt G q A ω σ : ℂ) = 0 := by
  classical
  set φ : V → UnitAddCircle := fun x => if Conn src tgt A b x then ((1 / 2 : ℝ) : UnitAddCircle)
    else 0 with hφ
  have hpart : ∀ σ, part src tgt G q A ω (σ + φ) = part src tgt G q A ω σ := fun σ => by
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ A
    · have : φ (src e) = φ (tgt e) := by
        by_cases hc : Conn src tgt A b (tgt e)
        · simp only [hφ, (conn_src_iff he b).2 hc, hc]
        · simp only [hφ, mt (conn_src_iff he b).1 hc, hc]
      simp only [he, ite_true, Pi.add_apply, this, add_sub_add_right_eq_sub]
    · simp [he]
  have hturn : ∀ σ : V → UnitAddCircle, eTurn ((σ + φ) b - (σ + φ) a) = -eTurn (σ b - σ a) :=
    fun σ => by
      have hb : φ b = ((1 / 2 : ℝ) : UnitAddCircle) := by simp only [hφ, conn_refl, ite_true]
      have ha : φ a = 0 := by simp only [hφ, h, ite_false]
      rw [Pi.add_apply, Pi.add_apply, ha, hb, add_zero, add_sub_right_comm, eTurn_add, eTurn_half,
        mul_neg_one]
  have hinv := integral_add_right_eq_self (μ := (volume : Measure (V → UnitAddCircle)))
    (fun σ => eTurn (σ b - σ a) * (part src tgt G q A ω σ : ℂ)) φ
  simp only [hpart, hturn, neg_mul, integral_neg] at hinv
  exact self_eq_neg.1 hinv.symm

lemma norm_integral_eTurn_le (hw : Continuous w) (hq : ∀ u, 1 - q ≤ w u) (h₁ : q ≤ 1) (a b : V)
    (ω : E → UnitAddCircle) :
    ‖∫ σ : V → UnitAddCircle, eTurn (σ b - σ a) * (spinWeight src tgt w ω σ : ℂ)‖ ≤
      eventZ src tgt (fun u => w u - (1 - q)) q (fun A => Conn src tgt A b a) ω := by
  have hG : Continuous fun u => w u - (1 - q) := hw.sub continuous_const
  have hG₀ : ∀ u, 0 ≤ w u - (1 - q) := fun u => sub_nonneg.2 (hq u)
  have hcont : ∀ A : Finset E, Continuous fun σ : V → UnitAddCircle =>
      eTurn (σ b - σ a) * (part src tgt (fun u => w u - (1 - q)) q A ω σ : ℂ) := fun A =>
    (continuous_eTurn.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_part_right hG A ω))
  simp only [spinWeight_eq_sum q, Complex.ofReal_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun A _ => integrable_of_continuous (hcont A), eventZ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  by_cases h : Conn src tgt A b a
  · rw [ite_eq_left h]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun σ => ?_)))
    simp only [norm_mul, norm_eTurn, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (part_nonneg hG₀ h₁ A ω σ)
  · rw [ite_eq_right h, integral_eTurn_mul_part A h ω, norm_zero]

/-- A square over a larger number. -/
lemma sq_div_le_of_le {x y z : ℝ} (hx : |x| ≤ y) (hyz : y ≤ z) : x ^ 2 / z ≤ y := by
  have hy : 0 ≤ y := (abs_nonneg x).trans hx
  rcases (hy.trans hyz).eq_or_lt with h | h
  · rw [← h, div_zero]; exact hy
  · rw [div_le_iff₀ h, ← sq_abs]
    nlinarith [abs_nonneg x]

/-- The correlation is at most the probability that the two sites are connected. -/
theorem corr_le_prob (hw : IsNoise w) (h₁ : q ≤ 1) (hq : ∀ u, 1 - q ≤ w u) (a b : V) :
    corr src tgt w a b ≤ prob q (fun A => Conn src tgt A b a) := by
  have hG : Continuous fun u => w u - (1 - q) := (isNoise_continuous hw).sub continuous_const
  have hG₀ : ∀ u, 0 ≤ w u - (1 - q) := fun u => sub_nonneg.2 (hq u)
  have hGi : ∫ u, (w u - (1 - q)) = q := isNoise_integral_sub_level hw q
  have hZ : ∀ ω, 0 ≤ partition src tgt w ω := fun ω =>
    (eventZ_nonneg hG₀ h₁ (fun _ => False) ω).trans
      (eventZ_le_partition (isNoise_continuous hw) hq h₁ _ ω)
  rw [← integral_eventZ (src := src) (tgt := tgt) hG hGi]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) (integrable_eventZ hG _)
    (Filter.Eventually.of_forall fun ω => ?_)
  · exact mul_nonneg (sq_nonneg _) (hZ ω)
  · have h := norm_integral_eTurn_le (src := src) (tgt := tgt) (isNoise_continuous hw) hq h₁ a b ω
    refine le_trans (le_of_eq ?_) (sq_div_le_of_le ((abs_norm _).trans_le h)
      (eventZ_le_partition (isNoise_continuous hw) hq h₁ _ ω))
    simp only [gibbsCorr, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hZ ω)]
    rcases (hZ ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · field_simp

/-! ### The curvature -/

omit [Fintype V] in
/-- A shift of the disorder changes each part by a bounded factor. -/
lemma part_shiftBy_le {K : ℝ} (hK₀ : 0 ≤ K) (hG₀ : ∀ u, 0 ≤ G u) (h₁ : q ≤ 1)
    (hK : ∀ (u : UnitAddCircle) (s : ℝ), G (u - (s : UnitAddCircle)) ≤ (1 + K * |s|) * G u)
    (h : E → ℝ) (τ : ℝ) (A : Finset E) (ω : E → UnitAddCircle) (σ : V → UnitAddCircle) :
    part src tgt G q A (shiftBy h τ ω) σ ≤
      Real.exp (K * (∑ e, |h e|) * |τ|) * part src tgt G q A ω σ := by
  have hexp : Real.exp (K * (∑ e, |h e|) * |τ|) = ∏ e, Real.exp (K * |τ * h e|) := by
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [abs_mul]; ring
  rw [hexp, part, part, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_
  · split_ifs
    · exact hG₀ _
    · linarith
  · split_ifs
    · have e₁ : shiftBy h τ ω e - (σ (tgt e) - σ (src e)) =
          ω e - (σ (tgt e) - σ (src e)) - ((τ * h e : ℝ) : UnitAddCircle) := by
        simp only [shiftBy]; abel
      rw [e₁]
      refine (hK _ _).trans (mul_le_mul_of_nonneg_right ?_ (hG₀ _))
      linarith [Real.add_one_le_exp (K * |τ * h e|)]
    · have : 1 ≤ Real.exp (K * |τ * h e|) := Real.one_le_exp (by positivity)
      nlinarith

lemma partZ_shiftBy_le (hG : Continuous G) {K : ℝ} (hK₀ : 0 ≤ K) (hG₀ : ∀ u, 0 ≤ G u)
    (h₁ : q ≤ 1)
    (hK : ∀ (u : UnitAddCircle) (s : ℝ), G (u - (s : UnitAddCircle)) ≤ (1 + K * |s|) * G u)
    (h : E → ℝ) (τ : ℝ) (A : Finset E) (ω : E → UnitAddCircle) :
    partZ src tgt G q A (shiftBy h τ ω) ≤
      Real.exp (K * (∑ e, |h e|) * |τ|) * partZ src tgt G q A ω := by
  unfold partZ
  rw [← integral_const_mul]
  exact integral_mono (integrable_of_continuous (continuous_part_right hG A _))
    ((integrable_of_continuous (continuous_part_right hG A ω)).const_mul _)
    fun σ => part_shiftBy_le hK₀ hG₀ h₁ hK h τ A ω σ

omit [Fintype E] [DecidableEq E] in
lemma shiftBy_neg_shiftBy (h : E → ℝ) (τ : ℝ) (ω : E → UnitAddCircle) :
    shiftBy h (-τ) (shiftBy h τ ω) = ω := by
  funext e; simp [shiftBy]

omit [Fintype E] [DecidableEq E] in
lemma shiftBy_zero (h : E → ℝ) (ω : E → UnitAddCircle) : shiftBy h 0 ω = ω := by
  funext e; simp [shiftBy]

lemma abs_partZ_shiftBy_sub_le (hG : Continuous G) {K : ℝ} (hK₀ : 0 ≤ K) (hG₀ : ∀ u, 0 ≤ G u)
    (h₁ : q ≤ 1)
    (hK : ∀ (u : UnitAddCircle) (s : ℝ), G (u - (s : UnitAddCircle)) ≤ (1 + K * |s|) * G u)
    (h : E → ℝ) {τ : ℝ} (hτ : K * (∑ e, |h e|) * |τ| ≤ 1) (A : Finset E) (ω : E → UnitAddCircle) :
    |partZ src tgt G q A (shiftBy h τ ω) - partZ src tgt G q A ω| ≤
      2 * (K * (∑ e, |h e|) * |τ|) * partZ src tgt G q A ω := by
  have hx : 0 ≤ K * (∑ e, |h e|) * |τ| := by positivity
  have a₁ := partZ_shiftBy_le (src := src) (tgt := tgt) hG hK₀ hG₀ h₁ hK h τ A ω
  have a₂ := partZ_shiftBy_le (src := src) (tgt := tgt) hG hK₀ hG₀ h₁ hK h (-τ) A (shiftBy h τ ω)
  rw [shiftBy_neg_shiftBy, abs_neg] at a₂
  have p₁ := partZ_nonneg (src := src) (tgt := tgt) hG₀ h₁ A ω
  have p₂ := partZ_nonneg (src := src) (tgt := tgt) hG₀ h₁ A (shiftBy h τ ω)
  have b := Real.abs_exp_sub_one_le (x := K * (∑ e, |h e|) * |τ|) (by rwa [abs_of_nonneg hx])
  rw [abs_of_nonneg hx] at b
  have b' := (abs_le.1 b).2
  have b₀ := Real.one_le_exp hx
  set X := Real.exp (K * (∑ e, |h e|) * |τ|)
  set y := K * (∑ e, |h e|) * |τ|
  set P := partZ src tgt G q A ω
  set Q := partZ src tgt G q A (shiftBy h τ ω)
  have c : (X - 1) * P ≤ 2 * y * P := mul_le_mul_of_nonneg_right b' p₁
  rw [abs_le]
  constructor
  · rcases le_total P Q with hPQ | hPQ
    · have : 0 ≤ 2 * y * P := by positivity
      linarith
    · have : (X - 1) * Q ≤ (X - 1) * P := mul_le_mul_of_nonneg_left hPQ (by linarith)
      linarith
  · linarith

/-- If the shift is a gradient on the active edges, it does not change the part. -/
lemma partZ_shiftBy_eq (h : E → ℝ) (A : Finset E) {φ : V → ℝ}
    (hφ : ∀ e ∈ A, φ (tgt e) - φ (src e) = h e) (τ : ℝ) (ω : E → UnitAddCircle) :
    partZ src tgt G q A (shiftBy h τ ω) = partZ src tgt G q A ω := by
  unfold partZ
  rw [← integral_add_right_eq_self (μ := (volume : Measure (V → UnitAddCircle)))
    (fun σ => part src tgt G q A ω σ) fun x => ((τ * φ x : ℝ) : UnitAddCircle)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ A
  · simp only [he, ite_true, shiftBy, Pi.add_apply]
    congr 1
    rw [← hφ e he, mul_sub, AddCircle.coe_sub]
    abel
  · simp [he]

/-- The slope is bounded by the part on which the shift is not a gradient. -/
lemma abs_slope_le (hw : IsNoise w) (h₁ : q ≤ 1) (hq : ∀ u, 1 - q ≤ w u) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ (u : UnitAddCircle) (s : ℝ),
      w (u - (s : UnitAddCircle)) - (1 - q) ≤ (1 + K * |s|) * (w u - (1 - q)))
    (h : E → ℝ) {p : Finset E → Prop}
    (hp : ∀ A, ¬ p A → ∃ φ : V → ℝ, ∀ e ∈ A, φ (tgt e) - φ (src e) = h e)
    (ω : E → UnitAddCircle) :
    |slope src tgt w h ω| ≤
      2 * K * (∑ e, |h e|) * eventZ src tgt (fun u => w u - (1 - q)) q p ω := by
  have hG : Continuous fun u => w u - (1 - q) := (isNoise_continuous hw).sub continuous_const
  have hG₀ : ∀ u, 0 ≤ w u - (1 - q) := fun u => sub_nonneg.2 (hq u)
  have hE := eventZ_nonneg (src := src) (tgt := tgt) hG₀ h₁ p ω
  have hev : ∀ᶠ τ : ℝ in nhds 0, K * (∑ e, |h e|) * |τ| ≤ 1 := by
    have hc : Continuous fun τ : ℝ => K * (∑ e, |h e|) * |τ| := by fun_prop
    have := hc.tendsto 0
    simp only [abs_zero, mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun τ hτ => le_of_lt hτ
  have hS : 0 ≤ ∑ e, |h e| := Finset.sum_nonneg fun e _ => abs_nonneg (h e)
  have hc₀ : 0 ≤ 2 * K * ∑ e, |h e| := mul_nonneg (mul_nonneg zero_le_two hK₀) hS
  rw [← Real.norm_eq_abs, slope]
  refine norm_deriv_le_of_lip' (𝕜 := ℝ) (mul_nonneg hc₀ hE) (hev.mono fun τ hτ => ?_)
  rw [shiftBy_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    partition_eq_sum (isNoise_continuous hw) q, partition_eq_sum (isNoise_continuous hw) q,
    ← Finset.sum_sub_distrib,
    eventZ, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  by_cases hA : p A
  · rw [ite_eq_left hA]
    refine (abs_partZ_shiftBy_sub_le hG hK₀ hG₀ h₁ hK h hτ A ω).trans (le_of_eq (by ring))
  · obtain ⟨φ, hφ⟩ := hp A hA
    rw [ite_eq_right hA, partZ_shiftBy_eq h A hφ, sub_self, abs_zero, mul_zero, zero_mul]

/-- The curvature is bounded by the probability that the twist is not a gradient on the active
edges. -/
theorem curvature_le_prob (hw : IsNoise w) (h₁ : q ≤ 1) (hq : ∀ u, 1 - q ≤ w u) {K : ℝ}
    (hK₀ : 0 ≤ K)
    (hK : ∀ (u : UnitAddCircle) (s : ℝ),
      w (u - (s : UnitAddCircle)) - (1 - q) ≤ (1 + K * |s|) * (w u - (1 - q)))
    (h : E → ℝ) {p : Finset E → Prop}
    (hp : ∀ A, ¬ p A → ∃ φ : V → ℝ, ∀ e ∈ A, φ (tgt e) - φ (src e) = h e) :
    curvature src tgt w h ≤ (2 * K * ∑ e, |h e|) ^ 2 * prob q p := by
  have hG : Continuous fun u => w u - (1 - q) := (isNoise_continuous hw).sub continuous_const
  have hG₀ : ∀ u, 0 ≤ w u - (1 - q) := fun u => sub_nonneg.2 (hq u)
  have hGi : ∫ u, (w u - (1 - q)) = q := isNoise_integral_sub_level hw q
  set c : ℝ := 2 * K * ∑ e, |h e| with hc
  have hc₀ : 0 ≤ c := by positivity
  rw [curvature_eq hw, ← integral_eventZ (src := src) (tgt := tgt) hG hGi, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
    ((integrable_eventZ hG _).const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
  · exact div_nonneg (sq_nonneg _) ((eventZ_nonneg hG₀ h₁ (fun _ => False) ω).trans
      (eventZ_le_partition (isNoise_continuous hw) hq h₁ _ ω))
  · have hs := abs_slope_le (src := src) (tgt := tgt) hw h₁ hq hK₀ hK h hp ω
    have hE := eventZ_nonneg (src := src) (tgt := tgt) hG₀ h₁ p ω
    have hEZ := eventZ_le_partition (src := src) (tgt := tgt) (isNoise_continuous hw) hq h₁ p ω
    rw [← hc] at hs
    have hm := sq_div_le_of_le (abs_of_nonneg hE).le hEZ
    calc slope src tgt w h ω ^ 2 / partition src tgt w ω
        ≤ (c * eventZ src tgt (fun u => w u - (1 - q)) q p ω) ^ 2 / partition src tgt w ω := by
          refine div_le_div_of_nonneg_right ?_ (hE.trans hEZ)
          rw [← sq_abs (slope src tgt w h ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      _ = c ^ 2 * (eventZ src tgt (fun u => w u - (1 - q)) q p ω ^ 2 / partition src tgt w ω) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)

end BoseGas2D.Planar.Active
