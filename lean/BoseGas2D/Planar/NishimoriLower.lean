-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.NishimoriNoise
public import BoseGas2D.Planar.SpinCurvature
public import BoseGas2D.Planar.Torus

/-!
# Lower bounds from the synchronization theorem

The open test of Theorem 2.1 bounds the correlation from below on the torus. It only uses the edges
near its two sites, so the same test works on a finite part of the plane. The winding test bounds
the curvature from below.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Planar

namespace Nishimori

variable {w : UnitAddCircle → ℝ}

/-- The law of the disorder. -/
abbrev noiseLaw (E : Type*) [Fintype E] (w : UnitAddCircle → ℝ) : Measure (E → UnitAddCircle) :=
  Measure.pi fun _ : E => circleLaw w

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] {src tgt : E → V}

omit [Fintype V] [Fintype E] in
lemma signal_zero (h : E → ℝ) (θ : V → UnitAddCircle) (ω : E → UnitAddCircle) :
    signal src tgt h 0 θ ω = signal src tgt 0 0 θ ω := by
  funext e; simp [signal]

/-- A test with mean `u e(θ_b - θ_a)` at all phases `θ` bounds the correlation from below. -/
lemma sq_le_corr_of_mean (hw : IsNoise w) (a b : V) {U : (E → UnitAddCircle) → ℂ}
    (hU : Measurable U) (hU1 : ∀ y, ‖U y‖ ≤ 1) {u : ℝ}
    (hmean : ∀ θ : V → UnitAddCircle, ∫ ω, U (signal src tgt 0 0 θ ω) ∂(noiseLaw E w) =
      u * eTurn (θ b - θ a)) :
    u ^ 2 ≤ corr src tgt w a b := by
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have h := test_sq_le_corr (src := src) (tgt := tgt) hw a b hU hU1
  have e : ∀ θ : V → UnitAddCircle, ∫ ω : E → UnitAddCircle,
      U (signal src tgt 0 0 θ ω) * (starRingEnd ℂ) (eTurn (θ b - θ a)) *
        ((∏ e, w (ω e) : ℝ) : ℂ) = (u : ℂ) := by
    intro θ
    rw [integral_mul_weight hw fun ω => U (signal src tgt 0 0 θ ω) *
      (starRingEnd ℂ) (eTurn (θ b - θ a)), integral_mul_const, hmean, mul_assoc,
      mul_comm (eTurn _), Projection.conj_mul_eTurn, mul_one]
  simp only [e] at h
  simpa using h

end Graph

/-- The square of the lower bound for the mean of the open test. -/
lemma sq_power {c α u : ℝ} (hc : 0 < c) {D : ℕ} (h : c * (1 + (D : ℝ)) ^ (-α) ≤ u) :
    c ^ 2 * (1 + (D : ℝ)) ^ (-(2 * α)) ≤ u ^ 2 := by
  have hD : (0 : ℝ) < 1 + D := by positivity
  have e : (1 + (D : ℝ)) ^ (-(2 * α)) = ((1 + (D : ℝ)) ^ (-α)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    congr 1
    push_cast
    ring
  rw [e, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h 2

/-! ### The torus -/

lemma torus_corr_ge {n : ℕ} [NeZero n] (hw : IsNoise w) {α c C : ℝ} (hc : 0 < c) {a b : Vertex n}
    (h : HasOpenTest (noErasure n) (fun _ _ => lineLaw w) α c C a b) :
    c ^ 2 * (1 + (supDist a b : ℝ)) ^ (-(2 * α)) ≤ corr torusSrc target w a b := by
  obtain ⟨U, hU, hU1, -, -, u, hu, hmean⟩ := h
  refine (sq_power hc hu).trans (sq_le_corr_of_mean hw a b (hU fun _ => false)
    (fun y => hU1 y _) fun θ => ?_)
  rw [← hmean θ, expectation_eq hw θ 0 hU]
  simp only [signal_zero (twist n)]

lemma torus_curvature_ge {n : ℕ} [NeZero n] (hw : IsNoise w)
    (h : HasWindingTest (noErasure n) fun _ _ => lineLaw w) :
    Real.pi ^ 2 ≤ curvature torusSrc target w (twist n) := by
  obtain ⟨W, hW, hW1, -, -, z, hz, hmean⟩ := h
  refine curvature_ge_of_test hw (twist n) (hW fun _ => false) (fun y => hW1 y _) hz fun τ => ?_
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have e : ∀ θ : Vertex n → UnitAddCircle, ∫ ω : Edge n → UnitAddCircle,
      W (signal torusSrc target (twist n) τ θ ω) (fun _ => false) * ((∏ e, w (ω e) : ℝ) : ℂ) =
        z * eTurn (τ : UnitAddCircle) := fun θ => by
    rw [integral_mul_weight hw fun ω => W (signal torusSrc target (twist n) τ θ ω) fun _ => false,
      ← expectation_eq hw θ τ hW, hmean]
  simp only [e]
  simp

/-! ### A square of the plane inside the torus -/

/-- The projection of the plane to the torus. -/
def proj (n : ℕ) (x : Site) : Vertex n := ((x.1 : ZMod n), (x.2 : ZMod n))

/-- The square of radius `R` about a site. -/
def square (a : Site) (R : ℕ) : Finset Site :=
  Finset.Icc (a.1 - R) (a.1 + R) ×ˢ Finset.Icc (a.2 - R) (a.2 + R)

lemma mem_square {a x : Site} {R : ℕ} : x ∈ square a R ↔ siteDist x a ≤ R := by
  simp only [square, Finset.mem_product, Finset.mem_Icc, siteDist]
  omega

lemma siteDist_comm (a b : Site) : siteDist a b = siteDist b a := by
  simp only [siteDist]; omega

lemma intCast_injOn {n : ℕ} {R : ℕ} (hn : 2 * R < n) {s x y : ℤ} (hx : (x - s).natAbs ≤ R)
    (hy : (y - s).natAbs ≤ R) (h : (x : ZMod n) = y) : x = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have h0 : y - x = 0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

lemma proj_injOn {n R : ℕ} (hn : 2 * R < n) {a x y : Site} (hx : x ∈ square a R)
    (hy : y ∈ square a R) (h : proj n x = proj n y) : x = y := by
  rw [mem_square, siteDist] at hx hy
  simp only [proj, Prod.mk.injEq] at h
  exact Prod.ext (intCast_injOn hn (s := a.1) (by omega) (by omega) h.1)
    (intCast_injOn hn (s := a.2) (by omega) (by omega) h.2)

lemma circ_intCast {n : ℕ} [NeZero n] {z : ℤ} (h : 2 * z.natAbs < n) :
    circ (z : ZMod n) = z.natAbs := by
  have : (z : ZMod n).valMinAbs = z := (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by
    rw [mem_Ioc]; omega⟩
  rw [circ, this]

lemma supDist_proj {n : ℕ} [NeZero n] {a b : Site} (h : 2 * siteDist a b < n) :
    supDist (proj n a) (proj n b) = siteDist a b := by
  rw [siteDist] at h
  rw [supDist_def]
  simp only [proj, ← Int.cast_sub]
  rw [circ_intCast (by omega), circ_intCast (by omega), siteDist]

/-- Vertices of the torus near a projected site lift to the plane. -/
lemma exists_lift {n : ℕ} [NeZero n] (a : Site) (x : Vertex n) :
    ∃ y : Site, proj n y = x ∧ siteDist y a = supDist x (proj n a) := by
  refine ⟨(a.1 + (x.1 - a.1).valMinAbs, a.2 + (x.2 - a.2).valMinAbs), ?_, ?_⟩
  · simp [proj]
  · simp [siteDist, supDist, proj]

lemma proj_siteTarget (n : ℕ) (e : Site × Dir) :
    proj n (siteTarget e) = target (proj n e.1, e.2) := by
  obtain ⟨x, _ | _⟩ := e <;> simp [proj, siteTarget, target]

lemma siteDist_target (e : Site × Dir) (a : Site) :
    siteDist (siteTarget e) a ≤ siteDist e.1 a + 1 := by
  obtain ⟨x, _ | _⟩ := e <;> simp only [siteDist, siteTarget] <;> omega

/-- The embedding of the bonds. -/
def projEdge (n : ℕ) (Λ : Finset Site) (e : BoxEdge Λ) : Edge n := (proj n e.1.1, e.1.2)

lemma projEdge_injective {n R : ℕ} (hn : 2 * R < n) (a : Site) :
    Function.Injective (projEdge n (square a R)) := by
  rintro ⟨⟨x, d⟩, hx, _⟩ ⟨⟨y, d'⟩, hy, _⟩ h
  simp only [projEdge, Prod.mk.injEq] at h
  obtain rfl := proj_injOn hn hx hy h.1
  obtain rfl := h.2
  rfl

lemma projVertex_injective {n R : ℕ} (hn : 2 * R < n) (a : Site) :
    Function.Injective fun x : {x // x ∈ square a R} => proj n x := fun x y h =>
  Subtype.ext (proj_injOn hn x.2 y.2 h)

/-- The edges of the torus near a site come from the square. -/
lemma exists_projEdge {n R : ℕ} [NeZero n] (a : Site) {e : Edge n}
    (he : supDist e.1 (proj n a) ≤ R) : ∃ e', projEdge n (square a (R + 1)) e' = e := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, hy, hd⟩ := exists_lift a x
  have h := siteDist_target (y, d) a
  simp only at he h
  refine ⟨⟨(y, d), mem_square.2 (by simp only; omega), mem_square.2 (by omega)⟩, ?_⟩
  simp [projEdge, hy]

lemma measurable_extend {ι ι' : Type*} (i : ι → ι') :
    Measurable fun y : ι → UnitAddCircle => Function.extend i y 0 := by
  classical
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : ∃ k, i k = j
  · simp only [Function.extend_def, h, dite_true]
    exact measurable_pi_apply _
  · simp only [Function.extend_def, h, dite_false]
    exact measurable_const

/-- The open test on the torus, used on a square of the plane. -/
lemma square_corr_ge {n R : ℕ} [NeZero n] (hw : IsNoise w) {α c C : ℝ} (hc : 0 < c) {a b : Site}
    (hR : C * (1 + (siteDist a b : ℝ)) ≤ R) (hab : siteDist a b ≤ R) (hn : 2 * (R + 1) < n)
    (h : HasOpenTest (noErasure n) (fun _ _ => lineLaw w) α c C (proj n a) (proj n b))
    (ha : a ∈ square a (R + 1)) (hb : b ∈ square a (R + 1)) :
    c ^ 2 * (1 + (siteDist a b : ℝ)) ^ (-(2 * α)) ≤
      corr (boxSrc (square a (R + 1))) (boxTgt (square a (R + 1))) w ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨U, hU, hU1, -, hloc, u, hu, hmean⟩ := h
  have hD : supDist (proj n a) (proj n b) = siteDist a b := supDist_proj (by omega)
  rw [hD] at hu hloc
  set Λ := square a (R + 1)
  have hE : Function.Injective (projEdge n Λ) := projEdge_injective hn a
  have hV := projVertex_injective hn a
  refine (sq_power hc hu).trans (sq_le_corr_of_mean hw _ _
    (U := fun y => U (Function.extend (projEdge n Λ) y 0) fun _ => false)
    ((hU _).comp (measurable_extend _)) (fun y => hU1 _ _) fun θ' => ?_)
  -- phases on the torus that agree with `θ'` on the square
  set θ : Vertex n → UnitAddCircle := Function.extend (fun x : {x // x ∈ Λ} => proj n x) θ' 0
  have hθ : ∀ x : {x // x ∈ Λ}, θ (proj n x) = θ' x := fun x => hV.extend_apply θ' 0 x
  have hp := measurePreserving_edges hw hE
  have hsig : Continuous fun ω' : BoxEdge Λ → UnitAddCircle =>
      signal (boxSrc Λ) (boxTgt Λ) 0 0 θ' ω' := by unfold signal; fun_prop
  have hm : Measurable fun ω' : BoxEdge Λ → UnitAddCircle =>
      U (Function.extend (projEdge n Λ) (signal (boxSrc Λ) (boxTgt Λ) 0 0 θ' ω') 0)
        fun _ => false :=
    ((hU _).comp (measurable_extend _)).comp hsig.measurable
  have hmean' := hmean θ
  rw [expectation_eq hw θ 0 hU, hθ ⟨a, ha⟩, hθ ⟨b, hb⟩] at hmean'
  rw [← hmean', noiseLaw, ← hp.map_eq,
    integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  refine hloc _ _ _ _ fun e he => ⟨?_, rfl⟩
  obtain ⟨e', rfl⟩ : ∃ e', projEdge n Λ e' = e := exists_projEdge (R := R) a (e := e) (by exact_mod_cast he.trans hR)
  rw [hE.extend_apply]
  have h₁ : θ (target (projEdge n Λ e')) = θ' (boxTgt Λ e') := by
    rw [← hθ, projEdge, ← proj_siteTarget]; rfl
  have h₂ : θ (torusSrc (projEdge n Λ e')) = θ' (boxSrc Λ e') := by
    rw [← hθ]; rfl
  simp only [signal, h₁, h₂, zero_mul]

/-! ### Large `β` -/

/-- Theorem 2.1 for the noise `w_β` without erasures. -/
theorem exists_tests {α : ℝ} (hα : 0 < α) :
    ∃ β₀ c C : ℝ, 0 < β₀ ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ β, β₀ ≤ β → ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      HasWindingTest (noErasure n) (fun _ _ => lineLaw (vonMises β)) ∧
      ∀ a b : Vertex n,
        HasOpenTest (noErasure n) (fun _ _ => lineLaw (vonMises β)) α c C a b := by
  obtain ⟨p₀, σ₀, c, C, hp₀, hσ₀, hc, -, n₀, H⟩ := planar_synchronization α hα
  obtain ⟨β₀, hβ₀, hσ⟩ := vonMises_second_moment (ε := σ₀ ^ 2) (by positivity)
  exact ⟨β₀, c, C, hβ₀, hc, n₀, fun β hβ n _ hn => H n hn 0 σ₀ hp₀.le hσ₀.le le_rfl _
    (erasureBound_noErasure n) _
    (errorLaw_lineLaw (isNoise_vonMises β) (vonMises_neg β) (hσ β hβ))⟩

/-- The lower bounds for the correlations on the torus and on a finite part of the plane. -/
theorem exists_corr_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ β, β₀ ≤ β →
      (∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ a b : Vertex n,
        c * (1 + (supDist a b : ℝ)) ^ (-ε) ≤ corr torusSrc target (vonMises β) a b) ∧
      ∀ a b : Site, ∃ Λ : Finset Site,
        c * (1 + (siteDist a b : ℝ)) ^ (-ε) ≤ boxCorr Λ (vonMises β) a b := by
  obtain ⟨β₀, c, C, hβ₀, hc, n₀, H⟩ := exists_tests (half_pos hε)
  have e : 2 * (ε / 2) = ε := by ring
  refine ⟨β₀, c ^ 2, hβ₀, by positivity, n₀, fun β hβ => ⟨fun n _ hn a b => ?_, fun a b => ?_⟩⟩
  · have h := torus_corr_ge (isNoise_vonMises β) hc ((H β hβ n hn).2 a b)
    rwa [e] at h
  · set R : ℕ := max ⌈C * (1 + (siteDist a b : ℝ))⌉₊ (siteDist a b)
    have hR : C * (1 + (siteDist a b : ℝ)) ≤ R :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ _))
    have hab : siteDist a b ≤ R := le_max_right _ _
    have ha : a ∈ square a (R + 1) := mem_square.2 (by simp [siteDist])
    have hb : b ∈ square a (R + 1) := mem_square.2 (by rw [siteDist_comm]; omega)
    have hn : NeZero (n₀ + 2 * R + 3) := ⟨by omega⟩
    refine ⟨square a (R + 1), ?_⟩
    have h := square_corr_ge (isNoise_vonMises β) hc hR hab (by omega)
      ((H β hβ (n₀ + 2 * R + 3) (by omega)).2 _ _) ha hb
    rw [e] at h
    rwa [boxCorr, dite_eq_left ⟨ha, hb⟩]

end Nishimori

end BoseGas2D.Planar
