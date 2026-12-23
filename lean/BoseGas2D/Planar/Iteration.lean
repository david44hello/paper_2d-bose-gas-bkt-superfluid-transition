-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Iterate

/-!
# Decay of the marks

The recursion of Lemma 4.1. With the voting threshold fixed first and the noise small afterwards,
the cost of a mark at the scale `r_j` is at most `ε / r_j^H`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

open ScaleState

variable {n : ℕ} [NeZero n]

/-! ### The tests as averages -/

lemma abs_cutoff_sub_le {r a b : ℕ} (hr : 0 < r) (hab : a < b) (z x y : Vertex n)
    (h : supDist x y ≤ 1) :
    |cutoff r a b z x - cutoff r a b z y| ≤ 1 / (((b : ℝ) - a) * r) := by
  have h₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have h₁ : (a : ℝ) < b := by exact_mod_cast hab
  have h₃ : 0 < ((b : ℝ) - a) * r := mul_pos (by linarith) h₀
  have t₁ := supDist_triangle x y z
  have t₂ := supDist_triangle y x z
  rw [supDist_comm y x] at t₂
  have d : |((b : ℝ) * r - supDist x z) / ((b - a) * r) - ((b : ℝ) * r - supDist y z) / ((b - a) * r)| ≤
      1 / (((b : ℝ) - a) * r) := by
    rw [← sub_div, abs_div, abs_of_pos h₃]
    refine div_le_div_of_nonneg_right ?_ h₃.le
    have a₁ : (supDist x z : ℝ) ≤ supDist y z + 1 := by
      exact_mod_cast (by omega : supDist x z ≤ supDist y z + 1)
    have a₂ : (supDist y z : ℝ) ≤ supDist x z + 1 := by
      exact_mod_cast (by omega : supDist y z ≤ supDist x z + 1)
    rw [abs_le]; constructor <;> linarith
  unfold cutoff
  refine le_trans ?_ d
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- The transposed curl of a cutoff is small and lives near the ramp. -/
lemma abs_cocurl_cutoff_le {r a b : ℕ} (hr : 0 < r) (hab : a < b) (z : Vertex n) (e : Edge n) :
    |cocurl (cutoff r a b z) e| ≤ 1 / (((b : ℝ) - a) * r) := by
  obtain ⟨x, _ | _⟩ := e
  · exact abs_cutoff_sub_le hr hab z x (x.1, x.2 - 1) (by rw [supDist_comm]; exact supDist_south x)
  · exact abs_cutoff_sub_le hr hab z (x.1 - 1, x.2) x (supDist_west x)

lemma cocurl_cutoff_support {r a b : ℕ} (hab : a < b) {z : Vertex n} {e : Edge n}
    (h : cocurl (cutoff r a b z) e ≠ 0) : supDist e.1 z ≤ b * r := by
  by_contra hc
  push Not at hc
  apply h
  obtain ⟨x, _ | _⟩ := e
  · have t := supDist_triangle x (x.1, x.2 - 1) z
    have := supDist_south x
    rw [supDist_comm] at this
    simp only at hc
    simp only [cocurl, cutoff_eq_zero hab hc.le,
      cutoff_eq_zero hab (show b * r ≤ supDist (x.1, x.2 - 1) z by omega), sub_self]
  · have t := supDist_triangle x (x.1 - 1, x.2) z
    have := supDist_west x
    rw [supDist_comm] at this
    simp only at hc
    simp only [cocurl, cutoff_eq_zero hab hc.le,
      cutoff_eq_zero hab (show b * r ≤ supDist (x.1 - 1, x.2) z by omega), sub_self]

variable {σ : ℝ} {ν : Edge n → Bool → Measure ℝ} {η : ℝ}

lemma integrable_states_sq (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (j : ℕ) (g : Edge n → ℝ) (m : Mask n) :
    Integrable (fun ξ => (∑ e, g e * (states ν η j).E m ξ e) ^ 2) (errorMeasure ν m) := by
  have hP := hν.isProbability m
  choose C hC using fun i => transportAt_bdd (η := η) hν hn i m
  have hall : ∀ᵐ ξ ∂(errorMeasure ν m), ∀ i, ∀ e, |(transportAt ν η i m ξ e : ℝ)| ≤ C i :=
    ae_all_iff.2 hC
  refine Integrable.of_bound ((Finset.measurable_sum _ fun e _ =>
    (measurable_pi_iff.1 ((states ν η j).measurable_E m) e).const_mul _).pow_const 2).aestronglyMeasurable
    ((∑ e, |g e| * (1 / 2 + ∑ i ∈ Finset.range j, C i)) ^ 2) ?_
  filter_upwards [hall, hν.ae_generic hn m] with ξ hξ hgen
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun e _ => ?_)) 2
  rw [abs_mul, states_E]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hgen.2 e)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hξ i e)))) (abs_nonneg _)

/-- Chebyshev's inequality for a test. -/
lemma testTail_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (j a b : ℕ) (m : Mask n) (z : Vertex n) :
    (states ν η j).testTail ν a b m z ≤ 4 * ∫ ξ, (∑ e, cocurl (cutoff (scale j) a b z) e *
      (states ν η j).E m ξ e) ^ 2 ∂(errorMeasure ν m) := by
  have hP := hν.isProbability m
  have h := mul_meas_ge_le_integral_of_nonneg (μ := errorMeasure ν m)
    (f := fun ξ => (∑ e, cocurl (cutoff (scale j) a b z) e * (states ν η j).E m ξ e) ^ 2)
    (Filter.Eventually.of_forall fun ξ => sq_nonneg _) (integrable_states_sq hν hn j _ m) (1 / 4)
  have hsub : {ξ | 1 / 2 ≤ |(states ν η j).testNoise a b m z ξ|} ⊆ {ξ | 1 / 4 ≤
      (∑ e, cocurl (cutoff (scale j) a b z) e * (states ν η j).E m ξ e) ^ 2} := by
    intro ξ hξ
    simp only [mem_setOf_eq] at hξ ⊢
    rw [← testNoise_eq, ← sq_abs]
    nlinarith [abs_nonneg ((states ν η j).testNoise a b m z ξ)]
  have h' : (states ν η j).testTail ν a b m z ≤ (errorMeasure ν m).real {ξ | 1 / 4 ≤
      (∑ e, cocurl (cutoff (scale j) a b z) e * (states ν η j).E m ξ e) ^ 2} :=
    measureReal_mono hsub (measure_ne_top _ _)
  linarith

/-! ### One step of the recursion -/

/-- The constant in the recursion. -/
def stepConst : ℝ := (4 * 2648 + 2) ^ 2 * ((4 * 301 + 2) ^ 2 * (4 * 301 + 2) ^ 2 +
  2 * (4 * 301 + 2) ^ 2 + 4 * (4 * 5 + 2) ^ 2 + (4 * 97 + 2) ^ 2)

lemma stepConst_pos : 0 < stepConst := by unfold stepConst; positivity

/-- The cost form of (3.1): if the marks cost at most `a` and the tests at most `q²`, the marks at the
next scale cost at most `C a (a + √η + q/√η)`. -/
theorem markCost_next_hasCost {r : ℕ} (S : ScaleState n r) (hν : ErrorLaw σ ν) (hn : 2 ≤ n)
    (hr : 1 ≤ r) {G : Finset (Vertex n)} (hG : IsNet r G) (hη : 0 < η) (hη2 : η < 1 / 2)
    {p a q : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hq : 0 < q)
    (hA : ∀ x, HasCost p (fun m => S.markCost ν m x) a)
    (h₁ : ∀ z, HasCost p (fun m => S.testTail ν 24 32 m z) (q ^ 2))
    (h₂ : ∀ z, HasCost p (fun m => S.testTail ν 72 80 m z) (q ^ 2))
    (h₃ : ∀ z, HasCost p (fun m => S.testTail ν 120 128 m z) (q ^ 2)) (y : Vertex n) :
    HasCost p (fun m => (S.next ν G η hr).markCost ν m y)
      (stepConst * (a * (a + √η + q / √η + q))) := by
  have hs : 0 < √η := Real.sqrt_pos.2 hη
  have hA0 : ∀ m x, 0 ≤ S.markCost ν m x := S.markCost_nonneg hν
  have hAd := S.dependsOn_markCost hν hr
  have hU : ∀ z b, HasCost p (fun m => netSum G r (S.markCost ν m) z b) ((4 * b + 2) ^ 2 * a) :=
    fun z b => HasCost.sum_le_card _ ha (card_netBall_le hr hG z b) fun x _ => hA x
  -- products of a test and a mark
  have hprod : ∀ (α β b : ℕ), α < β → b + 5 < α → ∀ z,
      HasCost p (fun m => S.testTail ν α β m z) (q ^ 2) →
      HasCost p (fun m => √(S.testTail ν α β m z) * netSum G r (S.markCost ν m) z b)
        ((4 * b + 2) ^ 2 * (q * a)) := by
    intro α β b hαβ hb z hT
    have hsq : HasCost p (fun m => √(S.testTail ν α β m z)) q :=
      HasCost.sqrt hq (fun m => measureReal_nonneg) hT
    have hterm : ∀ x ∈ netBall G r z b,
        HasCost p (fun m => √(S.testTail ν α β m z) * S.markCost ν m x) (q * a) := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      refine HasCost.mul hp (T := {e | α * r ≤ supDist e.1 z + r}) (T' := edgeBall x (4 * r)) ?_
        (fun m m' h => by simp only [S.dependsOn_testTail hν hr hαβ z h]) (hAd x)
        (fun m => hA0 m x) hsq (hA x)
      rw [Set.disjoint_left]
      intro e he he'
      simp only [mem_setOf_eq, edgeBall] at he he'
      have t := supDist_triangle e.1 x z
      have := Nat.mul_le_mul_right r (show b + 6 ≤ α by omega)
      rw [add_mul] at this
      omega
    refine (HasCost.sum_le_card _ (by positivity) (card_netBall_le hr hG z b) hterm).mono
      (fun m => le_of_eq ?_) le_rfl
    rw [netSum, Finset.mul_sum]
  -- the cost of an error at a center
  have hE : ∀ z, HasCost p (fun m => errorCost G r η (S.markCost ν m) (S.testTail ν 24 32 m)
      (S.testTail ν 72 80 m) (S.testTail ν 120 128 m) z)
      ((4 * 301 + 2) ^ 2 * ((4 * 301 + 2) ^ 2 * (a * a)) + 2 * √η * ((4 * 301 + 2) ^ 2 * a) +
        (2 / √η * ((4 * 5 + 2) ^ 2 * (q * a) + (4 * 5 + 2) ^ 2 * (q * a))) +
        (4 * 97 + 2) ^ 2 * (q * a)) := by
    intro z
    have t₁ : HasCost p (fun m => ∑ x ∈ netBall G r z 301,
        ∑ x' ∈ (netBall G r z 301).filter (fun x' => 10 * r < supDist x x'),
          S.markCost ν m x * S.markCost ν m x')
        ((4 * (301 : ℕ) + 2) ^ 2 * ((4 * (301 : ℕ) + 2) ^ 2 * (a * a))) := by
      refine HasCost.sum_le_card _ (by positivity) (card_netBall_le hr hG z 301) fun x _ => ?_
      refine HasCost.sum_le_card _ (by positivity) (le_trans ?_ (card_netBall_le hr hG z 301))
        fun x' hx' => ?_
      · exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      · have hd := (Finset.mem_filter.1 hx').2
        refine HasCost.mul hp (T := edgeBall x (4 * r)) (T' := edgeBall x' (4 * r)) ?_ (hAd x)
          (hAd x') (fun m => hA0 m x') (hA x) (hA x')
        rw [Set.disjoint_left]
        intro e he he'
        simp only [mem_setOf_eq, edgeBall] at he he'
        have := supDist_triangle x e.1 x'
        rw [supDist_comm x e.1] at this
        omega
    have t₂ := (hU z 301).const_mul (show 0 ≤ 2 * √η by positivity)
    have t₃ := ((hprod 24 32 5 (by norm_num) (by norm_num) z (h₁ z)).add
      (hprod 72 80 5 (by norm_num) (by norm_num) z (h₂ z))).const_mul (show 0 ≤ 2 / √η by positivity)
    have t₄ := hprod 120 128 97 (by norm_num) (by norm_num) z (h₃ z)
    refine (((t₁.add t₂).add t₃).add t₄).mono (fun m => ?_) (le_of_eq (by push_cast; ring))
    unfold errorCost
    have u0 : 0 ≤ netSum G r (S.markCost ν m) z 301 := Finset.sum_nonneg fun x _ => hA0 m x
    have c₁ : √η / (1 - η) ≤ 2 * √η := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have c₂ := mul_le_mul_of_nonneg_right c₁ u0
    have c₃ : 2 * (√(S.testTail ν 24 32 m z) + √(S.testTail ν 72 80 m z)) / √η *
        netSum G r (S.markCost ν m) z 5 = 2 / √η * (√(S.testTail ν 24 32 m z) *
          netSum G r (S.markCost ν m) z 5 + √(S.testTail ν 72 80 m z) *
          netSum G r (S.markCost ν m) z 5) := by ring
    rw [c₃]
    linarith
  have hcost0 : 0 ≤ (4 * 301 + 2) ^ 2 * ((4 * 301 + 2) ^ 2 * (a * a)) + 2 * √η * ((4 * 301 + 2) ^ 2 * a) +
        (2 / √η * ((4 * 5 + 2) ^ 2 * (q * a) + (4 * 5 + 2) ^ 2 * (q * a))) +
        (4 * 97 + 2) ^ 2 * (q * a) := by positivity
  refine (HasCost.sum_le_card _ hcost0 (card_netBall_le hr hG y 2648) fun z _ => hE z).mono
    (fun m => S.markCost_next_le hν hn hr hG hη (by linarith) m y) ?_
  unfold stepConst
  have e₁ : q / √η = q * (√η)⁻¹ := div_eq_mul_inv _ _
  have e₂ : 2 / √η = 2 * (√η)⁻¹ := div_eq_mul_inv _ _
  rw [e₁, e₂]
  have i0 : 0 ≤ (√η)⁻¹ := (inv_pos.2 hs).le
  have p₁ : 0 ≤ a * a := by positivity
  have p₂ : 0 ≤ a * √η := by positivity
  have p₃ : 0 ≤ a * (q * (√η)⁻¹) := by positivity
  have p₄ : 0 ≤ a * q := by positivity
  push_cast
  nlinarith

/-- **Lemma 4.1.** For every power `H ≥ 14` there is a voting threshold, and for every small `ε` a
bound on the noise and on the erasure rate, such that at every scale the cost of a mark is at most
`ε / r_j^H`. -/
theorem iteration (H : ℕ) (hH : 14 ≤ H) : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ τ : ℝ, 0 < τ ∧ τ ≤ ε ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (σ : ℝ) (ν : Edge n → Bool → Measure ℝ), ErrorLaw σ ν →
    ∀ p : ℝ, 0 ≤ p → σ ^ 2 + p ≤ τ → ∀ (j : ℕ) (x : Vertex n),
      HasCost p (fun m => (states ν η j).markCost ν m x) (ε / (scale j : ℝ) ^ H) := by
  obtain ⟨C, hC, hnoise⟩ := noise_hasCost (C₀ := 129) (by norm_num)
  have hK := stepConst_pos
  set θ : ℝ := 1 / (2048 ^ H * (4 * stepConst)) with hθ
  have hθ0 : 0 < θ := by positivity
  -- the threshold
  set s : ℝ := min (1 / 2) θ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hsθ : s ≤ θ := min_le_right _ _
  have hη2 : s ^ 2 < 1 / 2 := by nlinarith
  have hsq : √(s ^ 2) = s := Real.sqrt_sq hs0.le
  refine ⟨s ^ 2, by positivity, hη2, min θ ((θ * s) ^ 2 / (4 * C)), by positivity, ?_⟩
  intro ε hε hεle
  have hεθ : ε ≤ θ := hεle.trans (min_le_left _ _)
  have hεq : 4 * C * ε ≤ (θ * s) ^ 2 := by
    have := hεle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set τ : ℝ := min ε ((ε / 4 ^ H) ^ 2 / 15488) with hτ
  refine ⟨τ, by positivity, min_le_left _ _, ?_⟩
  intro n _ hn σ ν hν p hp hsp j
  have hspε : σ ^ 2 + p ≤ ε := hsp.trans (min_le_left _ _)
  -- strong induction over the scales
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x
    rcases j with _ | j
    · -- the first scale
      have h₀ : 15488 * (σ ^ 2 + p) ≤ (ε / 4 ^ H) ^ 2 := by
        have := hsp.trans (min_le_right _ _)
        rw [le_div_iff₀ (by norm_num)] at this
        linarith
      have h := initial_markCost_hasCost hν hp (show 0 < ε / 4 ^ H by positivity) h₀ x
      exact h
    · have hr := scale_pos_real j
      have hr1 : (1 : ℝ) ≤ scale j := by exact_mod_cast one_le_scale j
      set a : ℝ := ε / (scale j : ℝ) ^ H with ha
      have ha0 : 0 < a := by positivity
      have haε : a ≤ ε := div_le_self hε.le (one_le_pow₀ hr1)
      set q : ℝ := θ * s with hq
      have hq0 : 0 < q := by positivity
      -- the tests
      have htest : ∀ α : ℕ, α + 8 ≤ 129 → ∀ z, HasCost p
          (fun m => (states ν (s ^ 2) j).testTail ν α (α + 8) m z) (q ^ 2) := by
        intro α hα z
        have h := hnoise n hn σ ν hν p (s ^ 2) ε hp hη2 hε hspε H hH j
          (fun i hi x => ih i (by omega) x) (cocurl (cutoff (scale j) α (α + 8) z)) z (scale j) hr1
          (fun e => ?_) (fun e he => ?_) (fun i hi => by exact_mod_cast scale_mono hi.le)
        · refine (h.const_mul (show (0 : ℝ) ≤ 4 by norm_num)).mono
            (fun m => testTail_le hν hn j α (α + 8) m z) ?_
          linarith
        · refine (abs_cocurl_cutoff_le (one_le_scale j) (by omega) z e).trans ?_
          rw [div_le_div_iff₀ (by push_cast; nlinarith) hr]
          push_cast
          nlinarith
        · have h₁ := cocurl_cutoff_support (by omega) he
          have h₂ : (supDist e.1 z : ℝ) ≤ ((α + 8 : ℕ) : ℝ) * scale j := by exact_mod_cast h₁
          have h₃ : ((α + 8 : ℕ) : ℝ) ≤ 129 := by exact_mod_cast hα
          exact h₂.trans (mul_le_mul_of_nonneg_right h₃ hr.le)
      have h := markCost_next_hasCost (states ν (s ^ 2) j) hν hn (one_le_scale j) (isNet_net n _)
        (show 0 < s ^ 2 by positivity) hη2 hp ha0.le hq0 (ih j (by omega))
        (htest 24 (by norm_num)) (htest 72 (by norm_num)) (htest 120 (by norm_num)) x
      refine h.mono (fun _ => le_rfl) ?_
      rw [hsq]
      have e₁ : q / s = θ := by rw [hq]; field_simp
      have e₂ : q ≤ θ := by rw [hq]; nlinarith
      have e₃ : a + s + q / s + q ≤ 4 * θ := by rw [e₁]; linarith
      have e₄ : ε / (scale (j + 1) : ℝ) ^ H = a * (1 / 2048 ^ H) := by
        rw [ha, scale]; push_cast; rw [mul_pow]; field_simp
      rw [e₄]
      calc stepConst * (a * (a + s + q / s + q)) ≤ stepConst * (a * (4 * θ)) := by gcongr
        _ = a * (1 / 2048 ^ H) := by rw [hθ]; field_simp

end BoseGas2D.Planar
