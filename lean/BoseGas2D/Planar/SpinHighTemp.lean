-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinCurvature
public import BoseGas2D.Planar.SpinProjection
public import BoseGas2D.Planar.VonMises
public import BoseGas2D.Planar.Torus
public import BoseGas2D.Planar.ActiveExpansion

/-!
# Exponential bounds at high temperature

For small `β` the density `w_β` is a mixture of the uniform density and a density `g_β`. When it is
revealed which edges use `g_β`, the conditional spin mean vanishes unless the two sites are connected
by such edges, and the score vanishes unless they contain a cycle around the torus.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

namespace Active

/-! ### The mixture -/

/-- The density `w_β` exceeds the level `1 - 4β`. -/
lemma vonMises_gt {β : ℝ} (hβ : 0 < β) (u : UnitAddCircle) : 1 - 4 * β < vonMises β u := by
  have hre : ∀ s : UnitAddCircle, |(eTurn s).re| ≤ 1 := fun s =>
    (Complex.abs_re_le_norm _).trans (norm_eTurn s).le
  have hcont : Continuous fun s : UnitAddCircle => Real.exp (β * (eTurn s).re) :=
    Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp continuous_eTurn))
  have hprob := isProbabilityMeasure_circle
  have hint : Integrable fun s : UnitAddCircle => Real.exp (β * (eTurn s).re) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∫ s : UnitAddCircle, Real.exp (β * (eTurn s).re) ≤ Real.exp β := by
    refine (integral_mono hint (integrable_const (Real.exp β)) fun s =>
      Real.exp_le_exp.2 ?_).trans (by simp)
    have := (abs_le.1 (hre s)).2
    nlinarith
  have hpos : 0 < ∫ s : UnitAddCircle, Real.exp (β * (eTurn s).re) := by
    have h := integral_mono (integrable_const (Real.exp (-β))) hint fun s =>
      Real.exp_le_exp.2 (by have := (abs_le.1 (hre s)).1; nlinarith)
    exact (Real.exp_pos (-β)).trans_le (by simpa using h)
  have h₁ : Real.exp (-β) ≤ Real.exp (β * (eTurn u).re) :=
    Real.exp_le_exp.2 (by have := (abs_le.1 (hre u)).1; nlinarith)
  rw [vonMises, lt_div_iff₀ hpos]
  rcases le_or_gt (1 - 4 * β) 0 with h | h
  · refine lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h hpos.le) (Real.exp_pos _)
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle h.le) (lt_of_lt_of_le ?_ h₁)
    have h₂ : 1 - 4 * β < Real.exp (-(2 * β)) := by
      have := Real.add_one_le_exp (-(2 * β)); linarith
    calc (1 - 4 * β) * Real.exp β < Real.exp (-(2 * β)) * Real.exp β :=
          mul_lt_mul_of_pos_right h₂ (Real.exp_pos _)
      _ = Real.exp (-β) := by rw [← Real.exp_add]; congr 1; ring

/-- The rate of decay. -/
lemma rate_pos {β : ℝ} (h₀ : 0 < β) (h₁ : β ≤ 1 / 32) : 0 < -Real.log (4 * (4 * β)) :=
  neg_pos.2 (Real.log_neg (by linarith) (by linarith))

lemma pow_eq_exp {r : ℝ} (hr : 0 < r) (d : ℕ) : r ^ d = Real.exp (-(-Real.log r) * d) := by
  rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr]

/-! ### The two graphs -/

lemma torus_card_src {n : ℕ} [NeZero n] (x : Vertex n) :
    (Finset.univ.filter fun e : Edge n => torusSrc e = x).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Dir)) (fun e => e.2)
    (fun _ _ => Finset.mem_univ _) ?_).trans (by decide)
  rintro ⟨y, d⟩ h ⟨z, d'⟩ h' hd
  have e₁ : y = x := (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2
  have e₂ : z = x := (Finset.mem_filter.1 (Finset.mem_coe.1 h')).2
  have e₃ : d = d' := hd
  rw [e₁, e₂, e₃]

lemma torus_card_tgt {n : ℕ} [NeZero n] (x : Vertex n) :
    (Finset.univ.filter fun e : Edge n => target e = x).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Dir)) (fun e => e.2)
    (fun _ _ => Finset.mem_univ _) ?_).trans (by decide)
  rintro ⟨y, d⟩ h ⟨z, d'⟩ h' hd
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h' hd
  subst hd
  have hh := h.trans h'.symm
  cases d <;> simp only [target, Prod.mk.injEq, add_left_inj] at hh <;>
    rw [Prod.ext hh.1 hh.2]

lemma torus_step_src {n : ℕ} [NeZero n] (b : Vertex n) (e : Edge n) :
    supDist (torusSrc e) b ≤ supDist (target e) b + 1 := by
  have h₁ := supDist_triangle e.1 (target e) b
  have h₂ := supDist_target e
  rw [supDist_comm] at h₂
  simp only [torusSrc]
  omega

lemma torus_step_tgt {n : ℕ} [NeZero n] (b : Vertex n) (e : Edge n) :
    supDist (target e) b ≤ supDist (torusSrc e) b + 1 := by
  have h₁ := supDist_triangle (target e) e.1 b
  have h₂ := supDist_target e
  simp only [torusSrc]
  omega

lemma torus_prob_conn_le {n : ℕ} [NeZero n] {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (a b : Vertex n) :
    prob q (fun A => Conn torusSrc target A b a) ≤ (4 * q) ^ supDist a b :=
  prob_conn_le h₀ h₁ torus_card_src torus_card_tgt (ρ := fun x => supDist x b) (torus_step_src b)
    (torus_step_tgt b) (supDist_self b) a

lemma box_card_src {Λ : Finset Site} (x : {x // x ∈ Λ}) :
    (Finset.univ.filter fun e : BoxEdge Λ => boxSrc Λ e = x).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Dir)) (fun e => e.1.2)
    (fun _ _ => Finset.mem_univ _) ?_).trans (by decide)
  rintro ⟨⟨y, d⟩, hy⟩ h ⟨⟨z, d'⟩, hz⟩ h' hd
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h' hd
  have hh := congrArg Subtype.val (h.trans h'.symm)
  simp only [boxSrc] at hh
  subst hd hh
  rfl

lemma box_card_tgt {Λ : Finset Site} (x : {x // x ∈ Λ}) :
    (Finset.univ.filter fun e : BoxEdge Λ => boxTgt Λ e = x).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Dir)) (fun e => e.1.2)
    (fun _ _ => Finset.mem_univ _) ?_).trans (by decide)
  rintro ⟨⟨y, d⟩, hy⟩ h ⟨⟨z, d'⟩, hz⟩ h' hd
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h' hd
  have hh := congrArg Subtype.val (h.trans h'.symm)
  subst hd
  have : y = z := by
    cases d <;> simp only [boxTgt, siteTarget, Prod.mk.injEq, add_left_inj] at hh <;>
      exact Prod.ext hh.1 hh.2
  subst this
  rfl

lemma siteDist_step (b : Site) (e : Site × Dir) :
    siteDist e.1 b ≤ siteDist (siteTarget e) b + 1 ∧
      siteDist (siteTarget e) b ≤ siteDist e.1 b + 1 := by
  obtain ⟨x, _ | _⟩ := e <;> simp only [siteDist, siteTarget] <;> omega

lemma box_prob_conn_le {Λ : Finset Site} {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (a b : {x // x ∈ Λ}) :
    prob q (fun A => Conn (boxSrc Λ) (boxTgt Λ) A b a) ≤ (4 * q) ^ siteDist a b :=
  prob_conn_le h₀ h₁ box_card_src box_card_tgt (ρ := fun x => siteDist x b)
    (fun e => (siteDist_step b e.1).1) (fun e => (siteDist_step b e.1).2) (by simp [siteDist]) a

end Active

open Active

/-! ### Correlations -/

theorem torus_corr_exponential : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) [NeZero n] (a b : Vertex n),
      corr torusSrc target (vonMises β) a b ≤ C * Real.exp (-c * supDist a b) := by
  refine ⟨1 / 32, by norm_num, fun β h₀ h₁ => ⟨1, -Real.log (4 * (4 * β)), one_pos,
    rate_pos h₀ h₁, fun n _ a b => ?_⟩⟩
  rw [one_mul, ← pow_eq_exp (by linarith)]
  exact (corr_le_prob (isNoise_vonMises β) (q := 4 * β) (by linarith)
    (fun u => (vonMises_gt h₀ u).le) a b).trans
      (torus_prob_conn_le (by linarith) (by linarith) a b)

theorem box_corr_exponential : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (Λ : Finset Site) (a b : {x // x ∈ Λ}),
      corr (boxSrc Λ) (boxTgt Λ) (vonMises β) a b ≤ C * Real.exp (-c * siteDist a b) := by
  refine ⟨1 / 32, by norm_num, fun β h₀ h₁ => ⟨1, -Real.log (4 * (4 * β)), one_pos,
    rate_pos h₀ h₁, fun Λ a b => ?_⟩⟩
  rw [one_mul, ← pow_eq_exp (by linarith)]
  exact (corr_le_prob (isNoise_vonMises β) (q := 4 * β) (by linarith)
    (fun u => (vonMises_gt h₀ u).le) a b).trans
      (box_prob_conn_le (by linarith) (by linarith) a b)

/-! ### The curvature -/

namespace Active

/-- The active edges connect two vertices at distance at least `m`. -/
def Long {n : ℕ} (m : ℕ) (A : Finset (Edge n)) : Prop :=
  ∃ x y : Vertex n, m ≤ supDist y x ∧ Conn torusSrc target A x y

/-- A step east raises the representative by one, away from the half circle. -/
lemma valMinAbs_add_one {n m : ℕ} [NeZero n] (hm : 2 * m ≤ n) {t : ZMod n} (ht : circ t < m) :
    (t + 1).valMinAbs = t.valMinAbs + 1 := by
  unfold circ at ht
  rw [ZMod.valMinAbs_spec]
  refine ⟨by simp, ?_, ?_⟩ <;> omega

/-- If active edges only connect vertices at distance less than half the circumference, the twist is
a gradient on them. -/
lemma twist_eq_gradient {n m : ℕ} [NeZero n] (hm : 2 * m ≤ n) (A : Finset (Edge n))
    (hA : ¬ Long m A) :
    ∃ φ : Vertex n → ℝ, ∀ e ∈ A, φ (target e) - φ (torusSrc e) = twist n e := by
  classical
  let root (y : Vertex n) : Vertex n := Classical.epsilon fun x => Conn torusSrc target A x y
  have hroot : ∀ y, Conn torusSrc target A (root y) y := fun y =>
    Classical.epsilon_spec (p := fun x => Conn torusSrc target A x y) ⟨y, conn_refl y⟩
  have hedge : ∀ e ∈ A, root (target e) = root (torusSrc e) := fun e he => by
    have : (fun x => Conn torusSrc target A x (target e)) =
        fun x => Conn torusSrc target A x (torusSrc e) :=
      funext fun x => propext (conn_src_iff he x).symm
    simp only [root, this]
  refine ⟨fun y => ((y.1 - (root y).1).valMinAbs : ℝ) / n, fun e he => ?_⟩
  simp only [hedge e he]
  have hd : supDist (torusSrc e) (root (torusSrc e)) < m := by
    by_contra h
    exact hA ⟨_, _, not_lt.1 h, hroot _⟩
  set r := root (torusSrc e)
  have hc : circ ((torusSrc e).1 - r.1) < m := by rw [supDist_def] at hd; omega
  obtain ⟨x, _ | _⟩ := e
  · simp only [torusSrc, target, twist] at hc ⊢
    rw [add_sub_right_comm, valMinAbs_add_one hm hc]
    push_cast
    ring
  · simp [torusSrc, target, twist]

lemma sum_abs_twist (n : ℕ) [NeZero n] : ∑ e : Edge n, |twist n e| = n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [Fintype.sum_prod_type]
  have : ∀ x : Vertex n, ∑ d : Dir, |twist n (x, d)| = 1 / n := fun x => by
    rw [show (Finset.univ : Finset Dir) = {.east, .north} from rfl, Finset.sum_pair (by simp)]
    simp [twist]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  field_simp

/-- The union bound over pairs of vertices. -/
lemma prob_long_le {n : ℕ} [NeZero n] {q : ℝ} (h₀ : 0 ≤ q) (h₁ : 4 * q ≤ 1) (m : ℕ) :
    prob q (Long (n := n) m) ≤ (n : ℝ) ^ 4 * (4 * q) ^ m := by
  classical
  set T : Finset (Vertex n × Vertex n) := Finset.univ.filter fun z => m ≤ supDist z.2 z.1
  refine (prob_mono h₀ (by linarith)
    (p' := fun A => ∃ z ∈ T, Conn torusSrc target A z.1 z.2) ?_).trans
    ((prob_exists h₀ (by linarith) T _).trans ?_)
  · rintro A ⟨x, y, hxy, h⟩
    exact ⟨(x, y), by simpa [T] using hxy, h⟩
  · calc _ ≤ ∑ _z ∈ T, (4 * q) ^ m := Finset.sum_le_sum fun z hz =>
          (torus_prob_conn_le h₀ (by linarith) z.2 z.1).trans
            (pow_le_pow_of_le_one (by linarith) h₁ (by simpa [T] using hz))
      _ = T.card * (4 * q) ^ m := by simp
      _ ≤ (n : ℝ) ^ 4 * (4 * q) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : T.card ≤ n ^ 4 := (Finset.card_le_univ T).trans (le_of_eq (by
            simp only [Fintype.card_prod, ZMod.card]; ring))
          exact_mod_cast this

/-- An exponential beats a power. -/
lemma pow_mul_exp_le {L : ℝ} (hL : 0 < L) (n : ℕ) :
    (n : ℝ) ^ 6 * Real.exp (-L * (n / 2 : ℕ)) ≤
      720 * (4 / L) ^ 6 * Real.exp L * Real.exp (-(L / 4) * n) := by
  have h₁ : (n : ℝ) ^ 6 ≤ 720 * (4 / L) ^ 6 * Real.exp (L / 4 * n) := by
    have h := Real.pow_div_factorial_le_exp (x := L / 4 * n) (by positivity) 6
    rw [div_le_iff₀ (by positivity)] at h
    have e : (n : ℝ) ^ 6 = (4 / L) ^ 6 * (L / 4 * n) ^ 6 := by field_simp
    rw [e]
    calc (4 / L) ^ 6 * (L / 4 * n) ^ 6
        ≤ (4 / L) ^ 6 * (Real.exp (L / 4 * n) * (Nat.factorial 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [show Nat.factorial 6 = 720 from rfl]; push_cast; ring
  have h₂ : Real.exp (-L * (n / 2 : ℕ)) ≤ Real.exp L * Real.exp (-(L / 2) * n) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 2 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 2)
    nlinarith
  calc (n : ℝ) ^ 6 * Real.exp (-L * (n / 2 : ℕ))
      ≤ (720 * (4 / L) ^ 6 * Real.exp (L / 4 * n)) *
          (Real.exp L * Real.exp (-(L / 2) * n)) :=
        mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)
    _ = 720 * (4 / L) ^ 6 * Real.exp L * (Real.exp (L / 4 * n) * Real.exp (-(L / 2) * n)) := by
        ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

end Active

theorem torus_curvature_exponential : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
    ∃ (C c : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      curvature torusSrc target (vonMises β) (twist n) ≤ C * Real.exp (-c * n) := by
  refine ⟨1 / 32, by norm_num, fun β h₀ h₁ => ?_⟩
  have hw := isNoise_vonMises β
  obtain ⟨K, hK₀, hK⟩ := isNoise_exists_factor hw (vonMises_gt h₀)
  set L : ℝ := -Real.log (4 * (4 * β)) with hL
  have hL₀ : 0 < L := rate_pos h₀ h₁
  set M : ℝ := 720 * (4 / L) ^ 6 * Real.exp L with hM
  have hM₀ : 0 < M := by positivity
  refine ⟨(4 * K ^ 2 + 1) * M, L / 4, 0, by positivity, by positivity, fun n _ _ => ?_⟩
  have h := curvature_le_prob (src := torusSrc) (tgt := target) hw (q := 4 * β) (by linarith)
    (fun u => (vonMises_gt h₀ u).le) hK₀ hK (twist n) (p := Long (n / 2))
    (twist_eq_gradient (by omega))
  rw [sum_abs_twist] at h
  have hp := prob_long_le (n := n) (q := 4 * β) (by linarith) (by linarith) (n / 2)
  rw [pow_eq_exp (r := 4 * (4 * β)) (by linarith), ← hL] at hp
  calc curvature torusSrc target (vonMises β) (twist n)
      ≤ (2 * K * n) ^ 2 * ((n : ℝ) ^ 4 * Real.exp (-L * (n / 2 : ℕ))) :=
        h.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
    _ = 4 * K ^ 2 * ((n : ℝ) ^ 6 * Real.exp (-L * (n / 2 : ℕ))) := by ring
    _ ≤ 4 * K ^ 2 * (M * Real.exp (-(L / 4) * n)) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_le hL₀ n) (by positivity)
    _ ≤ (4 * K ^ 2 + 1) * M * Real.exp (-(L / 4) * n) := by
        have : 0 ≤ M * Real.exp (-(L / 4) * n) := by positivity
        nlinarith

end BoseGas2D.Planar
