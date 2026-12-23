-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Shelling

/-!
# Most masks are good

The simultaneous control of the shells in Section 5.3. For each shell, and for each scale that is
short compared with it, the relevant average of the mask is small except with a probability that is
summable over all shells and scales.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

open ScaleState

/-! ### Two elementary facts -/

/-- A probability below both `u` and `K e^{-x}` is at most `K √u / x`. -/
lemma le_of_two_bounds {P u K x : ℝ} (hP : 0 ≤ P) (hu : 0 ≤ u) (hK : 1 ≤ K) (hx : 0 < x) (h₁ : P ≤ u)
    (h₂ : P ≤ K * Real.exp (-(2 * x))) : P ≤ K * √u / x := by
  have h₃ : P ≤ √u * √(K * Real.exp (-(2 * x))) := by
    rw [← Real.sqrt_mul hu]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]; exact mul_le_mul h₁ h₂ hP hu
  have h₄ : √(K * Real.exp (-(2 * x))) ≤ K * Real.exp (-x) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.exp_nat_mul]
    have h₅ : ((2 : ℕ) : ℝ) * -x = -(2 * x) := by push_cast; ring
    rw [h₅]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  have h₆ : Real.exp (-x) ≤ 1 / x := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hx (by linarith [Real.add_one_le_exp x])
  calc P ≤ √u * √(K * Real.exp (-(2 * x))) := h₃
    _ ≤ √u * (K * (1 / x)) := by
        refine mul_le_mul_of_nonneg_left (h₄.trans ?_) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left h₆ (by linarith)
    _ = K * √u / x := by ring

lemma sum_half_pow_le (M : ℕ) : ∑ k ∈ Finset.range M, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have h : ∀ M : ℕ, ∑ k ∈ Finset.range M, ((1 : ℝ) / 2) ^ k = 2 - 2 * (1 / 2) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
  linarith

/-- The real number `2048²`. -/
def Lr : ℝ := (shellRatio : ℝ)

lemma Lr_eq : Lr = 4194304 := by unfold Lr shellRatio; norm_num

lemma one_le_Lr_pow (k : ℕ) : 1 ≤ Lr ^ k := one_le_pow₀ (by rw [Lr_eq]; norm_num)

lemma inv_Lr_pow_le (k : ℕ) : 1 / Lr ^ k ≤ (1 / 2) ^ k := by
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by rw [Lr_eq]; norm_num) k)

variable {n : ℕ} [NeZero n] {σ : ℝ} {ν : Edge n → Bool → Measure ℝ} {η : ℝ}

/-! ### Sizes on a shell -/

variable {a b : Vertex n} {g : Edge n → ℝ} {Cf : ℝ}

lemma abs_shellField_le (hCf : 0 ≤ Cf) (hg : ∀ e, |g e| ≤ Cf / nearDist a b e) (k : ℕ) (e : Edge n) :
    |shellField a b g k e| ≤ Cf / Lr ^ k := by
  have hL : 0 < Lr ^ k := lt_of_lt_of_le one_pos (one_le_Lr_pow k)
  unfold shellField
  split_ifs with h
  · refine (hg e).trans (div_le_div_of_nonneg_left hCf hL ?_)
    have := shellRatio_pow_le a b (e := e)
    rw [h] at this
    unfold Lr; exact_mod_cast this
  · rw [abs_zero]; positivity

/-- The edges of a shell. -/
def shellEdges (a b : Vertex n) (k : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e => shellOf a b e = k

lemma nearDist_le_of_shell {k : ℕ} {e : Edge n} (h : shellOf a b e ≤ k) :
    min (supDist e.1 a) (supDist e.1 b) ≤ shellRatio ^ (k + 1) := by
  have h₁ := nearDist_lt a b (e := e)
  have h₂ : shellRatio ^ (shellOf a b e + 1) ≤ shellRatio ^ (k + 1) :=
    Nat.pow_le_pow_right (by unfold shellRatio; norm_num) (by omega)
  unfold nearDist at h₁; omega

lemma card_shellEdges_le (k : ℕ) : ((shellEdges a b k).card : ℝ) ≤ 36 * (Lr ^ (k + 1)) ^ 2 := by
  classical
  set s := shellRatio ^ (k + 1) with hs
  have hsub : shellEdges a b k ⊆ (Finset.univ.filter fun e : Edge n => supDist e.1 a ≤ s) ∪
      Finset.univ.filter fun e : Edge n => supDist e.1 b ≤ s := by
    intro e he
    have h := nearDist_le_of_shell (le_of_eq (Finset.mem_filter.1 he).2)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases min_le_iff.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h₁ : (shellEdges a b k).card ≤ 2 * (2 * s + 1) ^ 2 + 2 * (2 * s + 1) ^ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add (card_edgeBall_le a s) (card_edgeBall_le b s)))
  have h₂ : ((shellEdges a b k).card : ℝ) ≤ 2 * (2 * (s : ℝ) + 1) ^ 2 + 2 * (2 * (s : ℝ) + 1) ^ 2 := by
    exact_mod_cast h₁
  have h₃ : (s : ℝ) = Lr ^ (k + 1) := by rw [hs]; unfold Lr; push_cast; ring
  rw [h₃] at h₂
  have h₄ := one_le_Lr_pow (k + 1)
  nlinarith

/-- The number of cells at the scale `r_i` near the shells up to `k`. -/
lemma card_cells_shell_le {i k : ℕ} (hi : (scale i : ℝ) ≤ Lr ^ (k + 1)) {h : Edge n → ℝ}
    (hh : ∀ e, h e ≠ 0 → shellOf a b e ≤ k) :
    ((cells (scale i) (net n (scale i)) h).card : ℝ) ≤ 200 * (Lr ^ (k + 1) / scale i) ^ 2 := by
  classical
  set s := shellRatio ^ (k + 1) with hs
  set G := net n (scale i) with hG
  have hGn := isNet_net n (scale i)
  have hsub : cells (scale i) G h ⊆ (G.filter fun x => supDist x a ≤ s + scale i) ∪
      G.filter fun x => supDist x b ≤ s + scale i := by
    intro z hz
    obtain ⟨hzG, e, he, hd⟩ := Finset.mem_filter.1 hz
    have h₁ := nearDist_le_of_shell (hh e he)
    rw [supDist_comm] at hd
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases min_le_iff.1 h₁ with h₂ | h₂
    · exact Or.inl ⟨hzG, by have := supDist_triangle z e.1 a; omega⟩
    · exact Or.inr ⟨hzG, by have := supDist_triangle z e.1 b; omega⟩
  have h₁ := card_net_le (one_le_scale i) hGn a (s + scale i)
  have h₂ := card_net_le (one_le_scale i) hGn b (s + scale i)
  have h₃ : ((cells (scale i) G h).card : ℝ) ≤
      (G.filter fun x => supDist x a ≤ s + scale i).card +
        (G.filter fun x => supDist x b ≤ s + scale i).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hr := scale_pos_real i
  have hsr : (s : ℝ) = Lr ^ (k + 1) := by rw [hs]; unfold Lr; push_cast; ring
  have e₁ : (4 * (((s + scale i : ℕ) : ℝ) / scale i) + 2) = 4 * (Lr ^ (k + 1) / scale i) + 6 := by
    push_cast; rw [hsr]; field_simp; ring
  rw [e₁] at h₁ h₂
  have h₄ : 1 ≤ Lr ^ (k + 1) / scale i := by rw [le_div_iff₀ hr, one_mul]; exact hi
  nlinarith

lemma scale_le_of_short {i k : ℕ} (h : i + 2 ≤ 2 * k) : (scale i : ℝ) ≤ Lr ^ k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h₁ : scale i ≤ 4 * shellRatio ^ k' := by
    rw [scale_eq, shellRatio, ← pow_mul]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h₂ : scale i ≤ shellRatio ^ (k' + 1) := h₁.trans (by
    rw [pow_succ]; unfold shellRatio; omega)
  unfold Lr; exact_mod_cast h₂

/-! ### The three kinds of bad masks -/

variable {p : ℝ} {μ : Measure (Mask n)} [IsProbabilityMeasure μ]

/-- Too many erased edges on a shell. -/
lemma measure_erased_le (hμ : ErasureBound p μ) (hp : 0 ≤ p) {z : ℝ} (hz : 0 < z) (hpz : p ≤ z / 4)
    (k : ℕ) :
    μ.real {m | z * (36 * (Lr ^ (k + 1)) ^ 2) < ∑ e ∈ shellEdges a b k, if m e then (1 : ℝ) else 0} ≤
      √(p / z) / z * (1 / 2) ^ k := by
  classical
  set M : ℝ := 36 * (Lr ^ (k + 1)) ^ 2 with hM
  have hL := one_le_Lr_pow (k + 1)
  have hM0 : 0 < M := by positivity
  have hcard := card_shellEdges_le (a := a) (b := b) k
  have hbit : ∀ e : Edge n, HasCost p (fun m : Mask n => if m e then (1 : ℝ) else 0) p :=
    fun e => HasCost.bit e
  have hnn : ∀ m : Mask n, 0 ≤ ∑ e ∈ shellEdges a b k, if m e then (1 : ℝ) else 0 := fun m =>
    Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
  have h₁ := (HasCost.sum_le_card (shellEdges a b k) hp hcard fun e _ => hbit e).measure_lt_le
    (μ := μ) hμ hnn (t := z * M) (by positivity)
  have h₂ := cost_tail (μ := μ) hμ hp (shellEdges a b k)
    (b := fun e (m : Mask n) => if m e then (1 : ℝ) else 0) (T := fun e => {e}) (K := 1) one_pos
    (a := p) (z := z) (M := M) (fun e m => by split_ifs <;> norm_num)
    (fun e m => by split_ifs <;> norm_num) (fun e m m' h => by simp only [h e rfl])
    (fun e _ t _ ht => by
      have : t = ∅ := Finset.eq_empty_of_forall_notMem fun e' he' => by
        obtain ⟨h, h'⟩ := ht e' he'
        exact h (by simpa using h'.symm)
      simp [this]) hp (by simpa using hpz) (fun e _ => hbit e) hcard
  have h₃ := le_of_two_bounds (P := μ.real {m | z * M < ∑ e ∈ shellEdges a b k,
      if m e then (1 : ℝ) else 0}) (u := p / z) (K := 1) (x := z * M / 4) measureReal_nonneg
    (by positivity) le_rfl (by positivity) (h₁.trans (le_of_eq (by rw [← hM]; field_simp)))
    (h₂.trans (le_of_eq (by push_cast; congr 2; ring)))
  refine h₃.trans ?_
  rw [one_mul]
  have h₄ : 1 / (z * M / 4) ≤ 1 / z * (1 / 2) ^ k := by
    have h₅ : Lr ^ k ≤ M / 4 := by
      have : Lr ^ (k + 1) = Lr ^ k * 4194304 := by rw [pow_succ, Lr_eq]
      have h₆ := one_le_Lr_pow k
      rw [hM, this]; nlinarith
    calc 1 / (z * M / 4) = 1 / z * (1 / (M / 4)) := by field_simp
      _ ≤ 1 / z * (1 / Lr ^ k) := by
          refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ?_ h₅) (by positivity)
          exact lt_of_lt_of_le one_pos (one_le_Lr_pow k)
      _ ≤ 1 / z * (1 / 2) ^ k := mul_le_mul_of_nonneg_left (inv_Lr_pow_le k) (by positivity)
  calc √(p / z) / (z * M / 4) = √(p / z) * (1 / (z * M / 4)) := by ring
    _ ≤ √(p / z) * (1 / z * (1 / 2) ^ k) := mul_le_mul_of_nonneg_left h₄ (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The number of cells whose masks can meet that of a given cell. -/
def cellDegree : ℕ := (4 * 2086 + 2) ^ 2 + 1

/-- Too many transports of the scale `r_i` near a shell. -/
lemma measure_moved_le (hν : ErrorLaw σ ν) (hη : η < 1 / 2) (hμ : ErasureBound p μ) (hp : 0 ≤ p)
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) (hεζ : moveConst * ε ≤ ζ / (4 * cellDegree)) {i k : ℕ}
    (hik : i + 2 ≤ 2 * k)
    (hA : ∀ x, HasCost p (fun m => (states ν η i).markCost ν m x) (ε / (scale i : ℝ) ^ 50))
    {h : Edge n → ℝ} (hh : ∀ e, h e ≠ 0 → shellOf a b e ≤ k) :
    μ.real {m | ζ / (scale i : ℝ) ^ 14 * (200 * (Lr ^ (k + 1) / scale i) ^ 2) <
        ∑ z ∈ cells (scale i) (net n (scale i)) h, moveAt ν η i m z} ≤
      4 * cellDegree ^ 2 * √(moveConst * ε / ζ) / ζ * (1 / (scale i : ℝ) ^ 2) * (1 / 2) ^ k := by
  classical
  set r : ℝ := (scale i : ℝ) with hr
  have hr0 : 0 < r := scale_pos_real i
  have hr1 : 1 ≤ r := by rw [hr]; exact_mod_cast one_le_scale i
  have hmc := moveConst_pos
  have hrL : r ≤ Lr ^ (k + 1) := (scale_le_of_short hik).trans
    (pow_le_pow_right₀ (by rw [Lr_eq]; norm_num) (by omega))
  set M : ℝ := 200 * (Lr ^ (k + 1) / r) ^ 2 with hM
  have hL0 : 0 < Lr ^ (k + 1) := lt_of_lt_of_le one_pos (one_le_Lr_pow _)
  have hM0 : 0 < M := by positivity
  set F := cells (scale i) (net n (scale i)) h with hF
  have hcard : (F.card : ℝ) ≤ M := card_cells_shell_le hrL hh
  set α : ℝ := moveConst * (ε / r ^ 50) with hα
  have hα0 : 0 < α := by positivity
  have hcost : ∀ z, HasCost p (fun m => moveAt ν η i m z) α := fun z =>
    (states ν η i).moveProb_hasCost hν (one_le_scale i) (isNet_net n _) hη (by positivity) hA z
  have hnn : ∀ (z : Vertex n) (m : Mask n), 0 ≤ moveAt ν η i m z := fun z m => measureReal_nonneg
  have hD : (0 : ℝ) < cellDegree := by unfold cellDegree; positivity
  have hD1 : (1 : ℝ) ≤ cellDegree := by unfold cellDegree; norm_num
  set z₀ : ℝ := ζ / r ^ 14 with hz₀
  have hz₀0 : 0 < z₀ := by positivity
  have hpow : (1 : ℝ) / r ^ 50 ≤ 1 / r ^ 14 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr1 (by norm_num))
  have hαz : α ≤ z₀ / (4 * cellDegree) := by
    calc α = moveConst * ε * (1 / r ^ 50) := by rw [hα]; ring
      _ ≤ ζ / (4 * cellDegree) * (1 / r ^ 14) := mul_le_mul hεζ hpow (by positivity) (by positivity)
      _ = z₀ / (4 * cellDegree) := by rw [hz₀]; field_simp
  have h₁ := (HasCost.sum_le_card F hα0.le hcard fun z _ => hcost z).measure_lt_le (μ := μ) hμ
    (fun m => Finset.sum_nonneg fun z _ => hnn z m) (t := z₀ * M) (by positivity)
  have h₂ := cost_tail (μ := μ) hμ hp F (b := fun z m => moveAt ν η i m z)
    (T := fun z => edgeBall z (1043 * scale i)) (K := cellDegree) (by unfold cellDegree; omega)
    (a := α) (z := z₀) (M := M) hnn (fun z m => by
      have := hν.isProbability m; exact measureReal_le_one)
    (fun z => (states ν η i).dependsOn_moveProb hν (one_le_scale i) z)
    (fun z hz t ht hrel => by
      have hsub : t ⊆ netBall (net n (scale i)) (scale i) z 2086 := by
        intro z' hz'
        obtain ⟨hnd, -⟩ := hrel z' hz'
        obtain ⟨e, he, he'⟩ := Set.not_disjoint_iff.1 hnd
        simp only [edgeBall, mem_setOf_eq] at he he'
        have h₃ := supDist_triangle z' e.1 z
        rw [supDist_comm z' e.1] at h₃
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (ht hz')).1, by omega⟩
      have h₃ := card_netBall_le (one_le_scale i) (isNet_net n (scale i)) z 2086
      have h₄ : ((netBall (net n (scale i)) (scale i) z 2086).card : ℝ) ≤
          (((4 * 2086 + 2) ^ 2 : ℕ) : ℝ) := by push_cast; exact_mod_cast h₃
      have h₅ : (netBall (net n (scale i)) (scale i) z 2086).card ≤ (4 * 2086 + 2) ^ 2 := by
        exact_mod_cast h₄
      have := Finset.card_le_card hsub
      unfold cellDegree; omega) hα0.le hαz (fun z _ => hcost z) hcard
  have h₃ := le_of_two_bounds (P := μ.real {m | z₀ * M < ∑ z ∈ F, moveAt ν η i m z})
    (u := α / z₀) (K := cellDegree) (x := z₀ * M / (4 * cellDegree)) measureReal_nonneg
    (by positivity) hD1 (by positivity) (h₁.trans (le_of_eq (by field_simp)))
    (h₂.trans (le_of_eq (by congr 2; field_simp; ring)))
  refine h₃.trans ?_
  have h₄ : √(α / z₀) = √(moveConst * ε / ζ) * (1 / r ^ 18) := by
    have : α / z₀ = moveConst * ε / ζ * (1 / r ^ 18) ^ 2 := by
      rw [hα, hz₀]; field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h₅ : 1 / (z₀ * M) ≤ 1 / ζ * r ^ 16 * (1 / 2) ^ k := by
    have h₆ : Lr ^ k ≤ 200 * (Lr ^ (k + 1)) ^ 2 := by
      have : Lr ^ (k + 1) = Lr ^ k * 4194304 := by rw [pow_succ, Lr_eq]
      have h₇ := one_le_Lr_pow k
      rw [this]; nlinarith
    have h₇ : 1 / (200 * (Lr ^ (k + 1)) ^ 2) ≤ (1 / 2) ^ k :=
      (one_div_le_one_div_of_le (lt_of_lt_of_le one_pos (one_le_Lr_pow k)) h₆).trans
        (inv_Lr_pow_le k)
    calc 1 / (z₀ * M) = 1 / ζ * r ^ 16 * (1 / (200 * (Lr ^ (k + 1)) ^ 2)) := by
          rw [hz₀, hM]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₇ (by positivity)
  calc (cellDegree : ℝ) * √(α / z₀) / (z₀ * M / (4 * cellDegree))
      = 4 * cellDegree ^ 2 * √(moveConst * ε / ζ) * (1 / r ^ 18) * (1 / (z₀ * M)) := by
        rw [h₄]; field_simp
    _ ≤ 4 * cellDegree ^ 2 * √(moveConst * ε / ζ) * (1 / r ^ 18) *
          (1 / ζ * r ^ 16 * (1 / 2) ^ k) := mul_le_mul_of_nonneg_left h₅ (by positivity)
    _ = _ := by field_simp

/-- A long contribution that does not vanish. -/
lemma measure_long_le (hν : ErrorLaw σ ν) (hη : η < 1 / 2) (hμ : ErasureBound p μ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (l k : ℕ)
    (hA : ∀ i < l, ∀ x, HasCost p (fun m => (states ν η i).markCost ν m x) (ε / (scale i : ℝ) ^ 50)) :
    μ.real {m | δ ^ 2 * (1 / 16) ^ k <
        (errorMeasure ν m).real {ξ | longPart ν η l a b g k m ξ ≠ 0}} ≤
      2 * (200 * (Lr * 1024) ^ 2 * moveConst) * ε / δ ^ 2 * (1 / 2) ^ k := by
  classical
  have hmc := moveConst_pos
  set I := longScales l k with hI
  set c : ℝ := 200 * (Lr * 1024) ^ 2 * moveConst * ε * (1 / 32) ^ k with hc
  have hLr : 0 < Lr := by rw [Lr_eq]; norm_num
  have hc0 : 0 < c := by positivity
  -- the cost at one scale
  have hone : ∀ i ∈ I, HasCost p (fun m => ∑ z ∈ cells (scale i) (net n (scale i)) (innerField a b g k),
      moveAt ν η i m z) c := by
    intro i hi
    obtain ⟨hil, hik⟩ := Finset.mem_filter.1 hi
    have hr0 := scale_pos_real i
    have hr1 : (1 : ℝ) ≤ scale i := by exact_mod_cast one_le_scale i
    have hup : (scale i : ℝ) ≤ Lr ^ (k + 1) := by
      have h₁ : scale i ≤ 4 * shellRatio ^ k := by
        rw [scale_eq, shellRatio, ← pow_mul]
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h₂ : scale i ≤ shellRatio ^ (k + 1) := h₁.trans (by rw [pow_succ]; unfold shellRatio; omega)
      unfold Lr; exact_mod_cast h₂
    have hlow : Lr ^ k ≤ 1024 * scale i := by
      have h₁ : shellRatio ^ k ≤ 1024 * scale i := by
        rw [scale_eq, shellRatio, ← pow_mul]
        calc 2048 ^ (2 * k) ≤ 2048 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ 1024 * (4 * 2048 ^ i) := by rw [pow_succ]; omega
      unfold Lr; exact_mod_cast h₁
    have h32 : (32 : ℝ) ^ k ≤ (scale i : ℝ) ^ 50 := by
      have h₁ : 32 ^ k ≤ scale i := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact one_le_scale i
        · rw [scale_eq]
          calc 32 ^ k ≤ 2048 ^ k := Nat.pow_le_pow_left (by norm_num) k
            _ ≤ 2048 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ 4 * 2048 ^ i := by omega
      have h₂ : (32 : ℝ) ^ k ≤ scale i := by exact_mod_cast h₁
      exact h₂.trans (le_self_pow₀ hr1 (by norm_num))
    have hcard := card_cells_shell_le (a := a) (b := b) (h := innerField a b g k) hup fun e he => by
      by_contra hcon; exact he (by simp [innerField, hcon])
    refine (HasCost.sum_le_card _ (show 0 ≤ moveConst * (ε / (scale i : ℝ) ^ 50) by positivity) hcard
      fun z _ => (states ν η i).moveProb_hasCost hν (one_le_scale i) (isNet_net n _) hη
        (by positivity) (hA i (Finset.mem_range.1 hil)) z).mono (fun _ => le_rfl) ?_
    have h₁ : Lr ^ (k + 1) / scale i ≤ Lr * 1024 := by
      rw [div_le_iff₀ hr0, pow_succ]
      nlinarith
    have h₂ : ε / (scale i : ℝ) ^ 50 ≤ ε * (1 / 32) ^ k := by
      rw [one_div_pow, mul_one_div]
      exact div_le_div_of_nonneg_left hε.le (by positivity) h32
    calc 200 * (Lr ^ (k + 1) / scale i) ^ 2 * (moveConst * (ε / (scale i : ℝ) ^ 50))
        ≤ 200 * (Lr * 1024) ^ 2 * (moveConst * (ε * (1 / 32) ^ k)) := by gcongr
      _ = c := by rw [hc]; ring
  have hcardI : ((I.card : ℕ) : ℝ) ≤ 2 := by
    have : I ⊆ {2 * k - 1, 2 * k} := by
      intro i hi
      have := (Finset.mem_filter.1 hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact_mod_cast (Finset.card_le_card this).trans Finset.card_le_two
  have hall := HasCost.sum_le_card I hc0.le hcardI hone
  -- a long part that does not vanish needs a transport
  have hpt : ∀ m, (errorMeasure ν m).real {ξ | longPart ν η l a b g k m ξ ≠ 0} ≤
      ∑ i ∈ I, ∑ z ∈ cells (scale i) (net n (scale i)) (innerField a b g k), moveAt ν η i m z := by
    intro m
    have hP := hν.isProbability m
    have hsub : {ξ | longPart ν η l a b g k m ξ ≠ 0} ⊆ ⋃ i ∈ I,
        ⋃ z ∈ cells (scale i) (net n (scale i)) (innerField a b g k),
          (states ν η i).moved ν (net n (scale i)) η m z := by
      intro ξ hξ
      simp only [mem_setOf_eq, longPart, ne_eq, neg_eq_zero] at hξ
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
      obtain ⟨e, -, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨z, hz, hzd⟩ := (isNet_net n (scale i)).covers e.1
      have hJ : transportAt ν η i m ξ e ≠ 0 := fun h => right_ne_zero_of_mul hne' (by simp [h])
      simp only [mem_iUnion]
      exact ⟨i, hi, z, Finset.mem_filter.2 ⟨hz, e, left_ne_zero_of_mul hne', by
        rw [supDist_comm]; exact hzd⟩, e, by rw [supDist_comm]; exact hzd, hJ⟩
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _))
  have h₁ := (hall.mono hpt le_rfl).measure_lt_le (μ := μ) hμ (fun m => measureReal_nonneg)
    (t := δ ^ 2 * (1 / 16) ^ k) (by positivity)
  refine h₁.trans (le_of_eq ?_)
  have h₂ : ((1 : ℝ) / 32) ^ k = (1 / 16) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
  rw [hc, h₂]
  field_simp

/-! ### Most masks are good -/

/-- If none of the three kinds of bad events happens on the shell `k`, its phase is small. -/
lemma integral_shortPart_sq_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (hCf : 0 < Cf)
    (hg : ∀ e, |g e| ≤ Cf / nearDist a b e) {δ z ζ : ℝ} (hδ : 0 < δ) (hσ : σ ^ 2 ≤ z)
    (hz : 72 * Cf ^ 2 * Lr ^ 2 * z ≤ (δ / 2) ^ 2)
    (hζ0 : 0 < ζ) (hζ : 200 * hiddenConst * Cf ^ 2 * Lr ^ 2 * ζ ≤ (δ / 2) ^ 2) (l k : ℕ) (m : Mask n)
    (h₁ : ∑ e ∈ shellEdges a b k, (if m e then (1 : ℝ) else 0) ≤ z * (36 * (Lr ^ (k + 1)) ^ 2))
    (h₂ : ∀ i ∈ shortScales l k, ∑ z ∈ cells (scale i) (net n (scale i)) (shellField a b g k),
      moveAt ν η i m z ≤ ζ / (scale i : ℝ) ^ 14 * (200 * (Lr ^ (k + 1) / scale i) ^ 2)) :
    ∫ ξ, shortPart ν η l a b g k m ξ ^ 2 ∂(errorMeasure ν m) ≤ δ ^ 2 := by
  classical
  have hL := one_le_Lr_pow k
  have hL0 : 0 < Lr ^ k := lt_of_lt_of_le one_pos hL
  have hLr : 0 < Lr := by rw [Lr_eq]; norm_num
  have hh := hiddenConst_pos
  have hgk := abs_shellField_le (a := a) (b := b) hCf.le hg k
  have hz0 : 0 ≤ z := (sq_nonneg σ).trans hσ
  -- the original errors
  have e₁ : ∫ ξ, (∑ e, shellField a b g k e * ξ e) ^ 2 ∂(errorMeasure ν m) ≤ (δ / 2) ^ 2 := by
    refine (integral_sum_mul_sq_le hν _ m).trans ?_
    have s₁ := Finset.sum_subset (Finset.subset_univ (shellEdges a b k))
      (f := fun e => shellField a b g k e ^ 2 * (σ ^ 2 + if m e then 1 else 0)) fun e _ he => by
        have : shellField a b g k e = 0 := by
          by_contra hc
          exact he (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            by_contra hk; exact hc (by simp [shellField, hk])⟩)
        rw [this]; ring
    rw [← s₁]
    calc ∑ e ∈ shellEdges a b k, shellField a b g k e ^ 2 * (σ ^ 2 + if m e then 1 else 0)
        ≤ ∑ e ∈ shellEdges a b k, (Cf / Lr ^ k) ^ 2 * (z + if m e then 1 else 0) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul ?_ (by linarith)
            (by split_ifs <;> positivity) (by positivity)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgk e) 2
      _ = (Cf / Lr ^ k) ^ 2 * ((shellEdges a b k).card * z +
            ∑ e ∈ shellEdges a b k, if m e then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Cf / Lr ^ k) ^ 2 * (36 * (Lr ^ (k + 1)) ^ 2 * z + z * (36 * (Lr ^ (k + 1)) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ h₁) (by positivity)
          exact mul_le_mul_of_nonneg_right (card_shellEdges_le k) hz0
      _ = 72 * Cf ^ 2 * Lr ^ 2 * z := by rw [pow_succ]; field_simp; ring
      _ ≤ _ := hz
  -- the short transports
  have e₂ : ∀ i ∈ shortScales l k,
      ∫ ξ, (∑ e, shellField a b g k e * (transportAt ν η i m ξ e : ℝ)) ^ 2 ∂(errorMeasure ν m) ≤
        (δ / 2 * (1 / (scale i : ℝ) ^ 2)) ^ 2 := by
    intro i hi
    have hr0 := scale_pos_real i
    refine (integral_transport_sq_le hν hn i hgk m).trans ?_
    calc _ ≤ hiddenConst * (Cf / Lr ^ k) ^ 2 * (scale i : ℝ) ^ 12 *
          (ζ / (scale i : ℝ) ^ 14 * (200 * (Lr ^ (k + 1) / scale i) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h₂ i hi) (by positivity)
      _ = 200 * hiddenConst * Cf ^ 2 * Lr ^ 2 * ζ * (1 / (scale i : ℝ) ^ 2) ^ 2 := by
          rw [pow_succ]; field_simp; ring
      _ ≤ (δ / 2) ^ 2 * (1 / (scale i : ℝ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hζ (by positivity)
      _ = _ := by ring
  set s : ℕ → ℝ := fun i => δ / 2 * (1 / (scale i : ℝ) ^ 2) with hs
  have hs0 : ∀ i, 0 < s i := fun i => by have := scale_pos_real i; positivity
  have hsum : ∑ i ∈ shortScales l k, s i ≤ δ / 2 := by
    rw [hs, ← Finset.mul_sum]
    have h := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun i => i + 2 ≤ 2 * k)
      (Finset.range l)) fun i _ _ => (by positivity : (0 : ℝ) ≤ 1 / (scale i : ℝ) ^ 2)).trans
      (sum_inv_scale_sq_le l)
    exact mul_le_of_le_one_right (by positivity) h
  have hsum0 : 0 ≤ ∑ i ∈ shortScales l k, s i := Finset.sum_nonneg fun i _ => (hs0 i).le
  refine (integral_partial_sq_le hν hn (shortScales l k) (shellField a b g k) m (half_pos hδ)
    hs0).trans ?_
  have t₁ : (δ / 2)⁻¹ * ∫ ξ, (∑ e, shellField a b g k e * ξ e) ^ 2 ∂(errorMeasure ν m) ≤ δ / 2 := by
    rw [inv_mul_le_iff₀ (half_pos hδ)]; exact e₁.trans (le_of_eq (by ring))
  have t₂ : ∑ i ∈ shortScales l k, (s i)⁻¹ *
      ∫ ξ, (∑ e, shellField a b g k e * (transportAt ν η i m ξ e : ℝ)) ^ 2 ∂(errorMeasure ν m) ≤
      ∑ i ∈ shortScales l k, s i := Finset.sum_le_sum fun i hi => by
    rw [inv_mul_le_iff₀ (hs0 i)]; exact (e₂ i hi).trans (le_of_eq (by ring))
  calc _ ≤ (δ / 2 + ∑ i ∈ shortScales l k, s i) * (δ / 2 + ∑ i ∈ shortScales l k, s i) :=
        mul_le_mul_of_nonneg_left (add_le_add t₁ t₂) (by positivity)
    _ ≤ δ * δ := mul_le_mul (by linarith) (by linarith) (by positivity) hδ.le
    _ = δ ^ 2 := by ring

/-- For small noise and small cost of the marks, all shells are controlled simultaneously except with
probability `1/4`. -/
theorem measure_not_good_le {δ Cf : ℝ} (hδ : 0 < δ) (hCf : 0 < Cf) : ∃ ε₁ τ₁ : ℝ, 0 < ε₁ ∧ 0 < τ₁ ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (σ p η ε : ℝ) (μ : Measure (Mask n)) [IsProbabilityMeasure μ]
      (ν : Edge n → Bool → Measure ℝ), 0 ≤ p → σ ^ 2 + p ≤ τ₁ → η < 1 / 2 → 0 < ε → ε ≤ ε₁ →
      ErasureBound p μ → ErrorLaw σ ν → ∀ (a b : Vertex n) (g : Edge n → ℝ) (l M : ℕ),
      (∀ i < l, ∀ x, HasCost p (fun m => (states ν η i).markCost ν m x) (ε / (scale i : ℝ) ^ 50)) →
      (∀ e, |g e| ≤ Cf / nearDist a b e) →
      μ.real {m | ¬Good ν η l a b g M δ m} ≤ 1 / 4 := by
  classical
  have hmc := moveConst_pos
  have hh := hiddenConst_pos
  have hLr : 0 < Lr := by rw [Lr_eq]; norm_num
  have hD : (0 : ℝ) < cellDegree := by unfold cellDegree; positivity
  set z : ℝ := (δ / 2) ^ 2 / (72 * Cf ^ 2 * Lr ^ 2) with hz
  have hz0 : 0 < z := by positivity
  set ζ : ℝ := (δ / 2) ^ 2 / (200 * hiddenConst * Cf ^ 2 * Lr ^ 2) with hζ
  have hζ0 : 0 < ζ := by positivity
  set K₂ : ℝ := 4 * cellDegree ^ 2 / ζ with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set K₃ : ℝ := 2 * (200 * (Lr * 1024) ^ 2 * moveConst) / δ ^ 2 with hK₃
  have hK₃0 : 0 < K₃ := by positivity
  refine ⟨min (ζ / (4 * cellDegree) / moveConst) (min (ζ / moveConst * (1 / (24 * K₂)) ^ 2)
    (1 / (24 * K₃))), min (z / 4) (z * (z / 24) ^ 2), by positivity, by positivity, ?_⟩
  intro n _ hn σ p η ε μ _ ν hp hsp hη hε hεle hμ hν a b g l M hA hg
  have hpτ : p ≤ min (z / 4) (z * (z / 24) ^ 2) := by linarith [sq_nonneg σ]
  have hσz : σ ^ 2 ≤ z := by
    have := hsp.trans (min_le_left _ _); linarith
  have c₁ : √(p / z) / z ≤ 1 / 24 := by
    rw [div_le_iff₀ hz0]
    refine (Real.sqrt_le_sqrt (show p / z ≤ (z / 24) ^ 2 by
      rw [div_le_iff₀ hz0]; linarith [hpτ.trans (min_le_right _ _)])).trans ?_
    rw [Real.sqrt_sq (by positivity)]; linarith
  have hε₁ : moveConst * ε ≤ ζ / (4 * cellDegree) := by
    have := hεle.trans (min_le_left _ _)
    rwa [le_div_iff₀ hmc, mul_comm] at this
  have c₂ : 4 * cellDegree ^ 2 * √(moveConst * ε / ζ) / ζ ≤ 1 / 24 := by
    have h₁ := (hεle.trans (min_le_right _ _)).trans (min_le_left _ _)
    have h₂ : moveConst * ε / ζ ≤ (1 / (24 * K₂)) ^ 2 := by
      rw [div_le_iff₀ hζ0]
      calc moveConst * ε ≤ moveConst * (ζ / moveConst * (1 / (24 * K₂)) ^ 2) :=
            mul_le_mul_of_nonneg_left h₁ hmc.le
        _ = _ := by field_simp
    have h₃ : √(moveConst * ε / ζ) ≤ 1 / (24 * K₂) :=
      (Real.sqrt_le_sqrt h₂).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    calc 4 * cellDegree ^ 2 * √(moveConst * ε / ζ) / ζ = K₂ * √(moveConst * ε / ζ) := by
          rw [hK₂]; ring
      _ ≤ K₂ * (1 / (24 * K₂)) := mul_le_mul_of_nonneg_left h₃ hK₂0.le
      _ = 1 / 24 := by field_simp
  have c₃ : 2 * (200 * (Lr * 1024) ^ 2 * moveConst) * ε / δ ^ 2 ≤ 1 / 24 := by
    have h₁ := (hεle.trans (min_le_right _ _)).trans (min_le_right _ _)
    calc 2 * (200 * (Lr * 1024) ^ 2 * moveConst) * ε / δ ^ 2 = K₃ * ε := by rw [hK₃]; ring
      _ ≤ K₃ * (1 / (24 * K₃)) := mul_le_mul_of_nonneg_left h₁ hK₃0.le
      _ = 1 / 24 := by field_simp
  -- the bad events on the shell `k`
  set A₁ : ℕ → Set (Mask n) := fun k => {m | z * (36 * (Lr ^ (k + 1)) ^ 2) <
    ∑ e ∈ shellEdges a b k, if m e then (1 : ℝ) else 0} with hA₁
  set A₂ : ℕ → ℕ → Set (Mask n) := fun k i => {m | ζ / (scale i : ℝ) ^ 14 *
    (200 * (Lr ^ (k + 1) / scale i) ^ 2) < ∑ z ∈ cells (scale i) (net n (scale i))
      (shellField a b g k), moveAt ν η i m z} with hA₂
  set A₃ : ℕ → Set (Mask n) := fun k => {m | δ ^ 2 * (1 / 16) ^ k <
    (errorMeasure ν m).real {ξ | longPart ν η l a b g k m ξ ≠ 0}} with hA₃
  have hsub : {m | ¬Good ν η l a b g M δ m} ⊆ ⋃ k ∈ Finset.range M,
      ((A₁ k ∪ ⋃ i ∈ shortScales l k, A₂ k i) ∪ A₃ k) := by
    intro m hm
    by_contra hcon
    simp only [mem_iUnion, Finset.mem_range, mem_union, not_exists, not_or] at hcon
    refine hm fun k hk => ?_
    obtain ⟨⟨b₁, b₂⟩, b₃⟩ := hcon k hk
    refine ⟨integral_shortPart_sq_le hν hn hCf hg hδ hσz
      (le_of_eq (by rw [hz]; field_simp)) hζ0 (le_of_eq (by rw [hζ]; field_simp)) l k m (not_lt.1 b₁)
      fun i hi => not_lt.1 (b₂ i hi), not_lt.1 b₃⟩
  have hk : ∀ k, μ.real ((A₁ k ∪ ⋃ i ∈ shortScales l k, A₂ k i) ∪ A₃ k) ≤ 1 / 8 * (1 / 2) ^ k := by
    intro k
    have hpow : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    have d₁ : μ.real (A₁ k) ≤ 1 / 24 * (1 / 2) ^ k :=
      (measure_erased_le hμ hp hz0 (hpτ.trans (min_le_left _ _)) k).trans
        (mul_le_mul_of_nonneg_right c₁ hpow)
    have d₃ : μ.real (A₃ k) ≤ 1 / 24 * (1 / 2) ^ k :=
      (measure_long_le hν hη hμ hε hδ l k hA).trans (mul_le_mul_of_nonneg_right c₃ hpow)
    have d₂ : μ.real (⋃ i ∈ shortScales l k, A₂ k i) ≤ 1 / 24 * (1 / 2) ^ k := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      calc ∑ i ∈ shortScales l k, μ.real (A₂ k i)
          ≤ ∑ i ∈ shortScales l k, 1 / 24 * (1 / 2) ^ k * (1 / (scale i : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            obtain ⟨hil, hik⟩ := Finset.mem_filter.1 hi
            refine (measure_moved_le (a := a) (b := b) hν hη hμ hp hε hζ0 hε₁ hik (hA i (Finset.mem_range.1 hil))
              (h := shellField a b g k) fun e he => ?_).trans ?_
            · by_contra hc; exact he (by simp [shellField, show shellOf a b e ≠ k by omega])
            · have := mul_le_mul_of_nonneg_right c₂
                (show (0 : ℝ) ≤ 1 / (scale i : ℝ) ^ 2 * (1 / 2) ^ k by positivity)
              linarith
        _ = 1 / 24 * (1 / 2) ^ k * ∑ i ∈ shortScales l k, 1 / (scale i : ℝ) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 1 / 24 * (1 / 2) ^ k * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
              (by positivity : (0 : ℝ) ≤ 1 / (scale i : ℝ) ^ 2)).trans (sum_inv_scale_sq_le l)
        _ = _ := mul_one _
    have u₁ := measureReal_union_le (μ := μ) (A₁ k ∪ ⋃ i ∈ shortScales l k, A₂ k i) (A₃ k)
    have u₂ := measureReal_union_le (μ := μ) (A₁ k) (⋃ i ∈ shortScales l k, A₂ k i)
    linarith
  calc μ.real {m | ¬Good ν η l a b g M δ m} ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.range M, μ.real ((A₁ k ∪ ⋃ i ∈ shortScales l k, A₂ k i) ∪ A₃ k) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range M, 1 / 8 * (1 / 2) ^ k := Finset.sum_le_sum fun k _ => hk k
    _ = 1 / 8 * ∑ k ∈ Finset.range M, ((1 : ℝ) / 2) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / 4 := by have := sum_half_pow_le M; linarith

end BoseGas2D.Planar
