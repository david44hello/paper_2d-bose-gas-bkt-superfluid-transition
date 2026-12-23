-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Connection by active edges

Each edge of a finite graph is active with probability `q`, independently. If every vertex is the
start of at most two edges and the end of at most two edges, then two vertices at distance `d` are
connected by active edges with probability at most `(4q)^d`.
-/

@[expose] public section
noncomputable section

namespace BoseGas2D.Planar.Active

variable {V E : Type*}

section Walks

variable (src tgt : E → V) (A : Finset E)

/-- The vertex `x` is joined to `b` by `k` steps along edges of `A`. -/
def Reach (b : V) : ℕ → V → Prop
  | 0, x => x = b
  | k + 1, x => ∃ e ∈ A, (src e = x ∧ Reach b k (tgt e)) ∨ (tgt e = x ∧ Reach b k (src e))

/-- The vertex `x` is connected to `b` by edges of `A`. -/
def Conn (b x : V) : Prop := ∃ k, Reach src tgt A b k x

/-- There is a walk of `d` steps from `x` along distinct edges of `A` outside `S`. -/
def Trail [DecidableEq E] : ℕ → V → Finset E → Prop
  | 0, _, _ => True
  | d + 1, x, S => ∃ e, (e ∈ A ∧ e ∉ S) ∧ ((src e = x ∧ Trail d (tgt e) (insert e S)) ∨
      (tgt e = x ∧ Trail d (src e) (insert e S)))

variable {src tgt A}

lemma conn_refl (b : V) : Conn src tgt A b b := ⟨0, rfl⟩

lemma conn_src_iff {e : E} (he : e ∈ A) (b : V) :
    Conn src tgt A b (src e) ↔ Conn src tgt A b (tgt e) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, e, he, Or.inr ⟨rfl, hk⟩⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, e, he, Or.inl ⟨rfl, hk⟩⟩

/-- A function that changes by at most one along each edge bounds the number of steps. -/
lemma Reach.le {ρ : V → ℕ} (h₁ : ∀ e, ρ (src e) ≤ ρ (tgt e) + 1)
    (h₂ : ∀ e, ρ (tgt e) ≤ ρ (src e) + 1) {b : V} (hb : ρ b = 0) :
    ∀ (k : ℕ) (x : V), Reach src tgt A b k x → ρ x ≤ k := by
  intro k
  induction k with
  | zero => intro x hx; rw [show x = b from hx, hb]
  | succ k ih =>
    rintro x ⟨e, -, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · have := ih _ h; have := h₁ e; omega
    · have := ih _ h; have := h₂ e; omega

/-- A shortest walk uses distinct edges. -/
lemma Reach.trail [DecidableEq E] {b : V} : ∀ (d k : ℕ) (x : V) (S : Finset E), d ≤ k →
    Reach src tgt A b k x → (∀ j < k, ¬ Reach src tgt A b j x) →
    (∀ e ∈ S, (∀ j ≤ k, ¬ Reach src tgt A b j (src e)) ∨
      ∀ j ≤ k, ¬ Reach src tgt A b j (tgt e)) → Trail src tgt A d x S := by
  intro d
  induction d with
  | zero => intros; trivial
  | succ d ih =>
    intro k x S hdk hx hmin hS
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨e, he, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ := hx
    · refine ⟨e, ⟨he, fun heS => ?_⟩, Or.inl ⟨rfl, ih k _ _ (by omega) h (fun j hj hr => ?_) ?_⟩⟩
      · rcases hS e heS with h' | h'
        · exact h' (k + 1) le_rfl ⟨e, he, Or.inl ⟨rfl, h⟩⟩
        · exact h' k (by omega) h
      · exact hmin (j + 1) (by omega) ⟨e, he, Or.inl ⟨rfl, hr⟩⟩
      · intro e' he'
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact Or.inl fun j hj => hmin j (by omega)
        · exact (hS e' he').imp (fun H j hj => H j (by omega)) fun H j hj => H j (by omega)
    · refine ⟨e, ⟨he, fun heS => ?_⟩, Or.inr ⟨rfl, ih k _ _ (by omega) h (fun j hj hr => ?_) ?_⟩⟩
      · rcases hS e heS with h' | h'
        · exact h' k (by omega) h
        · exact h' (k + 1) le_rfl ⟨e, he, Or.inr ⟨rfl, h⟩⟩
      · exact hmin (j + 1) (by omega) ⟨e, he, Or.inr ⟨rfl, hr⟩⟩
      · intro e' he'
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact Or.inr fun j hj => hmin j (by omega)
        · exact (hS e' he').imp (fun H j hj => H j (by omega)) fun H j hj => H j (by omega)

lemma Conn.trail [DecidableEq E] {ρ : V → ℕ} (h₁ : ∀ e, ρ (src e) ≤ ρ (tgt e) + 1)
    (h₂ : ∀ e, ρ (tgt e) ≤ ρ (src e) + 1) {b x : V} (hb : ρ b = 0) (h : Conn src tgt A b x) :
    Trail src tgt A (ρ x) x ∅ := by
  classical
  have h' : ∃ k, Reach src tgt A b k x := h
  exact Reach.trail _ (Nat.find h') x ∅ (Reach.le h₁ h₂ hb _ _ (Nat.find_spec h'))
    (Nat.find_spec h') (fun j hj => Nat.find_min h' hj) (by simp)

end Walks

/-! ### Probabilities -/

variable [Fintype E] [DecidableEq E]

/-- The probability that `A` is the set of active edges. -/
def pr (q : ℝ) (A : Finset E) : ℝ := ∏ e, if e ∈ A then q else 1 - q

open Classical in
/-- The probability of a property of the set of active edges. -/
def prob (q : ℝ) (p : Finset E → Prop) : ℝ := ∑ A : Finset E, if p A then pr q A else 0

variable {q : ℝ}

lemma pr_nonneg (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (A : Finset E) : 0 ≤ pr q A :=
  Finset.prod_nonneg fun e _ => by split_ifs <;> linarith

lemma prob_mono (h₀ : 0 ≤ q) (h₁ : q ≤ 1) {p p' : Finset E → Prop} (h : ∀ A, p A → p' A) :
    prob q p ≤ prob q p' := by
  refine Finset.sum_le_sum fun A _ => ?_
  have := pr_nonneg h₀ h₁ A
  by_cases hp : p A
  · simp [hp, h A hp]
  · simp only [hp, ite_false]; split_ifs <;> linarith

lemma prob_or (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (p p' : Finset E → Prop) :
    prob q (fun A => p A ∨ p' A) ≤ prob q p + prob q p' := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A _ => ?_
  have := pr_nonneg h₀ h₁ A
  by_cases hp : p A <;> by_cases hp' : p' A <;> simp [hp, hp', this]

lemma prob_exists (h₀ : 0 ≤ q) (h₁ : q ≤ 1) {ι : Type*} (T : Finset ι)
    (p : ι → Finset E → Prop) :
    prob q (fun A => ∃ i ∈ T, p i A) ≤ ∑ i ∈ T, prob q (p i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [prob]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    refine (prob_mono h₀ h₁ (p' := fun A => p i A ∨ ∃ i ∈ T, p i A) fun A hA => ?_).trans
      ((prob_or h₀ h₁ _ _).trans (add_le_add le_rfl ih))
    simpa using hA

lemma prob_superset (S : Finset E) : prob q (fun A => S ⊆ A) = q ^ S.card := by
  classical
  have h := Finset.prod_add (fun _ : E => q) (fun e => if e ∈ S then 0 else 1 - q) Finset.univ
  have hl : ∏ e : E, (q + if e ∈ S then 0 else 1 - q) = q ^ S.card := by
    rw [← Finset.prod_const, ← Finset.prod_subset (Finset.subset_univ S)]
    · exact Finset.prod_congr rfl fun e he => by simp [he]
    · intro e _ he; simp [he]
  rw [← hl, h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : S ⊆ A
  · rw [ite_eq_left hA, pr, ← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun e he => by simp [he]
    · refine Finset.prod_congr rfl fun e he => ?_
      have he' : e ∉ A := (Finset.mem_sdiff.1 he).2
      have heS : e ∉ S := fun h => he' (hA h)
      simp [he', heS]
  · rw [ite_eq_right hA]
    obtain ⟨e, he, heA⟩ := Finset.not_subset.1 hA
    rw [Finset.prod_eq_zero (i := e) (s := Finset.univ \ A) (by simp [heA]) (by simp [he]),
      mul_zero]

variable [DecidableEq V] {src tgt : E → V}

/-- The union bound over trails. -/
lemma prob_trail_le (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (hs : ∀ x, (Finset.univ.filter fun e => src e = x).card ≤ 2)
    (ht : ∀ x, (Finset.univ.filter fun e => tgt e = x).card ≤ 2) :
    ∀ (d : ℕ) (x : V) (S : Finset E),
      prob q (fun A => S ⊆ A ∧ Trail src tgt A d x S) ≤ (4 * q) ^ d * q ^ S.card := by
  intro d
  induction d with
  | zero =>
    intro x S
    rw [pow_zero, one_mul, ← prob_superset]
    exact prob_mono h₀ h₁ fun A h => h.1
  | succ d ih =>
    intro x S
    set c : ℝ := (4 * q) ^ d * q ^ (S.card + 1) with hc
    have hc₀ : 0 ≤ c := by positivity
    have hstep : ∀ e ∉ S, ∀ y, prob q (fun A => insert e S ⊆ A ∧ Trail src tgt A d y (insert e S))
        ≤ c := fun e he y => by
      have := ih y (insert e S)
      rwa [Finset.card_insert_of_notMem he] at this
    have hhalf : ∀ (T : Finset E) (f : E → V), T.card ≤ 2 →
        prob q (fun A => ∃ e ∈ T, e ∉ S ∧ insert e S ⊆ A ∧ Trail src tgt A d (f e) (insert e S))
          ≤ 2 * c := fun T f hT => by
      refine (prob_exists h₀ h₁ T _).trans ?_
      calc _ ≤ ∑ _e ∈ T, c := Finset.sum_le_sum fun e _ => by
            by_cases he : e ∈ S
            · simpa [he, prob] using hc₀
            · simpa only [he, not_false_eq_true, true_and] using hstep e he (f e)
        _ = T.card * c := by simp
        _ ≤ 2 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hc₀
    refine (prob_mono h₀ h₁ (p' := fun A =>
      (∃ e ∈ Finset.univ.filter fun e => src e = x,
        e ∉ S ∧ insert e S ⊆ A ∧ Trail src tgt A d (tgt e) (insert e S)) ∨
      ∃ e ∈ Finset.univ.filter fun e => tgt e = x,
        e ∉ S ∧ insert e S ⊆ A ∧ Trail src tgt A d (src e) (insert e S)) ?_).trans
      ((prob_or h₀ h₁ _ _).trans
        ((add_le_add (hhalf _ tgt (hs x)) (hhalf _ src (ht x))).trans (le_of_eq ?_)))
    · rintro A ⟨hSA, e, ⟨heA, heS⟩, ⟨hx, h⟩ | ⟨hx, h⟩⟩
      · exact Or.inl ⟨e, by simp [hx], heS, Finset.insert_subset heA hSA, h⟩
      · exact Or.inr ⟨e, by simp [hx], heS, Finset.insert_subset heA hSA, h⟩
    · rw [hc]; ring

/-- Two vertices at distance `d` are connected by active edges with probability at most
`(4q)^d`. -/
theorem prob_conn_le (h₀ : 0 ≤ q) (h₁ : q ≤ 1)
    (hs : ∀ x, (Finset.univ.filter fun e => src e = x).card ≤ 2)
    (ht : ∀ x, (Finset.univ.filter fun e => tgt e = x).card ≤ 2)
    {ρ : V → ℕ} (hρ₁ : ∀ e, ρ (src e) ≤ ρ (tgt e) + 1) (hρ₂ : ∀ e, ρ (tgt e) ≤ ρ (src e) + 1)
    {b : V} (hb : ρ b = 0) (x : V) :
    prob q (fun A => Conn src tgt A b x) ≤ (4 * q) ^ ρ x := by
  have h := prob_trail_le h₀ h₁ hs ht (ρ x) x ∅
  rw [Finset.card_empty, pow_zero, mul_one] at h
  exact (prob_mono h₀ h₁ fun A hA => ⟨Finset.empty_subset _, hA.trail hρ₁ hρ₂ hb⟩).trans h

end BoseGas2D.Planar.Active
