-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Torus

/-!
# Election, transport, and why no charge remains

The integer part of Lemma 3.1. A field `b` of proposals is thinned by an election. After the winners
are subtracted from the charges, every isolated neutral cluster is transported to one of its faces.
If nothing went wrong near a face, no charge is left there.
-/

@[expose] public section
noncomputable section

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

/-- A fixed order of the faces. -/
def rank (x : Vertex n) : ℕ := (Fintype.equivFin (Vertex n) x : ℕ)

lemma rank_injective : Function.Injective (rank (n := n)) := fun x y h =>
  (Fintype.equivFin (Vertex n)).injective (Fin.ext h)

/-- The faces within distance `s` of `x`. -/
def ball (x : Vertex n) (s : ℕ) : Finset (Vertex n) := Finset.univ.filter fun y => supDist y x ≤ s

@[simp] lemma mem_ball {x y : Vertex n} {s : ℕ} : y ∈ ball x s ↔ supDist y x ≤ s := by
  simp [ball]

open Classical in
/-- A proposal survives if no other proposal within `224 r` comes earlier in the order. -/
def elect (r : ℕ) (b : Vertex n → ℤ) (z : Vertex n) : ℤ :=
  if ∀ z', b z' ≠ 0 → supDist z' z ≤ 224 * r → rank z ≤ rank z' then b z else 0

/-- The charged faces within distance `L` of `w`. -/
def cluster (L : ℕ) (k : Vertex n → ℤ) (w : Vertex n) : Finset (Vertex n) :=
  (ball w L).filter fun y => k y ≠ 0

/-- The charges near `w` form an isolated cluster with total charge zero. -/
def Isolated (L : ℕ) (k : Vertex n → ℤ) (w : Vertex n) : Prop :=
  k w ≠ 0 ∧ (∀ w' ∈ cluster L k w, cluster L k w' = cluster L k w) ∧ ∑ y ∈ cluster L k w, k y = 0

open Classical in
/-- The charges left after all isolated neutral clusters are removed. -/
def residual (L : ℕ) (k : Vertex n → ℤ) (w : Vertex n) : ℤ := if Isolated L k w then 0 else k w

open Classical in
/-- The first face of a cluster. -/
def anchor (S : Finset (Vertex n)) : Vertex n :=
  if h : S.Nonempty then (S.exists_min_image rank h).choose else 0

open Classical in
/-- The integer field that carries each isolated neutral cluster to its first face. -/
def transport (L : ℕ) (k : Vertex n → ℤ) (e : Edge n) : ℤ :=
  ∑ w, if Isolated L k w then k w * path w (anchor (cluster L k w)) e else 0

lemma mem_cluster {L : ℕ} {k : Vertex n → ℤ} {w y : Vertex n} :
    y ∈ cluster L k w ↔ supDist y w ≤ L ∧ k y ≠ 0 := by simp [cluster]

lemma anchor_mem {S : Finset (Vertex n)} (h : S.Nonempty) : anchor S ∈ S := by
  unfold anchor
  rw [dif_pos h]
  exact (S.exists_min_image rank h).choose_spec.1

lemma Isolated.self_mem {L : ℕ} {k : Vertex n → ℤ} {w : Vertex n} (h : Isolated L k w) :
    w ∈ cluster L k w := mem_cluster.2 ⟨by simp, h.1⟩

lemma Isolated.of_mem {L : ℕ} {k : Vertex n → ℤ} {w w' : Vertex n} (h : Isolated L k w)
    (hw : w' ∈ cluster L k w) : Isolated L k w' := by
  have e := h.2.1 w' hw
  refine ⟨(mem_cluster.1 hw).2, fun y hy => ?_, by rw [e]; exact h.2.2⟩
  rw [e] at hy ⊢
  exact h.2.1 y hy

/-- The transport accounts for all removed charge. -/
theorem curl_transport (L : ℕ) (k : Vertex n → ℤ) :
    curl (transport L k) = k - residual L k := by
  classical
  have h₁ : transport L k = ∑ w, fun e => (if Isolated L k w then k w else 0) *
      path w (anchor (cluster L k w)) e := by
    funext e
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  funext y
  rw [h₁, curl_sum, Finset.sum_apply]
  simp only [curl_const_mul, curl_path, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have a₁ : ∑ w, (if Isolated L k w then k w else 0) * unit w y =
      if Isolated L k y then k y else 0 := by
    rw [Finset.sum_eq_single y]
    · simp [unit]
    · intro w _ hw; simp [unit, hw.symm]
    · simp
  have a₂ : ∑ w, (if Isolated L k w then k w else 0) * unit (anchor (cluster L k w)) y = 0 := by
    have e₁ : ∑ w, (if Isolated L k w then k w else 0) * unit (anchor (cluster L k w)) y =
        ∑ w ∈ Finset.univ.filter (fun w => Isolated L k w ∧ anchor (cluster L k w) = y), k w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : Isolated L k w
      · by_cases h' : anchor (cluster L k w) = y
        · simp [unit, h, h']
        · simp [unit, h, h', Ne.symm h']
      · simp [h]
    rw [e₁]
    by_cases hne : ∃ w₀, Isolated L k w₀ ∧ anchor (cluster L k w₀) = y
    · obtain ⟨w₀, hi, ha⟩ := hne
      have hy : y ∈ cluster L k w₀ := ha ▸ anchor_mem ⟨w₀, hi.self_mem⟩
      have : Finset.univ.filter (fun w => Isolated L k w ∧ anchor (cluster L k w) = y) =
          cluster L k w₀ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hw, hwa⟩
          have hy' : y ∈ cluster L k w := hwa ▸ anchor_mem ⟨w, hw.self_mem⟩
          have : cluster L k w = cluster L k w₀ := (hw.2.1 y hy').symm.trans (hi.2.1 y hy)
          exact this ▸ hw.self_mem
        · intro hw
          exact ⟨hi.of_mem hw, by rw [hi.2.1 w hw]; exact ha⟩
      rw [this]
      exact hi.2.2
    · push Not at hne
      rw [Finset.filter_eq_empty_iff.2 (fun w _ h => hne w h.1 h.2), Finset.sum_empty]
  rw [a₁, a₂]
  by_cases h : Isolated L k y <;> simp [residual, h]

/-! ### Signs -/

lemma elect_neg (r : ℕ) (b : Vertex n → ℤ) : elect r (-b) = -elect r b := by
  funext z; simp only [elect, Pi.neg_apply, neg_ne_zero]; split_ifs <;> simp

lemma cluster_neg (L : ℕ) (k : Vertex n → ℤ) (w : Vertex n) : cluster L (-k) w = cluster L k w := by
  ext y; simp [mem_cluster]

lemma isolated_neg (L : ℕ) (k : Vertex n → ℤ) (w : Vertex n) :
    Isolated L (-k) w ↔ Isolated L k w := by
  simp [Isolated, cluster_neg]

lemma residual_neg (L : ℕ) (k : Vertex n → ℤ) : residual L (-k) = -residual L k := by
  funext w
  have := isolated_neg L k w
  by_cases h : Isolated L k w
  · simp [residual, h, this.2 h]
  · have h' : ¬Isolated L (-k) w := fun c => h (this.1 c)
    simp [residual, h, h']

lemma transport_neg (L : ℕ) (k : Vertex n → ℤ) : transport L (-k) = -transport L k := by
  funext e
  simp only [transport, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have := isolated_neg L k w
  by_cases h : Isolated L k w
  · simp [h, this.2 h, cluster_neg]
  · have h' : ¬Isolated L (-k) w := fun c => h (this.1 c)
    simp [h, h']

/-! ### Locality -/

lemma elect_congr {r : ℕ} {b b' : Vertex n → ℤ} {z : Vertex n}
    (h : ∀ y, supDist y z ≤ 224 * r → b y = b' y) : elect r b z = elect r b' z := by
  have h₀ : b z = b' z := h z (by simp)
  have : (∀ z', b z' ≠ 0 → supDist z' z ≤ 224 * r → rank z ≤ rank z') ↔
      ∀ z', b' z' ≠ 0 → supDist z' z ≤ 224 * r → rank z ≤ rank z' :=
    ⟨fun H z' h₁ h₂ => H z' (by rwa [h z' h₂]) h₂, fun H z' h₁ h₂ => H z' (by rwa [← h z' h₂]) h₂⟩
  simp only [elect, this, h₀]

lemma cluster_congr {L : ℕ} {k k' : Vertex n → ℤ} {w : Vertex n}
    (h : ∀ y, supDist y w ≤ L → k y = k' y) : cluster L k w = cluster L k' w := by
  ext y
  simp only [mem_cluster]
  exact and_congr_right fun hy => by rw [h y hy]

lemma isolated_congr {L : ℕ} {k k' : Vertex n → ℤ} {w : Vertex n}
    (h : ∀ y, supDist y w ≤ 2 * L → k y = k' y) : Isolated L k w ↔ Isolated L k' w := by
  have h₀ : cluster L k w = cluster L k' w := cluster_congr fun y hy => h y (by omega)
  have h₁ : ∀ w' ∈ cluster L k w, cluster L k w' = cluster L k' w' := fun w' hw =>
    cluster_congr fun y hy => h y (by
      have := supDist_triangle y w' w; have := (mem_cluster.1 hw).1; omega)
  have h₂ : ∑ y ∈ cluster L k w, k y = ∑ y ∈ cluster L k' w, k' y := by
    rw [← h₀]; exact Finset.sum_congr rfl fun y hy => h y (by have := (mem_cluster.1 hy).1; omega)
  unfold Isolated
  rw [h w (by simp), h₂, ← h₀]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun H w' hw => by rw [← h₁ w' hw]; exact H w' hw, fun H w' hw => by rw [h₁ w' hw]; exact H w' hw⟩

lemma residual_congr {L : ℕ} {k k' : Vertex n → ℤ} {w : Vertex n}
    (h : ∀ y, supDist y w ≤ 2 * L → k y = k' y) : residual L k w = residual L k' w := by
  have h₁ := isolated_congr h
  have h₂ := h w (by simp)
  by_cases hi : Isolated L k w
  · simp [residual, hi, h₁.1 hi]
  · have hi' : ¬Isolated L k' w := fun c => hi (h₁.2 c)
    simp [residual, hi, hi', h₂]

lemma supDist_of_transport_term {L : ℕ} {k : Vertex n → ℤ} {w : Vertex n} {e : Edge n}
    (hi : Isolated L k w) (h : path w (anchor (cluster L k w)) e ≠ 0) :
    supDist w e.1 ≤ 2 * L + 1 := by
  have h₁ := path_support h
  have h₂ := (mem_cluster.1 (anchor_mem ⟨w, hi.self_mem⟩)).1
  have h₃ := supDist_triangle w (anchor (cluster L k w)) e.1
  rw [supDist_comm e.1] at h₁
  rw [supDist_comm] at h₂
  omega

lemma transport_support {L : ℕ} {k : Vertex n → ℤ} {e : Edge n} (h : transport L k e ≠ 0) :
    ∃ w, k w ≠ 0 ∧ supDist w e.1 ≤ 2 * L + 1 := by
  classical
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hi : Isolated L k w := by by_contra hc; simp [hc] at hw
  rw [if_pos hi] at hw
  exact ⟨w, hi.1, supDist_of_transport_term hi (right_ne_zero_of_mul hw)⟩

lemma transport_congr {L : ℕ} {k k' : Vertex n → ℤ} {e : Edge n}
    (h : ∀ y, supDist y e.1 ≤ 4 * L + 1 → k y = k' y) : transport L k e = transport L k' e := by
  classical
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : supDist w e.1 ≤ 2 * L + 1
  · have near : ∀ y, supDist y w ≤ 2 * L → k y = k' y := fun y hy =>
      h y (by have := supDist_triangle y w e.1; omega)
    have h₁ := isolated_congr near
    have h₂ : cluster L k w = cluster L k' w := cluster_congr fun y hy => near y (by omega)
    by_cases hi : Isolated L k w
    · simp [hi, h₁.1 hi, h₂, near w (by simp)]
    · have hi' : ¬Isolated L k' w := fun c => hi (h₁.2 c)
      simp [hi, hi']
  · have : ∀ κ : Vertex n → ℤ,
        (if Isolated L κ w then κ w * path w (anchor (cluster L κ w)) e else 0) = 0 := by
      intro κ
      split_ifs with hi
      · by_contra hc
        exact hw (supDist_of_transport_term hi (right_ne_zero_of_mul hc))
      · rfl
    rw [this, this]

/-! ### Why no charge remains -/

/-- Suppose that every center `z` of the net within `600 r` of `w` sees marks of diameter at most
`12 r` in its patch, proposes their total when that is nonzero and a mark is close, and otherwise
proposes only the correct total of a group that has a mark within `96 r`. Then no charge is left
at `w` after the election and the transport. -/
theorem no_charge_survives {r : ℕ} (hr : 1 ≤ r) {G : Finset (Vertex n)}
    (hG : ∀ x, ∃ z ∈ G, supDist z x ≤ r) (k b : Vertex n → ℤ) (hb : ∀ z, b z ≠ 0 → z ∈ G)
    (w : Vertex n)
    (h₁ : ∀ z ∈ G, supDist z w ≤ 600 * r → ∀ u u', k u ≠ 0 → k u' ≠ 0 →
      supDist u z ≤ 300 * r → supDist u' z ≤ 300 * r → supDist u u' ≤ 12 * r)
    (h₂ : ∀ z ∈ G, supDist z w ≤ 600 * r → (∃ u, k u ≠ 0 ∧ supDist u z ≤ 4 * r) →
      ∑ u ∈ ball z (300 * r), k u ≠ 0 → b z = ∑ u ∈ ball z (300 * r), k u)
    (h₃ : ∀ z ∈ G, supDist z w ≤ 600 * r → b z ≠ 0 →
      (∃ u, k u ≠ 0 ∧ supDist u z ≤ 96 * r) ∧ b z = ∑ u ∈ ball z (300 * r), k u) :
    residual (128 * r) (k - elect r b) w = 0 := by
  classical
  by_contra hw
  set κ : Vertex n → ℤ := k - elect r b with hκ
  have hw0 : κ w ≠ 0 := by
    intro h; apply hw; simp [residual, h]
  have elect_ne : ∀ z, elect r b z ≠ 0 → b z ≠ 0 := by
    intro z hz h; apply hz; simp [elect, h]
  -- an old mark near `w`
  obtain ⟨u, hu, huw⟩ : ∃ u, k u ≠ 0 ∧ supDist u w ≤ 96 * r := by
    by_cases h : k w = 0
    · have hbw : b w ≠ 0 := elect_ne w (by intro h'; apply hw0; simp [hκ, h, h'])
      exact (h₃ w (hb w hbw) (by simp) hbw).1
    · exact ⟨w, h, by simp⟩
  -- all marks within `480 r` of `u` are within `12 r`
  have near : ∀ u', k u' ≠ 0 → supDist u' u ≤ 480 * r → supDist u' u ≤ 12 * r := by
    intro u' hu' hd
    obtain ⟨y, hy₁, hy₂⟩ := exists_midpoint hd
    obtain ⟨z, hz, hzy⟩ := hG y
    have t₁ := supDist_triangle u' y z
    have t₂ := supDist_triangle u y z
    have t₃ := supDist_triangle z y u
    have t₄ := supDist_triangle z u w
    have s₁ := supDist_comm y z
    have s₂ := supDist_comm y u
    exact h₁ z hz (by omega) u' u hu' hu (by omega) (by omega)
  set C : Finset (Vertex n) := (ball u (12 * r)).filter fun y => k y ≠ 0 with hC
  have memC : ∀ y, y ∈ C ↔ supDist y u ≤ 12 * r ∧ k y ≠ 0 := fun y => by simp [hC]
  set m : ℤ := ∑ y ∈ C, k y with hm
  -- the patch of any center within `108 r` of `u` contains exactly the marks `C`
  have patch : ∀ z, supDist z u ≤ 108 * r → ∑ y ∈ ball z (300 * r), k y = m := by
    intro z hz
    rw [hm]
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
    · intro y hy
      have := ((memC y).1 hy).1
      have t := supDist_triangle y u z
      have s := supDist_comm u z
      exact mem_ball.2 (by omega)
    · intro y hy
      rw [Finset.mem_sdiff, mem_ball, memC] at hy
      by_contra hk
      have t := supDist_triangle y z u
      exact hy.2 ⟨near y hk (by omega), hk⟩
  -- a proposal within `332 r` of `u` comes from within `108 r` and has the value `m`
  have voter : ∀ z, b z ≠ 0 → supDist z u ≤ 332 * r → supDist z u ≤ 108 * r ∧ b z = m := by
    intro z hz hd
    have t := supDist_triangle z u w
    obtain ⟨⟨v, hv, hvz⟩, hbz⟩ := h₃ z (hb z hz) (by omega) hz
    have t₁ := supDist_triangle v z u
    have hvu := near v hv (by omega)
    have t₂ := supDist_triangle z v u
    have s := supDist_comm z v
    have hz' : supDist z u ≤ 108 * r := by omega
    exact ⟨hz', hbz.trans (patch z hz')⟩
  -- the set `S` of charged faces near `u`, with total zero
  obtain ⟨S, hS, hSu, hSd, hSm⟩ : ∃ S : Finset (Vertex n),
      (∀ y, supDist y u ≤ 332 * r → (y ∈ S ↔ κ y ≠ 0)) ∧ (∀ y ∈ S, supDist y u ≤ 108 * r) ∧
      (∀ y ∈ S, ∀ y' ∈ S, supDist y y' ≤ 128 * r) ∧ ∑ y ∈ S, κ y = 0 := by
    set S : Finset (Vertex n) := (ball u (332 * r)).filter fun y => κ y ≠ 0 with hSdef
    have memS : ∀ y, y ∈ S ↔ supDist y u ≤ 332 * r ∧ κ y ≠ 0 := fun y => by simp [hSdef]
    -- at most one proposal survives near `u`, and exactly one if `m ≠ 0`
    have uniq : ∀ z z', elect r b z ≠ 0 → elect r b z' ≠ 0 → supDist z u ≤ 332 * r →
        supDist z' u ≤ 332 * r → z = z' := by
      intro z z' hz hz' hd hd'
      have hv := voter z (elect_ne z hz) hd
      have hv' := voter z' (elect_ne z' hz') hd'
      have t := supDist_triangle z u z'
      have s := supDist_comm z' u
      have s' := supDist_comm z z'
      have c : ∀ z'', b z'' ≠ 0 → supDist z'' z ≤ 224 * r → rank z ≤ rank z'' := by
        by_contra hc; apply hz; simp only [elect, if_neg hc]
      have c' : ∀ z'', b z'' ≠ 0 → supDist z'' z' ≤ 224 * r → rank z' ≤ rank z'' := by
        by_contra hc; apply hz'; simp only [elect, if_neg hc]
      exact rank_injective (le_antisymm (c z' (elect_ne z' hz') (by omega))
        (c' z (elect_ne z hz) (by omega)))
    have total : ∑ y ∈ ball u (332 * r), elect r b y = m := by
      by_cases hm0 : m = 0
      · rw [hm0]
        refine Finset.sum_eq_zero fun y hy => ?_
        by_contra hc
        exact elect_ne y hc ((voter y (elect_ne y hc) (mem_ball.1 hy)).2.trans hm0)
      · -- a center within `r` of `u` must vote
        obtain ⟨z₀, hz₀, hd₀⟩ := hG u
        have t := supDist_triangle z₀ u w
        have hb₀ : b z₀ = m := by
          have p := patch z₀ (by omega)
          rw [← p]
          exact h₂ z₀ hz₀ (by omega) ⟨u, hu, by rw [supDist_comm]; omega⟩ (by rw [p]; exact hm0)
        set T : Finset (Vertex n) := (ball u (332 * r)).filter fun y => b y ≠ 0 with hT
        have hTne : T.Nonempty := ⟨z₀, by
          simp only [hT, Finset.mem_filter, mem_ball]; exact ⟨by omega, by rw [hb₀]; exact hm0⟩⟩
        obtain ⟨z, hzT, hzmin⟩ := T.exists_min_image rank hTne
        simp only [hT, Finset.mem_filter, mem_ball] at hzT hzmin
        have hvz := voter z hzT.2 hzT.1
        have hez : elect r b z = m := by
          have c : ∀ z', b z' ≠ 0 → supDist z' z ≤ 224 * r → rank z ≤ rank z' := by
            intro z' hz' hd
            have t := supDist_triangle z' z u
            exact hzmin z' ⟨by omega, hz'⟩
          simp only [elect, if_pos c]
          exact hvz.2
        rw [Finset.sum_eq_single z]
        · exact hez
        · intro y hy hyz
          by_contra hc
          exact hyz (uniq y z hc (by rw [hez]; exact hm0) (mem_ball.1 hy) hzT.1)
        · intro h; exact (h (mem_ball.2 hzT.1)).elim
    have hsub : ∀ y ∈ S, supDist y u ≤ 12 * r ∨ (elect r b y ≠ 0 ∧ supDist y u ≤ 108 * r) := by
      intro y hy
      obtain ⟨hd, hy0⟩ := (memS y).1 hy
      by_cases h : elect r b y = 0
      · left
        have : k y ≠ 0 := by intro h'; apply hy0; simp [hκ, h, h']
        exact near y this (by omega)
      · exact Or.inr ⟨h, (voter y (elect_ne y h) hd).1⟩
    refine ⟨S, fun y hy => by rw [memS]; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩, ?_, ?_, ?_⟩
    · intro y hy; rcases hsub y hy with h | h <;> omega
    · intro y hy y' hy'
      have t := supDist_triangle y u y'
      have s := supDist_comm y' u
      rcases hsub y hy with h | h <;> rcases hsub y' hy' with h' | h' <;> try omega
      have := uniq y y' h.1 h'.1 (by omega) (by omega)
      rw [this]; simp
    · have e₁ : ∑ y ∈ S, κ y = ∑ y ∈ ball u (332 * r), κ y := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hy' => ?_
        by_contra hc; exact hy' ((memS y).2 ⟨mem_ball.1 hy, hc⟩)
      have e₂ : ∑ y ∈ ball u (332 * r), k y = m := by
        rw [hm]
        symm
        refine Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl
        · intro y hy; have := ((memC y).1 hy).1; exact mem_ball.2 (by omega)
        · intro y hy
          rw [Finset.mem_sdiff, mem_ball, memC] at hy
          by_contra hk
          exact hy.2 ⟨near y hk (by omega), hk⟩
      rw [e₁]
      simp only [hκ, Pi.sub_apply, Finset.sum_sub_distrib, e₂, total, sub_self]
  -- the cluster of every face of `S` is `S`
  have cl : ∀ y ∈ S, cluster (128 * r) κ y = S := by
    intro y hy
    ext y'
    rw [mem_cluster]
    constructor
    · rintro ⟨hd, hk⟩
      have t := supDist_triangle y' y u
      have := hSu y hy
      exact (hS y' (by omega)).2 hk
    · intro hy'
      exact ⟨hSd y' hy' y hy, (hS y' (by have := hSu y' hy'; omega)).1 hy'⟩
  have hwS : w ∈ S := (hS w (by rw [supDist_comm]; omega)).2 hw0
  apply hw
  have : Isolated (128 * r) κ w := by
    refine ⟨hw0, fun y hy => ?_, by rw [cl w hwS]; exact hSm⟩
    rw [cl w hwS] at hy ⊢
    exact cl y hy
  simp [residual, this]

end BoseGas2D.Planar
