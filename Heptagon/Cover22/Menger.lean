/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Mathlib

/-!
# Disjoint paths and the slope-interval network

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

* `menger`: the directed Menger theorem for finite graphs in the form of max-flow/min-cut: if every cut contains at
  least `k` vertices, there are `k` paths from `A` to `B` without common vertices. The proof uses Hall's theorem: every
  vertex outside `B` gets a successor or itself, and `#A - k` vertices of `A` get a dummy.
* `exists_paths`: the network of the section on the paths at a split, without any geometry. `F` is a set of
  sequences `e 0, ..., e L` of points along which the numbers `r (e s) (e (s+1))` (ranks of slopes) increase. If no
  set of fewer than `k` points meets all of `F`, there are `k` such sequences, made of segments of members of `F`, with
  different first points and different last points; and where two of them use the same point at the same position, the
  interval from the incoming to the outgoing slope of one lies before that of the other.

The vertices of the network are the gaps `(s, v, g)`: position `s`, point `v`, gap `g` between the slopes of rank `g - 1`
and `g`. (All slopes are used at every point, not only the ones of segments at `v`; this changes nothing.)
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

section Menger

variable {V : Type*} [DecidableEq V]

/-- **Menger's theorem for directed graphs (cut form).** `N` is the set of vertices, `R` the arcs. A cut is given by
its side `X` of the starts `A`: it consists of the points of `A` outside `X` and the points outside `X` that are
reached by an arc from `X`. If every cut has at least `k` points, there are `k` points `x` of `A` and a function `f`
such that the paths `x, f x, f (f x), ...` reach `B` and have no common points. -/
theorem menger (R : V → V → Prop) [∀ v w, Decidable (R v w)] {N A B : Finset V} (hA : A ⊆ N) (hAB : Disjoint A B)
    {k : ℕ}
    (hcut : ∀ X ⊆ N, Disjoint X B → k ≤ #((A \ X) ∪ N.filter fun w => w ∉ X ∧ ∃ v ∈ X, R v w)) :
    ∃ A' ⊆ A, #A' = k ∧ ∃ (f : V → V) (len : V → ℕ), ∀ x ∈ A',
      (∀ i < len x, R (f^[i] x) (f^[i + 1] x)) ∧ f^[len x] x ∈ B ∧
      ∀ y ∈ A', ∀ i ≤ len x, ∀ j ≤ len y, f^[i] x = f^[j] y → x = y := by
  classical
  have hkA : k ≤ #A := by
    have := hcut ∅ (empty_subset _) (disjoint_empty_left _)
    simpa using this
  let t : V → Finset (V ⊕ Fin (#A - k)) := fun v =>
    (N.filter fun w => w ∉ A ∧ (R v w ∨ w = v)).disjSum (if v ∈ A then univ else ∅)
  -- Hall's condition
  have hall : ∀ s : Finset {v // v ∈ N \ B}, #s ≤ #(s.biUnion fun v => t v) := by
    intro s
    set X : Finset V := s.map (Function.Embedding.subtype _) with hX
    have hXs : #X = #s := card_map _
    have hXm : ∀ v ∈ X, v ∈ N \ B ∧ ∃ h, (⟨v, h⟩ : {v // v ∈ N \ B}) ∈ s := fun v hv => by
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hv
      exact ⟨u.2, u.2, hu⟩
    have hXN : X ⊆ N := fun v hv => (mem_sdiff.1 (hXm v hv).1).1
    have hXB : Disjoint X B := disjoint_left.2 fun v hv => (mem_sdiff.1 (hXm v hv).1).2
    set Y := N.filter fun w => w ∉ X ∧ ∃ v ∈ X, R v w with hY
    have hYX : Disjoint (X \ A) (Y \ A) := disjoint_left.2 fun v h1 h2 =>
      (mem_filter.1 (mem_sdiff.1 h2).1).2.1 (mem_sdiff.1 h1).1
    have hin : ∀ w ∈ (X \ A) ∪ (Y \ A), Sum.inl w ∈ s.biUnion fun v => t v := by
      intro w hw
      rcases mem_union.1 hw with hw | hw
      · obtain ⟨hwX, hwA⟩ := mem_sdiff.1 hw
        obtain ⟨_, h, hs⟩ := hXm w hwX
        exact mem_biUnion.2 ⟨_, hs, inl_mem_disjSum.2 (mem_filter.2 ⟨hXN hwX, hwA, Or.inr rfl⟩)⟩
      · obtain ⟨hwY, hwA⟩ := mem_sdiff.1 hw
        obtain ⟨hwN, _, v, hvX, hvw⟩ := mem_filter.1 hwY
        obtain ⟨_, h, hs⟩ := hXm v hvX
        exact mem_biUnion.2 ⟨_, hs, inl_mem_disjSum.2 (mem_filter.2 ⟨hwN, hwA, Or.inl hvw⟩)⟩
    have hd : #X = #(X ∩ A) + #(X \ A) := (card_inter_add_card_sdiff X A).symm
    by_cases hXA : (X ∩ A).Nonempty
    · obtain ⟨a, ha⟩ := hXA
      obtain ⟨haX, haA⟩ := mem_inter.1 ha
      obtain ⟨_, h, hs⟩ := hXm a haX
      have hsub : ((X \ A) ∪ (Y \ A)).disjSum (univ : Finset (Fin (#A - k))) ⊆ s.biUnion fun v => t v := by
        intro w hw
        rcases w with w | w
        · exact hin w (inl_mem_disjSum.1 hw)
        · refine mem_biUnion.2 ⟨_, hs, inr_mem_disjSum.2 ?_⟩
          rw [ite_eq_left haA]
          exact mem_univ _
      have h1 := card_le_card hsub
      rw [card_disjSum, card_union_of_disjoint hYX, card_univ, Fintype.card_fin] at h1
      have h2 : k ≤ #(A \ X) + #(Y \ A) := by
        refine (hcut X hXN hXB).trans (le_trans (card_le_card fun w hw => ?_) (card_union_le _ _))
        rcases mem_union.1 hw with hw | hw
        · exact mem_union_left _ hw
        · by_cases hwA : w ∈ A
          · exact mem_union_left _ (mem_sdiff.2 ⟨hwA, (mem_filter.1 hw).2.1⟩)
          · exact mem_union_right _ (mem_sdiff.2 ⟨hw, hwA⟩)
      have h3 : #A = #(X ∩ A) + #(A \ X) := by rw [inter_comm]; exact (card_inter_add_card_sdiff A X).symm
      omega
    · rw [not_nonempty_iff_eq_empty] at hXA
      rw [hXA, card_empty, zero_add] at hd
      rw [← hXs, hd, ← card_map (Function.Embedding.inl : V ↪ V ⊕ Fin (#A - k))]
      refine card_le_card fun w hw => ?_
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
      exact hin u (mem_union_left _ hu)
  obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective fun v : {v // v ∈ N \ B} => t v).1 hall
  let G : V → V ⊕ Fin (#A - k) := fun v => if h : v ∈ N \ B then g ⟨v, h⟩ else Sum.inl v
  have hG : ∀ v ∈ N \ B, G v ∈ t v := fun v hv => by
    simp only [G, dite_eq_left hv]; exact hgt ⟨v, hv⟩
  have hGi : ∀ v ∈ N \ B, ∀ w ∈ N \ B, G v = G w → v = w := fun v hv w hw h => by
    simp only [G, dite_eq_left hv, dite_eq_left hw] at h
    exact congrArg Subtype.val (hg h)
  let f : V → V := fun v => Sum.elim id (fun _ => v) (G v)
  have hf : ∀ {v w}, G v = Sum.inl w → f v = w := fun h => by simp [f, h]
  -- the starts with a successor
  let A₀ := A.filter fun v => ∃ w, G v = Sum.inl w
  have hA₀ : k ≤ #A₀ := by
    have h1 : #(A.filter fun v => ¬ ∃ w, G v = Sum.inl w) ≤ #(univ : Finset (Fin (#A - k))) := by
      rw [← card_map (Function.Embedding.inr : Fin (#A - k) ↪ V ⊕ Fin (#A - k))]
      refine card_le_card_of_injOn G (fun v hv => ?_) fun v hv w hw h => ?_
      · obtain ⟨_, h⟩ := mem_filter.1 (mem_coe.1 hv)
        rcases hGv : G v with w | w
        · exact absurd ⟨w, hGv⟩ h
        · exact mem_coe.2 (mem_map.2 ⟨w, mem_univ _, rfl⟩)
      · have hv := (mem_filter.1 (mem_coe.1 hv)).1
        have hw := (mem_filter.1 (mem_coe.1 hw)).1
        exact hGi v (mem_sdiff.2 ⟨hA hv, disjoint_left.1 hAB hv⟩) w (mem_sdiff.2 ⟨hA hw, disjoint_left.1 hAB hw⟩) h
    have h2 : #A₀ + #(A.filter fun v => ¬ ∃ w, G v = Sum.inl w) = #A := card_filter_add_card_filter_not _
    rw [card_univ, Fintype.card_fin] at h1
    omega
  -- the path from `x`, as long as it has not reached `B`
  have inv : ∀ x ∈ A₀, ∀ i, (∀ j < i, f^[j] x ∉ B) → f^[i] x ∈ N ∧ (i ≠ 0 → f^[i] x ∉ A) := by
    intro x hx i
    obtain ⟨hxA, w, hw⟩ := mem_filter.1 hx
    induction i with
    | zero => exact fun _ => ⟨hA hxA, fun h => absurd rfl h⟩
    | succ i ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih fun j hj => h j (by omega)
      have hv : f^[i] x ∈ N \ B := mem_sdiff.2 ⟨h1, h i (by omega)⟩
      have h3 : ∃ w, G (f^[i] x) = Sum.inl w := by
        by_cases hi : i = 0
        · subst hi; exact ⟨w, hw⟩
        · rcases hGv : G (f^[i] x) with w | w
          · exact ⟨w, rfl⟩
          · have h4 := hG _ hv
            rw [hGv] at h4
            have h5 := inr_mem_disjSum.1 h4
            rw [ite_eq_right (h2 hi)] at h5
            exact absurd h5 (notMem_empty _)
      obtain ⟨u, hu⟩ := h3
      have h4 := hG _ hv
      rw [hu] at h4
      obtain ⟨h5, h6, _⟩ := mem_filter.1 (inl_mem_disjSum.1 h4)
      rw [Function.iterate_succ_apply', hf hu]
      exact ⟨h5, fun _ => h6⟩
  have hGf : ∀ x ∈ A₀, ∀ i, (∀ j < i + 1, f^[j] x ∉ B) → G (f^[i] x) = Sum.inl (f^[i + 1] x) := by
    intro x hx i h
    rcases hGv : G (f^[i] x) with w | w
    · rw [Function.iterate_succ_apply', hf hGv]
    · exfalso
      by_cases hi : i = 0
      · subst hi
        obtain ⟨_, u, hu⟩ := mem_filter.1 hx
        rw [Function.iterate_zero, id, hu] at hGv
        exact absurd hGv (by simp)
      · obtain ⟨h1, h2⟩ := inv x hx i fun j hj => h j (by omega)
        have h4 := hG _ (mem_sdiff.2 ⟨h1, h i (by omega)⟩)
        rw [hGv] at h4
        have h5 := inr_mem_disjSum.1 h4
        rw [ite_eq_right (h2 hi)] at h5
        exact absurd h5 (notMem_empty _)
  have inj : ∀ x ∈ A₀, ∀ y ∈ A₀, ∀ i j, (∀ l < i, f^[l] x ∉ B) → (∀ l < j, f^[l] y ∉ B) → f^[i] x = f^[j] y →
      i = j ∧ x = y := by
    intro x hx y hy i
    induction i with
    | zero =>
      intro j _ hj h
      by_cases hj0 : j = 0
      · subst hj0; exact ⟨rfl, h⟩
      · exact absurd (h ▸ (mem_filter.1 hx).1) ((inv y hy j hj).2 hj0)
    | succ i ih =>
      intro j hi hj h
      rcases j with _ | j
      · exact absurd (h.symm ▸ (mem_filter.1 hy).1) ((inv x hx _ hi).2 (Nat.succ_ne_zero i))
      · have h1 := hGf x hx i hi
        have h2 := hGf y hy j hj
        rw [h, ← h2] at h1
        have h3 := hGi _ (mem_sdiff.2 ⟨(inv x hx i fun l hl => hi l (by omega)).1, hi i (by omega)⟩) _
          (mem_sdiff.2 ⟨(inv y hy j fun l hl => hj l (by omega)).1, hj j (by omega)⟩) h1
        obtain ⟨h4, h5⟩ := ih j (fun l hl => hi l (by omega)) (fun l hl => hj l (by omega)) h3
        exact ⟨by omega, h5⟩
  -- every path reaches `B`
  have reach : ∀ x ∈ A₀, ∃ i, f^[i] x ∈ B := by
    intro x hx
    by_contra! h
    have h1 : Set.InjOn (fun i => f^[i] x) (range (#N + 1) : Set ℕ) := fun i _ j _ e =>
      (inj x hx x hx i j (fun l _ => h l) (fun l _ => h l) e).1
    have h2 := card_le_card_of_injOn (s := range (#N + 1)) (t := N) (fun i => f^[i] x)
      (fun i _ => mem_coe.2 (inv x hx i fun l _ => h l).1) h1
    rw [card_range] at h2
    omega
  obtain ⟨len, hlen⟩ : ∃ len : V → ℕ, ∀ x ∈ A₀, f^[len x] x ∈ B ∧ ∀ l < len x, f^[l] x ∉ B := by
    refine ⟨fun x => if h : ∃ i, f^[i] x ∈ B then Nat.find h else 0, fun x hx => ?_⟩
    simp only [dite_eq_left (reach x hx)]
    exact ⟨Nat.find_spec (reach x hx), fun l hl => Nat.find_min _ hl⟩
  obtain ⟨A', hA', hk⟩ := exists_subset_card_eq hA₀
  refine ⟨A', hA'.trans (filter_subset _ _), hk, f, len, fun x hx => ?_⟩
  have hx₀ := hA' hx
  have hl : ∀ {y}, y ∈ A' → ∀ {l}, l < len y → f^[l] y ∉ B := fun hy _ hl => (hlen _ (hA' hy)).2 _ hl
  refine ⟨fun i hi => ?_, ?_, fun y hy i hi j hj h => ?_⟩
  · have hC : ∀ j < i + 1, f^[j] x ∉ B := fun j hj => hl hx (by omega)
    have hN := (inv x hx₀ i fun j hj => hC j (by omega)).1
    have h1 := hGf x hx₀ i hC
    have h2 := hG _ (mem_sdiff.2 ⟨hN, hC i (by omega)⟩)
    rw [h1] at h2
    obtain ⟨_, h3, h4⟩ := mem_filter.1 (inl_mem_disjSum.1 h2)
    refine h4.resolve_right fun e => ?_
    -- the successor is not the point itself
    rcases i with _ | i
    · exact h3 (e ▸ (mem_filter.1 hx₀).1)
    · have h5 := hGf x hx₀ i fun j hj => hC j (by omega)
      rw [e, ← h5] at h1
      have h6 := inv x hx₀ i fun j hj => hC j (by omega)
      have h7 := hGi _ (mem_sdiff.2 ⟨hN, hC _ (by omega)⟩) _ (mem_sdiff.2 ⟨h6.1, hC i (by omega)⟩) h1
      have := (inj x hx₀ x hx₀ (i + 1) i (fun j hj => hC j (by omega)) (fun j hj => hC j (by omega)) h7).1
      omega
  · exact (hlen x hx₀).1
  · exact (inj x hx₀ y (hA' hy) i j (fun l h => hl hx (by omega)) (fun l h => hl hy (by omega)) h).2

end Menger

section Slopes

variable {P : Type*}

/-- The gap in which a sequence enters its point at position `s`. -/
def ent (r : P → P → ℕ) (d : ℕ → P) : ℕ → ℕ
  | 0 => 0
  | s + 1 => r (d s) (d (s + 1)) + 1

theorem ent_congr {r : P → P → ℕ} {d d' : ℕ → P} {s : ℕ} (h : ∀ l ≤ s, d l = d' l) : ent r d s = ent r d' s := by
  cases s with
  | zero => rfl
  | succ s => simp only [ent, h s (by omega), h (s + 1) le_rfl]

/-- The arcs of the network: one gap up at the same place, or along a segment to the next position. -/
def Arrow (r : P → P → ℕ) (U : ℕ → P → P → Prop) (M : ℕ) (a b : ℕ × P × ℕ) : Prop :=
  (b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ b.2.2 = a.2.2 + 1 ∧ a.2.2 < M) ∨
    (b.1 = a.1 + 1 ∧ U a.1 a.2.1 b.2.1 ∧ a.2.2 = r a.2.1 b.2.1 ∧ b.2.2 = r a.2.1 b.2.1 + 1)

/-- What a path of the network has passed when it stands at `(t, v, g)`: a sequence `d 0, ..., d t = v`, all gaps between
its slopes, and the gaps at `v` up to `g`. -/
theorem read_path {r : P → P → ℕ} {U : ℕ → P → P → Prop} {M : ℕ} {q : ℕ → ℕ × P × ℕ} (h0 : (q 0).1 = 0)
    (h0' : (q 0).2.2 = 0) {n : ℕ} (hq : ∀ i < n, Arrow r U M (q i) (q (i + 1))) :
    ∀ i ≤ n, ∃ d : ℕ → P, d (q i).1 = (q i).2.1 ∧
      (∀ s < (q i).1, U s (d s) (d (s + 1)) ∧ ent r d s ≤ r (d s) (d (s + 1)) ∧
        ∀ h, ent r d s ≤ h → h ≤ r (d s) (d (s + 1)) → ∃ j ≤ i, q j = (s, d s, h)) ∧
      ent r d (q i).1 ≤ (q i).2.2 ∧
      ∀ h, ent r d (q i).1 ≤ h → h ≤ (q i).2.2 → ∃ j ≤ i, q j = ((q i).1, d (q i).1, h) := by
  classical
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun _ => (q 0).2.1, rfl, fun s hs => by omega, by rw [h0]; exact Nat.zero_le _, fun h _ h2 => ⟨0, le_rfl, ?_⟩⟩
    exact Prod.ext rfl (Prod.ext rfl (by simp only; omega))
  | succ i ih =>
    intro hi
    obtain ⟨d, d1, d2, d3, d4⟩ := ih (by omega)
    rcases hq i (by omega) with ⟨e1, e2, e3, _⟩ | ⟨e1, e2, e3, e4⟩
    · refine ⟨d, by rw [e1, e2, d1], ?_, by rw [e1, e3]; omega, fun h h1 h2 => ?_⟩
      · intro s hs
        obtain ⟨a1, a2, a3⟩ := d2 s (by omega)
        refine ⟨a1, a2, fun h h1 h2 => ?_⟩
        obtain ⟨j, hj, e⟩ := a3 h h1 h2
        exact ⟨j, by omega, e⟩
      · rw [e1] at h1 ⊢
        rcases Nat.lt_or_ge (q i).2.2 h with h3 | h3
        · refine ⟨i + 1, le_rfl, Prod.ext e1 (Prod.ext (by rw [e2, d1]) (by simp only; omega))⟩
        · obtain ⟨j, hj, e⟩ := d4 h h1 h3
          exact ⟨j, by omega, e⟩
    · set t := (q i).1 with ht
      let d' : ℕ → P := Function.update d (t + 1) (q (i + 1)).2.1
      have h1 : ∀ l ≤ t, d' l = d l := fun l hl => Function.update_of_ne (by omega) _ _
      have h2 : d' (t + 1) = (q (i + 1)).2.1 := Function.update_self _ _ _
      have h3 : ∀ s ≤ t, ent r d' s = ent r d s := fun s hs => ent_congr fun l hl => h1 l (by omega)
      have h4 : r (d' t) (d' (t + 1)) = (q i).2.2 := by rw [h1 t le_rfl, h2, d1, e3]
      refine ⟨d', by rw [e1, h2], ?_, ?_, ?_⟩
      · intro s hs
        rw [e1] at hs
        rcases Nat.lt_or_ge s t with hst | hst
        · obtain ⟨a1, a2, a3⟩ := d2 s hst
          rw [h3 s hst.le, h1 s hst.le, h1 (s + 1) hst]
          refine ⟨a1, a2, fun h g1 g2 => ?_⟩
          obtain ⟨j, hj, e⟩ := a3 h g1 g2
          exact ⟨j, by omega, e⟩
        · obtain rfl : s = t := by omega
          rw [h4, h3 _ le_rfl]
          refine ⟨by rw [h1 _ le_rfl, h2, d1]; exact e2, d3, fun h g1 g2 => ?_⟩
          obtain ⟨j, hj, e⟩ := d4 h g1 g2
          exact ⟨j, by omega, by rw [e, h1 _ le_rfl]⟩
      · rw [e1, e4, ent, h4, e3]
      · intro h g1 g2
        rw [e1, ent, h4, e3] at g1
        refine ⟨i + 1, le_rfl, Prod.ext rfl (Prod.ext (by rw [e1, h2]) (by simp only; omega))⟩

/-- **The paths.** `F` is a set of sequences of points with positions `0, ..., L`, along which the numbers `r` of the
segments increase. If every set of points that meets all members of `F` has at least `k` points, there are `k`
sequences `d i` with increasing numbers, all whose segments occur at the same position in members of `F`, with different
first points and different last points. If two of them have the same point at an inner position, then the number of the
outgoing segment of one is at most the number of the incoming segment of the other. -/
theorem exists_paths [Fintype P] [DecidableEq P] (r : P → P → ℕ) {L : ℕ} (hL : L ≠ 0) (F : Set (ℕ → P))
    (hF : ∀ e ∈ F, ∀ s, s + 2 ≤ L → r (e s) (e (s + 1)) < r (e (s + 1)) (e (s + 2))) {k : ℕ}
    (hk : ∀ T : Finset P, (∀ e ∈ F, ∃ s ≤ L, e s ∈ T) → k ≤ #T) :
    ∃ d : Fin k → ℕ → P,
      (∀ i, ∀ s < L, ∃ e ∈ F, e s = d i s ∧ e (s + 1) = d i (s + 1)) ∧
      (∀ i, ∀ s, s + 2 ≤ L → r (d i s) (d i (s + 1)) < r (d i (s + 1)) (d i (s + 2))) ∧
      ∀ i j, i ≠ j → d i 0 ≠ d j 0 ∧ d i L ≠ d j L ∧ ∀ s, s + 2 ≤ L → d i (s + 1) = d j (s + 1) →
        r (d i (s + 1)) (d i (s + 2)) ≤ r (d j s) (d j (s + 1)) ∨
        r (d j (s + 1)) (d j (s + 2)) ≤ r (d i s) (d i (s + 1)) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ v w, r v w < M :=
    ⟨(univ.sup fun q : P × P => r q.1 q.2) + 1, fun v w =>
      Nat.lt_succ_of_le (le_sup (f := fun q : P × P => r q.1 q.2) (mem_univ (v, w)))⟩
  let U : ℕ → P → P → Prop := fun s v w => s < L ∧ ∃ e ∈ F, e s = v ∧ e (s + 1) = w
  let N : Finset (ℕ × P × ℕ) := range (L + 1) ×ˢ (univ ×ˢ range (M + 1))
  let A : Finset (ℕ × P × ℕ) := {0} ×ˢ (univ ×ˢ {0})
  let B : Finset (ℕ × P × ℕ) := {L} ×ˢ (univ ×ˢ {M})
  have hN : ∀ a : ℕ × P × ℕ, a ∈ N ↔ a.1 ≤ L ∧ a.2.2 ≤ M := fun a => by
    simp only [N, mem_product, mem_range, mem_univ, true_and]; omega
  have hA : ∀ a : ℕ × P × ℕ, a ∈ A ↔ a.1 = 0 ∧ a.2.2 = 0 := fun a => by
    simp only [A, mem_product, mem_singleton, mem_univ, true_and]
  have hB : ∀ a : ℕ × P × ℕ, a ∈ B ↔ a.1 = L ∧ a.2.2 = M := fun a => by
    simp only [B, mem_product, mem_singleton, mem_univ, true_and]
  obtain ⟨A', hA', hcard, f, len, hf⟩ := menger (Arrow r U M) (N := N) (A := A) (B := B) (k := k)
    (fun a ha => (hN a).2 (by have := (hA a).1 ha; omega))
    (disjoint_left.2 fun a h1 h2 => hL (by have := (hA a).1 h1; have := (hB a).1 h2; omega))
    (by
      intro X hXN hXB
      set S := (A \ X) ∪ N.filter fun w => w ∉ X ∧ ∃ v ∈ X, Arrow r U M v w with hS
      refine (hk (S.image fun a => a.2.1) fun e he => ?_).trans card_image_le
      by_contra! hno
      have out : ∀ s ≤ L, ∀ g, (s, e s, g) ∉ S := fun s hs g h => hno s hs (mem_image.2 ⟨_, h, rfl⟩)
      have step : ∀ a ∈ X, ∀ s ≤ L, ∀ g ≤ M, Arrow r U M a (s, e s, g) → (s, e s, g) ∈ X := by
        intro a ha s hs g hg har
        by_contra hX
        exact out s hs g (mem_union_right _ (mem_filter.2 ⟨(hN _).2 ⟨hs, hg⟩, hX, a, ha, har⟩))
      have up : ∀ s ≤ L, ∀ g m, (s, e s, g) ∈ X → g + m ≤ M → (s, e s, g + m) ∈ X := by
        intro s hs g m hg
        induction m with
        | zero => exact fun _ => hg
        | succ m ih =>
          intro hm
          exact step _ (ih (by omega)) s hs _ hm (Or.inl ⟨rfl, rfl, by simp only; omega, by simp only; omega⟩)
      have all : ∀ s ≤ L, (s, e s, ent r e s) ∈ X := by
        intro s
        induction s with
        | zero =>
          intro _
          by_contra hX
          exact out 0 (Nat.zero_le _) 0 (mem_union_left _ (mem_sdiff.2 ⟨(hA _).2 ⟨rfl, rfl⟩, hX⟩))
        | succ s ih =>
          intro hs
          have h1 : ent r e s ≤ r (e s) (e (s + 1)) := by
            cases s with
            | zero => exact Nat.zero_le _
            | succ s => exact hF e he s (by omega)
          have h2 := hM (e s) (e (s + 1))
          have h3 := up s (by omega) _ (r (e s) (e (s + 1)) - ent r e s) (ih (by omega)) (by omega)
          rw [Nat.add_sub_cancel' h1] at h3
          exact step _ h3 (s + 1) hs _ (by rw [ent]; omega)
            (Or.inr ⟨rfl, ⟨by simp only; omega, e, he, rfl, rfl⟩, rfl, rfl⟩)
      have h1 := all L le_rfl
      have h2 : ent r e L ≤ M := ((hN _).1 (hXN h1)).2
      have h3 := up L le_rfl _ (M - ent r e L) h1 (by omega)
      rw [Nat.add_sub_cancel' h2] at h3
      exact disjoint_left.1 hXB h3 ((hB _).2 ⟨rfl, rfl⟩))
  -- the sequences of the paths
  have hread : ∀ x ∈ A', ∃ d : ℕ → P,
      (∀ s < L, U s (d s) (d (s + 1)) ∧ ent r d s ≤ r (d s) (d (s + 1)) ∧
        ∀ h, ent r d s ≤ h → h ≤ r (d s) (d (s + 1)) → ∃ j ≤ len x, f^[j] x = (s, d s, h)) ∧
      ∃ j ≤ len x, f^[j] x = (L, d L, M) := by
    intro x hx
    obtain ⟨h1, h2, _⟩ := hf x hx
    have h3 := (hA x).1 (hA' hx)
    obtain ⟨d, d1, d2, d3, d4⟩ := read_path (q := fun i => f^[i] x) h3.1 h3.2 h1 (len x) le_rfl
    obtain ⟨e1, e2⟩ := (hB _).1 h2
    simp only [e1, e2] at d1 d2 d3 d4
    exact ⟨d, d2, d4 M d3 le_rfl⟩
  let ε := A'.equivFin.trans (finCongr hcard)
  let x : Fin k → ℕ × P × ℕ := fun i => (ε.symm i).1
  have hx : ∀ i, x i ∈ A' := fun i => (ε.symm i).2
  have hxi : ∀ {i j}, x i = x j → i = j := fun h => ε.symm.injective (Subtype.ext h)
  choose D hD1 hD2 using fun i => hread (x i) (hx i)
  refine ⟨D, fun i s hs => (hD1 i s hs).1.2, fun i s hs => ?_, fun i j hij => ⟨?_, ?_, ?_⟩⟩
  · exact (hD1 i (s + 1) (by omega)).2.1
  · intro e
    obtain ⟨_, a2, a3⟩ := hD1 i 0 (by omega)
    obtain ⟨_, b2, b3⟩ := hD1 j 0 (by omega)
    obtain ⟨m, hm, em⟩ := a3 0 le_rfl (Nat.zero_le _)
    obtain ⟨m', hm', em'⟩ := b3 0 le_rfl (Nat.zero_le _)
    exact hij (hxi ((hf _ (hx i)).2.2 _ (hx j) m hm m' hm' (by rw [em, em', e])))
  · intro e
    obtain ⟨m, hm, em⟩ := hD2 i
    obtain ⟨m', hm', em'⟩ := hD2 j
    exact hij (hxi ((hf _ (hx i)).2.2 _ (hx j) m hm m' hm' (by rw [em, em', e])))
  · intro s hs e
    obtain ⟨_, a2, a3⟩ := hD1 i (s + 1) (by omega)
    obtain ⟨_, b2, b3⟩ := hD1 j (s + 1) (by omega)
    by_contra! hno
    rw [show s + 2 = s + 1 + 1 from rfl] at hno
    rw [ent] at a2 a3 b2 b3
    -- a common gap
    obtain ⟨m, hm, em⟩ := a3 (max (r (D i s) (D i (s + 1))) (r (D j s) (D j (s + 1))) + 1)
      (by omega) (by omega)
    obtain ⟨m', hm', em'⟩ := b3 (max (r (D i s) (D i (s + 1))) (r (D j s) (D j (s + 1))) + 1)
      (by omega) (by omega)
    exact hij (hxi ((hf _ (hx i)).2.2 _ (hx j) m hm m' hm' (by rw [em, em', e])))

end Slopes

end Heptagon.Cover22
