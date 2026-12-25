/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Sel

/-!
# Sorting the eligible pairs

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/proof.md, end of sections 3 and 7.

`Elig.turn_out`: all turns out of an eligible first pair are positive. `Ang.sort_first`: the eligible first pairs of an angular system can be
sorted by exchanging starts. `Ang.exists_sel`: the same at both ends and the numbering by starts; the result is a `Sel`, its starts, its
middle parts and its ends are permutations of the old ones. High pairs are eligible, so this is also the sorting of section 3.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {Q : Finset P} {F : Finset (Finset P)} [∀ a b c, Decidable (cup a b c)]

/-- "Every first edge s,b then has W(s,b)=1, either by the high-pair argument or because [u,s,b] is negative." -/
theorem Elig.rkE_le (B : Ban cup Q) {s b : P} (h : Elig cup Q s) (h5 : 5 ≤ rkO cup Q s b) : rkE cup Q s b ≤ 1 := by
  obtain ⟨hs, hb, hsb⟩ := rkO_mem (cup := cup) (Q := Q) (x := s) (y := b) (by omega)
  rcases h with h | ⟨u, hu, hus, h2⟩
  · have h3 := Side.high_edge B h h5
    have := B.caps s b
    omega
  · have := rkE_step B.rule hu hs hb hus hsb (st_neg B h5 hu hus)
    omega

theorem turn_of_rkE (hr : FourPointRule cup) {s b t : P} (h : rkE cup Q s b ≤ 1) (hs : s ∈ Q) (hb : b ∈ Q) (ht : t ∈ Q) (hsb : s < b)
    (hbt : b < t) : cup s b t := by
  by_contra hc
  have h1 := rkE_step hr hs hb ht hsb hbt hc
  have h2 := one_le_rkE (cup := cup) hb ht hbt
  omega

/-- "An eligible first pair makes every outgoing turn positive." -/
theorem Elig.turn_out (B : Ban cup Q) {s b t : P} (h : Elig cup Q s) (h5 : 5 ≤ rkO cup Q s b) (ht : t ∈ Q) (hbt : b < t) : cup s b t := by
  obtain ⟨hs, hb, hsb⟩ := rkO_mem (cup := cup) (Q := Q) (x := s) (y := b) (by omega)
  exact turn_of_rkE B.rule (h.rkE_le B h5) hs hb ht hsb hbt

/-- "In particular b cannot be a six-cup start." -/
theorem Elig.not_start (B : Ban cup Q) {s b c : P} (h : Elig cup Q s) (h5 : 5 ≤ rkO cup Q s b) : rkO cup Q b c ≤ 4 := by
  by_contra h6
  obtain ⟨hs, hb, hsb⟩ := rkO_mem (cup := cup) (Q := Q) (x := s) (y := b) (by omega)
  obtain ⟨_, hc, hbc⟩ := rkO_mem (cup := cup) (Q := Q) (x := b) (y := c) (by omega)
  exact st_neg B (x := b) (b := c) (by omega) hs hsb (h.turn_out B h5 hc hbc)

variable [Fintype P] {k : ℕ} {r : Fin k → Fin 6 → P}

/-- **Sorting the eligible first pairs** by exchanging starts. -/
theorem Ang.sort_first (A : Ambient cup Q) (hF : SixCups cup Q F) (h : Ang cup F r) :
    ∃ σ : Equiv.Perm (Fin k), Ang cup F (fun i => Function.update (r i) 0 (r (σ i) 0)) ∧
      ∀ i j, Elig cup Q (r (σ i) 0) → Elig cup Q (r (σ j) 0) → r (σ i) 0 < r (σ j) 0 → r i 1 < r j 1 := by
  classical
  have B := A.ban
  have hr := B.rule
  have hFQ : pts F ⊆ Q := Side.pts_sub hF
  have six := h.six
  have mem : ∀ i t, r i t ∈ Q := fun i t => hFQ ((six i).live t)
  have lt : ∀ i {s t : Fin 6}, s < t → r i s < r i t := fun i _ _ h => (six i).mono h
  let V : Fin k → P → Prop := fun i x =>
    x ∈ starts F ∧ x < r i 1 ∧ cup x (r i 1) (r i 2) ∧ (Elig cup Q x ∧ Elig cup Q (r i 0) ∨ x = r i 0)
  have rank5 : ∀ i x, V i x → 5 ≤ rkO cup Q x (r i 1) := by
    rintro i x ⟨x1, x2, x3, -⟩
    have h1 := rkO_step hr (hFQ (Side.starts_pts x1)) (mem i 1) (mem i 2) x2 (lt i (by decide)) x3
    have h2 := (Side.rkO_six hr (six i) hFQ).1
    omega
  have V0 : ∀ i, V i (r i 0) := fun i =>
    ⟨(six i).start, lt i (by decide), (six i).isCup 0 1 2 (by decide) (by decide), Or.inr rfl⟩
  have el0 : ∀ i x, Elig cup Q x → V i x → Elig cup Q (r i 0) := by
    rintro i x hx ⟨-, -, -, h | h⟩
    · exact h.2
    · exact h ▸ hx
  have secNe : ∀ i j, i ≠ j → Elig cup Q (r i 0) → Elig cup Q (r j 0) → r i 1 ≠ r j 1 := by
    intro i j hij h1 h2 e
    rcases h.cross i j hij 0 1 2 rfl rfl e with n | n
    · exact n (h1.turn_out B (rank5 i _ (V0 i)) (mem j 2) (by rw [e]; exact lt j (by decide)))
    · exact n (h2.turn_out B (rank5 j _ (V0 j)) (mem i 2) (by rw [← e]; exact lt i (by decide)))
  obtain ⟨σ, hσ, hσs⟩ := uncross (fun i => r i 1) (fun i => r i 0) (Elig cup Q) V V0
    (by
      -- "At an inversion s<t<v<b of eligible pairs s,b and t,v": here y < x < r i 1 < r j 1
      intro i j x y hx hy vx vy hb hyx
      have x5 := rank5 i x vx
      have y5 := rank5 j y vy
      have xi := el0 i x hx vx
      have yj := el0 j y hy vy
      obtain ⟨x1, x2, x3, -⟩ := vx
      obtain ⟨y1, y2, y3, -⟩ := vy
      have hxQ := hFQ (Side.starts_pts x1)
      have hyQ := hFQ (Side.starts_pts y1)
      have ybi := hyx.trans x2
      have xbj := x2.trans hb
      have jc : r j 1 < r j 2 := lt j (by decide)
      -- "Also [s,v,b] must be positive or v can replace s, impossible."
      have s1 : cup y (r i 1) (r j 1) := by
        by_contra n
        have c1 : cup (r i 1) (r j 1) (r j 2) := by
          by_contra n'
          exact (hr _ _ _ _ ybi hb jc).2.2.2.2.2.1 ⟨n, y3, n'⟩
        have o1 := rkO_step hr (mem i 1) (mem j 1) (mem j 2) hb jc c1
        have o2 := (Side.rkO_six hr (six j) hFQ).1
        have := hx.not_start B x5 (c := r j 1)
        omega
      -- "[s,t,b] must be negative"
      have s3 : ¬ cup y x (r j 1) := fun hc => by
        rcases hy with hy | ⟨u, hu, huy, h2⟩
        · have h1 := rk_mono' (neg_rule hr) hyQ hxQ hyx xbj (not_not_intro hc)
          have h2 := IsSt.rk_le B (i := y) (j := x) ⟨_, x5⟩
          have h3 := Side.high_edge B hy y5
          omega
        · have h3 : ¬ cup u y x := fun hc' => (hr _ _ _ _ huy hyx xbj).2.2.1 ⟨hc', st_neg B y5 hu huy, hc⟩
          have h4 := rkE_step hr hu hyQ hxQ huy hyx h3
          have h5 := rkE_step hr hyQ hxQ (mem i 1) hyx x2 (st_neg B x5 hyQ hyx)
          have h6 := one_le_rkE (cup := cup) hxQ (mem i 1) x2
          omega
      -- "so W(s,v)=1 and s accepts the suffix at v"
      have s4 : rkE cup Q y (r i 1) ≤ 1 := by
        rcases hy with hy | ⟨u, hu, huy, h2⟩
        · have h1 := rk_mono' (neg_rule hr) hyQ (mem i 1) ybi hb (not_not_intro s1)
          have h3 := Side.high_edge B hy y5
          have := B.caps y (r i 1)
          omega
        · have h3 : ¬ cup u y (r i 1) := fun hc' => (hr _ _ _ _ huy ybi hb).2.2.1 ⟨hc', st_neg B y5 hu huy, s1⟩
          have h4 := rkE_step hr hu hyQ (mem i 1) huy ybi h3
          omega
      refine ⟨⟨y1, ybi, turn_of_rkE hr s4 hyQ (mem i 1) (mem i 2) ybi (lt i (by decide)), Or.inl ⟨hy, xi⟩⟩, ⟨x1, xbj, ?_, Or.inl ⟨hx, yj⟩⟩⟩
      by_contra n
      exact (hr _ _ _ _ hyx xbj jc).2.2.2.2.2.1 ⟨s3, y3, n⟩)
    (fun i j x y hij hx hy vx vy => secNe i j hij (el0 i x hx vx) (el0 j y hy vy))
  refine ⟨σ, ?_, hσs⟩
  have q0 : ∀ i, Function.update (r i) 0 (r (σ i) 0) 0 = r (σ i) 0 := fun i => Function.update_self _ _ _
  have qt : ∀ i (t : Fin 6), t ≠ 0 → Function.update (r i) 0 (r (σ i) 0) t = r i t := fun i t ht => Function.update_of_ne ht _ _
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij a b c hab hbc => ?_⟩
  · obtain ⟨x1, x2, x3, -⟩ := hσ i
    obtain ⟨m1, m2⟩ := Side.all_cups hr (r := Function.update (r i) 0 (r (σ i) 0)) (by rw [q0, qt i 1 (by decide)]; exact x2)
      (by rw [qt i 1 (by decide), qt i 2 (by decide)]; exact lt i (by decide))
      (by rw [qt i 2 (by decide), qt i 3 (by decide)]; exact lt i (by decide))
      (by rw [qt i 3 (by decide), qt i 4 (by decide)]; exact lt i (by decide))
      (by rw [qt i 4 (by decide), qt i 5 (by decide)]; exact lt i (by decide))
      (by rw [q0, qt i 1 (by decide), qt i 2 (by decide)]; exact x3)
      (by rw [qt i 1 (by decide), qt i 2 (by decide), qt i 3 (by decide)]; exact (six i).isCup 1 2 3 (by decide) (by decide))
      (by rw [qt i 2 (by decide), qt i 3 (by decide), qt i 4 (by decide)]; exact (six i).isCup 2 3 4 (by decide) (by decide))
      (by rw [qt i 3 (by decide), qt i 4 (by decide), qt i 5 (by decide)]; exact (six i).isCup 3 4 5 (by decide) (by decide))
    refine ⟨m1, m2, fun t => ?_, by rw [q0]; exact x1, by rw [qt i 5 (by decide)]; exact (six i).last⟩
    by_cases ht : t = 0
    · rw [ht, q0]; exact Side.starts_pts x1
    · rw [qt i t ht]; exact (six i).live t
  · rw [q0, q0]
    exact h.start_ne _ _ (σ.injective.ne hij)
  · rw [qt i 5 (by decide), qt j 5 (by decide)]
    exact h.end_ne i j hij
  · have hb : b ≠ 0 := fun e => by rw [e] at hab; simp at hab
    have hc : c ≠ 0 := fun e => by rw [e] at hbc; simp at hbc
    unfold Cross
    rw [qt i b hb, qt j b hb, qt i c hc, qt j c hc]
    intro e
    by_cases ha : a = 0
    · subst ha
      obtain rfl : b = 1 := Fin.ext (by simpa using hab.symm)
      obtain rfl : c = 2 := Fin.ext (by simpa using hbc.symm)
      rw [q0, q0]
      -- "any negative cross turn at a shared second must belong to the other, unchanged incoming edge"
      have li : r j 1 < r i 2 := by rw [← e]; exact lt _ (by decide)
      have lj : r i 1 < r j 2 := by rw [e]; exact lt _ (by decide)
      have h0 := h.cross i j hij 0 1 2 rfl rfl e
      rcases (hσ i).2.2.2 with ⟨-, hi1⟩ | e1
      · have h0 := h0.resolve_left (not_not_intro (hi1.turn_out B (rank5 _ _ (V0 _)) (mem _ 2) lj))
        rcases (hσ j).2.2.2 with ⟨-, hj1⟩ | e2
        · exact absurd e (secNe _ _ hij hi1 hj1)
        · rw [e2]; exact Or.inr h0
      · rcases (hσ j).2.2.2 with ⟨-, hj1⟩ | e2
        · have h0 := h0.resolve_right (not_not_intro (hj1.turn_out B (rank5 _ _ (V0 _)) (mem _ 2) li))
          rw [e1]; exact Or.inl h0
        · rw [e1, e2]; exact h0
    · rw [qt i a ha, qt j a ha]
      exact h.cross i j hij a b c hab hbc e

/-- Sorting the eligible last pairs by exchanging ends. -/
theorem Ang.sort_last (A : Ambient cup Q) (hF : SixCups cup Q F) (h : Ang cup F r) :
    ∃ τ : Equiv.Perm (Fin k), Ang cup F (fun i => Function.update (r i) 5 (r (τ i) 5)) ∧
      ∀ i j, EligR cup Q (r (τ i) 5) → EligR cup Q (r (τ j) 5) → r (τ i) 5 < r (τ j) 5 → r i 4 < r j 4 := by
  obtain ⟨τ, h1, h2⟩ := Ang.sort_first (P := Pᵒᵈ) A.dual (SixCups.dual hF) h.dual
  refine ⟨τ, ?_, fun i j hi hj hij => h2 j i hj hi hij⟩
  have h3 : Ang cup F fun (j : Fin k) (i : Fin 6) =>
    Function.update (β := fun _ => P) (fun t : Fin 6 => r j t.rev) 0 (r (τ j) 5) i.rev := Ang.dual (P := Pᵒᵈ) h1
  convert h3 using 2 with j
  funext t
  by_cases ht : t = 5
  · subst ht
    rw [Function.update_self, show (5 : Fin 6).rev = 0 from rfl, Function.update_self]
  · have ht' : t.rev ≠ 0 := fun e => ht (by rw [← Fin.rev_rev t, e]; rfl)
    rw [Function.update_of_ne ht, Function.update_of_ne ht', Fin.rev_rev]

/-- **Sorting.** From an angular system to a selection: the starts are exchanged by `σ`, the ends by `τ`, and the paths are numbered by their
starts (`ρ`). "This preserves all endpoint labels as multisets." -/
theorem Ang.exists_sel (A : Ambient cup Q) (hF : SixCups cup Q F) (h : Ang cup F r) :
    ∃ r' : Fin k → Fin 6 → P, Sel cup Q F r' ∧ ∃ σ ρ τ : Equiv.Perm (Fin k), ∀ j, r' j 0 = r (σ j) 0 ∧ r' j 5 = r (τ j) 5 ∧
      ∀ t, t ≠ 0 → t ≠ 5 → r' j t = r (ρ j) t := by
  obtain ⟨σ, h1, s1⟩ := h.sort_first A hF
  obtain ⟨τ, h2, s2⟩ := h1.sort_last A hF
  obtain ⟨ρ, hρ⟩ := h2.exists_perm
  have e0 : ∀ i, Function.update (Function.update (r i) 0 (r (σ i) 0)) 5 (Function.update (r (τ i)) 0 (r (σ (τ i)) 0) 5) 0 = r (σ i) 0 :=
    fun i => by rw [Function.update_of_ne (by decide), Function.update_self]
  have e5 : ∀ i, Function.update (Function.update (r i) 0 (r (σ i) 0)) 5 (Function.update (r (τ i)) 0 (r (σ (τ i)) 0) 5) 5 = r (τ i) 5 :=
    fun i => by rw [Function.update_self, Function.update_of_ne (by decide)]
  have et : ∀ i (t : Fin 6), t ≠ 0 → t ≠ 5 →
      Function.update (Function.update (r i) 0 (r (σ i) 0)) 5 (Function.update (r (τ i)) 0 (r (σ (τ i)) 0) 5) t = r i t :=
    fun i t h0 h5 => by rw [Function.update_of_ne h5, Function.update_of_ne h0]
  refine ⟨_, ⟨h2.comp ρ.injective, hρ, fun i j => ?_, fun i j => ?_⟩, ρ.trans σ, ρ, ρ.trans τ, fun j => ⟨e0 _, e5 _, et _⟩⟩
  · rw [e0, e0, et _ 1 (by decide) (by decide), et _ 1 (by decide) (by decide)]
    exact s1 _ _
  · rw [e5, e5, et _ 4 (by decide) (by decide), et _ 4 (by decide) (by decide)]
    have h5 : ∀ i, Function.update (r i) 0 (r (σ i) 0) 5 = r i 5 := fun i => Function.update_of_ne (by decide) _ _
    have h4 : ∀ i, Function.update (r i) 0 (r (σ i) 0) 4 = r i 4 := fun i => Function.update_of_ne (by decide) _ _
    have := s2 (ρ i) (ρ j)
    rwa [h5, h5, h4, h4] at this

end Heptagon.Cover21
