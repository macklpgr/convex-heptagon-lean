/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Iso

/-!
# Two isolated cups

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); section 6 of check/proof.md, check/details/ends.md, check/details/isolated.md with d = 2.

`no_two`: with an isolated cup at each end there are no `n + 2` paths with `n ≥ 4` labels, both extreme labels repeated. "The assertions concern
selections, so one can induct by dropping a path."
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)} {H Y : P}
  {A C : Fin 6 → P}

variable (cup Q) in
/-- The points of the case d = 2, without a selection. -/
structure Two (F : Finset (Finset P)) (H : P) (A : Fin 6 → P) (Y : P) (C : Fin 6 → P) : Prop where
  iso : Iso cup Q F H A
  cupC : SixIn cup F C
  startC : C 0 = Y
  lt : H < Y
  cornerY : ∀ d ∈ pts F, ∀ e ∈ pts F, d < Y → Y < e → ¬ cup d Y e
  chord : ∀ d ∈ pts F, H < d → d < Y → cup H d Y
  restC : ∀ D ∈ F, (∀ d ∈ D, ∃ i, C i = d) ∨ ∀ d ∈ D, d < Y

theorem Two.dual (T : Two cup Q F H A Y C) : Two (P := Pᵒᵈ) (rev cup) Q F Y (fun i => C i.rev) H fun i => A i.rev where
  iso :=
    { six := SixCups.dual T.iso.six
      stuck := Stuck.dual T.iso.stuck
      cupA := T.cupC.dual
      endA := T.startC
      corner := fun d hd e he h1 h2 => T.cornerY e ((mem_pts_dual (P := P)).1 he) d ((mem_pts_dual (P := P)).1 hd) h2 h1
      rest := fun D hD => (T.restC D hD).imp (fun h d hd => by
        obtain ⟨i, hi⟩ := h d hd
        exact ⟨i.rev, by rw [Fin.rev_rev]; exact hi⟩) id }
  cupC := T.iso.cupA.dual
  startC := T.iso.endA
  lt := T.lt
  cornerY := fun d hd e he h1 h2 => T.iso.corner e ((mem_pts_dual (P := P)).1 he) d ((mem_pts_dual (P := P)).1 hd) h2 h1
  chord := fun d hd h1 h2 => T.chord d ((mem_pts_dual (P := P)).1 hd) h2 h1
  restC := fun D hD => (T.iso.rest D hD).imp (fun h d hd => by
    obtain ⟨i, hi⟩ := h d hd
    exact ⟨i.rev, by rw [Fin.rev_rev]; exact hi⟩) id

/-- Every path is `C` or lies before `Y`. -/
theorem Two.cases_C (B : Ban cup Q) (T : Two cup Q F H A Y C) {r : Fin 6 → P} (h : SixIn cup F r) : r = C ∨ ∀ i, r i < Y := by
  rcases T.dual.iso.iso0.cases B.dual h.dual with h1 | h1
  · refine Or.inl (funext fun i => ?_)
    have h2 := congrFun h1 i.rev
    simp only [Fin.rev_rev] at h2
    exact h2
  · refine Or.inr fun i => ?_
    have h2 := h1 i.rev
    simp only [Fin.rev_rev] at h2
    exact h2

theorem Two.start_le (B : Ban cup Q) (T : Two cup Q F H A Y C) {r : Fin 6 → P} (h : SixIn cup F r) : r 0 ≤ C 0 := by
  rcases T.cases_C B h with rfl | h1
  · exact le_rfl
  · rw [T.startC]
    exact (h1 0).le

/-- A row with d = 2, with the number of paths as a variable. -/
theorem two_row {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
    {F : Finset (Finset P)} {H Y : P} {A C : Fin 6 → P} {k : ℕ} {r : Fin k → Fin 6 → P} {a b : ℕ} (h : NoTwo a b) (Am : Ambient cup Q)
    (T : Two cup Q F H A Y C) (hk : k = a + b + 2) (sel : Sel cup Q F r) (hA : ∃ j, r j = A) (hC : ∃ j, r j = C)
    (q : Quota cup Q r (A 0) (C 5) a b)
    (pred : 6 ≤ a + b → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r (C 5) j → SharedS cup Q r j ∧ SharedE cup Q r j)
    (pred7 : a + b = 5 → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r (C 5) j → (SharedS cup Q r j ↔ SharedE cup Q r j))
    (tie : a = b → TagLe (lab cup Q (A 0)) (labR cup Q (C 5))) : False := by
  obtain ⟨i, hi⟩ := hA
  obtain ⟨c, hc⟩ := hC
  have f1 := place_first sel (a := i) fun j => by rw [hi]; exact T.iso.iso0.first_le ((sel.six j).live 0)
  have f2 := place_last sel (a := c) fun j => by
    rw [hc]
    exact T.start_le Am.ban (sel.six j)
  subst hk
  exact h P cup Q Am ⟨F, H, A, T.iso, Y, C, T.cupC, T.startC, T.lt, T.cornerY, T.chord, T.restC, r, sel,
    fun j hj => (f1 j hj).trans hi, fun j hj => (f2 j (by omega)).trans hc, q, pred, pred7, tie⟩

theorem two_mem : ∀ a ∈ List.range 6, ∀ b ∈ List.range 6, 1 ≤ a → a ≤ b → 4 ≤ a + b →
    (a, b) ∈ twoRows.map Prod.snd ∨ (a, b) ∈ endsRows.map Prod.snd := by decide +kernel

/-- **Two isolated cups.** -/
theorem no_two {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
    {F : Finset (Finset P)} {H Y : P} {A C : Fin 6 → P} (rows : Rows) (Am : Ambient cup Q) (T : Two cup Q F H A Y C) (n : ℕ) : 4 ≤ n →
    ∀ (k : ℕ) (r : Fin k → Fin 6 → P), Sel cup Q F r → (∃ j, r j = A) → (∃ j, r j = C) → Reps cup Q r (A 0) (C 5) →
      #(sLabs cup Q r) + #(eLabs cup Q r) = n → n + 2 ≤ k → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn4 k r₀ sel₀ hA₀ hC₀ q₀ hn hk
    have B := Am.ban
    obtain ⟨iA₀, hA₀⟩ := hA₀
    obtain ⟨iC₀, hC₀⟩ := hC₀
    obtain ⟨r, sel, q, e1, e2, al, -⟩ := q₀.trim sel₀ iA₀ (m := n + 2) (by omega) hk
    rw [← e1, ← e2] at hn
    have hA : ∃ j, r j = A := by
      have := keep_start sel₀ al (a := iA₀) (by rw [hA₀]; exact q.start)
      rwa [hA₀] at this
    have hC : ∃ j, r j = C := by
      have := keep_end sel₀ al (a := iC₀) (by rw [hC₀]; exact q.last)
      rwa [hC₀] at this
    -- a droppable path that loses a label leads to a smaller selection with at least four labels
    have small : ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r (C 5) j →
        4 ≤ #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) →
        n ≤ #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) := by
      intro j hS hE h4
      by_contra hlt
      obtain ⟨i, hi, _⟩ := id hS.2
      obtain ⟨r', s', q', f1, f2, f3, -⟩ := q.drop sel (b := i) hi hS hE (m := n + 1) (by omega) (by omega)
      obtain ⟨iA, hA⟩ := hA
      obtain ⟨iC, hC⟩ := hC
      have g1 := keep_start sel f3 (a := iA) (by rw [hA]; exact q'.start)
      have g2 := keep_end sel f3 (a := iC) (by rw [hC]; exact q'.last)
      rw [hA] at g1
      rw [hC] at g2
      exact ih _ (by omega) (by omega) (n + 1) r' s' g1 g2 q' rfl (by omega)
    have pred : 6 ≤ n → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r (C 5) j → SharedS cup Q r j ∧ SharedE cup Q r j := by
      intro h6 j hS hE
      have h1 := small j hS hE
      rcases erase_S (cup := cup) (Q := Q) r j with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases erase_E (cup := cup) (Q := Q) r j with ⟨a3, a4⟩ | ⟨a3, a4⟩
      · exact ⟨a1, a3⟩
      all_goals omega
    have pred7 : n = 5 → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r (C 5) j → (SharedS cup Q r j ↔ SharedE cup Q r j) := by
      intro h6 j hS hE
      have h1 := small j hS hE
      rcases erase_S (cup := cup) (Q := Q) r j with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases erase_E (cup := cup) (Q := Q) r j with ⟨a3, a4⟩ | ⟨a3, a4⟩
      · exact iff_of_true a1 a3
      · omega
      · omega
      · exact iff_of_false a1 a3
    have a5 := T.iso.iso0.sLabs_le B (posS_of_stuck B T.iso.six T.iso.stuck) sel.six q.repS
    obtain ⟨ρ, hρ⟩ := sel.dual
    have b5 := T.dual.iso.iso0.sLabs_le B.dual (posS_of_stuck B.dual T.dual.iso.six T.dual.iso.stuck) hρ.six q.dual.repS
    rw [sLabs_dual] at b5
    obtain ⟨a1, b1⟩ : 1 ≤ #(sLabs cup Q r) ∧ 1 ≤ #(eLabs cup Q r) := by
      obtain ⟨j, _⟩ := q.start
      exact ⟨card_pos.2 ⟨_, mem_sLabs.2 ⟨j, rfl⟩⟩, card_pos.2 ⟨_, mem_eLabs.2 ⟨j, rfl⟩⟩⟩
    have row : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ 5 → 4 ≤ a + b → NoTwo a b := fun {a b} h1 h2 h3 h4 => by
      rcases two_mem a (List.mem_range.2 (by omega)) b (List.mem_range.2 (by omega)) h1 h2 h4 with h | h <;> obtain ⟨R, hR, he⟩ := List.mem_map.1 h
      · have := rows.two R hR
        rwa [he] at this
      · have := rows.ends R hR
        rwa [he] at this
    have go : #(sLabs cup Q r) ≤ #(eLabs cup Q r) → (#(sLabs cup Q r) = #(eLabs cup Q r) → TagLe (lab cup Q (A 0)) (labR cup Q (C 5))) → False :=
      fun h1 h2 => two_row (row a1 h1 b5 (by omega)) Am T (by omega) sel hA hC q (fun h => pred (by omega)) (fun h => pred7 (by omega)) h2
    have back : #(eLabs cup Q r) ≤ #(sLabs cup Q r) → (#(eLabs cup Q r) = #(sLabs cup Q r) → TagLe (labR cup Q (C 5)) (lab cup Q (A 0))) → False := by
      intro h1 h2
      have hA' : ∃ j, (fun i : Fin 6 => r (ρ j) i.rev) = fun i => A i.rev := by
        obtain ⟨j, hj⟩ := hA
        exact ⟨ρ.symm j, by rw [ρ.apply_symm_apply, hj]⟩
      have hC' : ∃ j, (fun i : Fin 6 => r (ρ j) i.rev) = fun i => C i.rev := by
        obtain ⟨j, hj⟩ := hC
        exact ⟨ρ.symm j, by rw [ρ.apply_symm_apply, hj]⟩
      refine two_row (P := Pᵒᵈ) (row b1 h1 a5 (by omega)) Am.dual T.dual (k := n + 2) (by omega) hρ hC' hA' q.dual (fun h j h3 h4 => ?_)
        (fun h j h3 h4 => ?_) h2
      · have h5 := pred (by omega) (ρ j) (keepE_dual h4) (keepS_dual h3)
        exact ⟨sharedS_dual.2 h5.2, sharedE_dual.2 h5.1⟩
      · have h5 := pred7 (by omega) (ρ j) (keepE_dual h4) (keepS_dual h3)
        exact sharedS_dual.trans (h5.symm.trans sharedE_dual.symm)
    rcases lt_trichotomy #(sLabs cup Q r) #(eLabs cup Q r) with h | h | h
    · exact go h.le fun e => absurd e h.ne
    · rcases tagLe_total (lab cup Q (A 0)) (labR cup Q (C 5)) with h1 | h1
      · exact go h.le fun _ => h1
      · exact back h.ge fun _ => h1
    · exact back h.le fun e => absurd e h.ne

end Heptagon.Cover21
