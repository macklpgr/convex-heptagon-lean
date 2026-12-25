/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Minimal
public import Heptagon.Cover21.Drop

/-!
# Isolated cups

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); section 6 of check/proof.md.

* `Iso0`: `Iso` without the repetition of labels, so that it also applies to the family after the first isolated cup.
* `Iso0.unique`: "Each isolated cup is retained in full since its points occur nowhere else": a path that starts before the corner is the isolated cup.
* `place_first`, `place_second`, `place_last`: positions in the order of the starts.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} {Q : Finset P} {F : Finset (Finset P)} {H : P} {A : Fin 6 → P}

theorem mono_ext {r r' : Fin 6 → P} (h : StrictMono r) (h' : StrictMono r') (he : ∀ i, ∃ j, r' j = r i) : r = r' := by
  have h1 : univ.image r = univ.image r' := eq_of_subset_of_card_le (fun d hd => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hd
    obtain ⟨j, hj⟩ := he i
    exact mem_image.2 ⟨j, mem_univ _, hj⟩) (by rw [six_card h, six_card h'])
  have a1 := Finset.orderEmbOfFin_unique (six_card h) (fun i => mem_image_of_mem r (mem_univ i)) h
  have a2 := Finset.orderEmbOfFin_unique (six_card h) (fun i => h1 ▸ mem_image_of_mem r' (mem_univ i)) h'
  exact a1.trans a2.symm

variable (cup Q) in
/-- One isolated cup `A` ends at the corner `H`; all other members lie after `H`. -/
structure Iso0 (F : Finset (Finset P)) (H : P) (A : Fin 6 → P) : Prop where
  six : SixCups cup Q F
  cupA : SixIn cup F A
  endA : A 5 = H
  corner : ∀ d ∈ pts F, ∀ e ∈ pts F, d < H → H < e → ¬ cup d H e
  rest : ∀ D ∈ F, (∀ d ∈ D, ∃ i, A i = d) ∨ ∀ d ∈ D, H < d

namespace Iso0

variable (I : Iso0 cup Q F H A)

include I

theorem le_H (i : Fin 6) : A i ≤ H := I.endA ▸ (le_of_six I.cupA.mono i).2

theorem mem_H : H ∈ pts F := I.endA ▸ I.cupA.live 5

/-- A live point lies on `A` or after `H`. -/
theorem pt {d : P} (hd : d ∈ pts F) : (∃ i, A i = d) ∨ H < d := by
  obtain ⟨D, hD, h⟩ := mem_pts.1 hd
  exact (I.rest D hD).imp (fun h1 => h1 d h) fun h1 => h1 d h

theorem first_le {d : P} (hd : d ∈ pts F) : A 0 ≤ d := by
  rcases I.pt hd with ⟨i, rfl⟩ | h
  · exact (le_of_six I.cupA.mono i).1
  · exact (I.le_H 0).trans h.le

theorem start_lt : A 0 < H := I.endA ▸ I.cupA.mono (by decide)

theorem start_cases {s : P} (hs : s ∈ starts F) : s = A 0 ∨ H < s := by
  obtain ⟨D, hD, h1, h2⟩ := mem_starts.1 hs
  rcases I.rest D hD with h | h
  · left
    have h3 := image_eq_of_sub I.six hD h
    have h4 := h2 (A 0) (h3 ▸ mem_image_of_mem _ (mem_univ _))
    exact le_antisymm h4 (I.first_le (Side.starts_pts hs))
  · exact Or.inr (h s h1)

theorem end_cases {s : P} (hs : s ∈ ends F) : s = H ∨ H < s := by
  obtain ⟨D, hD, h1, h2⟩ := mem_ends.1 hs
  rcases I.rest D hD with h | h
  · left
    have h3 := image_eq_of_sub I.six hD h
    have h4 := h2 (A 5) (h3 ▸ mem_image_of_mem _ (mem_univ _))
    obtain ⟨i, hi⟩ := h s h1
    exact le_antisymm (hi ▸ I.le_H i) (I.endA ▸ h4)
  · exact Or.inr (h s h1)

/-- A path that starts before the corner is the isolated cup. -/
theorem unique [∀ a b c, Decidable (cup a b c)] (B : Ban cup Q) {r : Fin 6 → P} (h : SixIn cup F r) (hlt : r 0 < H) : r = A := by
  have hQ := Side.pts_sub I.six
  have h5 : r 5 ≤ H := by
    by_contra h1
    exact I.corner _ (h.live 0) _ (h.live 5) hlt (not_le.1 h1) ((h.arc hQ).chord B (hQ I.mem_H) hlt (not_le.1 h1))
  refine mono_ext h.mono I.cupA.mono fun i => ?_
  rcases I.pt (h.live i) with h1 | h1
  · exact h1
  · exact absurd h1 (not_lt.2 ((le_of_six h.mono i).2.trans h5))

/-- Every path is the isolated cup or lies after the corner. -/
theorem cases [∀ a b c, Decidable (cup a b c)] (B : Ban cup Q) {r : Fin 6 → P} (h : SixIn cup F r) : r = A ∨ ∀ i, H < r i := by
  rcases I.start_cases h.start with h1 | h1
  · exact Or.inl (I.unique B h (h1 ▸ I.start_lt))
  · exact Or.inr fun i => h1.trans_le (le_of_six h.mono i).1

theorem isEn [∀ a b c, Decidable (cup a b c)] : IsEn cup Q H := I.endA ▸ I.cupA.isEn (Side.pts_sub I.six)

end Iso0

theorem Iso.iso0 [∀ a b c, Decidable (cup a b c)] (I : Iso cup Q F H A) : Iso0 cup Q F H A := ⟨I.six, I.cupA, I.endA, I.corner, I.rest⟩

/-! ### Live points after the corner -/

theorem Iso0.sixIn_right (I : Iso0 cup Q F H A) {r : Fin 6 → P} (h : SixIn cup F r) (hlt : ∀ i, H < r i) : SixIn cup (right F H) r where
  mono := h.mono
  isCup := h.isCup
  live := fun i => by
    obtain ⟨D, hD, hd⟩ := mem_pts.1 (h.live i)
    refine mem_pts.2 ⟨D, mem_right.2 ⟨hD, ?_⟩, hd⟩
    rcases I.rest D hD with h1 | h1
    · obtain ⟨j, hj⟩ := h1 _ hd
      exact absurd (hlt i) (not_lt.2 (hj ▸ I.le_H j))
    · exact h1
  start := by
    obtain ⟨D, hD, h1, h2⟩ := mem_starts.1 h.start
    exact mem_starts.2 ⟨D, mem_right.2 ⟨hD, fun d hd => (hlt 0).trans_le (h2 d hd)⟩, h1, h2⟩
  last := by
    obtain ⟨D, hD, h1, h2⟩ := mem_ends.1 h.last
    refine mem_ends.2 ⟨D, mem_right.2 ⟨hD, ?_⟩, h1, h2⟩
    rcases I.rest D hD with h3 | h3
    · obtain ⟨j, hj⟩ := h3 _ h1
      exact absurd (hlt 5) (not_lt.2 (hj ▸ I.le_H j))
    · exact h3

theorem Iso0.pts_right (I : Iso0 cup Q F H A) {d : P} (hd : d ∈ pts F) (hlt : H < d) : d ∈ pts (right F H) := by
  obtain ⟨D, hD, h⟩ := mem_pts.1 hd
  rcases I.rest D hD with h1 | h1
  · obtain ⟨j, hj⟩ := h1 _ h
    exact absurd hlt (not_lt.2 (hj ▸ I.le_H j))
  · exact mem_pts.2 ⟨D, mem_right.2 ⟨hD, h1⟩, h⟩

theorem Iso0.starts_right (_I : Iso0 cup Q F H A) {s : P} (hs : s ∈ starts F) (hlt : H < s) : s ∈ starts (right F H) := by
  obtain ⟨D, hD, h1, h2⟩ := mem_starts.1 hs
  exact mem_starts.2 ⟨D, mem_right.2 ⟨hD, fun d hd => hlt.trans_le (h2 d hd)⟩, h1, h2⟩

theorem Iso0.ends_right (I : Iso0 cup Q F H A) {s : P} (hs : s ∈ ends F) (hlt : H < s) : s ∈ ends (right F H) := by
  obtain ⟨D, hD, h1, h2⟩ := mem_ends.1 hs
  refine mem_ends.2 ⟨D, mem_right.2 ⟨hD, ?_⟩, h1, h2⟩
  rcases I.rest D hD with h3 | h3
  · obtain ⟨j, hj⟩ := h3 _ h1
    exact absurd hlt (not_lt.2 (hj ▸ I.le_H j))
  · exact h3

/-! ### Labels -/

section Labels
variable [∀ a b c, Decidable (cup a b c)]

/-- The labels of starts after a corner. -/
def fiveS : Finset (ℕ × ℕ) := {(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)}

/-- "The possible labels are now 11,21,22,31,32,33." -/
def sixE : Finset (ℕ × ℕ) := {(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)}

theorem mem_fiveS {l : ℕ × ℕ} (h0 : 2 ≤ l.1) (h1 : 1 ≤ l.2) (h2 : l.2 ≤ l.1) (h3 : l.1 ≤ 3) : l ∈ fiveS := labB_mem h0 h1 h2 h3

theorem mem_sixE {l : ℕ × ℕ} (h1 : 1 ≤ l.2) (h2 : l.2 ≤ l.1) (h3 : l.1 ≤ 3) : l ∈ sixE := by
  obtain ⟨a, b⟩ := l
  simp only [sixE, mem_insert, mem_singleton, Prod.mk.injEq] at *
  omega

/-- The labels of starts after `H`, by "nonextension at H". -/
theorem Iso0.lab_start (B : Ban cup Q) (I : Iso0 cup Q F H A) (pos : ∀ s ∈ starts F, 1 ≤ (lab cup Q s).2) {s : P} (hs : s ∈ starts F)
    (hlt : H < s) : lab cup Q s ∈ fiveS := by
  have hst := isSt_of_starts I.six hs
  exact mem_fiveS ((I.isEn.two_le B hst.mem hlt).trans (le_hgt (Side.pts_sub I.six I.mem_H))) (pos s hs) sec_le_hgt (hst.hgt_le B)

theorem lab_end (B : Ban cup Q) (h6 : SixCups cup Q F) (pos : ∀ s ∈ ends F, 1 ≤ (labR cup Q s).2) {s : P} (hs : s ∈ ends F) :
    labR cup Q s ∈ sixE :=
  mem_sixE (pos s hs) (sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (x := s)) (IsSt.hgt_le (P := Pᵒᵈ) (cup := rev cup) B.dual (isEn_of_ends h6 hs))

variable {k : ℕ} {r : Fin k → Fin 6 → P} {p : P}

/-- "As L(x) repeats, this excludes 11 from every start and a≤5." -/
theorem Iso0.sLabs_le (B : Ban cup Q) (I : Iso0 cup Q F H A) (pos : ∀ s ∈ starts F, 1 ≤ (lab cup Q s).2) (h : ∀ j, SixIn cup F (r j))
    (hS : ∃ j, r j 0 ≠ A 0 ∧ lab cup Q (r j 0) = lab cup Q (A 0)) : #(sLabs cup Q r) ≤ 5 := by
  have h1 : sLabs cup Q r ⊆ fiveS := by
    intro l hl
    obtain ⟨j, rfl⟩ := mem_sLabs.1 hl
    rcases I.start_cases (h j).start with h2 | h2
    · obtain ⟨i, i1, i2⟩ := hS
      rw [h2, ← i2]
      exact I.lab_start B pos (h i).start ((I.start_cases (h i).start).resolve_left i1)
    · exact I.lab_start B pos (h j).start h2
  exact (card_le_card h1).trans (by decide)

theorem eLabs_sub_six (B : Ban cup Q) (h6 : SixCups cup Q F) (pos : ∀ s ∈ ends F, 1 ≤ (labR cup Q s).2) (h : ∀ j, SixIn cup F (r j)) :
    eLabs cup Q r ⊆ sixE := by
  intro l hl
  obtain ⟨j, rfl⟩ := mem_eLabs.1 hl
  exact lab_end B h6 pos (h j).last

theorem eLabs_le (B : Ban cup Q) (h6 : SixCups cup Q F) (pos : ∀ s ∈ ends F, 1 ≤ (labR cup Q s).2) (h : ∀ j, SixIn cup F (r j)) :
    #(eLabs cup Q r) ≤ 6 := (card_le_card (eLabs_sub_six B h6 pos h)).trans (by decide)

/-! ### Positions -/

/-- The path with the first start is path 0. -/
theorem place_first (h : Sel cup Q F r) {a : Fin k} (hmin : ∀ j, r a 0 ≤ r j 0) : ∀ j : Fin k, j.val = 0 → r j = r a := by
  intro j hj
  by_cases e : j = a
  · rw [e]
  · exact absurd (h.start_lt j a (Fin.lt_def.2 (by have := Fin.val_ne_of_ne e; omega))) (not_lt.2 (hmin j))

theorem place_last (h : Sel cup Q F r) {a : Fin k} (hmax : ∀ j, r j 0 ≤ r a 0) : ∀ j : Fin k, j.val + 1 = k → r j = r a := by
  intro j hj
  by_cases e : j = a
  · rw [e]
  · exact absurd (h.start_lt a j (Fin.lt_def.2 (by have := Fin.val_ne_of_ne e; have := a.isLt; omega))) (not_lt.2 (hmax j))

theorem place_second (h : Sel cup Q F r) {a b : Fin k} (hab : r a 0 < r b 0) (hmin : ∀ j, j ≠ a → r b 0 ≤ r j 0) (ha : ∀ j, r a 0 ≤ r j 0) :
    b.val = 1 ∧ ∀ j : Fin k, j.val = 1 → r j = r b := by
  have lt : ∀ {i j : Fin k}, r i 0 < r j 0 → i < j := fun {i j} h1 => by
    by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with e | h3
    · exact absurd h1 (by rw [e]; exact lt_irrefl _)
    · exact lt_asymm h1 (h.start_lt _ _ h3)
  have h0 : a.val = 0 := by
    by_contra h1
    have h2 : (⟨0, by have := a.isLt; omega⟩ : Fin k) < a := Fin.lt_def.2 (by show 0 < a.val; omega)
    exact absurd (h.start_lt _ _ h2) (not_lt.2 (ha _))
  have h1 : b.val = 1 := by
    have h2 := Fin.lt_def.1 (lt hab)
    by_contra h3
    have h4 : (⟨1, by have := b.isLt; omega⟩ : Fin k) < b := Fin.lt_def.2 (by show 1 < b.val; omega)
    exact absurd (h.start_lt _ _ h4) (not_lt.2 (hmin _ fun e => by have := congrArg Fin.val e; simp at this; omega))
  exact ⟨h1, fun j hj => by rw [Fin.ext (hj.trans h1.symm)]⟩

/-- A path that is determined by its start survives every choice that keeps the start. -/
theorem keep_start (h : Sel cup Q F r) {m : ℕ} {r' : Fin m → Fin 6 → P} (al : ∀ j, ∃ i, r' j = r i) {a : Fin k} (h' : ∃ j, r' j 0 = r a 0) :
    ∃ j, r' j = r a := by
  obtain ⟨j, hj⟩ := h'
  obtain ⟨i, hi⟩ := al j
  refine ⟨j, hi.trans (congrArg r ?_)⟩
  by_contra hne
  exact h.ang.start_ne _ _ hne (by rw [← hi]; exact hj)

theorem keep_end (h : Sel cup Q F r) {m : ℕ} {r' : Fin m → Fin 6 → P} (al : ∀ j, ∃ i, r' j = r i) {a : Fin k} (h' : ∃ j, r' j 5 = r a 5) :
    ∃ j, r' j = r a := by
  obtain ⟨j, hj⟩ := h'
  obtain ⟨i, hi⟩ := al j
  refine ⟨j, hi.trans (congrArg r ?_)⟩
  by_contra hne
  exact h.ang.end_ne _ _ hne (by rw [← hi]; exact hj)

end Labels

end Heptagon.Cover21
