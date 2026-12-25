/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Count
public import Heptagon.Cover22.Shapes
public import Heptagon.Transversal

/-!
# Completing the count

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`Excluded R`: no set of points without 6-caps and convex 7-gons has a configuration of the row `R`. From
`∀ R ∈ shapes, Excluded R` (the 153 rows, `Shapes.lean`) follows the theorem: 22 points meet all 6-cups (`cover_22`).

Where the rows are used, with the names of the lists in `Shapes.lean`:
* `shapesP` (69): `noFour`, no fourth charged move. 12 words are read from right to left.
* `shapesS3` (23): `noSplit3`, no split after three. 4 words are read from right to left.
* `shapesS2` (21), `shapesS1` (4): `com_two`, `com_a`, labels in common of the two sides: at most 1 after two moves, at most 2 after one a.
* `shapesC` (10): `forest_left`, `forest_right`.
* `shapesD`: `5 1` for `le_four`; `4 3`, `4 4` without a move and `shapesT` for `bd_nil`; the 17 rows after one b for `bd_b`.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

/-- No configuration of the row exists, in any set of points. -/
def Excluded (R : Shape) : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P),
    Ambient cup Q → ¬ Conf cup Q R

/-! ### Charged moves -/

section Four

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Finset (Finset P)} {H : P} {w : List Move}

theorem four_mem (m₁ m₂ m₃ m : Move) : Shape.four [m₁, m₂, m₃] m ∈ shapes ∨
    (Move.a ∉ [m₁, m₂, m₃] ∧ Shape.four ([m₁, m₂, m₃].map Move.flip) m.flip ∈ shapes) := by
  cases m₁ <;> cases m₂ <;> cases m₃ <;> cases m <;> decide +kernel

/-- **Family P**: There are never four charged moves one after the other. -/
theorem noFour (rows : ∀ R ∈ shapes, Excluded R) (A : Ambient cup Q) {E : Event P} (h : Past cup Q w E.F)
    (hw : w.length = 3) {m : Move} (hE : E.Base cup Q m) : False := by
  match w, hw, h with
  | [m₁, m₂, m₃], _, h =>
    rcases four_mem m₁ m₂ m₃ m with h1 | ⟨h1, h2⟩
    · exact rows _ h1 P cup Q A ⟨⟨E, h, hE⟩⟩
    · exact rows _ h2 Pᵒᵈ (rev cup) Q A.dual ⟨⟨E.flip, h.flip h1, flip_base hE⟩⟩

theorem three_mem (m₁ m₂ m₃ : Move) : Shape.shared [m₁, m₂, m₃] [] ∈ shapes ∨
    (Move.a ∉ [m₁, m₂, m₃] ∧ Shape.shared ([m₁, m₂, m₃].map Move.flip) [] ∈ shapes) := by
  cases m₁ <;> cases m₂ <;> cases m₃ <;> decide +kernel

theorem confShared_nil (A : Ambient cup Q) (C : Corner cup Q F H) (h : Past cup Q w F) :
    Conf cup Q (.shared w []) :=
  ⟨{ F := F, H := H, past := h, corner := C, sideL := C.sideFacts A, sideR := C.sideFacts_right A
     u := fun i => absurd i.2 (Nat.not_lt_zero _), v := fun i => absurd i.2 (Nat.not_lt_zero _)
     slots := ⟨fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _),
      fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _),
      fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩ }⟩

/-- **Family S, three moves**: There is no genuine split after three charged moves. -/
theorem noSplit3 (rows : ∀ R ∈ shapes, Excluded R) (A : Ambient cup Q) (C : Corner cup Q F H) (h : Past cup Q w F)
    (hw : w.length = 3) : False := by
  match w, hw, h with
  | [m₁, m₂, m₃], _, h =>
    rcases three_mem m₁ m₂ m₃ with h1 | ⟨h1, h2⟩
    · exact rows _ h1 P cup Q A (confShared_nil A C h)
    · exact rows _ h2 Pᵒᵈ (rev cup) Q A.dual (confShared_nil A.dual (Corner.dual C) (h.flip h1))

end Four

/-! ### Labels in common of the two strict sides -/

section Shared

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Finset (Finset P)} {H : P} {w : List Move}

variable (cup Q F H) in
/-- Start labels in common, end labels in common. -/
def comS : Finset (ℕ × ℕ) :=
  (starts (left F H)).image (lab cup Q) ∩ (starts (right F H)).image (lab cup Q)

variable (cup Q F H) in
def comE : Finset (ℕ × ℕ) :=
  (ends (left F H)).image (labR cup Q) ∩ (ends (right F H)).image (labR cup Q)

theorem comS_dual : comS (P := Pᵒᵈ) (rev cup) Q F H = comE cup Q F H := by
  have a : ∀ G G' : Finset (Finset P), G = G' →
      (starts (P := Pᵒᵈ) G).image (lab (P := Pᵒᵈ) (rev cup) Q) = (ends G').image (labR cup Q) := fun G _ h =>
    h ▸ congrArg (fun S : Finset P => S.image (labR cup Q)) (starts_dual (F := G))
  exact (congrArg₂ (fun X Y : Finset (ℕ × ℕ) => X ∩ Y) (a _ _ left_dual) (a _ _ right_dual)).trans (inter_comm _ _)

theorem comE_dual : comE (P := Pᵒᵈ) (rev cup) Q F H = comS cup Q F H := by
  have a : ∀ G G' : Finset (Finset P), G = G' →
      (ends (P := Pᵒᵈ) G).image (labR (P := Pᵒᵈ) (rev cup) Q) = (starts G').image (lab cup Q) := fun G _ h =>
    h ▸ congrArg (fun S : Finset P => S.image (lab cup Q)) (ends_dual (F := G))
  exact (congrArg₂ (fun X Y : Finset (ℕ × ℕ) => X ∩ Y) (a _ _ left_dual) (a _ _ right_dual)).trans (inter_comm _ _)

/-- The slot for one label in common. -/
def SlotFor (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (F : Finset (Finset P)) (H : P)
    (x : Role × (ℕ × ℕ)) (u v : Fin 6 → P) : Prop :=
  SixIn cup (left F H) u ∧ SixIn cup (right F H) v ∧
    (x.1 = .start → lab cup Q (u 0) = x.2 ∧ lab cup Q (v 0) = x.2) ∧
    (x.1 = .last → labR cup Q (u 5) = x.2 ∧ labR cup Q (v 5) = x.2)

theorem exists_slotFor (C : Corner cup Q F H) (x : Role × (ℕ × ℕ)) (h1 : x.1 = .start → x.2 ∈ comS cup Q F H)
    (h2 : x.1 = .last → x.2 ∈ comE cup Q F H) : ∃ u v, SlotFor cup Q F H x u v := by
  obtain ⟨c, y⟩ := x
  cases c with
  | start =>
    obtain ⟨g1, g2⟩ := mem_inter.1 (h1 rfl)
    obtain ⟨a, ha, rfl⟩ := mem_image.1 g1
    obtain ⟨b, hb, he⟩ := mem_image.1 g2
    obtain ⟨u, hu, hu0⟩ := Side.exists_sixIn_start (Side.six_left C.six) ha
    obtain ⟨v, hv, hv0⟩ := Side.exists_sixIn_start (Side.six_right C.six) hb
    exact ⟨u, v, hu, hv, fun _ => ⟨by rw [hu0], by rw [hv0]; exact he⟩, nofun⟩
  | last =>
    obtain ⟨g1, g2⟩ := mem_inter.1 (h2 rfl)
    obtain ⟨a, ha, rfl⟩ := mem_image.1 g1
    obtain ⟨b, hb, he⟩ := mem_image.1 g2
    obtain ⟨u, hu, hu0⟩ := Side.exists_sixIn_end (Side.six_left C.six) ha
    obtain ⟨v, hv, hv0⟩ := Side.exists_sixIn_end (Side.six_right C.six) hb
    exact ⟨u, v, hu, hv, nofun, fun _ => ⟨by rw [hu0], by rw [hv0]; exact he⟩⟩

/-- Different labels in common give a configuration of family S. -/
theorem confShared (A : Ambient cup Q) (C : Corner cup Q F H) (h : Past cup Q w F) (X : List (Role × (ℕ × ℕ)))
    (nd : X.Nodup) (h1 : ∀ x ∈ X, x.1 = .start → x.2 ∈ comS cup Q F H)
    (h2 : ∀ x ∈ X, x.1 = .last → x.2 ∈ comE cup Q F H) : Conf cup Q (.shared w (X.map Prod.fst)) := by
  have hl : (X.map Prod.fst).length = X.length := List.length_map ..
  have hx : ∀ j : Fin (X.map Prod.fst).length, X.get (j.cast hl) ∈ X := fun j => List.get_mem _ _
  choose u v huv using fun j : Fin (X.map Prod.fst).length =>
    exists_slotFor C (X.get (j.cast hl)) (h1 _ (hx j)) (h2 _ (hx j))
  have hg : ∀ j : Fin (X.map Prod.fst).length, (X.map Prod.fst).get j = (X.get (j.cast hl)).1 := fun j => by simp
  have hinj : ∀ i j : Fin (X.map Prod.fst).length, i < j → X.get (i.cast hl) ≠ X.get (j.cast hl) :=
    fun i j hij e => by
      have := congrArg Fin.val (List.nodup_iff_injective_get.1 nd e)
      exact absurd this (ne_of_lt hij)
  refine ⟨{ F := F, H := H, past := h, corner := C, sideL := C.sideFacts A, sideR := C.sideFacts_right A
            u := u, v := v, slots := ?_ }⟩
  refine ⟨fun j => (huv j).1, fun j => (huv j).2.1, fun j hj => ?_, fun j hj => ?_, fun i j hij hi hj e => ?_,
    fun i j hij hi hj e => ?_⟩
  · rw [hg] at hj
    have := (huv j).2.2.1 hj
    exact this.1.trans this.2.symm
  · rw [hg] at hj
    have := (huv j).2.2.2 hj
    exact this.1.trans this.2.symm
  · rw [hg] at hi hj
    exact hinj i j hij (Prod.ext (hi.trans hj.symm) (((huv i).2.2.1 hi).1.symm.trans (e.trans ((huv j).2.2.1 hj).1)))
  · rw [hg] at hi hj
    exact hinj i j hij (Prod.ext (hi.trans hj.symm) (((huv i).2.2.2 hi).1.symm.trans (e.trans ((huv j).2.2.2 hj).1)))

/-- `p` times l, then `q` times r. -/
def roles (p q : ℕ) : List Role := List.replicate p .start ++ List.replicate q .last

theorem confShared_of_le (A : Ambient cup Q) (C : Corner cup Q F H) (h : Past cup Q w F) {p q : ℕ}
    (hp : p ≤ #(comS cup Q F H)) (hq : q ≤ #(comE cup Q F H)) : Conf cup Q (.shared w (roles p q)) := by
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hp
  obtain ⟨E, hE, rfl⟩ := exists_subset_card_eq hq
  have e : roles #S #E = (S.toList.map (fun x => (Role.start, x)) ++ E.toList.map fun x => (Role.last, x)).map Prod.fst := by
    simp [roles, Function.comp_def, List.map_const']
  rw [e]
  refine confShared A C h _ ?_ ?_ ?_
  · refine List.Nodup.append ((nodup_toList S).map fun a b h => (Prod.mk.inj h).2)
      ((nodup_toList E).map fun a b h => (Prod.mk.inj h).2) fun x hx hy => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, h⟩ := List.mem_map.1 hy
    cases h
  · intro x hx h1
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    · exact hS (mem_toList.1 hy)
    · cases h1
  · intro x hx h1
    rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    · cases h1
    · exact hE (mem_toList.1 hy)

/-- At most `n` labels in common if the rows with `n + 1` labels are excluded. -/
theorem com_le (A : Ambient cup Q) (C : Corner cup Q F H) (h : Past cup Q w F) {n : ℕ}
    (rows : ∀ p ≤ n + 1, Excluded (.shared w (roles p (n + 1 - p)))) :
    #(comS cup Q F H) + #(comE cup Q F H) ≤ n := by
  by_contra hlt
  rcases Nat.le_total (n + 1) #(comS cup Q F H) with h1 | h1
  · exact rows (n + 1) le_rfl P cup Q A (confShared_of_le A C h h1 (by omega))
  · exact rows _ h1 P cup Q A (confShared_of_le A C h le_rfl (by omega))

theorem two_mem (m₁ m₂ : Move) : (∀ p ∈ List.range 3, Shape.shared [m₁, m₂] (roles p (2 - p)) ∈ shapes) ∨
    (Move.a ∉ [m₁, m₂] ∧ ∀ p ∈ List.range 3, Shape.shared ([m₁, m₂].map Move.flip) (roles p (2 - p)) ∈ shapes) := by
  cases m₁ <;> cases m₂ <;> decide +kernel

theorem one_mem : ∀ p ∈ List.range 4, Shape.shared [.a] (roles p (3 - p)) ∈ shapes := by decide +kernel

/-- **Family S, two moves**: After two charged moves the two strict sides have at most one label in common in the same role. -/
theorem com_two (rows : ∀ R ∈ shapes, Excluded R) (A : Ambient cup Q) (C : Corner cup Q F H) {m₁ m₂ : Move}
    (h : Past cup Q [m₁, m₂] F) : #(comS cup Q F H) + #(comE cup Q F H) ≤ 1 := by
  rcases two_mem m₁ m₂ with h1 | ⟨h1, h2⟩
  · exact com_le A C h fun p hp => rows _ (h1 p (List.mem_range.2 (by omega)))
  · have := com_le (P := Pᵒᵈ) A.dual (Corner.dual C) (h.flip h1) (n := 1)
      fun p hp => rows _ (h2 p (List.mem_range.2 (by omega)))
    rw [comS_dual, comE_dual] at this
    omega

/-- **Family S, one move a**: After a single move a there are at most two such labels. -/
theorem com_a (rows : ∀ R ∈ shapes, Excluded R) (A : Ambient cup Q) (C : Corner cup Q F H)
    (h : Past cup Q [.a] F) : #(comS cup Q F H) + #(comE cup Q F H) ≤ 2 :=
  com_le A C h fun p hp => rows _ (one_mem p (List.mem_range.2 (by omega)))

end Shared

/-! ### Cycles -/

section Cycles

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {F : Finset (Finset P)} {H : P} {k l : ℕ} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P}

theorem mono_pair {i j : Fin k} (h : i < j) : StrictMono ![i, j] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact h | exact absurd hab (by decide)

theorem mono_one {i : Fin k} : StrictMono fun _ : Fin 1 => i := fun a b hab =>
  absurd (Subsingleton.elim a b) hab.ne

theorem card_image_fin (f : Fin k → ℕ × ℕ) : #(univ.image f) ≤ k :=
  card_image_le.trans (by simp)

theorem conf_cycL {w : List Move} {t : Fin 6 → P} (A : Ambient cup Q) (C : Corner cup Q F H) (h : Past cup Q w F)
    (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (hl : l = 1)
    (h4 : #(univ.image fun j => lab cup Q (r j 0)) + #(univ.image fun j => labR cup Q (r j 5)) ≤ 4)
    (ht : Twice (fun j => lab cup Q (r j 0)) fun j => labR cup Q (r j 5)) :
    Conf cup Q (.split w k l .none 9 false (some .L)) := by
  refine ⟨{ F := F, H := H, past := h, corner := C, sideL := C.sideFacts A, sideR := C.sideFacts_right A
            r := r, s := s, t := t, pathsL := hr, pathsR := hs, witL := nofun, witR := nofun
            few := ?_, isTight := nofun, cycL := fun _ => ht, cycR := nofun }⟩
  rw [numSel_none]
  have h1 := card_union_le (univ.image fun j => lab cup Q (r j 0)) (univ.image fun j => lab cup Q (s j 5))
  have h2 := card_union_le (univ.image fun j => labR cup Q (r j 5)) (univ.image fun j => labR cup Q (s j 0))
  have h3 := card_image_fin fun j => lab cup Q (s j 5)
  have h5 := card_image_fin fun j => labR cup Q (s j 0)
  omega

theorem conf_cycR {w : List Move} {t : Fin 6 → P} (A : Ambient cup Q) (C : Corner cup Q F H) (h : Past cup Q w F)
    (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (hk : k = 1)
    (h4 : #(univ.image fun j => lab cup Q (s j 5)) + #(univ.image fun j => labR cup Q (s j 0)) ≤ 4)
    (ht : Twice (fun j => lab cup Q (s j 5)) fun j => labR cup Q (s j 0)) :
    Conf cup Q (.split w k l .none 9 false (some .R)) := by
  refine ⟨{ F := F, H := H, past := h, corner := C, sideL := C.sideFacts A, sideR := C.sideFacts_right A
            r := r, s := s, t := t, pathsL := hr, pathsR := hs, witL := nofun, witR := nofun
            few := ?_, isTight := nofun, cycL := nofun, cycR := fun _ => ht }⟩
  rw [numSel_none]
  have h1 := card_union_le (univ.image fun j => lab cup Q (r j 0)) (univ.image fun j => lab cup Q (s j 5))
  have h2 := card_union_le (univ.image fun j => labR cup Q (r j 5)) (univ.image fun j => labR cup Q (s j 0))
  have h3 := card_image_fin fun j => lab cup Q (r j 0)
  have h5 := card_image_fin fun j => labR cup Q (r j 5)
  omega

/-- No cycle on the left side: at least one label more than there are paths. `w₂`, `w₄`: the moves kept for the cycles of
length two and four. -/
theorem forest_left {w₂ w₄ : List Move} (A : Ambient cup Q) (C : Corner cup Q F H) (h₂ : Past cup Q w₂ F)
    (h₄ : Past cup Q w₄ F) (e₂ : Excluded (.split w₂ 2 1 .none 9 false (some .L)))
    (e₄ : Excluded (.split w₄ 4 1 .none 9 false (some .L)))
    (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (hk : 1 ≤ k) (hk4 : k ≤ 4) (hl : 1 ≤ l) :
    k + 1 ≤ #(univ.image fun j => lab cup Q (r j 0)) + #(univ.image fun j => labR cup Q (r j 5)) := by
  have hs1 := Paths.comp (P := Pᵒᵈ) hs (mono_one (i := (⟨0, hl⟩ : Fin l)))
  rcases cycle_or_forest hk hk4 (fun j => lab cup Q (r j 0)) fun j => labR cup Q (r j 5) with
    h | ⟨i, j, hij, h1, h2⟩ | ⟨rfl, h1, h2, h3⟩
  · exact h
  · refine absurd (conf_cycL (t := r i) A C h₂ (hr.comp (mono_pair hij)) hs1 rfl ?_ ?_) (e₂ P cup Q A)
    · exact Nat.add_le_add (card_image_fin _) (card_image_fin _)
    · exact twice_two h1 h2
  · exact absurd (conf_cycL (t := r 0) A C h₄ hr hs1 rfl (by omega) h1) (e₄ P cup Q A)

/-- The same on the right side. -/
theorem forest_right {w₂ w₄ : List Move} (A : Ambient cup Q) (C : Corner cup Q F H) (h₂ : Past cup Q w₂ F)
    (h₄ : Past cup Q w₄ F) (e₂ : Excluded (.split w₂ 1 2 .none 9 false (some .R)))
    (e₄ : Excluded (.split w₄ 1 4 .none 9 false (some .R)))
    (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (hl : 1 ≤ l) (hl4 : l ≤ 4) (hk : 1 ≤ k) :
    l + 1 ≤ #(univ.image fun j => lab cup Q (s j 5)) + #(univ.image fun j => labR cup Q (s j 0)) := by
  have hr1 := hr.comp (mono_one (i := (⟨0, hk⟩ : Fin k)))
  rcases cycle_or_forest hl hl4 (fun j => lab cup Q (s j 5)) fun j => labR cup Q (s j 0) with
    h | ⟨i, j, hij, h1, h2⟩ | ⟨rfl, h1, h2, h3⟩
  · exact h
  · refine absurd (conf_cycR (t := s i) A C h₂ hr1 (Paths.comp (P := Pᵒᵈ) hs (mono_pair hij)) rfl ?_ ?_) (e₂ P cup Q A)
    · exact Nat.add_le_add (card_image_fin _) (card_image_fin _)
    · exact twice_two h1 h2
  · exact absurd (conf_cycR (t := s 0) A C h₄ hr1 hs rfl (by omega) h1) (e₄ P cup Q A)

/-- The sum of the two forests, less the labels in common. -/
theorem num_of_forests (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s)
    (h1 : k + 1 ≤ #(univ.image fun j => lab cup Q (r j 0)) + #(univ.image fun j => labR cup Q (r j 5)))
    (h2 : l + 1 ≤ #(univ.image fun j => lab cup Q (s j 5)) + #(univ.image fun j => labR cup Q (s j 0))) :
    k + l + 2 ≤ num cup Q F + (#(comS cup Q F H) + #(comE cup Q F H)) := by
  have h3 := numSel_le_num (inc := .none) (t := fun _ => H) hr hs (nofun) nofun
  rw [numSel_none] at h3
  have h4 := card_union_add_card_inter (univ.image fun j => lab cup Q (r j 0)) (univ.image fun j => lab cup Q (s j 5))
  have h5 := card_union_add_card_inter (univ.image fun j => labR cup Q (r j 5)) (univ.image fun j => labR cup Q (s j 0))
  have h6 : #((univ.image fun j => lab cup Q (r j 0)) ∩ univ.image fun j => lab cup Q (s j 5)) ≤ #(comS cup Q F H) := by
    refine card_le_card (inter_subset_inter (image_subset_iff.2 fun j _ => ?_) (image_subset_iff.2 fun j _ => ?_))
    · exact mem_image_of_mem _ (hr.six j).start
    · exact mem_image_of_mem _ (hs.start_right j)
  have h7 : #((univ.image fun j => labR cup Q (r j 5)) ∩ univ.image fun j => labR cup Q (s j 0)) ≤ #(comE cup Q F H) := by
    refine card_le_card (inter_subset_inter (image_subset_iff.2 fun j _ => ?_) (image_subset_iff.2 fun j _ => ?_))
    · exact mem_image_of_mem _ (hr.six j).last
    · exact mem_image_of_mem _ (hs.end_right j)
  omega

end Cycles

/-! ### The table -/

/-- At every split after the moves `w`, every selection of `k` left and `l` right paths, with a witness of the kind `inc`, has at least
`n` labels. "The assertions apply to any such selection, even if the actual minimum transversal is larger." -/
def LB (w : List Move) (k l : ℕ) (inc : Inc) (n : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (F : Finset (Finset P)) (H : P), Ambient cup Q → Corner cup Q F H → Past cup Q w F →
    ∀ (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P) (t : Fin 6 → P), Paths cup Q F H r →
      Paths (P := Pᵒᵈ) (rev cup) Q F H s → (inc = .endsAt → Wit cup F H t) →
      (inc = .startsAt → Wit (P := Pᵒᵈ) (rev cup) F H t) → n ≤ numSel cup Q inc r s t

theorem LB.trivial {w : List Move} {k l : ℕ} {inc : Inc} (hk : 0 < k) : LB w k l inc 2 :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => two_le_numSel hk

/-- A row without flag d. -/
theorem LB.of_row {w : List Move} {k l n : ℕ} {inc : Inc} (e : Excluded (.split w k l inc n false none)) :
    LB w k l inc (n + 1) := by
  intro P _ cup _ Q F H A C h r s t hr hs h1 h2
  by_contra hlt
  exact e P cup Q A ⟨{ F := F, H := H, past := h, corner := C, sideL := C.sideFacts A, sideR := C.sideFacts_right A
                       r := r, s := s, t := t, pathsL := hr, pathsR := hs, witL := h1, witR := h2, few := by omega
                       isTight := nofun, cycL := nofun, cycR := nofun }⟩

/-- **The induction behind flag d.** A row with flag d and the upper bound `n`: all selections with one path less, from a side with at
least two paths and with the SAME kind of witness, have at least `n` labels. -/
theorem LB.of_row_tight {w : List Move} {k l n : ℕ} {inc : Inc} (e : Excluded (.split w k l inc n true none))
    (hkl : 2 ≤ k ∨ 2 ≤ l) (hL : 2 ≤ k → LB w (k - 1) l inc n) (hR : 2 ≤ l → LB w k (l - 1) inc n) :
    LB w k l inc (n + 1) := by
  intro P _ cup _ Q F H A C h r s t hr hs h1 h2
  by_contra hlt
  have few : numSel cup Q inc r s t ≤ n := by omega
  have dl : 2 ≤ k → ∀ j, n ≤ numSel cup Q inc r s t ∧ 2 ≤ (startLabels cup Q inc r s t).count (lab cup Q (r j 0)) ∧
      2 ≤ (endLabels cup Q inc r s t).count (labR cup Q (r j 5)) := by
    intro hk j
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h3 := drop_left j (hL hk P cup Q F H A C h _ s t (hr.comp (Fin.strictMono_succAbove j)) hs h1 h2)
    exact ⟨h3.1, h3.2 few⟩
  have dr : 2 ≤ l → ∀ j, n ≤ numSel cup Q inc r s t ∧ 2 ≤ (startLabels cup Q inc r s t).count (lab cup Q (s j 5)) ∧
      2 ≤ (endLabels cup Q inc r s t).count (labR cup Q (s j 0)) := by
    intro hl j
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have h3 := drop_right j (hR hl P cup Q F H A C h r _ t hr (Paths.comp (P := Pᵒᵈ) hs (Fin.strictMono_succAbove j)) h1 h2)
    exact ⟨h3.1, h3.2 few⟩
  have full : n ≤ numSel cup Q inc r s t := by
    rcases hkl with hk | hl
    · exact (dl hk ⟨0, by omega⟩).1
    · exact (dr hl ⟨0, by omega⟩).1
  exact e P cup Q A ⟨{ F := F, H := H, past := h, corner := C, sideL := C.sideFacts A, sideR := C.sideFacts_right A
                       r := r, s := s, t := t, pathsL := hr, pathsR := hs, witL := h1, witR := h2, few := few
                       isTight := fun _ => ⟨full, fun hk j => (dl hk j).2.1, fun hk j => (dl hk j).2.2,
                        fun hl j => (dr hl j).2.1, fun hl j => (dr hl j).2.2⟩
                       cycL := nofun, cycR := nofun }⟩

/-- Read from right to left. -/
theorem LB.mirror {w : List Move} {k l n : ℕ} {inc : Inc} (h : LB w k l inc n) (hw : Move.a ∉ w)
    (hww : (w.map Move.flip).map Move.flip = w) : LB (w.map Move.flip) l k inc.flip n := by
  intro P _ cup _ Q F H A C past r s t hr hs h1 h2
  have ha : Move.a ∉ w.map Move.flip := by
    intro ha
    obtain ⟨m, hm, he⟩ := List.mem_map.1 ha
    cases m <;> first | exact hw hm | cases he
  have p := past.flip ha
  rw [hww] at p
  have h3 := h Pᵒᵈ (rev cup) Q F H A.dual (Corner.dual C) p s r t hs hr
    (fun e => h2 (by rw [e]; rfl)) (fun e => h1 (by rw [e]; rfl))
  have h4 := numSel_dual (cup := cup) (Q := Q) (inc := inc.flip) (r := r) (s := s) (t := t)
  have h5 : inc.flip.flip = inc := by cases inc <;> rfl
  rw [h5] at h4
  rwa [h4] at h3

/-- `k` left and `l` right paths at a split after the moves `w`: the paper's (1), `N ≥ k + l + m - 1`. -/
def Bd (w : List Move) (k l : ℕ) : Prop :=
  ∀ (P : Type) [LinearOrder P] (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P)
    (F : Finset (Finset P)) (H : P), Ambient cup Q → Corner cup Q F H → Past cup Q w F →
    ∀ (r : Fin k → Fin 6 → P) (s : Fin l → Fin 6 → P), Paths cup Q F H r →
      Paths (P := Pᵒᵈ) (rev cup) Q F H s → k + l + w.length ≤ num cup Q F + 1

theorem Bd.mirror {w : List Move} {k l : ℕ} (h : Bd w k l) (hw : Move.a ∉ w)
    (hww : (w.map Move.flip).map Move.flip = w) : Bd (w.map Move.flip) l k := by
  intro P _ cup _ Q F H A C past r s hr hs
  have ha : Move.a ∉ w.map Move.flip := by
    intro ha
    obtain ⟨m, hm, he⟩ := List.mem_map.1 ha
    cases m <;> first | exact hw hm | cases he
  have p := past.flip ha
  rw [hww] at p
  have h3 := h Pᵒᵈ (rev cup) Q F H A.dual (Corner.dual C) p s r hs hr
  rw [num_dual] at h3
  rw [List.length_map]
  omega

theorem LB.bd {w : List Move} {k l n : ℕ} (h : LB w k l .none n) (hn : k + l + w.length ≤ n + 1) : Bd w k l := by
  intro P _ cup _ Q F H A C past r s hr hs
  have h1 := h P cup Q F H A C past r s (fun _ => H) hr hs (nofun) nofun
  have h2 := numSel_le_num (inc := .none) (t := fun _ => H) hr hs (nofun) nofun
  omega

/-- `H` is live, so some cup contains it; `H` may be its first or its last point. -/
theorem exists_wit {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
    {F : Finset (Finset P)} {H : P} (C : Corner cup Q F H) :
    (∃ t, Wit cup F H t) ∨ ∃ t, Wit (P := Pᵒᵈ) (rev cup) F H t := by
  obtain ⟨D, hD, hHD⟩ := mem_pts.1 C.live
  rcases corner_role C.six C.corner hD hHD with h | h
  · obtain ⟨t, ht, h5⟩ := Side.exists_sixIn_end C.six h.1
    exact Or.inl ⟨t, ht, h5⟩
  · obtain ⟨t, ht, h5⟩ := Side.exists_sixIn_end (P := Pᵒᵈ) (SixCups.dual C.six) (x := H) (by rw [ends_dual]; exact h.1)
    exact Or.inr ⟨t, ht, h5⟩

theorem LB.bd_wit {w : List Move} {k l n : ℕ} (h : LB w k l .endsAt n) (h' : LB w k l .startsAt n)
    (hn : k + l + w.length ≤ n + 1) : Bd w k l := by
  intro P _ cup _ Q F H A C past r s hr hs
  rcases exists_wit C with ⟨t, ht⟩ | ⟨t, ht⟩
  · have h1 := h P cup Q F H A C past r s t hr hs (fun _ => ht) nofun
    have h2 := numSel_le_num (inc := .endsAt) (t := t) hr hs (fun _ => ht) nofun
    omega
  · have h1 := h' P cup Q F H A C past r s t hr hs (nofun) fun _ => ht
    have h2 := numSel_le_num (P := P) (inc := .startsAt) (t := t) hr hs (nofun) fun _ => ht
    omega

section Table

variable (rows : ∀ R ∈ shapes, Excluded R)

include rows

/-- No earlier move, `k ≥ l`. Rows T and the rows D 04305+df, 04406+df. -/
theorem bd_nil_ge {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) (hk : k ≤ 4) : Bd [] k l := by
  have t31 : LB [] 3 1 .none 3 := .of_row (rows _ (by decide +kernel))
  have t22 : LB [] 2 2 .endsAt 3 := .of_row (rows _ (by decide +kernel))
  have t41 : LB [] 4 1 .none 4 := .of_row (rows _ (by decide +kernel))
  have t32 : LB [] 3 2 .none 4 := .of_row (rows _ (by decide +kernel))
  have t33 : LB [] 3 3 .none 5 := .of_row (rows _ (by decide +kernel))
  have t42 : LB [] 4 2 .none 5 := .of_row (rows _ (by decide +kernel))
  have d43 : LB [] 4 3 .none 6 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => t33) fun _ => t42
  have d34 : LB [] 3 4 .none 6 := d43.mirror (by decide) rfl
  have d44 : LB [] 4 4 .none 7 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d34) fun _ => d43
  have hl4 : l ≤ 4 := hlk.trans hk
  interval_cases k <;> interval_cases l <;> first
    | exact (LB.trivial (by decide)).bd (by decide)
    | exact t22.bd_wit (t22.mirror (by decide) rfl) (by decide)
    | exact t31.bd (by decide)
    | exact t41.bd (by decide)
    | exact t32.bd (by decide)
    | exact t33.bd (by decide)
    | exact t42.bd (by decide)
    | exact d43.bd (by decide)
    | exact d44.bd (by decide)

/-- "None, reflect to k≥l." -/
theorem bd_nil {k l : ℕ} (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) (hl : l ≤ 4) : Bd [] k l := by
  rcases Nat.le_total l k with h | h
  · exact bd_nil_ge rows hl1 h hk
  · exact (bd_nil_ge rows hk1 h hl).mirror (by decide) rfl

/-- One b: the 17 rows D after b. -/
theorem bd_b {k l : ℕ} (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) (hl : l ≤ 4) : Bd [.b] k l := by
  have no1 : ∀ {p : Prop}, 2 ≤ 1 → p := fun h => absurd h (by decide)
  have d12 : LB [.b] 1 2 .endsAt 3 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inr (by decide)) no1 fun _ => .trivial (by decide)
  have d12' : LB [.b] 1 2 .startsAt 3 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inr (by decide)) no1 fun _ => .trivial (by decide)
  have d21 : LB [.b] 2 1 .endsAt 3 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => .trivial (by decide)) no1
  have d21' : LB [.b] 2 1 .startsAt 3 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => .trivial (by decide)) no1
  -- `k + l = 4`: three rows without flag d and without a witness through H
  have d13 : LB [.b] 1 3 .none 4 := .of_row (rows _ (by decide +kernel))
  have d22 : LB [.b] 2 2 .none 4 := .of_row (rows _ (by decide +kernel))
  have d31 : LB [.b] 3 1 .none 4 := .of_row (rows _ (by decide +kernel))
  have d14 : LB [.b] 1 4 .none 5 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inr (by decide)) no1 fun _ => d13
  have d23 : LB [.b] 2 3 .none 5 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d13) fun _ => d22
  have d32 : LB [.b] 3 2 .none 5 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d22) fun _ => d31
  have d41 : LB [.b] 4 1 .none 5 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d31) no1
  have d24 : LB [.b] 2 4 .none 6 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d14) fun _ => d23
  have d33 : LB [.b] 3 3 .none 6 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d23) fun _ => d32
  have d42 : LB [.b] 4 2 .none 6 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d32) fun _ => d41
  have d34 : LB [.b] 3 4 .none 7 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d24) fun _ => d33
  have d43 : LB [.b] 4 3 .none 7 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d33) fun _ => d42
  have d44 : LB [.b] 4 4 .none 8 :=
    .of_row_tight (rows _ (by decide +kernel)) (Or.inl (by decide)) (fun _ => d34) fun _ => d43
  interval_cases k <;> interval_cases l
  · exact (LB.trivial (by decide)).bd (by decide)
  · exact d12.bd_wit d12' (by decide)
  · exact d13.bd (by decide)
  · exact d14.bd (by decide)
  · exact d21.bd_wit d21' (by decide)
  · exact d22.bd (by decide)
  · exact d23.bd (by decide)
  · exact d24.bd (by decide)
  · exact d31.bd (by decide)
  · exact d32.bd (by decide)
  · exact d33.bd (by decide)
  · exact d34.bd (by decide)
  · exact d41.bd (by decide)
  · exact d42.bd (by decide)
  · exact d43.bd (by decide)
  · exact d44.bd (by decide)

/-- "By S and C": one move a. -/
theorem bd_a {k l : ℕ} (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) (hl : l ≤ 4) : Bd [.a] k l := by
  intro P _ cup _ Q F H A C h r s hr hs
  have h1 := forest_left A C h h (rows _ (by decide +kernel)) (rows _ (by decide +kernel)) hr hs hk1 hk hl1
  have h2 := forest_right A C h h (rows _ (by decide +kernel)) (rows _ (by decide +kernel)) hr hs hl1 hl hk1
  have h3 := num_of_forests hr hs h1 h2
  have h4 := com_a rows A C h
  simp only [List.length_singleton]
  omega

omit rows in
theorem pair_mem (m₁ m₂ : Move) (h : Move.a ∉ [m₁, m₂]) :
    Shape.split [m₁, m₂] 2 1 .none 9 false (some .L) ∈ shapes ∧
      Shape.split [m₁] 4 1 .none 9 false (some .L) ∈ shapes := by
  revert h
  cases m₁ <;> cases m₂ <;> decide +kernel

/-- Two moves without a, left side. -/
theorem forest_pair {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)]
    {Q : Finset P} {F : Finset (Finset P)} {H : P} {k l : ℕ} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P}
    (A : Ambient cup Q) (C : Corner cup Q F H) {m₁ m₂ : Move} (h : Past cup Q [m₁, m₂] F) (ha : Move.a ∉ [m₁, m₂])
    (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) :
    k + 1 ≤ #(univ.image fun j => lab cup Q (r j 0)) + #(univ.image fun j => labR cup Q (r j 5)) := by
  obtain ⟨g1, g2⟩ := pair_mem m₁ m₂ ha
  obtain ⟨h'⟩ := h.pick' (m := m₁) (by simp)
  exact forest_left A C h h' (rows _ g1) (rows _ g2) hr hs hk1 hk hl1

/-- Two moves. -/
theorem bd_two {k l : ℕ} (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) (hl : l ≤ 4) (m₁ m₂ : Move) :
    Bd [m₁, m₂] k l := by
  intro P _ cup _ Q F H A C h r s hr hs
  have h4 := com_two rows A C h
  have key : k + 1 ≤ #(univ.image fun j => lab cup Q (r j 0)) + #(univ.image fun j => labR cup Q (r j 5)) ∧
      l + 1 ≤ #(univ.image fun j => lab cup Q (s j 5)) + #(univ.image fun j => labR cup Q (s j 0)) := by
    by_cases ha : Move.a ∈ [m₁, m₂]
    · obtain ⟨h'⟩ := h.pick' ha
      exact ⟨forest_left A C h' h' (rows _ (by decide +kernel)) (rows _ (by decide +kernel)) hr hs hk1 hk hl1,
        forest_right A C h' h' (rows _ (by decide +kernel)) (rows _ (by decide +kernel)) hr hs hl1 hl hk1⟩
    · refine ⟨forest_pair rows A C h ha hr hs hk1 hl1 hk, ?_⟩
      have ha' : Move.a ∉ [m₁.flip, m₂.flip] := by revert ha; cases m₁ <;> cases m₂ <;> decide
      have h5 := forest_pair (P := Pᵒᵈ) rows A.dual (Corner.dual C) (m₁ := m₁.flip) (m₂ := m₂.flip) (h.flip ha) ha'
        hs hr hl1 hk1 hl
      rw [Nat.add_comm #(univ.image fun j => lab cup Q (s j 5))]
      exact h5
  have h3 := num_of_forests hr hs key.1 key.2
  simp only [List.length_cons, List.length_nil]
  omega

/-- **(1)** for at most four paths on each side: `N ≥ k + l + m - 1`. -/
theorem bd_all {k l : ℕ} (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) (hk : k ≤ 4) (hl : l ≤ 4) (w : List Move) (hw : w.length ≤ 3) :
    Bd w k l := by
  match w, hw with
  | [], _ => exact bd_nil rows hk1 hl1 hk hl
  | [.a], _ => exact bd_a rows hk1 hl1 hk hl
  | [.b], _ => exact bd_b rows hk1 hl1 hk hl
  | [.c], _ => exact (bd_b rows hl1 hk1 hl hk).mirror (by decide) rfl
  | [m₁, m₂], _ => exact bd_two rows hk1 hl1 hk hl m₁ m₂
  | [m₁, m₂, m₃], _ =>
    intro P _ cup _ Q F H A C h
    exact (noSplit3 rows A C h rfl).elim
  | _ :: _ :: _ :: _ :: _, hw => exact absurd hw (by simp)

/-- **(2)**: at most four paths on the left. Row D 0510F+. -/
theorem le_four {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)]
    {Q : Finset P} {F : Finset (Finset P)} {H : P} {k l : ℕ} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P}
    (A : Ambient cup Q) (C : Corner cup Q F H) (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s)
    (hl1 : 1 ≤ l) : k ≤ 4 := by
  by_contra hk
  have h1 := LB.of_row (rows (.split [] 5 1 .none 22 false none) (by decide +kernel)) P cup Q F H A C (Past.nil F)
    (fun j => r (Fin.castLE (by omega) j)) (fun _ => s ⟨0, hl1⟩) (fun _ => H)
    (hr.comp (Fin.strictMono_castLE (by omega))) (Paths.comp (P := Pᵒᵈ) hs mono_one) (nofun)
    nofun
  rw [numSel_none] at h1
  have g1 := card_union_le (univ.image fun j : Fin 5 => lab cup Q (r (Fin.castLE (by omega) j) 0))
    (univ.image fun _ : Fin 1 => lab cup Q (s ⟨0, hl1⟩ 5))
  have g2 := card_union_le (univ.image fun j : Fin 5 => labR cup Q (r (Fin.castLE (by omega) j) 5))
    (univ.image fun _ : Fin 1 => labR cup Q (s ⟨0, hl1⟩ 0))
  have g3 := card_image_fin fun j : Fin 5 => lab cup Q (r (Fin.castLE (by omega) j) 0)
  have g4 := card_image_fin fun j : Fin 5 => labR cup Q (r (Fin.castLE (by omega) j) 5)
  have g5 := card_image_fin fun _ : Fin 1 => lab cup Q (s ⟨0, hl1⟩ 5)
  have g6 := card_image_fin fun _ : Fin 1 => labR cup Q (s ⟨0, hl1⟩ 0)
  omega

/-- **(1)** for all paths at a split. -/
theorem split_bound {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)]
    {Q : Finset P} {F : Finset (Finset P)} {H : P} {k l : ℕ} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P}
    (A : Ambient cup Q) (C : Corner cup Q F H) {w : List Move} (h : Past cup Q w F) (hw : w.length ≤ 3)
    (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (hk1 : 1 ≤ k) (hl1 : 1 ≤ l) :
    k + l + w.length ≤ num cup Q F + 1 :=
  bd_all rows hk1 hl1 (le_four rows A C hr hs hl1)
    (le_four (P := Pᵒᵈ) rows A.dual (Corner.dual C) hs hr hk1) w hw P cup Q F H A C h r s hr hs

/-! ### The whole game -/

variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)]
  {Q : Finset P}

/-- **Spending the label bound.** After the charged moves `w` (at most three) the family `F` has a transversal of
`N - 1 + (3 - m)` points. -/
theorem game (A : Ambient cup Q) (hs : Slopes cup) (F : Finset (Finset P)) : ∀ w : List Move, w.length ≤ 3 →
    SixCups cup Q F → Past cup Q w F → Cov F (num cup Q F - 1 + (3 - w.length)) := by
  induction F using Finset.strongInduction with
  | H F ih =>
  intro w hw h6 past
  have B := A.ban
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact cov_empty _
  have h2 := two_le_num h6 hne
  rcases free_or_noFree h6 hne with hN | ⟨v, hv, hnum⟩
  swap
  · -- a free deletion
    rcases (del F v).eq_empty_or_nonempty with he | hne'
    · refine (Cov.of_del (v := v) (t := 0) ?_).mono (by omega)
      rw [he]
      exact cov_empty _
    · have := two_le_num (h6.mono del_subset) hne'
      exact (ih _ (del_ssubset hv) w hw (h6.mono del_subset) (past.mono del_subset)).of_del.mono (by omega)
  obtain ⟨x, hx, p, hp, _, _, hall⟩ := h6.exists_extremes hne
  have hmin : ∀ v ∈ pts F, x ≤ v := fun v hv => by
    obtain ⟨D, hD, h⟩ := mem_pts.1 hv
    exact (hall D hD v h).1
  have hmax : ∀ v ∈ pts F, v ≤ p := fun v hv => by
    obtain ⟨D, hD, h⟩ := mem_pts.1 hv
    exact (hall D hD v h).2
  have hxF := Side.starts_pts hx
  have hpF := Side.ends_pts hp
  rcases roof_or_corner A.rule hmin hmax with hc | ⟨H, hH, hxH, hHp, hc⟩
  · -- move a
    obtain ⟨q, y, hE⟩ := hN.moveA B hx hp hmin hmax hc
    have hw2 : w.length ≤ 2 := by
      by_contra h3
      exact noFour rows A (E := ⟨F, ∅, x, q, y, p⟩) past (by omega) (m := .a) (hE ∅)
    have hx1 : ∃ D ∈ F, x ∈ D := mem_pts.1 hxF
    have hss : del (del F x) p ⊂ F := lt_of_le_of_lt del_subset (del_ssubset hx1)
    have h6' : SixCups cup Q (del (del F x) p) := h6.mono hss.subset
    rcases hN.payA B hE with h | ⟨h, h1⟩ | h
    · rcases (del (del F x) p).eq_empty_or_nonempty with he | hne'
      · refine (Cov.of_del (v := x) (Cov.of_del (v := p) (t := 0) ?_)).mono (by omega)
        rw [he]
        exact cov_empty _
      · have := two_le_num h6' hne'
        exact (ih _ hss w hw h6' (past.mono hss.subset)).of_del.of_del.mono (by omega)
    · rcases (del (del F x) p).eq_empty_or_nonempty with he | hne'
      · refine (Cov.of_del (v := x) (Cov.of_del (v := p) (t := 0) ?_)).mono (by omega)
        rw [he]
        exact cov_empty _
      · have := two_le_num h6' hne'
        have h3 := ih _ hss (w ++ [.a]) (by simp; omega) h6'
          (past.snoc (E := ⟨F, del (del F x) p, x, q, y, p⟩) (m := .a) (hE _) h hss.subset Subset.rfl)
        rw [List.length_append, List.length_singleton] at h3
        exact h3.of_del.of_del.mono (by omega)
    · have hss' := del_ssubset hx1
      have h1 := num_mono (cup := cup) (Q := Q) hss'.subset
      have h3 := ih _ hss' (w ++ [.a]) (by simp; omega) (h6.mono hss'.subset)
        (past.snoc (E := ⟨F, del F x, x, q, y, p⟩) (m := .a) (hE _) h hss'.subset Subset.rfl)
      rw [List.length_append, List.length_singleton] at h3
      exact h3.of_del.mono (by omega)
  · -- a corner
    have hss := del_ssubset (mem_pts.1 hH)
    have h1 := num_mono (cup := cup) (Q := Q) hss.subset
    rcases (left F H).eq_empty_or_nonempty with hl | hl
    · -- move b
      obtain ⟨x', y, p', hE⟩ := hN.moveB B hH hc ⟨x, hxF, hxH⟩ hl
      have hw2 : w.length ≤ 2 := by
        by_contra h3
        exact noFour rows A past (by omega) (m := .b) hE
      have h3 := ih _ hss (w ++ [.b]) (by simp; omega) (h6.mono hss.subset)
        (past.snoc (E := ⟨F, del F H, x', H, y, p'⟩) (m := .b) hE trivial hss.subset Subset.rfl)
      rw [List.length_append, List.length_singleton] at h3
      exact h3.of_del.mono (by omega)
    rcases (right F H).eq_empty_or_nonempty with hr | hr
    · -- move c
      obtain ⟨x', q, p', hE⟩ := hN.moveC B hH hc ⟨p, hpF, hHp hpF⟩ hr
      have hw2 : w.length ≤ 2 := by
        by_contra h3
        exact noFour rows A past (by omega) (m := .c) hE
      have h3 := ih _ hss (w ++ [.c]) (by simp; omega) (h6.mono hss.subset)
        (past.snoc (E := ⟨F, del F H, x', q, H, p'⟩) (m := .c) hE trivial hss.subset Subset.rfl)
      rw [List.length_append, List.length_singleton] at h3
      exact h3.of_del.mono (by omega)
    -- the genuine split
    have C : Corner cup Q F H := ⟨h6, hN.stuck, hH, hc, hl, hr⟩
    have hD : ∀ D ∈ F, D.Nonempty := fun D hD => card_pos.1 (by rw [(h6 D hD).2.2]; norm_num)
    obtain ⟨k, hk, hk'⟩ := exists_min_cov (F := left F H) fun D h => hD D (mem_left.1 h).1
    obtain ⟨l, hl0, hl'⟩ := exists_min_cov (F := right F H) fun D h => hD D (mem_right.1 h).1
    have pos : ∀ {G : Finset (Finset P)} {j : ℕ}, G.Nonempty → Cov G j → 1 ≤ j := by
      rintro G j ⟨D, hD⟩ ⟨T, h1, h2⟩
      obtain ⟨v, _, hv⟩ := h2 D hD
      exact (card_pos.2 ⟨v, hv⟩).trans_le h1
    obtain ⟨r, hr'⟩ := C.exists_paths A hs hk'
    obtain ⟨s, hs'⟩ := C.exists_paths_right A hs hl'
    have h3 := split_bound rows A C past hw hr' hs' (pos hl hk) (pos hr hl0)
    exact (Cov.of_del (v := H) (hk.union hl0 (corner_sides B h6 hH hc))).mono (by omega)

/-- **The theorem.** `Q` has no 6-cap and no convex 7-gon, its signs come from slopes: 22 points meet all 6-cups, provided that the
153 rows are excluded. -/
theorem cover_22 (A : Ambient cup Q) (hs : Slopes cup) :
    ∃ T : Finset P, #T ≤ 22 ∧ ∀ D ⊆ Q, IsCup cup D → #D = 6 → ∃ v ∈ D, v ∈ T := by
  have h6 : SixCups cup Q (allSix cup Q) := sixCups_allSix
  have h1 : num cup Q (allSix cup Q) ≤ 20 := h6.numLabels_le A.ban
  obtain ⟨T, hT, hm⟩ := (game rows A hs _ [] (by simp) h6 (Past.nil _)).mono (t := 22) (by simp; omega)
  exact ⟨T, hT, fun D hD hc h => hm D (mem_allSix.2 ⟨hD, hc, h⟩)⟩

end Table

/-! ### Signs of points of the plane -/

/-- The four-point rule for the signs of points with different abscissae, no three on a line. -/
theorem planar_rule {n : ℕ} {cup : Fin n → Fin n → Fin n → Prop} (hp : Planar cup) : FourPointRule cup := by
  obtain ⟨t, h, ht, hc⟩ := hp
  let σ : Fin n → Fin n → ℝ := fun i j => (h j - h i) / (t j - t i)
  have pos : ∀ {i j}, i < j → 0 < t j - t i := fun hij => sub_pos.2 (ht hij)
  have e1 : ∀ i j k, i < j → j < k → (cup i j k ↔ σ i j < σ j k) := fun i j k hij hjk => by
    rw [(hc i j k hij hjk).2, div_lt_div_iff₀ (pos hij) (pos hjk)]
  have e2 : ∀ i j k, i < j → j < k → (cup i j k ↔ σ i j < σ i k) := fun i j k hij hjk => by
    rw [(hc i j k hij hjk).2, div_lt_div_iff₀ (pos hij) (pos (hij.trans hjk))]
    constructor <;> intro h <;> linarith
  have e3 : ∀ i j k, i < j → j < k → (cup i j k ↔ σ i k < σ j k) := fun i j k hij hjk => by
    rw [(hc i j k hij hjk).2, div_lt_div_iff₀ (pos (hij.trans hjk)) (pos hjk)]
    constructor <;> intro h <;> linarith
  intro a b c d hab hbc hcd
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e2 a b c hab hbc, e2 a b d hab hbd, e2 a c d hac hcd]
    rintro ⟨h1, h2, h3⟩
    linarith
  · rw [e2 a b c hab hbc, e2 a b d hab hbd, e2 a c d hac hcd]
    rintro ⟨h1, h2, h3⟩
    linarith
  · rw [e1 a b c hab hbc, e1 a b d hab hbd, e2 b c d hbc hcd]
    rintro ⟨h1, h2, h3⟩
    linarith
  · rw [e1 a b c hab hbc, e1 a b d hab hbd, e2 b c d hbc hcd]
    rintro ⟨h1, h2, h3⟩
    linarith
  · rw [e3 a b c hab hbc, e1 a c d hac hcd, e1 b c d hbc hcd]
    rintro ⟨h1, h2, h3⟩
    linarith
  · rw [e3 a b c hab hbc, e1 a c d hac hcd, e1 b c d hbc hcd]
    rintro ⟨h1, h2, h3⟩
    linarith
  · rw [e3 a b d hab hbd, e3 a c d hac hcd, e3 b c d hbc hcd]
    rintro ⟨h1, h2, h3⟩
    linarith
  · rw [e3 a b d hab hbd, e3 a c d hac hcd, e3 b c d hbc hcd]
    rintro ⟨h1, h2, h3⟩
    linarith

/-- **The 22-point theorem**, provided that the 153 rows are excluded. -/
theorem transversal_22 (rows : ∀ R ∈ shapes, Excluded R) {n : ℕ} (cup : Fin n → Fin n → Fin n → Prop) (hp : Planar cup)
    (h6 : NoCup (col cup false) 6 univ) (h7 : NoSeven cup univ) :
    ∃ T : Finset (Fin n), #T ≤ 22 ∧ ∀ A : Finset (Fin n), IsCup cup A → #A = 6 → ∃ t ∈ A, t ∈ T := by
  classical
  have A : Ambient cup univ := ⟨planar_rule hp, fun B hB hc => h6 B hB (isCap_col.2 hc), h7⟩
  obtain ⟨T, hT, h⟩ := cover_22 rows A (slopes_of_planar hp)
  exact ⟨T, hT, fun D hD h6 => h D (subset_univ _) hD h6⟩

/-- 68 points contain a convex 7-gon, provided that the 153 rows are excluded and the 62 formulas for the kept points are
unsatisfiable. -/
theorem sixtyEight_of_rows (rows : ∀ R ∈ shapes, Excluded R) (hk : ∀ x ∈ kept, x.IsUnsat) :
    ∀ S : Finset (ℝ × ℝ), 68 ≤ #S →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}) →
      ∃ T ⊆ S, #T = 7 ∧ ConvexIndependent ℝ ((↑) : T → ℝ × ℝ) :=
  sixtyEight_from_transversal (fun cup hp h6 h7 => transversal_22 rows cup hp h6 h7) hk

end Heptagon.Cover22

