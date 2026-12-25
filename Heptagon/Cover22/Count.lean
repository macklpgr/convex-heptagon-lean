/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.Moves
public import Heptagon.Cover22.Sorting

/-!
# Counting labels of a selection of paths

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

* `Past.nil`, `Past.mono`, `Past.snoc`, `Past.pick`, `Past.flip`: the chain of charged moves.
* `numSel_le_num`: the labels of a selection are labels of the family.
* `drop_left`, `drop_right`: flag d. If a selection with one path less has at least `n` labels and the selection has at most `n`,
  both labels of the path occur twice.
* `cycle_or_forest`: the graph of start and end labels on at most four paths has a double edge, or is a cycle of length four, or
  is a forest: at least one label more than there are paths.
-/

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P]

/-! ### The chain of charged moves -/

/-- Reading from right to left exchanges the moves b and c. -/
def Move.flip : Move → Move
  | .a => .a
  | .b => .c
  | .c => .b

/-- Reading from right to left exchanges the two kinds of witnesses. -/
def Inc.flip : Inc → Inc
  | .none => .none
  | .endsAt => .startsAt
  | .startsAt => .endsAt

section Chain

variable {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F F' : Finset (Finset P)}
  {w : List Move}

theorem flip_base {m : Move} {E : Event P} (h : E.Base cup Q m) :
    Event.Base (P := Pᵒᵈ) (rev cup) Q m.flip E.flip := by
  cases m with
  | a => exact EventA.dual h
  | b => exact h
  | c => exact h

def Past.nil (F : Finset (Finset P)) : Past cup Q [] F where
  ev := fun i => absurd i.2 (Nat.not_lt_zero _)
  base := fun i => absurd i.2 (Nat.not_lt_zero _)
  after := fun i => absurd i.2 (Nat.not_lt_zero _)
  chrono := fun i => absurd i.2 (Nat.not_lt_zero _)
  now := fun i => absurd i.2 (Nat.not_lt_zero _)

def Past.mono (h : Past cup Q w F) (hF : F' ⊆ F) : Past cup Q w F' where
  ev := h.ev
  base := h.base
  after := h.after
  chrono := h.chrono
  now := fun i => hF.trans (h.now i)

theorem get_snoc_lt {m : Move} (i : Fin (w ++ [m]).length) (hi : i.1 < w.length) :
    (w ++ [m]).get i = w.get ⟨i.1, hi⟩ := by
  rw [List.get_eq_getElem, List.get_eq_getElem]
  exact List.getElem_append_left hi

theorem get_snoc_ge {m : Move} (i : Fin (w ++ [m]).length) (hi : ¬ i.1 < w.length) : (w ++ [m]).get i = m := by
  rw [List.get_eq_getElem, List.getElem_append_right (not_lt.1 hi)]
  simp

/-- One more charged move `E` of the kind `m`. -/
def Past.snoc {E : Event P} (h : Past cup Q w E.F) {m : Move} (hb : E.Base cup Q m) (ha : E.After cup Q m)
    (hs : E.G ⊆ E.F) (hF : F' ⊆ E.G) : Past cup Q (w ++ [m]) F' where
  ev := fun i => if hi : i.1 < w.length then h.ev ⟨i.1, hi⟩ else E
  base := fun i => by
    by_cases hi : i.1 < w.length
    · rw [dite_eq_left hi, get_snoc_lt i hi]
      exact h.base _
    · rw [dite_eq_right hi, get_snoc_ge i hi]
      exact hb
  after := fun i => by
    by_cases hi : i.1 < w.length
    · rw [dite_eq_left hi, get_snoc_lt i hi]
      exact h.after _
    · rw [dite_eq_right hi, get_snoc_ge i hi]
      exact ha
  chrono := fun i j hij => by
    have hj : j.1 < w.length + 1 := by simpa using j.2
    have hij' : i.1 < j.1 := hij
    have hi : i.1 < w.length := by omega
    rw [dite_eq_left hi]
    by_cases hj : j.1 < w.length
    · rw [dite_eq_left hj]
      exact h.chrono _ _ hij
    · rw [dite_eq_right hj]
      exact h.now _
  now := fun i => by
    by_cases hi : i.1 < w.length
    · rw [dite_eq_left hi]
      exact hF.trans (hs.trans (h.now _))
    · rw [dite_eq_right hi]
      exact hF

/-- One earlier event is enough. -/
def Past.pick (h : Past cup Q w F) (i : Fin w.length) : Past cup Q [w.get i] F where
  ev := fun _ => h.ev i
  base := fun j => by
    have : [w.get i].get j = w.get i := by
      obtain ⟨j, hj⟩ := j
      simp at hj
      subst hj
      rfl
    rw [this]
    exact h.base i
  after := fun j => by
    have : [w.get i].get j = w.get i := by
      obtain ⟨j, hj⟩ := j
      simp at hj
      subst hj
      rfl
    rw [this]
    exact h.after i
  chrono := fun j k hjk => by
    exfalso
    have h1 := j.2
    have h2 := k.2
    have h3 : j.1 < k.1 := hjk
    simp only [List.length_singleton] at h1 h2
    omega
  now := fun _ => h.now i

theorem Past.pick' (h : Past cup Q w F) {m : Move} (hm : m ∈ w) : Nonempty (Past cup Q [m] F) := by
  obtain ⟨i, rfl⟩ := List.get_of_mem hm
  exact ⟨h.pick i⟩

/-- A chain without a move a, read from right to left. -/
def Past.flip (h : Past cup Q w F) (hw : Move.a ∉ w) : Past (P := Pᵒᵈ) (rev cup) Q (w.map Move.flip) F where
  ev := fun i => (h.ev (i.cast (List.length_map ..))).flip
  base := fun i => by
    have e : (w.map Move.flip).get i = (w.get (i.cast (List.length_map ..))).flip := by simp
    rw [e]
    exact flip_base (h.base _)
  after := fun i => by
    have e : (w.map Move.flip).get i = (w.get (i.cast (List.length_map ..))).flip := by simp
    have n : w.get (i.cast (List.length_map ..)) ≠ .a := fun e => hw (e ▸ List.get_mem _ _)
    rw [e]
    revert n
    generalize w.get (i.cast (List.length_map ..)) = m
    intro n
    cases m with
    | a => exact absurd rfl n
    | b => trivial
    | c => trivial
  chrono := fun i j hij => h.chrono _ _ hij
  now := fun i => h.now _

end Chain

/-! ### Lists of labels -/

theorem ofFn_perm {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (j : Fin (n + 1)) :
    (List.ofFn f).Perm (f j :: List.ofFn fun i => f (j.succAbove i)) := by
  have h := Equiv.Perm.ofFn_comp_perm (Fin.cycleRange j).symm f
  rw [List.ofFn_succ] at h
  simpa using h.symm

theorem drop_one {S S' E E' : List (ℕ × ℕ)} {x y : ℕ × ℕ} {n : ℕ} (hS : S.Perm (x :: S')) (hE : E.Perm (y :: E'))
    (h : n ≤ #S'.toFinset + #E'.toFinset) : n ≤ #S.toFinset + #E.toFinset ∧
      (#S.toFinset + #E.toFinset ≤ n → 2 ≤ S.count x ∧ 2 ≤ E.count y) := by
  have a1 : S.toFinset = insert x S'.toFinset := by
    rw [List.toFinset_eq_of_perm _ _ hS, List.toFinset_cons]
  have b1 : E.toFinset = insert y E'.toFinset := by
    rw [List.toFinset_eq_of_perm _ _ hE, List.toFinset_cons]
  have a2 := card_le_card (subset_insert x S'.toFinset)
  have b2 := card_le_card (subset_insert y E'.toFinset)
  rw [a1, b1]
  refine ⟨by omega, fun hle => ?_⟩
  have hx : x ∈ S' := by
    by_contra hx
    have := card_insert_of_notMem (mt List.mem_toFinset.1 hx)
    omega
  have hy : y ∈ E' := by
    by_contra hy
    have := card_insert_of_notMem (mt List.mem_toFinset.1 hy)
    omega
  have h1 := List.count_pos_iff.2 hx
  have h2 := List.count_pos_iff.2 hy
  rw [hS.count_eq, hE.count_eq, List.count_cons_self, List.count_cons_self]
  omega

theorem toFinset_ofFn {n : ℕ} (f : Fin n → ℕ × ℕ) : (List.ofFn f).toFinset = univ.image f := by
  ext x
  simp

/-- **Cycles and forests.** The bipartite graph with the edges `f j, g j` for `j < k ≤ 4`. -/
theorem cycle_or_forest {k : ℕ} (h1 : 1 ≤ k) (h4 : k ≤ 4) (f g : Fin k → ℕ × ℕ) :
    k + 1 ≤ #(univ.image f) + #(univ.image g) ∨ (∃ i j, i < j ∧ f i = f j ∧ g i = g j) ∨
      (k = 4 ∧ Twice f g ∧ #(univ.image f) = 2 ∧ #(univ.image g) = 2) := by
  by_cases hk : k + 1 ≤ #(univ.image f) + #(univ.image g)
  · exact Or.inl hk
  refine Or.inr ?_
  by_cases hc : ∃ i j, i < j ∧ f i = f j ∧ g i = g j
  · exact Or.inl hc
  refine Or.inr ?_
  have hinj : ∀ i j, f i = f j → g i = g j → i = j := by
    intro i j h1 h2
    rcases lt_trichotomy i j with h | h | h
    · exact absurd ⟨i, j, h, h1, h2⟩ hc
    · exact h
    · exact absurd ⟨j, i, h, h1.symm, h2.symm⟩ hc
  have hle : k ≤ #(univ.image f) * #(univ.image g) := by
    rw [← card_product]
    calc k = #(univ : Finset (Fin k)) := by simp
      _ ≤ _ := card_le_card_of_injOn (fun i => (f i, g i))
        (fun i _ => mem_coe.2 (mem_product.2 ⟨mem_image_of_mem f (mem_univ i), mem_image_of_mem g (mem_univ i)⟩))
        (fun i _ j _ h => hinj i j (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hs : 1 ≤ #(univ.image f) := card_pos.2 ⟨_, mem_image_of_mem f (mem_univ ⟨0, h1⟩)⟩
  have ht : 1 ≤ #(univ.image g) := card_pos.2 ⟨_, mem_image_of_mem g (mem_univ ⟨0, h1⟩)⟩
  obtain ⟨rfl, hf2, hg2⟩ : k = 4 ∧ #(univ.image f) = 2 ∧ #(univ.image g) = 2 := by
    generalize #(univ.image f) = s at *
    generalize #(univ.image g) = t at *
    have hs3 : s ≤ 3 := by omega
    have ht3 : t ≤ 3 := by omega
    interval_cases s <;> interval_cases t <;> omega
  -- every label occurs exactly twice
  have key : ∀ f g : Fin 4 → ℕ × ℕ, (∀ i j, f i = f j → g i = g j → i = j) → #(univ.image f) = 2 →
      #(univ.image g) = 2 → ∀ j, (List.ofFn f).count (f j) = 2 := by
    intro f g hinj hf hg j
    have hfib : ∀ x, #(univ.filter fun i => f i = x) ≤ 2 := fun x => by
      rw [← hg]
      refine card_le_card_of_injOn g (fun i _ => mem_coe.2 (mem_image_of_mem g (mem_univ i))) fun i hi j hj h => ?_
      have h1 := (mem_filter.1 (mem_coe.1 hi)).2
      have h2 := (mem_filter.1 (mem_coe.1 hj)).2
      exact hinj i j (h1.trans h2.symm) h
    have hsum := card_eq_sum_card_image f univ
    rw [← add_sum_erase _ _ (mem_image_of_mem f (mem_univ j))] at hsum
    have h2 := sum_le_card_nsmul ((univ.image f).erase (f j)) (fun x => #(univ.filter fun i => f i = x)) 2
      fun x _ => hfib x
    rw [card_erase_of_mem (mem_image_of_mem f (mem_univ j)), hf] at h2
    have h3 := hfib (f j)
    rw [List.count_ofFn]
    simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hsum h2
    omega
  exact ⟨rfl, ⟨key f g hinj hf2 hg2, key g f (fun i j h1 h2 => hinj i j h2 h1) hg2 hf2⟩, hf2, hg2⟩

/-- Two paths with the same labels. -/
theorem twice_two {f g : Fin 2 → ℕ × ℕ} (hf : f 0 = f 1) (hg : g 0 = g 1) : Twice f g := by
  constructor <;> intro j <;> fin_cases j <;> simp [List.ofFn_succ, hf, hg]

/-! ### Selections -/

section Sel

variable {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)} {H : P}
  {k l : ℕ} {inc : Inc} {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P} {t : Fin 6 → P}

theorem starts_left : starts (left F H) ⊆ starts F := starts_mono (filter_subset _ _)
theorem ends_left : ends (left F H) ⊆ ends F := ends_mono (filter_subset _ _)
theorem starts_right : starts (right F H) ⊆ starts F := starts_mono (filter_subset _ _)
theorem ends_right : ends (right F H) ⊆ ends F := ends_mono (filter_subset _ _)

theorem mem_ends_left_dual {x : P} : x ∈ ends (P := Pᵒᵈ) (left (P := Pᵒᵈ) F H) ↔ x ∈ starts (right F H) :=
  (Iff.of_eq (congrArg (fun G : Finset (Finset Pᵒᵈ) => x ∈ ends (P := Pᵒᵈ) G) left_dual)).trans mem_ends_dual

theorem mem_starts_left_dual {x : P} : x ∈ starts (P := Pᵒᵈ) (left (P := Pᵒᵈ) F H) ↔ x ∈ ends (right F H) :=
  (Iff.of_eq (congrArg (fun G : Finset (Finset Pᵒᵈ) => x ∈ starts (P := Pᵒᵈ) G) left_dual)).trans mem_starts_dual

theorem Paths.start_right (h : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (j : Fin l) : s j 5 ∈ starts (right F H) :=
  (mem_ends_left_dual (P := P)).1 (h.six j).last

theorem Paths.end_right (h : Paths (P := Pᵒᵈ) (rev cup) Q F H s) (j : Fin l) : s j 0 ∈ ends (right F H) :=
  (mem_starts_left_dual (P := P)).1 (h.six j).start

/-- The labels of selected ends are labels of the live family. -/
theorem numSel_le_num (hr : Paths cup Q F H r) (hs : Paths (P := Pᵒᵈ) (rev cup) Q F H s)
    (h1 : inc = .endsAt → Wit cup F H t) (h2 : inc = .startsAt → Wit (P := Pᵒᵈ) (rev cup) F H t) :
    numSel cup Q inc r s t ≤ num cup Q F := by
  refine Nat.add_le_add (card_le_card fun x hx => ?_) (card_le_card fun x hx => ?_)
  · rw [List.mem_toFinset, startLabels.eq_def, List.mem_append, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hx
    rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | hx
    · exact mem_image_of_mem _ (starts_left (hr.six j).start)
    · exact mem_image_of_mem _ (starts_right (hs.start_right j))
    · cases inc with
      | none => simp at hx
      | endsAt =>
        rw [List.mem_singleton.1 hx]
        exact mem_image_of_mem _ (h1 rfl).six.start
      | startsAt =>
        rw [List.mem_singleton.1 hx]
        exact mem_image_of_mem _ ((mem_ends_dual (P := P)).1 (h2 rfl).six.last)
  · rw [List.mem_toFinset, endLabels.eq_def, List.mem_append, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hx
    rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | hx
    · exact mem_image_of_mem _ (ends_left (hr.six j).last)
    · exact mem_image_of_mem _ (ends_right (hs.end_right j))
    · cases inc with
      | none => simp at hx
      | endsAt =>
        rw [List.mem_singleton.1 hx]
        exact mem_image_of_mem _ (h1 rfl).six.last
      | startsAt =>
        rw [List.mem_singleton.1 hx]
        exact mem_image_of_mem _ ((mem_starts_dual (P := P)).1 (h2 rfl).six.start)

theorem two_le_numSel (hk : 0 < k) : 2 ≤ numSel cup Q inc r s t := by
  have h1 : 0 < #(startLabels cup Q inc r s t).toFinset := card_pos.2 ⟨lab cup Q (r ⟨0, hk⟩ 0), by
    rw [List.mem_toFinset, startLabels.eq_def, List.mem_append, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inl ⟨_, rfl⟩)⟩
  have h2 : 0 < #(endLabels cup Q inc r s t).toFinset := card_pos.2 ⟨labR cup Q (r ⟨0, hk⟩ 5), by
    rw [List.mem_toFinset, endLabels.eq_def, List.mem_append, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inl ⟨_, rfl⟩)⟩
  unfold numSel
  omega

/-- Flag d, a path on the left is dropped. -/
theorem drop_left {n : ℕ} {r : Fin (k + 1) → Fin 6 → P} (j : Fin (k + 1))
    (h : n ≤ numSel cup Q inc (fun i => r (j.succAbove i)) s t) : n ≤ numSel cup Q inc r s t ∧
      (numSel cup Q inc r s t ≤ n → 2 ≤ (startLabels cup Q inc r s t).count (lab cup Q (r j 0)) ∧
        2 ≤ (endLabels cup Q inc r s t).count (labR cup Q (r j 5))) := by
  refine drop_one (S' := startLabels cup Q inc (fun i => r (j.succAbove i)) s t)
    (E' := endLabels cup Q inc (fun i => r (j.succAbove i)) s t) ?_ ?_ h
  · exact ((ofFn_perm (fun j => lab cup Q (r j 0)) j).append_right _).append_right _
  · exact ((ofFn_perm (fun j => labR cup Q (r j 5)) j).append_right _).append_right _

/-- Flag d, a path on the right is dropped. -/
theorem drop_right {n : ℕ} {s : Fin (l + 1) → Fin 6 → P} (j : Fin (l + 1))
    (h : n ≤ numSel cup Q inc r (fun i => s (j.succAbove i)) t) : n ≤ numSel cup Q inc r s t ∧
      (numSel cup Q inc r s t ≤ n → 2 ≤ (startLabels cup Q inc r s t).count (lab cup Q (s j 5)) ∧
        2 ≤ (endLabels cup Q inc r s t).count (labR cup Q (s j 0))) := by
  refine drop_one (S' := startLabels cup Q inc r (fun i => s (j.succAbove i)) t)
    (E' := endLabels cup Q inc r (fun i => s (j.succAbove i)) t) ?_ ?_ h
  · exact (((ofFn_perm (fun j => lab cup Q (s j 5)) j).append_left _).trans List.perm_middle).append_right _
  · exact (((ofFn_perm (fun j => labR cup Q (s j 0)) j).append_left _).trans List.perm_middle).append_right _

/-- The labels of the left paths, and those of the right paths. -/
theorem numSel_none : numSel cup Q .none r s t =
    #((univ.image fun j => lab cup Q (r j 0)) ∪ univ.image fun j => lab cup Q (s j 5)) +
      #((univ.image fun j => labR cup Q (r j 5)) ∪ univ.image fun j => labR cup Q (s j 0)) := by
  simp only [numSel, startLabels, endLabels, List.append_nil, List.toFinset_append, toFinset_ofFn]

/-- The selection read from right to left. -/
theorem numSel_dual : numSel (P := Pᵒᵈ) (rev cup) Q inc.flip s r t = numSel cup Q inc r s t := by
  have h1 : (startLabels (P := Pᵒᵈ) (rev cup) Q inc.flip s r t).toFinset = (endLabels cup Q inc r s t).toFinset := by
    have : (startLabels (P := Pᵒᵈ) (rev cup) Q inc.flip s r t).Perm (endLabels cup Q inc r s t) := by
      cases inc <;> exact List.perm_append_comm.append_right _
    exact List.toFinset_eq_of_perm _ _ this
  have h2 : (endLabels (P := Pᵒᵈ) (rev cup) Q inc.flip s r t).toFinset = (startLabels cup Q inc r s t).toFinset := by
    have : (endLabels (P := Pᵒᵈ) (rev cup) Q inc.flip s r t).Perm (startLabels cup Q inc r s t) := by
      cases inc <;> exact List.perm_append_comm.append_right _
    exact List.toFinset_eq_of_perm _ _ this
  unfold numSel
  rw [h1, h2, Nat.add_comm]

end Sel

end Heptagon.Cover22
