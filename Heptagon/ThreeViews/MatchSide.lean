/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.Interface

/-!
# Final pairs before a point: facts on edges, matching, sorting

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769), the two matching lemmas.

`PairSide cup Q H Pn En L`: `L` are the live points before `H`, `Pn` ("P") the penultimate points and `En` ("E") the ends of 6-cups before `H`. The only
input besides the definition is `turn`: a live pair `x < y` with `x, y, H` negative starts a 5-cap. `exists_match`: if `k - 1` points don't meet
all 6-cups before `H`, there are `k` disjoint final pairs, sorted by both coordinates. For the points after `H` read from right to left.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22 FourCap

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {H : P}

/-! ### Facts on edges -/

/-- An edge that starts a 5-cap: every turn into it is a cup. -/
theorem cup_of_rkE (B : Ban cup Q) {h x y : P} (h4 : 4 ≤ rkE cup Q x y) (hh : h ∈ Q) (hhx : h < x) : cup h x y := by
  by_contra hc
  obtain ⟨hx, hy, hxy⟩ := rkE_mem (cup := cup) (Q := Q) (x := x) (y := y) (by omega)
  have h1 := rkE_step B.rule hh hx hy hhx hxy hc
  have h2 := rkE_le B h x
  omega

variable (cup Q H) in
/-- What the clauses use about the points before `H`. -/
structure PairSide (Pn En L : P → Prop) : Prop where
  memH : H ∈ Q
  mem : ∀ x, L x → x ∈ Q ∧ x < H
  turn : ∀ x y, L x → L y → x < y → ¬ cup x y H → 4 ≤ rkE cup Q x y
  pn : ∀ p, Pn p → L p ∧ (∃ d, 4 ≤ rk cup Q d p) ∧ ∃ e, 4 ≤ rkE cup Q p e
  en : ∀ e, En e → L e ∧ IsEn cup Q e

namespace PairSide

variable {Pn En L : P → Prop} (B : Ban cup Q) (S : PairSide cup Q H Pn En L) {x y : P}

include B S

/-- `O₊ ≥ 2` for an edge that ends in `P`. -/
theorem two_le_rkO (hy : Pn y) (hx : x ∈ Q) (hxy : x < y) : 2 ≤ rkO cup Q x y := by
  obtain ⟨_, _, e, he⟩ := S.pn y hy
  obtain ⟨hyQ, heQ, hye⟩ := rkE_mem (cup := cup) (Q := Q) (x := y) (y := e) (by omega)
  have h1 := rkO_step B.rule hx hyQ heQ hxy hye (cup_of_rkE B he hx hxy)
  have h2 := one_le_rkO (cup := cup) hyQ heQ hye
  omega

/-- so `P` and `E` have no common point: no point of P ends a 6-cup. -/
theorem not_isEn (hx : Pn x) : ¬ IsEn cup Q x := fun h => by
  obtain ⟨_, _, e, he⟩ := S.pn x hx
  have := h.rk_le B (j := e)
  omega

/-- a 5-cup that ends at `x` becomes longer. -/
theorem extend (hx : Pn x) (h : 4 ≤ rkE cup Q x y) : 5 ≤ rk cup Q x y := by
  obtain ⟨_, ⟨d, hd⟩, _⟩ := S.pn x hx
  obtain ⟨hdQ, hxQ, hdx⟩ := rk_mem (c := cup) (Q := Q) (x := d) (y := x) (by omega)
  obtain ⟨_, hyQ, hxy⟩ := rkE_mem (cup := cup) (Q := Q) (x := x) (y := y) (by omega)
  have := rk_step B.rule hdQ hxQ hyQ hdx hxy (cup_of_rkE B h hdQ hdx)
  omega

/-- `I₊ ≤ 4` for an edge that ends in `P`. -/
theorem rk_le_pn (hy : Pn y) : rk cup Q x y ≤ 4 := by
  by_contra h
  exact S.not_isEn B hy ⟨x, by omega⟩

/-- `O₋ ≤ 3` for an edge inside `P`. -/
theorem rkE_le_pn (hx : Pn x) (hy : Pn y) : rkE cup Q x y ≤ 3 := by
  by_contra h
  have := S.extend B hx (y := y) (by omega)
  have := S.rk_le_pn B hy (x := x)
  omega

/-- for `x ∈ E` and `x < y < H` the triple `x, y, H` is a cup, as no 5-cap starts at `x`. -/
theorem cup_en (hx : En x) (hy : L y) (hxy : x < y) : cup x y H := by
  by_contra h
  have h1 := S.turn x y (S.en x hx).1 hy hxy h
  have h2 := (S.en x hx).2.rk_le B (j := y)
  omega

/-- For `x < y` in `P` the triple `x, y, H` is a cup. -/
theorem cup_pn (hx : Pn x) (hy : Pn y) (hxy : x < y) : cup x y H := by
  by_contra h
  have h1 := S.turn x y (S.pn x hx).1 (S.pn y hy).1 hxy h
  have h2 := S.rkE_le_pn B hx hy
  omega

/-- `I₊ ≤ 4` for an edge from `E` to a point before `H`. -/
theorem rk_le_en (hx : En x) (hy : L y) : rk cup Q x y ≤ 4 := by
  by_contra h
  have hxy := (rk_mem (c := cup) (Q := Q) (x := x) (y := y) (by omega)).2.2
  exact en_neg B (e := x) (p := y) (by omega) S.memH (S.mem y hy).2 (S.cup_en B hx hy hxy)

/-- if the triple with `H` is a cap, a 5-cup that ends at `i` gives `I₊ ≥ 5`. -/
theorem five_le (hx : Pn x ∨ En x) (hy : L y) (hxy : x < y) (h : ¬ cup x y H) : 5 ≤ rk cup Q x y := by
  rcases hx with hx | hx
  · exact S.extend B hx (S.turn x y (S.pn x hx).1 hy hxy h)
  · exact absurd (S.cup_en B hx hy hxy) h

/-- An edge that starts in `P` is the last edge of a 3-cap or of a 6-cup. -/
theorem leave_pn (hx : Pn x) (hy : y ∈ Q) (hxy : x < y) : 2 ≤ rk (neg cup) Q x y ∨ 5 ≤ rk cup Q x y := by
  obtain ⟨_, ⟨d, hd⟩, _⟩ := S.pn x hx
  obtain ⟨hdQ, hxQ, hdx⟩ := rk_mem (c := cup) (Q := Q) (x := d) (y := x) (by omega)
  by_cases h : cup d x y
  · have := rk_step B.rule hdQ hxQ hy hdx hxy h
    omega
  · have := rkD_step B.rule hdQ hxQ hy hdx hxy h
    have := one_le_rk (c := neg cup) hdQ hxQ hdx
    omega

/-- if the triple is a cup, `I₋ ≥ 2`. -/
theorem two_le (hx : Pn x ∨ En x) (hy : L y) (hxy : x < y) (h : cup x y H) : 2 ≤ rk (neg cup) Q x y := by
  rcases hx with hx | hx
  · exact (S.leave_pn B hx (S.mem y hy).1 hxy).resolve_right fun h5 => en_neg B h5 S.memH (S.mem y hy).2 h
  · exact (S.en x hx).2.two_le B (S.mem y hy).1 hxy

end PairSide

/-! ### The matching -/

/-- König's theorem, from Menger's: if `k - 1` points don't meet all members of `F`, there are `k` disjoint pairs. -/
theorem exists_pairs {A E : Finset P} (R : P → P → Prop) (hAE : Disjoint A E) {F : Finset (Finset P)}
    (hF : ∀ D ∈ F, ∃ x ∈ D, ∃ y ∈ D, x ∈ A ∧ y ∈ E ∧ R x y) {k : ℕ}
    (hc : ∀ T : Finset P, (∀ D ∈ F, ∃ v ∈ D, v ∈ T) → k ≤ #T) :
    ∃ A' ⊆ A, #A' = k ∧ ∃ f : P → P, (∀ x ∈ A', R x (f x)) ∧ ∀ x ∈ A', ∀ y ∈ A', f x = f y → x = y := by
  classical
  obtain ⟨A', hA', hk, f, len, h⟩ := menger (N := A ∪ E) R subset_union_left hAE (k := k) (fun X _ hXE => hc _ (fun D hD => by
    obtain ⟨x, hx, y, hy, hxA, hyE, hxy⟩ := hF D hD
    by_cases hxX : x ∈ X
    · exact ⟨y, hy, mem_union_right _ (mem_filter.2 ⟨mem_union_right _ hyE, fun h => disjoint_left.1 hXE h hyE, x, hxX, hxy⟩)⟩
    · exact ⟨x, hx, mem_union_left _ (mem_sdiff.2 ⟨hxA, hxX⟩)⟩))
  have len1 : ∀ x ∈ A', 1 ≤ len x := by
    intro x hx
    by_contra h0
    have h1 := (h x hx).2.1
    rw [show len x = 0 by omega] at h1
    exact disjoint_left.1 hAE (hA' hx) h1
  refine ⟨A', hA', hk, f, fun x hx => (h x hx).1 0 (len1 x hx), fun x hx y hy e => ?_⟩
  exact (h x hx).2.2 y hy 1 (len1 x hx) 1 (len1 y hy) e

/-- A relation that is closed downward in `i` and upward in `j` and contains a permutation contains the diagonal. -/
theorem diag {k : ℕ} {σ : Fin k → Fin k} (hσ : Function.Injective σ) {V : Fin k → Fin k → Prop} (hV : ∀ i, V i (σ i))
    (mono : ∀ i j i' j', i' ≤ i → j ≤ j' → V i j → V i' j') (i : Fin k) : V i i := by
  by_contra hn
  have h1 : ∀ a, i ≤ a → i < σ a := fun a ha => by
    by_contra h
    exact hn (mono a (σ a) i i ha (not_lt.1 h) (hV a))
  have h2 : #(Ici i) ≤ #(Ioi i) := card_le_card_of_injOn σ
    (fun a ha => mem_coe.2 (mem_Ioi.2 (h1 a (mem_Ici.1 (mem_coe.1 ha))))) hσ.injOn
  rw [Fin.card_Ici, Fin.card_Ioi] at h2
  have := i.isLt
  omega

/-- The same, closed upward in `i` and downward in `j`. -/
theorem diag' {k : ℕ} {σ : Fin k → Fin k} (hσ : Function.Injective σ) {V : Fin k → Fin k → Prop} (hV : ∀ i, V i (σ i))
    (mono : ∀ i j i' j', i ≤ i' → j' ≤ j → V i j → V i' j') (i : Fin k) : V i i := by
  have h := diag (σ := fun a => (σ a.rev).rev) (fun a b h => Fin.rev_injective (hσ (Fin.rev_injective h)))
    (V := fun a b => V a.rev b.rev) (fun a => by simpa using hV a.rev)
    (fun i j i' j' h1 h2 h3 => mono _ _ _ _ (Fin.rev_le_rev.2 h1) (Fin.rev_le_rev.2 h2) h3) i.rev
  simpa using h

section Match

variable (cup H) in
/-- `k` disjoint final pairs `p i, e i` before `H`, sorted by both coordinates, with a 5-cup `w 0, …, w 3, p 0`. -/
structure Sorted (Pn En L : P → Prop) (k : ℕ) (p e w : ℕ → P) : Prop where
  pn : ∀ i < k, Pn (p i)
  en : ∀ i < k, En (e i)
  p_lt : ∀ i j, i < j → j < k → p i < p j
  e_lt : ∀ i j, i < j → j < k → e i < e j
  pe : ∀ i j, i ≤ j → j < k → p i < e j
  neg : ∀ i j, j ≤ i → i < k → p i < e j → ¬ cup (p i) (e j) H
  w_live : ∀ i < 4, L (w i)
  w_lt : ∀ i j, i < j → j < 4 → w i < w j
  w_p : ∀ i < 4, w i < p 0
  w_cup : ∀ i j h, i < j → j < h → h < 4 → cup (w i) (w j) (w h)
  w_cup' : ∀ i j, i < j → j < 4 → cup (w i) (w j) (p 0)

variable (X : Finset P)

/-- Live points before `H`. -/
def Live (H : P) (x : P) : Prop := x ∈ X ∧ x < H

variable (cup H) in
/-- Penultimate points of the 6-cups of `X` before `H`. -/
def Pen (x : P) : Prop := ∃ D ∈ allSix cup X, (∀ d ∈ D, d < H) ∧ ∃ y, Tail D x y

variable (cup H) in
/-- Ends of the 6-cups of `X` before `H`. -/
def End (y : P) : Prop := ∃ D ∈ allSix cup X, (∀ d ∈ D, d < H) ∧ ∃ x, Tail D x y

variable {X}

/-- `PairSide` holds as soon as negative turns to `H` start 5-caps. -/
theorem side_of (B : Ban cup Q) (hX : X ⊆ Q) (hH : H ∈ Q)
    (turn : ∀ x ∈ X, ∀ y ∈ X, x < y → y < H → ¬ cup x y H → 4 ≤ rkE cup Q x y) :
    PairSide cup Q H (Pen cup H X) (End cup H X) (Live X H) where
  memH := hH
  mem := fun x hx => ⟨hX hx.1, hx.2⟩
  turn := fun x y hx hy hxy h => turn x hx.1 y hy.1 hxy hy.2 h
  pn := by
    rintro p ⟨D, hD, hDH, e, hT⟩
    obtain ⟨hDX, hc, hn⟩ := mem_allSix.1 hD
    obtain ⟨d, hd⟩ := hT.prev (by omega)
    have h5 : 5 ≤ rk cup Q p e := le_rk ⟨D, hDX.trans hX, hc, hn, hT⟩
    refine ⟨⟨hDX hT.1, hDH p hT.1⟩, ⟨d, le_rk ⟨D.erase e, (erase_subset _ _).trans (hDX.trans hX), hc.mono (erase_subset _ _), ?_, hd⟩⟩,
      e, turn p (hDX hT.1) e (hDX hT.2.1) hT.2.2.1 (hDH e hT.2.1) (en_neg B h5 hH (hDH e hT.2.1))⟩
    rw [card_erase_of_mem hT.2.1, hn]
  en := by
    rintro e ⟨D, hD, hDH, p, hT⟩
    obtain ⟨hDX, hc, hn⟩ := mem_allSix.1 hD
    exact ⟨⟨hDX hT.2.1, hDH e hT.2.1⟩, p, le_rk ⟨D, hDX.trans hX, hc, hn, hT⟩⟩

/-- **The sorted matching.** -/
theorem exists_match [Fintype P] (B : Ban cup Q) (hX : X ⊆ Q) (S : PairSide cup Q H (Pen cup H X) (End cup H X) (Live X H)) {k : ℕ}
    (hk : 1 ≤ k) (hc : ∀ T : Finset P, (∀ D ∈ cupsBefore cup X H, ∃ v ∈ D, v ∈ T) → k ≤ #T) :
    ∃ p e w : ℕ → P, Sorted cup H (Pen cup H X) (End cup H X) (Live X H) k p e w := by
  classical
  have hr := B.rule
  let R : P → P → Prop := fun x y => Pen cup H X x ∧ End cup H X y ∧ x < y ∧ ¬ cup x y H
  obtain ⟨A', hA', hk', f, hf, hinj⟩ := exists_pairs (A := univ.filter (Pen cup H X)) (E := univ.filter (End cup H X)) R
    (disjoint_filter.2 fun x _ h1 h2 => S.not_isEn B h1 (S.en x h2).2) (F := cupsBefore cup X H) (fun D hD => by
      obtain ⟨hD1, hD2⟩ := mem_filter.1 hD
      obtain ⟨hDX, hcup, hn⟩ := mem_allSix.1 hD1
      obtain ⟨x, y, hT⟩ := exists_tail (A := D) (by omega)
      have h1 : Pen cup H X x := ⟨D, hD1, hD2, y, hT⟩
      have h2 : End cup H X y := ⟨D, hD1, hD2, x, hT⟩
      have h5 : 5 ≤ rk cup Q x y := le_rk ⟨D, hDX.trans hX, hcup, hn, hT⟩
      exact ⟨x, hT.1, y, hT.2.1, mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, h1, h2, hT.2.2.1,
        en_neg B h5 S.memH (hD2 y hT.2.1)⟩) hc
  have hfi : Set.InjOn f A' := fun x hx y hy h => hinj x hx y hy h
  have hk2 : #(A'.image f) = k := by rw [card_image_of_injOn hfi, hk']
  let p := A'.orderEmbOfFin hk'
  let e := (A'.image f).orderEmbOfFin hk2
  have hp : ∀ i, p i ∈ A' := fun i => orderEmbOfFin_mem _ hk' i
  have hσ : ∀ i, ∃ j, e j = f (p i) := fun i => by
    have h1 : f (p i) ∈ Set.range e := by
      rw [range_orderEmbOfFin]
      exact mem_coe.2 (mem_image_of_mem f (hp i))
    exact h1
  choose σ hσ using hσ
  have hσi : Function.Injective σ := fun i j h => p.injective (hinj _ (hp i) _ (hp j) (by rw [← hσ i, ← hσ j, h]))
  have hRp : ∀ i, R (p i) (e (σ i)) := fun i => by
    rw [hσ i]
    exact hf _ (hp i)
  have hpn : ∀ i, Pen cup H X (p i) := fun i => (hRp i).1
  have hen : ∀ j, End cup H X (e j) := fun j => by
    obtain ⟨x, hx, he⟩ := mem_image.1 (orderEmbOfFin_mem (A'.image f) hk2 j)
    change End cup H X ((A'.image f).orderEmbOfFin hk2 j)
    rw [← he]
    exact (hf x hx).2.1
  have pH : ∀ i, p i < H := fun i => (S.pn _ (hpn i)).1.2
  have eH : ∀ i, e i < H := fun i => (S.en _ (hen i)).1.2
  -- the order of the points
  have hpe : ∀ i, p i < e i := diag hσi (V := fun i j => p i < e j) (fun i => (hRp i).2.2.1)
    fun i j i' j' h1 h2 h3 => (p.monotone h1).trans_lt (h3.trans_le (e.monotone h2))
  -- the order of the slopes to `H`
  have bp : ∀ i j, i < j → Before cup H (p i) (p j) := fun i j h =>
    Or.inl ⟨p.strictMono h, S.cup_pn B (hpn i) (hpn j) (p.strictMono h)⟩
  have be : ∀ i j, i < j → Before cup H (e i) (e j) := fun i j h =>
    Or.inl ⟨e.strictMono h, S.cup_en B (hen i) (S.en _ (hen j)).1 (e.strictMono h)⟩
  have mono : ∀ i j i' j', i ≤ i' → j' ≤ j → Before cup H (e j) (p i) → Before cup H (e j') (p i') := by
    intro i j i' j' h1 h2 h3
    have h4 : Before cup H (e j') (p i) := by
      rcases h2.eq_or_lt with rfl | h2
      · exact h3
      · exact (be _ _ h2).trans hr (eH _) (eH _) (pH _) h3
    rcases h1.eq_or_lt with rfl | h1
    · exact h4
    · exact h4.trans hr (eH _) (pH _) (pH _) (bp _ _ h1)
  have hbe : ∀ i, Before cup H (e i) (p i) := diag' hσi (V := fun i j => Before cup H (e j) (p i))
    (fun i => Or.inr ⟨(hRp i).2.2.1, (hRp i).2.2.2⟩) mono
  -- the 5-cup that ends at the first point of P
  let o : Fin k := ⟨0, hk⟩
  obtain ⟨D, hD, hDH, y, hT⟩ := hpn o
  obtain ⟨hDX, hcup, hn⟩ := mem_allSix.1 hD
  have hW : #((D.erase y).erase (p o)) = 4 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hT.2.2.1.ne, hT.1⟩), card_erase_of_mem hT.2.1, hn]
  let w := ((D.erase y).erase (p o)).orderEmbOfFin hW
  have hwm : ∀ i, w i ∈ (D.erase y).erase (p o) := fun i => orderEmbOfFin_mem _ hW i
  have hw : ∀ i, w i ∈ D ∧ w i < p o := fun i => by
    obtain ⟨h1, h2⟩ := mem_erase.1 (hwm i)
    obtain ⟨h3, h4⟩ := mem_erase.1 h2
    exact ⟨h4, lt_of_le_of_ne ((hT.2.2.2 _ h4).resolve_left h3) h1⟩
  refine ⟨fun i => if h : i < k then p ⟨i, h⟩ else p o, fun i => if h : i < k then e ⟨i, h⟩ else e o,
    fun i => if h : i < 4 then w ⟨i, h⟩ else p o, ?_⟩
  constructor
  · intro i hi
    simpa only [hi, dite_true] using hpn ⟨i, hi⟩
  · intro i hi
    simpa only [hi, dite_true] using hen ⟨i, hi⟩
  · intro i j hij hj
    simpa only [hij.trans hj, hj, dite_true] using p.strictMono (show (⟨i, hij.trans hj⟩ : Fin k) < ⟨j, hj⟩ from hij)
  · intro i j hij hj
    simpa only [hij.trans hj, hj, dite_true] using e.strictMono (show (⟨i, hij.trans hj⟩ : Fin k) < ⟨j, hj⟩ from hij)
  · intro i j hij hj
    simp only [hij.trans_lt hj, hj, dite_true]
    exact (p.monotone (show (⟨i, hij.trans_lt hj⟩ : Fin k) ≤ ⟨j, hj⟩ from hij)).trans_lt (hpe _)
  · intro i j hij hi
    simp only [hij.trans_lt hi, hi, dite_true]
    intro hlt hcu
    rcases mono ⟨i, hi⟩ ⟨i, hi⟩ ⟨i, hi⟩ ⟨j, hij.trans_lt hi⟩ le_rfl hij (hbe _) with h | h
    · exact lt_asymm hlt h.1
    · exact h.2 hcu
  · intro i hi
    simp only [hi, dite_true]
    exact ⟨hDX (hw _).1, hDH _ (hw _).1⟩
  · intro i j hij hj
    simpa only [hij.trans hj, hj, dite_true] using w.strictMono (show (⟨i, hij.trans hj⟩ : Fin 4) < ⟨j, hj⟩ from hij)
  · intro i hi
    simp only [hi, show 0 < k from hk, dite_true]
    exact (hw _).2
  · intro i j h hij hjh hh
    simp only [hij.trans (hjh.trans hh), hjh.trans hh, hh, dite_true]
    exact hcup _ (hw _).1 _ (hw _).1 _ (hw _).1 (w.strictMono hij) (w.strictMono hjh)
  · intro i j hij hj
    simp only [hij.trans hj, hj, show 0 < k from hk, dite_true]
    exact hcup _ (hw _).1 _ (hw _).1 _ hT.1 (w.strictMono hij) (hw _).2

end Match

end Heptagon.ThreeViews
