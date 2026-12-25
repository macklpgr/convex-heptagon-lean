/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.Iso
public import Heptagon.Cover21.UpperChord

/-!
# One isolated cup

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); sections 6 and 7 of check/proof.md, "Deletion and sorting"; check/details/isolated.md with
d = 1, check/details/wide.md, check/details/lower.md.

* `AltCtx`: the four alternatives L, R, C, E as facts about the live points.
* `no_low_E`, `no_low_R`: "This excludes E since its witness y′ has L(y′)=L(y)" for `b ≥ 5`; "This excludes R at b=6."
* `no_one_small`: `N = 4, 5`; `no_one`: `N ≥ 6`, by induction on the number of labels of the selection. There "a=1 or b=1 is impossible".
-/

@[expose] public section

open Finset

namespace Heptagon.Cover21

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)} {H p : P}
  {A w : Fin 6 → P}

variable (cup Q) in
/-- The alternatives of section 7 for the live points. In L and R `w` is the new isolated cup, in C and E only `y = w 0` is used. -/
def AltCtx (F : Finset (Finset P)) (H : P) (A : Fin 6 → P) (p : P) (w : Fin 6 → P) : Alt → Prop
  | .L => SixIn cup F w ∧ H < w 0 ∧ (∀ d ∈ pts F, ∀ e ∈ pts F, H < d → d < w 5 → w 5 < e → ¬ cup d (w 5) e) ∧
      ∀ D ∈ F, (∀ d ∈ D, ∃ i, A i = d) ∨ (∀ d ∈ D, ∃ i, w i = d) ∨ ∀ d ∈ D, w 5 < d
  | .R => SixIn cup F w ∧ w 5 = p ∧ H < w 0 ∧ (∀ d ∈ pts F, ∀ e ∈ pts F, H < d → d < w 0 → w 0 < e → ¬ cup d (w 0) e) ∧
      ∀ D ∈ F, (∀ d ∈ D, ∃ i, A i = d) ∨ (∀ d ∈ D, ∃ i, w i = d) ∨ ∀ d ∈ D, d < w 0
  | .C => w 0 ∈ starts F ∧ H < w 0 ∧ (∀ d ∈ pts F, H < d → w 0 ≤ d) ∧ (∀ d ∈ pts F, w 0 < d → d < p → cup (w 0) d p) ∧
      lab cup Q (w 0) = lab cup Q (A 0)
  | .E => w 0 ∈ starts F ∧ H < w 0 ∧ (∀ d ∈ pts F, H < d → w 0 ≤ d) ∧ (∀ d ∈ pts F, w 0 < d → d < p → cup (w 0) d p) ∧
      lab cup Q (w 0) ≠ lab cup Q (A 0) ∧ labR cup Q p = labR cup Q H

variable (cup Q) in
/-- The points of the case d = 1, without a selection. -/
structure One (F : Finset (Finset P)) (H : P) (A : Fin 6 → P) (p : P) : Prop where
  iso : Iso cup Q F H A
  le_last : ∀ d ∈ pts F, d ≤ p
  chord : ∀ d ∈ pts F, H < d → d < p → cup H d p

theorem One.start_lt (O : One cup Q F H A p) {s : P} (hs : s ∈ starts F) : s < p := by
  obtain ⟨_, _, e, he, hA⟩ := O.iso.six.arc_of_start hs
  exact hA.lt.trans_le (O.le_last _ (Side.ends_pts he))

/-- The family after the first isolated cup, in the alternative L. -/
theorem One.iso_L (O : One cup Q F H A p) (h : AltCtx cup Q F H A p w .L) : Iso0 cup Q (right F H) (w 5) w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have I := O.iso.iso0
  refine ⟨Side.six_right I.six, I.sixIn_right h1 fun i => h2.trans_le (le_of_six h1.mono i).1, rfl, fun d hd e he a1 a2 => ?_, fun D hD => ?_⟩
  · exact h3 d (Side.right_pts hd).1 e (Side.right_pts he).1 (Side.right_pts hd).2 a1 a2
  · obtain ⟨hDF, hlt⟩ := mem_right.1 hD
    refine (h4 D hDF).resolve_left fun h5 => ?_
    obtain ⟨d, hd⟩ : D.Nonempty := card_pos.1 (by rw [(I.six D hDF).2.2]; norm_num)
    obtain ⟨i, hi⟩ := h5 d hd
    exact absurd (hlt d hd) (not_lt.2 (hi ▸ I.le_H i))

/-- The same from right to left, in the alternative R. -/
theorem One.iso_R (O : One cup Q F H A p) (h : AltCtx cup Q F H A p w .R) :
    Iso0 (P := Pᵒᵈ) (rev cup) Q (right (P := P) F H) (w 0) fun i => w i.rev := by
  obtain ⟨h1, -, h2, h3, h4⟩ := h
  have I := O.iso.iso0
  refine ⟨SixCups.dual (Side.six_right I.six), (I.sixIn_right h1 fun i => h2.trans_le (le_of_six h1.mono i).1).dual, rfl,
    fun d hd e he a1 a2 => ?_, fun D hD => ?_⟩
  · have hd := (mem_pts_dual (P := P)).1 hd
    have he := (mem_pts_dual (P := P)).1 he
    exact h3 e (Side.right_pts he).1 d (Side.right_pts hd).1 (Side.right_pts he).2 a2 a1
  · obtain ⟨hDF, hlt⟩ := mem_right.1 hD
    refine ((h4 D hDF).resolve_left fun h5 => ?_).imp (fun h5 d hd => ?_) id
    · obtain ⟨d, hd⟩ : D.Nonempty := card_pos.1 (lt_of_lt_of_eq (by norm_num : 0 < 6) (I.six D hDF).2.2.symm)
      obtain ⟨i, hi⟩ := h5 d hd
      exact absurd (hlt d hd) (not_lt.2 (hi ▸ I.le_H i))
    · obtain ⟨i, hi⟩ := h5 d hd
      exact ⟨i.rev, by rw [Fin.rev_rev]; exact hi⟩

/-- In the alternative R every strict path is the last cup or lies before it. -/
theorem One.cases_R (B : Ban cup Q) (O : One cup Q F H A p) (h : AltCtx cup Q F H A p w .R) {r : Fin 6 → P} (hr : SixIn cup F r)
    (hs : ∀ i, H < r i) : r = w ∨ ∀ i, r i < w 0 := by
  rcases (O.iso_R h).cases B.dual (O.iso.iso0.sixIn_right hr hs).dual with h1 | h1
  · refine Or.inl (funext fun i => ?_)
    have h2 := congrFun h1 i.rev
    simp only [Fin.rev_rev] at h2
    exact h2
  · refine Or.inr fun i => ?_
    have h2 := h1 i.rev
    simp only [Fin.rev_rev] at h2
    exact h2

/-- `y` is the first live point after `H` in the alternatives L, C, E. -/
theorem One.first_L (O : One cup Q F H A p) (h : AltCtx cup Q F H A p w .L) : ∀ d ∈ pts F, H < d → w 0 ≤ d := fun _ hd hlt =>
  (O.iso_L h).first_le (O.iso.iso0.pts_right hd hlt)

/-- "Nonextension at H gives ... O(H,s)≥2, proving B(H)≥2." -/
theorem One.sec_H (B : Ban cup Q) (O : One cup Q F H A p) (hp : p ∈ pts F) {s : P} (hs : s ∈ starts F) (hlt : H < s) :
    2 ≤ (labR cup Q H).2 := by
  have hQ := Side.pts_sub O.iso.six
  have hH := hQ O.iso.iso0.mem_H
  have hst := isSt_of_starts O.iso.six hs
  have h1 := O.start_lt hs
  have h2 := rkO_step B.rule hH hst.mem (hQ hp) hlt h1 (O.chord s (Side.starts_pts hs) hlt h1)
  have h3 := one_le_rkO (cup := cup) hst.mem (hQ hp) h1
  exact (hst.two_le B hH hlt).trans (le_sec (P := Pᵒᵈ) (c := rev cup) (x := H) (z := s) hst.mem (show 2 ≤ rkO cup Q H s by omega))

/-! ### Low ends -/

section Low

variable {k : ℕ} {r : Fin k → Fin 6 → P}

/-- An end label of the selection sits on an end different from `p`. -/
theorem other_end (q : Reps cup Q r (A 0) p) {l : ℕ × ℕ} (hl : l ∈ eLabs cup Q r) : ∃ j, r j 5 ≠ p ∧ labR cup Q (r j 5) = l := by
  obtain ⟨j, hj⟩ := mem_eLabs.1 hl
  by_cases h : r j 5 = p
  · obtain ⟨i, i1, i2⟩ := q.repE
    exact ⟨i, i1, by rw [i2, ← hj, h]⟩
  · exact ⟨j, h, hj⟩

theorem last_mem (q : Reps cup Q r (A 0) p) : labR cup Q p ∈ eLabs cup Q r := by
  obtain ⟨j, hj⟩ := q.last
  exact mem_eLabs.2 ⟨j, by rw [hj]⟩

/-- "Since at least five of the six end labels occur, at least one is low. Choose an end e with the least such label. We may choose e<p by repetition
at p. Then R(e)≤R(p)." -/
theorem exists_low (hS : eLabs cup Q r ⊆ sixE) (q : Reps cup Q r (A 0) p) (h5 : 5 ≤ #(eLabs cup Q r)) :
    ∃ j, r j 5 ≠ p ∧ (labR cup Q (r j 5)).2 = 1 ∧ (labR cup Q (r j 5)).1 ≤ (labR cup Q p).1 ∧ 1 ≤ (labR cup Q p).2 := by
  have hp := hS (last_mem q)
  by_cases h1 : ((1, 1) : ℕ × ℕ) ∈ eLabs cup Q r
  · obtain ⟨j, j1, j2⟩ := other_end q h1
    refine ⟨j, j1, by rw [j2], ?_⟩
    rw [j2]
    generalize labR cup Q p = l at hp
    revert l
    decide
  · have h2 : ((2, 1) : ℕ × ℕ) ∈ eLabs cup Q r := by
      by_contra h2
      have h3 : eLabs cup Q r ⊆ (sixE.erase (1, 1)).erase (2, 1) := fun l hl =>
        mem_erase.2 ⟨fun e => h2 (e ▸ hl), mem_erase.2 ⟨fun e => h1 (e ▸ hl), hS hl⟩⟩
      have h4 := card_le_card h3
      have h6 : #((sixE.erase (1, 1)).erase (2, 1)) = 4 := by decide
      omega
    obtain ⟨j, j1, j2⟩ := other_end q h2
    refine ⟨j, j1, by rw [j2], ?_⟩
    rw [j2]
    have h3 : labR cup Q p ≠ (1, 1) := fun e => h1 (e ▸ last_mem q)
    generalize labR cup Q p = l at hp h3
    revert l
    decide

theorem strict_of_end (B : Ban cup Q) (O : One cup Q F H A p) (h : ∀ j, SixIn cup F (r j)) {j : Fin k} (hj : r j 5 ≠ H) : ∀ i, H < r j i :=
  (O.iso.iso0.cases B (h j)).resolve_left fun e => hj (by rw [e]; exact O.iso.endA)

/-- A strict start in the selection. -/
theorem exists_strict (O : One cup Q F H A p) (h : ∀ j, SixIn cup F (r j)) (q : Reps cup Q r (A 0) p) : ∃ s ∈ starts F, H < s := by
  obtain ⟨j, j1, _⟩ := q.repS
  exact ⟨_, (h j).start, (O.iso.iso0.start_cases (h j).start).resolve_left j1⟩

/-- "This excludes E since its witness y′ has L(y′)=L(y)." -/
theorem no_low_E (B : Ban cup Q) (O : One cup Q F H A p) (h : AltCtx cup Q F H A p w .E) (sel : Sel cup Q F r) (q : Reps cup Q r (A 0) p)
    (h5 : 5 ≤ #(eLabs cup Q r)) : False := by
  obtain ⟨y1, y2, y3, y4, y5, -⟩ := h
  have hQ := Side.pts_sub O.iso.six
  have I := O.iso.iso0
  obtain ⟨j, j1, j2, j3, j4⟩ := exists_low (eLabs_sub_six B O.iso.six (posE_of_stuck B O.iso.six O.iso.stuck) sel.six) q h5
  have hp : p ∈ pts F := by
    obtain ⟨a, ha⟩ := q.last
    exact ha ▸ (sel.six a).live 5
  -- `e` is strict
  have hH := O.sec_H B hp y1 y2
  have st := strict_of_end B O sel.six (j := j) fun e => by rw [e] at j2; omega
  have he := (sel.six j).isEn hQ
  have ep : r j 5 < p := lt_of_le_of_ne (O.le_last _ ((sel.six j).live 5)) j1
  have ye : w 0 < r j 5 := (y3 _ ((sel.six j).live 0) (st 0)).trans_lt ((sel.six j).mono (by decide))
  have o3 := three_le_rkO B.rule he.mem (hQ hp) ep j3 (by omega)
  -- the second start with the label of `y`
  obtain ⟨y', a1, a2, a3⟩ := O.iso.stuck.2.1 _ y1
  have a4 : H < y' := (I.start_cases a1).resolve_left fun e => y5 (by rw [← a3, e])
  have a5 : w 0 < y' := lt_of_le_of_ne (y3 _ (Side.starts_pts a1) a4) a2.symm
  have a6 := O.start_lt a1
  have hst := isSt_of_starts O.iso.six a1
  have hy := hQ (Side.starts_pts y1)
  have := (mid_sec B hy (hQ hp) hst he a5 a6 ye ep (y4 _ (Side.starts_pts a1) a5 a6) (y4 _ ((sel.six j).live 5) ye ep)
    (three_le_rk_of_lab B.rule hy hst.mem a5 a3.symm) o3).2
  omega

/-- "In R every end strictly before the last start U has first digit at least two by nonextension there. Since the final label repeats, 11 is
impossible. This excludes R at b=6." -/
theorem no_low_R (B : Ban cup Q) (O : One cup Q F H A p) (h : AltCtx cup Q F H A p w .R) (sel : Sel cup Q F r) (q : Reps cup Q r (A 0) p) :
    #(eLabs cup Q r) ≤ 5 := by
  have hQ := Side.pts_sub O.iso.six
  by_contra h6
  have hS := eLabs_sub_six B O.iso.six (posE_of_stuck B O.iso.six O.iso.stuck) sel.six
  have h1 : eLabs cup Q r = sixE := eq_of_subset_of_card_le hS (by rw [show #sixE = 6 by decide]; omega)
  obtain ⟨j, j1, j2⟩ := other_end q (l := (1, 1)) (by rw [h1]; decide)
  have hp : p ∈ pts F := by
    obtain ⟨a, ha⟩ := q.last
    exact ha ▸ (sel.six a).live 5
  obtain ⟨s, hs, hsH⟩ := exists_strict O sel.six q
  have hH := O.sec_H B hp hs hsH
  have st := strict_of_end B O sel.six (j := j) fun e => by rw [e] at j2; rw [j2] at hH; exact absurd hH (by decide)
  have h2 := (O.cases_R B h (sel.six j) st).resolve_left fun e => j1 (by rw [e]; exact h.2.1)
  have hU := h.1.isSt hQ
  have h3 := hU.two_le B (hQ ((sel.six j).live 5)) (h2 5)
  have h4 : rkE cup Q (r j 5) (w 0) ≤ (labR cup Q (r j 5)).1 := le_hgt (P := Pᵒᵈ) (c := rev cup) (x := r j 5) hU.mem
  rw [j2] at h4
  exact absurd (h3.trans h4) (by decide)

end Low

/-! ### The rows -/

section Rows

variable {P : Type} [LinearOrder P] [Fintype P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)}
  {H p : P} {A w : Fin 6 → P} {k : ℕ} {r : Fin k → Fin 6 → P}

/-- A row with d = 1, with the number of paths as a variable. -/
theorem one_row {a b : ℕ} {alt : Option Alt} (h : NoOne a b alt) (Am : Ambient cup Q) (O : One cup Q F H A p) (hk : k = a + b + 2)
    (sel : Sel cup Q F r) (hA : ∃ j, r j = A) (q : Quota cup Q r (A 0) p a b)
    (pred : 6 ≤ a + b → ∀ j, Guard alt a b j → KeepS cup Q r (A 0) j → KeepE cup Q r p j → SharedS cup Q r j ∧ SharedE cup Q r j)
    (pred7 : a + b = 5 → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r p j → (SharedS cup Q r j ↔ SharedE cup Q r j))
    (alts : ∀ m, alt = some m → AltFacts cup Q F H A p r m) : False := by
  obtain ⟨i, hi⟩ := hA
  have f1 := place_first sel (a := i) fun j => by rw [hi]; exact O.iso.iso0.first_le ((sel.six j).live 0)
  subst hk
  exact h P cup Q Am ⟨F, H, A, O.iso, p, O.le_last, O.chord, r, sel, fun j hj => (f1 j hj).trans hi, q, pred, pred7, alts⟩

theorem one_mem : ∀ a ∈ List.range 5, ∀ b ∈ List.range 5, 1 ≤ a → 1 ≤ b → 4 ≤ a + b → a + b ≤ 5 → (a, b) ∈ oneRows.map Prod.snd := by
  decide +kernel

omit [Fintype P] in
/-- What a droppable path leaves: a selection with the paths `A` and `r b`. -/
theorem One.drop (sel : Sel cup Q F r) (hA : ∃ j, r j = A) (q : Reps cup Q r (A 0) p) {j b : Fin k} (hb : b ≠ j)
    (hS : KeepS cup Q r (A 0) j) (hE : KeepE cup Q r p j) {m : ℕ}
    (hm : #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) + 1 ≤ m) (hmk : m + 1 ≤ k) :
    ∃ r' : Fin m → Fin 6 → P, Sel cup Q F r' ∧ (∃ j, r' j = A) ∧ Reps cup Q r' (A 0) p ∧
      #(sLabs cup Q r') = #((univ.erase j).image fun j => lab cup Q (r j 0)) ∧
      #(eLabs cup Q r') = #((univ.erase j).image fun j => labR cup Q (r j 5)) ∧ ∃ j, r' j = r b := by
  obtain ⟨r', s', q', f1, f2, f3, f4⟩ := q.drop sel hb hS hE hm hmk
  obtain ⟨iA, hA⟩ := hA
  have g1 := keep_start sel f3 (a := iA) (by rw [hA]; exact q'.start)
  rw [hA] at g1
  exact ⟨r', s', g1, q', f1, f2, f4⟩

/-- **N = 4, 5**: eleven cases cover every pair in the range, d = 1. -/
theorem no_one_small (rows : Rows) (Am : Ambient cup Q) (O : One cup Q F H A p) (n : ℕ) : n = 4 ∨ n = 5 →
    ∀ (k : ℕ) (r : Fin k → Fin 6 → P), Sel cup Q F r → (∃ j, r j = A) → Reps cup Q r (A 0) p →
      #(sLabs cup Q r) + #(eLabs cup Q r) = n → n + 2 ≤ k → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn4 k r₀ sel₀ hA₀ q₀ hn hk
    obtain ⟨iA₀, hA₀⟩ := hA₀
    obtain ⟨r, sel, q, e1, e2, al, hA⟩ := q₀.trim sel₀ iA₀ (m := n + 2) (by omega) hk
    rw [← e1, ← e2] at hn
    rw [hA₀] at hA
    obtain ⟨a1, b1⟩ := q.pos
    have pred7 : n = 5 → ∀ j, KeepS cup Q r (A 0) j → KeepE cup Q r p j → (SharedS cup Q r j ↔ SharedE cup Q r j) := by
      intro h6 j hS hE
      have h1 : n - 1 ≠ #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) := by
        intro h1
        obtain ⟨i, hi, _⟩ := id hS.2
        obtain ⟨r', s', g1, q', f1, f2, -⟩ := One.drop sel hA q (b := i) hi hS hE (m := n + 1) (by omega) (by omega)
        exact ih _ (by omega) (Or.inl (by omega)) (n + 1) r' s' g1 q' rfl (by omega)
      rcases erase_S (cup := cup) (Q := Q) r j with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases erase_E (cup := cup) (Q := Q) r j with ⟨a3, a4⟩ | ⟨a3, a4⟩
      · exact iff_of_true a1 a3
      · omega
      · omega
      · exact iff_of_false a1 a3
    obtain ⟨R, hR, he⟩ := List.mem_map.1 (one_mem _ (List.mem_range.2 (show #(sLabs cup Q r) < 5 by omega)) _
      (List.mem_range.2 (show #(eLabs cup Q r) < 5 by omega)) a1 b1 (by omega) (by omega))
    have row := rows.one R hR
    rw [he] at row
    exact one_row row Am O (by omega) sel hA q (fun h => absurd h (by omega)) (fun h => pred7 (by omega)) nofun

/-- The pairs with `a + b ≥ 6`: every alternative has a row, except E for `b ≥ 5` and R for `b = 6`. -/
theorem big_mem : ∀ a ∈ List.range 6, ∀ b ∈ List.range 7, ∀ m ∈ [Alt.L, .R, .C, .E], 2 ≤ a → 2 ≤ b → 6 ≤ a + b → ¬ (m = .E ∧ 5 ≤ b) →
    ¬ (m = .R ∧ b = 6) → (a, b, m) ∈ upperRows.map Prod.snd ∨
      ∃ R ∈ lowerRows, R.2.1 = a ∧ R.2.2.1 = b ∧ (some m ∈ R.2.2.2 ∨ (none ∈ R.2.2.2 ∧ a + b = 6)) := by decide +kernel

omit [Fintype P] in
/-- The path that starts at `y` is path number 1, all others start later. -/
theorem One.second (O : One cup Q F H A p) (sel : Sel cup Q F r) {iA iy : Fin k} (hA : r iA = A) {y : P} (hy : H < y)
    (first : ∀ d ∈ pts F, H < d → y ≤ d) (hiy : r iy 0 = y) : iy.val = 1 ∧ ∀ j : Fin k, j.val = 1 → r j = r iy := by
  have I := O.iso.iso0
  refine place_second sel (a := iA) (b := iy) ?_ (fun j hj => ?_) fun j => ?_
  · rw [hA, hiy]
    exact I.start_lt.trans hy
  · rw [hiy]
    refine first _ ((sel.six j).live 0) ((I.start_cases (sel.six j).start).resolve_left fun e => ?_)
    exact sel.ang.start_ne _ _ hj (by rw [e, hA])
  · rw [hA]
    exact I.first_le ((sel.six j).live 0)

/-- "No angular selection of K=N+2 paths with A and both y,p can retain both prescribed repetitions in the strict paths." -/
theorem One.chain (rows : Rows) (Am : Ambient cup Q) (O : One cup Q F H A p) (sel : Sel cup Q F r) {iA iy : Fin k} (hA : r iA = A) {y : P}
    (hy : H < y) (first : ∀ d ∈ pts F, H < d → y ≤ d) (chord : ∀ d ∈ pts F, y < d → d < p → cup y d p) (hiy : r iy 0 = y)
    (hp : ∃ j, r j 5 = p) (hn : 6 ≤ #(sLabs cup Q r) + #(eLabs cup Q r)) (hk : #(sLabs cup Q r) + #(eLabs cup Q r) + 2 ≤ k) :
    ¬ ((∃ j, H < r j 0 ∧ r j 0 ≠ y ∧ lab cup Q (r j 0) = lab cup Q y) ∧ ∃ j, H < r j 0 ∧ r j 5 ≠ p ∧ labR cup Q (r j 5) = labR cup Q p) := by
  rintro ⟨⟨i₁, a1, a2, a3⟩, i₂, b1, b2, b3⟩
  obtain ⟨ip, hip⟩ := hp
  have I := O.iso.iso0
  have me : ∀ {i}, H < r i 0 → i ∈ univ.erase iA := fun {i} h => mem_erase.2 ⟨fun e => by
    rw [e, hA] at h
    exact lt_asymm h I.start_lt, mem_univ _⟩
  have hHp : H < p := hy.trans_le (O.le_last _ (hiy ▸ (sel.six iy).live 0))
  have mp : ip ∈ univ.erase iA := mem_erase.2 ⟨fun e => by
    rw [e, hA, I.endA] at hip
    exact absurd hHp (by rw [hip]; exact lt_irrefl _), mem_univ _⟩
  have c1 : #(univ.erase iA) = k - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have bounds := And.intro (erase_S (cup := cup) (Q := Q) r iA) (erase_E (cup := cup) (Q := Q) r iA)
  obtain ⟨T, t1, hT, -, -, -, t2, t3, t4, t5⟩ := trim_sel sel (I := univ.erase iA) (b := iy) (me (by rw [hiy]; exact hy)) (me a1) mp (me b1)
    (me (by rw [hiy]; exact hy)) hiy a2 a3 hip b2 b3 (m := k - 1) (by omega) (by omega)
  refine no_stage rows Am O.iso first O.le_last chord _ ?_ (k - 1) (sub r T hT) t2 (fun j i => ?_) t3 rfl ?_
  · rw [t4, t5]; omega
  · obtain ⟨a, ha, he⟩ := sub_mem (r := r) hT j
    rw [he]
    refine (I.cases Am.ban (sel.six a)).resolve_left (fun e => ?_) i
    exact sel.ang.start_ne _ _ (mem_erase.1 (t1 ha)).1 (by rw [e, hA])
  · rw [t4, t5]; omega

/-- **One isolated cup, N ≥ 6.** `w 0` is the start of the path B, which is protected in L and C for `K ≥ 9`. -/
theorem no_one (rows : Rows) (Am : Ambient cup Q) (O : One cup Q F H A p) {m : Alt} (hm : AltCtx cup Q F H A p w m) (n : ℕ) : 6 ≤ n →
    ∀ (k : ℕ) (r : Fin k → Fin 6 → P), Sel cup Q F r → (∃ j, r j = A) → Reps cup Q r (A 0) p → (m = .L ∨ m = .C → ∃ j, r j 0 = w 0) →
      #(sLabs cup Q r) + #(eLabs cup Q r) = n → n + 2 ≤ k → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn6 k r₀ sel₀ hA₀ q₀ hB₀ hn hk
    have B := Am.ban
    have I := O.iso.iso0
    -- trim to `n + 2` paths, with the path B
    obtain ⟨iA₀, hA₀⟩ := hA₀
    obtain ⟨b, hb⟩ : ∃ b, m = .L ∨ m = .C → r₀ b 0 = w 0 := by
      by_cases h : m = .L ∨ m = .C
      · obtain ⟨b, hb⟩ := hB₀ h
        exact ⟨b, fun _ => hb⟩
      · exact ⟨iA₀, fun h' => absurd h' h⟩
    obtain ⟨r, sel, q, e1, e2, al, ⟨jb, hjb⟩⟩ := q₀.trim sel₀ b (m := n + 2) (by omega) hk
    rw [← e1, ← e2] at hn
    have hA : ∃ j, r j = A := by
      have := keep_start sel₀ al (a := iA₀) (by rw [hA₀]; exact q.start)
      rwa [hA₀] at this
    have hB : m = .L ∨ m = .C → r jb 0 = w 0 := fun h => by rw [hjb]; exact hb h
    obtain ⟨iA, hiA⟩ := id hA
    have first : m = .L ∨ m = .C → H < w 0 ∧ ∀ d ∈ pts F, H < d → w 0 ≤ d := by
      rintro (rfl | rfl)
      · exact ⟨hm.2.1, O.first_L hm⟩
      · exact ⟨hm.2.1, hm.2.2.1⟩
    have second : m = .L ∨ m = .C → jb.val = 1 ∧ ∀ j : Fin (n + 2), j.val = 1 → r j = r jb := fun h =>
      O.second sel hiA (first h).1 (first h).2 (hB h)
    -- the predecessor rule
    have pred : ∀ j, (7 ≤ n → m = .L ∨ m = .C → j.val ≠ 1) → KeepS cup Q r (A 0) j → KeepE cup Q r p j →
        SharedS cup Q r j ∧ SharedE cup Q r j := by
      intro j hg hS hE
      by_contra hcon
      have hlt : #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) + 1 ≤ n ∧
          4 ≤ #((univ.erase j).image fun j => lab cup Q (r j 0)) + #((univ.erase j).image fun j => labR cup Q (r j 5)) := by
        rcases erase_S (cup := cup) (Q := Q) r j with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases erase_E (cup := cup) (Q := Q) r j with ⟨a3, a4⟩ | ⟨a3, a4⟩
        · exact absurd ⟨a1, a3⟩ hcon
        all_goals omega
      obtain ⟨b', hb', hb''⟩ : ∃ b', b' ≠ j ∧ (7 ≤ n → m = .L ∨ m = .C → r b' 0 = w 0) := by
        by_cases h : 7 ≤ n ∧ (m = .L ∨ m = .C)
        · exact ⟨jb, fun e => hg h.1 h.2 (e ▸ (second h.2).1), fun _ => hB⟩
        · obtain ⟨i, hi, _⟩ := id hS.2
          exact ⟨i, hi, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨r', s', g1, q', f1, f2, ⟨j', hj'⟩⟩ := One.drop sel hA q (b := b') hb' hS hE (m := n + 1) (by omega) (by omega)
      by_cases h6 : 6 ≤ #(sLabs cup Q r') + #(eLabs cup Q r')
      · exact ih _ (by omega) h6 (n + 1) r' s' g1 q' (fun h => ⟨j', by rw [hj']; exact hb'' (by omega) h⟩) rfl (by omega)
      · exact no_one_small rows Am O _ (by omega) (n + 1) r' s' g1 q' rfl (by omega)
    have a5 := I.sLabs_le B (posS_of_stuck B O.iso.six O.iso.stuck) sel.six q.repS
    have b6 := eLabs_le (r := r) B O.iso.six (posE_of_stuck B O.iso.six O.iso.stuck) sel.six
    obtain ⟨a1, b1⟩ := q.pos
    have card_un : #(univ : Finset (Fin (n + 2))) = n + 2 := by simp
    have third : ∀ i j : Fin (n + 2), ∃ l, l ≠ i ∧ l ≠ j := fun i j => by
      by_contra h
      push Not at h
      have h1 : (univ : Finset (Fin (n + 2))) ⊆ {i, j} := fun l _ => by
        by_cases e : l = i
        · simp [e]
        · simp [h l e]
      have h2 := (card_le_card h1).trans card_le_two
      omega
    -- "For a=1, a singleton end label can occur only on A or on a protected B"
    have a2 : 2 ≤ #(sLabs cup Q r) := by
      by_contra h1
      have one : ∀ i j, lab cup Q (r i 0) = lab cup Q (r j 0) := fun i j =>
        card_le_one.1 (show #(sLabs cup Q r) ≤ 1 by omega) _ (mem_sLabs.2 ⟨i, rfl⟩) _ (mem_sLabs.2 ⟨j, rfl⟩)
      let E : Finset (Fin (n + 2)) := insert iA (univ.filter fun j => 7 ≤ n ∧ j.val = 1)
      have hEc : #E ≤ if 7 ≤ n then 2 else 1 := by
        refine (card_insert_le _ _).trans ?_
        split_ifs with h
        · have : #(univ.filter fun j : Fin (n + 2) => 7 ≤ n ∧ j.val = 1) ≤ 1 := card_le_one.2 fun i hi j hj =>
            Fin.ext ((mem_filter.1 hi).2.2.trans (mem_filter.1 hj).2.2.symm)
          omega
        · rw [filter_false_of_mem fun j _ h' => h h'.1, card_empty]
      have h2 := count_double (fun j => labR cup Q (r j 5)) (I := univ) (E := E) (subset_univ _) fun i _ hi => by
        have hi0 : i ≠ iA := fun e => hi (e ▸ mem_insert_self _ _)
        have hi1 : 7 ≤ n → i.val ≠ 1 := fun h e => hi (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, h, e⟩))
        suffices h : SharedE cup Q r i by
          obtain ⟨j, j1, j2⟩ := h
          exact ⟨j, mem_univ _, j1, j2⟩
        by_cases h3 : r i 5 = p
        · obtain ⟨j, j1, j2⟩ := q.repE
          exact ⟨j, fun e => j1 (e ▸ h3), by rw [j2, h3]⟩
        by_cases h4 : ∃ j, j ≠ i ∧ r j 5 ≠ p ∧ labR cup Q (r j 5) = labR cup Q p
        · obtain ⟨l, l1, l2⟩ := third iA i
          have hx : ∀ {j}, j ≠ iA → r j 0 ≠ A 0 := fun hj => by rw [← hiA]; exact sel.ang.start_ne _ _ hj
          exact (pred i (fun h _ => hi1 h) ⟨hx hi0, l, l2, hx l1, by rw [← hiA]; exact one _ _⟩ ⟨h3, h4⟩).2
        · obtain ⟨j, j1, j2⟩ := q.repE
          have e : j = i := by_contra fun hne => h4 ⟨j, hne, j1, j2⟩
          obtain ⟨jp, hjp⟩ := q.last
          exact ⟨jp, fun e' => h3 (e' ▸ hjp), by rw [hjp, ← j2, e]⟩
      have h3 : #(univ.image fun j => labR cup Q (r j 5)) = #(eLabs cup Q r) := rfl
      rw [h3, card_un] at h2
      split_ifs at hEc <;> omega
    -- "For b=1 a singleton start label can occur only on the path ending at p or on a protected B"
    have b2 : 2 ≤ #(eLabs cup Q r) := by
      by_contra h1
      have one : ∀ i j, labR cup Q (r i 5) = labR cup Q (r j 5) := fun i j =>
        card_le_one.1 (show #(eLabs cup Q r) ≤ 1 by omega) _ (mem_eLabs.2 ⟨i, rfl⟩) _ (mem_eLabs.2 ⟨j, rfl⟩)
      obtain ⟨ip, hip⟩ := q.last
      have h2 := count_double (fun j => lab cup Q (r j 0)) (I := univ) (E := {ip}) (subset_univ _) fun i _ hi => by
        have hi0 : i ≠ ip := fun e => hi (by rw [e]; exact mem_singleton_self _)
        suffices h : SharedS cup Q r i by
          obtain ⟨j, j1, j2⟩ := h
          exact ⟨j, mem_univ _, j1, j2⟩
        by_cases h3 : r i 0 = A 0
        · obtain ⟨j, j1, j2⟩ := q.repS
          exact ⟨j, fun e => j1 (e ▸ h3), by rw [j2, h3]⟩
        by_cases h4 : ∃ j, j ≠ i ∧ r j 0 ≠ A 0 ∧ lab cup Q (r j 0) = lab cup Q (A 0)
        · obtain ⟨l, l1, l2⟩ := third ip i
          have hx : ∀ {j}, j ≠ ip → r j 5 ≠ p := fun hj => by rw [← hip]; exact sel.ang.end_ne _ _ hj
          exact (pred i (fun h _ => absurd h (by omega)) ⟨h3, h4⟩ ⟨hx hi0, l, l2, hx l1, by rw [← hip]; exact one _ _⟩).1
        · obtain ⟨j, j1, j2⟩ := q.repS
          have e : j = i := by_contra fun hne => h4 ⟨j, hne, j1, j2⟩
          exact ⟨iA, fun e' => h3 (by rw [← e', hiA]), by rw [hiA, ← j2, e]⟩
      have h3 : #(univ.image fun j => lab cup Q (r j 0)) = #(sLabs cup Q r) := rfl
      rw [h3, card_un, card_singleton] at h2
      omega
    -- the excluded alternatives
    have nE : ¬ (m = .E ∧ 5 ≤ #(eLabs cup Q r)) := by
      rintro ⟨rfl, h5⟩
      exact no_low_E B O hm sel q h5
    have nR : ¬ (m = .R ∧ #(eLabs cup Q r) = 6) := by
      rintro ⟨rfl, h5⟩
      have := no_low_R B O hm sel q
      omega
    -- the facts of the alternative
    have alts : AltFacts cup Q F H A p r m := by
      cases m with
      | L =>
        have hs := second (Or.inl rfl)
        have h1 : r jb = w := by
          have h2 := hB (Or.inl rfl)
          refine (O.iso_L hm).unique B (I.sixIn_right (sel.six jb) ?_) (by rw [h2]; exact hm.1.mono (by decide))
          exact fun i => (h2 ▸ hm.2.1 : H < r jb 0).trans_le (le_of_six (sel.six jb).mono i).1
        exact ⟨w, hm.1, fun j hj => (hs.2 j hj).trans h1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
      | R =>
        obtain ⟨ip, hip⟩ := q.last
        have hw := hm.1.mono (show (0 : Fin 6) < 5 by decide)
        have hR : ∀ j, r j = A ∨ r j = w ∨ ∀ i, r j i < w 0 := fun j =>
          (I.cases B (sel.six j)).imp id fun h => O.cases_R B hm (sel.six j) h
        have h1 : r ip = w := by
          rcases hR ip with h | h | h
          · rw [h, I.endA] at hip
            have h2 := hm.2.1
            rw [← hip] at h2
            exact absurd (hm.2.2.1.trans hw) (by rw [h2]; exact lt_irrefl _)
          · exact h
          · exact absurd ((h 5).trans hw) (by rw [hip, hm.2.1]; exact lt_irrefl _)
        have h3 := place_last sel (a := ip) fun j => by
          rw [h1]
          rcases hR j with h | h | h
          · rw [h]
            exact (I.start_lt.trans hm.2.2.1).le
          · rw [h]
          · exact (h 0).le
        exact ⟨w, hm.1, hm.2.1, fun j hj => (h3 j hj).trans h1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩
      | C =>
        have hs := second (Or.inr rfl)
        have h2 := hB (Or.inr rfl)
        exact ⟨w 0, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, fun j hj => by rw [hs.2 j hj, h2], hm.2.2.2.2,
          O.chain rows Am sel hiA hm.2.1 hm.2.2.1 hm.2.2.2.1 h2 q.last (by omega) (by omega)⟩
      | E =>
        refine ⟨w 0, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2, ?_⟩
        rintro ⟨iy, hiy⟩
        exact O.chain rows Am sel hiA hm.2.1 hm.2.2.1 hm.2.2.2.1 hiy q.last (by omega) (by omega)
    -- the row
    have fin : ∀ {alt : Option Alt}, NoOne #(sLabs cup Q r) #(eLabs cup Q r) alt → (alt = some m ∨ alt = none ∧ n = 6) → False := by
      intro alt row h
      refine one_row row Am O (by omega) sel hA q (fun _ j hg hS hE => pred j (fun h7 hLC => ?_) hS hE) (fun h => absurd h (by omega)) ?_
      · rcases h with rfl | ⟨_, h⟩
        · exact hg (by omega) (hLC.imp (congrArg some) (congrArg some))
        · omega
      · rintro m' rfl
        rcases h with h | ⟨h, _⟩
        · cases h
          exact alts
        · cases h
    rcases big_mem _ (List.mem_range.2 (Nat.lt_succ_of_le a5)) _ (List.mem_range.2 (Nat.lt_succ_of_le b6)) m (by cases m <;> decide) a2 b2 (by omega)
      nE nR with h | ⟨R, hR, h1, h2, h3⟩
    · obtain ⟨R, hR, he⟩ := List.mem_map.1 h
      have row := rows.upper R hR
      rw [he] at row
      exact fin row (Or.inl rfl)
    · have row := rows.lower R hR
      rw [h1, h2] at row
      rcases h3 with h3 | ⟨h3, h4⟩
      · exact fin (row _ h3) (Or.inl rfl)
      · exact fin (row _ h3) (Or.inr ⟨rfl, by omega⟩)

end Rows

end Heptagon.Cover21
