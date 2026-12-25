/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.LowerFormula
public import Heptagon.Cover21.Sand
public import Heptagon.Cover21.IsoElig

/-!
# lower.cpp: the clauses that need one isolated cup only

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/lower.md, "Base clauses".

`Lone cup Q K q p X`: `K` six-cups `q i`, the first one isolated at its end `H = q 0 5`, all points of the others in `X`, below the chord from `H` to `p`; the label of
`p` occurs at a second end. This is `Sandy` (SandSem.lean) without the low end. The groups: `cornerP`, `stepC` (bit 32), `mix2C` (bit 64), `ledge2C` (bit 128), `dropC`
(bit 256), `countC`, `sharpC` (bit 8192), `wideC` and the turns at `A₁`, `A₂`, `A₃` (bit 524288), `lateC` (bit 4194304).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- One isolated cup, the chord from its end to `p`, all second digits positive, the label of `p` repeated. -/
structure Lone (K : ℕ) (q : ℕ → ℕ → P) (p : P) (X : Finset P) : Prop where
  fan : Fan cup Q K q
  two : 2 ≤ K
  memp : p ∈ X
  mem : ∀ i, 0 < i → i < K → ∀ h < 6, q i h ∈ X
  le : ∀ v ∈ X, v ≤ p
  bar : Barrier cup Q X fun i : Fin 6 => q 0 i
  chord : ∀ v ∈ X, v < p → cup (q 0 5) v p
  mono : ∀ i j, i < j → j < K → q i 0 < q j 0
  posE : ∀ i < K, 1 ≤ (labR cup Q (q i 5)).2
  enp : IsEn cup Q p ∧ 1 ≤ (labR cup Q p).2
  repE : ∃ j < K, q j 5 ≠ p ∧ labR cup Q (q j 5) = labR cup Q p

namespace Lone

variable {K : ℕ} {q : ℕ → ℕ → P} {p : P} {X : Finset P} (V : Lone cup Q K q p X) (B : Ban cup Q)

include V

theorem lt_p {i h : ℕ} (h0 : 0 < i) (hi : i < K) (hh : h < 5) : q i h < p :=
  (V.fan.lt hi hh (by norm_num)).trans_le (V.le _ (V.mem i h0 hi 5 (by norm_num)))

theorem gt {i h : ℕ} (h0 : 0 < i) (hi : i < K) (hh : h < 6) : q 0 5 < q i h := V.fan.gt h0 hi hh

theorem pQ : p ∈ Q := V.bar.mem _ V.memp

theorem Hp : q 0 5 < p := V.bar.gt _ V.memp

theorem hH : q 0 5 ∈ Q := V.fan.mem (by have := V.two; omega) (by norm_num)

theorem cupS {i : ℕ} (h0 : 0 < i) (hi : i < K) : cup (q 0 5) (q i 0) p := V.chord _ (V.mem i h0 hi 0 (by norm_num)) (V.lt_p h0 hi (by norm_num))

include B

theorem enH : IsEn cup Q (q 0 5) := V.fan.isEn B (by have := V.two; omega)

/-- "For any selected later start s we have [H,s,p] positive and W(H,s)≥2 by nonextension at s, proving B(H)≥2." -/
theorem two_two : CellR cup Q (q 0 5) 2 2 := by
  have h1 : 1 < K := V.two
  exact corner_two B (V.fan.isSt B h1) V.hH V.pQ (V.gt one_pos h1 (by norm_num)) (V.lt_p one_pos h1 (by norm_num)) (V.cupS one_pos h1)

omit V in
/-- "forcing A(a),B(e)≥2": the mixed-rank calculation below a chord from `u` to `p`. -/
theorem _root_.Heptagon.Cover21.Base.both_two {u a e p : P} (hu : u ∈ Q) (hp : p ∈ Q) (ha : IsSt cup Q a) (he : IsEn cup Q e) (ua : u < a) (ap : a < p) (ue : u < e)
    (ca : cup u a p) (ce : e < p → cup u e p) (h1 : 3 ≤ rk cup Q u a) (h2 : 3 ≤ rkO cup Q e p) :
    e < a ∧ cup u e a ∧ cup e a p ∧ Cell cup Q a 2 2 ∧ CellR cup Q e 2 2 := by
  have ep := (rkO_mem (cup := cup) (Q := Q) (x := e) (y := p) (by omega)).2.2
  obtain ⟨g1, g2, g3⟩ := mid B hu hp ha.mem he.mem ua ap ue ep ca (ce ep) h1 h2
  obtain ⟨g4, g5⟩ := mid_sec B hu hp ha he ua ap ue ep ca (ce ep) h1 h2
  exact ⟨g1, g2, g3, (cell_two (by norm_num)).2 g4, (cellR_two (by norm_num)).2 g5⟩

/-- "the presence of such an a guarantees B(p)≥2 too. Indeed either H has the repeated label of p, or a strict e<p does." -/
theorem two_p {a : P} (haX : a ∈ X) (ha : IsSt cup Q a) (ap : a < p) (h1 : 3 ≤ rk cup Q (q 0 5) a) : CellR cup Q p 2 2 := by
  obtain ⟨j, hj, hne, h⟩ := V.repE
  have key : 2 ≤ (labR cup Q (q j 5)).2 := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact (cellR_two (by norm_num)).1 (V.two_two B)
    · have hX := V.mem j h0 hj 5 (by norm_num)
      have hlt := lt_of_le_of_ne (V.le _ hX) hne
      have h3 := three_le_rkO_of_labR B.rule (V.bar.mem _ hX) V.pQ hlt h
      exact (cellR_two (by norm_num)).1 (both_two B V.hH V.pQ ha (V.fan.isEn B hj) (V.bar.gt _ haX) ap (V.bar.gt _ hX) (V.chord _ haX ap) (V.chord _ hX) h1 h3).2.2.2.2
  rw [h] at key
  exact (cellR_two (by norm_num)).2 key

/-- "No strict end of label 11 or 21 can then occur, since either is dominated by R(p). Nor can any 31 end occur unless R(p)=22." -/
theorem no_low {a e : P} (haX : a ∈ X) (ha : IsSt cup Q a) (ap : a < p) (h1 : 3 ≤ rk cup Q (q 0 5) a) (heX : e ∈ X) (he : IsEn cup Q e)
    (h2 : ¬ CellR cup Q e 2 2) : (labR cup Q p).1 < (labR cup Q e).1 := by
  have hp2 := V.two_p B haX ha ap h1
  have hlt : e < p := lt_of_le_of_ne (V.le _ heX) fun h => h2 (h ▸ hp2)
  by_contra hc
  have h3 := (cellR_two (by norm_num)).1 hp2
  have h4 : ¬ 2 ≤ (labR cup Q e).2 := fun h => h2 ((cellR_two (by norm_num)).2 h)
  have h5 := three_le_rkO B.rule he.mem V.pQ hlt (not_lt.1 hc) (by omega)
  exact h2 (both_two B V.hH V.pQ ha he (V.bar.gt _ haX) ap (V.bar.gt _ heX) (V.chord _ haX ap) (V.chord _ heX) h1 h5).2.2.2.2

/-- "Thus e is no earlier than any start." -/
theorem not_before {a e s : P} (haX : a ∈ X) (ha : IsSt cup Q a) (ap : a < p) (h1 : 3 ≤ rk cup Q (q 0 5) a) (heX : e ∈ X) (he : IsEn cup Q e)
    (h2 : ¬ CellR cup Q e 2 2) (hsX : s ∈ X) (hs : IsSt cup Q s) (sp : s < p) : ¬ e < s := fun es =>
  not_after_two' B (V.two_p B haX ha ap h1) V.hH V.pQ he h2 hs ha sp es (V.bar.gt _ heX) ap (V.bar.gt _ haX) (V.chord _ hsX sp) (V.chord _ haX ap) h1

/-- "h(x)≥2" since the label of `x` occurs at a strict start: then `[A₀,A₁,a]` is positive. -/
theorem first_turn {a : P} (h : 2 ≤ (lab cup Q (q 0 0)).1) (haX : a ∈ X) (ha : IsSt cup Q a) : cup (q 0 0) (q 0 1) a := by
  have hK : 0 < K := by have := V.two; omega
  have h1 := first_cap B ((cell_one (x := q 0 0) (h := 2) (by norm_num)).2 h) (V.fan.rkO1 B hK)
  exact late_turn B ha ((V.fan.lt hK (by norm_num) (by norm_num)).trans (V.bar.gt _ haX)) h1

/-- "If b>a is a start of label 21 ... Every earlier point therefore turns positively into a,b. This includes A₁. It also forces [A₂,A₃,a] and [A₃,A₄,a]
negative." -/
theorem before_21 {a b : P} (haX : a ∈ X) (ha : IsSt cup Q a) (hbX : b ∈ X) (hab : a < b) (h : lab cup Q b = (2, 1)) :
    cup (q 0 1) a b ∧ ¬ cup (q 0 2) (q 0 3) a ∧ ¬ cup (q 0 3) (q 0 4) a := by
  have hK : 0 < K := by have := V.two; omega
  have g := (tag_iff (cup := cup) (Q := Q) (h := 2) (a := 1) (by norm_num) le_rfl).1 h
  obtain ⟨k1, k2⟩ := early B V.bar (V.enH B) ha.mem hbX (V.bar.gt _ haX) hab g.2.1 g.2.2.2
  refine ⟨?_, k2, V.bar.pen B haX⟩
  by_contra hc
  have h1 : q 0 1 < a := (V.fan.lt hK (by norm_num) (by norm_num)).trans (V.bar.gt _ haX)
  have h2 := one_le_rk (c := neg cup) (V.fan.mem hK (h := 1) (by norm_num)) ha.mem h1
  have h3 := rkD_step B.rule (V.fan.mem hK (h := 1) (by norm_num)) ha.mem (V.bar.mem _ hbX) h1 hab hc
  exact k1 (by omega)

end Lone

/-! ### The groups -/

section Groups

variable {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop} {X : Finset P} {Fam : Finset (Finset P)}

theorem mem_strict {i : ℕ} : i ∈ F.tab.strict ↔ 0 < i ∧ i < F.K := by
  simp only [Tab.strict, List.mem_map, List.mem_range]
  change (∃ a < F.K - 1, a + 1 = i) ↔ _
  exact ⟨fun ⟨a, h1, h2⟩ => by omega, fun h => ⟨i - 1, by omega, by omega⟩⟩

theorem mem_middle {i : ℕ} : i ∈ F.tab.middle ↔ 0 < i ∧ i + 1 < F.K := by
  simp only [Tab.middle, List.mem_map, List.mem_range]
  change (∃ a < F.K - 2, a + 1 = i) ↔ _
  exact ⟨fun ⟨a, h1, h2⟩ => by omega, fun h => ⟨i - 1, by omega, by omega⟩⟩

theorem mem_strictNames {v : Nm} (h : v ∈ F.tab.strictNames) : ∃ j, 0 < j ∧ j < F.K ∧ ∃ a < 6, v = .w j a := by
  simp only [Tab.strictNames, List.mem_flatMap, List.mem_map] at h
  obtain ⟨j, hj, a, ha, rfl⟩ := h
  have hj := mem_strict.1 hj
  exact ⟨j, hj.1, hj.2, a, by simp at ha; omega, rfl⟩

theorem gd_ok {v : Var → Prop} {l : L} {C : List Clause} (h : ¬ Tr v l → All v C) : All v (Tab.gd l C) := by
  unfold Tab.gd
  rw [all_map]
  intro c hc
  rw [good_cons]
  exact or_iff_not_imp_left.2 fun h1 => h h1 c hc

/-- "equivalent monotone label-count clauses" -/
theorem count_ok (d : Bool) {total : ℕ} (hd : ∀ j < F.K, lb cup Q d (pt (tip d j)) ∈ if d then six else six.drop 1)
    (hn : #(univ.image fun j : Fin F.K => lb cup Q d (pt (tip d j))) = total) : All (val cup Q F pt Y) (Tab.countC d total) := by
  classical
  let l := if d then six else six.drop 1
  have hl : l.Nodup := by cases d <;> decide
  let M := univ.image fun j : Fin F.K => lb cup Q d (pt (tip d j))
  have hM : ∀ t, val cup Q F pt Y (.ax (.used d t.1 t.2)) ↔ t ∈ M := fun t => by
    refine ⟨fun ⟨j, hj, h⟩ => mem_image.2 ⟨⟨j, hj⟩, mem_univ _, h⟩, fun h => ?_⟩
    obtain ⟨j, _, h⟩ := mem_image.1 h
    exact ⟨j, j.2, h⟩
  have hMl : M ⊆ l.toFinset := fun t ht => by
    obtain ⟨j, _, rfl⟩ := mem_image.1 ht
    exact List.mem_toFinset.2 (hd j j.2)
  have card : ∀ {s : List (ℕ × ℕ)} {n}, s ∈ l.sublistsLen n → s ⊆ l ∧ #s.toFinset = n := fun {s n} hs => by
    obtain ⟨h1, h2⟩ := List.mem_sublistsLen.1 hs
    exact ⟨h1.subset, by rw [List.toFinset_card_of_nodup (hl.sublist h1), h2]⟩
  unfold Tab.countC
  simp only [all_append, all_map, good_map, tr_neg, tr_pos, hM]
  constructor
  · intro s hs
    obtain ⟨m, h1, h2⟩ := budget_clause (M := M) (limit := total) hn.le (card hs).2
    exact ⟨m, List.mem_toFinset.1 h1, h2⟩
  · intro s hs
    obtain ⟨m, h1, h2⟩ := degrees_clause (M := M) (U := l.toFinset) (budget := total) hMl (fun t ht => List.mem_toFinset.2 ((card hs).1 (List.mem_toFinset.1 ht))) hn.ge
      (by rw [(card hs).2, List.toFinset_card_of_nodup hl])
    exact ⟨m, List.mem_toFinset.1 h1, h2⟩

/-- `price`, `any` -/
theorem drop_ok (G : Gen cup Q F pt) {permit : List L} {i : ℕ} (ht : F.types = six) (hY5 : ∀ d j, ∀ t ∈ six, Y 5 (2 * i + if d then 1 else 0) j (Tab.num t) ↔
      lb cup Q d (pt (tip d i)) = t ∧ lb cup Q d (pt (tip d j)) = t)
    (hY6 : ∀ d : Bool, Y 6 i (if d then 1 else 0) 0 ↔ ∃ j < F.K, j ≠ i ∧ ∃ t ∈ six, lb cup Q d (pt (tip d i)) = t ∧ lb cup Q d (pt (tip d j)) = t)
    (h6 : ∀ d, lb cup Q d (pt (tip d i)) ∈ six) (h : pt (.w i 5) ≠ pt .p → (∀ l ∈ permit, ¬ Tr (val cup Q F pt Y) l) →
      (∀ d, ∃ j < F.K, j ≠ i ∧ lb cup Q d (pt (tip d j)) = lb cup Q d (pt (F.root d)) ∧ pt (tip d j) ≠ pt (F.root d)) →
      ∀ d, ∃ j < F.K, j ≠ i ∧ lb cup Q d (pt (tip d j)) = lb cup Q d (pt (tip d i))) :
    All (val cup Q F pt Y) (F.tab.dropC permit i) := by
  have hJ : ∀ j, j ∈ (List.range F.tab.F.K).filter (· != i) ↔ j < F.K ∧ j ≠ i := fun j => by
    simp only [List.mem_filter, List.mem_range, bne_iff_ne]
    exact Iff.rfl
  have htt : F.tab.F.types = six := ht
  have tw : ∀ d j, ∀ t ∈ six, (Tr (val cup Q F pt Y) (Tab.twinL i d j t) ↔ lb cup Q d (pt (tip d i)) = t ∧ lb cup Q d (pt (tip d j)) = t) := fun d j t h => by
    unfold Tab.twinL
    rw [tr_andL]
    · exact Iff.rfl
    · exact hY5 d j t h
  unfold Tab.dropC
  simp only [all_append, all_flatMap, all_map, good_append, good_cons, good_nil, tr_neg, tr_pos, tr_eq G, or_false]
  refine ⟨⟨fun d _ => ⟨fun j _ t _ => ag_ok G i d j t, orC_ok ?_⟩, fun d _ => ⟨fun j _ t h1 => andC_ok (hY5 d j t (htt ▸ h1)), orC_ok ?_⟩⟩, fun d _ => ?_⟩
  · simp only [List.mem_flatMap, List.mem_map, hJ]
    constructor
    · rintro ⟨j, hj, hne, t, ht, h1⟩
      exact ⟨_, ⟨j, ⟨hj, hne⟩, t, ht, rfl⟩, (tr_agL G).2 h1⟩
    · rintro ⟨_, ⟨j, ⟨hj, hne⟩, t, ht, rfl⟩, h1⟩
      exact ⟨j, hj, hne, t, ht, (tr_agL G).1 h1⟩
  · simp only [List.mem_flatMap, List.mem_map, hJ, htt]
    refine (hY6 d).trans ⟨?_, ?_⟩
    · rintro ⟨j, hj, hne, t, ht, h1⟩
      exact ⟨_, ⟨j, ⟨hj, hne⟩, t, ht, rfl⟩, (tw d j t ht).2 h1⟩
    · rintro ⟨_, ⟨j, ⟨hj, hne⟩, t, ht, rfl⟩, h1⟩
      exact ⟨j, hj, hne, t, ht, (tw d j t ht).1 h1⟩
  · by_contra hc
    simp only [not_or, not_not] at hc
    obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := hc
    obtain ⟨j, hj, hne, h2⟩ := h g1 (fun l hl h1 => g5 ⟨l, hl, h1⟩) (fun d => by
      cases d
      · obtain ⟨j, hj, hne, t, _, h3, h4⟩ := g2
        exact ⟨j, hj, hne, h3.1.trans h3.2.symm, h4⟩
      · obtain ⟨j, hj, hne, t, _, h3, h4⟩ := g3
        exact ⟨j, hj, hne, h3.1.trans h3.2.symm, h4⟩) d
    exact g4 ((hY6 d).2 ⟨j, hj, hne, _, h6 d, rfl, h2⟩)

variable (D : Pic cup Q F pt Fam)

include D

/-- `local4`, bit 524288 -/
theorem wide_ok : All (val cup Q F pt Y) F.tab.wideC := by
  have G := D.gen
  unfold Tab.wideC
  simp only [all_append, all_flatMap, all_ite, all_ite']
  refine ⟨⟨fun j _ k _ _ l _ _ => path1_ok D.amb G _ j k l, fun i _ j _ _ k _ _ => path1_ok D.amb G i j k .p⟩, fun i _ j _ _ k _ _ => ?_⟩
  simp only [all_cons, all_nil, good_cons, good_nil, tr_not, tr_eq G, tr_sg, or_false, and_true]
  refine not_or_of_imp fun h => not_or_of_imp fun h1 => ?_
  rw [← h]
  exact h1

/-- `extra`, bit 32 -/
theorem step_ok : All (val cup Q F pt Y) F.tab.stepC := by
  have B := D.ban
  have G := D.gen
  unfold Tab.stepC
  simp only [all_flatMap, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_inc B G, tr_out B G, tr_cell B, or_false, and_true]
  intro i _ j _ _ h _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h3 => trans_two B (G.mem _) h1 h2 h3
  · exact not_or_of_imp fun _ => not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h3 => not_or_of_imp fun h4 => trans_three B h4 h2 h3
  · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h3 => trans_two' B (G.mem _) h1 h2 h3
  · exact not_or_of_imp fun _ => not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h3 => not_or_of_imp fun h4 => trans_three' B h4 h2 h3

variable (V : Lone cup Q F.K (fun i h => pt (.w i h)) (pt .p) X)

include V

theorem cornerP_ok : All (val cup Q F pt Y) Tab.cornerP := by
  have B := D.ban
  unfold Tab.cornerP
  simp only [all_cons, all_map, good_cons, good_nil, tr_not, tr_sg, tr_cell B, or_false]
  refine ⟨V.two_two B, fun h hh hc => ?_⟩
  have hh : h < 5 := by simp at hh; omega
  have hK : 0 < F.K := by have := V.two; omega
  exact V.bar.corner _ V.memp ⟨h, by omega⟩ (Fin.lt_def.2 hh) ((sg_iff (D.lt hK hh (by norm_num)) V.Hp).1 hc)

/-- `extra`, bit 64 -/
theorem mix2_ok (hst : ∀ i ∈ F.tab.strictNames, F.st i = true → IsSt cup Q (pt i)) (hen : ∀ i ∈ F.tab.strictNames, F.en i = true → IsEn cup Q (pt i)) :
    All (val cup Q F pt Y) F.tab.mix2C := by
  have B := D.ban
  have G := D.gen
  unfold Tab.mix2C
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G, tr_inc B G, tr_out B G, tr_cell B,
    or_false, and_true]
  intro i hi j hj _
  have mX : ∀ {v}, v ∈ F.tab.strictNames → pt v ∈ X := fun h => by
    obtain ⟨j, h0, hj, a, ha, rfl⟩ := mem_strictNames h
    exact V.mem j h0 hj a ha
  have li := mX hi
  have lj := mX hj
  have xi : pt (.w 0 5) < pt i := V.bar.gt _ li
  have xj : pt (.w 0 5) < pt j := V.bar.gt _ lj
  have mix : ∀ {a b : P}, a ∈ X → b ∈ X → a < pt .p → 3 ≤ rk cup Q (pt (.w 0 5)) a → 3 ≤ rkO cup Q b (pt .p) →
      b < a ∧ cup (pt (.w 0 5)) b a ∧ cup b a (pt .p) := fun {a b} ha hb hap h1 h2 => by
    have hbp := (rkO_mem (cup := cup) (Q := Q) (x := b) (y := pt .p) (by omega)).2.2
    exact mid B V.hH V.pQ (V.bar.mem _ ha) (V.bar.mem _ hb) (V.bar.gt _ ha) hap (V.bar.gt _ hb) hbp (V.chord _ ha hap) (V.chord _ hb hbp) h1 h2
  have mp : ∀ {b : Nm}, 3 ≤ rkO cup Q (pt b) (pt .p) → pt b < pt .p := fun {b} h => (rkO_mem (cup := cup) (Q := Q) (x := pt b) (y := pt .p) (by omega)).2.2
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun h => ?_⟩, fun h => ?_⟩
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 h2 => ?_
    exact lt_asymm h (mix li lj (h.trans (mp h2)) h1 h2).1
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_
    by_cases hjp : pt j < pt .p
    · exact (sg_iff xi h).2 (mix lj li hjp h1 h2).2.1
    · have e : pt j = pt .p := le_antisymm (V.le _ lj) (not_lt.1 hjp)
      rw [e] at h ⊢
      exact (sg_iff xi h).2 (V.chord _ li h)
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_
    by_cases hjp : pt j < pt .p
    · exact (sg_iff h hjp).2 (mix lj li hjp h1 h2).2.2
    · have e : pt j = pt .p := le_antisymm (V.le _ lj) (not_lt.1 hjp)
      rw [e]
      exact sg_same' _ _
  · exact not_or_of_imp fun g => not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => (sg_iff xi h1).2 (turn_two B g (G.mem _) (hst j hj h) xi h1 h2)
  · exact not_or_of_imp fun g => not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => not_or_of_imp fun h3 =>
      (sg_iff h1 h3).2 (turn_two' B g (G.mem _) (hen i hi h) h3 h1 h2)

/-- `ledges`: as `ledge2_ok` of SandSem.lean, which is stated with a low end. -/
theorem ledge3_ok : All (val cup Q F pt Y) F.tab.ledge2C := by
  have B := D.ban
  have G := D.gen
  unfold Tab.ledge2C
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G, tr_inc B G, tr_out B G, tr_cell B,
    or_false, and_true, List.mem_range]
  intro i hi h0
  have hi : i < F.K := hi
  have h0 := Nat.pos_of_ne_zero h0
  refine ⟨fun j hj hne => ⟨fun _ => ?_, fun _ => ?_⟩, ?_, ?_⟩
  · have hj : j < F.K := hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => hne (Or.inl h)
    have h3 := V.lt_p hj0 hj (h := 4) (by norm_num)
    exact not_or_of_imp fun g1 => not_or_of_imp fun g2 => not_or_of_imp fun g3 => or_iff_not_imp_left.2 fun g4 =>
      (sg_iff g2 h3).2 (pen_of B g1 (D.rk4 hi) g3 g2 h3 g4)
  · have hj : j < F.K := hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => hne (Or.inl h)
    have h3 := V.gt hj0 hj (h := 1) (by norm_num)
    exact not_or_of_imp fun g1 => not_or_of_imp fun g2 => not_or_of_imp fun g3 => or_iff_not_imp_left.2 fun g4 =>
      (sg_iff h3 g2).2 (pen_of' B g1 (D.rkO2 hi) g3 g2 h3 g4)
  · refine not_or_of_imp fun g1 => or_iff_not_imp_left.2 fun g2 => or_iff_not_imp_left.2 fun g3 => ?_
    have e0 : ((0 : Fin 6) : ℕ) = 0 := rfl
    have e3 : ((3 : Fin 6) : ℕ) = 3 := rfl
    have e4 : ((4 : Fin 6) : ℕ) = 4 := rfl
    have key := pre_of B g1 (D.six hi)
    simp only [e0, e3, e4] at key
    exact key (V.lt_p h0 hi (h := 4) (by norm_num)) g2 g3
  · refine not_or_of_imp fun g1 => or_iff_not_imp_left.2 fun g2 => or_iff_not_imp_left.2 fun g3 => ?_
    have e1 : ((1 : Fin 6) : ℕ) = 1 := rfl
    have e2 : ((2 : Fin 6) : ℕ) = 2 := rfl
    have e5 : ((5 : Fin 6) : ℕ) = 5 := rfl
    have key := pre_of' B g1 (D.six hi)
    simp only [e1, e2, e5] at key
    exact key (V.gt h0 hi (h := 1) (by norm_num)) g2 g3

/-- `sharpen`; `hb`: the last clause belongs to `b > 4`, which does not occur here. -/
theorem sharp2_ok {a b : ℕ} (hb : b ≤ 4) (hY : Y 0 0 0 0 ↔ ∃ i, 0 < i ∧ i < F.K ∧ 3 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)))
    (h5 : a = 5 → ∃ i, 0 < i ∧ i < F.K ∧ lab cup Q (pt (.w i 0)) = (2, 1)) : All (val cup Q F pt Y) (F.tab.sharpC a b) := by
  have B := D.ban
  have G := D.gen
  have hJ : ∀ i, i ∈ (List.range (F.tab.F.K - 1)).map (· + 1) ↔ 0 < i ∧ i < F.K := fun i => mem_strict
  have hY' : val cup Q F pt Y (.ax (.aux 0 0 0 0)) ↔ ∃ i, 0 < i ∧ i < F.K ∧ 3 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)) := hY
  have low1 : ∀ {i}, 0 < i → i < F.K → ∀ n, lab cup Q (pt (.w i 0)) = (n + 1, 1) → 1 ≤ n → ¬ Cell cup Q (pt (.w 0 5)) 1 (n + 1) ∧ ¬ 2 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)) :=
    fun {i} h0 hi n h _ => by
      have g := (tag_iff (cup := cup) (Q := Q) (h := n + 1) (a := 1) (by omega) le_rfl).1 h
      have hs := V.gt h0 hi (h := 0) (by norm_num)
      have := rk_one B (V.enH B) (G.mem (.w i 0)) hs g.2.2.2
      exact ⟨corner_hgt B (V.enH B) (G.mem _) hs g.2.2.2 g.2.1, by omega⟩
  -- what a high start gives for an end
  have hig : ∀ {i j}, 0 < i → i < F.K → 0 < j → j < F.K → 3 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)) → 3 ≤ rkO cup Q (pt (.w j 5)) (pt .p) →
      pt (.w j 5) < pt (.w i 0) ∧ cup (pt (.w 0 5)) (pt (.w j 5)) (pt (.w i 0)) ∧ cup (pt (.w j 5)) (pt (.w i 0)) (pt .p) ∧ Cell cup Q (pt (.w i 0)) 2 2 ∧
        CellR cup Q (pt (.w j 5)) 2 2 := fun h0 hi hj0 hj h1 h2 =>
    both_two B V.hH V.pQ (D.isSt hi) (D.isEn hj) (V.gt h0 hi (by norm_num)) (V.lt_p h0 hi (by norm_num)) (V.gt hj0 hj (by norm_num)) (V.cupS h0 hi)
      (V.chord _ (V.mem _ hj0 hj 5 (by norm_num))) h1 h2
  have two : ∀ {i}, 0 < i → i < F.K → 3 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)) → CellR cup Q (pt .p) 2 2 := fun h0 hi h1 =>
    V.two_p B (V.mem _ h0 hi 0 (by norm_num)) (D.isSt hi) (V.lt_p h0 hi (by norm_num)) h1
  have nl : ∀ {i j}, 0 < i → i < F.K → 0 < j → j < F.K → 3 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)) → ¬ CellR cup Q (pt (.w j 5)) 2 2 →
      (labR cup Q (pt .p)).1 < (labR cup Q (pt (.w j 5))).1 := fun h0 hi hj0 hj h1 h2 =>
    V.no_low B (V.mem _ h0 hi 0 (by norm_num)) (D.isSt hi) (V.lt_p h0 hi (by norm_num)) h1 (V.mem _ hj0 hj 5 (by norm_num)) (D.isEn hj) h2
  have sec1 : ∀ {j n}, labR cup Q (pt (.w j 5)) = (n, 1) → ¬ CellR cup Q (pt (.w j 5)) 2 2 := fun {j n} h h2 => by
    have := (cellR_two (by norm_num)).1 h2
    rw [h] at this
    norm_num at this
  have pdig : ∀ {i}, 0 < i → i < F.K → 3 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)) → 2 ≤ (labR cup Q (pt .p)).2 ∧ (labR cup Q (pt .p)).2 ≤ (labR cup Q (pt .p)).1 :=
    fun h0 hi h1 => ⟨(cellR_two (by norm_num)).1 (two h0 hi h1), sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := pt .p)⟩
  unfold Tab.sharpC Tab.occ
  simp only [all_append, all_flatMap, all_map, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, tr_lt G, tr_inc B G, tr_out B G,
    tr_cell B, tr_pos, or_false, and_true, hJ, hY']
  refine ⟨⟨⟨⟨fun i hi => ⟨?_, fun j hj => ?_⟩, orC_ok ?_⟩, fun j hj => ⟨⟨?_, ?_, ?_⟩, fun k hk => ?_⟩⟩, fun h => ?_⟩, fun h => absurd h (by omega)⟩
  · have hs := V.gt hi.1 hi.2 (h := 0) (by norm_num)
    refine ⟨or_iff_not_imp_left.2 fun hn => not_or_of_imp fun h => mixed_three B (G.mem _) hs h hn, not_or_of_imp fun h => two hi.1 hi.2 h, ?_, ?_, ?_, ?_⟩
    · exact not_or_of_imp fun h => (low1 hi.1 hi.2 1 h le_rfl).1
    · exact not_or_of_imp fun h => (low1 hi.1 hi.2 2 h (by norm_num)).1
    · exact not_or_of_imp fun h => (low1 hi.1 hi.2 1 h le_rfl).2
    · exact not_or_of_imp fun h => (low1 hi.1 hi.2 2 h (by norm_num)).2
  · have k := @hig i j hi.1 hi.2 hj.1 hj.2
    refine ⟨not_or_of_imp fun h1 => not_or_of_imp fun h2 => (k h1 h2).1, not_or_of_imp fun h1 => not_or_of_imp fun h2 => (k h1 h2).2.2.2.2,
      not_or_of_imp fun h1 => not_or_of_imp fun h2 => (k h1 h2).2.2.2.1, not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_,
      not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_, not_or_of_imp fun h1 => not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h3 => ?_⟩
    · exact (sg_iff (V.gt hj.1 hj.2 (h := 5) (by norm_num)) (k h1 h2).1).2 (k h1 h2).2.1
    · exact (sg_iff (k h1 h2).1 (V.lt_p hi.1 hi.2 (h := 0) (by norm_num))).2 (k h1 h2).2.2.1
    · exact cap_two' B (two hi.1 hi.2 h1) (G.mem _) h2 fun h4 => h3 (k h1 h4).1
  · refine hY'.trans ?_
    constructor
    · rintro ⟨i, h0, hi, h⟩
      exact ⟨_, List.mem_map.2 ⟨i, (hJ i).2 ⟨h0, hi⟩, rfl⟩, (tr_inc B G).2 h⟩
    · rintro ⟨l, hl, ht⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      have hi := (hJ i).1 hi
      exact ⟨i, hi.1, hi.2, (tr_inc B G).1 ht⟩
  · refine not_or_of_imp fun ⟨i, h0, hi, h1⟩ h => ?_
    have h : labR cup Q (pt (.w j 5)) = (1, 1) := h
    have g := nl h0 hi hj.1 hj.2 h1 (sec1 h)
    have := pdig h0 hi h1
    rw [h] at g
    simp only at g
    omega
  · refine not_or_of_imp fun ⟨i, h0, hi, h1⟩ h => ?_
    have h : labR cup Q (pt (.w j 5)) = (2, 1) := h
    have g := nl h0 hi hj.1 hj.2 h1 (sec1 h)
    have := pdig h0 hi h1
    rw [h] at g
    simp only at g
    omega
  · refine not_or_of_imp fun ⟨i, h0, hi, h1⟩ => not_or_of_imp fun h => ?_
    have h : labR cup Q (pt (.w j 5)) = (3, 1) := h
    have g := nl h0 hi hj.1 hj.2 h1 (sec1 h)
    have := pdig h0 hi h1
    rw [h] at g
    simp only at g
    exact Prod.ext (by change (labR cup Q (pt .p)).1 = 2; omega) (by change (labR cup Q (pt .p)).2 = 2; omega)
  · refine not_or_of_imp fun ⟨i, h0, hi, h1⟩ => not_or_of_imp fun h => ?_
    have h : labR cup Q (pt (.w j 5)) = (3, 1) := h
    exact V.not_before B (V.mem _ h0 hi 0 (by norm_num)) (D.isSt hi) (V.lt_p h0 hi (by norm_num)) h1 (V.mem _ hj.1 hj.2 5 (by norm_num)) (D.isEn hj.2) (sec1 h)
      (V.mem _ hk.1 hk.2 0 (by norm_num)) (D.isSt hk.2) (V.lt_p hk.1 hk.2 (by norm_num))
  · obtain ⟨i, h0, hi, h1⟩ := h5 h
    exact (low1 h0 hi 1 h1 le_rfl).1

/-- `sides`, "Threshold implications at the first pair before every later start": as `late_ok` of SandSem.lean. -/
theorem late3_ok {i j : ℕ} (h0 : 0 < i) (hi : i < F.K) (hj : j < F.K) : All (val cup Q F pt Y) (F.tab.lateC i j) := by
  have B := D.ban
  have G := D.gen
  unfold Tab.lateC
  simp only [all_append, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G, tr_inc B G, tr_cell B, or_false, and_true]
  have ht := D.isSt hj
  have h3 : 3 ≤ rk (neg cup) Q (pt (.w i 1)) (pt (.w i 2)) := (V.fan.first_sem B h0 hi).2
  have m1 : pt (.w i 1) < pt (.w i 2) := D.lt hi (by norm_num) (by norm_num)
  have m2 : pt (.w i 2) < pt (.w i 3) := D.lt hi (by norm_num) (by norm_num)
  have r2 : 2 ≤ rk cup Q (pt (.w i 1)) (pt (.w i 2)) := ((D.six hi).rk B.rule).2.1
  have r3 : 3 ≤ rk cup Q (pt (.w i 2)) (pt (.w i 3)) := ((D.six hi).rk B.rule).2.2.1
  refine ⟨⟨not_or_of_imp fun h => (sg_iff m1 h).2 (late_turn B ht h h3), not_or_of_imp fun h => ?_,
    not_or_of_imp fun h4 => not_or_of_imp fun h => (sg_iff m2 h).2 (late_turn B ht h h4), not_or_of_imp fun h4 => not_or_of_imp fun h => ?_⟩, fun n _ => ?_⟩
  · have := rk_step B.rule (G.mem _) (G.mem _) ht.mem m1 h (late_turn B ht h h3)
    change 3 ≤ rk cup Q _ _
    omega
  · have := rk_step B.rule (G.mem _) (G.mem _) ht.mem m2 h (late_turn B ht h h4)
    change 4 ≤ rk cup Q _ _
    omega
  · exact not_or_of_imp fun g1 => not_or_of_imp fun g2 => not_or_of_imp fun g3 => not_or_of_imp fun g4 => end_rank B (D.arc hi) (D.arc hj) g2 g3 g1 g4

end Groups

end Heptagon.Cover21.Base
