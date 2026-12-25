/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.SandFormula
public import Heptagon.Cover21.Sorted
public import Heptagon.Cover21.Ends

/-!
# The clause groups of sand.cpp hold in the picture

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/wide.md.

`Sandy cup Q K q p X`: `K` six-cups `q i`, the first one isolated at its end `H = q 0 5`, all points of the others in `X`, below the chord from `H` to `p`; one of
the later ends is low: its label is 11 or 21, and the label of `p` is not smaller in either digit. `Sandy.no_high`: then `I(H,t) ≤ 2` at every later start,
so every clause of `sharpen` with `I(H,s) ≥ 3` holds. The groups of `limits`, `sharpen`, `dune`, `chronology`, `autosort`, `ledges` and the low ends of `sand`
follow in the order of the generator. The three rows L, R, C are in Sand.lean.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- The low end `e`: `B(e) = 1`, `g(e) ≤ 2`, and `O(e,p) ≥ 3` by domination. -/
structure LowEnd (e p : P) : Prop where
  en : IsEn cup Q e
  lt : e < p
  sec : ¬ CellR cup Q e 2 2
  hgt : ¬ CellR cup Q e 1 3
  rk : 3 ≤ rkO cup Q e p

/-- An end with the label 11 or 21, and a later point `p` whose label is not smaller. -/
theorem lowEnd_of (B : Ban cup Q) {e p : P} (he : IsEn cup Q e) (hp : p ∈ Q) (hep : e < p) (h : labR cup Q e = (1, 1) ∨ labR cup Q e = (2, 1))
    (h1 : (labR cup Q e).1 ≤ (labR cup Q p).1) (h2 : 1 ≤ (labR cup Q p).2) : LowEnd cup Q e p := by
  have g1 : (labR cup Q e).1 ≤ 2 := by rcases h with h | h <;> simp [h]
  have g2 : (labR cup Q e).2 = 1 := by rcases h with h | h <;> rw [h]
  refine ⟨he, hep, fun h3 => ?_, fun h3 => ?_, three_le_rkO B.rule he.mem hp hep h1 (by omega)⟩
  · have := (cellR_two (by norm_num)).1 h3
    omega
  · have := (cellR_one (by norm_num)).1 h3
    omega

variable (cup Q) in
/-- One isolated cup, the chord from its end to `p`, a low end. -/
structure Sandy (K : ℕ) (q : ℕ → ℕ → P) (p : P) (X : Finset P) : Prop where
  fan : Fan cup Q K q
  two : 2 ≤ K
  memp : p ∈ Q
  mem : ∀ i, 0 < i → i < K → ∀ h < 6, q i h ∈ X
  le : ∀ v ∈ X, v ≤ p
  bar : Barrier cup Q X fun i : Fin 6 => q 0 i
  chord : ∀ v ∈ X, v < p → cup (q 0 5) v p
  mono : ∀ i j, i < j → j < K → q i 0 < q j 0
  low : ∃ j, 0 < j ∧ j < K ∧ LowEnd cup Q (q j 5) p

namespace Sandy

variable {K : ℕ} {q : ℕ → ℕ → P} {p : P} {X : Finset P} (V : Sandy cup Q K q p X) (B : Ban cup Q)

include V

theorem lt_p {i h : ℕ} (h0 : 0 < i) (hi : i < K) (hh : h < 5) : q i h < p :=
  (V.fan.lt hi hh (by norm_num)).trans_le (V.le _ (V.mem i h0 hi 5 (by norm_num)))

theorem gt {i h : ℕ} (h0 : 0 < i) (hi : i < K) (hh : h < 6) : q 0 5 < q i h := V.fan.gt h0 hi hh

theorem hH : q 0 5 ∈ Q := V.fan.mem (by have := V.two; omega) (by norm_num)

theorem cupS {i : ℕ} (h0 : 0 < i) (hi : i < K) : cup (q 0 5) (q i 0) p := V.chord _ (V.mem i h0 hi 0 (by norm_num)) (V.lt_p h0 hi (by norm_num))

include B

theorem enH : IsEn cup Q (q 0 5) := V.fan.isEn B (by have := V.two; omega)

/-- "In `sharpen` every flag for I(H,s)≥3 is false." -/
theorem no_high {i : ℕ} (h0 : 0 < i) (hi : i < K) : ¬ 3 ≤ rk cup Q (q 0 5) (q i 0) := by
  obtain ⟨j, hj, hjK, L⟩ := V.low
  exact low_mid B V.hH V.memp (V.fan.isSt B hi) L.en (V.gt h0 hi (by norm_num)) (V.lt_p h0 hi (by norm_num)) (V.gt hj hjK (by norm_num)) L.lt (V.cupS h0 hi)
    (V.chord _ (V.mem j hj hjK 5 (by norm_num)) L.lt) L.sec L.rk

/-- "O(H,s)≥2 by [H,s,p] positive" -/
theorem two_out {i : ℕ} (h0 : 0 < i) (hi : i < K) : 2 ≤ rkO cup Q (q 0 5) (q i 0) :=
  two_le_rkO B.rule V.hH (V.fan.isSt B hi).mem V.memp (V.gt h0 hi (by norm_num)) (V.lt_p h0 hi (by norm_num)) (V.cupS h0 hi)

/-- "In particular B(H)≥2." -/
theorem two_two : CellR cup Q (q 0 5) 2 2 := by
  have h1 : 1 < K := V.two
  exact ⟨q 1 0, V.two_out B one_pos h1, (V.fan.isSt B h1).two_le B V.hH (V.gt one_pos h1 (by norm_num))⟩

end Sandy

/-! ### The groups -/

section Groups

variable {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop} {X : Finset P} {Fam : Finset (Finset P)}

variable (D : Pic cup Q F pt Fam) (V : Sandy cup Q F.K (fun i h => pt (.w i h)) (pt .p) X)

include D V

theorem sharp_ok {a b : ℕ} (hY : Y 0 0 0 0 ↔ ∃ i, 0 < i ∧ i < F.K ∧ 3 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)))
    (h5 : a = 5 → ∃ i, 0 < i ∧ i < F.K ∧ lab cup Q (pt (.w i 0)) = (2, 1)) : All (val cup Q F pt Y) (F.tab.sharpC a b) := by
  have B := D.ban
  have G := D.gen
  have hJ : ∀ i, i ∈ (List.range (F.tab.F.K - 1)).map (· + 1) ↔ 0 < i ∧ i < F.K := fun i => by
    simp only [List.mem_map, List.mem_range]
    change (∃ a < F.K - 1, a + 1 = i) ↔ _
    exact ⟨fun ⟨a, h1, h2⟩ => by omega, fun h => ⟨i - 1, by omega, by omega⟩⟩
  have no : ¬ Y 0 0 0 0 := fun h => by
    obtain ⟨i, h0, hi, h3⟩ := hY.1 h
    exact V.no_high B h0 hi h3
  have no' : ¬ val cup Q F pt Y (.ax (.aux 0 0 0 0)) := no
  have t21 : ∀ {i}, 0 < i → i < F.K → lab cup Q (pt (.w i 0)) = (2, 1) → ¬ Cell cup Q (pt (.w 0 5)) 1 2 := fun {i} h0 hi h => by
    have g := (tag_iff (cup := cup) (Q := Q) (h := 2) (a := 1) (by norm_num) le_rfl).1 h
    exact corner_hgt B (V.enH B) (G.mem _) (V.gt h0 hi (h := 0) (by norm_num)) g.2.2.2 g.2.1
  unfold Tab.sharpC Tab.occ
  simp only [all_append, all_flatMap, all_map, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, tr_lt G, tr_inc B G, tr_out B G,
    tr_cell B, tr_pos, or_false, and_true, hJ]
  refine ⟨⟨⟨⟨fun i hi => ⟨?_, fun j _ => ?_⟩, orC_ok ?_⟩, fun i _ => ⟨⟨Or.inl no', Or.inl no', Or.inl no'⟩, fun _ _ => Or.inl no'⟩⟩, fun h => ?_⟩, fun _ => no'⟩
  · have hn := V.no_high B hi.1 hi.2
    have hs := V.gt hi.1 hi.2 (h := 0) (by norm_num)
    refine ⟨Or.inr (not_or_of_imp fun h => mixed_three B (G.mem _) hs h hn), Or.inl hn, not_or_of_imp (t21 hi.1 hi.2), not_or_of_imp fun h => ?_,
      not_or_of_imp fun h => ?_, not_or_of_imp fun h => ?_⟩
    · have g := (tag_iff (cup := cup) (Q := Q) (h := 3) (a := 1) (by norm_num) le_rfl).1 h
      exact corner_hgt B (V.enH B) (G.mem _) hs g.2.2.2 g.2.1
    · have g := (tag_iff (cup := cup) (Q := Q) (h := 2) (a := 1) (by norm_num) le_rfl).1 h
      have := rk_one B (V.enH B) (G.mem _) hs g.2.2.2
      exact not_le.2 (Nat.lt_succ_of_le this)
    · have g := (tag_iff (cup := cup) (Q := Q) (h := 3) (a := 1) (by norm_num) le_rfl).1 h
      have := rk_one B (V.enH B) (G.mem _) hs g.2.2.2
      exact not_le.2 (Nat.lt_succ_of_le this)
  · have hn := V.no_high B hi.1 hi.2
    exact ⟨Or.inl hn, Or.inl hn, Or.inl hn, Or.inl hn, Or.inl hn, Or.inl hn⟩
  · refine iff_of_false no' ?_
    rintro ⟨l, hl, ht⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have hi := (hJ i).1 hi
    exact V.no_high B hi.1 hi.2 ((tr_inc B G).1 ht)
  · obtain ⟨i, h0, hi, h1⟩ := h5 h
    exact t21 h0 hi h1

theorem dune_ok : All (val cup Q F pt Y) F.tab.duneC := by
  have B := D.ban
  have G := D.gen
  unfold Tab.duneC
  simp only [all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_out B G, tr_cell B, or_false, and_true, List.mem_range]
  refine ⟨V.two_two B, fun i hi => ?_⟩
  have hi : i < F.K - 1 := hi
  have hs := V.gt (i := i + 1) (h := 0) (by omega) (by omega) (by norm_num)
  have h2 := V.two_out B (i := i + 1) (by omega) (by omega)
  exact ⟨(D.isSt (by omega)).two_le B (G.mem _) hs, h2, or_iff_not_imp_left.2 (first_rkE B (G.mem _) hs h2 (D.rkO1 (by omega)))⟩

/-! ### Eligible starts -/

omit D V in
/-- One eligible pair `a, b`; the first two clauses say that a start is eligible if a named point shows it. -/
theorem elig_sem (B : Ban cup Q) {a b : P} (ha : IsSt cup Q a) (hab : 5 ≤ rkO cup Q a b) :
    (¬ Cell cup Q a 1 3 ∨ Elig cup Q a) ∧ (∀ u ∈ Q, ¬ u < a ∨ 3 ≤ rkE cup Q u a ∨ Elig cup Q a) ∧ (¬ Elig cup Q a ∨ ¬ 2 ≤ rkE cup Q a b) := by
  refine ⟨not_or_of_imp fun h => Or.inl ?_, fun u hu => not_or_of_imp fun h => or_iff_not_imp_left.2 fun h1 => Or.inr ⟨u, hu, h, by omega⟩,
    not_or_of_imp fun h h1 => ?_⟩
  · have h1 := (cell_one (by norm_num)).1 h
    have h2 := ha.hgt_le B
    change hgt cup Q a = 3
    omega
  · have := h.rkE_le B hab
    omega

omit D V in
/-- "Consequently b cannot start a six-cup or prepend any other path's last five vertices." -/
theorem elig_sem2 {S : P → P → P → Prop} (hS : ∀ a b c, S a b c ↔ sgn cup a b c) (B : Ban cup Q) {a b t v w : P} (hab : 5 ≤ rkO cup Q a b)
    (ht : IsSt cup Q t) (hv : 4 ≤ rkO cup Q v w) : (¬ Elig cup Q a ∨ ¬ b = t) ∧ (¬ Elig cup Q a ∨ ¬ b < v ∨ ¬ S b v w) := by
  constructor
  · refine not_or_of_imp fun h e => ?_
    obtain ⟨c, hc⟩ := ht
    have := h.not_start B hab (c := c)
    rw [e] at this
    omega
  · refine not_or_of_imp fun h => not_or_of_imp fun h1 h2 => ?_
    obtain ⟨hvQ, hw, hvw⟩ := rkO_mem (cup := cup) (Q := Q) (x := v) (y := w) (by omega)
    have hb := (rkO_mem (cup := cup) (Q := Q) (x := a) (y := b) (by omega)).2.1
    have := rkO_step B.rule hb hvQ hw h1 hvw ((sg_iff h1 hvw).1 ((hS _ _ _).1 h2))
    have := h.not_start B hab (c := v)
    omega

omit V in
theorem elig_ok (hY : ∀ i < F.K, Y 1 i 0 0 ↔ Elig cup Q (pt (.w i 0))) : All (val cup Q F pt Y) F.tab.eligC := by
  have B := D.ban
  have G := D.gen
  unfold Tab.eligC Tab.elg
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G, tr_eq G, tr_out B G, tr_cell B, tr_pos,
    or_false, and_true, List.mem_range]
  intro i hi
  have hi : i < F.K - 1 := hi
  have e : ∀ {j}, j < F.K - 1 → (val cup Q F pt Y (.ax (.aux 1 (j + 1) 0 0)) ↔ Elig cup Q (pt (.w (j + 1) 0))) := fun {j} hj => hY (j + 1) (by omega)
  rw [e hi]
  obtain ⟨k1, k2, k3⟩ := elig_sem B (D.isSt (j := i + 1) (by omega)) (D.rkO1 (j := i + 1) (by omega))
  refine ⟨⟨⟨k1, fun u _ _ => k2 _ (G.mem u)⟩, k3⟩, fun j hj hij => ?_⟩
  have hj : j < F.K - 1 := hj
  rw [e hj]
  refine ⟨elig_sem2 (S := sgn cup) (fun _ _ _ => Iff.rfl) B (D.rkO1 (j := i + 1) (by omega)) (D.isSt (j := j + 1) (by omega)) (D.rkO2 (j := j + 1) (by omega)),
    fun h => not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_⟩
  exact D.sel.first_lt ⟨j + 1, by omega⟩ ⟨i + 1, by omega⟩ h2 h1 (D.start_lt (i := j + 1) (j := i + 1) (by omega) (by omega) (by omega))

omit V in
/-- `autosort` -/
theorem sort_ok (d : Bool) (hY : ∀ i < F.K, Y 2 (if d then 1 else 0) i 0 ↔ if d then EligR cup Q (pt (.w i 5)) else Elig cup Q (pt (.w i 0))) :
    All (val cup Q F pt Y) (F.tab.sortC d) := by
  have B := D.ban
  have G := D.gen
  unfold Tab.sortC Tab.srt
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G, tr_lt' G, tr_eq G, tr_rnk B G,
    tr_cell B, tr_pos, or_false, and_true, List.mem_range]
  intro i hi
  have hi : i < F.K := hi
  cases d
  · have e : ∀ {j}, j < F.K → (val cup Q F pt Y (.ax (.aux 2 (if false = true then 1 else 0) j 0)) ↔ Elig cup Q (pt (.w j 0))) := fun {j} hj => hY j hj
    rw [e hi]
    obtain ⟨k1, k2, k3⟩ := elig_sem B (D.isSt hi) (D.rkO1 hi)
    refine ⟨⟨⟨k1, fun u _ _ => k2 _ (G.mem u)⟩, k3⟩, fun j hj hij => ?_⟩
    have hj : j < F.K := hj
    rw [e hj]
    have k := elig_sem2 (S := sgn cup) (fun _ _ _ => Iff.rfl) B (D.rkO1 hi) (D.isSt hj) (D.rkO2 hj)
    exact ⟨⟨not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp fun h3 => D.sel.first_lt ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 h3, k.1⟩, fun _ => k.2⟩
  · have e : ∀ {j}, j < F.K → (val cup Q F pt Y (.ax (.aux 2 (if true = true then 1 else 0) j 0)) ↔ EligR cup Q (pt (.w j 5))) := fun {j} hj => hY j hj
    rw [e hi]
    have r5 : ∀ {j}, j < F.K → 5 ≤ rkO (P := Pᵒᵈ) (rev cup) Q (pt (.w j 5)) (pt (.w j 4)) := fun hj => D.rk5 hj
    have r4 : ∀ {j}, j < F.K → 4 ≤ rkO (P := Pᵒᵈ) (rev cup) Q (pt (.w j 4)) (pt (.w j 3)) := fun hj => D.rk4 hj
    obtain ⟨k1, k2, k3⟩ := elig_sem (P := Pᵒᵈ) (cup := rev cup) B.dual (a := pt (.w i 5)) (b := pt (.w i 4)) (D.isEn hi) (r5 hi)
    refine ⟨⟨⟨k1, fun u _ _ => k2 _ (G.mem u)⟩, k3⟩, fun j hj hij => ?_⟩
    have hj : j < F.K := hj
    rw [e hj]
    have k := elig_sem2 (P := Pᵒᵈ) (cup := rev cup) (S := sgD cup) sgR B.dual (a := pt (.w i 5)) (b := pt (.w i 4)) (t := pt (.w j 5)) (r5 hi) (D.isEn hj) (r4 hj)
    exact ⟨⟨not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp fun h3 => D.sel.last_lt ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 h3, k.1⟩, fun _ => k.2⟩

/-! ### `chronology` -/

theorem late_ok {i j : ℕ} (h0 : 0 < i) (hi : i < F.K) (hj : j < F.K) : All (val cup Q F pt Y) (F.tab.lateC i j) := by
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

theorem before_ok {i j : ℕ} (h0 : 0 < i) (hi : i < F.K) (hj0 : 0 < j) (hj : j < F.K) : All (val cup Q F pt Y) (F.tab.beforeC i j) := by
  have B := D.ban
  have G := D.gen
  unfold Tab.beforeC
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_sg, tr_lt G, tr_out B G, tr_cell B, or_false, and_true,
    List.mem_range]
  intro _
  have hH := V.enH B
  have ht := D.isSt hj
  have he := D.isEn hi
  have h1 := V.gt h0 hi (h := 5) (by norm_num)
  have htp := V.lt_p hj0 hj (h := 0) (by norm_num)
  have ct := V.cupS hj0 hj
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun k hk hjk => ?_⟩, fun k hk hne _ => ?_⟩
  · exact not_or_of_imp fun h2 => or_iff_not_imp_right.2 fun h => low_low B ht he hH.mem (G.mem _) h1 h2 htp ct h
  · exact not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h => (sg_iff h1 h2).2 (low_cup B ht he.mem (G.mem _) h1 h2 htp ct h)
  · refine not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h => ?_
    have hep := h2.trans htp
    exact low_three B ht he hH.mem (G.mem .p) h1 h2 hep (V.chord _ (V.mem i h0 hi 5 (by norm_num)) hep) h
  · have hk : k < F.K := hk
    have hw := D.isSt hk
    have h3 := D.start_lt hj hk (not_le.1 hjk)
    refine ⟨⟨?_, ?_, ?_⟩, fun m hm hkm => ?_⟩
    · exact not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h => (one_two B he ht hw h2 h3 h).1
    · exact not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h => (one_two B he ht hw h2 h3 h).2.1
    · exact not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h => (one_two B he ht hw h2 h3 h).2.2
    · have hm : m < F.K := hm
      have h4 := D.start_lt hk hm (not_le.1 hkm)
      exact not_or_of_imp fun h2 => or_iff_not_imp_left.2 fun h => (sg_iff h3 h4).2 (one_three B he ht hw (D.isSt hm) h2 h3 h4 h)
  · have hk : k < F.K := hk
    have hw := D.isEn hk
    refine ⟨⟨?_, ?_⟩, fun m hm hne' _ => ?_⟩
    · exact not_or_of_imp fun h2 => not_or_of_imp fun h3 => or_iff_not_imp_left.2 fun h => (one_two' B ht hw he h3 h2 h).2.1
    · exact not_or_of_imp fun h2 => not_or_of_imp fun h3 => or_iff_not_imp_left.2 fun h => (sg_iff h1 h2).2 (one_corner B hH he hw ht h1 h2 h3 h)
    · have hm : m < F.K := hm
      exact not_or_of_imp fun h2 => not_or_of_imp fun h3 => not_or_of_imp fun h4 => or_iff_not_imp_left.2 fun h =>
        (sg_iff h2 h3).2 (one_three' B ht (D.isEn hm) hw he h4 h3 h2 h)

theorem chron_ok : All (val cup Q F pt Y) F.tab.chronC := by
  unfold Tab.chronC
  simp only [all_flatMap, all_append, all_ite, all_ite', List.mem_range]
  exact fun i hi h0 j hj hij => ⟨fun _ => late_ok D V (Nat.pos_of_ne_zero h0) hi hj,
    before_ok D V (Nat.pos_of_ne_zero h0) hi (Nat.pos_of_ne_zero fun h => hij (Or.inl h)) hj⟩

/-! ### `ledges` -/

theorem ledge2_ok : All (val cup Q F pt Y) F.tab.ledge2C := by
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

/-! ### Low ends -/

theorem lowEnd_ok (hE : ∀ i < F.K, 1 ≤ (labR cup Q (pt (.w i 5))).2) {i : ℕ} (h0 : 0 < i) (hi : i < F.K) : All (val cup Q F pt Y) (F.tab.lowEndC i) := by
  have B := D.ban
  have G := D.gen
  unfold Tab.lowEndC
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_lt G, tr_eq G, tr_inc B G, or_false, and_true,
    List.mem_range]
  intro j hj hij
  have hj : j < F.K := hj
  have hij := not_le.1 hij
  have ht := D.isSt hj
  have h1 := D.start_lt hi hj hij
  have key : ∀ {f}, LowEnd cup Q f (pt (.w i 5)) → pt (.w j 0) < pt (.w i 5) → ¬ 3 ≤ rk cup Q (pt (.w i 0)) (pt (.w j 0)) := fun L h2 =>
    low_rk B (D.arc hi) ht L.en h1 h2 L.lt L.sec L.hgt L.rk
  refine ⟨not_or_of_imp fun e => ?_, fun r hr hne _ => ⟨?_, ?_⟩⟩
  · obtain ⟨l, _, _, L⟩ := V.low
    rw [← show pt (.w i 5) = pt .p from e] at L
    refine key L ?_
    rw [show pt (.w i 5) = pt .p from e]
    exact V.lt_p (h0.trans hij) hj (h := 0) (by norm_num)
  · have g := hE i hi
    have g' := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := pt (.w i 5))
    have g' : (labR cup Q (pt (.w i 5))).2 ≤ (labR cup Q (pt (.w i 5))).1 := g'
    refine not_or_of_imp fun h => not_or_of_imp fun h2 => not_or_of_imp fun h3 => key (lowEnd_of B (D.isEn hr) (G.mem _) h2 (Or.inl h) ?_ g) h3
    rw [show labR cup Q (pt (.w r 5)) = (1, 1) from h]
    exact g.trans g'
  · have g := hE i hi
    have g' := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := pt (.w i 5))
    have g' : (labR cup Q (pt (.w i 5))).2 ≤ (labR cup Q (pt (.w i 5))).1 := g'
    have g2 := (labR_mem_six B (D.isEn hi) g)
    refine not_or_of_imp fun h => or_iff_not_imp_left.2 fun h11 => not_or_of_imp fun h2 => not_or_of_imp fun h3 =>
      key (lowEnd_of B (D.isEn hr) (G.mem _) h2 (Or.inr h) ?_ g) h3
    rw [show labR cup Q (pt (.w r 5)) = (2, 1) from h]
    change 2 ≤ (labR cup Q (pt (.w i 5))).1
    by_contra hc
    have x1 : (labR cup Q (pt (.w i 5))).1 = 1 := by omega
    have x2 : (labR cup Q (pt (.w i 5))).2 = 1 := by omega
    exact h11 (Prod.ext x1 x2)

end Groups

end Heptagon.Cover21.Base
