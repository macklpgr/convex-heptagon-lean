/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.SandSem

/-!
# The rows L, R, C of sand.cpp: the clauses of `sand`; the low end

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/wide.md.

* `exists_low`: "Since at least five of the six end labels occur, at least one is low."
* `rowL_ok`: a second isolated cup, path 1. `rowR_ok`: the last cup is isolated on its right, `Ends`. `rowC_ok`: the upper chord from the start `y` of path 1.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- "Choose an end e with the least such label. We may choose e<p by repetition at p. Then R(e)≤R(p). The earlier isolated end H has B(H)≥2 ... Therefore e is
strict." -/
theorem exists_low (B : Ban cup Q) {K b : ℕ} {f : Fin K → P} {p : P} (hen : ∀ j, IsEn cup Q (f j)) (h6 : ∀ j, labR cup Q (f j) ∈ six)
    (hn : #(univ.image fun j => labR cup Q (f j)) = b) (hb : 5 ≤ b) (hp : ∃ j, f j = p) (hrep : ∃ j, f j ≠ p ∧ labR cup Q (f j) = labR cup Q p)
    (hle : ∀ j, f j ≤ p) (h0 : ∀ j : Fin K, j.val = 0 → 2 ≤ (labR cup Q (f j)).2) : ∃ j : Fin K, 0 < j.val ∧ LowEnd cup Q (f j) p := by
  obtain ⟨jp, hjp⟩ := hp
  have hp6 : labR cup Q p ∈ six := hjp ▸ h6 jp
  have d6 : ∀ t ∈ six, 1 ≤ t.1 ∧ 1 ≤ t.2 ∧ (t ≠ (1, 1) → 2 ≤ t.1) := by decide
  obtain ⟨p1, p2, p3⟩ := d6 _ hp6
  have key : ∃ j, (labR cup Q (f j) = (1, 1) ∨ labR cup Q (f j) = (2, 1)) ∧ (labR cup Q (f j)).1 ≤ (labR cup Q p).1 := by
    by_cases h1 : ∃ j, labR cup Q (f j) = (1, 1)
    · obtain ⟨j, h1⟩ := h1
      exact ⟨j, Or.inl h1, by rw [h1]; exact p1⟩
    · have h2 : ∃ j, labR cup Q (f j) = (2, 1) := by
        by_contra h2
        have hs : (univ.image fun j => labR cup Q (f j)) ⊆ {(2, 2), (3, 1), (3, 2), (3, 3)} := fun t ht => by
          obtain ⟨j, _, rfl⟩ := mem_image.1 ht
          have h3 := h6 j
          simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h3
          simp only [mem_insert, mem_singleton]
          rcases h3 with h3 | h3 | h3
          · exact absurd ⟨j, h3⟩ h1
          · exact absurd ⟨j, h3⟩ h2
          · exact h3
        have h3 := card_le_card hs
        have h4 : #({(2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) = 4 := by decide
        omega
      obtain ⟨j, h2⟩ := h2
      exact ⟨j, Or.inr h2, by rw [h2]; exact p3 fun h => h1 ⟨jp, by rw [hjp]; exact h⟩⟩
  have key2 : ∃ j, f j ≠ p ∧ (labR cup Q (f j) = (1, 1) ∨ labR cup Q (f j) = (2, 1)) ∧ (labR cup Q (f j)).1 ≤ (labR cup Q p).1 := by
    obtain ⟨j, h1, h2⟩ := key
    by_cases h3 : f j = p
    · obtain ⟨i, h4, h5⟩ := hrep
      exact ⟨i, h4, by rw [h5, ← h3]; exact h1, by rw [h5]⟩
    · exact ⟨j, h3, h1, h2⟩
  obtain ⟨j, h1, h2, h3⟩ := key2
  refine ⟨j, Nat.pos_of_ne_zero fun h => ?_, lowEnd_of B (hen j) (hjp ▸ (hen jp).mem) (lt_of_le_of_ne (hle j) h1) h2 h3 p2⟩
  have := h0 j h
  rcases h2 with h2 | h2 <;> rw [h2] at this <;> norm_num at this

section Rows

variable {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop} {X : Finset P} {Fam : Finset (Finset P)}

variable (D : Pic cup Q F pt Fam) (V : Sandy cup Q F.K (fun i h => pt (.w i h)) (pt .p) X)

include D V

/-- "In L repeat the separation argument at B for each later row." -/
theorem rowL_ok {X' : Finset P} (hB : Barrier cup Q X' fun j : Fin 6 => pt (.w 1 j)) (hp : pt .p ∈ X') {i : ℕ} (h1 : 1 < i) (hi : i < F.K)
    (hX : ∀ h < 6, pt (.w i h) ∈ X') : All (val cup Q F pt Y) (F.tab.sandL i) := by
  have B := D.ban
  have G := D.gen
  have h1K : 1 < F.K := h1.trans hi
  unfold Tab.sandL
  rw [all_append]
  refine ⟨?_, (sep_ok D.amb G hB (D.six hi) hX).1⟩
  simp only [all_append, all_flatMap, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, or_false, and_true]
  have hHV : pt (.w 0 5) < pt (.w 1 5) := V.gt one_pos h1K (by norm_num)
  have hVp : pt (.w 1 5) < pt .p := hB.gt _ hp
  refine ⟨no_21 B (V.enH B) (D.isEn h1K) (G.mem _) hHV (hB.gt _ (hX 0 (by norm_num))), fun j hj => ?_⟩
  have hj : j < 5 := by simp at hj; omega
  have m : pt (.w 1 j) < pt (.w 1 5) := D.lt h1K hj (by norm_num)
  have m0 : pt (.w 0 5) < pt (.w 1 j) := V.gt one_pos h1K (by omega)
  have cor : ∀ v ∈ X', ¬ cup (pt (.w 1 j)) (pt (.w 1 5)) v := fun v hv => hB.corner v hv ⟨j, by omega⟩ (Fin.lt_def.2 hj)
  refine ⟨(sg_iff m0 m).2 ?_, fun u hu hc => ?_⟩
  · exact (packet B.rule m0 m hVp (V.chord _ (V.mem 1 one_pos h1K 5 (by norm_num)) hVp)).resolve_right (cor _ hp)
  · have hu := hX u (by simp at hu; omega)
    exact cor _ hu ((sg_iff m (hB.gt _ hu)).1 hc)

/-- "In R write U for the start of the final isolated cup." -/
theorem rowR_ok {X' : Finset P} (E : Ends cup Q F.K (fun i h => pt (.w i h)) X') (h3 : 3 ≤ F.K) (hp : pt (.w (F.K - 1) 5) = pt .p)
    (h11 : ∀ i, 0 < i → i < F.K → labR cup Q (pt (.w i 5)) ≠ (1, 1)) :
    All (val cup Q F pt Y) ([[F.tab.eq (.w (F.tab.F.K - 1) 5) .p], [cell false (.w (F.tab.F.K - 1) 0) 2 2]] ++ F.tab.shoreC true ++
      Tab.no11C true ((List.range (F.tab.F.K - 1)).map (· + 1)) ++ (List.range (F.tab.F.K - 1)).flatMap fun i => if i = 0 then [] else F.tab.sandR i) := by
  have B := D.ban
  have G := D.gen
  have hU : IsSt cup Q (pt (.w (F.K - 1) 0)) := D.isSt (by omega)
  have bef : ∀ i, 0 < i → i < F.K - 1 → ∀ h < 6, pt (.w i h) < pt (.w (F.K - 1) 0) := fun i h0 hi h hh => E.bar'.gt _ (E.inner i h0 (by omega) h hh)
  simp only [all_append]
  refine ⟨⟨⟨?_, shore_ok E D.amb G true⟩, no11_ok fun i hi => ?_⟩, ?_⟩
  · simp only [all_cons, all_nil, good_cons, good_nil, tr_eq G, tr_cell B, or_false, and_true]
    exact ⟨hp, E.dual.two_two (P := Pᵒᵈ) B.dual h3⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hj : j < F.K - 1 := List.mem_range.1 hj
    exact h11 (j + 1) (by omega) (by omega)
  · unfold Tab.sandR
    simp only [all_append, all_flatMap, all_map, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, tr_lt G, tr_inc B G, tr_out B G, or_false,
      and_true, List.mem_range]
    intro i hi h0
    have hi : i < F.K - 1 := hi
    have h0 := Nat.pos_of_ne_zero h0
    have he := bef i h0 hi 5 (by norm_num)
    refine ⟨⟨⟨hU.two_le B (G.mem _) he, edge_after B (D.rk4 (by omega)) hU (bef i h0 hi 4 (by norm_num))⟩, fun h hh => ?_⟩, fun t ht ht0 => ?_⟩
    · have hh : h < 6 := by simp at hh; omega
      have hv := E.inner i h0 (by omega) h hh
      have m := bef i h0 hi h hh
      have m0 : pt (.w 0 5) < pt (.w i h) := E.bar.gt _ hv
      refine ⟨(sg_iff m0 m).2 (E.chord _ hv), fun j hj hc => ?_⟩
      have hj : 0 < j ∧ j < 6 := by simp at hj; omega
      have m1 : pt (.w (F.K - 1) 0) < pt (.w (F.K - 1) j) := D.lt (by omega) hj.1 hj.2
      have hc : cup (pt (.w i h)) (pt (.w (F.K - 1) 0)) (pt (.w (F.K - 1) j)) := (sg_iff m m1).1 hc
      have key : ¬ cup (pt (.w i h)) (pt (.w (F.K - 1) 0)) (pt (.w (F.K - 1) (5 - (5 - j)))) :=
        E.bar'.corner _ hv ⟨5 - j, by omega⟩ (Fin.lt_def.2 (by change 5 - j < 5; omega))
      rw [show 5 - (5 - j) = j by omega] at key
      exact key hc
    · have ht : t < F.K - 1 := ht
      have ht0 := Nat.pos_of_ne_zero ht0
      have hn := V.no_high B ht0 (by omega)
      refine ⟨not_or_of_imp fun g1 g2 => ?_, Or.inl hn, Or.inl hn, Or.inl hn⟩
      exact no_21' B hU (D.isSt (by omega)) (G.mem _) g2 (bef t ht0 ht 0 (by norm_num)) g1

/-- "the same calculation on the upper chord y,p gives I(y,t)≤2 for any actual later start t" -/
theorem no_high_y (hy : ∀ v ∈ X, pt (.w 1 0) < v → v < pt .p → cup (pt (.w 1 0)) v (pt .p)) {i : ℕ} (h1 : 1 < i) (hi : i < F.K) :
    ¬ 3 ≤ rk cup Q (pt (.w 1 0)) (pt (.w i 0)) := by
  have B := D.ban
  obtain ⟨l, hl, hlK, L⟩ := V.low
  have hyt : pt (.w 1 0) < pt (.w i 0) := D.start_lt (h1.trans hi) hi h1
  have hte : pt (.w i 0) < pt .p := V.lt_p (by omega) hi (h := 0) (by norm_num)
  have hyl : pt (.w 1 0) < pt (.w l 5) := by
    refine lt_of_le_of_lt ?_ (D.lt hlK (a := 0) (b := 5) (by norm_num) (by norm_num))
    rcases Nat.lt_or_ge 1 l with h | h
    · exact (D.start_lt (h1.trans hi) hlK h).le
    · rw [show l = 1 by omega]
  exact low_mid B (D.gen.mem _) (D.gen.mem _) (D.isSt hi) L.en hyt hte hyl L.lt (hy _ (V.mem i (by omega) hi 0 (by norm_num)) hyt hte)
    (hy _ (V.mem l hl hlK 5 (by norm_num)) hyl L.lt) L.sec L.rk

/-- "In C all starts after y avoid the label of x" -/
theorem ne_x (hy : ∀ v ∈ X, pt (.w 1 0) < v → v < pt .p → cup (pt (.w 1 0)) v (pt .p)) (hL : lab cup Q (pt (.w 1 0)) = lab cup Q (pt (.w 0 0)))
    {i : ℕ} (h1 : 1 < i) (hi : i < F.K) : lab cup Q (pt (.w i 0)) ≠ lab cup Q (pt (.w 0 0)) := fun h =>
  no_high_y D V hy h1 hi (three_le_rk_of_lab D.ban.rule (D.gen.mem _) (D.gen.mem _) (D.start_lt (h1.trans hi) hi h1) (hL.trans h.symm))

/-- "In C all starts after y avoid the label of x and the label 21 by domination. In particular if a=2 they all bear the same label." -/
theorem rowC_ok {a i : ℕ} (h0 : 0 < i) (hi : i < F.K) (hy : ∀ v ∈ X, pt (.w 1 0) < v → v < pt .p → cup (pt (.w 1 0)) v (pt .p))
    (hL : lab cup Q (pt (.w 1 0)) = lab cup Q (pt (.w 0 0))) (hs : 1 ≤ (lab cup Q (pt (.w 1 0))).2)
    (h2 : a = 2 → ∀ i j, 1 < i → 1 < j → i < F.K → j < F.K → lab cup Q (pt (.w i 0)) = lab cup Q (pt (.w j 0))) :
    All (val cup Q F pt Y) (F.tab.sandU a i) := by
  have B := D.ban
  have G := D.gen
  unfold Tab.sandU
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, tr_lt G, tr_inc B G, or_false, and_true,
    List.mem_range]
  refine ⟨fun u hu _ => not_or_of_imp fun g1 => not_or_of_imp fun g2 => ?_, fun h1 => ?_⟩
  · exact (sg_iff g1 g2).2 (hy _ (V.mem i h0 hi u (by simp at hu; omega)) g1 g2)
  · have hn := no_high_y D V hy h1 hi
    have hx := ne_x D V hy hL h1 hi
    have m : pt (.w 1 0) < pt (.w i 0) := D.start_lt (h1.trans hi) hi h1
    refine ⟨⟨⟨hn, fun h => ?_⟩, fun t _ => ⟨not_or_of_imp fun g1 g2 => ?_, fun h => ?_⟩⟩, fun h j hj hij => ?_⟩
    · have h : lab cup Q (pt (.w i 0)) = (2, 1) := h
      have g := not_11' B (V.enH B) (G.mem (.w 1 0)) (V.gt one_pos (h1.trans hi) (h := 0) (by norm_num))
      refine hn (three_le_rk B.rule (G.mem _) (G.mem _) m ?_ ?_)
      · change (lab cup Q (pt (.w i 0))).1 ≤ _
        rw [h]
        exact g
      · change (lab cup Q (pt (.w i 0))).2 ≤ _
        rw [h]
        exact hs
    · exact hx ((show lab cup Q (pt (.w i 0)) = t from g2).trans (show lab cup Q (pt (.w 0 0)) = t from g1).symm)
    · exact not_or_of_imp fun g => (h2 h i 2 h1 (by norm_num) hi (by omega)).trans g
    · have hj : j < F.K := hj
      have hij := not_le.1 hij
      exact three_le_rk_of_lab B.rule (G.mem _) (G.mem _) (D.start_lt hi hj hij) (h2 h i j h1 (h1.trans hij) hi hj)

end Rows

end Heptagon.Cover21.Base
