/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.LowerAlt

/-!
# lower.cpp: `tail` and `ridge`, the row R with a = 5, b = 4

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/lower.md, "Optional low-end and right-corner propagation".

Both routines occur in the row `546 962585057` only, and there `gy`, `ge` are the names `w 1 0`, `w 1 5` (`LowerKey.big`).
* `tail_ok`: a low end `q` (label 11 or 21) and `I(z,t)`.
* `ridge_ok`: the paths between the two isolated cups, "the right-corner option". `U = w (K-1) 0`, `P₁ = w (K-1) 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- Separation gives `D(A₄,s) ≥ 2`, so for `L(s) = 21` we get `I(A₄,s) = 1` and `h(A₄) = 1`: as `corner_hgt`, with `D(H,s) ≥ 2` as hypothesis. -/
theorem hgt_before (B : Ban cup Q) {H s : P} (hH : H ∈ Q) (hs : s ∈ Q) (h1 : H < s) (hD : 2 ≤ rk (neg cup) Q H s) (h : ¬ Cell cup Q s 2 2) {n : ℕ}
    (hn : ¬ Cell cup Q s 1 (n + 1)) : ¬ Cell cup Q H 1 n := fun h3 => by
  rcases young_turn B.rule le_rfl hs h1 h3 with h4 | h4
  · exact h ⟨H, h4, hD⟩
  · exact hn ⟨H, one_le_rk hH hs h1, h4⟩

/-- The digits of the label 21. -/
theorem digits_21 {x : P} (h : lab cup Q x = (2, 1)) : ¬ Cell cup Q x 2 2 ∧ ¬ Cell cup Q x 1 3 := by
  have g := (tag_iff (cup := cup) (Q := Q) (h := 2) (a := 1) (by norm_num) le_rfl).1 h
  exact ⟨g.2.2.2, g.2.1⟩

theorem digits_21' {x : P} (h : labR cup Q x = (2, 1)) : ¬ CellR cup Q x 2 2 ∧ ¬ CellR cup Q x 1 3 := digits_21 (P := Pᵒᵈ) (cup := rev cup) h

/-- "Take a low end q<p with O(q,p)≥3. Such an end exists since p has its own duplicate." -/
theorem Lone.exists_low {K : ℕ} {q : ℕ → ℕ → P} {p : P} {X : Finset P} (V : Lone cup Q K q p X) (B : Ban cup Q)
    (h : ∃ j < K, labR cup Q (q j 5) = (1, 1) ∨ labR cup Q (q j 5) = (2, 1)) : ∃ j < K, LowEnd cup Q (q j 5) p := by
  have hle : ∀ j < K, q j 5 ≤ p := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact V.Hp.le
    · exact V.le _ (V.mem j h0 hj 5 (by norm_num))
  have hp1 : (labR cup Q p).2 ≤ (labR cup Q p).1 := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := p)
  obtain ⟨i, hi, hne, he⟩ := V.repE
  -- the repeat of the label of `p`, if that label is low
  have rep : labR cup Q p = (1, 1) ∨ labR cup Q p = (2, 1) → ∃ j < K, LowEnd cup Q (q j 5) p := fun h2 =>
    ⟨i, hi, lowEnd_of B (V.fan.isEn B hi) V.pQ (lt_of_le_of_ne (hle i hi) hne) (by rw [he]; exact h2) (by rw [he]) V.enp.2⟩
  obtain ⟨j, hj, h1⟩ := h
  by_cases hjp : q j 5 = p
  · exact rep (hjp ▸ h1)
  · by_cases h2 : (labR cup Q (q j 5)).1 ≤ (labR cup Q p).1
    · exact ⟨j, hj, lowEnd_of B (V.fan.isEn B hj) V.pQ (lt_of_le_of_ne (hle j hj) hjp) h1 h2 V.enp.2⟩
    · refine rep (Or.inl ?_)
      have h3 : (labR cup Q (q j 5)).1 ≤ 2 := by rcases h1 with h | h <;> rw [h] <;> norm_num
      have h4 := V.enp.2
      exact Prod.ext (by change (labR cup Q p).1 = 1; omega) (by change (labR cup Q p).2 = 1; omega)

section Groups

variable {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop} {X : Finset P} {Fam : Finset (Finset P)}

variable (D : Pic cup Q F pt Fam) (V : Lone cup Q F.K (fun i h => pt (.w i h)) (pt .p) X)
  (W : Ways cup Q F.K (fun i h => pt (.w i h)) (pt .p) X .R (pt (.w 1 0)) (pt (.w 1 5))) (hA : AltY Y .R)

include D V hA

/-- `tail` -/
theorem tail_ok (h2 : 2 ≤ F.K) (hY : Y 13 0 0 0 ↔ ∃ j, 0 < j ∧ j < F.K ∧ (labR cup Q (pt (.w j 5)) = (1, 1) ∨ labR cup Q (pt (.w j 5)) = (2, 1))) :
    All (val cup Q F pt Y) (F.tab.tailC (.w 1 0) (.w 1 5)) := by
  have B := D.ban
  have G := D.gen
  have hR : ∀ r : Nm × Nm, r ∈ (F.tab.strict.map fun i => ((.w i 0, .w i 5) : Nm × Nm)) ++ [(.w 1 0, .w 1 5)] → ∃ i, 0 < i ∧ i < F.K ∧ r = (.w i 0, .w i 5) := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have hi := mem_strict.1 hi
      exact ⟨i, hi.1, hi.2, rfl⟩
    · exact ⟨1, one_pos, by omega, List.mem_singleton.1 hr⟩
  have nc : ¬ Y 3 0 0 0 := fun h => by
    rcases hA.c.1 h with h | h <;> cases h
  have n11 : ∀ {j t}, j < F.K → t < F.K → labR cup Q (pt (.w j 5)) = (1, 1) → ¬ pt (.w j 5) < pt (.w t 0) := fun {j t} hj ht h h1 => by
    have := not_11 B (D.isSt ht) (G.mem (.w j 5)) h1
    rw [h] at this
    norm_num at this
  have low : Tr (val cup Q F pt Y) Tab.low ↔ Y 13 0 0 0 := Iff.rfl
  unfold Tab.tailC
  simp only [all_append, all_flatMap, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_lt G, tr_eq G, tr_inc B G, tr_core, low, or_false, and_true]
  refine ⟨⟨⟨⟨orC_ok (hY.trans ?_), fun q hq t ht => ⟨⟨?_, fun z hz => ?_⟩, fun b hb => ?_⟩⟩, fun _ _ => Or.inr (Or.inl nc)⟩, fun _ _ => Or.inr (Or.inl nc)⟩,
    fun i hi t ht => ?_⟩
  · constructor
    · rintro ⟨j, h0, hj, h⟩
      have hm : ((.w j 0, .w j 5) : Nm × Nm) ∈ (F.tab.strict.map fun i => ((.w i 0, .w i 5) : Nm × Nm)) ++ [(.w 1 0, .w 1 5)] :=
        List.mem_append_left _ (List.mem_map.2 ⟨j, mem_strict.2 ⟨h0, hj⟩, rfl⟩)
      rcases h with h | h
      · exact ⟨tag true (.w j 5) (1, 1), List.mem_flatMap.2 ⟨_, hm, by simp⟩, h⟩
      · exact ⟨tag true (.w j 5) (2, 1), List.mem_flatMap.2 ⟨_, hm, by simp⟩, h⟩
    · rintro ⟨l, hl, h⟩
      obtain ⟨r, hr, hl⟩ := List.mem_flatMap.1 hl
      obtain ⟨j, h0, hj, rfl⟩ := hR r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨j, h0, hj, Or.inl h⟩
      · exact ⟨j, h0, hj, Or.inr h⟩
  · obtain ⟨j, _, hj, rfl⟩ := hR q hq
    obtain ⟨m, _, hm, rfl⟩ := hR t ht
    exact not_or_of_imp fun h => n11 hj hm h
  · obtain ⟨j, _, hj, rfl⟩ := hR q hq
    obtain ⟨m, _, hm, rfl⟩ := hR t ht
    obtain ⟨n, hn0, hn, rfl⟩ := hR z hz
    refine not_or_of_imp fun h => not_or_of_imp fun h1 h4 => ?_
    have h : labR cup Q (pt (.w j 5)) = (1, 1) := h
    have hzt := (rk_mem (c := cup) (Q := Q) (x := pt (.w n 0)) (y := pt (.w m 0)) (le_trans (by norm_num) h4)).2.2
    have hte := (not_lt.1 (n11 hj hm h)).trans_lt h1
    have g1 : 1 ≤ (labR cup Q (pt (.w n 5))).2 := V.posE n hn
    have g2 : (labR cup Q (pt (.w n 5))).2 ≤ (labR cup Q (pt (.w n 5))).1 := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := pt (.w n 5))
    have L := lowEnd_of B (D.isEn hj) (G.mem (.w n 5)) h1 (Or.inl h) (by rw [h]; exact g1.trans g2) g1
    exact low_rk B (D.arc hn) (D.isSt hm) L.en hzt hte L.lt L.sec L.hgt L.rk h4
  · obtain ⟨j, _, hj, rfl⟩ := hR q hq
    obtain ⟨m, _, hm, rfl⟩ := hR t ht
    obtain ⟨n, _, hn, rfl⟩ := hR b hb
    refine not_or_of_imp fun h => not_or_of_imp fun h1 h4 => ?_
    obtain ⟨g1, g2⟩ := digits_21' (cup := cup) (Q := Q) (x := pt (.w j 5)) h
    exact g2 (one_two B (D.isEn hj) (D.isSt hm) (D.isSt hn) h1 h4 g1).1
  · have hi := mem_strict.1 hi
    obtain ⟨m, hm0, hm, rfl⟩ := hR t ht
    refine not_or_of_imp fun h => not_or_of_imp fun h1 h4 => ?_
    have h1 : pt (.w i 5) = pt .p := h1
    obtain ⟨j, _, hj, h⟩ := hY.1 h
    obtain ⟨l, hl, L⟩ := V.exists_low B ⟨j, hj, h⟩
    have hzt := (rk_mem (c := cup) (Q := Q) (x := pt (.w i 0)) (y := pt (.w m 0)) (le_trans (by norm_num) h4)).2.2
    have arc := D.arc hi.2
    rw [h1] at arc
    exact low_rk B arc (D.isSt hm) L.en hzt (V.lt_p hm0 hm (h := 0) (by norm_num)) L.lt L.sec L.hgt L.rk h4

include W

/-- `ridge`; `h5`: "The presence of five start labels ensures such an interior s because x has a repeat and A(U)≥2." -/
theorem ridge_ok {a : ℕ} (h3 : 3 ≤ F.K) (h5 : a = 5 → ∃ i, 0 < i ∧ i < F.K ∧ lab cup Q (pt (.w i 0)) = (2, 1)) :
    All (val cup Q F pt Y) (F.tab.ridgeC a) := by
  have B := D.ban
  have G := D.gen
  obtain ⟨X', E, hp⟩ := W.R rfl
  have hU : IsSt cup Q (pt (.w (F.K - 1) 0)) := D.isSt (by omega)
  have U2 : Cell cup Q (pt (.w (F.K - 1) 0)) 2 2 := E.dual.two_two (P := Pᵒᵈ) B.dual h3
  have bef : ∀ {i h}, 0 < i → i + 1 < F.K → h < 6 → pt (.w i h) < pt (.w (F.K - 1) 0) := fun h0 hi hh => E.bar'.gt _ (E.inner _ h0 hi _ hh)
  -- D(A₄,s) ≥ 2
  have pen4 : ∀ {i}, 0 < i → i + 1 < F.K → lab cup Q (pt (.w i 0)) = (2, 1) → ¬ Cell cup Q (pt (.w 0 4)) 1 2 := fun {i} h0 hi h => by
    have hv := E.inner i h0 hi 0 (by norm_num)
    have m1 : pt (.w 0 3) < pt (.w 0 4) := D.lt (by omega) (by norm_num) (by norm_num)
    have m2 : pt (.w 0 4) < pt (.w i 0) := (D.lt (j := 0) (a := 4) (b := 5) (by omega) (by norm_num) (by norm_num)).trans (E.bar.gt _ hv)
    have k1 := one_le_rk (c := neg cup) (G.mem (.w 0 3)) (G.mem (.w 0 4)) m1
    have k2 := rkD_step B.rule (G.mem (.w 0 3)) (G.mem (.w 0 4)) (G.mem (.w i 0)) m1 m2 (E.bar.pen B hv)
    obtain ⟨g1, g2⟩ := digits_21 h
    exact hgt_before B (G.mem _) (G.mem _) m2 (by omega) g1 g2
  have pen4' : ∀ {i}, 0 < i → i + 1 < F.K → labR cup Q (pt (.w i 5)) = (2, 1) → ¬ CellR cup Q (pt (.w (F.K - 1) 1)) 1 2 := fun {i} h0 hi h => by
    have hv := E.inner i h0 hi 5 (by norm_num)
    have m1 : pt (.w (F.K - 1) 1) < pt (.w (F.K - 1) 2) := D.lt (by omega) (by norm_num) (by norm_num)
    have m2 : pt (.w i 5) < pt (.w (F.K - 1) 1) := lt_trans (E.bar'.gt _ hv) (D.lt (j := F.K - 1) (a := 0) (b := 1) (by omega) (by norm_num) (by norm_num))
    have k0 : ¬ cup (pt (.w i 5)) (pt (.w (F.K - 1) 1)) (pt (.w (F.K - 1) 2)) := E.bar'.pen (P := Pᵒᵈ) B.dual hv
    have k1 := one_le_rkE (cup := cup) (G.mem (.w (F.K - 1) 1)) (G.mem (.w (F.K - 1) 2)) m1
    have k2 := rkE_step B.rule (G.mem (.w i 5)) (G.mem (.w (F.K - 1) 1)) (G.mem (.w (F.K - 1) 2)) m2 m1 k0
    obtain ⟨g1, g2⟩ := digits_21' h
    exact hgt_before (P := Pᵒᵈ) (cup := rev cup) B.dual (G.mem _) (G.mem _) m2 (show 2 ≤ rkE cup Q (pt (.w i 5)) (pt (.w (F.K - 1) 1)) by omega) g1 g2
  unfold Tab.ridgeC
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, tr_lt G, tr_eq G, tr_inc B G, tr_out B G,
    tr_cell B, or_false, and_true]
  refine ⟨⟨U2, fun i hi => ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, fun j hj => ⟨⟨?_, fun hij => ?_⟩, fun m hm => ⟨⟨?_, ?_⟩, fun hne => ⟨?_, ?_⟩⟩⟩⟩⟩, fun h => ?_⟩
  · have hi := mem_middle.1 hi
    exact hU.two_le B (G.mem _) (bef hi.1 hi.2 (by norm_num))
  · have hi := mem_middle.1 hi
    exact edge_after B (D.rk4 (by omega)) hU (bef hi.1 hi.2 (by norm_num))
  · have hi := mem_middle.1 hi
    exact not_or_of_imp fun h => pen4 hi.1 hi.2 h
  · have hi := mem_middle.1 hi
    exact not_or_of_imp fun h => pen4' hi.1 hi.2 h
  · have hi := mem_middle.1 hi
    refine not_or_of_imp fun h => ?_
    obtain ⟨g1, g2⟩ := digits_21' h
    exact corner_hgt (P := Pᵒᵈ) (cup := rev cup) B.dual hU (G.mem _) (bef hi.1 hi.2 (by norm_num)) g1 g2
  · have hi := mem_middle.1 hi
    have k := E.dual
    exact (sep_ok' D.amb G k.bar (k.fan.six (F.K - 1 - i) (by omega)) (k.inner (F.K - 1 - i) (by omega) (by omega))).2
  · have hi := mem_middle.1 hi
    exact (sep_ok D.amb G E.bar (D.six (by omega)) (E.inner i hi.1 hi.2)).2
  · have hi := mem_middle.1 hi
    have hj := mem_middle.1 hj
    exact not_or_of_imp fun h h1 => Base.no_21' B hU (D.isSt (by omega)) (G.mem _) h1 (bef hj.1 hj.2 (by norm_num)) h
  · have hi := mem_middle.1 hi
    have hj := mem_middle.1 hj
    have hiK : i < F.K := by omega
    have hjK : j < F.K := by omega
    have crs : ∀ k, 1 ≤ k → k ≤ 4 → pt (.w i k) = pt (.w j k) →
        ¬ (cup (pt (.w i (k - 1))) (pt (.w i k)) (pt (.w j (k + 1))) ∧ cup (pt (.w j (k - 1))) (pt (.w j k)) (pt (.w i (k + 1)))) := fun k h1 h4 e h => by
      refine D.cross hiK hjK hij h1 h4 e ⟨?_, ?_⟩
      · exact (sg_iff (D.lt hiK (by omega) (by omega)) (by rw [e]; exact D.lt hjK (by omega) (by omega))).2 h.1
      · exact (sg_iff (D.lt hjK (by omega) (by omega)) (by rw [← e]; exact D.lt hiK (by omega) (by omega))).2 h.2
    have m : ∀ {l a b}, l < F.K → a < b → b < 6 → pt (.w l a) < pt (.w l b) := fun hl hab hb => D.lt hl hab hb
    have hv : IsEn cup Q (pt (.w j 5)) := D.isEn hjK
    have w3 : 3 ≤ rkE cup Q (pt (.w i 3)) (pt (.w i 4)) := edge_after B (D.rk4 hiK) hU (bef hi.1 hi.2 (by norm_num))
    have o3 : 3 ≤ rkO cup Q (pt (.w i 2)) (pt (.w i 3)) := ((D.six hiK).rkO B.rule).2.2.1
    have o2 : 2 ≤ rkO cup Q (pt (.w i 3)) (pt (.w i 4)) := ((D.six hiK).rkO B.rule).2.2.2.1
    have tc : pt (.w j 5) < pt (.w i 2) → 3 ≤ rkE cup Q (pt (.w i 2)) (pt (.w i 3)) → cup (pt (.w j 5)) (pt (.w i 2)) (pt (.w i 3)) := fun h1 h2 =>
      late_turn (P := Pᵒᵈ) (cup := rev cup) B.dual hv h1 h2
    have td : pt (.w j 5) < pt (.w i 3) → cup (pt (.w j 5)) (pt (.w i 3)) (pt (.w i 4)) := fun h1 => late_turn (P := Pᵒᵈ) (cup := rev cup) B.dual hv h1 w3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine not_or_of_imp fun e => ?_
      by_contra hc
      simp only [not_or] at hc
      exact share_c B.rule (G.mem (.w i 1)) (G.mem (.w j 1)) (G.mem (.w i 2)) (G.mem (.w i 3)) (G.mem (.w j 3)) (m hiK (by norm_num) (by norm_num)) (m hjK (by norm_num) (by norm_num))
        (m hiK (by norm_num) (by norm_num)) (m hjK (by norm_num) (by norm_num)) (fun e h => crs 2 (by norm_num) (by norm_num) e ⟨h.1, by rw [← e]; exact h.2⟩) hc.1 hc.2 e
    · refine not_or_of_imp fun e => not_or_of_imp fun h1 h2 => ?_
      exact share_z B hU (D.rk4 hiK) (D.rk4 hjK) (bef hi.1 hi.2 (by norm_num)) (bef hj.1 hj.2 (by norm_num)) (fun e h => crs 3 (by norm_num) (by norm_num) e ⟨h.1, by rw [← e]; exact h.2⟩) h1 h2 e
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => (sg_iff h1 (m hiK (by norm_num) (by norm_num))).2 (tc h1 h2)
    · refine not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_
      have := rkO_step B.rule (G.mem _) (G.mem _) (G.mem _) h1 (m hiK (by norm_num) (by norm_num)) (tc h1 h2)
      change 4 ≤ rkO cup Q _ _
      omega
    · exact not_or_of_imp fun h1 => (sg_iff h1 (m hiK (by norm_num) (by norm_num))).2 (td h1)
    · refine not_or_of_imp fun h1 => ?_
      have := rkO_step B.rule (G.mem _) (G.mem _) (G.mem _) h1 (m hiK (by norm_num) (by norm_num)) (td h1)
      change 3 ≤ rkO cup Q _ _
      omega
  all_goals first
    | (have hi := mem_middle.1 hi
       have hj := mem_middle.1 hj
       have hv := E.inner j hj.1 hj.2 m (by simp at hm; omega)
       have ha := E.inner i hi.1 hi.2 0 (by norm_num)
       have k : 3 ≤ rk cup Q (pt (.w 0 5)) (pt (.w i 0)) → 3 ≤ rkO cup Q (pt (.w j m)) (pt (.w (F.K - 1) 0)) → pt (.w j m) < pt (.w i 0) ∧
          cup (pt (.w 0 5)) (pt (.w j m)) (pt (.w i 0)) ∧ cup (pt (.w j m)) (pt (.w i 0)) (pt (.w (F.K - 1) 0)) :=
         mid B (G.mem _) (G.mem _) (G.mem _) (G.mem _) (E.bar.gt _ ha) (E.bar'.gt _ ha) (E.bar.gt _ hv) (E.bar'.gt _ hv) (E.chord _ ha) (E.chord _ hv)
       first
         | exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => (k h1 h2).1
         | exact not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => (sg_iff h1 (E.bar'.gt _ hv)).2 (cup_of_low' B hU (G.mem _) (G.mem _) h1 (E.bar'.gt _ hv) h2)
         | exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => (sg_iff (E.bar.gt _ hv) (k h1 h2).1).2 (k h1 h2).2.1
         | exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => (sg_iff (k h1 h2).1 (E.bar'.gt _ ha)).2 (k h1 h2).2.2)
    | skip
  · obtain ⟨i, h0, hi, h1⟩ := h5 h
    refine pen4 h0 (lt_of_le_of_ne hi fun e => ?_) h1
    obtain rfl : i = F.K - 1 := by omega
    exact (digits_21 h1).1 U2

end Groups

end Heptagon.Cover21.Base
