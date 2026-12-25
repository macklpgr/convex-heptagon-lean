/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedOwnC

/-!
# isolated.py: bits 536870912, 1073741824, 2147483648, 17179869184, 34359738368

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md and check/details/wide.md.

`b29_ok`: the chord `y, p` in both directions. `LowQ`, `low_end`: a strict end `q` with second digit 1, first digit at most 2 and `O(q,p) ≥ 3`, if an end label is
11 or 21; its consequences `LowQ.corner`, `LowQ.first`, `LowQ.path`. `b30_ok`: the extra cup; `b31_ok`, `b35_ok`: low ends; `b34_ok`: the first corner, many labels.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Isolated

open FourCap Heptagon.Cnf
open Cover22 hiding Nm Tab isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen val tr_lt tr_inc tr_out tr_tag tr_sg tr_col L Clause
open Base (Nm Tab Frame isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen Pic good_append)

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {k : Key} {pt : Nm → P}
  {Fam : Finset (Finset P)} {p : P}

variable (V : Pict cup Q k pt Fam p) (hd : k.det = 1) (U : Alts cup Q k pt Fam p)

omit [∀ a b c, Decidable (cup a b c)] in
theorem yy_ne {i : ℕ} (hi : 1 ≤ i) (h : k.is .C = true) (hne : S i ≠ k.ctx.yy) : 1 < i := by
  rcases hi.eq_or_lt with rfl | h1
  · exact absurd (yy_C h).symm hne
  · exact h1

theorem labR_two {a : P} : CellR cup Q a 2 2 ↔ 2 ≤ (labR cup Q a).2 := cellR_two (by norm_num)

theorem lab_two {a : P} : Cell cup Q a 2 2 ↔ 2 ≤ (lab cup Q a).2 := cell_two (by norm_num)

/-! ### Bit 536870912 -/

include V

omit V in
theorem tr_longP (B : Ban cup Q) (G : Gen cup Q k.frame pt) {m : ℕ} : Tr (sem cup Q k pt) (k.ctx.longP m) ↔ ∃ j, (1 ≤ j ∧ j < k.K) ∧ j ≠ m ∧
    3 ≤ rkO cup Q (pt (E j)) (pt (E m)) := by
  unfold Ctx.longP
  simp only [any_flat, any_ite', any_cons, any_nil, or_false, mem_rg, ne_eq, tr_O B G (show 1 ≤ 3 by norm_num)]
  exact Iff.rfl

theorem Pict.y_le (Y : AltY cup Fam (pt H) (pt k.ctx.yy) p) {j : ℕ} (h1 : 1 ≤ j) (hK : j < k.K) : pt k.ctx.yy ≤ pt (S j) :=
  Y.first _ (V.inP hK (by norm_num)) (V.H_lt h1 hK (by norm_num))

theorem Pict.y_lt' (Y : AltY cup Fam (pt H) (pt k.ctx.yy) p) {j i : ℕ} (h1 : 1 ≤ j) (hK : j < k.K) (h0 : 0 < i) (hi : i < 6) : pt k.ctx.yy < pt (.w j i) :=
  (V.y_le Y h1 hK).trans_lt (V.lt hK h0 hi)

/-- `yl`: some start after `y` with `I(y,t) ≥ 3`. -/
theorem tr_longY (h : Tr (sem cup Q k pt) k.ctx.longY) : ∃ t ∈ starts Fam, pt k.ctx.yy < t ∧ 3 ≤ rk cup Q (pt k.ctx.yy) t := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.longY at h
  simp only [any_append, any_flat, any_ite', any_ite, any_cons, any_nil, or_false, mem_rg, tr_I B G (show 1 ≤ 3 by norm_num)] at h
  have key : ∀ {t}, 3 ≤ rk cup Q (pt k.ctx.yy) t → pt k.ctx.yy < t := fun h1 => (rk_mem (c := cup) (Q := Q) (le_trans (by norm_num) h1)).2.2
  rcases h with ⟨j, hj, _, h1⟩ | ⟨hE, h1⟩
  · exact ⟨_, V.inS hj.2, key h1, h1⟩
  · exact ⟨_, (V.ex hE).2, key h1, h1⟩

/-- The mixed calculation on the chord `y, p` for a start `t` and an end `q`. -/
theorem mid_y (Y : AltY cup Fam (pt H) (pt k.ctx.yy) p) {t q : P} (ht : t ∈ starts Fam) (hq : q ∈ ends Fam) (h1 : pt k.ctx.yy < t) (h2 : pt k.ctx.yy < q)
    (h3 : q < p) (h4 : 3 ≤ rk cup Q (pt k.ctx.yy) t) (h5 : 3 ≤ rkO cup Q q p) : Cell cup Q t 2 2 ∧ CellR cup Q q 2 2 := by
  have htp := V.st_lt_p ht
  have := mid_sec V.ban (V.mem _) V.pQ (V.posS ht).1 (V.posE hq).1 h1 htp h2 h3 (Y.chord _ (Side.starts_pts ht) h1 htp)
    (Y.chord _ (Side.ends_pts hq) h2 h3) h4 h5
  exact ⟨lab_two.2 this.1, labR_two.2 this.2⟩

set_option maxHeartbeats 1000000 in
theorem b29row_ok (Y : AltY cup Fam (pt H) (pt k.ctx.yy) p) {m : ℕ} (hm : m ∈ rg 1 k.K) : All (sem cup Q k pt) (k.ctx.b29row m) := by
  have B := V.ban
  have G := V.gen
  have hm := mem_rg.1 hm
  have hmK : m < k.K := hm.2
  unfold Ctx.b29row
  simp only [all_append]
  refine ⟨⟨⟨⟨def_ok _, def_ok _⟩, ?_⟩, ?_⟩, ?_⟩
  · clauses B G
    simp only [V.last_iff hmK, tr_longP B G]
    by_cases hp : pt (E m) = p
    swap
    · simp [hp]
    simp only [hp, not_true, false_or]
    imps
    intro i hi
    have hi : 1 ≤ i ∧ i < k.K := mem_rg.1 hi
    have hsp := V.lt_p (i := 0) hi.2 (by norm_num)
    have pr : ∀ {t}, t ∈ starts Fam → pt k.ctx.yy < t → (∃ j, (1 ≤ j ∧ j < k.K) ∧ j ≠ m ∧ 3 ≤ rkO cup Q (pt (E j)) p) → 3 ≤ rk cup Q (pt k.ctx.yy) t →
        Cell cup Q t 2 2 := fun ht h1 ⟨j, hj, hjm, h3⟩ h4 =>
      (mid_y V Y ht (V.inE hj.2) h1 (V.y_lt' Y hj.1 hj.2 (by norm_num) (by norm_num))
        (lt_of_le_of_ne (V.le_p hj.2 (by norm_num)) fun e => V.end_ne hj.2 hmK hjm (e.trans hp.symm)) h4 h3).1
    refine ⟨⟨fun _ h1 h2 => ?_, fun h h1 h2 => ?_⟩, fun j hj hjm => ⟨fun h1 h2 => ?_, fun _ => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩⟩
    · exact pr (V.inS hi.2) (rk_mem (c := cup) (Q := Q) (le_trans (by norm_num) h2)).2.2 h1 h2
    · have hi1 := yy_ne hi.1 h.1 h.2
      have hy1 : pt k.ctx.yy < pt (S i) := by
        rw [yy_C h.1]
        exact V.start_lt hi1 hi.2
      have hy2 := V.two_le (j := 1) (by omega)
      have hy3 := (V.posS (V.inS (j := 1) (by omega))).2
      have h3 : 3 ≤ rk cup Q (pt k.ctx.yy) (pt (S i)) := by
        refine three_le_rk B.rule (V.mem _) (V.mem _) hy1 ?_ ?_
        · rw [yy_C h.1]
          exact (congrArg Prod.fst h2).le.trans hy2
        · rw [yy_C h.1]
          exact (congrArg Prod.snd h2).le.trans hy3
      have := lab_two.1 (pr (V.inS hi.2) hy1 h1 h3)
      rw [h2] at this
      norm_num at this
    · have hj : 1 ≤ j ∧ j < k.K := mem_rg.1 hj
      obtain ⟨t, ht, h3, h4⟩ := tr_longY V h1
      exact (mid_y V Y ht (V.inE hj.2) h3 (V.y_lt' Y hj.1 hj.2 (by norm_num) (by norm_num))
        (rkO_mem (cup := cup) (Q := Q) (le_trans (by norm_num) h2)).2.2 h4 h2).2
    · have hj : 1 ≤ j ∧ j < k.K := mem_rg.1 hj
      have h3 := V.y_lt' Y hj.1 hj.2 (i := 5) (by norm_num) (by norm_num)
      exact or_iff_not_imp_left.2 fun h4 => (sg_iff h3 h2).2 (Base.turn_two B h1 (V.mem _) (V.isSt hi.2) h3 h2 h4)
    · have hj : 1 ≤ j ∧ j < k.K := mem_rg.1 hj
      exact or_iff_not_imp_left.2 fun h4 => (sg_iff h2 hsp).2 (Base.turn_two' B h1 (V.mem _) (V.isEn hj.2) hsp h2 h4)
  · clauses B G
    simp only [V.last_iff hmK]
    by_cases hp : pt (E m) = p
    swap
    · simp [hp]
    simp only [hp, not_true, false_or]
    imps
    intro j hj hjm
    have hj : 1 ≤ j ∧ j < k.K := mem_rg.1 hj
    have hye := V.y_lt' Y hj.1 hj.2 (i := 5) (by norm_num) (by norm_num)
    have hep : pt (E j) < p := lt_of_le_of_ne (V.le_p hj.2 (by norm_num)) fun e => V.end_ne hj.2 hmK hjm (e.trans hp.symm)
    have dom : Tr (sem cup Q k pt) k.ctx.longY → (labR cup Q (pt (E j))).1 ≤ (labR cup Q p).1 → (labR cup Q (pt (E j))).2 ≤ (labR cup Q p).2 →
        2 ≤ (labR cup Q (pt (E j))).2 := fun h1 h2 h3 => by
      obtain ⟨t, ht, h4, h5⟩ := tr_longY V h1
      exact labR_two.1 (mid_y V Y ht (V.inE hj.2) h4 hye hep h5 (three_le_rkO B.rule (V.mem _) V.pQ hep h2 h3)).2
    have hsec : (labR cup Q p).2 ≤ (labR cup Q p).1 := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (x := p)
    refine ⟨⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩, fun i hi h1 h2 h3 h4 => ?_⟩
    · have h2 := labR_two.1 h2
      have := dom h1 (by rw [h3]; dsimp only; omega) (by rw [h3]; dsimp only; omega)
      rw [h3] at this
      norm_num at this
    · have h2 := labR_two.1 h2
      have := dom h1 (by rw [h3]; dsimp only; omega) (by rw [h3]; dsimp only; omega)
      rw [h3] at this
      norm_num at this
    · have h2 := labR_two.1 h2
      by_contra h4
      have h5 : (labR cup Q p).1 ≠ 2 := fun e => h4 (Prod.ext e (by dsimp only; omega))
      have := dom h1 (by rw [h3]; dsimp only; omega) (by rw [h3]; dsimp only; omega)
      rw [h3] at this
      norm_num at this
    · have hi : 1 ≤ i ∧ i < k.K := mem_rg.1 hi
      obtain ⟨t, ht, h5, h6⟩ := tr_longY V h1
      have hyi := hye.trans h4
      have hip := V.lt_p (i := 0) hi.2 (by norm_num)
      have htp := V.st_lt_p ht
      refine Base.not_after_two' B h2 (V.mem _) V.pQ (V.isEn hj.2) (fun h => ?_) (V.isSt hi.2) (V.posS ht).1 hip h4 hye htp h5
        (Y.chord _ (V.inP hi.2 (by norm_num)) hyi hip) (Y.chord _ (Side.starts_pts ht) h5 htp) h6
      have := labR_two.1 h
      rw [h3] at this
      norm_num at this
  · clauses B G
    simp only [V.last_iff hmK]
    by_cases hp : pt (E m) = p
    swap
    · simp [hp]
    simp only [hp, not_true, false_or]
    imps
    intro j hj
    have hj : 1 ≤ j ∧ j < k.K := mem_rg.1 hj
    refine ⟨fun h1 => ?_, fun i hi _ h1 h2 => ?_⟩
    · have key : ¬ 3 ≤ rk cup Q (pt k.ctx.yy) (pt (.w j 5)) → ¬ 3 ≤ rk cup Q (pt k.ctx.yy) (pt (.w j 1)) → ¬ 3 ≤ rkE cup Q (pt (.w j 1)) (pt (.w j 2)) :=
        Base.pre_of' B h1 (V.path j hj.2) (V.y_lt' Y hj.1 hj.2 (by norm_num) (by norm_num))
      exact or_iff_not_imp_left.2 fun h2 => or_iff_not_imp_left.2 fun h3 => key h2 h3
    · have hi : 1 ≤ i ∧ i < k.K := mem_rg.1 hi
      have h3 := V.y_lt' Y hi.1 hi.2 (i := 1) (by norm_num) (by norm_num)
      have key : 4 ≤ rk (neg cup) Q (pt (S i)) (pt (.w i 1)) → ¬ 3 ≤ rk cup Q (pt k.ctx.yy) (pt (.w i 1)) →
          cup (pt k.ctx.yy) (pt (.w i 1)) (pt (.w j 1)) := fun h5 h4 => Base.pen_of' B h1 (V.pic.rkO2 hj.2) h5 h2 h3 h4
      exact or_iff_not_imp_left.2 fun h4 h5 => (sg_iff h3 h2).2 (key h5 h4)

include U

theorem b29_ok (h : k.is .C = true ∨ k.is .E = true) : All (sem cup Q k pt) k.ctx.b29 := by
  have B := V.ban
  have G := V.gen
  have Y := U.Y h
  unfold Ctx.b29
  rw [all_append]
  constructor
  · rw [all_flatMap]
    exact fun m hm => b29row_ok V Y hm
  · clauses B G
    imps
    intro hE i hi _ h1 h2
    refine or_iff_not_imp_left.2 fun h3 h4 => (sg_iff h1 h2).2 (Base.turn_two B h4 (V.mem _) (V.posS (V.ex hE).2).1 h1 h2 h3)

omit U

/-! ### Low ends -/

omit V in
variable (cup Q) in
/-- A strict end `q < p` with low second digit and `O(q,p) ≥ 3`. -/
structure LowQ (Fam : Finset (Finset P)) (H p q : P) : Prop where
  en : q ∈ ends Fam
  gt : H < q
  lt : q < p
  low : ¬ CellR cup Q q 2 2
  long : 3 ≤ rkO cup Q q p

/-- "It occurs on a strict end q<p, because B(H)≥2 and p has a repeat. It is dominated by R(p), so O(q,p)≥3." -/
theorem low_end (h : Tr (sem cup Q k pt) k.ctx.low) : ∃ q, LowQ cup Q Fam (pt H) p q ∧ ¬ CellR cup Q q 1 3 := by
  have B := V.ban
  unfold Ctx.low at h
  simp only [any_flat, any_map, tr_tag', List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨j, hj, t, ht, e⟩ := h
  have hj : j < k.K := hj
  have BH : 2 ≤ (labR cup Q (pt (E 0))).2 := labR_two.1 V.BH
  have ht : t.1 ≤ 2 ∧ t.2 = 1 := by rcases ht with rfl | rfl <;> exact ⟨by norm_num, rfl⟩
  have mk : ∀ i < k.K, pt (E i) < p → (labR cup Q (pt (E i))).1 ≤ 2 → (labR cup Q (pt (E i))).2 = 1 → 3 ≤ rkO cup Q (pt (E i)) p →
      ∃ q, LowQ cup Q Fam (pt H) p q ∧ ¬ CellR cup Q q 1 3 := by
    intro i hi h1 h2 h3 h4
    have h0 : 0 < i := Nat.pos_of_ne_zero fun e => by
      subst e
      omega
    refine ⟨pt (E i), ⟨V.inE hi, V.H_lt h0 hi (by norm_num), h1, fun h => ?_, h4⟩, fun h => ?_⟩
    · have := labR_two.1 h
      omega
    · have := (cellR_one (by norm_num)).1 h
      omega
  have hp := (V.posE V.p_ends).2
  by_cases hlow : (labR cup Q p).1 ≤ 2 ∧ (labR cup Q p).2 = 1
  · obtain ⟨i, hi, h1, h2⟩ := V.repE
    exact mk i hi h1 (h2 ▸ hlow.1) (h2 ▸ hlow.2) (three_le_rkO_of_labR B.rule (V.mem _) V.pQ h1 h2)
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have hne : pt (E j) < p := lt_of_le_of_ne (V.le_p hj (by norm_num)) fun e' => hlow (by rw [← e']; omega)
    have hs : (labR cup Q p).2 ≤ (labR cup Q p).1 := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (x := p)
    exact mk j hj hne (by omega) (by omega) (three_le_rkO B.rule (V.mem _) V.pQ hne (by omega) (by omega))

section LowQ

variable {q : P} (D : LowQ cup Q Fam (pt H) p q)

include D

theorem LowQ.isEn : IsEn cup Q q := (V.posE D.en).1

include hd in
/-- "The rank calculation at H,p gives I(H,t)≤2 for every strict start t, since otherwise B(q)≥2." -/
theorem LowQ.corner {t : P} (ht : t ∈ starts Fam) (h1 : pt H < t) : ¬ 3 ≤ rk cup Q (pt H) t := by
  have h2 := V.st_lt_p ht
  exact Base.low_mid V.ban (V.mem _) V.pQ (V.posS ht).1 (D.isEn V) h1 h2 D.gt D.lt (V.chord hd _ (Side.starts_pts ht) h1 h2)
    (V.chord hd _ (Side.ends_pts D.en) D.gt D.lt) D.low D.long

/-- "In C or E the same calculation at y,p gives I(y,t)≤2 at every later start, including actual starts outside the selection." -/
theorem LowQ.first (Y : AltY cup Fam (pt H) (pt k.ctx.yy) p) {t : P} (ht : t ∈ starts Fam) (h1 : pt k.ctx.yy < t) : ¬ 3 ≤ rk cup Q (pt k.ctx.yy) t := by
  have h2 := V.st_lt_p ht
  have h3 := Y.first q (Side.ends_pts D.en) D.gt
  have h4 : pt k.ctx.yy < q := by
    refine lt_of_le_of_ne h3 fun e => ?_
    -- `q` is the end of a member after `H`, whose start is not before `y`
    obtain ⟨X, hX, g1, g2⟩ := mem_ends.1 D.en
    obtain ⟨r, hr, hrX⟩ := exists_six V.iso.six hX
    have g3 : r 5 ≤ q := g2 _ (hrX ▸ mem_image_of_mem r (mem_univ 5))
    have g4 : r 0 < r 5 := hr.mono (by decide)
    rcases V.iso.iso0.start_cases hr.start with g5 | g5
    · have g6 := V.iso.iso0.unique V.ban hr (by rw [g5]; exact V.iso.iso0.start_lt)
      have g7 : q ∈ univ.image r := hrX.symm ▸ g1
      obtain ⟨i, _, hi⟩ := mem_image.1 g7
      exact absurd D.gt (not_lt.2 (hi ▸ g6 ▸ V.iso.iso0.le_H i))
    · exact absurd (Y.first _ (hr.live 0) g5) (not_le.2 (by rw [e]; exact g4.trans_le g3))
  exact Base.low_mid V.ban (V.mem _) V.pQ (V.posS ht).1 (D.isEn V) h1 h2 h4 D.lt (Y.chord _ (Side.starts_pts ht) h1 h2)
    (Y.chord _ (Side.ends_pts D.en) h4 D.lt) D.low D.long

/-- "For any six-cup s→p on live points and any later start t, one also has I(s,t)≤2." -/
theorem LowQ.path (h3 : ¬ CellR cup Q q 1 3) {X : Finset P} {s t : P} (hX : Arc cup Q X s p) (ht : t ∈ starts Fam) (h1 : s < t) : ¬ 3 ≤ rk cup Q s t :=
  Base.low_rk V.ban hX (V.posS ht).1 (D.isEn V) h1 (V.st_lt_p ht) D.lt D.low h3 D.long

include U in
/-- "Thus E is excluded by y′." -/
theorem LowQ.not_E (h : k.is .E = true) : False := by
  have Y := U.Y (Or.inr h)
  have h1 := V.y_lt h
  have h2 := three_le_rk_of_lab V.rule (V.mem _) (V.mem _) h1 (U.E h).2.2.symm
  rw [← yy_E h] at h1 h2
  exact D.first V Y (V.ex h).2 h1 h2

end LowQ

theorem Pict.arc {m : ℕ} (hm : m < k.K) (hp : pt (E m) = p) : ∃ X, Arc cup Q X (pt (S m)) p := ⟨_, hp ▸ V.pic.arc hm⟩

/-! ### Bit 2147483648 -/

theorem labsE_card {T : Finset (ℕ × ℕ)} (h : ∀ j < k.K, labR cup Q (pt (E j)) ∈ T) : k.b ≤ #T := by
  rw [← V.quota.numE]
  refine card_le_card fun t ht => ?_
  obtain ⟨j, rfl⟩ := mem_eLabs.1 ht
  exact h j j.2

theorem labsS_card {T : Finset (ℕ × ℕ)} (h : ∀ j < k.K, lab cup Q (pt (S j)) ∈ T) : k.a ≤ #T := by
  rw [← V.quota.numS]
  refine card_le_card fun t ht => ?_
  obtain ⟨j, rfl⟩ := mem_sLabs.1 ht
  exact h j j.2

theorem low_of {j : ℕ} (hj : j < k.K) (h : labR cup Q (pt (E j)) = (1, 1) ∨ labR cup Q (pt (E j)) = (2, 1)) : Tr (sem cup Q k pt) k.ctx.low := by
  unfold Ctx.low
  simp only [any_flat, any_map, tr_tag', List.mem_range, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  exact ⟨j, hj, h⟩

/-- "Take b≥5": one of the labels 11, 21 occurs. -/
theorem low_of_five (h : 5 ≤ k.b) : Tr (sem cup Q k pt) k.ctx.low := by
  by_contra h1
  have h2 : ∀ j < k.K, labR cup Q (pt (E j)) ∈ ({(2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := fun j hj => by
    have h3 := V.labE_mem hj
    have h4 : ¬ labR cup Q (pt (E j)) = (1, 1) := fun e => h1 (low_of V hj (Or.inl e))
    have h5 : ¬ labR cup Q (pt (E j)) = (2, 1) := fun e => h1 (low_of V hj (Or.inr e))
    simp only [codes, Base.six, List.mem_cons, List.not_mem_nil, or_false] at h3
    simp only [mem_insert, mem_singleton]
    tauto
  have := (labsE_card V h2).trans (card_le_four)
  omega

include U hd

/-- In C: a later start whose label is dominated by `L(y)` has `I(y,t) ≥ 3`. -/
theorem no_dom (hC : k.is .C = true) {q : P} (D : LowQ cup Q Fam (pt H) p q) {i : ℕ} (h2 : 2 ≤ i) (hi : i < k.K)
    (h3 : (lab cup Q (pt (S i))).1 ≤ (lab cup Q (pt (S 1))).1) (h4 : (lab cup Q (pt (S i))).2 ≤ (lab cup Q (pt (S 1))).2) : False := by
  have Y := U.Y (Or.inl hC)
  have h1 := V.start_lt (i := 1) (by omega) hi
  have h5 := three_le_rk V.rule (V.mem _) (V.mem _) h1 h3 h4
  rw [← yy_C hC] at h1 h5
  exact D.first V Y (V.inS hi) h1 h5

theorem b31_ok : All (sem cup Q k pt) k.ctx.b31 := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  unfold Ctx.b31
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨def_ok _, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · clauses B G
    exact low_of_five V
  · clauses B G
    intro hE h1
    obtain ⟨q, D, -⟩ := low_end V h1
    exact D.not_E V U hE
  · clauses B G
    imps
    intro hC i hi
    have hi : 2 ≤ i ∧ i < k.K := mem_rg.1 hi
    have h1 := V.start_lt (i := 1) (by omega) hi.2
    refine ⟨⟨fun h2 h3 => ?_, fun h2 h3 => ?_⟩, fun l _ h2 h3 h4 => ?_⟩
    · obtain ⟨q, D, -⟩ := low_end V h2
      have Y := U.Y (Or.inl hC)
      rw [← yy_C hC] at h1 h3
      exact D.first V Y (V.inS hi.2) h1 h3
    · obtain ⟨q, D, -⟩ := low_end V h2
      have g1 := V.two_le (j := 1) (by omega)
      have g2 : 1 ≤ (lab cup Q (pt (S 1))).2 := (V.posS (V.inS (j := 1) (by omega))).2
      exact no_dom V hd U hC D hi.1 hi.2 (by rw [h3]; exact g1) (by rw [h3]; exact g2)
    · obtain ⟨q, D, -⟩ := low_end V h2
      have e := (h3.trans h4.symm).trans (U.C hC).symm
      exact no_dom V hd U hC D hi.1 hi.2 (by rw [e]) (by rw [e])
  · clauses B G
    intro m hm i hi _
    have hm := mem_rg.1 hm
    have hi := mem_rg.1 hi
    have hmK : m < k.K := hm.2
    simp only [V.last_iff hmK]
    imps
    intro hp h1 h2
    obtain ⟨q, D, h3⟩ := low_end V h1
    obtain ⟨X, hX⟩ := V.arc hmK hp
    exact D.path V h3 hX (V.inS hi.2) h2
  · clauses B G
    imps
    intro i hi h1
    have hi := mem_rg.1 hi
    obtain ⟨q, D, h3⟩ := low_end V h1
    exact D.corner V hd (V.inS hi.2) (V.H_lt hi.1 hi.2 (by norm_num))

/-! ### Bit 1073741824 -/

omit U hd in
theorem extra_ok (h30 : k.on 30 = true) (hH : pt H < pt (.old 0 0)) : All (sem cup Q k pt) k.ctx.extraC := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  have X := V.old h30
  have h6 := X.six V.pic.sub
  have hs := V.posS X.start
  have he := V.posE X.last
  have lt : ∀ {a b : ℕ}, a < b → b < 6 → pt (.old 0 a) < pt (.old 0 b) := fun {a b} h1 h2 => h6.mono (a := ⟨a, by omega⟩) (b := ⟨b, h2⟩) h1
  have hs1 : IsSt cup Q (pt (.old 0 0)) := hs.1
  have he1 : IsEn cup Q (pt (.old 0 5)) := he.1
  unfold Ctx.extraC
  simp only [all_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [all_flatMap, all_append, all_ite, List.mem_range, all_cons, all_nil, good_cons, good_nil, or_false, and_true]
    refine fun a ha b hb hab => ⟨⟨?_, ?_⟩, fun d hd hbd => ?_⟩
    · exact (tr_I B G (by omega)).2 (Base.Six.rk_all V.rule h6 (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) hab)
    · exact (tr_O B G (by omega)).2 (Base.Six.rkO_all V.rule h6 (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) hab)
    · exact tr_sig.2 (h6.sgn (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) (k := ⟨d, hd⟩) hab hbd)
  · clauses B G
    have h1 := young_st B hs.1 hs.2
    have h2 := young_en B he.1 he.2
    have h3 : 4 ≤ rkO cup Q (pt (.old 0 1)) (pt (.old 0 2)) := Base.Six.rkO_all V.rule h6 (i := 1) (j := 2) (by decide)
    refine ⟨h6.arc.toCc, edge_before B h3 V.isH (hH.trans (lt (by norm_num) (by norm_num))), h1.2.2, h1.1 1, h2.2.2, h2.1 1, ?_, ?_⟩
    · have g1 := lab_mem_six B hs.1 hs.2
      have g2 := Base.not_11' B V.isH hs.1.mem hH
      refine ⟨_, ?_, rfl⟩
      rcases List.mem_cons.1 g1 with g3 | g3
      · rw [g3] at g2
        norm_num at g2
      · exact g3
    · exact ⟨_, labR_mem_six B he.1 he.2, rfl⟩
  · clauses B G
    intro a ha
    have h1 : pt (.w 0 a) < pt H := V.lt (by omega) ha (by norm_num)
    have h2 := hH.trans (lt (a := 0) (b := 5) (by norm_num) (by norm_num))
    exact mt (sg_iff h1 h2).1 (V.iso.corner _ (V.inP (by omega) (by omega)) _ (X.live 5) h1 h2)
  · clauses B G
    imps
    exact fun i _ => ⟨hs1.two_le B (V.mem i), young_after B hs1, he1.two_le B (V.mem i), young_before B he1⟩

theorem b30_ok (h30 : k.on 30 = true) : All (sem cup Q k pt) k.ctx.b30 := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  have X := V.old h30
  obtain ⟨hC, hX⟩ := U.X h30
  have Y := U.Y (Or.inl hC)
  rw [yy_C hC] at Y
  have h6 := X.six V.pic.sub
  have hH : pt H < pt (.old 0 0) := V.gen.forced (.w 0 5, .old 0 0) (by
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [ite_eq_left h30]
    simp)
  have te : pt (.old 0 0) < pt (.old 0 5) := h6.mono (a := 0) (b := 5) (by decide)
  have yt : pt (S 1) ≤ pt (.old 0 0) := Y.first _ (X.live 0) hH
  have hst : pt (.old 0 0) ∈ starts Fam := X.start
  unfold Ctx.b30
  simp only [all_append]
  refine ⟨⟨⟨extra_ok V h30 hH, ?_⟩, ?_⟩, ?_⟩
  · clauses B G
    exact not_lt.2 yt
  · clauses B G
    intro m hm
    have hm := mem_rg.1 hm
    have hmK : m < k.K := hm.2
    simp only [V.last_iff hmK]
    by_cases hp : pt (E m) = p
    swap
    · simp [hp]
    simp only [hp, not_true, false_or]
    imps
    obtain ⟨e1, e2⟩ := hX m hmK hp
    have low : labR cup Q p = (1, 1) → ∃ q, LowQ cup Q Fam (pt H) p q ∧ ¬ CellR cup Q q 1 3 := fun e =>
      low_end V (low_of V hmK (Or.inl (by rw [hp]; exact e)))
    have hle : pt (.old 0 5) ≤ p := V.le_last _ (X.live 5)
    have before : labR cup Q p = (1, 1) → lab cup Q (pt (S m)) ≠ lab cup Q (pt x) → pt (.old 0 0) < pt (S m) := fun e h1 => by
      obtain ⟨q, D, h3⟩ := low e
      obtain ⟨X, hX⟩ := V.arc hmK hp
      refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) (e2 h1)
      exact D.path V h3 hX hst h2 (three_le_rk_of_lab V.rule (V.mem _) (V.mem _) h2 e1.symm)
    refine ⟨⟨⟨⟨not_lt.2 hle, fun h1 => ?_, fun h1 => ?_⟩, fun l _ => ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩⟩, fun i hi h1 h2 => ?_⟩, fun h1 h2 => ?_⟩
    · exact (sg_iff (hH.trans te) h1).2 (V.chord hd _ (X.live 5) (hH.trans te) h1)
    · exact (sg_iff (yt.trans_lt te) h1).2 (Y.chord _ (X.live 5) (yt.trans_lt te) h1)
    · exact e1.trans h1
    · refine or_iff_not_imp_left.2 fun h2 => lt_or_gt_of_ne (e2 fun e => h2 (e.symm.trans h1))
    · exact or_iff_not_imp_left.2 fun h2 h3 => before h3 fun e => h2 (e.symm.trans h1)
    · refine or_iff_not_imp_left.2 fun h2 h3 => ?_
      have h4 := before h3 fun e => h2 (e.symm.trans h1)
      obtain ⟨q, D, h5⟩ := low h3
      refine lt_of_le_of_ne hle fun e => ?_
      have hA : Arc cup Q (univ.image fun i : Fin 6 => pt (.old 0 i)) (pt (.old 0 0)) p := e ▸ h6.arc
      exact D.path V h5 hA (V.inS hmK) h4 (three_le_rk_of_lab V.rule (V.mem _) (V.mem _) h4 e1)
    · obtain ⟨q, D, h3⟩ := low h1
      obtain ⟨X, hX⟩ := V.arc hmK hp
      exact D.path V h3 hX (V.inS (mem_rg.1 hi).2) h2
    · obtain ⟨q, D, h3⟩ := low h1
      obtain ⟨X, hX⟩ := V.arc hmK hp
      exact D.path V h3 hX hst h2
  · clauses B G
    imps
    exact fun j _ l _ => ⟨fun h1 h2 h3 => three_le_rk_of_lab V.rule (V.mem _) (V.mem _) h3 (h1.trans h2.symm),
      fun h1 h2 h3 => three_le_rk_of_lab V.rule (V.mem _) (V.mem _) h3 (h2.trans h1.symm)⟩

/-! ### Bit 34359738368 -/

omit U hd in
theorem lowq_of {m : ℕ} (hp : pt (E m) = p) (h : Tr (sem cup Q k pt) (k.ctx.lowq m)) : ∃ q, LowQ cup Q Fam (pt H) p q := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.lowq at h
  simp only [any_map, sem_both, tr_not, tr_pin' B, tr_O B G (show 1 ≤ 3 by norm_num), List.mem_filter, bne_iff_ne] at h
  obtain ⟨q, ⟨hq, _⟩, h1, h2⟩ := h
  have hq : 1 ≤ q ∧ q < k.K := mem_rg.1 hq
  rw [hp] at h2
  exact ⟨pt (E q), V.inE hq.2, V.H_lt hq.1 hq.2 (by norm_num), (rkO_mem (cup := cup) (Q := Q) (le_trans (by norm_num) h2)).2.2, h1, h2⟩

/-- "At b=4 in E the end labels must be 22,31,32,33 ... In particular B(p)=B(H)≥2, and the end with label 31 forces lowq unless R(p)=22." -/
theorem e_four (h : k.is .E = true) (hb : k.b = 4) : labR cup Q p = (2, 2) := by
  have h11 : ∀ j < k.K, labR cup Q (pt (E j)) ∈ ({(2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := fun j hj => by
    have h3 := V.labE_mem hj
    have key : ¬ (labR cup Q (pt (E j)) = (1, 1) ∨ labR cup Q (pt (E j)) = (2, 1)) := fun e => by
      obtain ⟨q, D, -⟩ := low_end V (low_of V hj e)
      exact D.not_E V U h
    simp only [codes, Base.six, List.mem_cons, List.not_mem_nil, or_false] at h3
    simp only [mem_insert, mem_singleton]
    tauto
  have h31 : ∃ j < k.K, labR cup Q (pt (E j)) = (3, 1) := by
    by_contra! h1
    have h2 : ∀ j < k.K, labR cup Q (pt (E j)) ∈ ({(2, 2), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := fun j hj => by
      have h3 := h11 j hj
      have h4 := h1 j hj
      simp only [mem_insert, mem_singleton] at h3 ⊢
      tauto
    have := (labsE_card V h2).trans card_le_three
    omega
  obtain ⟨j, hj, e⟩ := h31
  have hB : 2 ≤ (labR cup Q p).2 := by
    rw [(U.E h).2.1]
    exact labR_two.1 V.BH
  obtain ⟨m, hm, hp⟩ := V.p_end
  have hpm := h11 m hm
  rw [hp] at hpm
  have hjp : pt (E j) < p := lt_of_le_of_ne (V.le_p hj (by norm_num)) fun e' => by
    rw [← e', e] at hB
    norm_num at hB
  have h0 : 0 < j := Nat.pos_of_ne_zero fun e' => by
    subst e'
    have := labR_two.1 V.BH
    rw [e] at this
    norm_num at this
  by_contra h22
  have h3 : 3 ≤ (labR cup Q p).1 := by
    simp only [mem_insert, mem_singleton] at hpm
    rcases hpm with e' | e' | e' | e'
    · exact absurd e' h22
    all_goals rw [e']
  refine LowQ.not_E V U (q := pt (E j)) ⟨V.inE hj, V.H_lt h0 hj (by norm_num), hjp, fun h => ?_, ?_⟩ h
  · have := labR_two.1 h
    rw [e] at this
    norm_num at this
  · exact three_le_rkO V.rule (V.mem _) V.pQ hjp (by rw [e]; exact h3) (by rw [e]; dsimp only; omega)

theorem b35_ok : All (sem cup Q k pt) k.ctx.b35 := by
  have B := V.ban
  have G := V.gen
  have K6 := V.six
  unfold Ctx.b35
  simp only [all_flatMap, all_append]
  intro m hm
  have hm := mem_rg.1 hm
  have hmK : m < k.K := hm.2
  refine ⟨⟨def_ok _, ?_⟩, ?_⟩
  · clauses B G
    intro i hi
    have hi := mem_rg.1 hi
    simp only [V.last_iff hmK]
    by_cases hp : pt (E m) = p
    swap
    · simp [hp]
    simp only [hp, not_true, false_or]
    imps
    refine ⟨⟨fun h => ?_, fun hC h h1 => ?_⟩, fun hmi h h1 h2 => ?_⟩
    · obtain ⟨q, D⟩ := lowq_of V hp h
      exact D.corner V hd (V.inS hi.2) (V.H_lt hi.1 hi.2 (by norm_num))
    · obtain ⟨q, D⟩ := lowq_of V hp h
      have g1 := hi.1
      have g2 := V.start_lt (i := 1) (j := i) (by omega) hi.2
      rw [← yy_C hC.1] at g2 h1
      exact D.first V (U.Y (Or.inl hC.1)) (V.inS hi.2) g2 h1
    · obtain ⟨q, D⟩ := lowq_of V hp h
      obtain ⟨X, hX⟩ := V.arc hmK hp
      exact Base.low_rk_two B hX (V.isSt hi.2) (D.isEn V) (V.start_lt hmi hi.2) (V.lt_p hi.2 (by norm_num)) D.lt D.low h1 D.long h2
  · clauses B G
    simp only [V.last_iff hmK]
    imps
    refine fun hE => ⟨fun hp h => ?_, fun hb hp => ?_⟩
    · obtain ⟨q, D⟩ := lowq_of V hp h
      exact D.not_E V U hE
    · rw [hp]
      exact e_four V hd U hE hb

/-! ### Bit 17179869184 -/

omit U hd in
theorem labS_five {j : ℕ} (hj : j < k.K) : lab cup Q (pt (S j)) ∈ fiveS :=
  mem_fiveS (V.two_le hj) (V.posS (V.inS hj)).2 sec_le_hgt ((V.isSt hj).hgt_le V.ban)

omit U hd in
/-- "Four or more start labels guarantee a strict start of first digit two since L(x) repeats." -/
theorem exists_two (h : 4 ≤ k.a) : ∃ j, 1 ≤ j ∧ j < k.K ∧ (lab cup Q (pt (S j))).1 = 2 := by
  by_contra! h1
  have h2 : ∀ j < k.K, lab cup Q (pt (S j)) ∈ ({(3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := fun j hj => by
    have h3 := labS_five V hj
    have h4 : (lab cup Q (pt (S j))).1 ≠ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · obtain ⟨i, h0, hi, e⟩ := V.repS
        exact e ▸ h1 i h0 hi
      · exact h1 j h0 hj
    simp only [fiveS, mem_insert, mem_singleton] at h3 ⊢
    rcases h3 with e | e | e | e | e <;> rw [e] at h4 ⊢ <;> simp_all
  have := (labsS_card V h2).trans card_le_three
  omega

omit U hd in
theorem exists_21 (h : k.a = 5) : ∃ j, 1 ≤ j ∧ j < k.K ∧ lab cup Q (pt (S j)) = (2, 1) := by
  by_contra! h1
  have h2 : ∀ j < k.K, lab cup Q (pt (S j)) ∈ ({(2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ)) := fun j hj => by
    have h3 := labS_five V hj
    have h4 : lab cup Q (pt (S j)) ≠ (2, 1) := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · obtain ⟨i, h0, hi, e⟩ := V.repS
        exact e ▸ h1 i h0 hi
      · exact h1 j h0 hj
    simp only [fiveS, mem_insert, mem_singleton] at h3 ⊢
    tauto
  have := (labsS_card V h2).trans card_le_four
  omega

omit U hd in
theorem cmp_ok {i j : ℕ} (hij : i < j) (hj : j < k.K) : All (sem cup Q k pt) (k.ctx.cmpC i j) := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.cmpC
  simp only [all_flatMap, all_ite', all_cons, all_nil, and_true]
  intro a _ b _ hab
  have hab : b.1 ≤ a.1 := not_lt.1 hab
  have hn : 1 ≤ if b.2 ≤ a.2 then 3 else 2 := by split_ifs <;> norm_num
  simp only [good_cons, good_nil, tr_not, tr_tag, tr_tag', tr_lt G, tr_I B G hn, tr_O B G hn, or_false, imp_or]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
  · have := Base.trans_rk V.rule (V.mem (S i)) (V.mem (S j)) (V.start_lt hij hj) (by rw [h1, h2]; exact hab)
    rwa [h1, h2] at this
  · have := Base.trans_rk' V.rule (V.mem (E i)) (V.mem (E j)) h3 (by rw [h1, h2]; exact hab)
    rwa [h1, h2] at this
  · have := Base.trans_rk' V.rule (V.mem (E j)) (V.mem (E i)) h3 (by rw [h1, h2]; exact hab)
    rwa [h1, h2] at this

omit U hd in
theorem beforelo_ok {i t : ℕ} (hi : i < k.K) (ht : t < k.K) (hit : i < t) (h : Tr (sem cup Q k pt) (k.ctx.beforelo i)) (h1 : pt (S t) < pt (E i)) :
    ¬ 3 ≤ rk cup Q (pt (S i)) (pt (S t)) := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.beforelo at h
  simp only [any_append, any_map, sem_both, tr_not, tr_lt G, tr_tag', List.mem_filter, bne_iff_ne] at h
  have pe := (V.posE (V.inE hi)).2
  have se := sec_le_hgt (P := Pᵒᵈ) (c := rev cup) (Q := Q) (x := pt (E i))
  have key : ∀ q < k.K, pt (E q) < pt (E i) → (labR cup Q (pt (E q))).1 ≤ 2 → (labR cup Q (pt (E q))).2 = 1 →
      (labR cup Q (pt (E q))).1 ≤ (labR cup Q (pt (E i))).1 → ¬ 3 ≤ rk cup Q (pt (S i)) (pt (S t)) := fun q hq h2 h3 h4 h5 => by
    have h6 : (labR cup Q (pt (E q))).2 ≤ (labR cup Q (pt (E i))).2 := h4.le.trans pe
    refine Base.low_rk B (V.pic.arc hi) (V.isSt ht) (V.isEn hq) (V.start_lt hit ht) h1 h2 (fun h => ?_) (fun h => ?_)
      (three_le_rkO V.rule (V.mem _) (V.mem _) h2 h5 h6)
    · have := labR_two.1 h
      omega
    · have := (cellR_one (by norm_num)).1 h
      omega
  have se' : (labR cup Q (pt (E i))).2 ≤ (labR cup Q (pt (E i))).1 := se
  rcases h with ⟨q, ⟨hq, _⟩, h2, h3⟩ | ⟨q, ⟨hq, _⟩, h2, h3, h4⟩
  · exact key q (mem_rg.1 hq).2 h2 (by rw [h3]; norm_num) (by rw [h3]) (by rw [h3]; dsimp only; omega)
  · refine key q (mem_rg.1 hq).2 h2 (by rw [h3]) (by rw [h3]) ?_
    have h5 := V.labE_mem hi
    rw [h3]
    dsimp only
    rcases List.mem_cons.1 h5 with e | e
    · exact absurd e h4
    · by_contra h6
      have h7 : (labR cup Q (pt (E i))).1 = 1 := by omega
      exact h4 (Prod.ext h7 (by dsimp only; omega))

theorem b34_ok : All (sem cup Q k pt) k.ctx.b34 := by
  have B := V.ban
  have G := V.gen
  have hr := V.rule
  have K6 := V.six
  have digits : ∀ {i h a}, 1 ≤ h → 1 ≤ a → lab cup Q (pt (S i)) = (h, a) → ¬ Cell cup Q (pt (S i)) 1 (h + 1) ∧ ¬ Cell cup Q (pt (S i)) 2 (a + 1) :=
    fun h1 h2 e => ⟨((tag_iff h1 h2).1 e).2.1, ((tag_iff h1 h2).1 e).2.2.2⟩
  have hO : ∀ {i}, 1 ≤ i → i < k.K → 2 ≤ rkO cup Q (pt H) (pt (S i)) := fun {i} h1 h2 => by
    have h3 := V.H_lt (i := 0) h1 h2 (by norm_num)
    have h4 := V.lt_p (i := 0) h2 (by norm_num)
    exact Base.two_le_rkO hr (V.mem _) (V.mem _) V.pQ h3 h4 (V.chord hd _ (V.inP h2 (by norm_num)) h3 h4)
  have elig : ¬ CellR cup Q (pt H) 2 3 → ∀ {i}, 1 ≤ i → i < k.K → Elig cup Q (pt (S i)) := fun h {i} h1 h2 =>
    Base.elig_of_corner (V.mem _) (V.H_lt h1 h2 (by norm_num)) (hO h1 h2) h
  have h21 : ∀ {i}, 1 ≤ i → i < k.K → lab cup Q (pt (S i)) = (2, 1) → ¬ Cell cup Q (pt H) 1 2 := fun {i} h1 h2 e => by
    have := digits (i := i) (by norm_num) (by norm_num) e
    exact Base.corner_hgt B V.isH (V.mem _) (V.H_lt h1 h2 (by norm_num)) this.2 this.1
  unfold Ctx.b34
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · clauses B G
    imps
    intro i hi
    have hi := mem_rg.1 hi
    refine ⟨⟨h21 hi.1 hi.2, fun e => ?_⟩, fun hC a _ b _ hab h1 h2 h3 => ?_⟩
    · have := digits (i := i) (by norm_num) (by norm_num) e
      exact Base.corner_hgt B V.isH (V.mem _) (V.H_lt hi.1 hi.2 (by norm_num)) this.2 this.1
    · obtain ⟨q, D, -⟩ := low_end V h1
      have g1 := hi.1
      exact no_dom V hd U hC.1 D (by omega) hi.2 (by rw [h2, h3]; exact hab.1) (by rw [h2, h3]; exact hab.2)
  · clauses B G
    imps
    refine fun ha => ⟨fun h1 h2 => ?_, fun hC h1 => ?_⟩
    · obtain ⟨q, D, -⟩ := low_end V h1
      obtain ⟨j, j1, j2, e⟩ := exists_two V ha
      have g1 := V.H_lt (i := 0) j1 j2 (by norm_num)
      have g2 : 3 ≤ (lab cup Q (pt (S j))).1 := (cell_one (by norm_num)).1 (Base.mixed_three B (V.mem _) g1 h2 (D.corner V hd (V.inS j2) g1))
      omega
    · obtain ⟨q, D, -⟩ := low_end V h1
      by_contra! h2
      have hy := labS_five V (j := 1) (by omega)
      have hy2 : (lab cup Q (pt (S 1))).1 = 3 ∧ 2 ≤ (lab cup Q (pt (S 1))).2 := by
        simp only [fiveS, mem_insert, mem_singleton] at hy
        rcases hy with e | e | e | e | e
        · exact absurd e h2.1
        · exact absurd e h2.2.1
        · exact absurd e h2.2.2
        all_goals
          rw [e]
          norm_num
      have h3 : ∀ j < k.K, lab cup Q (pt (S j)) ∈ ({lab cup Q (pt (S 1)), (3, 3)} : Finset (ℕ × ℕ)) := fun j hj => by
        rw [mem_insert, mem_singleton]
        rcases Nat.lt_or_ge j 2 with h4 | h4
        · left
          interval_cases j
          · exact (U.C hC).symm
          · rfl
        · right
          have h5 := labS_five V hj
          have h6 := no_dom V hd U hC D h4 hj
          simp only [fiveS, mem_insert, mem_singleton] at h5
          rcases h5 with e | e | e | e | e
          · exact (h6 (by rw [e]; dsimp only; omega) (by rw [e]; dsimp only; omega)).elim
          · exact (h6 (by rw [e]; dsimp only; omega) (by rw [e]; dsimp only; omega)).elim
          · exact (h6 (by rw [e]; dsimp only; omega) (by rw [e]; dsimp only; omega)).elim
          · exact (h6 (by rw [e]; dsimp only; omega) (by rw [e]; dsimp only; omega)).elim
          · exact e
      have := (labsS_card V h3).trans card_le_two
      omega
  · clauses B G
    imps
    intro ha
    obtain ⟨j, j1, j2, e⟩ := exists_21 V ha
    refine ⟨⟨h21 j1 j2 e, fun hC h1 => ?_⟩, fun hL => ?_⟩
    · obtain ⟨q, D, -⟩ := low_end V h1
      rcases j1.eq_or_lt with rfl | h2
      · exact e
      · have g1 := V.two_le (j := 1) (by omega)
        have g2 : 1 ≤ (lab cup Q (pt (S 1))).2 := (V.posS (V.inS (j := 1) (by omega))).2
        exact (no_dom V hd U hC D h2 j2 (by rw [e]; exact g1) (by rw [e]; exact g2)).elim
    · rcases j1.eq_or_lt with rfl | h2
      · exact e
      · exact (no21L V (V.mem _) (V.L_lt hL h2 j2 (by norm_num)) e).elim
  · clauses B G
    imps
    intro j hj
    have hj := mem_rg.1 hj
    refine ⟨fun e h1 => ?_, fun e h1 => ?_⟩
    · have := Base.not_11 B (V.isSt (j := k.K - 1) (by omega)) (V.mem _) h1
      rw [e] at this
      norm_num at this
    · have g := (tagR_iff (by norm_num) (by norm_num)).1 e
      exact g.2.1 (Base.one_two B (V.isEn hj.2) (V.isSt (j := k.K - 2) (by omega)) (V.isSt (j := k.K - 1) (by omega)) h1
        (V.start_lt (i := k.K - 2) (j := k.K - 1) (by omega) (by omega)) g.2.2.2).1
  · simp only [all_flatMap, all_append]
    refine fun i hi => ⟨def_ok _, ?_⟩
    have hi := mem_rg.1 hi
    clauses B G
    imps
    intro t ht h1 h2
    have ht := mem_rg.1 ht
    exact beforelo_ok V hi.2 ht.2 ht.1 h1 h2
  · simp only [all_flatMap, all_append]
    intro i hi j hj
    have hi := mem_rg.1 hi
    have hj := mem_rg.1 hj
    have hjK : j < k.K := hj.2
    refine ⟨?_, cmp_ok V hj.1 hj.2⟩
    clauses B G
    refine or_iff_not_imp_left.2 fun h => ?_
    have hiK : i < k.K := hi.2
    exact V.pic.sel.first_lt ⟨i, hiK⟩ ⟨j, hjK⟩ (elig h hi.1 hiK) (elig h (i := j) (by omega) hjK) (V.start_lt hj.1 hjK)
  · clauses B G
    imps
    intro i hi
    have hi := mem_rg.1 hi
    have hHs := V.H_lt (i := 0) hi.1 hi.2 (by norm_num)
    have l01 : pt (.w 0 0) < pt (.w 0 1) := V.lt (by omega) (by norm_num) (by norm_num)
    have l1H : pt (.w 0 1) < pt H := V.lt (by omega) (by norm_num) (by norm_num)
    have l23 : pt (.w 0 2) < pt (.w 0 3) := V.lt (by omega) (by norm_num) (by norm_num)
    have l3H : pt (.w 0 3) < pt H := V.lt (by omega) (by norm_num) (by norm_num)
    refine ⟨⟨?_, ?_⟩, fun t ht => ?_⟩
    · refine (sg_iff l01 (l1H.trans hHs)).2 (Base.late_turn B (V.isSt hi.2) (l1H.trans hHs) ?_)
      exact Base.first_cap B ((cell_one (by norm_num)).2 (V.two_le (j := 0) (by omega))) (V.pic.rkO1 (j := 0) (by change 0 < k.K; omega))
    · exact or_iff_not_imp_left.2 fun h => Base.elig_rkE B (elig h hi.1 hi.2) (V.pic.rkO1 hi.2)
    · have ht := mem_rg.1 ht
      have key : lab cup Q (pt (S t)) = (2, 1) → ¬ 2 ≤ rk (neg cup) Q (pt (S i)) (pt (S t)) ∧ ¬ cup (pt (.w 0 2)) (pt (.w 0 3)) (pt (S i)) := fun e => by
        have g := digits (i := t) (by norm_num) (by norm_num) e
        exact Base.early B V.barrier V.isH (V.mem (S i)) (V.inT (j := t) (by omega) ht.2 (by norm_num)) hHs (V.start_lt ht.1 ht.2) g.1 g.2
      exact ⟨fun e => (key e).1, fun e => mt (sg_iff l23 (l3H.trans hHs)).1 (key e).2⟩

end Heptagon.Cover21.Isolated
