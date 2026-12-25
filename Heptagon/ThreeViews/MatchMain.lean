/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.ThreeViews.MatchSound

/-!
# The matching bounds from the three formulas

After "Three projections of a set without convex heptagons, and ES(7) at most 67" (hexagonmath.org/2612.07769), the two matching lemmas.

`twoSided_of_unsat`: `TwoSided` from the unsatisfiability of `two 9 1` and `two 7 3`. `oneSided_of_unsat`: `OneSided` from that of `weak 14`. Both sides
come from the same sorted matching `exists_match`; the right side is the left side of the reflected configuration (`mirN` maps the names).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.ThreeViews

open Cover22 FourCap Heptagon.Cnf

/-! ### From names to points -/

/-- The name occurs. -/
def Cfg.Has (C : Cfg) : Pt → Prop
  | .w a => a < 4
  | .p a => a < C.k
  | .e a => a < C.k
  | .H => True
  | .s a => a < C.l
  | .g a => a < C.l
  | .v a => a < 4 ∧ C.one = false

theorem Cfg.has_of_mem {C : Cfg} {i : Pt} (h : i ∈ C.names) : C.Has i := by
  unfold Cfg.names at h
  cases i <;> cases h1 : C.one <;> simp_all [Cfg.Has]

/-- The names after `H`, read from right to left, as names before `H`. -/
def mirN (l : ℕ) : Pt → Pt
  | .s i => .e (l - 1 - i)
  | .g i => .p (l - 1 - i)
  | .v i => .w (3 - i)
  | x => x

/-- The name before `H` occurs, with `k` pairs. -/
def HasL (k : ℕ) : Pt → Prop
  | .w a => a < 4
  | .p a => a < k
  | .e a => a < k
  | _ => False

section Points

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} {H : P} {Pn En L : P → Prop} {k : ℕ} {p e w : ℕ → P}

/-- The points before `H`. -/
def ptL (H : P) (p e w : ℕ → P) : Pt → P
  | .w i => w i
  | .p i => p i
  | .e i => e i
  | _ => H

/-- All points; those after `H` are given from right to left. -/
def ptA (H : P) (l : ℕ) (p e w p' e' w' : ℕ → P) : Pt → P
  | .w i => w i
  | .p i => p i
  | .e i => e i
  | .H => H
  | .s i => e' (l - 1 - i)
  | .g i => p' (l - 1 - i)
  | .v i => w' (3 - i)

theorem Sorted.p_le (S : Sorted cup H Pn En L k p e w) {i j : ℕ} (hij : i ≤ j) (hj : j < k) : p i ≤ p j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (S.p_lt i j h hj).le

theorem Sorted.lt (S : Sorted cup H Pn En L k p e w) (hk : k ≤ 32) {i j : Pt} (hi : HasL k i) (hj : HasL k j) (h : i.code < j.code)
    (hf : i.free j = false) : ptL H p e w i < ptL H p e w j := by
  cases i <;> cases j <;> simp only [HasL, Pt.code] at hi hj h <;> simp only [ptL]
  case w.w i j => exact S.w_lt i j h hj
  case w.p i j => exact (S.w_p i hi).trans_le (S.p_le (Nat.zero_le _) hj)
  case w.e i j => exact (S.w_p i hi).trans (S.pe 0 j (Nat.zero_le _) hj)
  case p.p i j => exact S.p_lt i j (by omega) hj
  case p.e i j =>
    refine S.pe i j (not_lt.1 fun h1 => ?_) hj
    simp only [Pt.free] at hf
    rw [show Nat.blt j i = true by rw [Nat.blt_eq]; exact h1] at hf
    exact absurd hf (by decide)
  case e.e i j => exact S.e_lt i j (by omega) hj
  all_goals omega

theorem Sorted.low (S : Sorted cup H Pn En L k p e w) (hk : k ≤ 32) {i j h : Pt} (hi : HasL k i) (hj : HasL k j) (hh : HasL k h)
    (h1 : i.code < j.code) (h2 : j.code < h.code) (hw : h.lowW = true) :
    ptL H p e w i < ptL H p e w j ∧ ptL H p e w j < ptL H p e w h ∧ cup (ptL H p e w i) (ptL H p e w j) (ptL H p e w h) := by
  cases h <;> simp only [Pt.lowW, beq_iff_eq, Bool.false_eq_true] at hw <;> cases i <;> cases j <;> simp only [HasL, Pt.code] at hi hj hh h1 h2 <;>
    simp only [ptL]
  case w.w.w c a b => exact ⟨S.w_lt _ _ h1 hj, S.w_lt _ _ h2 hh, S.w_cup _ _ _ h1 h2 hh⟩
  case p.w.w c a b =>
    subst hw
    exact ⟨S.w_lt _ _ h1 hj, S.w_p _ hj, S.w_cup' _ _ h1 hj⟩
  all_goals omega

end Points

section Main

variable {P : Type} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q X : Finset P} {H : P} {C : Cfg}
  {Pn En L Gn Sn R : P → Prop} {p e w p' e' w' : ℕ → P}

theorem mirN_ok {l : ℕ} (hC : C.l = l) (hk : C.k ≤ 32) (hl : l ≤ 32) {i j : Pt} (hi : C.Has i) (hj : C.Has j) (ai : i.aft = true) (h : i.code < j.code) :
    j.aft = true ∧ HasL l (mirN l i) ∧ HasL l (mirN l j) ∧ (mirN l j).code < (mirN l i).code ∧ (mirN l j).free (mirN l i) = i.free j := by
  subst hC
  cases i <;> cases j <;> simp only [Pt.aft, Bool.false_eq_true] at ai <;> simp only [Cfg.Has, Pt.code] at hi hj h <;>
    simp only [Pt.aft, HasL, mirN, Pt.code, Pt.free, true_and] <;> try omega
  case s.g i j =>
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]
    omega
  all_goals
    refine ⟨by omega, by omega, ?_⟩
    first | omega | exact ⟨by omega, trivial⟩

/-- **The picture of the clauses.** -/
theorem pic_of (A : Ambient cup Q) (SL : PairSide cup Q H Pn En L) (SR : PairSide (P := Pᵒᵈ) (rev cup) Q H Gn Sn R)
    (ML : Sorted cup H Pn En L C.k p e w) (hk : C.k ≤ 32) (hl : C.l ≤ 32) (h1 : C.one = true → C.l = 0)
    (MR : C.one = false → Sorted (P := Pᵒᵈ) (rev cup) H Gn Sn R C.l p' e' w') (hc : ∀ x y, L x → R y → ¬ cup x H y)
    (eL : ∀ x y, (y < H ∨ y = H ∧ C.one = false) → 4 ≤ rk cup Q x y → 3 ≤ rkE cup Q x y)
    (eR : ∀ x y, H ≤ x → R y → 4 ≤ rkO cup Q x y → 3 ≤ rk (neg cup) Q x y) :
    Pic cup Q C (ptA H C.l p e w p' e' w') Pn En L Gn Sn R := by
  have B := A.ban
  set pt := ptA H C.l p e w p' e' w' with hpt
  have MR' : ∀ {i}, C.Has i → i.aft = true → Sorted (P := Pᵒᵈ) (rev cup) H Gn Sn R C.l p' e' w' := by
    intro i hi ai
    refine MR (Bool.eq_false_iff.2 fun h => ?_)
    have h0 := h1 h
    cases i <;> simp only [Cfg.Has, Pt.aft, Bool.false_eq_true] at hi ai
    · omega
    · omega
    · rw [h] at hi
      exact absurd hi.2 (by decide)
  have hL : ∀ {i}, C.Has i → i.bef = true → HasL C.k i ∧ pt i = ptL H p e w i := by
    intro i hi bi
    cases i <;> simp only [Pt.bef, Bool.false_eq_true] at bi <;> exact ⟨hi, rfl⟩
  have hR : ∀ {i}, i.aft = true → pt i = ptL (P := Pᵒᵈ) H p' e' w' (mirN C.l i) := by
    intro i ai
    cases i <;> simp only [Pt.aft, Bool.false_eq_true] at ai <;> rfl
  have isP : ∀ i ∈ C.names, i.isP = true → Pn (pt i) := by
    intro i hi h
    have hi := Cfg.has_of_mem hi
    cases i <;> simp only [Pt.isP, Bool.false_eq_true] at h
    exact ML.pn _ hi
  have isE : ∀ i ∈ C.names, i.isE = true → En (pt i) := by
    intro i hi h
    have hi := Cfg.has_of_mem hi
    cases i <;> simp only [Pt.isE, Bool.false_eq_true] at h
    exact ML.en _ hi
  have isG : ∀ i ∈ C.names, i.isG = true → Gn (pt i) := by
    intro i hi h
    have hi := Cfg.has_of_mem hi
    cases i <;> simp only [Pt.isG, Bool.false_eq_true] at h
    simp only [Cfg.Has] at hi
    exact (MR' (i := .g _) hi rfl).pn _ (by omega)
  have isS : ∀ i ∈ C.names, i.isS = true → Sn (pt i) := by
    intro i hi h
    have hi := Cfg.has_of_mem hi
    cases i <;> simp only [Pt.isS, Bool.false_eq_true] at h
    simp only [Cfg.Has] at hi
    exact (MR' (i := .s _) hi rfl).en _ (by omega)
  have bef : ∀ i ∈ C.names, i.bef = true → L (pt i) := by
    intro i hi h
    have hi' := Cfg.has_of_mem hi
    cases i <;> simp only [Pt.bef, Bool.false_eq_true] at h
    · exact ML.w_live _ hi'
    · exact (SL.pn _ (isP _ hi rfl)).1
    · exact (SL.en _ (isE _ hi rfl)).1
  have aft : ∀ i ∈ C.names, i.aft = true → R (pt i) := by
    intro i hi h
    have hi' := Cfg.has_of_mem hi
    cases i <;> simp only [Pt.aft, Bool.false_eq_true] at h
    · exact (SR.en _ (isS _ hi rfl)).1
    · exact (SR.pn _ (isG _ hi rfl)).1
    · rename_i a
      exact (MR' (i := .v a) hi' rfl).w_live (3 - a) (by omega)
  have ltH : ∀ i ∈ C.names, i.bef = true → pt i < H := fun i hi h => (SL.mem _ (bef i hi h)).2
  have gtH : ∀ i ∈ C.names, i.aft = true → H < pt i := fun i hi h => (SR.mem _ (aft i hi h)).2
  have tri : ∀ i : Pt, i.bef = true ∨ i = .H ∨ i.aft = true := by intro i; cases i <;> simp [Pt.bef, Pt.aft]
  have cb : ∀ {i}, C.Has i → i.bef = true → i.code < 96 := by
    intro i hi h
    cases i <;> simp only [Pt.bef, Bool.false_eq_true] at h <;> simp only [Cfg.Has] at hi <;> simp only [Pt.code] <;> omega
  have ca : ∀ {i : Pt}, i.aft = true → 128 ≤ i.code := by
    intro i h
    cases i <;> simp only [Pt.aft, Bool.false_eq_true] at h <;> simp only [Pt.code] <;> omega
  have cH : Pt.H.code = 96 := rfl
  constructor
  · exact A
  · intro i hi
    rcases tri i with h | rfl | h
    · exact (SL.mem _ (bef i hi h)).1
    · exact SL.memH
    · exact (SR.mem _ (aft i hi h)).1
  · intro i hi j hj h
    have hi := Cfg.has_of_mem hi
    have hj := Cfg.has_of_mem hj
    cases i <;> cases j <;> simp only [Cfg.Has, Pt.code] at hi hj h <;> first | rfl | (congr 1 <;> omega)
  · intro i hi j hj h hf
    have gi := Cfg.has_of_mem hi
    have gj := Cfg.has_of_mem hj
    rcases tri i with bi | rfl | ai
    · rcases tri j with bj | rfl | aj
      · rw [(hL gi bi).2, (hL gj bj).2]
        exact ML.lt hk (hL gi bi).1 (hL gj bj).1 h hf
      · exact ltH i hi bi
      · exact (ltH i hi bi).trans (gtH j hj aj)
    · rcases tri j with bj | rfl | aj
      · have := cb gj bj
        omega
      · omega
      · exact gtH j hj aj
    · obtain ⟨aj, m1, m2, m3, m4⟩ := mirN_ok rfl hk hl gi gj ai h
      rw [hR ai, hR aj]
      exact (MR' gi ai).lt hl m2 m1 m3 (m4.trans hf)
  · intro i hi j hj hf he
    cases i <;> cases j <;> simp only [Pt.free, Bool.false_eq_true] at hf
    · exact SL.not_isEn B (isP _ hi rfl) (he ▸ (SL.en _ (isE _ hj rfl)).2)
    · exact SR.not_isEn B.dual (isG _ hj rfl) (he ▸ (SR.en _ (isS _ hi rfl)).2)
  · intro i hi j hj h hh h1 h2 hw
    have gi := Cfg.has_of_mem hi
    have gj := Cfg.has_of_mem hj
    have gh := Cfg.has_of_mem hh
    have bh : h.bef = true := by cases h <;> simp_all [Pt.lowW, Pt.bef]
    have h3 := cb gh bh
    have below : ∀ {x : Pt}, x.code < 96 → x.bef = true := by
      intro x hx
      rcases tri x with h | rfl | h
      · exact h
      · omega
      · have := ca h
        omega
    have bj := below (h2.trans h3)
    have bi := below (h1.trans (h2.trans h3))
    rw [(hL gi bi).2, (hL gj bj).2, (hL gh bh).2]
    obtain ⟨c1, c2, c3⟩ := ML.low hk (hL gi bi).1 (hL gj bj).1 (hL gh bh).1 h1 h2 hw
    exact (sg_iff c1 c2).2 c3
  · intro i hi j hj h hh h1 h2 hw
    have gi := Cfg.has_of_mem hi
    have gj := Cfg.has_of_mem hj
    have gh := Cfg.has_of_mem hh
    have ai : i.aft = true := by cases i <;> simp_all [Pt.highW, Pt.aft]
    obtain ⟨aj, m1, m2, m3, _⟩ := mirN_ok rfl hk hl gi gj ai h1
    obtain ⟨ah, _, m5, m6, _⟩ := mirN_ok rfl hk hl gj gh aj h2
    have hw' : (mirN C.l i).lowW = true := by
      cases i <;> simp only [Pt.highW, Bool.false_eq_true, beq_iff_eq] at hw <;> simp only [mirN, Pt.lowW, beq_iff_eq]
      omega
    obtain ⟨c1, c2, c3⟩ := (MR' gi ai).low hl m5 m2 m1 m6 m3 hw'
    rw [hR ai, hR aj, hR ah]
    exact (sg_iff (P := P) c2 c1).2 c3
  · intro i hi h hh h1 h2
    have gi := Cfg.has_of_mem hi
    have bi : i.bef = true := by
      rcases tri i with h | rfl | h
      · exact h
      · omega
      · have := ca h
        omega
    have ah : h.aft = true := by
      rcases tri h with h3 | rfl | h3
      · have := cb (Cfg.has_of_mem hh) h3
        omega
      · omega
      · exact h3
    exact hc _ _ (bef i hi bi) (aft h hh ah)
  · exact SL
  · exact SR
  · exact isP
  · exact isE
  · exact isG
  · exact isS
  · exact bef
  · exact aft
  · intro i hi j hj hp hlt
    have gi := Cfg.has_of_mem hi
    cases i <;> cases j <;> simp only [Pt.pairL, Bool.false_eq_true] at hp
    exact ML.neg _ _ (Nat.le_of_ble_eq_true hp) gi hlt
  · intro i hi j hj hp hlt
    have gi := Cfg.has_of_mem hi
    have gj := Cfg.has_of_mem hj
    cases i <;> cases j <;> simp only [Pt.pairR, Bool.false_eq_true] at hp
    have hp := Nat.le_of_ble_eq_true hp
    simp only [Cfg.Has] at gi gj
    exact (MR' (i := .s _) gi rfl).neg _ _ (by omega) (by omega) hlt
  · intro i hi j hj hb h4
    refine eL _ _ ?_ h4
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
    rcases hb with hb | ⟨rfl, hb⟩
    · exact Or.inl (ltH j hj hb)
    · exact Or.inr ⟨rfl, hb⟩
  · intro i hi j hj ha h4
    rw [Bool.or_eq_true, beq_iff_eq] at ha
    have hij := (rkO_mem (cup := cup) (Q := Q) (x := pt i) (y := pt j) (by omega)).2.2
    have hHi : H ≤ pt i := by
      rcases ha with ha | rfl
      · exact (gtH i hi ha).le
      · exact le_rfl
    refine eR _ _ hHi ?_ h4
    rcases tri j with bj | rfl | aj
    · exact absurd (hHi.trans_lt hij) (lt_asymm (ltH j hj bj))
    · exact absurd (hHi.trans_lt hij) (lt_irrefl _)
    · exact aft j hj aj

/-! ### Two sides -/

/-- If `x, y, H` is a cap with `x < y < H`, then `x, y, H, s, q` is a 5-cap. -/
theorem turn_of_start (B : Ban cup Q) (hX : X ⊆ Q) (hH : H ∈ X) (hu : Upper cup X H) {s : P} (hs : IsSt cup Q s) (hsX : s ∈ X)
    (hHs : H < s) : ∀ x ∈ X, ∀ y ∈ X, x < y → y < H → ¬ cup x y H → 4 ≤ rkE cup Q x y := by
  intro x hx y hy hxy hyH hc
  obtain ⟨q, hq⟩ := hs
  obtain ⟨hsQ, hqQ, hsq⟩ := rkO_mem (cup := cup) (Q := Q) (x := s) (y := q) (by omega)
  have h1 := one_le_rkE (cup := cup) hsQ hqQ hsq
  have h2 := rkE_step B.rule (hX hH) hsQ hqQ hHs hsq (st_neg B hq (hX hH) hHs)
  have h3 := rkE_step B.rule (hX hy) (hX hH) hsQ hyH hHs (hu y hy s hsX hyH hHs)
  have h4 := rkE_step B.rule (hX hx) (hX hy) (hX hH) hxy hyH hc
  omega

/-- A 6-cup of `X` before `H` ends at a live point. -/
theorem exists_end [Fintype P] (hX : X ⊆ Q) (h : (cupsBefore cup X H).Nonempty) : ∃ z ∈ X, z < H ∧ IsEn cup Q z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨hD1, hD2⟩ := mem_filter.1 hD
  obtain ⟨hDX, hc, hn⟩ := mem_allSix.1 hD1
  obtain ⟨x, y, hT⟩ := exists_tail (A := D) (by omega)
  exact ⟨y, hDX hT.2.1, hD2 y hT.2.1, x, le_rk ⟨D, hDX.trans hX, hc, hn, hT⟩⟩

theorem mem_before [Fintype P] {D : Finset P} : D ∈ cupsBefore cup X H ↔ (D ⊆ X ∧ IsCup cup D ∧ #D = 6) ∧ ∀ d ∈ D, d < H := by
  rw [cupsBefore, mem_filter, mem_allSix]

theorem mem_after [Fintype P] {D : Finset P} : D ∈ cupsAfter cup X H ↔ (D ⊆ X ∧ IsCup cup D ∧ #D = 6) ∧ ∀ d ∈ D, H < d := by
  rw [cupsAfter, mem_filter, mem_allSix]

theorem mem_before_dual [Fintype P] {D : Finset P} : D ∈ cupsBefore (P := Pᵒᵈ) (rev cup) X H ↔ D ∈ cupsAfter cup X H := by
  exact (mem_before (P := Pᵒᵈ) (H := H)).trans ((and_congr (and_congr Iff.rfl (and_congr isCup_rev Iff.rfl)) Iff.rfl).trans mem_after.symm)

theorem before_dual [Fintype P] : cupsBefore (P := Pᵒᵈ) (rev cup) X H = cupsAfter cup X H :=
  Finset.ext (α := Finset P) fun _ => mem_before_dual

theorem mem_after_dual [Fintype P] {D : Finset P} : D ∈ cupsAfter (P := Pᵒᵈ) (rev cup) X H ↔ D ∈ cupsBefore cup X H := by
  exact (mem_after (P := Pᵒᵈ) (H := H)).trans ((and_congr (and_congr Iff.rfl (and_congr isCup_rev Iff.rfl)) Iff.rfl).trans mem_before.symm)

theorem upper_dual (hu : Upper cup X H) : Upper (P := Pᵒᵈ) (rev cup) X H := fun i hi j hj h1 h2 => hu j hj i hi h2 h1

/-- If `k - 1` points don't meet the cups before `H` and `l - 1` points don't meet those after `H`, `two k l` is satisfiable. -/
theorem two_sat [Fintype P] (A : Ambient cup Q) (hX : X ⊆ Q) (hH : H ∈ X) (hu : Upper cup X H) {k l : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 32) (hl : 1 ≤ l)
    (hl' : l ≤ 32) (ne1 : (cupsBefore cup X H).Nonempty) (ne2 : (cupsAfter cup X H).Nonempty)
    (h1 : ∀ T : Finset P, (∀ D ∈ cupsBefore cup X H, ∃ v ∈ D, v ∈ T) → k ≤ #T)
    (h2 : ∀ T : Finset P, (∀ D ∈ cupsAfter cup X H, ∃ v ∈ D, v ∈ T) → l ≤ #T) : ¬ Unsat (two k l) := by
  have B := A.ban
  have huR := upper_dual hu
  obtain ⟨z, hzX, hzH, hz⟩ := exists_end hX ne1
  obtain ⟨s, hsX, hHs, hs⟩ := exists_end (P := Pᵒᵈ) (cup := rev cup) (H := H) hX (by rw [before_dual]; exact ne2)
  have hs : IsSt cup Q s := hs
  have hHs : H < s := hHs
  have SL := side_of B hX (hX hH) (turn_of_start B hX hH hu hs hsX hHs)
  have SR := side_of (P := Pᵒᵈ) (cup := rev cup) (H := H) B.dual hX (hX hH)
    (turn_of_start (P := Pᵒᵈ) (cup := rev cup) (H := H) B.dual hX hH huR (s := z) hz hzX hzH)
  obtain ⟨p, e, w, ML⟩ := exists_match B hX SL hk h1
  obtain ⟨p', e', w', MR⟩ := exists_match (P := Pᵒᵈ) (cup := rev cup) (H := H) B.dual hX SR hl
    (fun T hT => h2 T fun D hD => hT D (mem_before_dual.2 hD))
  refine not_unsatC (pic_of (C := ⟨k, l, false⟩) A SL SR ML hk' hl' (by simp) (fun _ => MR) (fun x y hx hy => hu x hx.1 y hy.1 hx.2 hy.2)
    (fun x y hy h4 => ?_) (fun x y hx _ h4 => ?_)).pic_ok
  · exact edge_after B h4 hs (lt_of_le_of_lt (hy.elim le_of_lt fun h => h.1.le) hHs)
  · exact edge_before B h4 hz (hzH.trans_le hx)

theorem not_cov {F : Finset (Finset P)} {t : ℕ} (h : ¬ Cov F t) (T : Finset P) (hT : ∀ D ∈ F, ∃ v ∈ D, v ∈ T) : t + 1 ≤ #T := by
  by_contra h1
  exact h ⟨T, by omega, hT⟩

theorem one_le_cov {F : Finset (Finset P)} (h : F.Nonempty) (T : Finset P) (hT : ∀ D ∈ F, ∃ v ∈ D, v ∈ T) : 1 ≤ #T := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨v, _, hv⟩ := hT D hD
  exact card_pos.2 ⟨v, hv⟩

/-- The half of `TwoSided` in which the cups before `H` are the many. -/
theorem half [Fintype P] (h91 : Unsat (two 9 1)) (h73 : Unsat (two 7 3)) (A : Ambient cup Q) (hX : X ⊆ Q) (hH : H ∈ X) (hu : Upper cup X H)
    (ne1 : (cupsBefore cup X H).Nonempty) (ne2 : (cupsAfter cup X H).Nonempty) :
    Cov (cupsBefore cup X H) 8 ∧ (Cov (cupsBefore cup X H) 6 ∨ Cov (cupsAfter cup X H) 2) := by
  constructor
  · by_contra h
    exact two_sat A hX hH hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) ne1 ne2 (not_cov h) (one_le_cov ne2) h91
  · by_contra h
    rw [not_or] at h
    exact two_sat A hX hH hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) ne1 ne2 (not_cov h.1) (not_cov h.2) h73

end Main

/-- **The two-sided matching bound.** -/
theorem twoSided_of_unsat (h91 : Unsat (two 9 1)) (h73 : Unsat (two 7 3)) : TwoSided := by
  intro P _ _ cup _ Q X H A hX hH hu ne1 ne2
  have h1 := half h91 h73 A hX hH hu ne1 ne2
  have ea : cupsAfter (P := Pᵒᵈ) (rev cup) X H = cupsBefore cup X H := Finset.ext (α := Finset P) fun _ => mem_after_dual
  have h2 := half (P := Pᵒᵈ) (cup := rev cup) (H := H) h91 h73 A.dual hX hH (upper_dual hu) (by rw [before_dual]; exact ne2) (by rw [ea]; exact ne1)
  rw [before_dual, ea] at h2
  exact ⟨h1.1, h2.1, h1.2, h2.2.symm⟩

/-! ### One side -/

/-- **The one-sided matching bound.** -/
theorem oneSided_of_unsat (h14 : Unsat (weak 14)) : OneSided := by
  intro P _ _ cup _ Q H A hH hcap
  have B := A.ban
  obtain ⟨D, hD, hHD, hmin⟩ := mem_starts.1 hH
  obtain ⟨hDQ, hc, hn⟩ := mem_allSix.1 hD
  obtain ⟨z, hz, hmax⟩ := exists_last (D := D) ⟨H, hHD⟩
  have hs : IsSt cup Q H := (Arc.mk hDQ hc hn hHD hmin hz hmax : Arc cup Q D H z).isSt
  have hHQ := hDQ hHD
  have SL := side_of (X := Q) (H := H) B Subset.rfl hHQ (fun x hx y hy hxy hyH hneg => by
    obtain ⟨E, hE, hEc, hE5, hxE, hyE, hf⟩ := hcap x hx y hy hxy hyH hneg
    exact le_rk (P := Pᵒᵈ) (c := neg (rev cup)) (Q := Q) (x := y) (y := x)
      ⟨E, hE, fun a ha b hb c hc hab hbc => hEc c hc b hb a ha hbc hab, hE5, hyE, hxE, hxy, hf⟩)
  have SR : PairSide (P := Pᵒᵈ) (rev cup) Q H (fun _ => False) (fun _ => False) (fun _ => False) :=
    ⟨hHQ, fun _ h => h.elim, fun _ _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  by_contra h
  obtain ⟨p, e, w, ML⟩ := exists_match B Subset.rfl SL (k := 14) (by norm_num) (not_cov h)
  refine not_unsatC (pic_of (C := ⟨14, 0, true⟩) (p' := p) (e' := e) (w' := w) A SL SR ML (by norm_num) (by norm_num) (fun _ => rfl) (fun h => by cases h)
    (fun x y _ hy => hy.elim) (fun x y hy h4 => ?_) (fun x y _ hy => hy.elim)).pic_ok h14
  rcases hy with hy | hy
  · exact edge_after B h4 hs hy
  · cases hy.2

end Heptagon.ThreeViews
