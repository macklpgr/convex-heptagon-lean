/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.FactsMove

/-!
# Clause groups `prefixfixed`, `splitfixed` and `dense`: the facts at a split

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

Everything is stated for the left side of the corner `H`; the right side is the same read from right to left. `y` starts a 6-cup
strictly after `H`. The corner enters only through the sign `¬ cup i H y` of the live points `i` that are named.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-! ### The long cap through the corner -/

/-- From a live point `i` before `H` a 4-cap `i, H, y, u` starts. -/
theorem corner_rk (B : Ban cup Q) {i H y : P} (hi : i ∈ Q) (hH : H ∈ Q) (hy : IsSt cup Q y) (hiH : i < H)
    (hHy : H < y) (c : ¬ cup i H y) : 3 ≤ rkE cup Q i H := by
  have h1 := hy.two_le B hH hHy
  have h2 := rkE_step B.rule hi hH hy.mem hiH hHy c
  omega

/-- **First digit 3** at a strict left end: clause `pin(1,e,1,3)`. -/
theorem split_digit (B : Ban cup Q) {e H y : P} (he : e ∈ Q) (hH : H ∈ Q) (hy : IsSt cup Q y) (heH : e < H)
    (hHy : H < y) (c : ¬ cup e H y) : CellR cup Q e 1 3 :=
  ⟨H, one_le_rkO he hH heH, corner_rk B he hH hy heH hHy c⟩

/-- The last edge `p, e` of a left 6-cup starts a 5-cap. -/
theorem split_last (B : Ban cup Q) {p e H y : P} (h : 5 ≤ rk cup Q p e) (hH : H ∈ Q) (hy : IsSt cup Q y)
    (heH : e < H) (hHy : H < y) (c : ¬ cup e H y) : 4 ≤ rkE cup Q p e := by
  obtain ⟨hp, he, hpe⟩ := rk_mem (c := cup) (Q := Q) (x := p) (y := e) (by omega)
  have h1 := corner_rk B he hH hy heH hHy c
  have h2 := rkE_step B.rule hp he hH hpe heH (en_neg B h hH heH)
  omega

/-- **Clause `L[e][i] → s[e][i][H]`** for a strict left end `e` and a live point `i`. -/
theorem split_end_turn (B : Ban cup Q) {e i H y : P} (he : IsEn cup Q e) (hi : i ∈ Q) (hH : H ∈ Q)
    (hy : IsSt cup Q y) (hei : e < i) (hiH : i < H) (hHy : H < y) (c : ¬ cup i H y) : sgn cup e i H := by
  rw [sg_iff hei hiH]
  by_contra h
  obtain ⟨p, hp⟩ := he
  obtain ⟨hpQ, heQ, hpe⟩ := rk_mem (c := cup) (Q := Q) (x := p) (y := e) (by omega)
  have h1 := corner_rk B hi hH hy hiH hHy c
  have h2 := rkE_step B.rule heQ hi hH hei hiH h
  have h3 := rkE_step B.rule hpQ heQ hi hpe hei (en_neg B hp hi hei)
  have := rkE_le B p e
  omega

/-- All turns into the last edge `p, e` are cups. -/
theorem split_in (B : Ban cup Q) {x p e H y : P} (h : 5 ≤ rk cup Q p e) (hH : H ∈ Q) (hy : IsSt cup Q y)
    (heH : e < H) (hHy : H < y) (c : ¬ cup e H y) (hx : x ∈ Q) (hxp : x < p) : cup x p e := by
  by_contra h1
  obtain ⟨hp, he, hpe⟩ := rk_mem (c := cup) (Q := Q) (x := p) (y := e) (by omega)
  have h2 := split_last B h hH hy heH hHy c
  have h3 := rkD_step B.rule hx hp he hxp hpe h1
  have h4 := one_le_rk (c := neg cup) hx hp hxp
  have := B.caps p e
  omega

/-- **A strict penultimate is no end** (`dense`, clause `¬ eq[p][e']`). -/
theorem split_pen_not_end (B : Ban cup Q) {p e H y : P} (h : 5 ≤ rk cup Q p e) (hH : H ∈ Q) (hy : IsSt cup Q y)
    (heH : e < H) (hHy : H < y) (c : ¬ cup e H y) : ¬ IsEn cup Q p := by
  rintro ⟨w, hw⟩
  obtain ⟨hwQ, _, hwp⟩ := rk_mem (c := cup) (Q := Q) (x := w) (y := p) (by omega)
  obtain ⟨_, he, hpe⟩ := rk_mem (c := cup) (Q := Q) (x := p) (y := e) (by omega)
  exact en_neg B hw he hpe (split_in B h hH hy heH hHy c hwQ hwp)

/-- **Two paths have different penultimates** (clause `¬ eq[p][p']`): both cross turns at a common one would be
cups. -/
theorem split_pen_ne (B : Ban cup Q) {z z' p p' e e' H y : P} (h : 5 ≤ rk cup Q p e) (h' : 5 ≤ rk cup Q p' e')
    (hH : H ∈ Q) (hy : IsSt cup Q y) (heH : e < H) (heH' : e' < H) (hHy : H < y) (c : ¬ cup e H y)
    (c' : ¬ cup e' H y) (hz : z ∈ Q) (hz' : z' ∈ Q) (hzp : z < p) (hzp' : z' < p')
    (cross : p = p' → ¬ (cup z p e' ∧ cup z' p e)) : p ≠ p' := by
  rintro rfl
  exact cross rfl ⟨split_in B h' hH hy heH' hHy c' hz hzp, split_in B h hH hy heH hHy c hz' hzp'⟩

/-- **Clause `L[p][p'] → s[p][p'][H]`** for two penultimates. -/
theorem split_pen_turn (B : Ban cup Q) {z p p' e' H y : P} (hz : 4 ≤ rk cup Q z p) (h' : 5 ≤ rk cup Q p' e')
    (hH : H ∈ Q) (hy : IsSt cup Q y) (hpp : p < p') (heH : e' < H) (hHy : H < y) (c : ¬ cup p' H y)
    (c' : ¬ cup e' H y) : sgn cup p p' H := by
  obtain ⟨hzQ, hp, hzp⟩ := rk_mem (c := cup) (Q := Q) (x := z) (y := p) (by omega)
  obtain ⟨hp', he', hpe⟩ := rk_mem (c := cup) (Q := Q) (x := p') (y := e') (by omega)
  have hpH := hpe.trans heH
  rw [sg_iff hpp hpH]
  by_contra h
  have h1 := corner_rk B hp' hH hy hpH hHy c
  have h2 := rkE_step B.rule hp hp' hH hpp hpH h
  have h3 : cup z p p' := by
    by_contra h3
    have h4 := rkD_step B.rule hzQ hp hp' hzp hpp h3
    have h5 := one_le_rk (c := neg cup) hzQ hp hzp
    have := B.caps p p'
    omega
  have h4 := rk_step B.rule hzQ hp hp' hzp hpp h3
  exact split_pen_not_end B h' hH hy heH hHy c' ⟨p, by omega⟩

/-! ### High starts -/

/-- **Clause `high → D(a,b,4)`.** -/
theorem high_rk (B : Ban cup Q) {a b : P} (h : 5 ≤ rkO cup Q a b) (h3 : Cell cup Q a 1 3) :
    4 ≤ rk (neg cup) Q a b := by
  obtain ⟨ha, hb, hab⟩ := rkO_mem (cup := cup) (Q := Q) (x := a) (y := b) (by omega)
  obtain ⟨w, h1, h2⟩ := h3
  obtain ⟨hw, _, hwa⟩ := rk_mem (c := cup) (Q := Q) (x := w) (y := a) h1
  have := rkD_step B.rule hw ha hb hwa hab (st_neg B h hw hwa)
  omega

/-- All turns out of the first edge at a high start are cups. -/
theorem high_out (B : Ban cup Q) {a b v : P} (h : 5 ≤ rkO cup Q a b) (h3 : Cell cup Q a 1 3) (hv : v ∈ Q)
    (hbv : b < v) : cup a b v := by
  by_contra h1
  obtain ⟨ha, hb, hab⟩ := rkO_mem (cup := cup) (Q := Q) (x := a) (y := b) (by omega)
  have h2 := high_rk B h h3
  have h4 := rkE_step B.rule ha hb hv hab hbv h1
  have h5 := one_le_rkE (cup := cup) hb hv hbv
  have := B.caps a b
  omega

/-- **The second vertex at a high start is no start** (`dense`, clause `high → ¬ eq[b][a']`). -/
theorem high_not_start (B : Ban cup Q) {a b : P} (h : 5 ≤ rkO cup Q a b) (h3 : Cell cup Q a 1 3) :
    ¬ IsSt cup Q b := by
  rintro ⟨v, hv⟩
  obtain ⟨_, hvQ, hbv⟩ := rkO_mem (cup := cup) (Q := Q) (x := b) (y := v) (by omega)
  obtain ⟨ha, _, hab⟩ := rkO_mem (cup := cup) (Q := Q) (x := a) (y := b) (by omega)
  exact st_neg B hv ha hab (high_out B h h3 hvQ hbv)

/-- Two high paths have different second vertices: both cross turns at a common one would be cups. -/
theorem high_ne (B : Ban cup Q) {a a' b b' c c' : P} (h : 5 ≤ rkO cup Q a b) (h' : 5 ≤ rkO cup Q a' b')
    (h3 : Cell cup Q a 1 3) (h3' : Cell cup Q a' 1 3) (hc : c ∈ Q) (hc' : c' ∈ Q) (hbc : b < c) (hbc' : b' < c')
    (cross : b = b' → ¬ (cup a b c' ∧ cup a' b c)) : b ≠ b' := by
  rintro rfl
  exact cross rfl ⟨high_out B h h3 hc' hbc', high_out B h' h3' hc hbc⟩

/-! ### Shared internal vertices -/

/-- **Clause `D(c,z,2) ∨ D(c',z',2) ∨ ¬ eq[c][c']`.** -/
theorem share_c (hr : FourPointRule cup) {b b' c c' z z' : P} (hb : b ∈ Q) (hb' : b' ∈ Q) (hc : c ∈ Q)
    (hz : z ∈ Q) (hz' : z' ∈ Q) (hbc : b < c) (hbc' : b' < c') (hcz : c < z) (hcz' : c' < z')
    (cross : c = c' → ¬ (cup b c z' ∧ cup b' c z)) (h1 : ¬ 2 ≤ rk (neg cup) Q c z)
    (h2 : ¬ 2 ≤ rk (neg cup) Q c' z') : c ≠ c' := by
  rintro rfl
  refine cross rfl ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
  · have g1 := rkD_step hr hb hc hz' hbc hcz' h
    have g2 := one_le_rk (c := neg cup) hb hc hbc
    omega
  · have g1 := rkD_step hr hb' hc hz hbc' hcz h
    have g2 := one_le_rk (c := neg cup) hb' hc hbc'
    omega

/-- **Clause `¬ D(c,z,2) ∨ ¬ D(c',z',2) ∨ ¬ eq[z][z']`.** `y` starts a 6-cup after both penultimates. -/
theorem share_z (B : Ban cup Q) {c c' z z' p p' y : P} (hy : IsSt cup Q y) (hp : 4 ≤ rk cup Q z p)
    (hp' : 4 ≤ rk cup Q z' p') (hpy : p < y) (hpy' : p' < y)
    (cross : z = z' → ¬ (cup c z p' ∧ cup c' z p)) (h1 : 2 ≤ rk (neg cup) Q c z)
    (h2 : 2 ≤ rk (neg cup) Q c' z') : z ≠ z' := by
  rintro rfl
  obtain ⟨hz, hpQ, hzp⟩ := rk_mem (c := cup) (Q := Q) (x := z) (y := p) (by omega)
  obtain ⟨_, hpQ', hzp'⟩ := rk_mem (c := cup) (Q := Q) (x := z) (y := p') (by omega)
  obtain ⟨hc, _, hcz⟩ := rk_mem (c := neg cup) (Q := Q) (x := c) (y := z) (by omega)
  obtain ⟨hc', _, hcz'⟩ := rk_mem (c := neg cup) (Q := Q) (x := c') (y := z) (by omega)
  have w1 := edge_after B hp hy hpy
  have w2 := edge_after B hp' hy hpy'
  refine cross rfl ⟨by_contra fun h => ?_, by_contra fun h => ?_⟩
  · have g1 := rkD_step B.rule hc hz hpQ' hcz hzp' h
    have := B.caps z p'
    omega
  · have g1 := rkD_step B.rule hc' hz hpQ hcz' hzp h
    have := B.caps z p
    omega

/-- **Cross-turn clause** at a shared internal position, in the form of `splitfixed`: no order is needed in the sign
literals, because the points of a path are in order. -/
theorem cross_sg {u v w u' v' w' : P} (huv : u < v) (hvw : v < w) (huv' : u' < v') (hvw' : v' < w')
    (cross : v = v' → ¬ (cup u v w' ∧ cup u' v w)) (he : v = v') : ¬ (sgn cup u v w' ∧ sgn cup u' v' w) := by
  subst he
  rw [sg_iff huv hvw', sg_iff huv' hvw]
  exact cross rfl

/-! ### `dense` -/

/-- **Clause `L[e'][b] → D(b,c,3)`.** -/
theorem dense_before (B : Ban cup Q) {e b c : P} (he : IsEn cup Q e) (heb : e < b) (h : 4 ≤ rkO cup Q b c) :
    3 ≤ rk (neg cup) Q b c :=
  edge_before B h he heb

/-- **Clause `la ∧ re → ¬ (a < a' < e)`.** Two 6-cups `a → e` and `a' → e'` with different ends, equal start labels and
equal end labels: if `a < a'` then `a'` is not before `e`. -/
theorem dense_disjoint (B : Ban cup Q) {D D' : Finset P} {a a' e e' : P} (h : Arc cup Q D a e)
    (h' : Arc cup Q D' a' e') (hne : e ≠ e') (hL : lab cup Q a = lab cup Q a') (hR : labR cup Q e = labR cup Q e')
    (haa : a < a') : ¬ a' < e := by
  intro hae
  have hr := B.rule
  have ha := h.subset h.mem_start
  have ha' := h'.subset h'.mem_start
  have he := h.subset h.mem_end
  have he' := h'.subset h'.mem_end
  have h1 := three_le_rk_of_lab hr ha ha' haa hL
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h2 := three_le_rkO_of_labR hr he he' hlt hR
    have h3 := rk_step hr ha ha' he haa hae (h.chord B ha' haa hae)
    have h4 := rk_step hr ha' he he' hae hlt (h'.chord B he hae hlt)
    have := B.cups e e'
    omega
  · have h2 := three_le_rkO_of_labR hr he' he hlt hR.symm
    exact B.no_missed ha ha' he' he haa h'.lt.le hlt (h.chord B ha' haa hae)
      (h.chord B he' (haa.trans h'.lt) hlt) h1 h2

end Heptagon.Cover22
