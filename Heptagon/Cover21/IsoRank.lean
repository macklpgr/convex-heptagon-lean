/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.BaseFacts

/-!
# Ranks and labels at an isolated cup

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, check/details/ends.md, check/details/wide.md.

Points only, no formulas. `H` is the end of the isolated cup (`IsEn cup Q H`), `t` a start, `e` an end, `p` the last end. `Cell`, `CellR` are the paper's `pin(0,…)`,
`pin(1,…)`. A theorem with a prime is the reflection of the one without.

* `trans_rk`: comparison of the labels of two starts. `cup_of_low`: `h(s) = 2`. `no_21`: a start 21 is not after a strict end.
* `rk_one`, `turn_neg`, `hgt_end`: second digit 1 at a point after an end. `corner_two`: `B(H) ≥ 2`; `first_rkE`.
* `late_turn`, `end_rank`: chronology. `low_cup`, `low_three`, `one_*`: a low digit on one side of a pair end, start.
* `low_mid`, `low_rk`: low ends (check/details/wide.md).
* `cap_after`, `pen_of`, `pre_of`: terminal caps, with the guard `B(p) ≥ 2`.
-/

set_option linter.unusedSectionVars false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- The four-point rule in the form used most: `[a,c,d]` positive makes `[a,b,c]` or `[b,c,d]` positive. -/
theorem packet (hr : FourPointRule cup) {a b c d : P} (hab : a < b) (hbc : b < c) (hcd : c < d) (h : cup a c d) : cup a b c ∨ cup b c d := by
  by_contra! hn
  exact (hr a b c d hab hbc hcd).2.2.2.2.2.1 ⟨hn.1, h, hn.2⟩

/-! ### Labels of two starts -/

/-- "If s<t are starts with h(s)≥h(t), then I(s,t)≥2 ... If also A(s)≥A(t), then I(s,t)≥3." -/
theorem trans_rk (hr : FourPointRule cup) {s t : P} (hs : s ∈ Q) (ht : t ∈ Q) (hst : s < t) (h : (lab cup Q t).1 ≤ (lab cup Q s).1) :
    (if (lab cup Q t).2 ≤ (lab cup Q s).2 then 3 else 2) ≤ rk cup Q s t := by
  split_ifs with h2
  · exact three_le_rk hr hs ht hst h h2
  · exact two_le_rk_of_hgt hr hs ht hst h

theorem trans_rk' (hr : FourPointRule cup) {f e : P} (hf : f ∈ Q) (he : e ∈ Q) (hfe : f < e) (h : (labR cup Q f).1 ≤ (labR cup Q e).1) :
    (if (labR cup Q f).2 ≤ (labR cup Q e).2 then 3 else 2) ≤ rkO cup Q f e :=
  trans_rk (P := Pᵒᵈ) (cup := rev cup) hr.dual he hf hfe h

/-! ### After an end -/

/-- "If h(s)=2 then [H,w,s] must be positive whenever H<w<s, or D(H,w)≥2 gives h(s)≥3." -/
theorem cup_of_low (B : Ban cup Q) {H w s : P} (hH : IsEn cup Q H) (hw : w ∈ Q) (hs : s ∈ Q) (h1 : H < w) (h2 : w < s) (h : ¬ Cell cup Q s 1 3) :
    cup H w s := by
  by_contra hc
  have g1 := hH.two_le B hw h1
  have g2 := rkD_step B.rule hH.mem hw hs h1 h2 hc
  exact h ⟨w, one_le_rk hw hs h2, by omega⟩

theorem cup_of_low' (B : Ban cup Q) {Y w e : P} (hY : IsSt cup Q Y) (hw : w ∈ Q) (he : e ∈ Q) (h1 : e < w) (h2 : w < Y) (h : ¬ CellR cup Q e 1 3) :
    cup e w Y := cup_of_low (P := Pᵒᵈ) (cup := rev cup) B.dual hY hw he h2 h1 h

/-- "A=1 forces I(e,t)=1." -/
theorem rk_one (B : Ban cup Q) {e t : P} (he : IsEn cup Q e) (ht : t ∈ Q) (het : e < t) (h : ¬ Cell cup Q t 2 2) : rk cup Q e t ≤ 1 := by
  by_contra h1
  exact h ⟨e, by omega, he.two_le B ht het⟩

theorem rk_one' (B : Ban cup Q) {e t : P} (ht : IsSt cup Q t) (he : e ∈ Q) (het : e < t) (h : ¬ CellR cup Q e 2 2) : rkO cup Q e t ≤ 1 :=
  rk_one (P := Pᵒᵈ) (cup := rev cup) B.dual ht he het h

/-- "so every earlier turn into e,s is negative" -/
theorem turn_neg (B : Ban cup Q) {u e t : P} (he : IsEn cup Q e) (hu : u ∈ Q) (ht : t ∈ Q) (hue : u < e) (het : e < t) (h : ¬ Cell cup Q t 2 2) :
    ¬ cup u e t := fun hc => by
  have := rk_one B he ht het h
  have := rk_step B.rule hu he.mem ht hue het hc
  have := one_le_rk (c := cup) hu he.mem hue
  omega

theorem turn_neg' (B : Ban cup Q) {e t u : P} (ht : IsSt cup Q t) (he : e ∈ Q) (hu : u ∈ Q) (het : e < t) (htu : t < u) (h : ¬ CellR cup Q e 2 2) :
    ¬ cup e t u := turn_neg (P := Pᵒᵈ) (cup := rev cup) B.dual ht hu he htu het h

/-- "Hence h(e)≤2 or the resulting cap at t is too long." -/
theorem hgt_end (B : Ban cup Q) {e t : P} (he : IsEn cup Q e) (ht : IsSt cup Q t) (het : e < t) (h : ¬ Cell cup Q t 2 2) : ¬ Cell cup Q e 1 3 :=
  fun h3 => by
    have h1 := rk_one B he ht.mem het h
    have h2 := ht.rk_le B (i := e)
    have := young_turn B.rule le_rfl ht.mem het h3
    omega

/-- "In particular s with label 21 cannot be strictly after an end e other than H." -/
theorem no_21 (B : Ban cup Q) {H e a : P} (hH : IsEn cup Q H) (he : IsEn cup Q e) (ha : a ∈ Q) (h1 : H < e) (h2 : e < a) : lab cup Q a ≠ (2, 1) := by
  intro h
  have g := (tag_iff (cup := cup) (Q := Q) (x := a) (h := 2) (a := 1) (by norm_num) le_rfl).1 h
  exact turn_neg B he hH.mem ha h1 h2 g.2.2.2 (cup_of_low B hH he.mem ha h1 h2 g.2.1)

theorem no_21' (B : Ban cup Q) {Y s e : P} (hY : IsSt cup Q Y) (hs : IsSt cup Q s) (he : e ∈ Q) (h1 : e < s) (h2 : s < Y) : labR cup Q e ≠ (2, 1) :=
  no_21 (P := Pᵒᵈ) (cup := rev cup) B.dual hY hs he h2 h1

/-- An end strictly before a start has `g ≥ 2`. -/
theorem not_11 (B : Ban cup Q) {e t : P} (ht : IsSt cup Q t) (he : e ∈ Q) (het : e < t) : 2 ≤ (labR cup Q e).1 :=
  (cellR_one (by norm_num)).1 ⟨t, one_le_rkO he ht.mem het, ht.two_le B he het⟩

theorem not_11' (B : Ban cup Q) {e t : P} (he : IsEn cup Q e) (ht : t ∈ Q) (het : e < t) : 2 ≤ (lab cup Q t).1 :=
  not_11 (P := Pᵒᵈ) (cup := rev cup) B.dual he ht het

/-! ### The second digit at the corner -/

/-- "The chord [H,s,Y] gives O(H,s)≥2." -/
theorem two_le_rkO (hr : FourPointRule cup) {H s p : P} (hH : H ∈ Q) (hs : s ∈ Q) (hp : p ∈ Q) (h1 : H < s) (h2 : s < p) (hc : cup H s p) :
    2 ≤ rkO cup Q H s := by
  have := rkO_step hr hH hs hp h1 h2 hc
  have := one_le_rkO (cup := cup) hs hp h2
  omega

theorem two_le_rkI (hr : FourPointRule cup) {H s p : P} (hH : H ∈ Q) (hs : s ∈ Q) (hp : p ∈ Q) (h1 : H < s) (h2 : s < p) (hc : cup H s p) :
    2 ≤ rk cup Q s p := two_le_rkO (P := Pᵒᵈ) (cup := rev cup) hr.dual hp hs hH h2 h1 hc

/-- "... and nonextension at s gives W(H,s)≥2, so B(H)≥2." -/
theorem corner_two (B : Ban cup Q) {H s p : P} (hs : IsSt cup Q s) (hH : H ∈ Q) (hp : p ∈ Q) (h1 : H < s) (h2 : s < p) (hc : cup H s p) :
    CellR cup Q H 2 2 := ⟨s, two_le_rkO B.rule hH hs.mem hp h1 h2 hc, hs.two_le B hH h1⟩

theorem corner_two' (B : Ban cup Q) {H e Y : P} (he : IsEn cup Q e) (hH : H ∈ Q) (hY : Y ∈ Q) (h1 : H < e) (h2 : e < Y) (hc : cup H e Y) :
    Cell cup Q Y 2 2 := corner_two (P := Pᵒᵈ) (cup := rev cup) B.dual he hY hH h2 h1 hc

/-- "If the second digit B(H)≤2, every outgoing turn from the pair s,b is positive." -/
theorem first_rkE (B : Ban cup Q) {H s b : P} (hH : H ∈ Q) (h1 : H < s) (h2 : 2 ≤ rkO cup Q H s) (hb : 5 ≤ rkO cup Q s b) (h : ¬ CellR cup Q H 2 3) :
    ¬ 2 ≤ rkE cup Q s b := fun h3 => by
  obtain ⟨hs, hbQ, hsb⟩ := rkO_mem (cup := cup) (Q := Q) (x := s) (y := b) (by omega)
  have := rkE_step B.rule hH hs hbQ h1 hsb (st_neg B hb hH h1)
  exact h ⟨s, h2, by omega⟩

theorem last_rkD (B : Ban cup Q) {Y e z : P} (hY : Y ∈ Q) (h1 : e < Y) (h2 : 2 ≤ rk cup Q e Y) (hz : 5 ≤ rk cup Q z e) (h : ¬ Cell cup Q Y 2 3) :
    ¬ 2 ≤ rk (neg cup) Q z e := first_rkE (P := Pᵒᵈ) (cup := rev cup) B.dual hY h1 h2 hz h

/-! ### Later starts -/

/-- "D(b,c)≥3 forces [b,c,t] positive at every later start t>c" -/
theorem late_turn (B : Ban cup Q) {b c t : P} (ht : IsSt cup Q t) (hct : c < t) (h : 3 ≤ rk (neg cup) Q b c) : cup b c t := by
  by_contra hc
  obtain ⟨hb, hcQ, hbc⟩ := rk_mem (c := neg cup) (Q := Q) (x := b) (y := c) (by omega)
  have := rkD_step B.rule hb hcQ ht.mem hbc hct hc
  have := ht.rk_le B (i := c)
  omega

/-- "When s<t<e<f and I(s,t)≥3 for paths s→e and t→f, the two chords give O(e,f)=1 by the overlap bound. Hence g(e)>g(f)." -/
theorem end_rank (B : Ban cup Q) {D D' : Finset P} {s t e f : P} (h : Arc cup Q D s e) (h' : Arc cup Q D' t f) (hte : t < e) (hef : e < f)
    (h3 : 3 ≤ rk cup Q s t) {n : ℕ} (hn : CellR cup Q f 1 n) : CellR cup Q e 1 (n + 1) := by
  have he := h.subset h.mem_end
  have hf := h'.subset h'.mem_end
  have h1 := one_le_rkO (cup := cup) he hf hef
  have h2 := overlap_lt B h h' hte (by omega) h1
  rcases young_turnR B.rule le_rfl he hef hn with h4 | h4
  · omega
  · exact ⟨f, h1, h4⟩

/-! ### An end before a start -/

/-- "if B(e)=1 then O(e,t)=1 because W(e,t)≥2. Thus [e,t,p] is negative and [H,e,t] positive by the packet on H,e,t,p." -/
theorem low_cup (B : Ban cup Q) {H e t p : P} (ht : IsSt cup Q t) (he : e ∈ Q) (hp : p ∈ Q) (h1 : H < e) (h2 : e < t) (h3 : t < p)
    (hc : cup H t p) (h : ¬ CellR cup Q e 2 2) : cup H e t :=
  (packet B.rule h1 h2 h3 hc).resolve_right (turn_neg' B ht he hp h2 h3 h)

/-- "In particular these two low digits cannot coincide." -/
theorem low_low (B : Ban cup Q) {H e t p : P} (ht : IsSt cup Q t) (he : IsEn cup Q e) (hH : H ∈ Q) (hp : p ∈ Q) (h1 : H < e) (h2 : e < t) (h3 : t < p)
    (hc : cup H t p) (h : ¬ CellR cup Q e 2 2) : Cell cup Q t 2 2 := by
  by_contra h4
  exact turn_neg B he hH ht.mem h1 h2 h4 (low_cup B ht he.mem hp h1 h2 h3 hc h)

/-- "Conversely A(t)=1 forces [H,e,t] negative by the previous argument, giving B(H)≥3 using the H,p chord and W(e,t)≥2." -/
theorem low_three (B : Ban cup Q) {H e t p : P} (ht : IsSt cup Q t) (he : IsEn cup Q e) (hH : H ∈ Q) (hp : p ∈ Q) (h1 : H < e) (h2 : e < t) (h3 : e < p)
    (hc : cup H e p) (h : ¬ Cell cup Q t 2 2) : CellR cup Q H 2 3 := by
  have g1 := rkE_step B.rule hH he.mem ht.mem h1 h2 (turn_neg B he hH ht.mem h1 h2 h)
  have g2 := ht.two_le B he.mem h2
  exact ⟨e, two_le_rkO B.rule hH he.mem hp h1 h3 hc, by omega⟩

/-- "When B(e)=1 and t<w are later starts, [e,t,w] is negative. Thus g(e),h(w)≥3 and W(t,w)≤2." -/
theorem one_two (B : Ban cup Q) {e t w : P} (he : IsEn cup Q e) (ht : IsSt cup Q t) (hw : IsSt cup Q w) (h1 : e < t) (h2 : t < w)
    (h : ¬ CellR cup Q e 2 2) : CellR cup Q e 1 3 ∧ Cell cup Q w 1 3 ∧ ¬ 3 ≤ rkE cup Q t w := by
  have hn := turn_neg' B ht he.mem hw.mem h1 h2 h
  have g1 := rkE_step B.rule he.mem ht.mem hw.mem h1 h2 hn
  have g2 := rkD_step B.rule he.mem ht.mem hw.mem h1 h2 hn
  have g3 := hw.two_le B ht.mem h2
  have g4 := he.two_le B ht.mem h1
  have g5 := he.rk_le B (j := t)
  exact ⟨⟨t, one_le_rkO he.mem ht.mem h1, by omega⟩, ⟨t, one_le_rk ht.mem hw.mem h2, by omega⟩, by omega⟩

/-- "For another start u>w, [t,w,u] is positive." -/
theorem one_three (B : Ban cup Q) {e t w u : P} (he : IsEn cup Q e) (ht : IsSt cup Q t) (hw : IsSt cup Q w) (hu : IsSt cup Q u) (h1 : e < t) (h2 : t < w)
    (h3 : w < u) (h : ¬ CellR cup Q e 2 2) : cup t w u := by
  refine late_turn B hu h3 ?_
  have g2 := rkD_step B.rule he.mem ht.mem hw.mem h1 h2 (turn_neg' B ht he.mem hw.mem h1 h2 h)
  have g4 := he.two_le B ht.mem h1
  omega

/-- "In the other direction, if A(t)=1 and e<f<t are strict ends, then [e,f,t] is negative and g(e)≥3." -/
theorem one_two' (B : Ban cup Q) {t f e : P} (ht : IsSt cup Q t) (hf : IsEn cup Q f) (he : IsEn cup Q e) (h1 : f < t) (h2 : e < f)
    (h : ¬ Cell cup Q t 2 2) : Cell cup Q t 1 3 ∧ CellR cup Q e 1 3 ∧ ¬ 3 ≤ rk (neg cup) Q e f :=
  one_two (P := Pᵒᵈ) (cup := rev cup) B.dual ht hf he h1 h2 h

/-- "For e<f<g<t the end triple must be positive by the same six-cap argument." -/
theorem one_three' (B : Ban cup Q) {t g f e : P} (ht : IsSt cup Q t) (hg : IsEn cup Q g) (hf : IsEn cup Q f) (he : IsEn cup Q e) (h1 : g < t) (h2 : f < g)
    (h3 : e < f) (h : ¬ Cell cup Q t 2 2) : cup e f g := one_three (P := Pᵒᵈ) (cup := rev cup) B.dual ht hg hf he h1 h2 h3 h

/-- "Also [H,e,f] is positive since otherwise D(f,t)≥4." -/
theorem one_corner (B : Ban cup Q) {H e f t : P} (hH : IsEn cup Q H) (he : IsEn cup Q e) (hf : IsEn cup Q f) (ht : IsSt cup Q t) (h1 : H < e) (h2 : e < f)
    (h3 : f < t) (h : ¬ Cell cup Q t 2 2) : cup H e f := by
  by_contra hc
  have g1 := hH.two_le B he.mem h1
  have g2 := rkD_step B.rule hH.mem he.mem hf.mem h1 h2 hc
  have g3 := rkD_step B.rule he.mem hf.mem ht.mem h2 h3 (turn_neg B hf he.mem ht.mem h2 h3 h)
  have := ht.rk_le B (i := f)
  omega

/-! ### Low ends (check/details/wide.md) -/

/-- "First suppose s<e. We have O(e,f)≥3 by the label argument. If I(s,t)≥3, the mixed chord calculation on s,f forces e<t and [e,t,f] positive ... This
contradicts B(e)=1." Here `s` may be any point (the corner, the first start after it). -/
theorem low_mid (B : Ban cup Q) {s t e f : P} (hs : s ∈ Q) (hf : f ∈ Q) (ht : IsSt cup Q t) (he : IsEn cup Q e) (st : s < t) (tf : t < f) (se : s < e)
    (ef : e < f) (ct : cup s t f) (ce : cup s e f) (h2 : ¬ CellR cup Q e 2 2) (h3 : 3 ≤ rkO cup Q e f) : ¬ 3 ≤ rk cup Q s t := fun h => by
  have := (mid_sec B hs hf ht he st tf se ef ct ce h h3).2
  exact h2 ((cellR_two (by norm_num)).2 this)

/-- "Take any cup s→f, a low end e<f with R(e)≤R(f) digitwise, and a start t with s<t<f. Then I(s,t)≤2." -/
theorem low_rk (B : Ban cup Q) {D : Finset P} {s t e f : P} (h : Arc cup Q D s f) (ht : IsSt cup Q t) (he : IsEn cup Q e) (st : s < t) (tf : t < f)
    (ef : e < f) (h2 : ¬ CellR cup Q e 2 2) (g : ¬ CellR cup Q e 1 3) (h3 : 3 ≤ rkO cup Q e f) : ¬ 3 ≤ rk cup Q s t := by
  have hs := h.subset h.mem_start
  have hf := h.subset h.mem_end
  have ct := h.chord B ht.mem st tf
  rcases lt_trichotomy s e with se | rfl | es
  · exact low_mid B hs hf ht he st tf se ef ct (h.chord B he.mem se ef) h2 h3
  · exact absurd (corner_two B ht hs hf st tf ct) h2
  · exact absurd (one_two B he h.isSt ht es st h2).1 g

/-! ### Terminal caps -/

/-- "When B(p)≥2 choose p,u,v forming a cap with O(p,u)≥2. Every t<p with O(t,p)≤2 yields the four-cap t,p,u,v." -/
theorem cap_after (B : Ban cup Q) {p : P} (h : CellR cup Q p 2 2) : ∃ u ∈ Q, p < u ∧ 2 ≤ rkE cup Q p u ∧
    ∀ t ∈ Q, t < p → ¬ 3 ≤ rkO cup Q t p → ¬ cup t p u := by
  obtain ⟨u, h1, h2⟩ := h
  obtain ⟨hp, hu, hpu⟩ := rkO_mem (cup := cup) (Q := Q) (x := p) (y := u) (by omega)
  refine ⟨u, hu, hpu, h2, fun t ht htp h5 hc => ?_⟩
  have := rkO_step B.rule ht hp hu htp hpu hc
  omega

/-- "If penultimates z<q have O(q,p)≤2 and q starts a five-cap, then [z,q,p] is positive." -/
theorem pen_of (B : Ban cup Q) {p z d q f : P} (hp : CellR cup Q p 2 2) (hz : 4 ≤ rk cup Q z d) (hq : 4 ≤ rkE cup Q q f) (hdq : d < q) (hqp : q < p)
    (h : ¬ 3 ≤ rkO cup Q q p) : cup d q p := by
  by_contra hc
  obtain ⟨u, hu, hpu, h1, h2⟩ := cap_after B hp
  have hpQ : p ∈ Q := (rkE_mem (cup := cup) (Q := Q) (x := p) (y := u) (by omega)).1
  obtain ⟨hzQ, hd, hzd⟩ := rk_mem (c := cup) (Q := Q) (x := z) (y := d) (by omega)
  have hqQ := (rkE_mem (cup := cup) (Q := Q) (x := q) (y := f) (by omega)).1
  have h3 := rkE_step B.rule hqQ hpQ hu hqp hpu (h2 q hqQ hqp h)
  have h4 := rkE_step B.rule hd hqQ hpQ hdq hqp hc
  have h5 : cup z d q := by
    by_contra h5
    have h6 := rkD_step B.rule hzQ hd hqQ hzd hdq h5
    have h7 := one_le_rk (c := neg cup) hzQ hd hzd
    have := B.caps d q
    omega
  have h6 := rk_step B.rule hzQ hd hqQ hzd hdq h5
  have h7 : IsEn cup Q q := ⟨d, by omega⟩
  have := h7.rk_le B (j := f)
  omega

theorem pen_of' (B : Ban cup Q) {H b c a u : P} (hH : Cell cup Q H 2 2) (hb : 4 ≤ rkO cup Q b c) (hu : 4 ≤ rk (neg cup) Q a u) (hub : u < b) (hxu : H < u)
    (h : ¬ 3 ≤ rk cup Q H u) : cup H u b := pen_of (P := Pᵒᵈ) (cup := rev cup) B.dual hH hb hu hub hxu h

/-- "For a selected path s,b,c,d,z,e with O(s,p),O(z,p)≤2 ... D(d,z)≤2." -/
theorem pre_of (B : Ban cup Q) {p : P} (hpc : CellR cup Q p 2 2) {r : Fin 6 → P} (hr : Six cup Q r) (hp : r 4 < p) (h1 : ¬ 3 ≤ rkO cup Q (r 0) p)
    (h2 : ¬ 3 ≤ rkO cup Q (r 4) p) : ¬ 3 ≤ rk (neg cup) Q (r 3) (r 4) := by
  intro h3
  obtain ⟨u, hu, hpu, h4, h5⟩ := cap_after B hpc
  have hpQ : p ∈ Q := (rkE_mem (cup := cup) (Q := Q) (x := p) (y := u) (by omega)).1
  have m : ∀ {i j : Fin 6}, i < j → r i < r j := fun h => hr.mono h
  have h0p : r 0 < p := (m (by decide)).trans hp
  have h6 : ¬ cup (r 3) (r 4) u := fun hc => by
    have c3 := Ch.three B.rule (hr.mem 0) (hr.mem 1) (hr.mem 2) (m (by decide)) (m (by decide)) (hr.turn 0 1 2 (by decide) (by decide))
    have c4 := c3.extend B.rule (hr.mem 3) (m (by decide)) (hr.turn 1 2 3 (by decide) (by decide))
    have c5 := c4.extend B.rule (hr.mem 4) (m (by decide)) (hr.turn 2 3 4 (by decide) (by decide))
    have c6 := (c5.extend B.rule hu (hp.trans hpu) hc).toCc
    exact h5 _ (hr.mem 0) h0p h1 ((sg_iff h0p hpu).1 (paths_chord B hpQ c6 h0p hpu))
  have h7 := rkE_mono B.rule (hr.mem 4) hu hp hpu (h5 _ (hr.mem 4) hp h2)
  have h8 := rkE_step B.rule (hr.mem 3) (hr.mem 4) hu (m (by decide)) (hp.trans hpu) h6
  have := B.caps (r 3) (r 4)
  omega

theorem pre_of' (B : Ban cup Q) {H : P} (hHc : Cell cup Q H 2 2) {r : Fin 6 → P} (hr : Six cup Q r) (hx : H < r 1) (h1 : ¬ 3 ≤ rk cup Q H (r 5))
    (h2 : ¬ 3 ≤ rk cup Q H (r 1)) : ¬ 3 ≤ rkE cup Q (r 1) (r 2) := by
  have e0 : Fin.rev (0 : Fin 6) = 5 := rfl
  have e3 : Fin.rev (3 : Fin 6) = 2 := rfl
  have e4 : Fin.rev (4 : Fin 6) = 1 := rfl
  have key := pre_of (P := Pᵒᵈ) (cup := rev cup) B.dual hHc hr.dual
  simp only [e0, e3, e4] at key
  exact key hx h1 h2

/-! ### The corner as an earlier point -/

/-- "If A(H)≥2 then a mixed witness extends to a three-edge cap ending H,s, so h(s)≥3." -/
theorem mixed_three (B : Ban cup Q) {H s : P} (hs : s ∈ Q) (h1 : H < s) (h : Cell cup Q H 2 2) (h2 : ¬ 3 ≤ rk cup Q H s) : Cell cup Q s 1 3 := by
  have hH : H ∈ Q := by
    obtain ⟨z, g1, _⟩ := h
    exact (rk_mem (c := cup) (Q := Q) (x := z) (y := H) (by omega)).2.1
  exact ⟨H, one_le_rk hH hs h1, (young_turn B.rule (by norm_num) hs h1 h).resolve_left h2⟩

/-- "If A(s)=1 then D(H,s)≥2 gives I(H,s)=1, hence h(H)<h(s)." -/
theorem corner_hgt (B : Ban cup Q) {H s : P} (hH : IsEn cup Q H) (hs : s ∈ Q) (h1 : H < s) (h : ¬ Cell cup Q s 2 2) {n : ℕ} (hn : ¬ Cell cup Q s 1 (n + 1)) :
    ¬ Cell cup Q H 1 n := fun h3 => by
  have h2 := rk_one B hH hs h1 h
  rcases young_turn B.rule le_rfl hs h1 h3 with h4 | h4
  · omega
  · exact hn ⟨H, one_le_rk hH.mem hs h1, h4⟩

end Heptagon.Cover21.Base
