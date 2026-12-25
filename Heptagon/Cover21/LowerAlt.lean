/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.LowerSem

/-!
# lower.cpp: the alternatives L, R, C, E

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/lower.md, "Additional clauses and masks" and "Further branch deductions".

`Ways cup Q K q p X alt y e`: the second decision, for a selection as in `Lone`. `y → e` is the program's cup `gy → ge`; it is the first strict path unless the alternative is E.
In L the path 1 is isolated (`Barrier`), in R the last path (`Ends`), in C and E all of `X` between `y` and `p` lies below the chord `y, p`.
The groups: `upperC` (bits 32768 to 262144), `quotaC` (bit 524288), `sidesC` (bit 4194304). `tail` and `ridge` are in LowerEnd.lean.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

variable (cup Q) in
/-- A second point with the label 21: `x`, `y`, or a start after `y`. -/
def Known21 (q : ℕ → ℕ → P) (p : P) (X : Finset P) (y t : P) : Prop :=
  lab cup Q t = (2, 1) ∧ (t = q 0 0 ∨ t = y ∨ (IsSt cup Q t ∧ t ∈ X ∧ y < t ∧ t < p))

variable (cup Q) in
/-- The second decision of section 7 for a selection. -/
structure Ways (K : ℕ) (q : ℕ → ℕ → P) (p : P) (X : Finset P) (alt : Alt) (y e : P) : Prop where
  six : Cc cup Q 6 y e
  sty : IsSt cup Q y ∧ 1 ≤ (lab cup Q y).2
  yX : y ∈ X
  eX : e ∈ X
  y_le : ∀ i, 0 < i → i < K → y ≤ q i 0
  /-- "In L or R use the first selected strict row." "When y is the first strict selected start, its angular cup can be used for this purpose." -/
  same : alt ≠ .E → y = q 1 0 ∧ e = q 1 5
  L : alt = .L → ∃ X', Barrier cup Q X' (fun i : Fin 6 => q 1 i) ∧ p ∈ X' ∧ ∀ i, 1 < i → i < K → ∀ h < 6, q i h ∈ X'
  /-- "If any selected start has label 21 then this label has at least two distinct actual starts in F. In L only x and the isolated y are possible." -/
  L21 : alt = .L → ∀ i < K, lab cup Q (q i 0) = (2, 1) → lab cup Q (q 0 0) = (2, 1) ∧ lab cup Q (q 1 0) = (2, 1)
  R : alt = .R → ∃ X', Ends cup Q K q X' ∧ q (K - 1) 5 = p
  U : alt = .C ∨ alt = .E → ∀ v ∈ X, y < v → v < p → cup y v p
  U21 : alt = .C ∨ alt = .E → ∀ i < K, lab cup Q (q i 0) = (2, 1) → ∃ s s', s ≠ s' ∧ Known21 cup Q q p X y s ∧ Known21 cup Q q p X y s'
  /-- "The no-simultaneous-repeats rule applies if y coincides with the first selected strict start in E too." -/
  twice : alt = .C ∨ alt = .E → y = q 1 0 → ¬ ((∃ i, 1 < i ∧ i < K ∧ lab cup Q (q i 0) = lab cup Q y) ∧
    ∃ j, 0 < j ∧ j < K ∧ q j 5 < p ∧ labR cup Q (q j 5) = labR cup Q p)
  C : alt = .C → lab cup Q y = lab cup Q (q 0 0)
  E : alt = .E → lab cup Q y ≠ lab cup Q (q 0 0) ∧ labR cup Q p = labR cup Q (q 0 5) ∧
    ∃ y' ∈ X, IsSt cup Q y' ∧ y < y' ∧ y' < p ∧ lab cup Q y' = lab cup Q y

namespace Ways

variable {K : ℕ} {q : ℕ → ℕ → P} {p : P} {X : Finset P} {alt : Alt} {y e : P} (W : Ways cup Q K q p X alt y e) (V : Lone cup Q K q p X) (B : Ban cup Q)

include W V

theorem yQ : y ∈ Q := V.bar.mem _ W.yX

theorem lt_end {j h : ℕ} (h0 : 0 < j) (hj : j < K) (h1 : 0 < h) (hh : h < 6) : y < q j h := (W.y_le j h0 hj).trans_lt (V.fan.lt hj h1 hh)

include B

theorem hy2 : 2 ≤ (lab cup Q y).1 := not_11' B (V.enH B) (W.yQ V) (V.bar.gt _ W.yX)

/-- A later start whose label is not larger in either digit has `I(y,a) ≥ 3`. -/
theorem dom {a : P} (ha : a ∈ Q) (hya : y < a) (h1 : (lab cup Q a).1 ≤ (lab cup Q y).1) (h2 : (lab cup Q a).2 ≤ (lab cup Q y).2) : 3 ≤ rk cup Q y a :=
  three_le_rk B.rule (W.yQ V) ha hya h1 h2

/-- "The mixed argument at y,p". -/
theorem mixY (hU : alt = .C ∨ alt = .E) {a f : P} (haX : a ∈ X) (ha : IsSt cup Q a) (ap : a < p) (hya : y < a) (hfX : f ∈ X) (hf : IsEn cup Q f) (hyf : y < f)
    (h1 : 3 ≤ rk cup Q y a) (h2 : 3 ≤ rkO cup Q f p) : f < a ∧ cup y f a ∧ cup f a p ∧ Cell cup Q a 2 2 ∧ CellR cup Q f 2 2 :=
  both_two B (W.yQ V) V.pQ ha hf hya ap hyf (W.U hU _ haX hya ap) (W.U hU _ hfX hyf) h1 h2

/-- A strict repeat of `R(p)` forces `A(a) ≥ 2` at a start `a` with `I(y,a) ≥ 3`. -/
theorem sec_two (hU : alt = .C ∨ alt = .E) (hj : ∃ j, 0 < j ∧ j < K ∧ q j 5 < p ∧ labR cup Q (q j 5) = labR cup Q p) {a : P} (haX : a ∈ X)
    (ha : IsSt cup Q a) (ap : a < p) (hya : y < a) (h1 : 3 ≤ rk cup Q y a) : Cell cup Q a 2 2 := by
  obtain ⟨j, h0, hj, hlt, h⟩ := hj
  have hX := V.mem j h0 hj 5 (by norm_num)
  exact (W.mixY V B hU haX ha ap hya hX (V.fan.isEn B hj) (W.lt_end V h0 hj (by norm_num) (by norm_num)) h1
    (three_le_rkO_of_labR B.rule (V.bar.mem _ hX) V.pQ hlt h)).2.2.2.1

/-- "The mixed argument at y,p prevents any start after y from having label 21." -/
theorem no_21 (hU : alt = .C ∨ alt = .E) (hj : ∃ j, 0 < j ∧ j < K ∧ q j 5 < p ∧ labR cup Q (q j 5) = labR cup Q p) {a : P} (haX : a ∈ X)
    (ha : IsSt cup Q a) (ap : a < p) (hya : y < a) : lab cup Q a ≠ (2, 1) := fun h => by
  have h1 := W.dom V B ha.mem hya (by rw [h]; exact W.hy2 V B) (by rw [h]; exact W.sty.2)
  have h2 := (cell_two (by norm_num)).1 (W.sec_two V B hU hj haX ha ap hya h1)
  have h3 : sec cup Q a = 1 := congrArg Prod.snd h
  omega

/-- "The same conclusion holds in C or E when there is an earlier strict repeat of R(p)." -/
theorem known (hU : alt = .C ∨ alt = .E) (hj : ∃ j, 0 < j ∧ j < K ∧ q j 5 < p ∧ labR cup Q (q j 5) = labR cup Q p) {i : ℕ} (hi : i < K)
    (h : lab cup Q (q i 0) = (2, 1)) : lab cup Q (q 0 0) = (2, 1) ∧ lab cup Q y = (2, 1) := by
  obtain ⟨s, s', hne, ⟨h1, h2⟩, h1', h2'⟩ := W.U21 hU i hi h
  have k : ∀ {t}, lab cup Q t = (2, 1) → (t = q 0 0 ∨ t = y ∨ (IsSt cup Q t ∧ t ∈ X ∧ y < t ∧ t < p)) → t = q 0 0 ∨ t = y := fun g1 g2 => by
    rcases g2 with g2 | g2 | ⟨g2, g3, g4, g5⟩
    · exact Or.inl g2
    · exact Or.inr g2
    · exact absurd g1 (W.no_21 V B hU hj g3 g2 g5 g4)
  rcases k h1 h2 with rfl | rfl <;> rcases k h1' h2' with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨h1, h1'⟩
  · exact ⟨h1', h1⟩
  · exact absurd rfl hne

/-- In R no selected end has the label 11: "Thus label 11 is impossible since p cannot carry it alone." -/
theorem no_11 (hR : alt = .R) (h2 : 2 ≤ K) {i : ℕ} (hi : i < K) : labR cup Q (q i 5) ≠ (1, 1) := by
  obtain ⟨X', E, hp⟩ := W.R hR
  have hU : IsSt cup Q (q (K - 1) 0) := V.fan.isSt B (by omega)
  have nE : ∀ i < K - 1, labR cup Q (q i 5) ≠ (1, 1) := fun i hi h => by
    have hlt : q i 5 < q (K - 1) 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact V.gt (by omega) (by omega) (by norm_num)
      · exact E.bar'.gt _ (E.inner i h0 (by omega) 5 (by norm_num))
    have := not_11 B hU (V.fan.mem (by omega) (by norm_num)) hlt
    rw [h] at this
    norm_num at this
  rcases Nat.lt_or_ge i (K - 1) with h1 | h1
  · exact nE i h1
  · obtain rfl : i = K - 1 := by omega
    obtain ⟨j, hj, g1, g2⟩ := V.repE
    have g3 : j < K - 1 := lt_of_le_of_ne (by omega) fun e => g1 (by rw [e]; exact hp)
    rw [hp, ← g2]
    exact nE j g3

end Ways

/-! ### The groups -/

section Groups

variable {F : Frame} {pt : Nm → P} {Y : ℕ → ℕ → ℕ → ℕ → Prop} {X : Finset P} {Fam : Finset (Finset P)} {alt : Alt} {y e : Nm}

variable (alt Y) in
/-- The meaning of `core`, `left2`, `right2`. -/
structure AltY : Prop where
  c : Y 3 0 0 0 ↔ alt = .C ∨ alt = .E
  l : Y 3 1 0 0 ↔ alt = .L
  r : Y 3 2 0 0 ↔ alt = .R

theorem tr_core : Tr (val cup Q F pt Y) Tab.core ↔ Y 3 0 0 0 := Iff.rfl
theorem tr_left2 : Tr (val cup Q F pt Y) Tab.left2 ↔ Y 3 1 0 0 := Iff.rfl
theorem tr_right2 : Tr (val cup Q F pt Y) Tab.right2 ↔ Y 3 2 0 0 := Iff.rfl

variable (D : Pic cup Q F pt Fam) (V : Lone cup Q F.K (fun i h => pt (.w i h)) (pt .p) X)
  (W : Ways cup Q F.K (fun i h => pt (.w i h)) (pt .p) X alt (pt y) (pt e)) (hA : AltY Y alt)

include D V W hA

theorem upper_ok (h3 : 3 ≤ F.K) : All (val cup Q F pt Y) (F.tab.upperC y e) := by
  have B := D.ban
  have G := D.gen
  have cor : ∀ {i v}, i < 5 → v ∈ X → pt (.w 0 i) < pt (.w 0 5) ∧ pt (.w 0 5) < v ∧ ¬ cup (pt (.w 0 i)) (pt (.w 0 5)) v := fun {i v} hi hv =>
    ⟨D.lt (by omega) hi (by norm_num), V.bar.gt _ hv, V.bar.corner _ hv ⟨i, by omega⟩ (Fin.lt_def.2 hi)⟩
  have ch : ∀ {v}, v ∈ X → v < pt .p → sgn cup (pt (.w 0 5)) v (pt .p) := fun hv h => (sg_iff (V.bar.gt _ hv) h).2 (V.chord _ hv h)
  have hye : pt y < pt e := W.six.lt (by norm_num)
  have hyp : pt y < pt .p := hye.trans_le (V.le _ W.eX)
  unfold Tab.upperC
  simp only [all_append, all_flatMap, all_map, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, tr_lt G, tr_eq G, tr_core, tr_left2, tr_right2,
    hA.c, hA.l, hA.r, or_false, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, fun i hi => ?_⟩, fun v hv => ?_⟩, fun a _ b _ => ?_⟩, fun a _ => ?_⟩, fun i hi t _ => ⟨?_, fun h _ hne r hr v hv => ?_⟩⟩, ?_⟩, fun a ha j hj b hb => ?_⟩,
    ?_⟩, fun i hi => ⟨?_, fun a ha b hb => ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, W.six, not_lt.2 (W.y_le 1 one_pos (by omega)), not_lt.2 (V.le _ W.eX), ch W.yX hyp, not_or_of_imp fun h => ch W.eX h, ?_, ?_⟩
    · cases alt <;> simp
    · cases alt <;> simp
    · cases alt <;> simp
    · cases alt <;> simp
    · intro h
      have h : lab cup Q (pt y) = (1, 1) := h
      have := W.hy2 V B
      rw [h] at this
      norm_num at this
    · exact not_or_of_imp fun hU => not_or_of_imp fun h => (sg_iff hye h).2 (W.U hU _ W.eX hye h)
  · have hi : i < 5 := by simp at hi; omega
    exact ⟨mt (sg_iff (cor hi W.yX).1 (cor hi W.yX).2.1).1 (cor hi W.yX).2.2, mt (sg_iff (cor hi W.eX).1 (cor hi W.eX).2.1).1 (cor hi W.eX).2.2⟩
  · obtain ⟨j, h0, hj, a, ha, rfl⟩ := mem_strictNames hv
    exact not_or_of_imp fun hU => not_or_of_imp fun h1 => not_or_of_imp fun h2 => (sg_iff h1 h2).2 (W.U hU _ (V.mem j h0 hj a ha) h1 h2)
  · refine not_or_of_imp fun hU => not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_
    rcases hU with h | h
    · exact Or.inl ((W.C h).trans h1)
    · exact Or.inr ((W.E h).2.1.symm.trans h2)
  · refine not_or_of_imp fun hU => not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_
    rcases hU with h | h
    · exact (W.same (by rw [h]; decide)).1
    · exact absurd ((show lab cup Q (pt y) = a from h2).trans (show lab cup Q (pt (.w 0 0)) = a from h1).symm) (W.E h).1
  · have hi := mem_strict.1 hi
    refine not_or_of_imp fun hU => not_or_of_imp fun h1 => or_iff_not_imp_left.2 fun h2 => not_or_of_imp fun h4 => ?_
    obtain ⟨j, hj, g1, g2⟩ := V.repE
    have j0 : 0 < j := Nat.pos_of_ne_zero fun h => h2 (by subst h; exact g2.trans h1)
    exact W.no_21 V B hU ⟨j, j0, hj, lt_of_le_of_ne (V.le _ (V.mem j j0 hj 5 (by norm_num))) g1, g2⟩ (V.mem i hi.1 hi.2 0 (by norm_num)) (D.isSt hi.2)
      (V.lt_p hi.1 hi.2 (by norm_num)) h4
  · have hi := mem_strict.1 hi
    refine not_or_of_imp fun hU => not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp fun h4 => fun h5 => ?_
    have h1 : lab cup Q (pt y) = t := h1
    have h2 : lab cup Q (pt (.w 0 0)) = h := h2
    have h4 : labR cup Q (pt .p) = v := h4
    have h5 : labR cup Q (pt (.w i 5)) = r := h5
    rcases hU with h6 | h6
    · exact hne (h2.symm.trans ((W.C h6).symm.trans h1))
    · obtain ⟨_, _, y', g1, g2, g3, g4, g5⟩ := W.E h6
      have hd : ∀ r ∈ [((1, 1) : ℕ × ℕ), (2, 1)], ∀ v ∈ [((2, 2) : ℕ × ℕ), (3, 2), (3, 3)], r ≠ v ∧ r.1 ≤ v.1 ∧ r.2 ≤ v.2 ∧ r.2 = 1 := by decide
      obtain ⟨d1, d2, d3, d4⟩ := hd r hr v hv
      have hX := V.mem i hi.1 hi.2 5 (by norm_num)
      have hlt : pt (.w i 5) < pt .p := lt_of_le_of_ne (V.le _ hX) fun he => d1 (by rw [← h5, ← h4, he])
      have k1 := three_le_rkO B.rule (G.mem (.w i 5)) (G.mem .p) hlt (by rw [h5, h4]; exact d2) (by rw [h5, h4]; exact d3)
      have k2 := (cellR_two (by norm_num)).1 (W.mixY V B (Or.inr h6) g1 g2 g4 g3 hX (D.isEn hi.2) (W.lt_end V hi.1 hi.2 (by norm_num) (by norm_num))
        (W.dom V B g2.mem g3 (by rw [g5]) (by rw [g5])) k1).2.2.2.2
      rw [h5, d4] at k2
      norm_num at k2
  · refine not_or_of_imp fun h => ?_
    obtain ⟨X', b1, _, b3⟩ := W.L h
    exact b1.gt _ (b3 2 (by norm_num) (by omega) 0 (by norm_num))
  · refine not_or_of_imp fun h hc => ?_
    obtain ⟨X', b1, _, b3⟩ := W.L h
    have ha : a < 5 := by simp at ha; omega
    have hj : j < F.K - 2 := List.mem_range.1 hj
    have hb : b < 6 := by simp at hb; omega
    have hv := b3 (j + 2) (by omega) (by omega) b hb
    exact b1.corner _ hv ⟨a, by omega⟩ (Fin.lt_def.2 ha) ((sg_iff (D.lt (by omega) ha (by norm_num)) (b1.gt _ hv)).1 hc)
  · exact not_or_of_imp fun h => (W.R h).choose_spec.2
  · refine not_or_of_imp fun h => ?_
    have hi := mem_middle.1 hi
    obtain ⟨X', E, _⟩ := W.R h
    exact E.bar'.gt _ (E.inner i hi.1 hi.2 5 (by norm_num))
  · refine not_or_of_imp fun h hc => ?_
    have hi := mem_middle.1 hi
    have ha : a < 6 := by simp at ha; omega
    have hb : 0 < b ∧ b < 6 := by simp at hb; omega
    obtain ⟨X', E, _⟩ := W.R h
    have hv := E.inner i hi.1 hi.2 a ha
    have key : ¬ cup (pt (.w i a)) (pt (.w (F.K - 1) 0)) (pt (.w (F.K - 1) (5 - (5 - b)))) :=
      E.bar'.corner _ hv ⟨5 - b, by omega⟩ (Fin.lt_def.2 (by change 5 - b < 5; omega))
    rw [show 5 - (5 - b) = b by omega] at key
    have m : pt (.w i a) < pt (.w (F.K - 1) 0) := E.bar'.gt _ hv
    exact key ((sg_iff m (D.lt (j := F.K - 1) (a := 0) (b := b) (by omega) hb.1 hb.2)).1 hc)

/-- `quota`; `hx`: "h(x)≥2 since the label repeats on a strict start". -/
theorem quota_ok (h3 : 3 ≤ F.K) (ht : F.types = six) (hx : 2 ≤ (lab cup Q (pt (.w 0 0))).1)
    (hY7 : ∀ m k, ∀ t ∈ six, Y 7 m k (Tab.num t) ↔ labR cup Q (pt .p) = t ∧ labR cup Q (pt (.w k 5)) = t)
    (hY8 : ∀ m k, ∀ t ∈ six, Y 8 m k (Tab.num t) ↔ (labR cup Q (pt .p) = t ∧ labR cup Q (pt (.w k 5)) = t) ∧ pt (.w k 5) < pt .p)
    (hY9 : ∀ m, Y 9 m 0 0 ↔ ∃ k, 0 < k ∧ k < F.K ∧ ∃ t ∈ six, (labR cup Q (pt .p) = t ∧ labR cup Q (pt (.w k 5)) = t) ∧ pt (.w k 5) < pt .p) :
    All (val cup Q F pt Y) (F.tab.quotaC y e) := by
  have B := D.ban
  have G := D.gen
  have htt : F.tab.F.types = six := ht
  have r1 : ∀ m k, ∀ t ∈ six, (Tr (val cup Q F pt Y) (Tab.rep1L m k t) ↔ labR cup Q (pt .p) = t ∧ labR cup Q (pt (.w k 5)) = t) := fun m k t h => by
    unfold Tab.rep1L
    rw [tr_andL]
    · exact Iff.rfl
    · exact hY7 m k t h
  have r2' : ∀ m k, ∀ t ∈ six, (val cup Q F pt Y (.ax (.aux 8 m k (Tab.num t))) ↔ Tr (val cup Q F pt Y) (Tab.rep1L m k t) ∧
      Tr (val cup Q F pt Y) (F.tab.lt (.w k 5) .p)) := fun m k t h => by
    rw [r1 m k t h, tr_lt G]
    exact hY8 m k t h
  have r2 : ∀ m k, ∀ t ∈ six, (Tr (val cup Q F pt Y) (F.tab.rep2L m k t) ↔ (labR cup Q (pt .p) = t ∧ labR cup Q (pt (.w k 5)) = t) ∧ pt (.w k 5) < pt .p) :=
    fun m k t h => by
      unfold Tab.rep2L
      rw [tr_andL (r2' m k t h), r1 m k t h, tr_lt G]
  have rep : ∀ m, All (val cup Q F pt Y) (F.tab.repC m) := fun m => by
    unfold Tab.repC
    simp only [all_append, all_flatMap]
    refine ⟨fun k _ t h1 => ⟨andC_ok (hY7 m k t (htt ▸ h1)), andC_ok (r2' m k t (htt ▸ h1))⟩, orC_ok ((hY9 m).trans ?_)⟩
    simp only [List.mem_flatMap, List.mem_map, mem_strict, htt]
    constructor
    · rintro ⟨k, h0, hk, t, h1, h2⟩
      exact ⟨_, ⟨k, ⟨h0, hk⟩, t, h1, rfl⟩, (r2 m k t h1).2 h2⟩
    · rintro ⟨_, ⟨k, ⟨h0, hk⟩, t, h1, rfl⟩, h2⟩
      exact ⟨k, h0, hk, t, h1, (r2 m k t h1).1 h2⟩
  have nc : ¬ (alt = .C ∨ alt = .E) → alt ≠ .E := fun h h' => h (Or.inr h')
  have cE : ∀ {m : ℕ × ℕ}, alt = .C ∨ alt = .E → lab cup Q (pt (.w 0 0)) = m → lab cup Q (pt y) = m → alt ≠ .E := fun hU h1 h2 h =>
    (W.E h).1 (h2.trans h1.symm)
  unfold Tab.quotaC
  simp only [all_append, all_flatMap, all_map, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_neg, tr_tag, tr_sg, tr_lt G, tr_eq G, tr_core, hA.c,
    or_false, and_true]
  refine ⟨⟨⟨?_, fun m hm => ⟨⟨?_, rep _⟩, fun k hk => ?_⟩⟩, fun d _ i _ j _ _ => trans_ok B G d i j⟩, fun i hi => ⟨?_, fun j hj _ => ?_⟩⟩
  · exact ⟨or_iff_not_imp_left.2 fun h => (W.same (nc h)).1, or_iff_not_imp_left.2 fun h => (W.same (nc h)).2⟩
  · exact not_or_of_imp fun hU => not_or_of_imp fun h1 => not_or_of_imp fun h2 => (W.same (cE hU h1 h2)).2
  · refine not_or_of_imp fun hU => not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp fun h4 h5 => ?_
    have hk : k < F.K - 2 := List.mem_range.1 hk
    obtain ⟨j, h0, hj, t, _, h6, h7⟩ := (hY9 (Tab.num m)).1 h4
    exact W.twice hU (W.same (cE hU h1 h2)).1 ⟨⟨k + 2, by omega, by omega, (show lab cup Q (pt (.w (k + 2) 0)) = m from h5).trans (show lab cup Q (pt y) = m from h2).symm⟩,
      j, h0, hj, h7, h6.2.trans h6.1.symm⟩
  · have hi := mem_strict.1 hi
    have hX := V.mem i hi.1 hi.2 0 (by norm_num)
    exact (sg_iff (D.lt (by omega) (by norm_num) (by norm_num)) ((D.lt (j := 0) (a := 1) (b := 5) (by omega) (by norm_num) (by norm_num)).trans (V.bar.gt _ hX))).2
      (V.first_turn B hx hX (D.isSt hi.2))
  · have hi := mem_strict.1 hi
    have hj := mem_strict.1 hj
    have hX := V.mem i hi.1 hi.2 0 (by norm_num)
    have hX' := V.mem j hj.1 hj.2 0 (by norm_num)
    have m : ∀ {a}, a < 5 → pt (.w 0 a) < pt (.w i 0) := fun ha => (D.lt (by omega) ha (by norm_num)).trans (V.bar.gt _ hX)
    refine ⟨not_or_of_imp fun h1 => not_or_of_imp fun h2 => ?_, not_or_of_imp fun h1 => not_or_of_imp fun h2 hc => ?_, not_or_of_imp fun h1 => not_or_of_imp fun h2 hc => ?_⟩
    · exact (sg_iff (m (by norm_num)) h1).2 (V.before_21 B hX (D.isSt hi.2) hX' h1 h2).1
    · exact (V.before_21 B hX (D.isSt hi.2) hX' h1 h2).2.1 ((sg_iff (D.lt (by omega) (by norm_num) (by norm_num)) (m (by norm_num))).1 hc)
    · exact (V.before_21 B hX (D.isSt hi.2) hX' h1 h2).2.2 ((sg_iff (D.lt (by omega) (by norm_num) (by norm_num)) (m (by norm_num))).1 hc)

/-- `sides`. -/
theorem sides_ok (h3 : 3 ≤ F.K) (ht : F.types = six)
    (hY10 : ∀ j, ∀ t ∈ six, Y 10 0 j (Tab.num t) ↔ labR cup Q (pt (.w j 5)) = t ∧ labR cup Q (pt .p) = t)
    (hY10' : ∀ j, ∀ t ∈ six, Y 10 1 j (Tab.num t) ↔ lab cup Q (pt (.w j 0)) = t ∧ lab cup Q (pt y) = t)
    (hY11 : ∀ j, ∀ t ∈ six, Y 11 0 j (Tab.num t) ↔ pt (.w j 5) < pt .p ∧ labR cup Q (pt (.w j 5)) = t ∧ labR cup Q (pt .p) = t)
    (hY11' : ∀ j, ∀ t ∈ six, Y 11 1 j (Tab.num t) ↔ pt y < pt (.w j 0) ∧ lab cup Q (pt (.w j 0)) = t ∧ lab cup Q (pt y) = t)
    (hY12 : Y 12 0 0 0 ↔ ∃ j, 0 < j ∧ j < F.K ∧ ∃ t ∈ six, pt (.w j 5) < pt .p ∧ labR cup Q (pt (.w j 5)) = t ∧ labR cup Q (pt .p) = t)
    (hY12' : Y 12 1 0 0 ↔ ∃ j, 0 < j ∧ j < F.K ∧ ∃ t ∈ six, pt y < pt (.w j 0) ∧ lab cup Q (pt (.w j 0)) = t ∧ lab cup Q (pt y) = t) :
    All (val cup Q F pt Y) (F.tab.sidesC y alt) := by
  have B := D.ban
  have G := D.gen
  have htt : F.tab.F.types = six := ht
  have p1 : ∀ j, ∀ t ∈ six, (Tr (val cup Q F pt Y) (Tab.moreP1 j t) ↔ labR cup Q (pt (.w j 5)) = t ∧ labR cup Q (pt .p) = t) := fun j t h => by
    unfold Tab.moreP1
    rw [tr_andL]
    · exact Iff.rfl
    · exact hY10 j t h
  have p2 : ∀ j, ∀ t ∈ six, (Tr (val cup Q F pt Y) (Tab.moreY1 y j t) ↔ lab cup Q (pt (.w j 0)) = t ∧ lab cup Q (pt y) = t) := fun j t h => by
    unfold Tab.moreY1
    rw [tr_andL]
    · exact Iff.rfl
    · exact hY10' j t h
  have p3' : ∀ j, ∀ t ∈ six, (val cup Q F pt Y (.ax (.aux 11 0 j (Tab.num t))) ↔ Tr (val cup Q F pt Y) (F.tab.lt (.w j 5) .p) ∧
      Tr (val cup Q F pt Y) (Tab.moreP1 j t)) := fun j t h => by
    rw [p1 j t h, tr_lt G]
    exact hY11 j t h
  have p4' : ∀ j, ∀ t ∈ six, (val cup Q F pt Y (.ax (.aux 11 1 j (Tab.num t))) ↔ Tr (val cup Q F pt Y) (F.tab.lt y (.w j 0)) ∧
      Tr (val cup Q F pt Y) (Tab.moreY1 y j t)) := fun j t h => by
    rw [p2 j t h, tr_lt G]
    exact hY11' j t h
  have p3 : ∀ j, ∀ t ∈ six, (Tr (val cup Q F pt Y) (F.tab.moreP j t) ↔ pt (.w j 5) < pt .p ∧ labR cup Q (pt (.w j 5)) = t ∧ labR cup Q (pt .p) = t) :=
    fun j t h => by
      unfold Tab.moreP
      rw [tr_andL (p3' j t h), p1 j t h, tr_lt G]
  have p4 : ∀ j, ∀ t ∈ six, (Tr (val cup Q F pt Y) (F.tab.moreY y j t) ↔ pt y < pt (.w j 0) ∧ lab cup Q (pt (.w j 0)) = t ∧ lab cup Q (pt y) = t) :=
    fun j t h => by
      unfold Tab.moreY
      rw [tr_andL (p4' j t h), p2 j t h, tr_lt G]
  have mP : Tr (val cup Q F pt Y) Tab.manyP ↔ Y 12 0 0 0 := Iff.rfl
  have mY : Tr (val cup Q F pt Y) Tab.manyY ↔ Y 12 1 0 0 := Iff.rfl
  have rp : Y 12 0 0 0 → ∃ j, 0 < j ∧ j < F.K ∧ pt (.w j 5) < pt .p ∧ labR cup Q (pt (.w j 5)) = labR cup Q (pt .p) := fun h => by
    obtain ⟨j, h0, hj, t, _, g1, g2, g3⟩ := hY12.1 h
    exact ⟨j, h0, hj, g1, g2.trans g3.symm⟩
  unfold Tab.sidesC
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, gd_ok fun h => ?_⟩, gd_ok fun h => ?_⟩, gd_ok fun h => ?_⟩, ?_⟩
  · cases halt : alt with
    | L => simpa only [Tab.branchC, all_cons, all_nil, good_cons, good_nil, tr_left2, or_false, and_true] using hA.l.2 halt
    | R => simpa only [Tab.branchC, all_cons, all_nil, good_cons, good_nil, tr_right2, or_false, and_true] using hA.r.2 halt
    | C =>
      simp only [Tab.branchC, all_cons, all_nil, all_map, good_cons, good_nil, tr_core, tr_not, tr_tag, or_false, and_true]
      exact ⟨hA.c.2 (Or.inl halt), fun t _ => not_or_of_imp fun h => (W.C halt).trans h⟩
    | E =>
      simp only [Tab.branchC, all_cons, all_nil, all_map, good_cons, good_nil, tr_core, tr_not, tr_tag, or_false, and_true]
      exact ⟨hA.c.2 (Or.inr halt), fun t _ => not_or_of_imp fun h h' => (W.E halt).1
        ((show lab cup Q (pt y) = t from h').trans (show lab cup Q (pt (.w 0 0)) = t from h).symm)⟩
  · unfold Tab.manyC
    simp only [all_append, all_flatMap]
    refine ⟨⟨fun j _ t h1 => ?_, orC_ok (hY12.trans ?_)⟩, orC_ok (hY12'.trans ?_)⟩
    · have h1 : t ∈ six := htt ▸ h1
      exact ⟨⟨⟨andC_ok (hY10 j t h1), andC_ok (p3' j t h1)⟩, andC_ok (hY10' j t h1)⟩, andC_ok (p4' j t h1)⟩
    · simp only [List.mem_flatMap, List.mem_map, mem_strict, htt]
      constructor
      · rintro ⟨k, h0, hk, t, h1, h2⟩
        exact ⟨_, ⟨k, ⟨h0, hk⟩, t, h1, rfl⟩, (p3 k t h1).2 h2⟩
      · rintro ⟨_, ⟨k, ⟨h0, hk⟩, t, h1, rfl⟩, h2⟩
        exact ⟨k, h0, hk, t, h1, (p3 k t h1).1 h2⟩
    · simp only [List.mem_flatMap, List.mem_map, mem_strict, htt]
      constructor
      · rintro ⟨k, h0, hk, t, h1, h2⟩
        exact ⟨_, ⟨k, ⟨h0, hk⟩, t, h1, rfl⟩, (p4 k t h1).2 h2⟩
      · rintro ⟨_, ⟨k, ⟨h0, hk⟩, t, h1, rfl⟩, h2⟩
        exact ⟨k, h0, hk, t, h1, (p4 k t h1).1 h2⟩
  · -- L
    have h : alt = .L := hA.l.1 (by rwa [tr_not, not_not, tr_left2] at h)
    obtain ⟨X', b1, b2, b3⟩ := W.L h
    have L21 := W.L21 h
    have h1K : 1 < F.K := by omega
    unfold Tab.sideL
    simp only [all_append, all_flatMap, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_sg, or_false, and_true, List.mem_range]
    have hHV : pt (.w 0 5) < pt (.w 1 5) := V.gt one_pos h1K (by norm_num)
    have hVp : pt (.w 1 5) < pt .p := b1.gt _ b2
    refine ⟨⟨fun i hi => ⟨not_or_of_imp fun h => (L21 i hi h).1, not_or_of_imp fun h => (L21 i hi h).2⟩, fun j hj => ?_⟩, fun i hi => ⟨?_, fun v hv hc => ?_⟩⟩
    · have hj : j < 5 := by simp at hj; omega
      have m : pt (.w 1 j) < pt (.w 1 5) := D.lt h1K hj (by norm_num)
      have m0 : pt (.w 0 5) < pt (.w 1 j) := V.gt one_pos h1K (by omega)
      exact (sg_iff m0 m).2 ((packet B.rule m0 m hVp (V.chord _ (V.mem 1 one_pos h1K 5 (by norm_num)) hVp)).resolve_right
        (b1.corner _ b2 ⟨j, by omega⟩ (Fin.lt_def.2 hj)))
    · have hi : i < F.K - 2 := hi
      exact Base.no_21 B (V.enH B) (D.isEn h1K) (G.mem _) hHV (b1.gt _ (b3 (i + 2) (by omega) (by omega) 0 (by norm_num)))
    · have hi : i < F.K - 2 := hi
      have hv := b3 (i + 2) (by omega) (by omega) v (by simp at hv; omega)
      exact b1.pen B hv ((sg_iff (D.lt h1K (by norm_num) (by norm_num)) ((D.lt (a := 4) (b := 5) h1K (by norm_num) (by norm_num)).trans (b1.gt _ hv))).1 hc)
  · -- R
    have h : alt = .R := hA.r.1 (by rwa [tr_not, not_not, tr_right2] at h)
    obtain ⟨X', E, hp⟩ := W.R h
    unfold Tab.sideR
    simp only [all_append]
    refine ⟨⟨no11_ok fun i hi => W.no_11 V B h (by omega) (List.mem_range.1 hi), ?_⟩, shore_ok E D.amb G true⟩
    simp only [all_flatMap, all_map, good_cons, good_nil, tr_sg, or_false]
    intro i hi t ht'
    have hi := mem_middle.1 hi
    have hv := E.inner i hi.1 hi.2 t (by simp at ht'; omega)
    exact (sg_iff (E.bar.gt _ hv) (E.bar'.gt _ hv)).2 (E.chord _ hv)
  · -- C, E
    have hU : alt = .C ∨ alt = .E := hA.c.1 (by rwa [tr_not, not_not, tr_core] at h)
    unfold Tab.sideU
    simp only [all_append, all_flatMap, all_map, all_cons, all_nil, good_cons, good_nil, tr_not, tr_tag, tr_lt G, tr_eq G, tr_inc B G, tr_out B G, tr_cell B, mP, mY,
      or_false, and_true, List.mem_range]
    refine ⟨⟨?_, fun i hi => ⟨?_, ?_⟩⟩, fun i hi => ⟨⟨?_, ?_⟩, fun j hj => ?_⟩⟩
    · refine not_or_of_imp fun h1 => not_or_of_imp fun h2 h4 => ?_
      obtain ⟨j, h0, hj, t, _, g1, g2, g3⟩ := hY12'.1 h4
      have h1j : 1 < j := by
        rcases Nat.lt_or_ge 1 j with h | h
        · exact h
        · obtain rfl : j = 1 := by omega
          exact absurd (g1.trans_eq h1.symm) (lt_irrefl _)
      exact W.twice hU h1 ⟨⟨j, h1j, hj, g2.trans g3.symm⟩, rp h2⟩
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => (W.known V B hU (rp h1) hi h2).1
    · exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => (W.known V B hU (rp h1) hi h2).2
    · have hi := mem_strict.1 hi
      exact not_or_of_imp fun h1 => not_or_of_imp fun h2 => W.no_21 V B hU (rp h2) (V.mem i hi.1 hi.2 0 (by norm_num)) (D.isSt hi.2) (V.lt_p hi.1 hi.2 (by norm_num)) h1
    · have hi := mem_strict.1 hi
      refine not_or_of_imp fun h1 => not_or_of_imp fun h2 => not_or_of_imp fun h4 => ?_
      have h4 : lab cup Q (pt (.w i 0)) = (3, 1) := h4
      by_contra hc
      simp only [not_or] at hc
      have k1 := W.hy2 V B
      have k2 := W.sty.2
      have k3 : (lab cup Q (pt y)).2 ≤ (lab cup Q (pt y)).1 := sec_le_hgt (c := cup) (Q := Q) (x := pt y)
      have k4 : 3 ≤ (lab cup Q (pt y)).1 := by
        by_contra hk
        have k5 : (lab cup Q (pt y)).1 = 2 := by omega
        have k6 : (lab cup Q (pt y)).2 = 1 ∨ (lab cup Q (pt y)).2 = 2 := by omega
        rcases k6 with k6 | k6
        · exact hc.1 (Prod.ext k5 k6)
        · exact hc.2 (Prod.ext k5 k6)
      have k7 := W.dom V B (G.mem (.w i 0)) h1 (by rw [h4]; exact k4) (by rw [h4]; exact k2)
      have k8 := (cell_two (by norm_num)).1 (W.sec_two V B hU (rp h2) (V.mem i hi.1 hi.2 0 (by norm_num)) (D.isSt hi.2) (V.lt_p hi.1 hi.2 (by norm_num)) h1 k7)
      have k9 : sec cup Q (pt (.w i 0)) = 1 := congrArg Prod.snd h4
      omega
    · have hi := mem_strict.1 hi
      have hj := mem_strict.1 hj
      have k : 3 ≤ rk cup Q (pt y) (pt (.w i 0)) → 3 ≤ rkO cup Q (pt (.w j 5)) (pt .p) → pt (.w j 5) < pt (.w i 0) ∧ cup (pt y) (pt (.w j 5)) (pt (.w i 0)) ∧
          cup (pt (.w j 5)) (pt (.w i 0)) (pt .p) ∧ Cell cup Q (pt (.w i 0)) 2 2 ∧ CellR cup Q (pt (.w j 5)) 2 2 := fun h1 h2 =>
        W.mixY V B hU (V.mem i hi.1 hi.2 0 (by norm_num)) (D.isSt hi.2) (V.lt_p hi.1 hi.2 (by norm_num)) (rk_mem (c := cup) (Q := Q) (x := pt y) (y := pt (.w i 0)) (by omega)).2.2
          (V.mem j hj.1 hj.2 5 (by norm_num)) (D.isEn hj.2) (W.lt_end V hj.1 hj.2 (by norm_num) (by norm_num)) h1 h2
      exact ⟨not_or_of_imp fun h1 => not_or_of_imp fun h2 => (k h1 h2).1, not_or_of_imp fun h1 => not_or_of_imp fun h2 => (k h1 h2).2.2.2.1,
        not_or_of_imp fun h1 => not_or_of_imp fun h2 => (k h1 h2).2.2.2.2⟩
  · simp only [all_flatMap, all_append, all_ite', all_map, good_cons, good_nil, tr_not, tr_sg, or_false]
    intro i hi
    have hi := mem_strict.1 hi
    refine ⟨fun v hv hc => ?_, fun j hj _ => late3_ok D V hi.1 hi.2 (mem_strict.1 hj).2⟩
    have hv := V.mem i hi.1 hi.2 v (by simp at hv; omega)
    exact V.bar.pen B hv ((sg_iff (D.lt (by omega) (by norm_num) (by norm_num)) ((D.lt (j := 0) (a := 4) (b := 5) (by omega) (by norm_num) (by norm_num)).trans (V.bar.gt _ hv))).1 hc)

end Groups

end Heptagon.Cover21.Base
