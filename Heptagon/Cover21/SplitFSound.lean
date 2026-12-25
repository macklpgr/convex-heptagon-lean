/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.SplitFSplit
public import Heptagon.Cover22.Sound

/-!
# Every configuration of a split row satisfies the formula of the row

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818).

`sound`: a configuration `ConfSplit cup Q S.shape` (Interface.lean) gives a true assignment of `formulaS S`, for each of the 73 rows `S` of `rowsF`. The family is first
replaced by `sat cup F` (SplitFSide.lean). **`noSplit_of_unsat`**, `splitRows_of_unsat`: the field `split` of `Rows`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.SplitF

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {F : Finset (Finset P)} {H : P}

/-! ### The points of the earlier cup -/

/-- The points of `EvW` of Cover22/Sound.lean for the move b: the cup `g` from `x` to `q`, a cup `z` to `p`, a cup `f` from `y`. -/
def prePt (z f g : Fin 6 → P) : Wn → P
  | .x => g 0
  | .q => g 5
  | .y => f 0
  | .p => z 5
  | .pen => z 4
  | .sec => f 1
  | .mid i => g (Fin.ofNat 6 i)
  | .zz i => z (Fin.ofNat 6 i)
  | .ff i => f (Fin.ofNat 6 i)

theorem prePt_mem {z f g : Fin 6 → P} (hz : ∀ i, z i ∈ Q) (hf : ∀ i, f i ∈ Q) (hg : ∀ i, g i ∈ Q) (s : Wn) : prePt z f g s ∈ Q := by
  cases s
  · exact hg _
  · exact hg _
  · exact hf _
  · exact hz _
  · exact hz _
  · exact hf _
  · exact hg _
  · exact hz _
  · exact hf _

theorem preG_of {z f g : Fin 6 → P} {pt : Nm → P} (hpt : ∀ s, pt (.ev 0 s) = prePt z f g s) (hp : Prefix cup Q F g) (hz : SixIn cup F z)
    (hf : SixIn cup F f) (h1 : lab cup Q (f 0) = lab cup Q (g 0)) (h2 : labR cup Q (z 5) = labR cup Q (g 5)) : PreG cup Q pt F := by
  have e1 : (fun i : Fin 6 => pt (midN 0 .b i)) = g := by
    funext i
    fin_cases i <;> exact hpt _
  have e2 : (fun i : Fin 6 => pt (ffN 0 .b i)) = f := by
    funext i
    fin_cases i <;> exact hpt _
  have e3 : (fun i : Fin 6 => pt (zzN 0 .b i)) = z := by
    funext i
    fin_cases i <;> exact hpt _
  refine ⟨by rw [e1]; exact hp, ?_, ?_, by rw [e2]; exact hf, by rw [e3]; exact hz⟩
  · rw [hpt, hpt]; exact h1.symm
  · rw [hpt, hpt]; exact h2.symm

/-- "These exist by repetition in the original family." -/
theorem exists_pre (h6 : SixCups cup Q F) {g : Fin 6 → P} (hp : Prefix cup Q F g) : ∃ z f, SixIn cup F z ∧ SixIn cup F f ∧
    lab cup Q (f 0) = lab cup Q (g 0) ∧ labR cup Q (z 5) = labR cup Q (g 5) := by
  obtain ⟨y, hy, h1⟩ := hp.y
  obtain ⟨p, hp', h2⟩ := hp.p
  obtain ⟨f, hf, rfl⟩ := Side.exists_sixIn_start h6 hy
  obtain ⟨z, hz, rfl⟩ := Side.exists_sixIn_end h6 hp'
  exact ⟨z, f, hz, hf, h1, h2⟩

theorem prefix_sat {g : Fin 6 → P} (hp : Prefix cup Q F g) : Prefix cup Q (sat cup F) g where
  mono := hp.mono
  isCup := hp.isCup
  mem := hp.mem
  gt := fun d hd => hp.gt d (pts_sat.1 hd)
  corner := fun i hi e he => hp.corner i hi e (pts_sat.1 he)
  y := by
    obtain ⟨y, hy, h⟩ := hp.y
    exact ⟨y, starts_sat.2 hy, h⟩
  p := by
    obtain ⟨y, hy, h⟩ := hp.p
    exact ⟨y, ends_sat.2 hy, h⟩

theorem joint_sat {k : ℕ} {r : Fin k → Fin 6 → P} {t : Fin 6 → P} (h : Joint cup Q F r t) {G : Finset (Finset P)} (hG : F ⊆ G) : Joint cup Q G r t :=
  fun j => (h j).imp (fun s => s.mono hG) fun s => s.mono hG

/-! ### Names -/

section Names

variable (S : SRow)

theorem moves_eq : S.row.moves = if S.shape.pre then [.b] else [] := rfl

theorem full_eq (h : ℕ) : S.row.full h = false := rfl

/-- The endpoints in `extras` are names of the row with the marked role. -/
theorem extras_ok : ∀ S ∈ rowsF, ∀ e ∈ S.extras, e.1 ∈ S.row.names ∧ S.row.mark e.2 e.1 = true := by decide +kernel

/-- No name of a row is one of the new names, and those are not marked. -/
theorem names_no_wit : ∀ S ∈ rowsF, ∀ i ∈ S.row.names, ∀ d n, i ≠ .lone d n := by
  have h : ∀ S ∈ rowsF, ∀ i ∈ S.row.names, (match i with | .lone _ _ => false | _ => true) = true := by decide +kernel
  rintro S hS i hi d n rfl
  exact absurd (h S hS _ hi) (by simp)

theorem marks_ok : Marks S.row S.more := by
  have h : ∀ i ∈ S.more, S.row.st i = false ∧ S.row.en i = false := by
    intro i hi
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hi
    exact ⟨rfl, rfl⟩
  constructor
  · intro i hi h1
    rcases List.mem_append.1 hi with h2 | h2
    · exact h2
    · rw [(h i h2).1] at h1
      simp at h1
  · intro i hi h1
    rcases List.mem_append.1 hi with h2 | h2
    · exact h2
    · rw [(h i h2).2] at h1
      simp at h1

end Names

/-! ### The assignment -/

set_option maxHeartbeats 1000000 in
theorem sound_aux (A : Ambient cup Q) {S : SRow} (hS' : S ∈ rowsF) {k l limit : ℕ} {inc : Inc} {tight : Bool} {R : Row} (hRr : R = S.row)
    (hR : R.shape = .split (if S.shape.pre then [.b] else []) k l inc limit tight none)
    (corner : Corner cup Q F H) (pre : S.shape.pre = true → ∃ g, Prefix cup Q F g) {r : Fin k → Fin 6 → P} {s : Fin l → Fin 6 → P} {t0 : Fin 6 → P}
    (pathsL : Paths cup Q F H r) (pathsR : Paths (P := Pᵒᵈ) (rev cup) Q F H s)
    (witL : inc = .endsAt → Wit cup F H t0) (witR : inc = .startsAt → Wit (P := Pᵒᵈ) (rev cup) F H t0)
    (jointL : S.inc = true → inc = .endsAt → Joint cup Q F r t0) (jointR : S.inc = true → inc = .startsAt → Joint (P := Pᵒᵈ) (rev cup) Q F s t0)
    (few : numSel cup Q inc r s t0 ≤ limit) (isTight : tight = true → Tight cup Q inc r s t0 limit) : ¬ Unsat (formulaS S) := by
  have h6 := corner.six
  have hQ := Side.pts_sub h6
  have hn : R.base.Nodup := by rw [hRr]; exact base_nodup S hS'
  have hs : R.slots = [] := by simp [Row.slots, hR]
  have hi : R.inci = inc := by simp [Row.inci, hR]
  have hS : R.isS = false := by simp [Row.isS, hR]
  have hk : R.cups false = k := by simp [Row.cups, hR]
  have hl : R.cups true = l := by simp [Row.cups, hR]
  have hb : R.base = .H :: (R.wing false ++ R.wing true) := by simp [Row.base, hR]
  have hf : R.full 0 = false := by simp [Row.full, hR]
  have hmv : R.moves = if S.shape.pre then [.b] else [] := by simp [Row.moves, hR]
  -- without a witness its points are `H`
  obtain ⟨t, t5, tQ, tL, tR, tl, tr, tt⟩ : ∃ t : Fin 6 → P, t 5 = H ∧ (∀ i, t i ∈ Q) ∧ (inc = .endsAt → SixIn cup F t) ∧
      (inc = .startsAt → SixIn (P := Pᵒᵈ) (rev cup) F t) ∧ startLabels cup Q inc r s t = startLabels cup Q inc r s t0 ∧
      endLabels cup Q inc r s t = endLabels cup Q inc r s t0 ∧ (inc ≠ .none → t = t0) := by
    cases inc
    · exact ⟨fun _ => H, rfl, fun _ => hQ corner.live, fun h => by simp at h, fun h => by simp at h, rfl, rfl, fun h => absurd rfl h⟩
    · exact ⟨t0, (witL rfl).last_eq, fun i => hQ ((witL rfl).six.live i), fun _ => (witL rfl).six, fun h => by simp at h, rfl, rfl, fun _ => rfl⟩
    · refine ⟨t0, (witR rfl).last_eq, fun i => ?_, fun h => by simp at h, fun _ => (witR rfl).six, rfl, rfl, fun _ => rfl⟩
      have h := (witR rfl).six.live i
      rw [pts_dual] at h
      exact hQ h
  -- the points of the earlier cup
  obtain ⟨W, hWQ, hW⟩ : ∃ W : Wn → P, (∀ s, W s ∈ Q) ∧ (S.shape.pre = true → ∀ pt : Nm → P, (∀ s, pt (.ev 0 s) = W s) → PreG cup Q pt F) := by
    by_cases hp : S.shape.pre = true
    · obtain ⟨g, hg⟩ := pre hp
      obtain ⟨z, f, hz, hf, h1, h2⟩ := exists_pre h6 hg
      exact ⟨prePt z f g, prePt_mem (fun i => hQ (hz.live i)) (fun i => hQ (hf.live i)) hg.mem, fun _ pt hpt => preG_of hpt hg hz hf h1 h2⟩
    · exact ⟨fun _ => H, fun _ => hQ corner.live, fun h => absurd h hp⟩
  let pb : Nm → P := fun i => match i with
    | .w false j i => if hj : j < k then r ⟨j, hj⟩ (Fin.ofNat 6 i) else H
    | .w true j i => if hj : j < l then s ⟨j, hj⟩ (Fin.ofNat 6 i) else H
    | .ext i => t (Fin.ofNat 6 i)
    | .ev _ s => W s
    | _ => H
  have bL : ∀ j (hj : j < k) i, pb (.w false j i) = r ⟨j, hj⟩ (Fin.ofNat 6 i) := fun j hj i => by simp only [pb, hj, dite_true]
  have bR : ∀ j (hj : j < l) i, pb (.w true j i) = s ⟨j, hj⟩ (Fin.ofNat 6 i) := fun j hj i => by simp only [pb, hj, dite_true]
  have hw : ∀ d i, i ∈ R.wing d → (∃ j t, j < R.cups d ∧ t < 6 ∧ i = .w d j t) ∨
      (inc = if d then .startsAt else .endsAt) ∧ ∃ t < 5, i = .ext t := by
    intro d i hi'
    simp only [Row.wing, hs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.length_nil, List.range_zero,
      List.filter_nil, List.map_nil, List.not_mem_nil, or_false] at hi'
    rcases hi' with ⟨j, hj, t, ht, rfl⟩ | h
    · exact Or.inl ⟨j, t, hj, ht, rfl⟩
    · split_ifs at h with hx
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨t, ht, rfl⟩ := h
        refine Or.inr ⟨?_, t, ht, rfl⟩
        rw [Row.extOn, hi, beq_iff_eq] at hx
        exact hx
      · simp at h
  have ends_right : ends (right F H) = starts (P := Pᵒᵈ) (left (P := Pᵒᵈ) F H) :=
    (starts_dual (F := right F H)).symm.trans (congrArg (starts (P := Pᵒᵈ)) left_dual.symm)
  -- the points of the sides, with their roles
  have liveL : ∀ i ∈ R.wing false, Live R pb F i ∧ pb i < H ∧ (R.en i = true → pb i ∈ ends (left F H)) := by
    intro i hi'
    rcases hw false i hi' with ⟨j, m, hj, _, rfl⟩ | ⟨he, m, hm5, rfl⟩
    · rw [hk] at hj
      have h := pathsL.six ⟨j, hj⟩
      have e1 : R.en (.w false j m) = true → pb (.w false j m) ∈ ends (left F H) := fun h1 => by
        obtain rfl : m = 5 := by simpa [Row.en] using h1
        rw [bL j hj]
        exact h.last
      refine ⟨⟨?_, fun h1 => ?_, fun h1 => ends_mono left_sub (e1 h1)⟩, ?_, e1⟩
      · rw [bL j hj]; exact (Side.left_pts (h.live _)).1
      · obtain rfl : m = 0 := by simpa [Row.st] using h1
        rw [bL j hj]
        exact starts_mono left_sub h.start
      · rw [bL j hj]; exact (Side.left_pts (h.live _)).2
    · have he : inc = .endsAt := he
      have h := tL he
      have e1 : ¬ R.en (.ext m) = true := by simp [Row.en, hi, he]
      refine ⟨⟨h.live _, fun h1 => ?_, fun h1 => absurd h1 e1⟩, ?_, fun h1 => absurd h1 e1⟩
      · obtain ⟨rfl, _⟩ : m = 0 ∧ _ := by simpa [Row.st] using h1
        exact h.start
      · rw [← t5]
        refine h.mono (Fin.lt_def.2 ?_)
        change m % 6 < 5
        omega
  have liveR : ∀ i ∈ R.wing true, Live R pb F i ∧ H < pb i ∧ (R.st i = true → pb i ∈ starts (right F H)) := by
    intro i hi'
    rcases hw true i hi' with ⟨j, m, hj, _, rfl⟩ | ⟨he, m, hm5, rfl⟩
    · rw [hl] at hj
      have h := pathsR.six ⟨j, hj⟩
      have e1 : R.st (.w true j m) = true → pb (.w true j m) ∈ starts (right F H) := fun h1 => by
        obtain rfl : m = 5 := by simpa [Row.st, hS] using h1
        rw [bR j hj, starts_right_dual]
        exact h.last
      have h2 := Side.left_pts (P := Pᵒᵈ) (h.live (Fin.ofNat 6 m))
      refine ⟨⟨?_, fun h1 => starts_mono right_sub (e1 h1), fun h1 => ?_⟩, ?_, e1⟩
      · rw [bR j hj]
        have h3 := h2.1
        rw [pts_dual] at h3
        exact h3
      · obtain rfl : m = 0 := by simpa [Row.en, hS] using h1
        refine ends_mono (right_sub (H := H)) ?_
        rw [bR j hj, ends_right]
        exact h.start
      · rw [bR j hj]; exact h2.2
    · have he : inc = .startsAt := he
      have h := tR he
      have e1 : ¬ R.st (.ext m) = true := by simp [Row.st, hi, he]
      have h3 := h.live (Fin.ofNat 6 m)
      rw [pts_dual] at h3
      refine ⟨⟨h3, fun h1 => absurd h1 e1, fun h1 => ?_⟩, ?_, fun h1 => absurd h1 e1⟩
      · obtain ⟨rfl, _⟩ : m = 0 ∧ _ := by simpa [Row.en] using h1
        have h4 := h.start
        rw [starts_dual] at h4
        exact h4
      · have h4 : t 5 < t (Fin.ofNat 6 m) :=
          h.mono (a := Fin.ofNat 6 m) (b := 5) (Fin.lt_def.2 (by change m % 6 < 5; omega))
        rw [t5] at h4
        exact h4
  have liveH : Live R pb F .H := by
    refine ⟨corner.live, fun h => ?_, fun h => ?_⟩
    · have he : inc = .startsAt := by simpa [Row.st, hi] using h
      have h4 := (tR he).last
      rw [ends_dual, t5] at h4
      exact h4
    · have he : inc = .endsAt := by simpa [Row.en, hi] using h
      have h4 := (tL he).last
      rw [t5] at h4
      exact h4
  have live : ∀ i ∈ R.base, Live R pb F i := by
    intro i hi'
    rw [hb, List.mem_cons, List.mem_append] at hi'
    rcases hi' with rfl | hi' | hi'
    · exact liveH
    · exact (liveL i hi').1
    · exact (liveR i hi').1
  have hpb : ∀ i, pb i ∈ Q := by
    intro i
    match i with
    | .w false j i =>
      by_cases hj : j < k
      · rw [bL j hj]
        exact hQ (Side.left_pts ((pathsL.six ⟨j, hj⟩).live _)).1
      · simp only [pb, hj, dite_false]
        exact hQ corner.live
    | .w true j i =>
      by_cases hj : j < l
      · rw [bR j hj]
        have h := (Side.left_pts (P := Pᵒᵈ) ((pathsR.six ⟨j, hj⟩).live (Fin.ofNat 6 i))).1
        rw [pts_dual] at h
        exact hQ h
      · simp only [pb, hj, dite_false]
        exact hQ corner.live
    | .lone _ _ => exact hQ corner.live
    | .H => exact hQ corner.live
    | .ev _ _ => exact hWQ _
    | .ext _ => exact tQ _
  -- the ambient points for the second digits
  have hdig : ∀ e : Nm × Bool, ∃ p, p ∈ Q ∧ (1 ≤ (lb cup Q e.2 (pb e.1)).2 → Digit cup Q e.2 (pb e.1) p) := fun e => by
    by_cases h : 1 ≤ (lb cup Q e.2 (pb e.1)).2
    · obtain ⟨p, hp⟩ := exists_dig e.2 h
      exact ⟨p, hp.mem, fun _ => hp⟩
    · exact ⟨H, hQ corner.live, fun h' => absurd h' h⟩
  choose dg hdQ hdg using hdig
  obtain ⟨pt, p1, p2, p3⟩ : ∃ pt : Nm → P, (∀ i, pt i ∈ Q) ∧ (∀ i, (∀ d n, i ≠ .lone d n) → pt i = pb i) ∧
      ∀ n e, S.extras[n]? = some e → pt (.lone true n) = dg e := by
    refine ⟨fun i => match i with
      | .lone true n => match S.extras[n]? with
        | some e => dg e
        | none => H
      | i => pb i, fun i => ?_, fun i hi => ?_, fun n e he => ?_⟩
    · match i with
      | .lone true n =>
        change (match S.extras[n]? with | some e => dg e | none => H) ∈ Q
        split
        · exact hdQ _
        · exact hQ corner.live
      | .lone false n => exact hpb (.lone false n)
      | .w a b c => exact hpb (.w a b c)
      | .H => exact hpb .H
      | .ev a b => exact hpb (.ev a b)
      | .ext a => exact hpb (.ext a)
    · match i with
      | .lone d n => exact absurd rfl (hi d n)
      | .w _ _ _ => rfl
      | .H => rfl
      | .ev _ _ => rfl
      | .ext _ => rfl
    · change (match S.extras[n]? with | some e => dg e | none => H) = _
      rw [he]
  have pw : ∀ d j t, pt (.w d j t) = pb (.w d j t) := fun d j t => p2 (.w d j t) (by simp)
  have pH : pt .H = H := p2 .H (by simp)
  have sub : ∀ d, ∀ i ∈ R.wing d, i ∈ R.base := fun d i hi => by
    rw [hb]
    cases d
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hi)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hi)
  have pe : ∀ i ∈ R.base, pt i = pb i := fun i hi => p2 i fun d n => names_no_wit S hS' i (by rw [← hRr]; exact List.mem_append_right _ hi) d n
  have live' : ∀ i ∈ R.base, Live R pt F i := fun i hi => by
    have h1 := live i hi
    have h2 := pe i hi
    exact ⟨h2 ▸ h1.pts, h2 ▸ h1.st, h2 ▸ h1.en⟩
  have cL : (fun (j : Fin k) (i : Fin 6) => pt (.w false j i)) = r := by
    funext j i
    rw [pw, bL j j.2, ofNat_val]
  have cR : (fun (j : Fin l) (i : Fin 6) => pt (.w true j i)) = s := by
    funext j i
    rw [pw, bR j j.2, ofNat_val]
  have cE' : ∀ i < 6, pt (extN i) = t (Fin.ofNat 6 i) := by
    intro i hi6
    unfold extN
    split_ifs with h
    · subst h
      rw [pH]
      exact t5.symm
    · exact p2 (.ext i) (by simp)
  have cE : (fun i : Fin 6 => pt (extN i)) = t := by
    funext i
    rw [cE' i i.2, ofNat_val]
  have pL : ∀ n, n = k → Paths cup Q F H fun (j : Fin n) (i : Fin 6) => pt (.w false j i) := by
    rintro _ rfl
    rw [cL]
    exact pathsL
  have pR : ∀ n, n = l → Paths (P := Pᵒᵈ) (rev cup) Q F H fun (j : Fin n) (i : Fin 6) => pt (.w true j i) := by
    rintro _ rfl
    rw [cR]
    exact pathsR
  have jL' : ∀ n, n = k → Joint cup Q F r t0 → Joint cup Q F (fun (j : Fin n) (i : Fin 6) => pt (.w false j i)) t0 := by
    rintro _ rfl h
    rw [cL]
    exact h
  have jR' : ∀ n, n = l → Joint (P := Pᵒᵈ) (rev cup) Q F s t0 →
      Joint (P := Pᵒᵈ) (rev cup) Q F (fun (j : Fin n) (i : Fin 6) => pt (.w true j i)) t0 := by
    rintro _ rfl h
    rw [cR]
    exact h
  have pre' : S.shape.pre = true → PreG cup Q pt F := fun hp => hW hp pt fun s => p2 (.ev 0 s) (by simp)
  have V : SpF cup Q R pt F H :=
    { corner := corner
      sideL := Corner.sideFacts A corner
      sideR := Corner.sideFacts_right A corner
      pH := pH
      live := live'
      sub := sub
      lt := fun i hi => by rw [pe i (sub _ i hi)]; exact (liveL i hi).2.1
      gt := fun i hi => by rw [pe i (sub _ i hi)]; exact (liveR i hi).2.1
      markL := fun i hi h => by rw [pe i (sub _ i hi)]; exact (liveL i hi).2.2 h
      markR := fun i hi h => by rw [pe i (sub _ i hi)]; exact (liveR i hi).2.2 h
      pathsL := pL _ hk
      pathsR := pR _ hl
      extL := fun h => by rw [cE]; exact tL (hi.symm.trans h)
      extR := fun h => by rw [cE]; exact tR (hi.symm.trans h) }
  have hzip : ∀ x ∈ R.moves.zipIdx, S.shape.pre = true ∧ x = (.b, 0) := by
    intro x hx
    rw [hmv] at hx
    by_cases hp : S.shape.pre = true
    · rw [hp] at hx
      exact ⟨hp, by simpa using hx⟩
    · rw [Bool.not_eq_true] at hp
      rw [hp] at hx
      simp at hx
  have hlater : S.shape.pre = true → ∀ j ∈ R.later 0, pt j ∈ pts F := by
    intro hp j hj
    rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨x, hx, _⟩ := List.mem_flatMap.1 hj
      obtain ⟨hx, hlt⟩ := List.mem_filter.1 hx
      rw [(hzip x hx).2] at hlt
      simp [Nat.blt_eq] at hlt
    · exact (live' j hj).pts
  have hside : ∀ d, ∀ e ∈ R.forceSide d, pt e.1 < pt e.2 := by
    intro d e he
    simp only [Row.forceSide, hS, Bool.false_eq_true, ite_false, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_range] at he
    rcases he with ((⟨i, hi', rfl⟩ | ⟨j, hj, i, hi5, rfl⟩) | ⟨j, hj, rfl⟩) | he
    · cases d
      · simp only [Bool.false_eq_true, ite_false]
        rw [pH]
        exact V.lt i hi'
      · simp only [ite_true]
        rw [pH]
        exact V.gt i hi'
    · cases d
      · exact (V.pathsL.six ⟨j, hj⟩).mono (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
      · simp only [Row.prior, hS, Bool.not_false, Bool.and_true, ite_true]
        exact (V.pathsR.six ⟨j, hj⟩).mono (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    · cases d
      · exact V.pathsL.start_lt ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
      · simp only [Row.prior, hS, Bool.not_false, Bool.and_true, ite_true]
        exact V.pathsR.start_lt ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
    · split_ifs at he with hx
      · simp only [List.mem_map, List.mem_range] at he
        obtain ⟨i, hi5, rfl⟩ := he
        rw [Row.extOn, beq_iff_eq] at hx
        cases d
        · exact (V.extL hx).mono (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
        · simp only [Row.prior, hS, Bool.not_false, Bool.and_true, ite_true]
          exact (V.extR hx).mono (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
      · simp at he
  have hmk : ∀ i ∈ R.names, (R.st i = true → IsSt cup Q (pt i) ∧ 1 ≤ sec cup Q (pt i)) ∧
      (R.en i = true → IsEn cup Q (pt i) ∧ 1 ≤ (labR cup Q (pt i)).2) := by
    intro i hi
    rcases mem_names hi with ⟨m, h', hx, hj⟩ | hb
    · obtain ⟨hp, hx⟩ := hzip _ hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact (pre' hp).marks A.rule corner hf hj
    · have h1 := live' i hb
      exact ⟨fun h => ⟨isSt_of h6 (h1.st h), corner.posS _ (h1.st h)⟩, fun h => ⟨isEn_of h6 (h1.en h), corner.posE _ (h1.en h)⟩⟩
  have G : Gen cup Q R pt :=
    { mem := p1
      kn := R.kn_ok fun e he => by
        unfold Row.forced at he
        rcases List.mem_append.1 he with he | he
        · rcases List.mem_append.1 he with he | he
          · obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
            obtain ⟨hp, rfl⟩ := hzip x hx
            exact (pre' hp).forced hf (hlater hp) e he
          · exact hside false e he
        · exact hside true e he
      st := fun i hi => (hmk i hi).1
      en := fun i hi => (hmk i hi).2 }
  have hinc : S.inc = true → ∀ h : inc ≠ .none, t = t0 := fun _ h => tt h
  subst hRr
  refine not_unsat (v := Cover22.val cup Q S.row pt) ?_
  have gen := general_okX A G (marks_ok S)
  have hsplit : All (Cover22.val cup Q S.row pt) S.row.tab.splitC := by
    refine split_ok A G V hR hn ?_ fun ht => ?_
    · simp only [labels]
      rw [cL, cR, cE, tl, tr]
      exact few
    · rw [cL, cR, cE]
      have T := isTight ht
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold numSel
        rw [tl, tr]
        exact T.full
      · rw [tl]; exact T.left_start
      · rw [tr]; exact T.left_end
      · rw [tl]; exact T.right_start
      · rw [tr]; exact T.right_end
  unfold formulaS clausesS
  rw [all_append, all_append, all_append, all_append, all_ite]
  refine ⟨⟨⟨⟨?_, hsplit⟩, fun hj => inc_ok A G V (fun h => ?_) fun h => ?_⟩, ?_⟩, gen⟩
  · unfold Tab.movesC
    rw [all_flatMap]
    intro x hx
    obtain ⟨hp, rfl⟩ := hzip x hx
    exact (pre' hp).move_ok (X := S.more) A G corner hf (hlater hp)
  · have he : inc = .endsAt := hi.symm.trans h
    rw [cE, tt (by rw [he]; simp)]
    exact jL' _ hk (jointL hj he)
  · have he : inc = .startsAt := hi.symm.trans h
    rw [cE, tt (by rw [he]; simp)]
    exact jR' _ hl (jointR hj he)
  · rw [all_flatMap]
    rintro ⟨⟨v, d⟩, n⟩ hx
    have hget := mem_zipIdx_get hx
    obtain ⟨h1, h2⟩ := extras_ok S hS' (v, d) (List.mem_of_getElem? hget)
    refine act_ok (X := S.more) A.ban G ?_
    have e1 : pt v = pb v := p2 v (names_no_wit S hS' v h1)
    have e2 : pt (SRow.wit n) = dg (v, d) := p3 n _ hget
    change Digit cup Q d (pt v) (pt (SRow.wit n))
    rw [e1, e2]
    refine hdg (v, d) ?_
    change 1 ≤ (lb cup Q d (pb v)).2
    rw [← e1]
    cases d
    · exact ((hmk v h1).1 h2).2
    · exact ((hmk v h1).2 h2).2

/-- **Soundness.** -/
theorem sound (A : Ambient cup Q) {S : SRow} (hS : S ∈ rowsF) (c : ConfSplit cup Q S.shape) : ¬ Unsat (formulaS S) := by
  have C := corner_sat c.corner
  have sL : Sel cup Q (sat cup c.F) c.r := c.selL.mono sub_sat
  have sR : Sel (P := Pᵒᵈ) (rev cup) Q (sat (P := P) cup c.F) c.s := Sel.mono (P := Pᵒᵈ) c.selR (sub_sat (P := P))
  refine sound_aux (F := sat cup c.F) (H := c.H) A hS rfl rfl C (fun h => ?_)
    (paths_of_sel A C sL fun j => to_left_sat (c.selL.six j) (c.strictL j))
    (paths_of_sel (P := Pᵒᵈ) A.dual (corner_dual C) sR fun j => to_right_sat (c.selR.six j) (c.strictR j))
    (fun h => ⟨(c.witL h).six.mono_fam sub_sat, (c.witL h).last_eq⟩)
    (fun h => ⟨SixIn.mono_fam (P := Pᵒᵈ) (c.witR h).six (sub_sat (P := P)), (c.witR h).last_eq⟩)
    (fun h h' => joint_sat (c.jointL (joint_ok S hS h) h') sub_sat)
    (fun h h' => joint_sat (P := Pᵒᵈ) (c.jointR (joint_ok S hS h) h') (sub_sat (P := P))) c.few c.isTight
  obtain ⟨g, hg⟩ := c.pre h
  exact ⟨g, prefix_sat hg⟩

/-! ### The rows -/

/-- **A split row whose formula is unsatisfiable has no configuration.** -/
theorem noSplit_of_unsat {S : SRow} (hS : S ∈ rowsF) (h : Unsat (formulaS S)) : NoSplit S.shape :=
  fun _ _ _ _ _ _ A c => sound A hS c h

/-- The field `split` of `Rows`. -/
theorem splitRows_of_unsat (h : ∀ S ∈ rowsF, Unsat (formulaS S)) : ∀ R ∈ splitRows, NoSplit R.2 := by
  intro R hR
  rw [← rowsF_eq, List.mem_map] at hR
  obtain ⟨S, hS, rfl⟩ := hR
  exact noSplit_of_unsat hS (h S hS)

end Heptagon.Cover21.SplitF

