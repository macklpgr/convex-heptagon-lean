/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.SoundCount
public import Heptagon.Cover22.Row

/-!
# Every configuration of a row satisfies the formula of the row

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

For each shape the names are mapped to points of the configuration (`Conf` in `Interface.lean`), and all clauses hold:
`sound : R ∈ rows → Ambient cup Q → Conf cup Q R.shape → ¬ Unsat (formula R)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap Heptagon.Cnf

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-! ### The witnesses of one move -/

def zW (m : Move) (i : ℕ) : Wn := if i = 4 then .pen else if i = 5 then (if m = .b then .p else .q) else .zz i

def fW (m : Move) (i : ℕ) : Wn := if i = 0 then (if m = .c then .x else .y) else if i = 1 then .sec else .ff i

def mW (m : Move) (i : ℕ) : Wn :=
  if i = 0 then (if m = .b then .x else .y) else if i = 5 then (if m = .b then .q else .p) else .mid i

theorem zzN_eq (h : ℕ) (m : Move) (i : ℕ) : zzN h m i = .ev h (zW m i) := by
  unfold zzN zW; split_ifs <;> rfl

theorem ffN_eq (h : ℕ) (m : Move) (i : ℕ) : ffN h m i = .ev h (fW m i) := by
  unfold ffN fW; split_ifs <;> rfl

theorem midN_eq (h : ℕ) (m : Move) (i : ℕ) : midN h m i = .ev h (mW m i) := by
  unfold midN mW; split_ifs <;> rfl

variable (cup) in
/-- The witnesses `W` of the event `E` as a move `m`. -/
structure EvW (m : Move) (E : Event P) (W : Wn → P) : Prop where
  x : W .x = E.x
  q : W .q = E.q
  y : W .y = E.y
  p : W .p = E.p
  zz : SixIn cup E.F fun i : Fin 6 => W (zW m i)
  ff : SixIn cup E.F fun i : Fin 6 => W (fW m i)
  zzG : m ≠ .a → SixIn cup E.G fun i : Fin 6 => W (zW m i)
  ffG : m ≠ .a → SixIn cup E.G fun i : Fin 6 => W (fW m i)
  mid : m ≠ .a → SixIn cup E.F fun i : Fin 6 => W (mW m i)

/-- The witnesses, from the three cups. -/
def wnPt (E : Event P) (z f g : Fin 6 → P) : Wn → P
  | .x => E.x
  | .q => E.q
  | .y => E.y
  | .p => E.p
  | .pen => z 4
  | .sec => f 1
  | .mid i => g (Fin.ofNat 6 i)
  | .zz i => z (Fin.ofNat 6 i)
  | .ff i => f (Fin.ofNat 6 i)

theorem wn_zz {E : Event P} {z f g : Fin 6 → P} {m : Move} (h : z 5 = if m = .b then E.p else E.q) :
    (fun i : Fin 6 => wnPt E z f g (zW m i)) = z := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases m <;> exact h.symm

theorem wn_ff {E : Event P} {z f g : Fin 6 → P} {m : Move} (h : f 0 = if m = .c then E.x else E.y) :
    (fun i : Fin 6 => wnPt E z f g (fW m i)) = f := by
  funext i
  fin_cases i
  · cases m <;> exact h.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem wn_mid {E : Event P} {z f g : Fin 6 → P} {m : Move} (h : g 0 = if m = .b then E.x else E.y)
    (h' : g 5 = if m = .b then E.q else E.p) : (fun i : Fin 6 => wnPt E z f g (mW m i)) = g := by
  funext i
  fin_cases i
  · cases m <;> exact h.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · cases m <;> exact h'.symm

theorem wnPt_mem {E : Event P} {z f g : Fin 6 → P} (hx : E.x ∈ Q) (hq : E.q ∈ Q) (hy : E.y ∈ Q) (hp : E.p ∈ Q)
    (hz : ∀ i, z i ∈ Q) (hf : ∀ i, f i ∈ Q) (hg : ∀ i, g i ∈ Q) (s : Wn) : wnPt E z f g s ∈ Q := by
  cases s
  · exact hx
  · exact hq
  · exact hy
  · exact hp
  · exact hz _
  · exact hf _
  · exact hg _
  · exact hz _
  · exact hf _

/-- Every event has its witnesses. -/
theorem exists_evW {m : Move} {E : Event P} (hb : E.Base cup Q m) : ∃ W : Wn → P, (∀ s, W s ∈ Q) ∧ EvW cup m E W := by
  cases m
  · have hb : EventA cup Q E := hb
    have hQ := Side.pts_sub hb.six
    obtain ⟨z, hz, hz5⟩ := Side.exists_sixIn_end hb.six hb.q_end
    obtain ⟨f, hf, hf0⟩ := Side.exists_sixIn_start hb.six hb.y_start
    refine ⟨wnPt E z f z, wnPt_mem (hQ (Side.starts_pts hb.x_start)) (hQ (Side.ends_pts hb.q_end))
      (hQ (Side.starts_pts hb.y_start)) (hQ (Side.ends_pts hb.p_end)) (fun i => hQ (hz.live i)) (fun i => hQ (hf.live i))
      (fun i => hQ (hz.live i)), rfl, rfl, rfl, rfl, ?_, ?_, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · rw [wn_zz hz5]; exact hz
    · rw [wn_ff hf0]; exact hf
  · have hb : EventB cup Q E := hb
    have hQ := Side.pts_sub hb.six
    have hG := hb.six.mono hb.sub
    have hQ' := Side.pts_sub hG
    obtain ⟨z, hz, hz5⟩ := Side.exists_sixIn_end hG hb.p_end
    obtain ⟨f, hf, hf0⟩ := Side.exists_sixIn_start hG hb.y_start
    obtain ⟨g, hg, hg0, hg5⟩ := hb.cup_xq
    refine ⟨wnPt E z f g, wnPt_mem (hg0 ▸ hQ (hg.live 0)) (hg5 ▸ hQ (hg.live 5))
      (hQ' (Side.starts_pts hb.y_start)) (hQ' (Side.ends_pts hb.p_end)) (fun i => hQ' (hz.live i)) (fun i => hQ' (hf.live i))
      (fun i => hQ (hg.live i)), rfl, rfl, rfl, rfl, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [wn_zz hz5]; exact hz.mono' hb.sub
    · rw [wn_ff hf0]; exact hf.mono' hb.sub
    · rw [wn_zz hz5]; exact hz
    · rw [wn_ff hf0]; exact hf
    · rw [wn_mid hg0 hg5]; exact hg
  · have hb := EventC.facts hb
    have hQ := Side.pts_sub hb.six
    have hG := hb.six.mono hb.sub
    have hQ' := Side.pts_sub hG
    obtain ⟨z, hz, hz5⟩ := Side.exists_sixIn_end hG hb.q_end
    obtain ⟨f, hf, hf0⟩ := Side.exists_sixIn_start hG hb.x_start
    obtain ⟨g, hg, hg0, hg5⟩ := hb.cup_yp
    refine ⟨wnPt E z f g, wnPt_mem (hQ' (Side.starts_pts hb.x_start)) (hQ' (Side.ends_pts hb.q_end))
      (hg0 ▸ hQ (hg.live 0)) (hg5 ▸ hQ (hg.live 5)) (fun i => hQ' (hz.live i)) (fun i => hQ' (hf.live i))
      (fun i => hQ (hg.live i)), rfl, rfl, rfl, rfl, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · rw [wn_zz hz5]; exact hz.mono' hb.sub
    · rw [wn_ff hf0]; exact hf.mono' hb.sub
    · rw [wn_zz hz5]; exact hz
    · rw [wn_ff hf0]; exact hf
    · rw [wn_mid hg0 hg5]; exact hg

theorem EvW.evG0 {pt : Nm → P} {h : ℕ} {m : Move} {E : Event P} (hb : E.Base cup Q m)
    (hW : EvW cup m E fun s => pt (.ev h s)) : EvG0 cup Q pt h m E where
  base := hb
  x := hW.x
  q := hW.q
  y := hW.y
  p := hW.p
  zz := by simp only [zzN_eq]; exact hW.zz
  ff := by simp only [ffN_eq]; exact hW.ff
  zzG := by simp only [zzN_eq]; exact hW.zzG
  ffG := by simp only [ffN_eq]; exact hW.ffG
  mid := by simp only [midN_eq]; exact hW.mid

/-! ### All moves of a row -/

section Assemble

variable {R : Row} {F : Finset (Finset P)}

theorem mem_moves {m : Move} {h : ℕ} (hm : (m, h) ∈ R.moves.zipIdx) : R.moves[h]? = some m := mem_zipIdx_get hm

theorem base_no_ev {i : Nm} (hi : i ∈ R.base) (h : ℕ) (s : Wn) : i ≠ .ev h s := by
  rintro rfl
  unfold Row.base at hi
  split at hi
  · simp at hi
  · simp [Row.wing] at hi

/-- The points of the witnesses are chosen for each move, those of the names from the split on are given by `pb`. -/
theorem assemble (E : ℕ → Event P) {d0 : P} (hd : d0 ∈ Q)
    (hbase : ∀ m h, (m, h) ∈ R.moves.zipIdx → (E h).Base cup Q m)
    (hafter : ∀ m h, (m, h) ∈ R.moves.zipIdx → R.later h ≠ [] → (E h).After cup Q m)
    (hchrono : ∀ h h', h < h' → h' < R.moves.length → (E h').F ⊆ (E h).G)
    (pb : Nm → P) (hpb : ∀ i, pb i ∈ Q) (live : ∀ i ∈ R.base, Live R pb F i) (now : ∀ h < R.moves.length, F ⊆ (E h).G) :
    ∃ pt : Nm → P, (∀ i, pt i ∈ Q) ∧ (∀ i, (∀ h s, i ≠ .ev h s) → pt i = pb i) ∧
      ∀ m h, (m, h) ∈ R.moves.zipIdx → EvG cup Q R pt h m (E h) := by
  have hW : ∀ h, ∃ W : Wn → P, (∀ s, W s ∈ Q) ∧ ∀ m, (m, h) ∈ R.moves.zipIdx → EvW cup m (E h) W := by
    intro h
    by_cases h1 : ∃ m, (m, h) ∈ R.moves.zipIdx
    · obtain ⟨m, hm⟩ := h1
      obtain ⟨W, h2, h3⟩ := exists_evW (hbase m h hm)
      refine ⟨W, h2, fun m' hm' => ?_⟩
      have h4 := (mem_moves hm).symm.trans (mem_moves hm')
      rw [Option.some.injEq] at h4
      exact h4 ▸ h3
    · exact ⟨fun _ => d0, fun _ => hd, fun m hm => absurd ⟨m, hm⟩ h1⟩
  choose W hWQ hWE using hW
  let pt : Nm → P := fun i => match i with
    | .ev h s => W h s
    | i => pb i
  have hpt : ∀ i, (∀ h s, i ≠ .ev h s) → pt i = pb i := by
    intro i hi
    cases i with
    | ev h s => exact absurd rfl (hi h s)
    | _ => rfl
  have h0 : ∀ m h, (m, h) ∈ R.moves.zipIdx → EvG0 cup Q pt h m (E h) := fun m h hm =>
    EvW.evG0 (hbase m h hm) (hWE h m hm)
  refine ⟨pt, fun i => ?_, hpt, fun m h hm => ⟨h0 m h hm, hafter m h hm, fun j hj => ?_⟩⟩
  · cases i with
    | ev h s => exact hWQ h s
    | _ => exact hpb _
  · rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨⟨m', h'⟩, hx, hj⟩ := List.mem_flatMap.1 hj
      obtain ⟨hx, hlt⟩ := List.mem_filter.1 hx
      have hlt : h < h' := by simpa [Nat.blt_eq] using hlt
      have hl : h' < R.moves.length := (List.getElem?_eq_some_iff.1 (mem_moves hx)).1
      exact ((h0 m' h' hx).frame hj).mono (hchrono h h' hlt hl)
    · have h1 := live j hj
      have h2 := hpt j (base_no_ev hj)
      have hl : h < R.moves.length := (List.getElem?_eq_some_iff.1 (mem_moves hm)).1
      exact Live.mono ⟨h2 ▸ h1.pts, h2 ▸ h1.st, h2 ▸ h1.en⟩ (now h hl)

theorem mem_names {i : Nm} (hi : i ∈ R.names) : (∃ m h, (m, h) ∈ R.moves.zipIdx ∧ i ∈ R.frame h m) ∨ i ∈ R.base := by
  rcases List.mem_append.1 hi with h | h
  · obtain ⟨⟨m, h'⟩, hx, hj⟩ := List.mem_flatMap.1 h
    exact Or.inl ⟨m, h', hx, hj⟩
  · exact Or.inr h

/-- `Gen` from the parts. -/
theorem gen_of (B : Ban cup Q) {E : ℕ → Event P} {pt : Nm → P} (hQ : ∀ i, pt i ∈ Q)
    (hE : ∀ m h, (m, h) ∈ R.moves.zipIdx → EvG cup Q R pt h m (E h))
    (live : ∀ i ∈ R.base, Live R pt F i ∧ SixCups cup Q F ∧ Stuck cup Q F)
    (side : ∀ d, ∀ e ∈ R.forceSide d, pt e.1 < pt e.2) : Gen cup Q R pt where
  mem := hQ
  kn := R.kn_ok fun e he => by
    unfold Row.forced at he
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨⟨m, h⟩, hx, he⟩ := List.mem_flatMap.1 he
        exact (hE m h hx).forced e he
      · exact side false e he
    · exact side true e he
  st i hi h := by
    rcases mem_names hi with ⟨m, h', hx, hj⟩ | hb
    · exact stuck_st B (hE m h' hx).six (hE m h' hx).stuck (((hE m h' hx).frame hj).st h)
    · obtain ⟨h1, h2, h3⟩ := live i hb
      exact stuck_st B h2 h3 (h1.st h)
  en i hi h := by
    rcases mem_names hi with ⟨m, h', hx, hj⟩ | hb
    · exact stuck_en B (hE m h' hx).six (hE m h' hx).stuck (((hE m h' hx).frame hj).en h)
    · obtain ⟨h1, h2, h3⟩ := live i hb
      exact stuck_en B h2 h3 (h1.en h)

/-- All clauses, from those of the split. -/
theorem formula_ok (A : Ambient cup Q) {E : ℕ → Event P} {pt : Nm → P} (G : Gen cup Q R pt)
    (hE : ∀ m h, (m, h) ∈ R.moves.zipIdx → EvG cup Q R pt h m (E h)) (hs : All (val cup Q R pt) R.tab.splitC) :
    ¬ Unsat (formula R) := by
  refine not_unsat (v := val cup Q R pt) ?_
  unfold formula Tab.clauses
  rw [List.append_assoc, all_append, all_append]
  refine ⟨⟨?_, hs⟩, general_ok A G⟩
  unfold Tab.movesC
  rw [all_flatMap]
  rintro ⟨m, h⟩ hx
  exact move_ok A G (hE m h hx)

end Assemble

/-! ### Earlier moves of a split -/

section Earlier

variable {w : List Move} {F : Finset (Finset P)}

/-- The events of `Past` as a sequence. -/
def Past.seq (H : Past cup Q w F) (E0 : Event P) (h : ℕ) : Event P := if hh : h < w.length then H.ev ⟨h, hh⟩ else E0

theorem Past.seq_lt (H : Past cup Q w F) (E0 : Event P) {h : ℕ} (hh : h < w.length) : H.seq E0 h = H.ev ⟨h, hh⟩ := by
  unfold Past.seq
  rw [dite_eq_left hh]

theorem Past.seq_ge (H : Past cup Q w F) (E0 : Event P) {h : ℕ} (hh : w.length ≤ h) : H.seq E0 h = E0 := by
  unfold Past.seq
  rw [dite_eq_right (not_lt.2 hh)]

theorem get_of {w : List Move} {m : Move} {h : ℕ} (hx : w[h]? = some m) : ∃ hh : h < w.length, w.get ⟨h, hh⟩ = m := by
  obtain ⟨hh, he⟩ := List.getElem?_eq_some_iff.1 hx
  exact ⟨hh, he⟩

/-- `assemble` for a split after the moves `w`. -/
theorem Past.assemble {R : Row} (H : Past cup Q w F) (hR : R.moves = w) {d0 : P} (hd : d0 ∈ Q) (pb : Nm → P)
    (hpb : ∀ i, pb i ∈ Q) (live : ∀ i ∈ R.base, Live R pb F i) :
    ∃ pt : Nm → P, (∀ i, pt i ∈ Q) ∧ (∀ i, (∀ h s, i ≠ .ev h s) → pt i = pb i) ∧
      ∀ m h, (m, h) ∈ R.moves.zipIdx → EvG cup Q R pt h m (H.seq ⟨∅, ∅, d0, d0, d0, d0⟩ h) := by
  subst hR
  refine Cover22.assemble _ hd (fun m h hx => ?_) (fun m h hx _ => ?_) (fun h h' hlt hl => ?_) pb hpb live fun h hh => ?_
  · obtain ⟨hh, he⟩ := get_of (mem_moves hx)
    rw [H.seq_lt _ hh, ← he]
    exact H.base ⟨h, hh⟩
  · obtain ⟨hh, he⟩ := get_of (mem_moves hx)
    rw [H.seq_lt _ hh, ← he]
    exact H.after ⟨h, hh⟩
  · rw [H.seq_lt _ hl, H.seq_lt _ (hlt.trans hl)]
    exact H.chrono _ _ hlt
  · rw [H.seq_lt _ hh]
    exact H.now _

end Earlier

/-! ### Family P -/

theorem sound_four (A : Ambient cup Q) {R : Row} {w : List Move} {m : Move} (hR : R.shape = .four w m)
    (c : ConfFour cup Q w m) : ¬ Unsat (formula R) := by
  have hm : R.moves = w ++ [m] := by simp [Row.moves, hR]
  have hb : R.base = [] := by simp [Row.base, hR]
  have h6 : SixCups cup Q c.E.F ∧ c.E.F.Nonempty := by
    have h := c.base
    cases m
    · exact ⟨EventA.six h, (EventA.stuck h).1⟩
    · exact ⟨EventB.six h, (EventB.stuck h).1⟩
    · exact ⟨(EventC.facts h).six, (EventC.facts h).stuck.1⟩
  obtain ⟨h6, D, hD⟩ := h6
  obtain ⟨d0, p0, hA, _⟩ := h6.exists_start hD
  have hd := hA.subset hA.mem_start
  have last : ∀ {m' h}, (m', h) ∈ R.moves.zipIdx → h < w.length ∧ w[h]? = some m' ∨ h = w.length ∧ m' = m := by
    intro m' h hx
    have h1 := mem_moves hx
    rw [hm] at h1
    rcases lt_or_ge h w.length with h2 | h2
    · rw [List.getElem?_append_left h2] at h1
      exact Or.inl ⟨h2, h1⟩
    · rw [List.getElem?_append_right h2] at h1
      rcases Nat.eq_zero_or_pos (h - w.length) with h3 | h3
      · rw [h3] at h1
        exact Or.inr ⟨by omega, by simpa using h1.symm⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at h1
        simp at h1
  obtain ⟨pt, h1, _, h3⟩ := assemble (cup := cup) (Q := Q) (R := R) (F := ∅) (c.past.seq c.E) hd (fun m' h hx => by
      rcases last hx with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hh, he⟩ := get_of h2
        rw [c.past.seq_lt _ hh, ← he]
        exact c.past.base ⟨h, hh⟩
      · rw [c.past.seq_ge _ le_rfl]
        exact c.base)
    (fun m' h hx hl => by
      rcases last hx with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hh, he⟩ := get_of h2
        rw [c.past.seq_lt _ hh, ← he]
        exact c.past.after ⟨h, hh⟩
      · exfalso
        obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hl
        unfold Row.later at hj
        rw [hb, List.append_nil] at hj
        obtain ⟨⟨m'', h'⟩, hx', _⟩ := List.mem_flatMap.1 hj
        obtain ⟨hx', hlt⟩ := List.mem_filter.1 hx'
        have hlt : w.length < h' := by simpa [Nat.blt_eq] using hlt
        rcases last hx' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
    (fun h h' hlt hl => by
      rw [hm, List.length_append, List.length_singleton] at hl
      have hh : h < w.length := by omega
      rw [c.past.seq_lt _ hh]
      rcases lt_or_ge h' w.length with h2 | h2
      · rw [c.past.seq_lt _ h2]
        exact c.past.chrono _ _ hlt
      · rw [c.past.seq_ge _ h2]
        exact c.past.now _)
    (fun _ => d0) (fun _ => hd) (fun i hi => by simp [hb] at hi) (fun _ _ => empty_subset _)
  have G : Gen cup Q R pt := gen_of (F := ∅) A.ban h1 h3 (fun i hi => by simp [hb] at hi) fun d e he => by
    have w0 : R.wing d = [] := by cases d <;> simp [Row.wing, Row.cups, Row.slots, Row.extOn, Row.inci, hR]
    have c0 : R.cups d = 0 := by simp [Row.cups, hR]
    have e0 : R.extOn d = false := by cases d <;> simp [Row.extOn, Row.inci, hR]
    simp [Row.forceSide, w0, c0, e0] at he
  refine formula_ok A G h3 ?_
  unfold Tab.splitC
  rw [show R.tab.R.shape = .four w m from hR]
  exact fun c hc => by simp at hc

/-! ### Family S -/

theorem ofNat_val (i : Fin 6) : Fin.ofNat 6 (i : ℕ) = i := Fin.ext (Nat.mod_eq_of_lt i.2)

theorem sound_shared (A : Ambient cup Q) {R : Row} {w : List Move} {s : List Role} (hR : R.shape = .shared w s)
    (c : ConfShared cup Q w s) : ¬ Unsat (formula R) := by
  obtain ⟨F, H, past, corner, sideL, sideR, u, v, slots⟩ := c
  have h6 := corner.six
  have hQ := Side.pts_sub h6
  obtain ⟨DL, hDL⟩ := corner.left_ne
  obtain ⟨DR, hDR⟩ := corner.right_ne
  obtain ⟨l0, hl0, _⟩ := Side.exists_sixIn (Side.six_left (H := H) h6) hDL
  obtain ⟨r0, hr0, _⟩ := Side.exists_sixIn (Side.six_right (H := H) h6) hDR
  -- the cups of all slots, and a strict cup where there is no slot
  let uL : ℕ → Fin 6 → P := fun j => if hj : j < s.length then u ⟨j, hj⟩ else l0
  let uR : ℕ → Fin 6 → P := fun j => if hj : j < s.length then v ⟨j, hj⟩ else r0
  have hL : ∀ j, SixIn cup (left F H) (uL j) := fun j => by
    by_cases hj : j < s.length
    · simp only [uL, hj, dite_true]; exact slots.left_six ⟨j, hj⟩
    · simp only [uL, hj, dite_false]; exact hl0
  have hRr : ∀ j, SixIn cup (right F H) (uR j) := fun j => by
    by_cases hj : j < s.length
    · simp only [uR, hj, dite_true]; exact slots.right_six ⟨j, hj⟩
    · simp only [uR, hj, dite_false]; exact hr0
  have uL' : ∀ j (hj : j < s.length), uL j = u ⟨j, hj⟩ := fun j hj => by simp only [uL, hj, dite_true]
  have uR' : ∀ j (hj : j < s.length), uR j = v ⟨j, hj⟩ := fun j hj => by simp only [uR, hj, dite_true]
  let pos : ℕ → Fin 6 := fun j => if s[j]? = some .last then 5 else 0
  let pb : Nm → P := fun i => match i with
    | .w false j i => uL j (Fin.ofNat 6 i)
    | .w true j i => uR j (Fin.ofNat 6 i)
    | .lone false j => uL j (pos j)
    | .lone true j => uR j (pos j)
    | _ => H
  have hm : R.moves = w := by simp [Row.moves, hR]
  have hs : R.slots = s := by simp [Row.slots, hR]
  have hi : R.inci = .none := by simp [Row.inci, hR]
  have hS : R.isS = true := by simp [Row.isS, hR]
  have hx : ∀ d, R.extOn d = false := fun d => by cases d <;> simp [Row.extOn, hi]
  have hb : R.base = .H :: (R.wing false ++ R.wing true) := by simp [Row.base, hR]
  have hw : ∀ d i, i ∈ R.wing d → (∃ j t, j < R.cups d ∧ t < 6 ∧ i = .w d j t) ∨ ∃ j, i = .lone d j := by
    intro d i hi
    simp only [Row.wing, hx, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, Bool.false_eq_true,
      ite_false, List.not_mem_nil, or_false] at hi
    rcases hi with ⟨j, hj, t, ht, rfl⟩ | ⟨j, _, rfl⟩
    · exact Or.inl ⟨j, t, hj, ht, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  have lone_st : ∀ {j}, R.slots[j]? = some .start → pos j = 0 := fun {j} h => by
    rw [hs] at h
    simp [pos, h]
  have lone_en : ∀ {j}, R.slots[j]? = some .last → pos j = 5 := fun {j} h => by
    rw [hs] at h
    simp [pos, h]
  have o0 : Fin.ofNat 6 0 = 0 := rfl
  have o5 : Fin.ofNat 6 5 = 5 := rfl
  -- the points of the sides, with their roles
  have liveL : ∀ i ∈ R.wing false, Live R pb (left F H) i := by
    intro i hi
    rcases hw false i hi with ⟨j, t, _, _, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨(hL j).live _, fun h => ?_, fun h => ?_⟩
      · obtain rfl : t = 0 := by simpa [Row.st, hS] using h
        exact (hL j).start
      · obtain rfl : t = 5 := by simpa [Row.en, hS] using h
        exact (hL j).last
    · refine ⟨(hL j).live _, fun h => ?_, fun h => ?_⟩
      · have h : R.slots[j]? = some .start := by simpa [Row.st] using h
        change uL j (pos j) ∈ _
        rw [lone_st h]
        exact (hL j).start
      · have h : R.slots[j]? = some .last := by simpa [Row.en] using h
        change uL j (pos j) ∈ _
        rw [lone_en h]
        exact (hL j).last
  have liveR : ∀ i ∈ R.wing true, Live R pb (right F H) i := by
    intro i hi
    rcases hw true i hi with ⟨j, t, _, _, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨(hRr j).live _, fun h => ?_, fun h => ?_⟩
      · obtain rfl : t = 0 := by simpa [Row.st, hS] using h
        exact (hRr j).start
      · obtain rfl : t = 5 := by simpa [Row.en, hS] using h
        exact (hRr j).last
    · refine ⟨(hRr j).live _, fun h => ?_, fun h => ?_⟩
      · have h : R.slots[j]? = some .start := by simpa [Row.st] using h
        change uR j (pos j) ∈ _
        rw [lone_st h]
        exact (hRr j).start
      · have h : R.slots[j]? = some .last := by simpa [Row.en] using h
        change uR j (pos j) ∈ _
        rw [lone_en h]
        exact (hRr j).last
  have live : ∀ i ∈ R.base, Live R pb F i := by
    intro i hi
    rw [hb, List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · exact ⟨corner.live, fun h => by simp [Row.st, ‹R.inci = .none›] at h, fun h => by simp [Row.en, ‹R.inci = .none›] at h⟩
    · exact (liveL i hi).mono left_sub
    · exact (liveR i hi).mono right_sub
  have hpb : ∀ i, pb i ∈ Q := by
    intro i
    have q1 : ∀ j t, uL j t ∈ Q := fun j t => hQ (pts_mono' left_sub ((hL j).live t))
    have q2 : ∀ j t, uR j t ∈ Q := fun j t => hQ (pts_mono' right_sub ((hRr j).live t))
    match i with
    | .w false j i => exact q1 _ _
    | .w true j i => exact q2 _ _
    | .lone false j => exact q1 _ _
    | .lone true j => exact q2 _ _
    | .H => exact hQ corner.live
    | .ev _ _ => exact hQ corner.live
    | .ext _ => exact hQ corner.live
  obtain ⟨pt, p1, p2, p3⟩ := past.assemble hm (hQ corner.live) pb hpb live
  have pw : ∀ d j t, pt (.w d j t) = pb (.w d j t) := fun d j t => p2 _ (by simp)
  have pH : pt .H = H := p2 _ (by simp)
  have sub : ∀ d, ∀ i ∈ R.wing d, i ∈ R.base := fun d i hi => by
    rw [hb]
    cases d
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hi)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hi)
  have pe : ∀ i ∈ R.base, pt i = pb i := fun i hi => p2 i (base_no_ev hi)
  have lt : ∀ i ∈ R.wing false, pt i < H := fun i hi => by
    rw [pe i (sub _ i hi)]; exact (Side.left_pts (liveL i hi).pts).2
  have gt : ∀ i ∈ R.wing true, H < pt i := fun i hi => by
    rw [pe i (sub _ i hi)]; exact (Side.right_pts (liveR i hi).pts).2
  have cL : ∀ j, (fun i : Fin 6 => pt (.w false j i)) = uL j := fun j => by
    funext i
    rw [pw]
    change uL j (Fin.ofNat 6 i) = _
    rw [ofNat_val]
  have cR : ∀ j, (fun i : Fin 6 => pt (.w true j i)) = uR j := fun j => by
    funext i
    rw [pw]
    change uR j (Fin.ofNat 6 i) = _
    rw [ofNat_val]
  have live' : ∀ i ∈ R.base, Live R pt F i := fun i hi => by
    have h1 := live i hi
    have h2 := pe i hi
    exact ⟨h2 ▸ h1.pts, h2 ▸ h1.st, h2 ▸ h1.en⟩
  -- the chosen end of a slot
  have sl : ∀ x ∈ R.slots.zipIdx, ∃ hj : x.2 < s.length, s.get ⟨x.2, hj⟩ = x.1 := fun x hx => by
    have h1 := mem_zipIdx_get hx
    rw [hs] at h1
    obtain ⟨hh, he⟩ := List.getElem?_eq_some_iff.1 h1
    exact ⟨hh, he⟩
  have eL : ∀ x ∈ R.slots.zipIdx, pt (R.slotEnd false x.2 x.1) = uL x.2 (if x.1 = .last then 5 else 0) := by
    intro x hx
    have h1 := mem_zipIdx_get hx
    unfold Row.slotEnd
    split_ifs with h2 h3 h3
    · rw [pw]; rfl
    · rw [pw]; rfl
    · rw [p2 _ (by simp)]
      change uL x.2 (pos x.2) = _
      rw [lone_en (h3 ▸ h1)]
    · rw [p2 _ (by simp)]
      change uL x.2 (pos x.2) = _
      have h4 : x.1 = .start := by cases h5 : x.1 with
        | start => rfl
        | last => exact absurd h5 h3
      rw [lone_st (h4 ▸ h1)]
  have eR : ∀ x ∈ R.slots.zipIdx, pt (R.slotEnd true x.2 x.1) = uR x.2 (if x.1 = .last then 5 else 0) := by
    intro x hx
    have h1 := mem_zipIdx_get hx
    unfold Row.slotEnd
    split_ifs with h2 h3 h3
    · rw [pw]; rfl
    · rw [pw]; rfl
    · rw [p2 _ (by simp)]
      change uR x.2 (pos x.2) = _
      rw [lone_en (h3 ▸ h1)]
    · rw [p2 _ (by simp)]
      change uR x.2 (pos x.2) = _
      have h4 : x.1 = .start := by cases h5 : x.1 with
        | start => rfl
        | last => exact absurd h5 h3
      rw [lone_st (h4 ▸ h1)]
  have V : SpS cup Q R pt F H :=
    { corner := corner
      sideL := sideL
      sideR := sideR
      pH := pH
      live := live'
      sub := sub
      lt := lt
      gt := gt
      markL := fun i hi h => by rw [pe i (sub _ i hi)]; exact (liveL i hi).en h
      markR := fun i hi h => by rw [pe i (sub _ i hi)]; exact (liveR i hi).st h
      cupsL := fun j _ => by rw [cL]; exact hL j
      cupsR := fun j _ => by rw [cR]; exact hRr j
      slot_start := fun x hx h => by
        have h1 := eL x hx
        have h2 := eR x hx
        obtain ⟨hj, h3⟩ := sl x hx
        rw [h] at h1 h2 h3
        simp only [reduceCtorEq, ite_false] at h1 h2
        rw [h1, h2]
        refine ⟨(hL _).start, (hRr _).start, ?_⟩
        rw [uL' _ hj, uR' _ hj]
        exact slots.lab_eq ⟨x.2, hj⟩ h3
      slot_last := fun x hx h => by
        have h1 := eL x hx
        have h2 := eR x hx
        obtain ⟨hj, h3⟩ := sl x hx
        rw [h] at h1 h2 h3
        simp only [ite_true] at h1 h2
        rw [h1, h2]
        refine ⟨(hL _).last, (hRr _).last, ?_⟩
        rw [uL' _ hj, uR' _ hj]
        exact slots.labR_eq ⟨x.2, hj⟩ h3
      slot_ne := fun x hx y hy hlt he => by
        rw [eL x hx, eL y hy]
        obtain ⟨hj, h3⟩ := sl x hx
        obtain ⟨hj', h3'⟩ := sl y hy
        rw [he] at h3' ⊢
        rw [uL' _ hj, uL' _ hj']
        cases h5 : x.1 with
        | start =>
          rw [h5] at h3 h3'
          exact (slots.lab_ne ⟨y.2, hj'⟩ ⟨x.2, hj⟩ hlt h3' h3).symm
        | last =>
          rw [h5] at h3 h3'
          exact (slots.labR_ne ⟨y.2, hj'⟩ ⟨x.2, hj⟩ hlt h3' h3).symm }
  have step : ∀ {r : Fin 6 → P}, StrictMono r → ∀ i < 5, r (Fin.ofNat 6 i) < r (Fin.ofNat 6 (i + 1)) := by
    intro r hr i hi
    refine hr (Fin.lt_def.2 ?_)
    change i % 6 < (i + 1) % 6
    omega
  have G : Gen cup Q R pt := gen_of (F := F) A.ban p1 p3 (fun i hi => ⟨live' i hi, h6, corner.stuck⟩) fun d e he => by
    simp only [Row.forceSide, hS, hx, Row.prior, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true,
      List.append_nil, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he
    rcases he with ⟨i, hi, rfl⟩ | ⟨j, hj, i, hi, rfl⟩
    · cases d
      · simp only [Bool.false_eq_true, ite_false]
        rw [pH]
        exact lt i hi
      · simp only [ite_true]
        rw [pH]
        exact gt i hi
    · simp only [pw]
      cases d
      · exact step (hL j).mono i hi
      · exact step (hRr j).mono i hi
  exact formula_ok A G p3 (shared_ok A G V hR)

/-! ### Families T, D, C -/

theorem sound_split (A : Ambient cup Q) {R : Row} {w : List Move} {k l limit : ℕ} {inc : Inc} {tight : Bool} {cyc : Option Side}
    (hR : R.shape = .split w k l inc limit tight cyc) (hn : R.base.Nodup) (c : ConfSplit cup Q w k l inc limit tight cyc) :
    ¬ Unsat (formula R) := by
  obtain ⟨F, H, past, corner, sideL, sideR, r, s, t0, pathsL, pathsR, witL, witR, few, isTight, cycL, cycR⟩ := c
  have h6 := corner.six
  have hQ := Side.pts_sub h6
  have hm : R.moves = w := by simp [Row.moves, hR]
  have hs : R.slots = [] := by simp [Row.slots, hR]
  have hi : R.inci = inc := by simp [Row.inci, hR]
  have hS : R.isS = false := by simp [Row.isS, hR]
  have hk : R.cups false = k := by simp [Row.cups, hR]
  have hl : R.cups true = l := by simp [Row.cups, hR]
  have hb : R.base = .H :: (R.wing false ++ R.wing true) := by simp [Row.base, hR]
  -- without a witness its points are `H`
  obtain ⟨t, t5, tQ, tL, tR, tl, tr⟩ : ∃ t : Fin 6 → P, t 5 = H ∧ (∀ i, t i ∈ Q) ∧ (inc = .endsAt → SixIn cup F t) ∧
      (inc = .startsAt → SixIn (P := Pᵒᵈ) (rev cup) F t) ∧ startLabels cup Q inc r s t = startLabels cup Q inc r s t0 ∧
      endLabels cup Q inc r s t = endLabels cup Q inc r s t0 := by
    cases inc
    · exact ⟨fun _ => H, rfl, fun _ => hQ corner.live, fun h => by simp at h, fun h => by simp at h, rfl, rfl⟩
    · exact ⟨t0, (witL rfl).last_eq, fun i => hQ ((witL rfl).six.live i), fun _ => (witL rfl).six, fun h => by simp at h, rfl, rfl⟩
    · refine ⟨t0, (witR rfl).last_eq, fun i => ?_, fun h => by simp at h, fun _ => (witR rfl).six, rfl, rfl⟩
      have h := (witR rfl).six.live i
      rw [pts_dual] at h
      exact hQ h
  let pb : Nm → P := fun i => match i with
    | .w false j i => if hj : j < k then r ⟨j, hj⟩ (Fin.ofNat 6 i) else H
    | .w true j i => if hj : j < l then s ⟨j, hj⟩ (Fin.ofNat 6 i) else H
    | .ext i => t (Fin.ofNat 6 i)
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
    | .ev _ _ => exact hQ corner.live
    | .ext _ => exact tQ _
  obtain ⟨pt, p1, p2, p3⟩ := past.assemble hm (hQ corner.live) pb hpb live
  have pw : ∀ d j t, pt (.w d j t) = pb (.w d j t) := fun d j t => p2 _ (by simp)
  have pH : pt .H = H := p2 _ (by simp)
  have sub : ∀ d, ∀ i ∈ R.wing d, i ∈ R.base := fun d i hi => by
    rw [hb]
    cases d
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hi)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hi)
  have pe : ∀ i ∈ R.base, pt i = pb i := fun i hi => p2 i (base_no_ev hi)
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
    · exact p2 _ (by simp)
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
  have V : SpT cup Q R pt F H :=
    { corner := corner
      sideL := sideL
      sideR := sideR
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
  have G : Gen cup Q R pt := gen_of (F := F) A.ban p1 p3 (fun i hi => ⟨live' i hi, h6, corner.stuck⟩) fun d e he => by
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
  have a0 : ∀ j : Fin k, pt (.w false j 0) = r j 0 := fun j => congrFun (congrFun cL j) 0
  have a5 : ∀ j : Fin k, pt (.w false j 5) = r j 5 := fun j => congrFun (congrFun cL j) 5
  have b0 : ∀ j : Fin l, pt (.w true j 0) = s j 0 := fun j => congrFun (congrFun cR j) 0
  have b5 : ∀ j : Fin l, pt (.w true j 5) = s j 5 := fun j => congrFun (congrFun cR j) 5
  refine formula_ok A G p3 (split_ok A G V hR hn ?_ (fun ht => ?_) (fun hc => ?_) fun hc => ?_)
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
  · simp only [a0, a5]
    exact cycL hc
  · simp only [b0, b5]
    exact cycR hc

/-! ### All rows -/

theorem base_nodup : ∀ R ∈ rows, R.base.Nodup := by decide +kernel

/-- **Soundness.** If `Q` (no 6-cap, no convex 7-gon) contains a configuration of the row, the formula of the row is satisfiable. -/
theorem sound (A : Ambient cup Q) {R : Row} (hR : R ∈ rows) (h : Conf cup Q R.shape) : ¬ Unsat (formula R) := by
  have hn := base_nodup R hR
  cases hs : R.shape with
  | four w m =>
    rw [hs] at h
    obtain ⟨c⟩ := h
    exact sound_four A hs c
  | shared w s =>
    rw [hs] at h
    obtain ⟨c⟩ := h
    exact sound_shared A hs c
  | split w k l inc limit tight cyc =>
    rw [hs] at h
    obtain ⟨c⟩ := h
    exact sound_split A hs hn c

end Heptagon.Cover22
