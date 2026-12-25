/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover22.SoundGen
public import Heptagon.Cover22.Paths

/-!
# The clauses of the moves hold in the picture

After "Twenty-two points meet every six-cup, and an upper bound for the convex heptagon problem" (hexagonmath.org/2612.07752).

`Live cup... F j`: the point of the name `j` is live in the family `F`, with its marked roles. `EvG`: the names of the move `h` are placed as the event
`E` says, later names are live after its deletion. From this the comparisons `forceEv` and the clauses `eventF`, `fixedF`, `pairF`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover22

open FourCap Heptagon.Cnf

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}
  {R : Row} {pt : Nm → P} {F G : Finset (Finset P)}

/-! ### Live names -/

variable (R pt) in
/-- The name `j` is a live point of `F`, a live start or end if it is marked so. -/
structure Live (F : Finset (Finset P)) (j : Nm) : Prop where
  pts : pt j ∈ pts F
  st : R.st j = true → pt j ∈ starts F
  en : R.en j = true → pt j ∈ ends F

theorem pts_mono' (h : F ⊆ G) : pts F ⊆ pts G := biUnion_subset_biUnion_of_subset_left _ h

theorem Live.mono {j : Nm} (h : Live R pt F j) (hF : F ⊆ G) : Live R pt G j :=
  ⟨pts_mono' hF h.pts, fun h1 => starts_mono hF (h.st h1), fun h1 => ends_mono hF (h.en h1)⟩

theorem stuck_st (B : Ban cup Q) (h6 : SixCups cup Q F) (hs : Stuck cup Q F) {x : P} (hx : x ∈ starts F) :
    IsSt cup Q x ∧ 1 ≤ sec cup Q x := by
  obtain ⟨D, _, p, _, hA⟩ := h6.arc_of_start hx
  obtain ⟨y, hy, hne, he⟩ := hs.2.1 x hx
  obtain ⟨D', _, p', _, hA'⟩ := h6.arc_of_start hy
  exact ⟨hA.isSt, one_le_sec_of_lab_eq B hA.isSt.mem hA'.isSt.mem hne.symm he.symm⟩

theorem stuck_en (B : Ban cup Q) (h6 : SixCups cup Q F) (hs : Stuck cup Q F) {x : P} (hx : x ∈ ends F) :
    IsEn cup Q x ∧ 1 ≤ (labR cup Q x).2 := by
  obtain ⟨D, _, p, _, hA⟩ := h6.arc_of_end hx
  obtain ⟨y, hy, hne, he⟩ := hs.2.2 x hx
  obtain ⟨D', _, p', _, hA'⟩ := h6.arc_of_end hy
  exact ⟨hA.isEn, one_le_sec_of_lab_eq (P := Pᵒᵈ) (cup := rev cup) B.dual hA.isEn.mem hA'.isEn.mem hne.symm he.symm⟩

theorem SixIn.six {r : Fin 6 → P} (h : SixIn cup F r) (hF : pts F ⊆ Q) : Six cup Q r :=
  ⟨fun i => hF (h.live i), h.mono, h.isCup⟩

theorem SixIn.mono' {r : Fin 6 → P} (h : SixIn cup F r) (hF : F ⊆ G) : SixIn cup G r :=
  ⟨h.mono, h.isCup, fun i => pts_mono' hF (h.live i), starts_mono hF h.start, ends_mono hF h.last⟩

/-- `impose`: all triples of six names in order. -/
theorem cupC_ok {r : ℕ → Nm} (h : StrictMono fun i : Fin 6 => pt (r i))
    (hc : ∀ i j k : Fin 6, i < j → j < k → cup (pt (r i)) (pt (r j)) (pt (r k))) : All (val cup Q R pt) (cupC r) := by
  unfold cupC
  simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_sg, or_false, and_true, List.mem_range]
  intro i hi j hj k hk hijk
  exact (sg_iff (h (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hijk.1) (h (a := ⟨j, hj⟩) (b := ⟨k, hk⟩) hijk.2)).2
    (hc ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hijk.1 hijk.2)

/-! ### Move c read in the usual direction -/

/-- `EventC` without reversal. -/
structure FactsC (cup : P → P → P → Prop) [∀ a b c, Decidable (cup a b c)] (Q : Finset P) (E : Event P) : Prop where
  six : SixCups cup Q E.F
  stuck : Stuck cup Q E.F
  corner : ∀ d ∈ pts E.F, ∀ e ∈ pts E.F, d < E.y → E.y < e → ¬ cup d E.y e
  cup_yp : ∃ r, SixIn cup E.F r ∧ r 0 = E.y ∧ r 5 = E.p
  sub : E.G ⊆ E.F
  lt : ∀ d ∈ pts E.G, d < E.y
  x_start : E.x ∈ starts E.G
  q_end : E.q ∈ ends E.G
  lab_eq : lab cup Q E.x = lab cup Q E.y
  labR_eq : labR cup Q E.q = labR cup Q E.p
  lab_y : lab cup Q E.y ∈ ({(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ))
  labR_p : labR cup Q E.p ∈ ({(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)} : Finset (ℕ × ℕ))

theorem EventC.facts {E : Event P} (h : EventC cup Q E) : FactsC cup Q E := by
  have h : EventB (P := Pᵒᵈ) (rev cup) Q E.flip := h
  refine ⟨?_, ?_, fun d hd e he h1 h2 => ?_, ?_, h.sub, fun d hd => ?_, ?_, ?_, h.labR_eq, h.lab_eq, h.labR_q, h.lab_x⟩
  · exact fun D hD => ⟨(h.six D hD).1, isCup_rev.1 (h.six D hD).2.1, (h.six D hD).2.2⟩
  · exact Stuck.dual (P := Pᵒᵈ) (cup := rev cup) h.stuck
  · have hd' : d ∈ pts (P := Pᵒᵈ) E.F := by rw [pts_dual]; exact hd
    have he' : e ∈ pts (P := Pᵒᵈ) E.F := by rw [pts_dual]; exact he
    exact h.corner e he' d hd' h2 h1
  · obtain ⟨r, hr, h0, h5⟩ := h.cup_xq
    exact ⟨fun i => r i.rev, SixIn.dual (P := Pᵒᵈ) (cup := rev cup) hr, h5, h0⟩
  · have hd' : d ∈ pts (P := Pᵒᵈ) E.G := by rw [pts_dual]; exact hd
    exact h.gt d hd'
  · have h1 : E.x ∈ ends (P := Pᵒᵈ) E.G := h.p_end
    rwa [ends_dual] at h1
  · have h1 : E.q ∈ starts (P := Pᵒᵈ) E.G := h.y_start
    rwa [starts_dual] at h1

/-! ### The names of a move -/

variable (cup Q pt) in
/-- The names of the move `h` are placed according to the event `E`. -/
structure EvG0 (h : ℕ) (m : Move) (E : Event P) : Prop where
  base : E.Base cup Q m
  x : pt (.ev h .x) = E.x
  q : pt (.ev h .q) = E.q
  y : pt (.ev h .y) = E.y
  p : pt (.ev h .p) = E.p
  zz : SixIn cup E.F fun i : Fin 6 => pt (zzN h m i)
  ff : SixIn cup E.F fun i : Fin 6 => pt (ffN h m i)
  zzG : m ≠ .a → SixIn cup E.G fun i : Fin 6 => pt (zzN h m i)
  ffG : m ≠ .a → SixIn cup E.G fun i : Fin 6 => pt (ffN h m i)
  mid : m ≠ .a → SixIn cup E.F fun i : Fin 6 => pt (midN h m i)

variable (cup Q R pt) in
/-- And the later names are live after its deletion. -/
structure EvG (h : ℕ) (m : Move) (E : Event P) : Prop extends EvG0 cup Q pt h m E where
  after : R.later h ≠ [] → E.After cup Q m
  later : ∀ j ∈ R.later h, Live R pt E.G j

section Event

variable {h : ℕ} {m : Move} {E : Event P}

theorem EvG0.six (V : EvG0 cup Q pt h m E) : SixCups cup Q E.F := by
  have hb := V.base
  cases m
  · exact EventA.six hb
  · exact EventB.six hb
  · exact (EventC.facts hb).six

theorem EvG0.stuck (V : EvG0 cup Q pt h m E) : Stuck cup Q E.F := by
  have hb := V.base
  cases m
  · exact EventA.stuck hb
  · exact EventB.stuck hb
  · exact (EventC.facts hb).stuck

theorem EvG.sub (V : EvG cup Q R pt h m E) (hl : R.later h ≠ []) : E.G ⊆ E.F := by
  have hb := V.base
  cases m
  · exact AfterA.sub (V.after hl)
  · exact EventB.sub hb
  · exact (EventC.facts hb).sub

theorem ne_nil {α : Type*} {l : List α} {a : α} (h : a ∈ l) : l ≠ [] := fun e => by simp [e] at h

theorem mem_wns {s : Wn} (hs : s ∈ R.wns h m) : s ∈ ([.x, .q, .y, .p] : List Wn) ∨
    (m ≠ .a ∧ s ∈ ([.mid 1, .mid 2, .mid 3, .mid 4] : List Wn)) ∨ s ∈ ([.pen, .sec] : List Wn) ∨
    s ∈ ([.zz 0, .zz 1, .zz 2, .zz 3, .ff 2, .ff 3, .ff 4, .ff 5] : List Wn) := by
  unfold Row.wns at hs
  simp only [List.mem_append] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · exact Or.inl hs
  · split_ifs at hs with hm
    · refine Or.inr (Or.inl ⟨?_, hs⟩)
      rintro rfl
      simp [Row.hasMid] at hm
    · simp at hs
  · split_ifs at hs with hm
    · exact Or.inr (Or.inr (Or.inl hs))
    · simp at hs
  · split_ifs at hs with hm
    · exact Or.inr (Or.inr (Or.inr hs))
    · simp at hs

theorem live_plain {s : Wn} (h1 : pt (.ev h s) ∈ pts F) (h2 : R.st (.ev h s) = false) (h3 : R.en (.ev h s) = false) :
    Live R pt F (.ev h s) :=
  ⟨h1, fun h4 => by simp [h2] at h4, fun h4 => by simp [h3] at h4⟩

/-- The names of the move are live at the move, with their roles. -/
theorem EvG0.frame (V : EvG0 cup Q pt h m E) {j : Nm} (hj : j ∈ R.frame h m) : Live R pt E.F j := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hj
  have hz := V.zz
  have hf := V.ff
  have hx : pt (.ev h .x) ∈ starts E.F := by
    cases m
    · rw [V.x]; exact EventA.x_start V.base
    · exact (V.mid (by simp)).start
    · exact hf.start
  have hy : pt (.ev h .y) ∈ starts E.F := by
    cases m
    · exact hf.start
    · exact hf.start
    · exact (V.mid (by simp)).start
  have hq : pt (.ev h .q) ∈ ends E.F := by
    cases m
    · exact hz.last
    · exact (V.mid (by simp)).last
    · exact hz.last
  have hp : pt (.ev h .p) ∈ ends E.F := by
    cases m
    · rw [V.p]; exact EventA.p_end V.base
    · exact hz.last
    · exact (V.mid (by simp)).last
  rcases mem_wns hs with hs | ⟨hm, hs⟩ | hs | hs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨Side.starts_pts hx, fun _ => hx, fun h1 => by simp [Row.en] at h1⟩
    · exact ⟨Side.ends_pts hq, fun h1 => by simp [Row.st] at h1, fun _ => hq⟩
    · exact ⟨Side.starts_pts hy, fun _ => hy, fun h1 => by simp [Row.en] at h1⟩
    · exact ⟨Side.ends_pts hp, fun h1 => by simp [Row.st] at h1, fun _ => hp⟩
  · have hM := V.mid hm
    rcases hs with rfl | rfl | rfl | rfl
    · exact live_plain (hM.live 1) rfl rfl
    · exact live_plain (hM.live 2) rfl rfl
    · exact live_plain (hM.live 3) rfl rfl
    · exact live_plain (hM.live 4) rfl rfl
  · rcases hs with rfl | rfl
    · exact live_plain (hz.live 4) rfl rfl
    · exact live_plain (hf.live 1) rfl rfl
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hz.live 0, fun _ => hz.start, fun h1 => by simp [Row.en] at h1⟩
    · exact live_plain (hz.live 1) rfl rfl
    · exact live_plain (hz.live 2) rfl rfl
    · exact live_plain (hz.live 3) rfl rfl
    · exact live_plain (hf.live 2) rfl rfl
    · exact live_plain (hf.live 3) rfl rfl
    · exact live_plain (hf.live 4) rfl rfl
    · exact ⟨hf.live 5, fun h1 => by simp [Row.st] at h1, fun _ => hf.last⟩

/-- All names of the move and the later ones are live at the move. -/
theorem EvG.live (V : EvG cup Q R pt h m E) {j : Nm} (hj : j ∈ R.frame h m ++ R.later h) : Live R pt E.F j := by
  rcases List.mem_append.1 hj with h1 | h1
  · exact V.frame h1
  · exact (V.later j h1).mono (V.sub (ne_nil h1))

/-! ### The known comparisons -/

theorem EvG.forced (V : EvG cup Q R pt h m E) : ∀ e ∈ R.forceEv h m, pt e.1 < pt e.2 := by
  have hz := V.zz.mono
  have hf := V.ff.mono
  have chainz : ∀ j < 5, pt (zzN h m j) < pt (zzN h m (j + 1)) := fun j hj =>
    hz (a := ⟨j, by omega⟩) (b := ⟨j + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
  have chainf : ∀ j < 5, pt (ffN h m j) < pt (ffN h m (j + 1)) := fun j hj =>
    hf (a := ⟨j, by omega⟩) (b := ⟨j + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
  have chainm : m ≠ .a → ∀ j < 5, pt (midN h m j) < pt (midN h m (j + 1)) := fun hm j hj =>
    (V.mid hm).mono (a := ⟨j, by omega⟩) (b := ⟨j + 1, by omega⟩) (Fin.mk_lt_mk.2 (Nat.lt_succ_self j))
  have hz4 : pt (zzN h m 4) < pt (zzN h m 5) := chainz 4 (by norm_num)
  have hf0 : pt (ffN h m 0) < pt (ffN h m 1) := chainf 0 (by norm_num)
  have hz04 : pt (zzN h m 0) < pt (zzN h m 4) := hz (a := 0) (b := 4) (by decide)
  have hf15 : pt (ffN h m 1) < pt (ffN h m 5) := hf (a := 1) (b := 5) (by decide)
  unfold Row.forceEv
  intro e he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · split_ifs at he
    · rcases List.mem_append.1 he with he | he
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
        obtain ⟨j, hj, rfl | rfl⟩ := he
        · exact chainz j hj
        · exact chainf j hj
      · cases m
        · simp at he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          rw [V.q]
          exact EventB.gt V.base _ ((V.zzG (by simp)).live 0)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          rw [V.y]
          exact (EventC.facts V.base).lt _ ((V.ffG (by simp)).live 5)
    · simp at he
  · split_ifs at he with hm
    · have hma : m ≠ .a := by
        rintro rfl
        simp [Row.hasMid] at hm
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      exact chainm hma j hj
    · simp at he
  · cases m
    · have hb : EventA cup Q E := V.base
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | he
      · rw [V.x, V.q]; exact hb.xq
      · rw [V.q, V.y]; exact hb.qy
      · rw [V.y, V.p]; exact hb.yp
      · rw [V.x]
        exact AfterA.gt (V.after (ne_nil hj)) _ (V.later j hj).pts
      · split_ifs at he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · rw [V.x]
            exact (hb.first _ (V.zz.live 0)).trans_lt hz04
          · exact hz4
          · exact hf0
          · rw [V.p]
            exact hf15.trans_le (hb.last _ (V.ff.live 5))
        · simp at he
    · have hb : EventB cup Q E := V.base
      have hm05 := (V.mid (by simp)).mono (a := 0) (b := 5) (by decide)
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | he
      · exact hm05
      · rw [V.q]
        exact hb.gt _ ((V.ffG (by simp)).live 0)
      · rw [V.q]
        exact hb.gt _ ((V.zzG (by simp)).live 5)
      · rw [V.q]
        exact hb.gt _ (V.later j hj).pts
      · split_ifs at he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · rw [V.q]
            exact hb.gt _ ((V.zzG (by simp)).live 4)
          · exact hz4
          · exact hf0
        · simp at he
    · have hb := EventC.facts V.base
      have hm05 := (V.mid (by simp)).mono (a := 0) (b := 5) (by decide)
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | he
      · exact hm05
      · rw [V.y]
        exact hb.lt _ ((V.ffG (by simp)).live 0)
      · rw [V.y]
        exact hb.lt _ ((V.zzG (by simp)).live 5)
      · rw [V.y]
        exact hb.lt _ (V.later j hj).pts
      · split_ifs at he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact hz4
          · exact hf0
          · rw [V.y]
            exact hb.lt _ ((V.ffG (by simp)).live 1)
        · simp at he

/-! ### The clauses -/

theorem event_ok (G : Gen cup Q R pt) (V : EvG cup Q R pt h m E) : All (val cup Q R pt) (R.tab.eventF h m) := by
  unfold Tab.eventF
  cases m
  · have hb : EventA cup Q E := V.base
    simp only [all_flatMap, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_sg, or_false, and_true]
    intro j hj _
    have hl := (V.live hj).pts
    rw [V.x, V.p]
    refine ⟨not_lt.2 (hb.last _ hl), not_lt.2 (hb.first _ hl), ?_⟩
    by_contra! h1
    exact h1.2.2 ((sg_iff h1.1 h1.2.1).2 (hb.chord _ hl h1.1 h1.2.1))
  · have hb : EventB cup Q E := V.base
    simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_sg, or_false, and_true,
      List.mem_range]
    intro i hi j hj _
    have hl := (V.live hj).pts
    have hi5 : i < 5 := by split_ifs at hi <;> omega
    have hM := V.mid (by simp)
    have h1 : pt (midN h .b i) < pt (.ev h .q) := hM.mono (a := ⟨i, by omega⟩) (b := 5) (Fin.mk_lt_mk.2 hi5)
    refine not_or_of_imp fun h2 => ?_
    rw [sg_iff h1 h2]
    rw [V.q] at h1 h2 ⊢
    exact hb.corner _ (hM.live ⟨i, by omega⟩) _ hl h1 h2
  · have hb := EventC.facts V.base
    simp only [all_flatMap, all_ite, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_sg, or_false, and_true,
      List.mem_range, List.mem_filter]
    intro i hi j hj _
    have hl := (V.live hj).pts
    have hi1 : 1 ≤ i := by
      have := Nat.le_of_ble_eq_true hi.2
      split_ifs at this <;> omega
    have hM := V.mid (by simp)
    have h1 : pt (.ev h .y) < pt (midN h .c i) := hM.mono (a := 0) (b := ⟨i, hi.1⟩) (Fin.mk_lt_mk.2 hi1)
    refine not_or_of_imp fun h2 => ?_
    rw [sg_iff h2 h1]
    rw [V.y] at h1 h2 ⊢
    exact hb.corner _ hl _ (hM.live ⟨i, hi.1⟩) h2 h1

theorem exactC_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (v : Nm) (d : Bool) {t : ℕ × ℕ} (ht : 1 ≤ t.1 ∧ 1 ≤ t.2) {g : L}
    (hg : Tr (val cup Q R pt) g → lb cup Q d (pt v) = t) : All (val cup Q R pt) (R.tab.exactC v d t g) := by
  have B := A.ban
  unfold Tab.exactC
  simp only [all_append, all_flatMap, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_cell B, tr_lt' G,
    tr_rnk B G, or_false, and_true]
  by_cases h : Tr (val cup Q R pt) g
  · have h := hg h
    cases d
    · have key := fun u : Nm => exacttag A.rule (u := pt u) (v := pt v) ht.1 ht.2 (G.mem u) (G.mem v) h
      have k1 := (key v).1
      refine ⟨⟨Or.inr k1.1, Or.inr k1.2.1, Or.inr k1.2.2.1, Or.inr k1.2.2.2⟩, fun u _ => ?_⟩
      obtain ⟨-, k2, k3, k4, k5, k6⟩ := key u
      exact ⟨fun _ => ⟨Or.inr k2, Or.inr (not_and_or.1 k3)⟩,
        fun _ => ⟨Or.inr k4, Or.inr (not_or_of_imp k5), Or.inr (not_or_of_imp k6)⟩⟩
    · have key := fun u : Nm => exacttagR A.rule (u := pt u) (v := pt v) ht.1 ht.2 (G.mem u) (G.mem v) h
      have k1 := (key v).1
      refine ⟨⟨Or.inr k1.1, Or.inr k1.2.1, Or.inr k1.2.2.1, Or.inr k1.2.2.2⟩, fun u _ => ?_⟩
      obtain ⟨-, k2, k3, k4, k5, k6⟩ := key u
      exact ⟨fun _ => ⟨Or.inr k2, Or.inr (not_and_or.1 k3)⟩,
        fun _ => ⟨Or.inr k4, Or.inr (not_or_of_imp k5), Or.inr (not_or_of_imp k6)⟩⟩
  · exact ⟨⟨Or.inl h, Or.inl h, Or.inl h, Or.inl h⟩, fun u _ => ⟨fun _ => ⟨Or.inl h, Or.inl h⟩,
      fun _ => ⟨Or.inl h, Or.inl h, Or.inl h⟩⟩⟩

theorem mem_zipIdx_get {α : Type*} {l : List α} {x : α × ℕ} (h : x ∈ l.zipIdx) : l[x.2]? = some x.1 :=
  List.mem_zipIdx_iff_getElem?.1 h

theorem mem_fiveTags {t : ℕ × ℕ} (h : t ∈ fiveTags) : 1 ≤ t.1 ∧ 1 ≤ t.2 := by
  simp only [fiveTags, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

/-- `repeated`. `i`, `j` have the same label; `i` is the first name if it is `x` or `q`. -/
theorem repeated_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (d hi : Bool) (j : Nm)
    (he : lb cup Q d (pt (.ev h (if d then .q else .x))) = lb cup Q d (pt j))
    (hr : 3 ≤ rI cup Q true (pt (.ev h (if d then .q else .x))) (pt j) ∧ d = false ∨
      3 ≤ rX cup Q true (pt (.ev h (if d then .q else .x))) (pt j) ∧ d = true)
    (hl : lb cup Q d (pt (.ev h (if d then .q else .x))) ∈
      (if hi then [(2, 2), (3, 2), (3, 3)] else [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)] : List (ℕ × ℕ))) :
    All (val cup Q R pt) (R.tab.repeatedC h (.ev h (if d then .q else .x)) j d hi) := by
  have B := A.ban
  unfold Tab.repeatedC
  simp only [all_cons, all_flatMap, good_map, good_cons, good_nil, or_false]
  refine ⟨?_, ?_, fun x hx v hv => exactC_ok A G v d (mem_fiveTags (List.fst_mem_of_mem_zipIdx hx)) fun hg => ?_⟩
  · simp only [tr_pos, val]
    cases hi
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with h | h | h | h | h <;> rw [h]
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
    · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      rcases hl with h | h | h <;> rw [h]
      · exact ⟨1, by simp, rfl⟩
      · exact ⟨3, by simp, rfl⟩
      · exact ⟨4, by simp, rfl⟩
  · rcases hr with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact (tr_inc B G).2 h1
    · exact (tr_out B G).2 h1
  · have h1 : fiveTags[x.2]? = some (lb cup Q d (pt (.ev h (if d then .q else .x)))) := hg
    rw [mem_zipIdx_get hx, Option.some.injEq] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact h1.symm
    · exact he.symm.trans h1.symm

theorem arc_of_sixIn {r : Fin 6 → P} (hF : pts F ⊆ Q) (h : SixIn cup F r) : Cc cup Q 6 (r 0) (r 5) :=
  (h.six hF).arc.toCc

theorem fixed_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : EvG cup Q R pt h m E) :
    All (val cup Q R pt) (R.tab.fixedF h m) := by
  have B := A.ban
  have hr := A.rule
  have hQ : pts E.F ⊆ Q := Side.pts_sub V.six
  have hz := V.zz.six hQ
  have hf := V.ff.six hQ
  unfold Tab.fixedF
  simp only [all_append, all_ite]
  refine ⟨⟨⟨⟨⟨fun hm => ?_, fun _ => ?_⟩, fun _ => ⟨cupC_ok hz.mono hz.turn, cupC_ok hf.mono hf.turn⟩⟩, ?_⟩, ?_⟩, ?_⟩
  · have hma : m ≠ .a := by
      rintro rfl
      simp [Row.hasMid] at hm
    have hM := (V.mid hma).six hQ
    exact cupC_ok hM.mono hM.turn
  · simp only [all_cons, all_nil, good_cons, good_nil, tr_inc B G, tr_out B G, or_false, and_true]
    cases m <;> exact ⟨(hf.rkO hr).1, (hz.rk hr).2.2.2.2⟩
  · cases m
    · have hb : EventA cup Q E := V.base
      refine repeated_ok A G false true (.ev h .y) ?_ (Or.inl ⟨?_, rfl⟩) ?_
      · simp only [Bool.false_eq_true, ite_false, V.x, V.y]
        exact hb.lab_eq.symm
      · simp only [Bool.false_eq_true, ite_false, V.x, V.y]
        exact (repeated_st B (V.x ▸ G.mem _) (V.y ▸ G.mem _) (hb.xq.trans hb.qy) hb.lab_eq.symm).1
      · simp only [Bool.false_eq_true, ite_false, ite_true, V.x]
        have := hb.lab_x
        simp only [mem_insert, mem_singleton] at this
        simpa [lb] using this
    · have hb : EventB cup Q E := V.base
      have hxy : E.x < E.y := by
        have h1 := (V.mid (by simp)).mono (a := 0) (b := 5) (by decide)
        have h2 : E.x < E.q := V.x ▸ V.q ▸ h1
        exact h2.trans (hb.gt _ (Side.starts_pts hb.y_start))
      refine repeated_ok A G false false (.ev h .y) ?_ (Or.inl ⟨?_, rfl⟩) ?_
      · simp only [Bool.false_eq_true, ite_false, V.x, V.y]
        exact hb.lab_eq.symm
      · simp only [Bool.false_eq_true, ite_false, V.x, V.y]
        exact (repeated_st B (V.x ▸ G.mem _) (V.y ▸ G.mem _) hxy hb.lab_eq.symm).1
      · simp only [Bool.false_eq_true, ite_false, V.x]
        have := hb.lab_x
        simp only [mem_insert, mem_singleton] at this
        simpa [lb] using this
    · have hb := EventC.facts V.base
      have hxy : E.x < E.y := hb.lt _ (Side.starts_pts hb.x_start)
      refine repeated_ok A G false false (.ev h .y) ?_ (Or.inl ⟨?_, rfl⟩) ?_
      · simp only [Bool.false_eq_true, ite_false, V.x, V.y]
        exact hb.lab_eq
      · simp only [Bool.false_eq_true, ite_false, V.x, V.y]
        exact (repeated_st B (V.x ▸ G.mem _) (V.y ▸ G.mem _) hxy hb.lab_eq).1
      · simp only [Bool.false_eq_true, ite_false, V.x]
        have := hb.lab_y
        rw [← hb.lab_eq] at this
        simp only [mem_insert, mem_singleton] at this
        simpa [lb] using this
  · cases m
    · have hb : EventA cup Q E := V.base
      refine repeated_ok A G true true (.ev h .p) ?_ (Or.inr ⟨?_, rfl⟩) ?_
      · simp only [ite_true, V.q, V.p]
        exact hb.labR_eq
      · simp only [ite_true, V.q, V.p]
        exact (repeated_en B (V.q ▸ G.mem _) (V.p ▸ G.mem _) (hb.qy.trans hb.yp) hb.labR_eq).1
      · simp only [ite_true, V.q]
        have := hb.labR_p
        rw [← hb.labR_eq] at this
        simp only [mem_insert, mem_singleton] at this
        simpa [lb] using this
    · have hb : EventB cup Q E := V.base
      have hqp : E.q < E.p := hb.gt _ (Side.ends_pts hb.p_end)
      refine repeated_ok A G true false (.ev h .p) ?_ (Or.inr ⟨?_, rfl⟩) ?_
      · simp only [ite_true, V.q, V.p]
        exact hb.labR_eq.symm
      · simp only [ite_true, V.q, V.p]
        exact (repeated_en B (V.q ▸ G.mem _) (V.p ▸ G.mem _) hqp hb.labR_eq.symm).1
      · simp only [ite_true, V.q, Bool.false_eq_true, ite_false]
        have := hb.labR_q
        simp only [mem_insert, mem_singleton] at this
        simpa [lb] using this
    · have hb := EventC.facts V.base
      have hqp : E.q < E.p := by
        have h1 := (V.mid (by simp)).mono (a := 0) (b := 5) (by decide)
        have h2 : E.y < E.p := V.y ▸ V.p ▸ h1
        exact (hb.lt _ (Side.ends_pts hb.q_end)).trans h2
      refine repeated_ok A G true false (.ev h .p) ?_ (Or.inr ⟨?_, rfl⟩) ?_
      · simp only [ite_true, V.q, V.p]
        exact hb.labR_eq
      · simp only [ite_true, V.q, V.p]
        exact (repeated_en B (V.q ▸ G.mem _) (V.p ▸ G.mem _) hqp hb.labR_eq).1
      · simp only [ite_true, V.q, Bool.false_eq_true, ite_false]
        have := hb.labR_p
        rw [← hb.labR_eq] at this
        simp only [mem_insert, mem_singleton] at this
        simpa [lb] using this
  · cases m
    · have hb : EventA cup Q E := V.base
      simp only [all_cons, all_nil, good_cons, good_nil, tr_inc B G, tr_out B G, tr_sg, or_false, and_true, V.x, V.q, V.y, V.p,
        rI, rX]
      exact ⟨(sg_iff hb.xq hb.qy).2 hb.cup_xqy, (sg_iff hb.qy hb.yp).2 hb.cup_qyp, hb.cap_xq, hb.cap_yp, hb.rank_xq, hb.rank_yp⟩
    · simp only [all_cons, all_nil, good_cons, good_nil, tr_pos, val, or_false, and_true]
      exact arc_of_sixIn hQ (V.mid (by simp))
    · simp only [all_cons, all_nil, good_cons, good_nil, tr_pos, val, or_false, and_true]
      exact arc_of_sixIn hQ (V.mid (by simp))

theorem pair_ok (G : Gen cup Q R pt) (V : EvG cup Q R pt h m E) : All (val cup Q R pt) (R.tab.pairF h m) := by
  unfold Tab.pairF
  rw [all_ite']
  intro hne
  rw [not_or, not_not] at hne
  obtain ⟨rfl, hl⟩ := hne
  have ha : AfterA cup Q E := V.after hl
  obtain ⟨j0, hj0⟩ := List.exists_mem_of_ne_nil _ hl
  have hG : E.G.Nonempty := by
    obtain ⟨D, hD, _⟩ := mem_pts.1 (V.later j0 hj0).pts
    exact ⟨D, hD⟩
  have hb : EventA cup Q E := V.base
  simp only [all_append, all_ite, all_flatMap, all_cons, all_nil, good_cons, good_nil, tr_not, tr_lt G, tr_tag, or_false, and_true, lb,
    V.x, V.p]
  refine ⟨not_and_or.1 (ha.not_both hG), fun j hj => ⟨⟨?_, ?_⟩, fun t _ => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩⟩
  · exact not_or_of_imp fun h1 => ha.lt_of_lab h1 _ (V.later j hj).pts
  · exact not_or_of_imp fun h1 => ha.lt_of_labR h1 _ (V.later j hj).pts
  · by_contra! h2
    exact ha.kills_lab h2.1 _ ((V.later j hj).st h1) (h2.2.2.trans h2.2.1.symm)
  · by_contra! h2
    exact ha.kills_labR h2.1 _ ((V.later j hj).en h1) (h2.2.2.trans h2.2.1.symm)

/-- **All clauses of one move.** -/
theorem move_ok (A : Ambient cup Q) (G : Gen cup Q R pt) (V : EvG cup Q R pt h m E) :
    All (val cup Q R pt) (R.tab.eventF h m ++ R.tab.fixedF h m ++ R.tab.pairF h m) := by
  rw [all_append, all_append]
  exact ⟨⟨event_ok G V, fixed_ok A G V⟩, pair_ok G V⟩

end Event

end Heptagon.Cover22
