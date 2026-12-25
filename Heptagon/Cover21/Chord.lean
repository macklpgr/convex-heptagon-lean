/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.BaseGroups

/-!
# The rows of chord.cpp and stage.cpp

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/chord.md, check/details/stage.md.

`place`: the points of a selection, of an earlier cup and the last end at their names. `Chosen`: what both kinds of rows have in common; `Chosen.common_ok`,
`Chosen.preds_ok`. `chord_sound`, `stage_sound`: a configuration satisfies every clause of the formula of its row.
`noChord_of_unsat`, `noStage_of_unsat`: no configuration exists if the formula is unsatisfiable. `chordRows_of_unsat`, `stageRows_of_unsat`: all rows of the
ledger.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-! ### Placing the names -/

/-- The paths `r`, the last end `p`, the earlier cup `A`. Names that do not occur are placed at `p`. -/
def place {K : ℕ} (r : Fin K → Fin 6 → P) (p : P) (A : Fin 6 → P) : Nm → P
  | .w j i => if h : j < K ∧ i < 6 then r ⟨j, h.1⟩ ⟨i, h.2⟩ else p
  | .p => p
  | .old _ i => if h : i < 6 then A ⟨i, h⟩ else p
  | .ex _ => p

theorem place_w {K : ℕ} (r : Fin K → Fin 6 → P) (p : P) (A : Fin 6 → P) {j i : ℕ} (hj : j < K) (hi : i < 6) :
    place r p A (.w j i) = r ⟨j, hj⟩ ⟨i, hi⟩ := dite_eq_left ⟨hj, hi⟩

theorem place_paths {K : ℕ} (r : Fin K → Fin 6 → P) (p : P) (A : Fin 6 → P) :
    (fun (j : Fin K) (i : Fin 6) => place r p A (.w j i)) = r := by
  funext j i
  exact place_w r p A j.2 i.2

theorem place_old {K : ℕ} (r : Fin K → Fin 6 → P) (p : P) (A : Fin 6 → P) (h : ℕ) :
    (fun i : Fin 6 => place r p A (.old h i)) = A := by
  funext i
  exact dite_eq_left i.2

theorem place_mem {S : Finset P} {K : ℕ} {r : Fin K → Fin 6 → P} {p : P} {A : Fin 6 → P} (h1 : ∀ j i, r j i ∈ S) (h2 : p ∈ S) (h3 : ∀ i, A i ∈ S)
    (n : Nm) : place r p A n ∈ S := by
  cases n with
  | w j i =>
    by_cases h : j < K ∧ i < 6
    · rw [place_w r p A h.1 h.2]
      exact h1 _ _
    · rw [show place r p A (.w j i) = p from dite_eq_right h]
      exact h2
  | p => exact h2
  | old h i =>
    by_cases hi : i < 6
    · rw [show place r p A (.old h i) = A ⟨i, hi⟩ from dite_eq_left hi]
      exact h3 _
    · rw [show place r p A (.old h i) = p from dite_eq_right hi]
      exact h2
  | ex n => exact h2

theorem mem_pathNames {K : ℕ} {wide : Bool} {i : Nm} (h : i ∈ Frame.pathNames K wide) : ∃ j < K, ∃ a < 6, i = .w j a := by
  simp only [Frame.pathNames, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨j, hj, a, ha, rfl⟩ := h
  refine ⟨j, hj, a, ?_, rfl⟩
  split_ifs at ha <;> simp at ha <;> omega

/-- The comparisons of `initial()` for the selected paths. -/
theorem forcePaths_ok {K : ℕ} {wide : Bool} {pt : Nm → P} (hm : ∀ j < K, ∀ a b, a < b → b < 6 → pt (.w j a) < pt (.w j b))
    (hs : ∀ j, j + 1 < K → pt (.w j 0) < pt (.w (j + 1) 0)) (hp : ∀ j < K, pt (.w j 5) ≤ pt .p) :
    ∀ e ∈ Frame.forcePaths K wide, pt e.1 < pt e.2 := by
  intro e he
  simp only [Frame.forcePaths, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he
  rcases he with ⟨j, hj, rfl⟩ | ⟨j, hj, he⟩
  · exact hs j (by omega)
  · cases wide
    · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hm j hj 0 5 (by norm_num) (by norm_num)
      · exact (hm j hj 0 5 (by norm_num) (by norm_num)).trans_le (hp j hj)
    · simp only [ite_true, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨i, hi, rfl⟩ | rfl
      · exact hm j hj i (i + 1) (by omega) (by omega)
      · exact (hm j hj 4 5 (by norm_num) (by norm_num)).trans_le (hp j hj)

/-! ### What the two kinds of rows have in common -/

variable (cup Q) in
/-- A selection at its names below the chord from its first start to its last end, with the counts `a`, `b` of labels. -/
structure Chosen (F : Frame) (pt : Nm → P) (Fam : Finset (Finset P)) (S : Finset P) (a b : ℕ) : Prop where
  pic : Pic cup Q F pt Fam
  below : Below cup Q F pt S
  root : F.root = fun d => if d then .p else .w 0 0
  types : F.types = [(2, 2), (3, 1), (3, 2), (3, 3)]
  quota : Quota cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) (pt .p) a b

namespace Chosen

variable {F : Frame} {pt : Nm → P} {Fam : Finset (Finset P)} {S : Finset P} {a b : ℕ} {Y : ℕ → ℕ → ℕ → ℕ → Prop} (C : Chosen cup Q F pt Fam S a b)

include C

theorem root0 : pt (F.root false) = pt (.w 0 0) := by rw [C.root]; rfl

theorem root1 : pt (F.root true) = pt .p := by rw [C.root]; rfl

theorem common_ok : All (val cup Q F pt Y)
    (F.tab.endC ++ F.tab.priceC false a ++ F.tab.priceC true b ++ F.tab.rootC false ++ F.tab.rootC true ++ F.tab.chordC ++ F.tab.mixC ++ F.tab.pathC) := by
  have G := C.pic
  have V := C.below
  have hd : F.types.Nodup := by
    rw [C.types]
    decide
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨⟨⟨end_ok G (fun j hj => ?_) ?_, price_ok G.gen false hd (fun j hj => ?_) C.quota.numS ?_⟩, price_ok G.gen true hd (fun j hj => ?_) C.quota.numE ?_⟩,
    V.root_ok G false⟩, V.root_ok G true⟩, V.chord_ok G⟩, V.mix_ok G⟩, path_ok G⟩
  · rw [← C.root1]
    exact V.span.le _ (V.mem j hj 5 (by norm_num))
  · obtain ⟨j, h⟩ := C.quota.last
    exact ⟨j, j.2, h⟩
  · rw [C.types]
    exact V.types G false hj
  · obtain ⟨j, h1, h2⟩ := C.quota.repS
    rw [C.root0]
    exact ⟨j, j.2, h1, h2⟩
  · rw [C.types]
    exact V.types G true hj
  · obtain ⟨j, h1, h2⟩ := C.quota.repE
    rw [C.root1]
    exact ⟨j, j.2, h1, h2⟩

/-- `predecessor` for the paths `1, …, n - 1`. -/
theorem preds_ok {n : ℕ} (hn : n + 1 = F.K) (h : ∀ j, KeepS cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) j →
      KeepE cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) (pt .p) j →
      SharedS cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) j ∧ SharedE cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) j) :
    All (val cup Q F pt Y) ((List.range n).flatMap fun i => F.tab.predC (i + 1)) := by
  rw [all_flatMap]
  intro i hi
  have hi := List.mem_range.1 hi
  refine pred_ok C.pic.gen fun h1 h2 d => ?_
  have hS := h2 false
  have hE := h2 true
  rw [C.root0] at hS
  rw [C.root1] at hE
  obtain ⟨j, hj, hne, h3, h4⟩ := hS
  obtain ⟨l, hl, hne', h5, h6⟩ := hE
  have key := h ⟨i + 1, by omega⟩ ⟨(C.pic.start_lt (by omega) (by omega) (Nat.succ_pos i)).ne', ⟨j, hj⟩, fun e => hne (Fin.mk.inj_iff.1 e), h4, h3⟩
    ⟨h1, ⟨l, hl⟩, fun e => hne' (Fin.mk.inj_iff.1 e), h6, h5⟩
  cases d
  · obtain ⟨m, hm, h7⟩ := key.1
    exact ⟨m, m.2, fun e => hm (Fin.ext e), h7⟩
  · obtain ⟨m, hm, h7⟩ := key.2
    exact ⟨m, m.2, fun e => hm (Fin.ext e), h7⟩

end Chosen

/-- The selection of a `Quota` with its first start `x` and its last end `p` below a chord gives `Span`. -/
theorem span_of_quota {K : ℕ} {r : Fin K → Fin 6 → P} {S : Finset P} {x p : P} {a b : ℕ} (hS : S ⊆ Q)
    (hr : ∀ j, Six cup Q (r j)) (h4 : FourPointRule cup) (hm : ∀ j i, r j i ∈ S) (ge : ∀ d ∈ S, x ≤ d) (le : ∀ d ∈ S, d ≤ p)
    (hc : ∀ d ∈ S, x < d → d < p → cup x d p) (q : Quota cup Q r x p a b) : Span cup Q S x p := by
  have m : ∀ j, r j 0 < r j 5 := fun j => (hr j).mono (by decide)
  obtain ⟨j, hj⟩ := q.start
  obtain ⟨l, hl⟩ := q.last
  refine ⟨hS, hj ▸ hm j 0, hl ▸ hm l 5, ge, le, hc, hj ▸ (hr j).isSt h4, hl ▸ (hr l).isEn h4, ?_, ?_⟩
  · obtain ⟨i, h1, h2⟩ := q.repS
    exact ⟨r i 0, hm i 0, (hr i).isSt h4, lt_of_le_of_ne (ge _ (hm i 0)) h1.symm, (m i).trans_le (le _ (hm i 5)), h2⟩
  · obtain ⟨i, h1, h2⟩ := q.repE
    exact ⟨r i 5, hm i 5, (hr i).isEn h4, (ge _ (hm i 0)).trans_lt (m i), lt_of_le_of_ne (le _ (hm i 5)) h1, h2⟩

/-- The first start of a selection is the first point of `S`. -/
theorem first_eq {Fam : Finset (Finset P)} {K : ℕ} {r : Fin K → Fin 6 → P} {S : Finset P} {x p : P} {a b : ℕ} (hs : Sel cup Q Fam r) (hm : ∀ j i, r j i ∈ S)
    (ge : ∀ d ∈ S, x ≤ d) (q : Quota cup Q r x p a b) (h0 : 0 < K) : r ⟨0, h0⟩ 0 = x := by
  obtain ⟨j, hj⟩ := q.start
  refine le_antisymm ?_ (ge _ (hm _ _))
  rw [← hj]
  rcases Nat.eq_zero_or_pos j.1 with h | h
  · rw [show (⟨0, h0⟩ : Fin K) = j from Fin.ext h.symm]
  · exact (hs.start_lt _ _ (Fin.lt_def.2 h)).le

/-! ### chord.cpp -/

/-- "Use the collection above": a configuration satisfies all clauses. -/
theorem chord_sound (A : Ambient cup Q) (k : ChordKey) (C : ConfChord cup Q k.a k.b) :
    ∃ v, All v (chordFormula k) := by
  have B := A.ban
  have hQ : pts C.F ⊆ Q := Side.pts_sub C.chord.six
  have hm : ∀ j i, C.r j i ∈ pts C.F := fun j i => (C.sel.six j).live i
  have hp : C.p ∈ pts C.F := Side.ends_pts C.chord.last
  have h6 : ∀ j, Six cup Q (C.r j) := fun j => (C.sel.six j).six hQ
  have h0 := first_eq C.sel hm C.chord.first_le C.quota (by omega)
  let pt := place C.r C.p fun _ => C.p
  have hw : ∀ {j i : ℕ} (hj : j < k.a + k.b + 2) (hi : i < 6), pt (.w j i) = C.r ⟨j, hj⟩ ⟨i, hi⟩ := place_w _ _ _
  have hpt : (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) = C.r := place_paths _ _ _
  have hx : pt (.w 0 0) = C.x := (hw (by omega) (by omega)).trans h0
  have hN : ∀ i ∈ (chordFrame k).names, (∃ j < k.a + k.b + 2, ∃ a < 6, i = .w j a) ∨ i = .p := fun i hi => by
    rcases List.mem_append.1 hi with h | h
    · exact Or.inl (mem_pathNames h)
    · exact Or.inr (List.mem_singleton.1 h)
  have G : Gen cup Q (chordFrame k) pt := by
    refine ⟨fun i => hQ (place_mem hm hp (fun _ => hp) i), ?_, fun i hi h => ?_, fun i hi h => ?_⟩
    · refine forcePaths_ok (fun j hj a b hab hb => ?_) (fun j hj => ?_) fun j hj => ?_
      · rw [hw hj (hab.trans hb), hw hj hb]
        exact (h6 _).mono hab
      · rw [hw (by omega) (by norm_num), hw hj (by norm_num)]
        exact C.sel.start_lt _ _ (Fin.lt_def.2 (Nat.lt_succ_self j))
      · rw [hw hj (by norm_num)]
        exact C.chord.le_last _ (hm _ _)
    · rcases hN i hi with ⟨j, hj, a, ha, rfl⟩ | rfl
      · have e : a = 0 := by
          by_contra hne
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          exact absurd h (by simp [chordFrame])
        subst e
        rw [hw hj ha]
        exact stuck_st B C.chord.six C.chord.stuck (C.sel.six ⟨j, hj⟩).start
      · exact absurd h (by simp [chordFrame])
    · rcases hN i hi with ⟨j, hj, a, ha, rfl⟩ | rfl
      · have e : a = 5 := by
          by_contra hne
          have : (chordFrame k).en (.w j a) = false := by
            interval_cases a <;> first | rfl | exact absurd rfl hne
          rw [this] at h
          exact absurd h (by simp)
        subst e
        rw [hw hj ha]
        exact stuck_en B C.chord.six C.chord.stuck (C.sel.six ⟨j, hj⟩).last
      · exact stuck_en B C.chord.six C.chord.stuck C.chord.last
  have D : Chosen cup Q (chordFrame k) pt C.F (pts C.F) k.a k.b := by
    refine ⟨⟨A, G, hQ, ?_⟩, ⟨?_, fun j hj i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩, rfl, rfl, ?_⟩
    · exact hpt.symm ▸ C.sel
    · change Span cup Q (pts C.F) (pt (.w 0 0)) C.p
      rw [hx]
      exact span_of_quota hQ h6 A.rule hm C.chord.first_le C.chord.le_last C.chord.chord C.quota
    · exact place_mem hm hp (fun _ => hp) _
    · rw [hw hj (by norm_num)]
      exact (stuck_st B C.chord.six C.chord.stuck (C.sel.six ⟨j, hj⟩).start).2
    · rw [hw hj (by norm_num)]
      exact (stuck_en B C.chord.six C.chord.stuck (C.sel.six ⟨j, hj⟩).last).2
    · change Quota cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) C.p k.a k.b
      rw [hpt, hx]
      exact C.quota
  refine ⟨val cup Q (chordFrame k) pt fun _ _ _ _ => True, ?_⟩
  have h1 := D.common_ok (Y := fun _ _ _ _ => True)
  simp only [all_append] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := h1
  unfold chordFormula chordOwn
  simp only [all_append, all_ite]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, fun hab => ?_⟩, c6⟩, c7⟩, c8⟩, fun _ => ⟨⟨?_, D.below.ledge_ok D.pic⟩, ?_⟩⟩, general_ok A G⟩
  · refine tie_ok ?_ (by change ∀ t ∈ [(2, 2), (3, 1), (3, 2), (3, 3)], _; decide)
    rw [D.root0, hx]
    exact C.tie hab
  · have hs : ∀ i ∈ (chordFrame k).paths, i ∈ (chordFrame k).names := fun i hi => List.mem_append_left _ hi
    refine D.below.extra_ok D.pic (fun i hi h => (G.st i (hs i hi) h).1) (fun i hi h => (G.en i (hs i hi) h).1) fun i hi hne => ?_
    rw [D.root0]
    obtain ⟨j, hj, a, ha, rfl⟩ := mem_pathNames hi
    rcases Nat.eq_zero_or_pos a with rfl | h
    · refine D.pic.start_lt (by change 0 < k.a + k.b + 2; omega) hj (Nat.pos_of_ne_zero fun e => ?_)
      subst e
      exact hne rfl
    · rw [← D.root0]
      exact D.below.x_lt D.pic hj h ha
  · refine D.preds_ok rfl ?_
    change ∀ j, KeepS cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) j →
      KeepE cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) C.p j →
      SharedS cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) j ∧
        SharedE cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) j
    rw [hpt, hx]
    exact C.pred

/-! ### stage.cpp -/

/-- the cup that was charged earlier gets six names of its own -/
theorem stage_sound (A : Ambient cup Q) {a b : ℕ} {big : Bool} (hbig : big = true → 6 ≤ a + b) (C : ConfStage cup Q a b) :
    ∃ v, All v (stageFormula a b big) := by
  have B := A.ban
  have hQ : pts C.F ⊆ Q := Side.pts_sub C.iso.six
  let S := (pts C.F).filter fun d => C.H < d
  have hS : ∀ {d}, d ∈ S ↔ d ∈ pts C.F ∧ C.H < d := mem_filter
  have hm : ∀ j i, C.r j i ∈ S := fun j i => hS.2 ⟨(C.sel.six j).live i, C.strict j i⟩
  have hp : C.p ∈ S := by
    obtain ⟨j, h⟩ := C.quota.last
    exact h ▸ hm j 5
  have hA : ∀ i, C.A i ∈ pts C.F := fun i => C.iso.cupA.live i
  have h6 : ∀ j, Six cup Q (C.r j) := fun j => (C.sel.six j).six hQ
  have hA6 : Six cup Q C.A := C.iso.cupA.six hQ
  have ge : ∀ d ∈ S, C.y ≤ d := fun d hd => C.first_le d (hS.1 hd).1 (hS.1 hd).2
  have h0 := first_eq C.sel hm ge C.quota (by omega)
  let pt := place C.r C.p C.A
  have hw : ∀ {j i : ℕ} (hj : j < a + b + 1) (hi : i < 6), pt (.w j i) = C.r ⟨j, hj⟩ ⟨i, hi⟩ := place_w _ _ _
  have ho : ∀ {i : ℕ} (hi : i < 6), pt (.old 0 i) = C.A ⟨i, hi⟩ := fun hi => dite_eq_left hi
  have hpt : (fun (j : Fin (a + b + 1)) (i : Fin 6) => pt (.w j i)) = C.r := place_paths _ _ _
  have hx : pt (.w 0 0) = C.y := (hw (by omega) (by omega)).trans h0
  have hN' : ∀ i ∈ Frame.pathNames (a + b + 1) true ++ [Nm.p], (∃ j < a + b + 1, ∃ c < 6, i = .w j c) ∨ i = .p := fun i hi => by
    rcases List.mem_append.1 hi with h | h
    · exact Or.inl (mem_pathNames h)
    · exact Or.inr (List.mem_singleton.1 h)
  have hN : ∀ i ∈ (stageFrame a b).names, ((∃ j < a + b + 1, ∃ c < 6, i = .w j c) ∨ i = .p) ∨ ∃ c < 6, i = .old 0 c := fun i hi => by
    rcases List.mem_append.1 hi with h | h
    · exact Or.inl (hN' i h)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact Or.inr ⟨c, List.mem_range.1 hc, rfl⟩
  -- all later names are live and after `H`
  have hl : ∀ i ∈ Frame.pathNames (a + b + 1) true ++ [Nm.p], pt i ∈ S := fun i hi => by
    rcases hN' i hi with ⟨j, hj, c, hc, rfl⟩ | rfl
    · rw [hw hj hc]
      exact hm _ _
    · exact hp
  have h5 : pt (.old 0 5) = C.H := (ho (by norm_num)).trans C.iso.endA
  have G : Gen cup Q (stageFrame a b) pt := by
    refine ⟨fun i => hQ (place_mem (fun j i => (hS.1 (hm j i)).1) (hS.1 hp).1 hA i), fun e he => ?_, fun i hi h => ?_, fun i hi h => ?_⟩
    · rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · refine forcePaths_ok (fun j hj a b hab hb => ?_) (fun j hj => ?_) (fun j hj => ?_) e he
          · rw [hw hj (hab.trans hb), hw hj hb]
            exact (h6 _).mono hab
          · rw [hw (by omega) (by norm_num), hw hj (by norm_num)]
            exact C.sel.start_lt _ _ (Fin.lt_def.2 (Nat.lt_succ_self j))
          · rw [hw hj (by norm_num)]
            exact C.le_last _ (hS.1 (hm _ _)).1
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
          have hi := List.mem_range.1 hi
          change pt (.old 0 i) < pt (.old 0 (i + 1))
          rw [ho (by omega), ho (by omega)]
          exact hA6.mono (Fin.lt_def.2 (Nat.lt_succ_self i))
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        change pt (.old 0 5) < pt i
        rw [h5]
        exact (hS.1 (hl i hi)).2
    · rcases hN i hi with (⟨j, hj, c, hc, rfl⟩ | rfl) | ⟨c, hc, rfl⟩
      · have e : c = 0 := by
          by_contra hne
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          exact absurd h (by simp [stageFrame])
        subst e
        rw [hw hj hc]
        exact stuck_st B C.iso.six C.iso.stuck (C.sel.six ⟨j, hj⟩).start
      · exact absurd h (by simp [stageFrame])
      · have e : c = 0 := by
          by_contra hne
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          exact absurd h (by simp [stageFrame])
        subst e
        rw [ho hc]
        exact stuck_st B C.iso.six C.iso.stuck C.iso.cupA.start
    · rcases hN i hi with (⟨j, hj, c, hc, rfl⟩ | rfl) | ⟨c, hc, rfl⟩
      · have e : c = 5 := by
          by_contra hne
          have : (stageFrame a b).en (.w j c) = false := by
            interval_cases c <;> first | rfl | exact absurd rfl hne
          rw [this] at h
          exact absurd h (by simp)
        subst e
        rw [hw hj hc]
        exact stuck_en B C.iso.six C.iso.stuck (C.sel.six ⟨j, hj⟩).last
      · obtain ⟨j, h⟩ := C.quota.last
        change IsEn cup Q C.p ∧ 1 ≤ (labR cup Q C.p).2
        rw [← h]
        exact stuck_en B C.iso.six C.iso.stuck (C.sel.six j).last
      · have e : c = 5 := by
          by_contra hne
          have : (stageFrame a b).en (.old 0 c) = false := by
            interval_cases c <;> first | rfl | exact absurd rfl hne
          rw [this] at h
          exact absurd h (by simp)
        subst e
        rw [ho hc]
        exact stuck_en B C.iso.six C.iso.stuck C.iso.cupA.last
  have D : Chosen cup Q (stageFrame a b) pt C.F S a b := by
    refine ⟨⟨A, G, hQ, ?_⟩, ⟨?_, fun j hj i hi => ?_, fun j hj => ?_, fun j hj => ?_⟩, rfl, rfl, ?_⟩
    · exact hpt.symm ▸ C.sel
    · change Span cup Q S (pt (.w 0 0)) C.p
      rw [hx]
      exact span_of_quota ((filter_subset _ _).trans hQ) h6 A.rule hm ge (fun d hd => C.le_last d (hS.1 hd).1)
        (fun d hd => C.chord d (hS.1 hd).1) C.quota
    · rw [hw hj hi]
      exact hm _ _
    · rw [hw hj (by norm_num)]
      exact (stuck_st B C.iso.six C.iso.stuck (C.sel.six ⟨j, hj⟩).start).2
    · rw [hw hj (by norm_num)]
      exact (stuck_en B C.iso.six C.iso.stuck (C.sel.six ⟨j, hj⟩).last).2
    · change Quota cup Q (fun (j : Fin (a + b + 1)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) C.p a b
      rw [hpt, hx]
      exact C.quota
  refine ⟨val cup Q (stageFrame a b) pt fun _ _ _ _ => True, ?_⟩
  have h1 := D.common_ok (Y := fun _ _ _ _ => True)
  simp only [all_append] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := h1
  unfold stageFormula stageOwn
  simp only [all_append, all_ite]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, fun hb => ?_⟩, prev_ok ?_ (fun t ht => ?_) fun j hj t ht => ?_⟩, general_ok A G⟩
  · refine D.preds_ok rfl ?_
    change ∀ j, KeepS cup Q (fun (j : Fin (a + b + 1)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) j →
      KeepE cup Q (fun (j : Fin (a + b + 1)) (i : Fin 6) => pt (.w j i)) C.p j →
      SharedS cup Q (fun (j : Fin (a + b + 1)) (i : Fin 6) => pt (.w j i)) j ∧
        SharedE cup Q (fun (j : Fin (a + b + 1)) (i : Fin 6) => pt (.w j i)) j
    rw [hpt, hx]
    exact C.pred (hbig hb)
  · rw [place_old]
    exact hA6
  · rw [h5]
    exact (hS.1 (hl t ht)).2
  · rw [h5, ho (by omega)]
    refine C.iso.corner _ (hA _) _ (hS.1 (hl t ht)).1 ?_ (hS.1 (hl t ht)).2
    rw [← C.iso.endA]
    exact hA6.mono (Fin.lt_def.2 hj)

end Heptagon.Cover21.Base

namespace Heptagon.Cover21

open Base

/-- **The rows of chord.cpp.** -/
theorem noChord_of_unsat {k : ChordKey} (h : Cnf.Unsat (chordFormula k)) : NoChord k.a k.b := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := chord_sound A k C
  exact not_unsat hv h

/-- **The rows of stage.cpp.** `big` is mode 257. -/
theorem noStage_of_unsat {a b : ℕ} {big : Bool} (hb : big = true → 6 ≤ a + b) (h : Cnf.Unsat (stageFormula a b big)) : NoStage a b := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := stage_sound A hb C
  exact not_unsat hv h

/-- The keys are those of the table in Interface.lean. -/
theorem chordKeys_eq : chordKeys.map (fun K => (K.1, K.2.a, K.2.b)) = chordRows := rfl

theorem stageKeys_eq : stageKeys.map (fun K => (K.1, K.2.1, K.2.2.1)) = stageRows := rfl

theorem chordRows_of_unsat (h : ∀ K ∈ chordKeys, Cnf.Unsat (chordFormula K.2)) : ∀ R ∈ chordRows, NoChord R.2.1 R.2.2 := by
  intro R hR
  rw [← chordKeys_eq] at hR
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hR
  exact noChord_of_unsat (h K hK)

theorem stageRows_of_unsat (h : ∀ K ∈ stageKeys, Cnf.Unsat (stageFormula K.2.1 K.2.2.1 K.2.2.2)) : ∀ R ∈ stageRows, NoStage R.2.1 R.2.2 := by
  intro R hR
  rw [← stageKeys_eq] at hR
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hR
  have hb : ∀ K ∈ stageKeys, K.2.2.2 = true → 6 ≤ K.2.1 + K.2.2.1 := by decide +kernel
  exact noStage_of_unsat (hb K hK) (h K hK)

end Heptagon.Cover21
