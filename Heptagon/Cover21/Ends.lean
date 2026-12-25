/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.EndsGroups
public import Heptagon.Cover21.Iso

/-!
# The rows of ends21.cpp

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/ends.md.

`gen_place`, `base_ok`: for a selection of `K` paths and the last end `p` without further names (also sand.cpp). `ends_sound`: a configuration `ConfTwo`
satisfies every clause of the formula of its row. `noTwo_of_unsat`, `endsRows_of_unsat`: the field `ends` of `Rows` from the unsatisfiability of the formulas.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-! ### A selection at its names -/

/-- What the general clauses need, for the names of `K` paths and `p`. -/
theorem gen_place (A : Ambient cup Q) {Fam : Finset (Finset P)} (h6 : SixCups cup Q Fam) (hs : Stuck cup Q Fam) {K : ℕ} {r : Fin K → Fin 6 → P}
    (sel : Sel cup Q Fam r) {p : P} (hp : p ∈ ends Fam) (hle : ∀ j, r j 5 ≤ p) {Fr : Frame} (hN : Fr.names = Frame.pathNames K true ++ [.p])
    (hst : ∀ j i, Fr.st (.w j i) = true → i = 0) (hst' : Fr.st .p = false) (hen : ∀ j i, Fr.en (.w j i) = true → i = 5)
    {E : List (Nm × Nm)} (hF : Fr.forced = Frame.forcePaths K true ++ E) (hE : ∀ e ∈ E, place r p (fun _ => p) e.1 < place r p (fun _ => p) e.2) :
    Gen cup Q Fr (place r p fun _ => p) := by
  have B := A.ban
  have hQ : pts Fam ⊆ Q := Side.pts_sub h6
  have hm : ∀ j i, r j i ∈ pts Fam := fun j i => (sel.six j).live i
  have hpp : p ∈ pts Fam := Side.ends_pts hp
  have hw : ∀ {j i : ℕ} (hj : j < K) (hi : i < 6), place r p (fun _ => p) (.w j i) = r ⟨j, hj⟩ ⟨i, hi⟩ := place_w _ _ _
  have hN' : ∀ i ∈ Fr.names, (∃ j < K, ∃ a < 6, i = .w j a) ∨ i = .p := fun i hi => by
    rw [hN] at hi
    rcases List.mem_append.1 hi with h | h
    · exact Or.inl (mem_pathNames h)
    · exact Or.inr (List.mem_singleton.1 h)
  refine ⟨fun i => hQ (place_mem hm hpp (fun _ => hpp) i), ?_, fun i hi h => ?_, fun i hi h => ?_⟩
  · rw [hF]
    intro e he
    rcases List.mem_append.1 he with he | he
    · refine forcePaths_ok (fun j hj a b hab hb => ?_) (fun j hj => ?_) (fun j hj => ?_) e he
      · rw [hw hj (hab.trans hb), hw hj hb]
        exact (sel.six _).mono hab
      · rw [hw (by omega) (by norm_num), hw hj (by norm_num)]
        exact sel.start_lt _ _ (Fin.lt_def.2 (Nat.lt_succ_self j))
      · rw [hw hj (by norm_num)]
        exact hle _
    · exact hE e he
  · rcases hN' i hi with ⟨j, hj, a, ha, rfl⟩ | rfl
    · obtain rfl := hst j a h
      rw [hw hj ha]
      exact stuck_st B h6 hs (sel.six ⟨j, hj⟩).start
    · rw [hst'] at h
      exact absurd h (by simp)
  · rcases hN' i hi with ⟨j, hj, a, ha, rfl⟩ | rfl
    · obtain rfl := hen j a h
      rw [hw hj ha]
      exact stuck_en B h6 hs (sel.six ⟨j, hj⟩).last
    · exact stuck_en B h6 hs hp

/-- `prices` without the restrictions of the label 11, and `paircuts`. -/
theorem base_ok {F : Frame} {pt : Nm → P} {Fam : Finset (Finset P)} {Y : ℕ → ℕ → ℕ → ℕ → Prop} {a b : ℕ} (G : Pic cup Q F pt Fam)
    (h6 : SixCups cup Q Fam) (hs : Stuck cup Q Fam) (hroot : F.root = fun d => if d then .p else .w 0 0) (ht : F.types = six)
    (hle : ∀ j < F.K, pt (.w j 5) ≤ pt .p) (q : Quota cup Q (fun (j : Fin F.K) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) (pt .p) a b) :
    All (val cup Q F pt Y) (F.tab.endC ++ F.tab.priceC false a ++ F.tab.priceC true b ++ F.tab.lowC ++ F.tab.pathC) := by
  have B := G.ban
  have r0 : pt (F.root false) = pt (.w 0 0) := by rw [hroot]; rfl
  have r1 : pt (F.root true) = pt .p := by rw [hroot]; rfl
  have hd : F.types.Nodup := by
    rw [ht]
    decide
  have p1 : ∀ j < F.K, lab cup Q (pt (.w j 0)) ∈ six := fun j hj =>
    lab_mem_six B (G.isSt hj) (stuck_st B h6 hs (G.sel.six ⟨j, hj⟩).start).2
  have p2 : ∀ j < F.K, labR cup Q (pt (.w j 5)) ∈ six := fun j hj =>
    labR_mem_six B (G.isEn hj) (stuck_en B h6 hs (G.sel.six ⟨j, hj⟩).last).2
  simp only [all_append]
  refine ⟨⟨⟨⟨end_ok G hle ?_, price_ok G.gen false hd (fun j hj => ?_) q.numS ?_⟩, price_ok G.gen true hd (fun j hj => ?_) q.numE ?_⟩,
    low_ok B G.gen fun i hi => G.isSt hi⟩, path_ok G⟩
  · obtain ⟨j, h⟩ := q.last
    exact ⟨j, j.2, h⟩
  · rw [ht]
    exact p1 j hj
  · obtain ⟨j, h1, h2⟩ := q.repS
    rw [r0]
    exact ⟨j, j.2, h1, h2⟩
  · rw [ht]
    exact p2 j hj
  · obtain ⟨j, h1, h2⟩ := q.repE
    rw [r1]
    exact ⟨j, j.2, h1, h2⟩

omit [∀ a b c, Decidable (cup a b c)] in
theorem rev_fun (f : ℕ → P) : (fun i : Fin 6 => f ((i.rev : Fin 6) : ℕ)) = fun i : Fin 6 => f (5 - (i : ℕ)) := by
  funext i
  rw [Fin.val_rev, show 6 - ((i : ℕ) + 1) = 5 - (i : ℕ) by omega]

/-- A path read from right to left. -/
theorem six_rev {f : ℕ → P} (h : Six cup Q fun i : Fin 6 => f i) : Six (P := Pᵒᵈ) (rev cup) Q fun i : Fin 6 => f (5 - i) := by
  have h1 : Six (P := Pᵒᵈ) (rev cup) Q fun i : Fin 6 => f ((i.rev : Fin 6) : ℕ) := h.dual
  rw [rev_fun] at h1
  exact h1

/-! ### The second isolated cup -/

theorem _root_.Heptagon.Cover21.ConfTwo.iso' {a b : ℕ} (C : ConfTwo cup Q a b) : Iso0 (P := Pᵒᵈ) (rev cup) Q C.F C.Y fun i => C.C i.rev where
  six := SixCups.dual C.iso.six
  cupA := C.cupC.dual
  endA := C.startC
  corner := fun d hd e he h1 h2 => C.cornerY e he d hd h2 h1
  rest := fun D hD => (C.restC D hD).imp (fun h d hd => by
    obtain ⟨i, hi⟩ := h d hd
    exact ⟨i.rev, by rw [Fin.rev_rev]; exact hi⟩) id

/-! ### Soundness -/

/-- "The numerical assertion itself needs no hypothesis about the transversal number": a configuration satisfies all clauses. -/
theorem ends_sound (A : Ambient cup Q) (k : EndsKey) (hk : 5 < k.a + k.b) (C : ConfTwo cup Q k.a k.b) : ∃ v, All v (endsFormula k) := by
  have B := A.ban
  have h6 := C.iso.six
  have hs := C.iso.stuck
  have hQ : pts C.F ⊆ Q := Side.pts_sub h6
  have I := C.iso.iso0
  have I' := C.iso'
  have e0 : C.r ⟨0, by omega⟩ = C.A := C.fst _ rfl
  have e1 : C.r ⟨k.a + k.b + 1, by omega⟩ = C.C := C.lst _ rfl
  have hC5 : C.C 5 ∈ ends C.F := C.cupC.last
  have hafter : ∀ j : Fin (k.a + k.b + 2), 0 < j.val → ∀ i, C.H < C.r j i := fun j hj => by
    refine (I.cases B (C.sel.six j)).resolve_left fun h => ?_
    exact C.sel.ang.start_ne j ⟨0, by omega⟩ (fun e => by rw [e] at hj; exact absurd hj (lt_irrefl _)) (by rw [h, e0])
  have hbefore : ∀ j : Fin (k.a + k.b + 2), j.val < k.a + k.b + 1 → ∀ i, C.r j i < C.Y := fun j hj => by
    have h := (I'.cases (P := Pᵒᵈ) B.dual (C.sel.six j).dual).resolve_left fun h => by
      have h1 : C.r j 5 = C.C 5 := congrFun h 0
      exact C.sel.ang.end_ne j ⟨k.a + k.b + 1, by omega⟩ (fun e => by rw [e] at hj; exact absurd hj (lt_irrefl _)) (by rw [h1, e1])
    intro i
    have := h i.rev
    rw [Fin.rev_rev] at this
    exact this
  have hY5 : C.Y < C.C 5 := C.startC ▸ C.cupC.mono (by decide)
  have hle : ∀ j, C.r j 5 ≤ C.C 5 := fun j => by
    rcases Nat.lt_or_ge j.val (k.a + k.b + 1) with h | h
    · exact ((hbefore j h 5).trans hY5).le
    · rw [show j = ⟨k.a + k.b + 1, by omega⟩ from Fin.ext (by have := j.2; simp only; omega), e1]
  let pt := place C.r (C.C 5) fun _ => C.C 5
  have hw : ∀ {j i : ℕ} (hj : j < k.a + k.b + 2) (hi : i < 6), pt (.w j i) = C.r ⟨j, hj⟩ ⟨i, hi⟩ := place_w _ _ _
  have hpt : (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) = C.r := place_paths _ _ _
  have w0 : ∀ {i : ℕ} (hi : i < 6), pt (.w 0 i) = C.A ⟨i, hi⟩ := fun hi => (hw (by omega) hi).trans (congrFun e0 _)
  have w1 : ∀ {i : ℕ} (hi : i < 6), pt (.w (k.a + k.b + 1) i) = C.C ⟨i, hi⟩ := fun hi => (hw (by omega) hi).trans (congrFun e1 _)
  have wH : pt (.w 0 5) = C.H := (w0 (by norm_num)).trans C.iso.endA
  have wY : pt (.w (k.a + k.b + 1) 0) = C.Y := (w1 (by norm_num)).trans C.startC
  have wp : pt (.w (k.a + k.b + 1) 5) = pt .p := w1 (by norm_num)
  have aft : ∀ i, 0 < i → i < k.a + k.b + 2 → ∀ h < 6, C.H < pt (.w i h) := fun i h0 hi h hh => by
    rw [hw hi hh]
    exact hafter ⟨i, hi⟩ h0 _
  have bef : ∀ i < k.a + k.b + 1, ∀ h < 6, pt (.w i h) < C.Y := fun i hi h hh => by
    rw [hw (by omega) hh]
    exact hbefore ⟨i, by omega⟩ hi _
  have G : Gen cup Q (endsFrame k) pt := by
    refine gen_place A h6 hs C.sel hC5 hle (Fr := endsFrame k) rfl (fun j i h => ?_) rfl (fun j i h => ?_) (by exact List.append_assoc _ _ _) fun e he => ?_
    · by_contra hne
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact absurd h (by simp [endsFrame])
    · by_contra hne
      have : (endsFrame k).en (.w j i) = false := by
        rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | exact absurd rfl hne
      rw [this] at h
      exact absurd h (by simp)
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have hi := List.mem_range.1 hi
        change pt (.w 0 5) < pt (.w (i + 1) 0)
        rw [wH]
        exact aft _ (by omega) (by omega) _ (by norm_num)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have hi := List.mem_range.1 hi
        change pt (.w (i + 1) 5) < pt (.w (k.a + k.b + 1) 0)
        rw [wY]
        exact bef _ (by omega) _ (by norm_num)
  have D : Pic cup Q (endsFrame k) pt C.F := ⟨A, G, hQ, hpt.symm ▸ C.sel⟩
  have live : ∀ i < k.a + k.b + 2, ∀ h < 6, pt (.w i h) ∈ pts C.F := fun i hi h hh => by
    rw [hw hi hh]
    exact (C.sel.six _).live _
  have q : Quota cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) (pt .p) k.a k.b := by
    rw [hpt, w0 (by norm_num)]
    exact C.quota
  -- both isolated cups
  have E : Ends cup Q (endsFrame k).K (fun i h => pt (.w i h)) ((pts C.F).filter fun d => C.H < d ∧ d < C.Y) := by
    have hX : ∀ {d}, d ∈ (pts C.F).filter (fun d => C.H < d ∧ d < C.Y) ↔ d ∈ pts C.F ∧ C.H < d ∧ d < C.Y := mem_filter
    have s6 : ∀ i < k.a + k.b + 2, Six cup Q fun j : Fin 6 => pt (.w i j) := fun i hi => D.six hi
    refine ⟨⟨s6, fun i h0 hi => ?_⟩, ⟨fun i hi => ?_, fun i h0 hi => ?_⟩, Nat.succ_pos _, fun i h0 hi h hh => ?_,
      ⟨s6 0 (by omega), fun v hv => hQ (hX.1 hv).1, fun v hv => ?_, fun v hv i hi => ?_⟩,
      ⟨?_, fun v hv => hQ (hX.1 hv).1, fun v hv => ?_, fun v hv i hi => ?_⟩, fun v hv => ?_⟩
    · rw [wH]
      exact aft i h0 hi _ (by norm_num)
    · exact six_rev (f := fun h => pt (.w (k.a + k.b + 1 - i) h)) (s6 _ (by omega))
    · change pt (.w (k.a + k.b + 1 - i) 5) < pt (.w (k.a + k.b + 1) 0)
      rw [wY]
      exact bef _ (by omega) _ (by norm_num)
    · have hi : i + 1 < k.a + k.b + 2 := hi
      exact hX.2 ⟨live i (by omega) h hh, aft i h0 (by omega) h hh, bef i (by omega) h hh⟩
    · change pt (.w 0 5) < v
      rw [wH]
      exact (hX.1 hv).2.1
    · change ¬ cup (pt (.w 0 i)) (pt (.w 0 5)) v
      have h1 : pt (.w 0 i) < pt (.w 0 5) := D.lt (by change 0 < k.a + k.b + 2; omega) hi (by norm_num)
      rw [wH] at h1 ⊢
      exact C.iso.corner _ (live 0 (by omega) i i.2) _ (hX.1 hv).1 h1 (hX.1 hv).2.1
    · exact six_rev (f := fun h => pt (.w (k.a + k.b + 1) h)) (s6 _ (by omega))
    · exact lt_of_lt_of_eq (α := P) (hX.1 hv).2.2 wY.symm
    · change ¬ cup v (pt (.w (k.a + k.b + 1) 0)) (pt (.w (k.a + k.b + 1) (5 - i)))
      have hi : (i : ℕ) < 5 := hi
      have h1 : pt (.w (k.a + k.b + 1) 0) < pt (.w (k.a + k.b + 1) (5 - i)) :=
        D.lt (by change k.a + k.b + 1 < k.a + k.b + 2; omega) (by omega) (by omega)
      rw [wY] at h1 ⊢
      exact C.cornerY _ (hX.1 hv).1 _ (live _ (by omega) _ (by omega)) (hX.1 hv).2.2 h1
    · change cup (pt (.w 0 5)) v (pt (.w (k.a + k.b + 1) 0))
      rw [wH, wY]
      exact C.chord v (hX.1 hv).1 (hX.1 hv).2.1 (hX.1 hv).2.2
  have b1 := base_ok (Y := fun _ _ _ _ => True) D h6 hs rfl rfl (fun j hj => by
    change pt (.w j 5) ≤ C.C 5
    rw [hw hj (by norm_num)]
    exact hle _) q
  simp only [all_append] at b1
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := b1
  -- the label 11
  have nS : ∀ i, 0 < i → i < k.a + k.b + 2 → lab cup Q (pt (.w i 0)) ≠ (1, 1) := fun i h0 hi h => by
    have := not_11' B I.isEn (G.mem (.w i 0)) (aft i h0 hi 0 (by norm_num))
    rw [h] at this
    norm_num at this
  have nE : ∀ i < k.a + k.b + 1, labR cup Q (pt (.w i 5)) ≠ (1, 1) := fun i hi h => by
    have := not_11 B (e := pt (.w i 5)) (C.startC ▸ C.cupC.isSt hQ) (G.mem _) (bef i hi 5 (by norm_num))
    rw [h] at this
    norm_num at this
  refine ⟨val cup Q (endsFrame k) pt fun _ _ _ _ => True, ?_⟩
  unfold endsFormula endsOwn
  simp only [all_append, all_ite]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, no11_ok fun i hi => ?_⟩, no11_ok fun i hi => ?_⟩, c4⟩, c5⟩, corner_ok fun i h0 hi j hj a ha => ?_⟩,
    corner_ok' G wp fun i hi a ha j h0 hj => ?_⟩, under_ok G fun i h0 hi j hj _ => ?_⟩, fun hab => tie_ok ?_ (by change ∀ t ∈ six, _; decide)⟩, ?_⟩,
    outer_ok B G false (E.fanD false)⟩, outer_ok B G true (E.fanD true)⟩, edgeC_ok D⟩, preds_of D rfl one_pos rfl ?_⟩,
    fun _ => ⟨strong_ok E A G false, strong_ok E A G true⟩⟩, fun _ => ⟨shore_ok E A G false, shore_ok E A G true⟩⟩, general_ok A G⟩
  · have hi : i < k.a + k.b + 2 := List.mem_range.1 hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain ⟨j, h1, h2⟩ := q.repS
      have h3 : 0 < j.val := Nat.pos_of_ne_zero fun e => h1 (by simp only [e]; rfl)
      change lab cup Q (pt (.w 0 0)) ≠ (1, 1)
      rw [← h2]
      exact nS j h3 j.2
    · exact nS i h0 hi
  · have hi : i < k.a + k.b + 2 := List.mem_range.1 hi
    rcases Nat.lt_or_ge i (k.a + k.b + 1) with h0 | h0
    · exact nE i h0
    · obtain rfl : i = k.a + k.b + 1 := by omega
      obtain ⟨j, h1, h2⟩ := q.repE
      have h3 : j.val < k.a + k.b + 1 := by
        refine lt_of_le_of_ne (by omega) fun e => h1 ?_
        change pt (.w j.val 5) = _
        rw [e]
        exact wp
      change labR cup Q (pt (.w (k.a + k.b + 1) 5)) ≠ (1, 1)
      rw [wp, ← h2]
      exact nE j h3
  · have h1 : pt (.w 0 a) < pt (.w 0 5) := D.lt (by change 0 < k.a + k.b + 2; omega) ha (by norm_num)
    have h2 := aft i h0 hi j hj
    rw [wH] at h1 ⊢
    exact ⟨h1, h2, C.iso.corner _ (live 0 (by omega) a (by omega)) _ (live i hi j hj) h1 h2⟩
  · have hi : i + 1 < k.a + k.b + 2 := hi
    change pt (.w i a) < pt (.w (k.a + k.b + 1) 0) ∧ pt (.w (k.a + k.b + 1) 0) < pt (.w (k.a + k.b + 1) j) ∧
      ¬ cup (pt (.w i a)) (pt (.w (k.a + k.b + 1) 0)) (pt (.w (k.a + k.b + 1) j))
    have h1 : pt (.w (k.a + k.b + 1) 0) < pt (.w (k.a + k.b + 1) j) := D.lt (by change k.a + k.b + 1 < k.a + k.b + 2; omega) h0 hj
    have h2 := bef i (by omega) a ha
    rw [wY] at h1 ⊢
    exact ⟨h2, h1, C.cornerY _ (live i (by omega) a ha) _ (live _ (by omega) j hj) h2 h1⟩
  · have hi : i ≤ k.a + k.b := hi
    change pt (.w 0 5) < _ ∧ cup (pt (.w 0 5)) _ (pt (.w (k.a + k.b + 1) 0))
    have h1 := aft i h0 (by omega) j hj
    have h2 := bef i (by omega) j hj
    rw [wH, wY]
    exact ⟨h1, C.chord _ (live i (by omega) j hj) h1 h2⟩
  · change TagLe (lab cup Q (pt (.w 0 0))) (labR cup Q (C.C 5))
    rw [w0 (by norm_num)]
    exact C.tie hab
  · simp only [all_cons, all_nil, good_cons, good_nil, tr_cell B, or_false, and_true]
    exact ⟨E.two_two B (by change 3 ≤ k.a + k.b + 2; omega), E.dual.two_two (P := Pᵒᵈ) B.dual (by change 3 ≤ k.a + k.b + 2; omega)⟩
  · change ∀ j : Fin (k.a + k.b + 2), _ → KeepS cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) j →
      KeepE cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) (C.C 5) j →
      SharedS cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) j ∧
        SharedE cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) j
    rw [hpt, w0 (by norm_num)]
    exact fun j _ => C.pred hk j

end Heptagon.Cover21.Base

namespace Heptagon.Cover21

open Base

/-- **The rows of ends21.cpp.** -/
theorem noTwo_of_unsat {k : EndsKey} (hk : 5 < k.a + k.b) (h : Cnf.Unsat (endsFormula k)) : NoTwo k.a k.b := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := ends_sound A k hk C
  exact not_unsat hv h

/-- The keys are those of the table in Interface.lean. -/
theorem endsKeys_eq : endsKeys.map (fun K => (K.1, K.2.a, K.2.b)) = endsRows := rfl

/-- The field `ends` of `Rows`. -/
theorem endsRows_of_unsat (h : ∀ K ∈ endsKeys, Cnf.Unsat (endsFormula K.2)) : ∀ R ∈ endsRows, NoTwo R.2.1 R.2.2 := by
  intro R hR
  rw [← endsKeys_eq] at hR
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hR
  have hb : ∀ K ∈ endsKeys, 5 < K.2.a + K.2.b := by decide +kernel
  exact noTwo_of_unsat (hb K hK) (h K hK)

end Heptagon.Cover21
