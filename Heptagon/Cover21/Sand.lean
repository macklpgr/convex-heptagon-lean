/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.SandRows

/-!
# The rows of sand.cpp

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/wide.md.

`sand_sound`: a configuration `ConfOne` with the alternative L, R or C, at least two start labels and at least five end labels satisfies every clause of the formula
of its row. `noOne_of_unsat`, `sandRows_of_unsat`: the twelve rows of sand.cpp among `upperRows`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- The alternative of a row. -/
def Br.alt : Br → Alt
  | .L => .L
  | .R => .R
  | .C => .C

variable (cup Q) in
/-- The meaning of the free variables. -/
def sandY (K : ℕ) (q : ℕ → ℕ → P) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _ => ∃ i, 0 < i ∧ i < K ∧ 3 ≤ rk cup Q (q 0 5) (q i 0)
  | 1, i, _, _ => Elig cup Q (q i 0)
  | _ + 2, 0, i, _ => Elig cup Q (q i 0)
  | _ + 2, _ + 1, i, _ => EligR cup Q (q i 5)

/-- In a selection with a second isolated cup `B` as path 1, all later paths lie after its end. -/
theorem after_second {F : Finset (Finset P)} {H : P} {A B : Fin 6 → P} {K : ℕ} {r : Fin K → Fin 6 → P} (h6 : SixCups cup Q F) (sel : Sel cup Q F r)
    (hA : ∀ i, A i ≤ H) {j1 : Fin K} (h1 : r j1 = B)
    (rest : ∀ D ∈ F, (∀ d ∈ D, ∃ i, A i = d) ∨ (∀ d ∈ D, ∃ i, B i = d) ∨ ∀ d ∈ D, B 5 < d) {j : Fin K} (hj : j1 < j) (hH : H < r j 0) (i : Fin 6) :
    B 5 < r j i := by
  refine lt_of_lt_of_le ?_ (le_of_six (sel.six j).mono i).1
  obtain ⟨D, hD, m1, m2⟩ := mem_starts.1 (sel.six j).start
  rcases rest D hD with h | h | h
  · obtain ⟨i, hi⟩ := h _ m1
    exact absurd hH (not_lt.2 (hi ▸ hA i))
  · have h3 := image_eq_of_sub h6 hD h
    have h4 := m2 (B 0) (h3 ▸ mem_image_of_mem _ (mem_univ _))
    exact absurd (sel.start_lt _ _ hj) (not_lt.2 (by rw [h1]; exact h4))
  · exact h _ m1

/-- In a selection with an isolated last cup `C`, all other paths lie before its start. -/
theorem before_last {F : Finset (Finset P)} {H : P} {A C : Fin 6 → P} {K : ℕ} {r : Fin K → Fin 6 → P} (h6 : SixCups cup Q F) (sel : Sel cup Q F r)
    (hA : ∀ i, A i ≤ H) (hHC : H < C 0) {jl : Fin K} (h1 : r jl = C) (hle : ∀ j, r j 5 ≤ C 5)
    (rest : ∀ D ∈ F, (∀ d ∈ D, ∃ i, A i = d) ∨ (∀ d ∈ D, ∃ i, C i = d) ∨ ∀ d ∈ D, d < C 0) {j : Fin K} (hj : j ≠ jl) (i : Fin 6) :
    r j i < C 0 := by
  refine lt_of_le_of_lt (le_of_six (sel.six j).mono i).2 ?_
  obtain ⟨D, hD, m1, m2⟩ := mem_ends.1 (sel.six j).last
  rcases rest D hD with h | h | h
  · obtain ⟨i, hi⟩ := h _ m1
    exact (hi ▸ hA i).trans_lt hHC
  · have h3 := image_eq_of_sub h6 hD h
    have h4 := m2 (C 5) (h3 ▸ mem_image_of_mem _ (mem_univ _))
    exact absurd (le_antisymm (hle j) h4) fun e => sel.ang.end_ne j jl hj (by rw [h1]; exact e)
  · exact h _ m1

theorem sand_sound (A : Ambient cup Q) (k : SandKey) (ha : 2 ≤ k.a) (hb : 5 ≤ k.b) (C : ConfOne cup Q k.a k.b (some k.br.alt)) :
    ∃ v, All v (sandFormula k) := by
  have B := A.ban
  have h6 := C.iso.six
  have hs := C.iso.stuck
  have hQ : pts C.F ⊆ Q := Side.pts_sub h6
  have I := C.iso.iso0
  have e0 : C.r ⟨0, by omega⟩ = C.A := C.fst _ rfl
  have hp : C.p ∈ ends C.F := by
    obtain ⟨j, h⟩ := C.quota.last
    exact h ▸ (C.sel.six j).last
  have hpp : C.p ∈ pts C.F := Side.ends_pts hp
  have hle : ∀ j, C.r j 5 ≤ C.p := fun j => C.le_last _ ((C.sel.six j).live 5)
  have hafter : ∀ j : Fin (k.a + k.b + 2), 0 < j.val → ∀ i, C.H < C.r j i := fun j hj => by
    refine (I.cases B (C.sel.six j)).resolve_left fun h => ?_
    exact C.sel.ang.start_ne j ⟨0, by omega⟩ (fun e => by rw [e] at hj; exact absurd hj (lt_irrefl _)) (by rw [h, e0])
  let pt := place C.r C.p fun _ => C.p
  have hw : ∀ {j i : ℕ} (hj : j < k.a + k.b + 2) (hi : i < 6), pt (.w j i) = C.r ⟨j, hj⟩ ⟨i, hi⟩ := place_w _ _ _
  have hpt : (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) = C.r := place_paths _ _ _
  have w0 : ∀ {i : ℕ} (hi : i < 6), pt (.w 0 i) = C.A ⟨i, hi⟩ := fun hi => (hw (by omega) hi).trans (congrFun e0 _)
  have wH : pt (.w 0 5) = C.H := (w0 (by norm_num)).trans C.iso.endA
  have aft : ∀ i, 0 < i → i < k.a + k.b + 2 → ∀ h < 6, C.H < pt (.w i h) := fun i h0 hi h hh => by
    rw [hw hi hh]
    exact hafter ⟨i, hi⟩ h0 _
  have live : ∀ i < k.a + k.b + 2, ∀ h < 6, pt (.w i h) ∈ pts C.F := fun i hi h hh => by
    rw [hw hi hh]
    exact (C.sel.six _).live _
  -- the facts of the rows L and R
  have facL : k.br = .L → (∀ i, 1 < i → i < k.a + k.b + 2 → ∀ h < 6, pt (.w 1 5) < pt (.w i h)) ∧
      ∀ d ∈ pts C.F, ∀ e ∈ pts C.F, C.H < d → d < pt (.w 1 5) → pt (.w 1 5) < e → ¬ cup d (pt (.w 1 5)) e := fun hbr => by
    obtain ⟨B', b1, b2, _, b4, b5⟩ := C.alts .L (by rw [hbr]; rfl)
    have e1 : C.r ⟨1, by omega⟩ = B' := b2 _ rfl
    have w5 : pt (.w 1 5) = B' 5 := (hw (by omega) (by norm_num)).trans (congrFun e1 _)
    rw [w5]
    refine ⟨fun i h1 hi h hh => ?_, b4⟩
    rw [hw hi hh]
    exact after_second h6 C.sel I.le_H e1 b5 (Fin.lt_def.2 h1) (hafter ⟨i, hi⟩ (by simp only; omega) 0) _
  have facR : k.br = .R → pt (.w (k.a + k.b + 1) 5) = C.p ∧ C.H < pt (.w (k.a + k.b + 1) 0) ∧
      (∀ i < k.a + k.b + 1, ∀ h < 6, pt (.w i h) < pt (.w (k.a + k.b + 1) 0)) ∧
      ∀ d ∈ pts C.F, ∀ e ∈ pts C.F, C.H < d → d < pt (.w (k.a + k.b + 1) 0) → pt (.w (k.a + k.b + 1) 0) < e →
        ¬ cup d (pt (.w (k.a + k.b + 1) 0)) e := fun hbr => by
    obtain ⟨C', c1, c2, c3, c4, c5, c6⟩ := C.alts .R (by rw [hbr]; rfl)
    have e1 : C.r ⟨k.a + k.b + 1, by omega⟩ = C' := c3 _ rfl
    have wU : pt (.w (k.a + k.b + 1) 0) = C' 0 := (hw (by omega) (by norm_num)).trans (congrFun e1 _)
    have w5 : pt (.w (k.a + k.b + 1) 5) = C' 5 := (hw (by omega) (by norm_num)).trans (congrFun e1 _)
    rw [wU, w5]
    refine ⟨c2, c4, fun i hi h hh => ?_, c5⟩
    rw [hw (by omega) hh]
    exact before_last h6 C.sel I.le_H c4 e1 (fun j => c2 ▸ hle j) c6 (fun e => by have := congrArg Fin.val e; simp only at this; omega) _
  have G : Gen cup Q (sandFrame k) pt := by
    refine gen_place A h6 hs C.sel hp hle (Fr := sandFrame k) rfl (fun j i h => ?_) rfl (fun j i h => ?_) rfl fun e he => ?_
    · by_contra hne
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact absurd h (by simp [sandFrame])
    · by_contra hne
      have : (sandFrame k).en (.w j i) = false := by
        rcases i with _ | _ | _ | _ | _ | _ | i <;> first | rfl | exact absurd rfl hne
      rw [this] at h
      exact absurd h (by simp)
    · change pt e.1 < pt e.2
      rcases List.mem_append.1 he with he | he
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have hi := List.mem_range.1 hi
        change pt (.w 0 5) < pt (.w (i + 1) 0)
        rw [wH]
        exact aft _ (by omega) (by omega) _ (by norm_num)
      · cases hbr : k.br with
        | L =>
          rw [hbr] at he
          obtain rfl := List.mem_singleton.1 he
          exact (facL hbr).1 2 (by norm_num) (by omega) 0 (by norm_num)
        | R =>
          rw [hbr] at he
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
          have hi := List.mem_range.1 hi
          exact (facR hbr).2.2.1 (i + 1) (by omega) 5 (by norm_num)
        | C =>
          rw [hbr] at he
          exact absurd he (by simp)
  have D : Pic cup Q (sandFrame k) pt C.F := ⟨A, G, hQ, hpt.symm ▸ C.sel⟩
  have q : Quota cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) (pt .p) k.a k.b := by
    rw [hpt, w0 (by norm_num)]
    exact C.quota
  have sS : ∀ i < k.a + k.b + 2, IsSt cup Q (pt (.w i 0)) ∧ 1 ≤ (lab cup Q (pt (.w i 0))).2 := fun i hi => by
    rw [hw hi (by norm_num)]
    exact stuck_st B h6 hs (C.sel.six ⟨i, hi⟩).start
  have sE : ∀ i < k.a + k.b + 2, IsEn cup Q (pt (.w i 5)) ∧ 1 ≤ (labR cup Q (pt (.w i 5))).2 := fun i hi => by
    rw [hw hi (by norm_num)]
    exact stuck_en B h6 hs (C.sel.six ⟨i, hi⟩).last
  have lep : ∀ i < k.a + k.b + 2, pt (.w i 5) ≤ pt .p := fun i hi => by
    rw [hw hi (by norm_num)]
    exact hle _
  have chordp : ∀ d ∈ pts C.F, pt (.w 0 5) < d → d < pt .p → cup (pt (.w 0 5)) d (pt .p) := by
    rw [wH]
    exact C.chord
  -- `B(H) ≥ 2`, the label 11, the low end
  have hH2 : CellR cup Q (pt (.w 0 5)) 2 2 := by
    have h1 : pt (.w 0 5) < pt (.w 1 0) := by
      rw [wH]
      exact aft 1 one_pos (by omega) 0 (by norm_num)
    have h2 : pt (.w 1 0) < pt .p := (D.lt (j := 1) (a := 0) (b := 5) (by change 1 < k.a + k.b + 2; omega) (by norm_num) (by norm_num)).trans_le (lep 1 (by omega))
    exact corner_two B (sS 1 (by omega)).1 (G.mem _) (G.mem _) h1 h2 (chordp _ (live 1 (by omega) 0 (by norm_num)) h1 h2)
  have hHs := (cellR_two (by norm_num)).1 hH2
  have hlow : ∃ j : Fin (k.a + k.b + 2), 0 < j.val ∧ LowEnd cup Q (pt (.w j 5)) (pt .p) :=
    exists_low B (f := fun j : Fin (k.a + k.b + 2) => pt (.w j 5)) (fun j => (sE j j.2).1) (fun j => labR_mem_six B (sE j j.2).1 (sE j j.2).2) q.numE hb q.last q.repE
      (fun j => lep j j.2) fun j hj => by simp only [hj]; exact hHs
  have V : Sandy cup Q (sandFrame k).K (fun i h => pt (.w i h)) (pt .p) ((pts C.F).filter fun d => C.H < d) := by
    have hX : ∀ {d}, d ∈ (pts C.F).filter (fun d => C.H < d) ↔ d ∈ pts C.F ∧ C.H < d := mem_filter
    refine ⟨⟨fun i hi => D.six hi, fun i h0 hi => ?_⟩, by change 2 ≤ k.a + k.b + 2; omega, G.mem _, fun i h0 hi h hh => hX.2 ⟨live i hi h hh, aft i h0 hi h hh⟩,
      fun v hv => C.le_last v (hX.1 hv).1, ⟨D.six (by change 0 < k.a + k.b + 2; omega), fun v hv => hQ (hX.1 hv).1, fun v hv => ?_, fun v hv i hi => ?_⟩, fun v hv h => ?_,
      fun i j hij hj => D.start_lt (hij.trans hj) hj hij, ?_⟩
    · rw [wH]
      exact aft i h0 hi 0 (by norm_num)
    · change pt (.w 0 5) < v
      rw [wH]
      exact (hX.1 hv).2
    · change ¬ cup (pt (.w 0 i)) (pt (.w 0 5)) v
      have h1 : pt (.w 0 i) < pt (.w 0 5) := D.lt (by change 0 < k.a + k.b + 2; omega) hi (by norm_num)
      rw [wH] at h1 ⊢
      exact C.iso.corner _ (live 0 (by omega) i i.2) _ (hX.1 hv).1 h1 (hX.1 hv).2
    · refine chordp v (hX.1 hv).1 ?_ h
      rw [wH]
      exact (hX.1 hv).2
    · obtain ⟨j, h1, h2⟩ := hlow
      exact ⟨j, h1, j.2, h2⟩
  have b1 := base_ok (Y := sandY cup Q (sandFrame k).K fun i h => pt (.w i h)) D h6 hs rfl rfl lep q
  simp only [all_append] at b1
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := b1
  have nS : ∀ i, 0 < i → i < k.a + k.b + 2 → 2 ≤ (lab cup Q (pt (.w i 0))).1 := fun i h0 hi => not_11' B I.isEn (G.mem _) (aft i h0 hi 0 (by norm_num))
  have nS' : ∀ i < k.a + k.b + 2, 2 ≤ (lab cup Q (pt (.w i 0))).1 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain ⟨j, h1, h2⟩ := q.repS
      have h3 : 0 < j.val := Nat.pos_of_ne_zero fun e => h1 (by simp only [e]; rfl)
      rw [← h2]
      exact nS j h3 j.2
    · exact nS i h0 hi
  have K0 : 0 < (sandFrame k).K := by change 0 < k.a + k.b + 2; omega
  refine ⟨val cup Q (sandFrame k) pt (sandY cup Q (sandFrame k).K fun i h => pt (.w i h)), ?_⟩
  unfold sandFormula sandOwn
  simp only [all_append]
  refine ⟨?_, general_ok A G⟩
  repeat' apply And.intro
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · refine no11_ok fun i hi h => ?_
    have h : lab cup Q (pt (.w i 0)) = (1, 1) := h
    have := nS' i (List.mem_range.1 hi)
    rw [h] at this
    norm_num at this
  · refine no11_ok fun i hi h => ?_
    obtain rfl := List.mem_singleton.1 hi
    have h : labR cup Q (pt (.w 0 5)) = (1, 1) := h
    rw [h] at hHs
    norm_num at hHs
  · refine corner_ok fun i h0 hi j hj a ha => ?_
    have h1 : pt (.w 0 a) < pt (.w 0 5) := D.lt K0 ha (by norm_num)
    have h2 := aft i h0 hi j hj
    rw [wH] at h1 ⊢
    exact ⟨h1, h2, C.iso.corner _ (live 0 (by omega) a (by omega)) _ (live i hi j hj) h1 h2⟩
  · refine under_ok G fun i h0 hi j hj h => ?_
    have hi : i ≤ k.a + k.b + 1 := hi
    have h1 : pt (.w 0 5) < pt (.w i j) := by
      rw [wH]
      exact aft i h0 (by omega) j hj
    exact ⟨h1, chordp _ (live i (by omega) j hj) h1 h⟩
  · refine sharp_ok D V Iff.rfl fun h5 => ?_
    -- "When a=5 a strict 21 start exists because L(x) repeats."
    have hsub : (univ.image fun j : Fin (k.a + k.b + 2) => lab cup Q (pt (.w j 0))) ⊆ fiveS := fun t ht => by
      obtain ⟨j, _, rfl⟩ := mem_image.1 ht
      exact mem_fiveS (nS' j j.2) (sS j j.2).2 sec_le_hgt ((sS j j.2).1.hgt_le B)
    have hcard : #fiveS ≤ #(univ.image fun j : Fin (k.a + k.b + 2) => lab cup Q (pt (.w j 0))) := by
      have : #(univ.image fun j : Fin (k.a + k.b + 2) => lab cup Q (pt (.w j 0))) = k.a := q.numS
      rw [this, h5]
      decide
    have heq := eq_of_subset_of_card_le hsub hcard
    have hmem : ((2, 1) : ℕ × ℕ) ∈ fiveS := by decide
    rw [← heq] at hmem
    obtain ⟨j, _, hj⟩ := mem_image.1 hmem
    rcases Nat.eq_zero_or_pos j.val with h0 | h0
    · obtain ⟨i, h1, h2⟩ := q.repS
      have h3 : 0 < i.val := Nat.pos_of_ne_zero fun e => h1 (by simp only [e]; rfl)
      rw [h0] at hj
      exact ⟨i, h3, i.2, h2.trans hj⟩
    · exact ⟨j, h0, j.2, hj⟩
  · exact outer_ok B G false V.fan
  · exact dune_ok D V
  · simp only [all_flatMap, List.mem_range]
    intro i hi j hj
    have hi : i < k.a + k.b + 1 := hi
    have hj : j < k.a + k.b + 1 := hj
    exact digit_ok B G false V.fan (by change j + 1 < k.a + k.b + 2; omega) (by change i + 1 < k.a + k.b + 2; omega)
  · simp only [all_flatMap, all_append, List.mem_range]
    intro i hi
    have hi : i < k.a + k.b + 1 := hi
    exact sep_ok A G V.bar (D.six (j := i + 1) (by change i + 1 < k.a + k.b + 2; omega)) (V.mem (i + 1) (by omega) (by change i + 1 < k.a + k.b + 2; omega))
  · exact elig_ok D fun _ _ => Iff.rfl
  · exact edgeC_ok D
  · simp only [all_flatMap, all_ite', List.mem_range]
    exact fun d _ i _ j _ _ => trans_ok B G d i j
  · exact chron_ok D V
  · refine preds_of D rfl two_pos rfl ?_
    change ∀ j : Fin (k.a + k.b + 2), _ → KeepS cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) j →
      KeepE cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) C.p j →
      SharedS cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) j ∧
        SharedE cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) j
    rw [hpt, w0 (by norm_num)]
    exact fun j hj => C.pred (by omega) j fun _ _ => by omega
  · exact sort_ok D false fun _ _ => Iff.rfl
  · exact sort_ok D true fun _ _ => Iff.rfl
  · exact ledge2_ok D V
  · unfold sandAll
    rw [all_append]
    constructor
    · cases hbr : k.br with
      | L =>
        obtain ⟨l1, l2⟩ := facL hbr
        have hX : ∀ {d}, d ∈ (pts C.F).filter (fun d => pt (.w 1 5) < d) ↔ d ∈ pts C.F ∧ pt (.w 1 5) < d := mem_filter
        have hB : Barrier cup Q ((pts C.F).filter fun d => pt (.w 1 5) < d) fun j : Fin 6 => pt (.w 1 j) :=
          ⟨D.six (j := 1) (by change 1 < k.a + k.b + 2; omega), fun v hv => hQ (hX.1 hv).1, fun v hv => (hX.1 hv).2, fun v hv i hi =>
            l2 _ (live 1 (by omega) i i.2) _ (hX.1 hv).1 (aft 1 one_pos (by omega) i i.2)
              (D.lt (j := 1) (by change 1 < k.a + k.b + 2; omega) hi (by norm_num)) (hX.1 hv).2⟩
        have h2p : pt (.w 1 5) < pt .p := (l1 2 (by norm_num) (by omega) 5 (by norm_num)).trans_le (lep 2 (by omega))
        simp only [all_flatMap, all_ite', List.mem_range]
        exact fun i hi h1 => rowL_ok D V hB (hX.2 ⟨hpp, h2p⟩) (not_le.1 h1) hi fun h hh => hX.2 ⟨live i hi h hh, l1 i (not_le.1 h1) hi h hh⟩
      | R =>
        obtain ⟨l1, l2, l3, l4⟩ := facR hbr
        have hX : ∀ {d}, d ∈ (pts C.F).filter (fun d => C.H < d ∧ d < pt (.w (k.a + k.b + 1) 0)) ↔ d ∈ pts C.F ∧ C.H < d ∧ d < pt (.w (k.a + k.b + 1) 0) :=
          mem_filter
        have s6 : ∀ i < k.a + k.b + 2, Six cup Q fun j : Fin 6 => pt (.w i j) := fun i hi => D.six hi
        have hUp : pt (.w (k.a + k.b + 1) 0) < pt .p := lt_of_lt_of_eq
          (D.lt (j := k.a + k.b + 1) (a := 0) (b := 5) (by change k.a + k.b + 1 < k.a + k.b + 2; omega) (by norm_num) (by norm_num)) l1
        have E : Ends cup Q (sandFrame k).K (fun i h => pt (.w i h)) ((pts C.F).filter fun d => C.H < d ∧ d < pt (.w (k.a + k.b + 1) 0)) := by
          refine ⟨V.fan, ⟨fun i hi => ?_, fun i h0 hi => ?_⟩, K0, fun i h0 hi h hh => ?_,
            ⟨s6 0 (by omega), fun v hv => hQ (hX.1 hv).1, fun v hv => ?_, fun v hv i hi => ?_⟩,
            ⟨?_, fun v hv => hQ (hX.1 hv).1, fun v hv => ?_, fun v hv i hi => ?_⟩, fun v hv => ?_⟩
          · exact six_rev (f := fun h => pt (.w (k.a + k.b + 1 - i) h)) (s6 _ (by omega))
          · exact l3 (k.a + k.b + 1 - i) (by omega) 5 (by norm_num)
          · have hi : i + 1 < k.a + k.b + 2 := hi
            exact hX.2 ⟨live i (by omega) h hh, aft i h0 (by omega) h hh, l3 i (by omega) h hh⟩
          · change pt (.w 0 5) < v
            rw [wH]
            exact (hX.1 hv).2.1
          · change ¬ cup (pt (.w 0 i)) (pt (.w 0 5)) v
            have h1 : pt (.w 0 i) < pt (.w 0 5) := D.lt K0 hi (by norm_num)
            rw [wH] at h1 ⊢
            exact C.iso.corner _ (live 0 (by omega) i i.2) _ (hX.1 hv).1 h1 (hX.1 hv).2.1
          · exact six_rev (f := fun h => pt (.w (k.a + k.b + 1) h)) (s6 _ (by omega))
          · exact (hX.1 hv).2.2
          · change ¬ cup v (pt (.w (k.a + k.b + 1) 0)) (pt (.w (k.a + k.b + 1) (5 - i)))
            have hi : (i : ℕ) < 5 := hi
            have h1 : pt (.w (k.a + k.b + 1) 0) < pt (.w (k.a + k.b + 1) (5 - i)) :=
              D.lt (by change k.a + k.b + 1 < k.a + k.b + 2; omega) (by omega) (by omega)
            exact l4 _ (hX.1 hv).1 _ (live _ (by omega) _ (by omega)) (hX.1 hv).2.1 (hX.1 hv).2.2 h1
          · -- "the turn [H,e,U] is positive": H, v, U, p
            change cup (pt (.w 0 5)) v (pt (.w (k.a + k.b + 1) 0))
            have g1 : pt (.w 0 5) < v := by
              rw [wH]
              exact (hX.1 hv).2.1
            have g2 := (hX.1 hv).2.2
            exact (packet B.rule g1 g2 hUp (chordp _ (live _ (by omega) 0 (by norm_num)) (g1.trans g2) hUp)).resolve_right
              (l4 _ (hX.1 hv).1 _ hpp (hX.1 hv).2.1 g2 hUp)
        refine rowR_ok D V E (by change 3 ≤ k.a + k.b + 2; omega) l1 fun i h0 hi => ?_
        have hi : i < k.a + k.b + 2 := hi
        have nE : ∀ i < k.a + k.b + 1, labR cup Q (pt (.w i 5)) ≠ (1, 1) := fun i hi h => by
          have := not_11 B (e := pt (.w i 5)) (sS (k.a + k.b + 1) (by omega)).1 (G.mem _) (l3 i hi 5 (by norm_num))
          rw [h] at this
          norm_num at this
        rcases Nat.lt_or_ge i (k.a + k.b + 1) with h1 | h1
        · exact nE i h1
        · obtain rfl : i = k.a + k.b + 1 := by omega
          obtain ⟨j, g1, g2⟩ := q.repE
          have g3 : j.val < k.a + k.b + 1 := by
            refine lt_of_le_of_ne (by omega) fun e => g1 ?_
            change pt (.w j.val 5) = _
            rw [e]
            exact l1
          rw [show pt (.w (k.a + k.b + 1) 5) = pt .p from l1, ← g2]
          exact nE j g3
      | C =>
        obtain ⟨y, _, _, y3, y4, y5, y6, _⟩ := C.alts .C (by rw [hbr]; rfl)
        have w10 : pt (.w 1 0) = y := (hw (by omega) (by norm_num)).trans (y5 _ rfl)
        have hy : ∀ v ∈ (pts C.F).filter (fun d => C.H < d), pt (.w 1 0) < v → v < pt .p → cup (pt (.w 1 0)) v (pt .p) := by
          rw [w10]
          exact fun v hv => y4 v (mem_filter.1 hv).1
        have hL : lab cup Q (pt (.w 1 0)) = lab cup Q (pt (.w 0 0)) := by
          rw [w10, w0 (by norm_num)]
          exact y6
        rw [all_append]
        constructor
        · simp only [all_map, good_cons, good_nil, tr_not, tr_tag, or_false]
          exact fun t _ => not_or_of_imp fun h => hL.trans h
        · simp only [all_flatMap, all_ite', List.mem_range]
          refine fun i hi h0 => rowC_ok D V (Nat.pos_of_ne_zero h0) hi hy hL (sS 1 (by omega)).2 fun h2 i j h1 h1' hi hj => ?_
          by_contra hne
          have m : ∀ i, i < k.a + k.b + 2 → lab cup Q (pt (.w i 0)) ∈ univ.image fun j : Fin (k.a + k.b + 2) => lab cup Q (pt (.w j 0)) := fun i hi =>
            mem_image.2 ⟨⟨i, hi⟩, mem_univ _, rfl⟩
          have h3 := two_lt_card.2 ⟨_, m 0 (by omega), _, m i hi, _, m j hj, (ne_x D V hy hL h1 hi).symm, (ne_x D V hy hL h1' hj).symm, hne⟩
          have h4 : #(univ.image fun j : Fin (k.a + k.b + 2) => lab cup Q (pt (.w j 0))) = k.a := q.numS
          omega
    · simp only [all_flatMap, all_ite', List.mem_range]
      exact fun i hi h0 => lowEnd_ok D V (fun i hi => (sE i hi).2) (Nat.pos_of_ne_zero h0) hi

end Heptagon.Cover21.Base

namespace Heptagon.Cover21

open Base

/-- **The rows of sand.cpp.** -/
theorem noOne_of_unsat {k : SandKey} (ha : 2 ≤ k.a) (hb : 5 ≤ k.b) (h : Cnf.Unsat (sandFormula k)) : NoOne k.a k.b (some k.br.alt) := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := sand_sound A k ha hb C
  exact not_unsat hv h

/-- The twelve rows of sand.cpp in the form of the table `upperRows`. -/
def sandRows : List (String × ℕ × ℕ × Alt) := sandKeys.map fun K => (K.1, K.2.a, K.2.b, K.2.br.alt)

/-- They are rows of `upperRows`, and every row of `upperRows` with one of their keys is among them. -/
theorem sandRows_sub : (∀ R ∈ sandRows, R ∈ upperRows) ∧ (∀ R ∈ upperRows, R.1 ∈ sandRows.map (·.1) → R ∈ sandRows) ∧ sandRows.length = 12 := by
  decide +kernel

/-- **The part of the field `upper` of `Rows` that belongs to sand.cpp.** -/
theorem sandRows_of_unsat (h : ∀ K ∈ sandKeys, Cnf.Unsat (sandFormula K.2)) : ∀ R ∈ sandRows, NoOne R.2.1 R.2.2.1 (some R.2.2.2) := by
  intro R hR
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hR
  have hb : ∀ K ∈ sandKeys, 2 ≤ K.2.a ∧ 5 ≤ K.2.b := by decide +kernel
  exact noOne_of_unsat (hb K hK).1 (hb K hK).2 (h K hK)

end Heptagon.Cover21
