/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.LowerWays

/-!
# The rows of lower.cpp

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/lower.md.

`lower_sound`: a configuration `ConfOne` satisfies every clause of the formula of its row. The rows `5261040865` and `5362089441` have no alternative in their
key; they hold for each of L, R, C, E. `lowerRows_of_unsat`: the field `lower` of `Rows`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Base

open FourCap Heptagon.Cnf Cover22

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P}

/-- The names: the selected paths, `p`, and `gy`, `ge`. -/
def placeY (q : ℕ → ℕ → P) (p y e : P) : Nm → P
  | .w j i => q j i
  | .ex 0 => y
  | .ex 1 => e
  | _ => p

theorem num_inj : ∀ t ∈ six, ∀ t' ∈ six, Tab.num t = Tab.num t' → t = t' := by decide

theorem ex_num {R : ℕ × ℕ → Prop} {t : ℕ × ℕ} (h : t ∈ six) : (∃ s ∈ six, Tab.num s = Tab.num t ∧ R s) ↔ R t :=
  ⟨fun ⟨s, h1, h2, h3⟩ => num_inj s h1 t h h2 ▸ h3, fun h1 => ⟨t, h, rfl, h1⟩⟩

variable (cup Q) in
/-- The meaning of the free variables. -/
def lowerY (alt : Option Alt) (K : ℕ) (q : ℕ → ℕ → P) (p y : P) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _ => ∃ i, 0 < i ∧ i < K ∧ 3 ≤ rk cup Q (q 0 5) (q i 0)
  | 2, 0, i, _ => Elig cup Q (q i 0)
  | 2, _ + 1, i, _ => EligR cup Q (q i 5)
  | 3, 0, _, _ => alt = some .C ∨ alt = some .E
  | 3, 1, _, _ => alt = some .L
  | 3, _ + 2, _, _ => alt = some .R
  | 4, 0, a, b => lab cup Q (q 0 0) = (a, b) ∧ lab cup Q y = (a, b)
  | 4, 1, _, _ => ∃ t ∈ six, lab cup Q (q 0 0) = t ∧ lab cup Q y = t
  | 4, _ + 2, _, _ => (alt = some .C ∨ alt = some .E) ∧ ∃ t ∈ six, lab cup Q (q 0 0) = t ∧ lab cup Q y = t
  | 5, m, j, n => ∃ t ∈ six, Tab.num t = n ∧ lb cup Q (m % 2 == 1) (q (m / 2) (if (m % 2 == 1) = true then 5 else 0)) = t ∧
      lb cup Q (m % 2 == 1) (q j (if (m % 2 == 1) = true then 5 else 0)) = t
  | 6, i, m, _ => ∃ j < K, j ≠ i ∧ ∃ t ∈ six, lb cup Q (m == 1) (q i (if (m == 1) = true then 5 else 0)) = t ∧ lb cup Q (m == 1) (q j (if (m == 1) = true then 5 else 0)) = t
  | 7, _, k, n => ∃ t ∈ six, Tab.num t = n ∧ labR cup Q p = t ∧ labR cup Q (q k 5) = t
  | 8, _, k, n => ∃ t ∈ six, Tab.num t = n ∧ (labR cup Q p = t ∧ labR cup Q (q k 5) = t) ∧ q k 5 < p
  | 9, _, _, _ => ∃ k, 0 < k ∧ k < K ∧ ∃ t ∈ six, (labR cup Q p = t ∧ labR cup Q (q k 5) = t) ∧ q k 5 < p
  | 10, 0, j, n => ∃ t ∈ six, Tab.num t = n ∧ labR cup Q (q j 5) = t ∧ labR cup Q p = t
  | 10, _ + 1, j, n => ∃ t ∈ six, Tab.num t = n ∧ lab cup Q (q j 0) = t ∧ lab cup Q y = t
  | 11, 0, j, n => ∃ t ∈ six, Tab.num t = n ∧ q j 5 < p ∧ labR cup Q (q j 5) = t ∧ labR cup Q p = t
  | 11, _ + 1, j, n => ∃ t ∈ six, Tab.num t = n ∧ y < q j 0 ∧ lab cup Q (q j 0) = t ∧ lab cup Q y = t
  | 12, 0, _, _ => ∃ j, 0 < j ∧ j < K ∧ ∃ t ∈ six, q j 5 < p ∧ labR cup Q (q j 5) = t ∧ labR cup Q p = t
  | 12, _ + 1, _, _ => ∃ j, 0 < j ∧ j < K ∧ ∃ t ∈ six, y < q j 0 ∧ lab cup Q (q j 0) = t ∧ lab cup Q y = t
  | 13, _, _, _ => ∃ j, 0 < j ∧ j < K ∧ (labR cup Q (q j 5) = (1, 1) ∨ labR cup Q (q j 5) = (2, 1))
  | _, _, _, _ => False

/-- What the 11 keys have in common. -/
def LowerKey.ok (k : LowerKey) (alt : Option Alt) : Bool :=
  decide (6 ≤ k.a + k.b ∧ k.b ≤ 4) && (k.ext || (decide (k.a + k.b = 6) && k.br.isNone && !k.srt && !k.big)) && (!k.ext || alt.isSome) &&
    (k.br.isNone || k.br == alt) && (!k.big || (k.ext && k.br == some .R))

theorem lower_sound (A : Ambient cup Q) (k : LowerKey) {alt : Option Alt} (hk : k.ok alt = true) (C : ConfOne cup Q k.a k.b alt) :
    ∃ v, All v (lowerFormula k) := by
  simp only [LowerKey.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨h6ab, hb4⟩, hext⟩, halt⟩, hbr⟩, hbig⟩ := hk
  have B := A.ban
  have h6 := C.iso.six
  have hs := C.iso.stuck
  have I := C.iso.iso0
  have hsub := ConfOne.sub C
  have hpp : C.p ∈ pts C.F := Side.ends_pts (ConfOne.p_end C)
  -- `y` and `e`
  obtain ⟨y, e, ⟨hy, he⟩, hye⟩ : ∃ y e, (y ∈ starts C.F ∧ e ∈ ends C.F) ∧ ∀ m, alt = some m →
      Ways cup Q (k.a + k.b + 2) (ConfOne.q C) C.p (ConfOne.X C) m y e := by
    cases alt with
    | none => exact ⟨_, _, ⟨ConfOne.start C (i := 1) (by omega), ConfOne.last C (i := 1) (by omega)⟩, nofun⟩
    | some m =>
      obtain ⟨y, e, h0, h⟩ := ways_of A C (by omega)
      exact ⟨y, e, h0, fun m' h' => Option.some.inj h' ▸ h⟩
  let pt := placeY (ConfOne.q C) C.p y e
  have big1 : k.big = true → k.ext = true ∧ alt = some .R := fun h => by
    rcases hbig with h1 | ⟨h1, h2⟩
    · rw [h] at h1; cases h1
    · refine ⟨h1, ?_⟩
      rcases hbr with h3 | h3
      · rw [h2] at h3; cases h3
      · rw [← h3, h2]
  have ptk : pt k.y = y ∧ pt k.e = e := by
    cases hb : k.big with
    | false => simp only [LowerKey.y, LowerKey.e, hb]; exact ⟨rfl, rfl⟩
    | true =>
      obtain ⟨g1, g2⟩ := (hye .R (big1 hb).2).same (by simp)
      simp only [LowerKey.y, LowerKey.e, hb]
      exact ⟨g1.symm, g2.symm⟩
  have hX : ∀ {d}, d ∈ ConfOne.X C ↔ d ∈ pts C.F ∧ C.H < d := ConfOne.mem_X C
  have K0 : 0 < (lowerFrame k).K := by change 0 < k.a + k.b + 2; omega
  have K3 : 3 ≤ (lowerFrame k).K := by change 3 ≤ k.a + k.b + 2; omega
  have V : Lone cup Q (lowerFrame k).K (fun i h => pt (.w i h)) (pt .p) (ConfOne.X C) := lone_of A C
  have W : ∀ m, alt = some m → Ways cup Q (lowerFrame k).K (fun i h => pt (.w i h)) (pt .p) (ConfOne.X C) m (pt k.y) (pt k.e) := fun m h => by
    rw [ptk.1, ptk.2]
    exact hye m h
  have alt1 : ∀ {m}, k.br = some m → alt = some m := fun {m} h => by
    rcases hbr with h3 | h3
    · rw [h] at h3; cases h3
    · rw [← h3, h]
  have exn : ∀ {i : Nm}, i ∈ (if (k.ext && !k.big) = true then [Nm.ex 0, Nm.ex 1] else []) → i = .ex 0 ∨ i = .ex 1 := fun {i} hi => by
    split_ifs at hi with h
    · simpa using hi
    · cases hi
  have hN : ∀ i ∈ (lowerFrame k).names, (∃ j < k.a + k.b + 2, ∃ a < 6, i = .w j a) ∨ i = .p ∨ i = .ex 0 ∨ i = .ex 1 := fun i hi => by
    rcases List.mem_append.1 hi with h | h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inl (mem_pathNames h)
      · exact Or.inr (Or.inl (List.mem_singleton.1 h))
    · exact Or.inr (Or.inr (exn h))
  have G : Gen cup Q (lowerFrame k) pt := by
    refine ⟨fun i => ?_, fun d hd => ?_, fun i hi h => ?_, fun i hi h => ?_⟩
    · match i with
      | .w j i => exact place_mem (fun j i => hsub ((C.sel.six j).live i)) (hsub hpp) (fun _ => hsub hpp) (.w j i)
      | .ex 0 => exact hsub (Side.starts_pts hy)
      | .ex 1 => exact hsub (Side.ends_pts he)
      | .ex (_ + 2) => exact hsub hpp
      | .p => exact hsub hpp
      | .old _ _ => exact hsub hpp
    · rcases List.mem_append.1 hd with hd | hd
      · exact forcePaths_ok (pt := pt) (fun j hj a b hab hb => ConfOne.lt C hj hab hb) (fun j hj => ConfOne.start_lt C (Nat.lt_succ_self j) hj)
          (fun j hj => ConfOne.le_p C hj (by norm_num)) d hd
      · rcases List.mem_append.1 hd with hd | hd
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
          have hi := List.mem_range.1 hi
          exact V.gt (i := i + 1) (h := 0) (by omega) (by change i + 1 < k.a + k.b + 2; omega) (by norm_num)
        · rcases List.mem_append.1 hd with hd | hd
          · cases hb : k.br with
            | none =>
              rw [hb] at hd
              exact absurd hd (by simp)
            | some m =>
              rw [hb] at hd
              have w := W m (alt1 hb)
              cases m with
              | L =>
                obtain rfl := List.mem_singleton.1 hd
                obtain ⟨X', b1, _, b3⟩ := w.L rfl
                exact b1.gt _ (b3 2 (by norm_num) (by change 2 < k.a + k.b + 2; omega) 0 (by norm_num))
              | R =>
                obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
                have hi := List.mem_range.1 hi
                obtain ⟨X', E, _⟩ := w.R rfl
                exact E.bar'.gt _ (E.inner (i + 1) (by omega) (by change i + 1 + 1 < k.a + k.b + 2; omega) 5 (by norm_num))
              | C => exact absurd hd (by simp)
              | E => exact absurd hd (by simp)
          · split_ifs at hd with h
            · simp only [Bool.and_eq_true] at h
              have : alt.isSome = true := halt.resolve_left (by rw [h.1]; simp)
              obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 this
              have w := hye m hm
              have c1 : pt (.w 0 5) < y := V.bar.gt _ w.yX
              have c2 : y < e := w.six.lt (by norm_num)
              have c3 : y < C.p := c2.trans_le (V.le _ w.eX)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl
              · exact c1
              · exact c2
              · exact c3
            · cases hd
    · rcases hN i hi with ⟨j, hj, a, ha, rfl⟩ | rfl | rfl | rfl
      · have : a = 0 := by
          rcases a with _ | a
          · rfl
          · exact absurd h (by simp [lowerFrame])
        subst this
        exact stuck_st B h6 hs (ConfOne.start C hj)
      · exact absurd h (by simp [lowerFrame])
      · exact stuck_st B h6 hs hy
      · exact absurd h (by simp [lowerFrame])
    · rcases hN i hi with ⟨j, hj, a, ha, rfl⟩ | rfl | rfl | rfl
      · have : a = 5 := by
          rcases a with _ | _ | _ | _ | _ | _ | a <;> first | rfl | exact absurd h (by simp [lowerFrame]) | omega
        subst this
        exact stuck_en B h6 hs (ConfOne.last C hj)
      · exact stuck_en B h6 hs (ConfOne.p_end C)
      · exact absurd h (by simp [lowerFrame])
      · exact stuck_en B h6 hs he
  have D : Pic cup Q (lowerFrame k) pt C.F := ⟨A, G, hsub, (ConfOne.q_paths C).symm ▸ C.sel⟩
  have q : Quota cup Q (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) (pt (.w 0 0)) (pt .p) k.a k.b := by
    have e1 : (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) = C.r := ConfOne.q_paths C
    have e2 : pt (.w 0 0) = C.A 0 := ConfOne.q0 C (by norm_num)
    rw [e1, e2]
    exact C.quota
  have sS : ∀ i < k.a + k.b + 2, IsSt cup Q (pt (.w i 0)) ∧ 1 ≤ (lab cup Q (pt (.w i 0))).2 := fun i hi => stuck_st B h6 hs (ConfOne.start C hi)
  have sE : ∀ i < k.a + k.b + 2, IsEn cup Q (pt (.w i 5)) ∧ 1 ≤ (labR cup Q (pt (.w i 5))).2 := fun i hi => stuck_en B h6 hs (ConfOne.last C hi)
  have lep : ∀ i < k.a + k.b + 2, pt (.w i 5) ≤ pt .p := fun i hi => ConfOne.le_p C hi (by norm_num)
  have nS : ∀ i, 0 < i → i < k.a + k.b + 2 → 2 ≤ (lab cup Q (pt (.w i 0))).1 := fun i h0 hi =>
    not_11' B I.isEn (G.mem _) (ConfOne.after A C h0 hi (h := 0) (by norm_num))
  have nS' : ∀ i < k.a + k.b + 2, 2 ≤ (lab cup Q (pt (.w i 0))).1 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain ⟨j, h1, h2⟩ := q.repS
      have h3 : 0 < j.val := Nat.pos_of_ne_zero fun e => h1 (by simp only [e]; rfl)
      rw [← h2]
      exact nS j h3 j.2
    · exact nS i h0 hi
  have mS : ∀ i < k.a + k.b + 2, lab cup Q (pt (.w i 0)) ∈ six := fun i hi => lab_mem_six B (sS i hi).1 (sS i hi).2
  have mE : ∀ i < k.a + k.b + 2, labR cup Q (pt (.w i 5)) ∈ six := fun i hi => labR_mem_six B (sE i hi).1 (sE i hi).2
  -- "When a=5 a strict 21 start exists because L(x) repeats."
  have h21 : k.a = 5 → ∃ i, 0 < i ∧ i < (lowerFrame k).K ∧ lab cup Q (pt (.w i 0)) = (2, 1) := fun h5 => by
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
  let Y := lowerY cup Q alt (k.a + k.b + 2) (ConfOne.q C) C.p (pt k.y)
  have aY : ∀ m, alt = some m → AltY Y m := fun m h => by
    subst h
    exact ⟨or_congr Option.some_inj Option.some_inj, Option.some_inj, Option.some_inj⟩
  have b1 := base_ok (Y := Y) D h6 hs rfl rfl lep q
  simp only [all_append] at b1
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := b1
  refine ⟨val cup Q (lowerFrame k) pt Y, ?_⟩
  unfold lowerFormula lowerOwn
  rw [all_append]
  refine ⟨?_, general_ok A G⟩
  simp only [all_append, all_ite]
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
  · refine corner_ok fun i h0 hi j hj a ha => ⟨D.lt K0 ha (by norm_num), V.gt h0 hi hj, ?_⟩
    exact V.bar.corner _ (V.mem i h0 hi j hj) ⟨a, by omega⟩ (Fin.lt_def.2 ha)
  · exact cornerP_ok D V
  · refine under_ok G fun i h0 hi j hj h => ?_
    have hi : i ≤ k.a + k.b + 1 := hi
    have hi' : i < (lowerFrame k).K := by change i < k.a + k.b + 2; omega
    exact ⟨V.gt h0 hi' hj, V.chord _ (V.mem i h0 hi' j hj) h⟩
  · exact outer_ok B G false V.fan
  · exact step_ok D
  · refine mix2_ok D V (fun i hi h => ?_) fun i hi h => ?_
    · obtain ⟨j, _, hj, a, ha, rfl⟩ := mem_strictNames hi
      have : a = 0 := by
        rcases a with _ | a
        · rfl
        · exact absurd h (by simp [lowerFrame])
      subst this
      exact D.isSt hj
    · obtain ⟨j, _, hj, a, ha, rfl⟩ := mem_strictNames hi
      have : a = 5 := by
        rcases a with _ | _ | _ | _ | _ | _ | a <;> first | rfl | exact absurd h (by simp [lowerFrame]) | omega
      subst this
      exact D.isEn hj
  · exact ledge3_ok D V
  · intro _
    unfold Tab.sameC Tab.sameL
    simp only [all_append, all_flatMap]
    refine ⟨⟨fun t _ => andC_ok Iff.rfl, orC_ok ?_⟩, andC_ok Iff.rfl⟩
    simp only [List.mem_map]
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨_, ⟨t, ht, rfl⟩, (tr_andL Iff.rfl).2 h⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
      exact ⟨t, ht, (tr_andL Iff.rfl).1 h⟩
  · rw [all_flatMap]
    intro i hi
    obtain ⟨i0, hi⟩ := mem_strict.1 hi
    have hi : i < k.a + k.b + 2 := hi
    refine drop_ok G rfl (fun d j t ht => ?_) (fun d => ?_) (fun d => ?_) fun h1 h2 h3 => ?_
    · cases d
      · have e1 : (2 * i + 0) % 2 = 0 := by omega
        have e2 : (2 * i + 0) / 2 = i := by omega
        change lowerY cup Q alt _ _ _ _ 5 (2 * i + 0) j (Tab.num t) ↔ _
        simp only [lowerY, e1, e2]
        exact ex_num ht
      · have e1 : (2 * i + 1) % 2 = 1 := by omega
        have e2 : (2 * i + 1) / 2 = i := by omega
        change lowerY cup Q alt _ _ _ _ 5 (2 * i + 1) j (Tab.num t) ↔ _
        simp only [lowerY, e1, e2]
        exact ex_num ht
    · cases d <;> exact Iff.rfl
    · cases d
      · exact mS i hi
      · exact mE i hi
    · -- the predecessor rule
      have gd : Guard alt k.a k.b (⟨i, hi⟩ : Fin (k.a + k.b + 2)) := fun h7 hm e1 => by
        have e1 : i = 1 := e1
        have hx : k.ext = true := hext.resolve_right fun h => by have := h.1.1.1; omega
        have hp : k.permit i = [Tab.left2, if k.br.isSome then Tab.freeL else Tab.core] := by
          unfold LowerKey.permit
          rw [ite_eq_left_iff]
          exact fun h => absurd ⟨hx, e1, by omega⟩ h
        rw [hp] at h2
        rcases hm with hm | hm
        · exact h2 Tab.left2 (by simp) hm
        · refine h2 _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) ?_
          split_ifs with hb
          · unfold Tab.freeL
            refine (tr_andL Iff.rfl).2 ⟨Or.inl hm, ?_⟩
            exact ⟨_, mS 0 (by omega), rfl, (W .C hm).C rfl⟩
          · exact Or.inl hm
      have pr := C.pred h6ab ⟨i, hi⟩ gd
      have e1 : (fun (j : Fin (k.a + k.b + 2)) (i : Fin 6) => pt (.w j i)) = C.r := ConfOne.q_paths C
      have e2 : pt (.w 0 0) = C.A 0 := ConfOne.q0 C (by norm_num)
      rw [← e1, ← e2] at pr
      obtain ⟨j, hj, hne, g1, g2⟩ := h3 false
      obtain ⟨j', hj', hne', g1', g2'⟩ := h3 true
      obtain ⟨⟨u, u1, u2⟩, w, w1, w2⟩ := pr ⟨(D.start_lt K0 hi i0).ne', ⟨j, hj⟩, fun e => hne (congrArg Fin.val e), g2, g1⟩
        ⟨h1, ⟨j', hj'⟩, fun e => hne' (congrArg Fin.val e), g2', g1'⟩
      intro d
      cases d
      · exact ⟨u, u.2, fun e => u1 (Fin.ext e), u2⟩
      · exact ⟨w, w.2, fun e => w1 (Fin.ext e), w2⟩
  · intro hx
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (halt.resolve_left (by rw [hx]; simp))
    have w := W m hm
    have hA := aY m hm
    repeat' apply And.intro
    · refine count_ok false (fun j hj => ?_) q.numS
      have h1 := mS j hj
      have h2 := nS' j hj
      change lab cup Q (pt (.w j 0)) ∈ [(2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]
      rcases List.mem_cons.1 h1 with h | h
      · rw [h] at h2; norm_num at h2
      · exact h
    · exact count_ok true (fun j hj => mE j hj) q.numE
    · exact sharp2_ok D V hb4 Iff.rfl h21
    · rw [all_flatMap]
      intro i hi
      obtain ⟨i0, hi⟩ := mem_strict.1 hi
      exact (sep_ok A G V.bar (D.six hi) (V.mem i i0 hi)).1
    · exact upper_ok D V w hA K3
    · exact quota_ok D V w hA K3 rfl (nS' 0 (by omega)) (fun _ _ t ht => ex_num ht) (fun _ _ t ht => ex_num ht) fun _ => Iff.rfl
    · exact wide_ok D
  · intro _
    exact ⟨sort_ok D false fun _ _ => Iff.rfl, sort_ok D true fun _ _ => Iff.rfl⟩
  · cases hb : k.br with
    | none => exact all_nil.2 trivial
    | some m =>
      have hm := alt1 hb
      exact sides_ok D V (W m hm) (aY m hm) K3 rfl (fun _ t ht => ex_num ht) (fun _ t ht => ex_num ht) (fun _ t ht => ex_num ht) (fun _ t ht => ex_num ht) Iff.rfl Iff.rfl
  · intro hb
    have hm := (big1 hb).2
    have w := W .R hm
    have ey : k.y = .w 1 0 ∧ k.e = .w 1 5 := by simp only [LowerKey.y, LowerKey.e, hb]; exact ⟨rfl, rfl⟩
    rw [ey.1, ey.2] at w ⊢
    exact ⟨tail_ok D V (aY .R hm) (by omega) Iff.rfl, ridge_ok D V w (aY .R hm) K3 h21⟩

end Heptagon.Cover21.Base

namespace Heptagon.Cover21

open Base

theorem noOne_lower {k : LowerKey} {alt : Option Alt} (hk : k.ok alt = true) (h : Cnf.Unsat (lowerFormula k)) : NoOne k.a k.b alt := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := lower_sound A k hk C
  exact not_unsat hv h

/-- The keys are those of the table in Interface.lean. -/
theorem lowerKeys_mem : ∀ R ∈ lowerRows, ∃ K ∈ lowerKeys, K.1 = R.1 ∧ K.2.a = R.2.1 ∧ K.2.b = R.2.2.1 ∧ ∀ alt ∈ R.2.2.2, K.2.ok alt = true := by decide +kernel

/-- **The field `lower` of `Rows`.** -/
theorem lowerRows_of_unsat (h : ∀ K ∈ lowerKeys, Cnf.Unsat (lowerFormula K.2)) : ∀ R ∈ lowerRows, ∀ alt ∈ R.2.2.2, NoOne R.2.1 R.2.2.1 alt := by
  intro R hR alt ha
  obtain ⟨K, hK, -, e1, e2, h1⟩ := lowerKeys_mem R hR
  have := noOne_lower (h1 alt ha) (h K hK)
  rwa [e1, e2] at this

end Heptagon.Cover21
