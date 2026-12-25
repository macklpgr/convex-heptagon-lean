/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedOwnD

/-!
# The rows of isolated.py

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, check/assignment.md.

`put`: the points of a configuration at their names. `pict`: they form a picture `Pict`. `one_sound`, `two_sound`: a configuration `ConfOne` or `ConfTwo` satisfies
every clause of the formula of its row. `noOne_of_unsat`, `noTwo_of_unsat`: no configuration exists if the formula is unsatisfiable.

`oneRows_of_unsat`, `twoRows_of_unsat`: the fields `one` and `two` of `Rows`. `upperRows_of_unsat`: the field `upper` from the 24 formulas here and the 12 rows of
sand.cpp (`sandPart`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open Finset

namespace Heptagon.Cover21.Isolated

open FourCap Heptagon.Cnf
open Cover22 hiding Nm Tab isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen val tr_lt tr_inc tr_out tr_tag tr_sg tr_col L Clause
open Base (Nm Tab Frame isF col Tr Good All tr_not tr_pos tr_neg good_nil good_cons good_map all_nil all_cons all_append all_flatMap all_map all_ite all_ite'
  not_unsat Gen Pic good_append)

variable {P : Type*} [LinearOrder P] {cup : P → P → P → Prop} [∀ a b c, Decidable (cup a b c)] {Q : Finset P} {k : Key} {pt : Nm → P}
  {Fam : Finset (Finset P)} {p : P}

/-! ### Placing the names -/

/-- The paths `r`, the starts `y`, `y'` (the program's y, yp), the extra cup `X`. Names that do not occur are placed at `p`. -/
def put {K : ℕ} (r : Fin K → Fin 6 → P) (p y y' : P) (X : Fin 6 → P) : Nm → P
  | .w j i => if h : j < K ∧ i < 6 then r ⟨j, h.1⟩ ⟨i, h.2⟩ else p
  | .p => p
  | .old _ i => if h : i < 6 then X ⟨i, h⟩ else p
  | .ex n => if n = 0 then y else y'

section Put

variable {K : ℕ} {r : Fin K → Fin 6 → P} {y y' : P} {X : Fin 6 → P}

theorem put_w {j i : ℕ} (hj : j < K) (hi : i < 6) : put r p y y' X (.w j i) = r ⟨j, hj⟩ ⟨i, hi⟩ := dite_eq_left ⟨hj, hi⟩

theorem put_old {i : ℕ} (hi : i < 6) : put r p y y' X (.old 0 i) = X ⟨i, hi⟩ := dite_eq_left hi

theorem put_paths : (fun (j : Fin K) (i : Fin 6) => put r p y y' X (.w j i)) = r := by
  funext j i
  exact put_w j.2 i.2

theorem put_X : (fun i : Fin 6 => put r p y y' X (.old 0 i)) = X := by
  funext i
  exact put_old i.2

theorem put_mem {T : Finset P} (h1 : ∀ j i, r j i ∈ T) (h2 : p ∈ T) (h3 : y ∈ T) (h4 : y' ∈ T) (h5 : ∀ i, X i ∈ T) (n : Nm) : put r p y y' X n ∈ T := by
  cases n with
  | w j i =>
    by_cases h : j < K ∧ i < 6
    · rw [put_w h.1 h.2]
      exact h1 _ _
    · rw [show put r p y y' X (.w j i) = p from dite_eq_right h]
      exact h2
  | p => exact h2
  | old h i =>
    by_cases hi : i < 6
    · rw [show put r p y y' X (.old h i) = X ⟨i, hi⟩ from dite_eq_left hi]
      exact h5 _
    · rw [show put r p y y' X (.old h i) = p from dite_eq_right hi]
      exact h2
  | ex n =>
    change (if n = 0 then y else y') ∈ T
    split_ifs
    · exact h3
    · exact h4

end Put

/-- The picture of a configuration. -/
theorem pict (Am : Ambient cup Q) {F : Finset (Finset P)} {Hh y y' : P} {A X : Fin 6 → P} (iso : Iso cup Q F Hh A) {r : Fin k.K → Fin 6 → P}
    (sel : Sel cup Q F r) (h6 : 6 ≤ k.K) (fst : ∀ j, j.val = 0 → r j = A) (le_last : ∀ d ∈ pts F, d ≤ p) (quota : Quota cup Q r (A 0) p k.a k.b)
    (hy : y ∈ starts F) (hy' : y' ∈ starts F) (hX : SixIn cup F X)
    (fL : k.is .L = true → ∀ i j : Fin k.K, i.val = 1 → 2 ≤ j.val → r i 5 < r j 0)
    (fR : k.is .R = true → ∀ i j : Fin k.K, 1 ≤ i.val → i.val + 1 < k.K → j.val + 1 = k.K → r i 5 < r j 0)
    (fE : k.is .E = true → Hh < y ∧ y < y') (f30 : k.on 30 = true → Hh < X 0)
    (f2 : k.det = 2 → ∀ i j : Fin k.K, i.val + 1 < k.K → j.val + 1 = k.K → r i 5 < r j 0) (det : k.det = 1 ∨ k.det = 2)
    (chord : k.det = 1 → ∀ d ∈ pts F, Hh < d → d < p → cup Hh d p)
    (two : k.det = 2 → ∀ j : Fin k.K, j.val + 1 = k.K → Two cup Q F Hh A (r j 0) (r j) ∧ r j 5 = p) :
    Pict cup Q k (put r p y y' X) F p := by
  have B := Am.ban
  have hQ : pts F ⊆ Q := Side.pts_sub iso.six
  have h0 : r ⟨0, by omega⟩ = A := fst _ rfl
  have hm : ∀ j i, r j i ∈ pts F := fun j i => (sel.six j).live i
  have hp : p ∈ pts F := by
    obtain ⟨j, h⟩ := quota.last
    exact h ▸ hm j 5
  have hw : ∀ {j i : ℕ} (hj : j < k.K) (hi : i < 6), put r p y y' X (.w j i) = r ⟨j, hj⟩ ⟨i, hi⟩ := fun hj hi => put_w hj hi
  have hH : put r p y y' X H = Hh := by
    rw [hw (by omega) (by norm_num), h0]
    exact iso.endA
  have hA : (fun i : Fin 6 => put r p y y' X (.w 0 i)) = A := by
    funext i
    rw [hw (by omega) i.2, h0]
  have mono : ∀ {j a b : ℕ} (hj : j < k.K) (hab : a < b) (hb : b < 6), put r p y y' X (.w j a) < put r p y y' X (.w j b) := fun hj hab hb => by
    rw [hw hj (hab.trans hb), hw hj hb]
    exact (sel.six _).mono hab
  have later : ∀ {j : ℕ} (h0' : 0 < j) (hj : j < k.K), Hh < r ⟨j, hj⟩ 0 := fun {j} h0' hj => by
    rcases iso.iso0.start_cases (sel.six ⟨j, hj⟩).start with h | h
    · have h1 := sel.start_lt ⟨0, by omega⟩ ⟨j, hj⟩ (Fin.lt_def.2 h0')
      rw [h0, h] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h
  have G : Gen cup Q k.frame (put r p y y' X) := by
    refine ⟨fun i => hQ (put_mem hm hp (Side.starts_pts hy) (Side.starts_pts hy') hX.live i), fun e he => ?_, fun i hi h => ?_, fun i hi h => ?_⟩
    · simp only [Key.frame, Key.forced, List.mem_append, or_assoc] at he
      rcases he with he | he | he | he | he | he | he | he
      · obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have hi := List.mem_range.1 hi
        exact mono (List.mem_range.1 hj) (Nat.lt_succ_self i) (by omega)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
        have hj := List.mem_range.1 hj
        change put r p y y' X (.w j 0) < put r p y y' X (.w (j + 1) 0)
        rw [hw (by omega) (by norm_num), hw (by omega) (by norm_num)]
        exact sel.start_lt _ _ (Fin.lt_def.2 (Nat.lt_succ_self j))
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
        have hj := List.mem_range.1 hj
        change put r p y y' X H < put r p y y' X (.w (j + 1) 0)
        rw [hH, hw (by omega) (by norm_num)]
        exact later (Nat.succ_pos j) _
      · split_ifs at he with h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
          have hj := List.mem_range.1 hj
          change put r p y y' X (.w 1 5) < put r p y y' X (.w (j + 2) 0)
          rw [hw (by omega) (by norm_num), hw (by omega) (by norm_num)]
          exact fL h _ _ rfl (Nat.le_add_left 2 j)
        · simp at he
      · split_ifs at he with h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
          have hj := List.mem_range.1 hj
          change put r p y y' X (.w (j + 1) 5) < put r p y y' X (.w (k.K - 1) 0)
          rw [hw (by omega) (by norm_num), hw (by omega) (by norm_num)]
          exact fR h _ _ (Nat.le_add_left 1 j) (by simp only; omega) (by simp only; omega)
        · simp at he
      · split_ifs at he with h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · change put r p y y' X H < y
            rw [hH]
            exact (fE h).1
          · exact (fE h).2
        · simp at he
      · split_ifs at he with h
        · rcases List.mem_append.1 he with he | he
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
            have hi := List.mem_range.1 hi
            change put r p y y' X (.old 0 i) < put r p y y' X (.old 0 (i + 1))
            rw [put_old (by omega), put_old (by omega)]
            exact hX.mono (Fin.lt_def.2 (Nat.lt_succ_self i))
          · obtain rfl := List.mem_singleton.1 he
            change put r p y y' X H < put r p y y' X (.old 0 0)
            rw [hH, put_old (by norm_num)]
            exact f30 h
        · simp at he
      · split_ifs at he with h
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
          have hj := List.mem_range.1 hj
          change put r p y y' X (.w j 5) < put r p y y' X (.w (k.K - 1) 0)
          rw [hw (by omega) (by norm_num), hw (by omega) (by norm_num)]
          exact f2 h _ _ (by simp only; omega) (by simp only; omega)
        · simp at he
    · rcases Pict.mem_names hi with ⟨j, hj, a, ha, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, a, ha, rfl⟩
      · have e : a = 0 := by
          by_contra hne
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
          exact absurd h (by simp [Key.frame])
        subst e
        rw [hw hj ha]
        exact stuck_st B iso.six iso.stuck (sel.six ⟨j, hj⟩).start
      · exact absurd h (by simp [Key.frame])
      · exact absurd h (by simp [Key.frame])
      · exact absurd h (by simp [Key.frame])
    · rcases Pict.mem_names hi with ⟨j, hj, a, ha, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, a, ha, rfl⟩
      · have e : a = 5 := by
          by_contra hne
          have : k.frame.en (.w j a) = false := by
            interval_cases a <;> first | rfl | exact absurd rfl hne
          rw [this] at h
          exact absurd h (by simp)
        subst e
        rw [hw hj ha]
        exact stuck_en B iso.six iso.stuck (sel.six ⟨j, hj⟩).last
      · exact absurd h (by simp [Key.frame])
      · exact absurd h (by simp [Key.frame])
      · exact absurd h (by simp [Key.frame])
  refine
    { pic := ⟨Am, G, hQ, ?_⟩
      iso := ?_
      six := h6
      live := fun i _ => put_mem hm hp (Side.starts_pts hy) (Side.starts_pts hy') hX.live i
      le_last := le_last
      quota := ?_
      ex := fun _ => ⟨hy, hy'⟩
      old := fun _ => ?_
      det := det
      chord := fun hd => ?_
      two := fun hd => ?_ }
  · have hpt : (fun (j : Fin k.K) (i : Fin 6) => put r p y y' X (.w j i)) = r := put_paths
    exact hpt.symm ▸ sel
  · rw [hH, hA]
    exact iso
  · change Quota cup Q (fun (j : Fin k.K) (i : Fin 6) => put r p y y' X (.w j i)) (put r p y y' X (.w 0 0)) p k.a k.b
    rw [put_paths, hw (by omega) (by norm_num), h0]
    exact quota
  · rw [put_X]
    exact hX
  · rw [hH]
    exact chord hd
  · have hK : k.K - 1 < k.K := by omega
    have e : (fun i : Fin 6 => put r p y y' X (.w (k.K - 1) i)) = r ⟨k.K - 1, hK⟩ := by
      funext i
      exact hw hK i.2
    rw [hH, hA, e, hw hK (by norm_num), hw hK (by norm_num)]
    exact two hd ⟨k.K - 1, hK⟩ (show k.K - 1 + 1 = k.K by omega)

/-! ### det = 1 -/

/-- The rows for which `one_sound` is stated: the program's assertions, and which bit belongs to which kind. -/
def Key.okOne (k : Key) : Bool :=
  k.det == 1 && (4 ≤ k.a + k.b : Bool) && (!k.on 13 || (5 ≤ k.a + k.b : Bool)) && (!k.on 29 || k.is .C || k.is .E) && (!k.on 30 || k.is .C)

/-- "By repetition in F since x is the only start outside G": the extra cup of the bit 1073741824. -/
theorem exists_extra {F : Finset (Finset P)} {Hh : P} {A : Fin 6 → P} (iso : Iso cup Q F Hh A) {s : Fin 6 → P} (hs : SixIn cup F s) (h : Hh < s 0) :
    ∃ X, SixIn cup F X ∧ Hh < X 0 ∧ lab cup Q (X 0) = lab cup Q (s 0) ∧ (lab cup Q (s 0) ≠ lab cup Q (A 0) → X 0 ≠ s 0) := by
  by_cases e : lab cup Q (s 0) = lab cup Q (A 0)
  · exact ⟨s, hs, h, rfl, fun h1 => absurd e h1⟩
  · obtain ⟨t, ht, hne, e1⟩ := iso.stuck.2.1 _ hs.start
    obtain ⟨D, hD, h1, h2⟩ := mem_starts.1 ht
    obtain ⟨X, hX, hXD⟩ := exists_six iso.six hD
    have h3 : X 0 = t := by
      refine le_antisymm ?_ (h2 _ (hXD ▸ mem_image_of_mem X (mem_univ 0)))
      rw [← hXD] at h1
      obtain ⟨i, _, hi⟩ := mem_image.1 h1
      exact hi ▸ (le_of_six hX.mono i).1
    refine ⟨X, hX, ?_, h3 ▸ e1, fun _ => h3 ▸ hne⟩
    rw [h3]
    exact (iso.iso0.start_cases ht).resolve_left fun h4 => e (e1.symm.trans (by rw [h4]))

theorem one_sound (Am : Ambient cup Q) (hk : k.okOne = true) (C : ConfOne cup Q k.a k.b k.alt) : ∃ v, All v (formula k) := by
  have B := Am.ban
  have hQ : pts C.F ⊆ Q := Side.pts_sub C.iso.six
  simp only [Key.okOne, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hk
  obtain ⟨⟨⟨⟨hd, h4⟩, h13⟩, h29⟩, h30⟩ := hk
  have hK : k.K = k.a + k.b + 2 := rfl
  let r : Fin k.K → Fin 6 → P := C.r
  have sel : Sel cup Q C.F r := C.sel
  have quota : Quota cup Q r (C.A 0) C.p k.a k.b := C.quota
  have fst : ∀ j : Fin k.K, j.val = 0 → r j = C.A := C.fst
  have hm : ∀ j i, r j i ∈ pts C.F := fun j i => (sel.six j).live i
  have is_iff : ∀ {m : Alt}, k.is m = true ↔ k.alt = some m := fun {m} => by simp [Key.is]
  have later : ∀ {j : Fin k.K}, 0 < j.val → C.H < r j 0 := fun {j} h0 => by
    rcases C.iso.iso0.start_cases (sel.six j).start with h | h
    · have h1 := sel.start_lt ⟨0, by omega⟩ j (Fin.lt_def.2 h0)
      rw [fst ⟨0, by omega⟩ rfl, h] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h
  have Hp : C.H < C.p := (later (j := ⟨1, by omega⟩) Nat.one_pos).trans_le (C.le_last _ (hm _ _))
  -- the path that ends at `p`, and the extra cup
  obtain ⟨m, hmp⟩ := quota.last
  have hm0 : 0 < m.val := by
    refine Nat.pos_of_ne_zero fun e => Hp.ne ?_
    rw [← hmp, fst m e]
    exact C.iso.endA.symm
  obtain ⟨X, hX, hHX, eX1, eX2⟩ := exists_extra C.iso (sel.six m) (later hm0)
  have hA : C.A 0 ∈ starts C.F := C.iso.cupA.start
  -- the program's y, yp
  obtain ⟨y, y', hy, hy', hE⟩ : ∃ y y', y ∈ starts C.F ∧ y' ∈ starts C.F ∧ (k.is .E = true → C.H < y ∧ y < y' ∧ (∀ d ∈ pts C.F, C.H < d → y ≤ d) ∧
      (∀ d ∈ pts C.F, y < d → d < C.p → cup y d C.p) ∧ lab cup Q y ≠ lab cup Q (C.A 0) ∧ labR cup Q C.p = labR cup Q C.H ∧ lab cup Q y' = lab cup Q y ∧
      ((∃ j, r j 0 = y) → ¬ ((∃ j, C.H < r j 0 ∧ r j 0 ≠ y ∧ lab cup Q (r j 0) = lab cup Q y) ∧
        ∃ j, C.H < r j 0 ∧ r j 5 ≠ C.p ∧ labR cup Q (r j 5) = labR cup Q C.p))) := by
    by_cases h : k.is .E = true
    · obtain ⟨y, hy, h1, h2, h3, h4, h5, h6⟩ := C.alts _ (is_iff.1 h)
      obtain ⟨y', hy', hne, e⟩ := C.iso.stuck.2.1 y hy
      have h7 := (C.iso.iso0.start_cases hy').resolve_left fun h8 => h4 (e.symm.trans (by rw [h8]))
      exact ⟨y, y', hy, hy', fun _ => ⟨h1, lt_of_le_of_ne (h2 _ (Side.starts_pts hy') h7) hne.symm, h2, h3, h4, h5, e, h6⟩⟩
    · exact ⟨_, _, hA, hA, fun h1 => absurd h1 h⟩
  have V : Pict cup Q k (put r C.p y y' X) C.F C.p := by
    refine pict Am C.iso sel (by omega) fst C.le_last quota hy hy' hX (fun h i j hi hj => ?_) (fun h i j hi1 hi hj => ?_)
      (fun h => ⟨(hE h).1, (hE h).2.1⟩) (fun _ => hHX) (fun h => ?_) (Or.inl hd) (fun _ => C.chord) (fun h => ?_)
    · obtain ⟨D, hD, h1, h2, h3, h4'⟩ := C.alts _ (is_iff.1 h)
      have e : r i = D := h1 i hi
      rw [e]
      obtain ⟨Z, hZ, g1, g2⟩ := mem_starts.1 (sel.six j).start
      rcases h4' Z hZ with g | g | g
      · obtain ⟨a, ha⟩ := g _ g1
        exact absurd (later (by omega)) (not_lt.2 (ha ▸ C.iso.iso0.le_H a))
      · have g3 := image_eq_of_sub C.iso.six hZ g
        have g4 : r j 0 ≤ D 0 := g2 _ (g3 ▸ mem_image_of_mem D (mem_univ 0))
        have g5 := sel.start_lt i j (Fin.lt_def.2 (by omega))
        rw [e] at g5
        exact absurd g5 (not_lt.2 g4)
      · exact g _ g1
    · obtain ⟨D, hD, h0, h1, h2, h3, h4'⟩ := C.alts _ (is_iff.1 h)
      have e : r j = D := h1 j hj
      rw [e]
      obtain ⟨Z, hZ, g1, g2⟩ := mem_ends.1 (sel.six i).last
      rcases h4' Z hZ with g | g | g
      · obtain ⟨a, ha⟩ := g _ g1
        exact (ha ▸ C.iso.iso0.le_H a).trans_lt h2
      · have g3 := image_eq_of_sub C.iso.six hZ g
        have g4 : D 5 ≤ r i 5 := g2 _ (g3 ▸ mem_image_of_mem D (mem_univ 5))
        have g5 := C.le_last _ (hm i 5)
        refine absurd ?_ (sel.ang.end_ne i j fun e => by rw [e] at hi; omega)
        rw [e]
        exact le_antisymm (h0 ▸ g5) g4
      · exact g _ g1
    · omega
    · omega
  have hw : ∀ {j i : ℕ} (hj : j < k.K) (hi : i < 6), put r C.p y y' X (.w j i) = r ⟨j, hj⟩ ⟨i, hi⟩ := fun hj hi => put_w hj hi
  have hH : put r C.p y y' X H = C.H := by
    rw [hw (by omega) (by norm_num), fst _ rfl]
    exact C.iso.endA
  have hx : put r C.p y y' X x = C.A 0 := by
    rw [hw (by omega) (by norm_num), fst _ rfl]
    rfl
  have hA' : ∀ i : Fin 6, put r C.p y y' X (.w 0 i) = C.A i := fun i => by rw [hw (by omega) i.2, fst _ rfl]
  have h1K : 1 < k.K := by omega
  have R : PredH cup Q k (put r C.p y y' X) C.p := by
    constructor
    · intro h8 j hj h0 hg
      rw [put_paths, hx]
      refine C.pred (by omega) ⟨j, hj⟩ fun h7 h9 h1 => ?_
      simp only [Ctx.guarded, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, Bool.or_eq_false_iff] at hg
      rcases hg with (h | h) | h
      · exact h (by change 9 ≤ k.K; omega)
      · exact h h1
      · rcases h9 with h9 | h9
        · exact Bool.false_ne_true (h.1.symm.trans (is_iff.2 h9))
        · exact Bool.false_ne_true (h.2.symm.trans (is_iff.2 h9))
    · intro h7 j hj
      rw [put_paths, hx]
      exact C.pred7 (by omega) ⟨j, hj⟩
  have U : Alts cup Q k (put r C.p y y' X) C.F C.p := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ⟨?_, fun n hn hp => ?_⟩⟩
    · obtain ⟨D, hD, h1, h2, h3, h4'⟩ := C.alts _ (is_iff.1 h)
      have e : r ⟨1, h1K⟩ = D := h1 _ rfl
      have e' : ∀ i : Fin 6, put r C.p y y' X (.w 1 i) = D i := fun i => by rw [hw h1K i.2, e]
      have e5 : put r C.p y y' X (E 1) = D 5 := e' 5
      rw [hH, e5]
      refine ⟨h3, fun Z hZ => (h4' Z hZ).imp (fun g d hd => ?_) (Or.imp_left fun g d hd => ?_)⟩
      · obtain ⟨a, ha⟩ := g d hd
        exact ⟨a, (hA' a).trans ha⟩
      · obtain ⟨a, ha⟩ := g d hd
        exact ⟨a, (e' a).trans ha⟩
    · obtain ⟨D, hD, h0, h1, h2, h3, h4'⟩ := C.alts _ (is_iff.1 h)
      have hl : k.K - 1 < k.K := by omega
      have e : r ⟨k.K - 1, hl⟩ = D := h1 _ (by simp only; omega)
      rw [hH, hw hl (by norm_num), hw hl (by norm_num), e]
      exact ⟨h0, h3⟩
    · rcases h with h | h
      · obtain ⟨z, hz, h1, h2, h3, h4', h5, h6⟩ := C.alts _ (is_iff.1 h)
        have e : put r C.p y y' X k.ctx.yy = z := by
          rw [yy_C h, hw h1K (by norm_num)]
          exact h4' _ rfl
        rw [hH, e]
        exact ⟨hz, h1, h2, h3⟩
      · obtain ⟨h1, h2, h3, h4', -⟩ := hE h
        rw [hH, yy_E h]
        exact ⟨hy, h1, h3, h4'⟩
    · obtain ⟨z, hz, h1, h2, h3, h4', h5, h6⟩ := C.alts _ (is_iff.1 h)
      rw [hw h1K (by norm_num), hx]
      exact (congrArg _ (h4' ⟨1, h1K⟩ rfl)).trans h5
    · obtain ⟨h1, h2, h3, h4', h5, h6, h7, -⟩ := hE h
      rw [hx, hH]
      exact ⟨h5, h6, h7⟩
    · have key : ∀ z, put r C.p y y' X k.ctx.yy = z → ¬ ((∃ j, C.H < r j 0 ∧ r j 0 ≠ z ∧ lab cup Q (r j 0) = lab cup Q z) ∧
          ∃ j, C.H < r j 0 ∧ r j 5 ≠ C.p ∧ labR cup Q (r j 5) = labR cup Q C.p) → ¬ ((∃ j, 0 < j ∧ j < k.K ∧ put r C.p y y' X (S j) ≠
          put r C.p y y' X k.ctx.yy ∧ lab cup Q (put r C.p y y' X (S j)) = lab cup Q (put r C.p y y' X k.ctx.yy)) ∧
          ∃ j, 0 < j ∧ j < k.K ∧ put r C.p y y' X (.w j 5) ≠ C.p ∧ labR cup Q (put r C.p y y' X (.w j 5)) = labR cup Q C.p) := by
        rintro z rfl h1 ⟨⟨i, i0, iK, i1, i2⟩, j, j0, jK, j1, j2⟩
        rw [hw iK (by norm_num)] at i1 i2
        rw [hw jK (by norm_num)] at j1 j2
        exact h1 ⟨⟨⟨i, iK⟩, later i0, i1, i2⟩, ⟨j, jK⟩, later j0, j1, j2⟩
      rcases h with h | ⟨h, e⟩
      · obtain ⟨z, hz, h1, h2, h3, h4', h5, h6⟩ := C.alts _ (is_iff.1 h)
        refine key z ?_ h6
        rw [yy_C h, hw h1K (by norm_num)]
        exact h4' _ rfl
      · refine key y ?_ ((hE h).2.2.2.2.2.2.2 ⟨⟨1, h1K⟩, ?_⟩)
        · rw [yy_E h]
          rfl
        · rw [hw h1K (by norm_num)] at e
          exact e
    · exact h30.resolve_left (by rw [h]; exact fun h => Bool.false_ne_true h.symm)
    · rw [hw hn (by norm_num)] at hp
      have e : (⟨n, hn⟩ : Fin k.K) = m := by
        by_contra hne
        exact sel.ang.end_ne _ _ hne (hp.trans hmp.symm)
      rw [put_old (by norm_num), hw hn (by norm_num), hx, e]
      exact ⟨eX1, eX2⟩
  refine ⟨sem cup Q k (put r C.p y y' X), ?_⟩
  change All _ k.ctx.all
  unfold Ctx.all
  simp only [all_append, all_ite]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨base_ok V, fun _ => b12_ok V⟩, fun h => b13_ok V R ?_⟩, fun _ => b15_ok V hd⟩, fun _ => b17_ok V hd R⟩, fun _ => b18_ok V⟩, alt_ok V hd U⟩,
    fun _ => b26_ok V hd U⟩, fun _ => b27_ok V⟩, fun _ => b28_ok V hd U⟩, fun h => b29_ok V U ?_⟩, fun h => b30_ok V hd U h⟩, fun _ => b31_ok V hd U⟩,
    fun _ => b34_ok V hd U⟩, fun _ => b35_ok V hd U⟩
  · rcases h13 with h1 | h1
    · exact absurd (h.symm.trans h1) (by simp)
    · omega
  · rcases h29 with (h1 | h1) | h1
    · exact absurd (h.symm.trans h1) (by simp)
    · exact Or.inl h1
    · exact Or.inr h1

/-! ### det = 2 -/

def Key.okTwo (k : Key) : Bool :=
  k.det == 2 && k.alt == none && (4 ≤ k.a + k.b : Bool) && (!k.on 13 || (5 ≤ k.a + k.b : Bool)) &&
    [15, 17, 18, 26, 27, 28, 29, 30, 31, 34, 35].all fun n => !k.on n

theorem two_sound (Am : Ambient cup Q) (hk : k.okTwo = true) (C : ConfTwo cup Q k.a k.b) : ∃ v, All v (formula k) := by
  have B := Am.ban
  simp only [Key.okTwo, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', List.all_cons, List.all_nil] at hk
  obtain ⟨⟨⟨⟨hd, halt⟩, h4⟩, h13⟩, b15, b17, b18, b26, b27, b28, b29, b30, b31, b34, b35, -⟩ := hk
  have hK : k.K = k.a + k.b + 2 := rfl
  let r : Fin k.K → Fin 6 → P := C.r
  have sel : Sel cup Q C.F r := C.sel
  have quota : Quota cup Q r (C.A 0) (C.C 5) k.a k.b := C.quota
  have fst : ∀ j : Fin k.K, j.val = 0 → r j = C.A := C.fst
  have lst : ∀ j : Fin k.K, j.val + 1 = k.K → r j = C.C := fun j hj => C.lst j (by omega)
  have is_no : ∀ {m : Alt}, ¬ k.is m = true := fun {m} => by simp [Key.is, halt]
  have T : Two cup Q C.F C.H C.A C.Y C.C := ⟨C.iso, C.cupC, C.startC, C.lt, C.cornerY, C.chord, C.restC⟩
  have le_last : ∀ d ∈ pts C.F, d ≤ C.C 5 := fun d hd => by
    obtain ⟨D, hD, h⟩ := mem_pts.1 hd
    rcases C.restC D hD with h1 | h1
    · obtain ⟨i, hi⟩ := h1 d h
      exact hi ▸ (le_of_six C.cupC.mono i).2
    · exact (h1 d h).le.trans (C.startC ▸ (le_of_six C.cupC.mono 0).2)
  have hA : C.A 0 ∈ starts C.F := C.iso.cupA.start
  have V : Pict cup Q k (put r (C.C 5) (C.A 0) (C.A 0) C.A) C.F (C.C 5) := by
    refine pict Am C.iso sel (by omega) fst le_last quota hA hA C.iso.cupA (fun h => absurd h is_no) (fun h => absurd h is_no) (fun h => absurd h is_no)
      (fun h => ?_) (fun _ i j hi hj => ?_) (Or.inr hd) (fun h => ?_) (fun _ j hj => ?_)
    · exact absurd (h.symm.trans b30) (by simp)
    · rw [lst j hj, C.startC]
      rcases T.cases_C B (sel.six i) with h | h
      · have h1 := sel.ang.start_ne i j fun e => by
          rw [e] at hi
          omega
        rw [h, lst j hj] at h1
        exact absurd rfl h1
      · exact h 5
    · omega
    · rw [lst j hj, C.startC]
      exact ⟨T, rfl⟩
  have hx : put r (C.C 5) (C.A 0) (C.A 0) C.A x = C.A 0 := by
    rw [put_w (show 0 < k.K by omega) (by norm_num), fst _ rfl]
    rfl
  have R : PredH cup Q k (put r (C.C 5) (C.A 0) (C.A 0) C.A) (C.C 5) := by
    constructor
    · intro h8 j hj _ _
      rw [put_paths, hx]
      exact C.pred (by omega) ⟨j, hj⟩
    · intro h7 j hj
      rw [put_paths, hx]
      exact C.pred7 (by omega) ⟨j, hj⟩
  refine ⟨sem cup Q k (put r (C.C 5) (C.A 0) (C.A 0) C.A), ?_⟩
  change All _ k.ctx.all
  unfold Ctx.all
  have off : ∀ {n : ℕ} {l : List Clause}, k.on n = false → (k.ctx.k.on n = true → All (sem cup Q k (put r (C.C 5) (C.A 0) (C.A 0) C.A)) l) :=
    fun h h1 => absurd (h1.symm.trans h) (by simp)
  simp only [all_append, all_ite]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨base_ok V, fun _ => b12_ok V⟩, fun h => b13_ok V R ?_⟩, off b15⟩, off b17⟩, off b18⟩, ?_⟩, off b26⟩, off b27⟩, off b28⟩, off b29⟩, off b30⟩,
    off b31⟩, off b34⟩, off b35⟩
  · rcases h13 with h1 | h1
    · exact absurd (h.symm.trans h1) (by simp)
    · omega
  · have e : ∀ m : Alt, k.ctx.k.is m = false := fun m => Bool.eq_false_iff.2 (is_no (m := m))
    unfold Ctx.altC
    simp [e, all_nil]

/-! ### The rows -/

theorem noOne_of_unsat {k : Key} (hk : k.okOne = true) (h : Unsat (formula k)) : NoOne k.a k.b k.alt := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := one_sound A hk C
  exact not_unsat hv h

theorem noTwo_of_unsat {k : Key} (hk : k.okTwo = true) (h : Unsat (formula k)) : NoTwo k.a k.b := by
  intro P _ _ cup _ Q A C
  obtain ⟨v, hv⟩ := two_sound A hk C
  exact not_unsat hv h

/-- The two branches that are not written down in `Ctx.b31` and `Ctx.b35` belong to no row; the bits 1, 2, 4, 8, 16, 32, 128, 256 are set in every row, 64 and
512 in none. -/
theorem keys_apart : ∀ K ∈ oneKeys ++ twoKeys ++ upperKeys, (K.2.on 30 = true → K.2.on 31 = false ∧ K.2.on 35 = false) ∧
    (∀ n ∈ [0, 1, 2, 3, 4, 5, 7, 8], K.2.on n = true) ∧ K.2.on 6 = false ∧ K.2.on 9 = false := by decide +kernel

/-- The keys are those of the table in Interface.lean. -/
theorem oneKeys_eq : oneKeys.map (fun K => (K.1, K.2.a, K.2.b)) = oneRows := rfl

theorem twoKeys_eq : twoKeys.map (fun K => (K.1, K.2.a, K.2.b)) = twoRows := rfl

/-- The rows of sand.cpp in `upperRows`. -/
def sandPart : List (String × ℕ × ℕ × Alt) := [
  ("sand L25641217", 2, 5, .L), ("sand L25673985", 2, 5, .R), ("sand L2568449", 2, 5, .C), ("sand L26641217", 2, 6, .L), ("sand L2668449", 2, 6, .C),
  ("sand L35673985", 3, 5, .R), ("sand L36641217", 3, 6, .L), ("sand L3668449", 3, 6, .C), ("sand L45673985", 4, 5, .R), ("sand L46641217", 4, 6, .L),
  ("sand L55673985", 5, 5, .R), ("sand L56641217", 5, 6, .L)]

theorem upperRows_cases : ∀ R ∈ upperRows, R ∈ sandPart ∨ ∃ K ∈ upperKeys, K.1 = R.1 ∧ K.2.a = R.2.1 ∧ K.2.b = R.2.2.1 ∧ K.2.alt = some R.2.2.2 := by
  decide +kernel

theorem upperKeys_mem : ∀ K ∈ upperKeys, ∃ R ∈ upperRows, K.1 = R.1 ∧ K.2.a = R.2.1 ∧ K.2.b = R.2.2.1 ∧ K.2.alt = some R.2.2.2 := by decide +kernel

theorem oneRows_of_unsat (h : ∀ K ∈ oneKeys, Unsat (formula K.2)) : ∀ R ∈ oneRows, NoOne R.2.1 R.2.2 none := by
  intro R hR
  rw [← oneKeys_eq] at hR
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hR
  have h1 : ∀ K ∈ oneKeys, K.2.okOne = true ∧ K.2.alt = none := by decide +kernel
  have h2 := noOne_of_unsat (h1 K hK).1 (h K hK)
  rwa [(h1 K hK).2] at h2

theorem twoRows_of_unsat (h : ∀ K ∈ twoKeys, Unsat (formula K.2)) : ∀ R ∈ twoRows, NoTwo R.2.1 R.2.2 := by
  intro R hR
  rw [← twoKeys_eq] at hR
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hR
  have h1 : ∀ K ∈ twoKeys, K.2.okTwo = true := by decide +kernel
  exact noTwo_of_unsat (h1 K hK) (h K hK)

/-- The field `upper` of `Rows`, from the 24 formulas of isolated.py and the 12 rows of sand.cpp. -/
theorem upperRows_of_unsat (h : ∀ K ∈ upperKeys, Unsat (formula K.2)) (hs : ∀ R ∈ sandPart, NoOne R.2.1 R.2.2.1 (some R.2.2.2)) :
    ∀ R ∈ upperRows, NoOne R.2.1 R.2.2.1 (some R.2.2.2) := by
  intro R hR
  rcases upperRows_cases R hR with h1 | ⟨K, hK, -, e1, e2, e3⟩
  · exact hs R h1
  · have h1 : ∀ K ∈ upperKeys, K.2.okOne = true := by decide +kernel
    have h2 := noOne_of_unsat (h1 K hK) (h K hK)
    rwa [e1, e2, e3] at h2

end Heptagon.Cover21.Isolated

