/-
Copyright (c) 2026 Wilhelm Klopp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AI systems (Claude, by Anthropic), directed by Wilhelm Klopp
-/
module

public import Heptagon.Cover21.IsolatedGen
public import Heptagon.Cover21.Two
public import Heptagon.Cover21.Chord

/-!
# isolated.py: the clauses of all rows

After "Twenty-one points meet every six-cup, and ES(7) at most 66" (hexagonmath.org/2612.07818); check/details/isolated.md, "Shared base" and bit 128.

`Pict cup Q k pt Fam p`: the picture of a row: a selection `Sel` at the names `w j i`, the first path is the isolated cup, `p` is the last live end; one corner
with the chord from `H` to `p` (det = 1) or two corners (det = 2); the further names. `base_ok`: all clauses of `Ctx.base` hold.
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

variable (cup Q) in
/-- The picture of a row, without the facts of the four alternatives and without the predecessor rule. -/
structure Pict (k : Key) (pt : Nm → P) (Fam : Finset (Finset P)) (p : P) : Prop where
  pic : Pic cup Q k.frame pt Fam
  iso : Iso cup Q Fam (pt H) fun i : Fin 6 => pt (.w 0 i)
  six : 6 ≤ k.K
  live : ∀ i ∈ k.names, pt i ∈ pts Fam
  le_last : ∀ d ∈ pts Fam, d ≤ p
  quota : Quota cup Q (fun (j : Fin k.frame.K) (i : Fin 6) => pt (.w j i)) (pt x) p k.a k.b
  /-- the program's y, yp -/
  ex : k.is .E = true → pt (.ex 0) ∈ starts Fam ∧ pt (.ex 1) ∈ starts Fam
  /-- the program's X0, …, X5 -/
  old : k.on 30 = true → SixIn cup Fam fun i : Fin 6 => pt (.old 0 i)
  det : k.det = 1 ∨ k.det = 2
  chord : k.det = 1 → ∀ d ∈ pts Fam, pt H < d → d < p → cup (pt H) d p
  two : k.det = 2 → Two cup Q Fam (pt H) (fun i : Fin 6 => pt (.w 0 i)) (pt (S (k.K - 1))) (fun i : Fin 6 => pt (.w (k.K - 1) i)) ∧ pt (E (k.K - 1)) = p

namespace Pict

variable (V : Pict cup Q k pt Fam p)

include V

theorem ban : Ban cup Q := V.pic.ban
theorem gen : Gen cup Q k.frame pt := V.pic.gen
theorem rule : FourPointRule cup := V.pic.amb.rule
theorem mem (i : Nm) : pt i ∈ Q := V.gen.mem i

theorem lt {j a b : ℕ} (hj : j < k.K) (hab : a < b) (hb : b < 6) : pt (.w j a) < pt (.w j b) := V.pic.lt hj hab hb

theorem path (j : ℕ) (hj : j < k.K) : Six cup Q fun i : Fin 6 => pt (.w j i) := V.pic.six hj

theorem isSt {j : ℕ} (hj : j < k.K) : IsSt cup Q (pt (S j)) := V.pic.isSt hj
theorem isEn {j : ℕ} (hj : j < k.K) : IsEn cup Q (pt (E j)) := V.pic.isEn hj
theorem isH : IsEn cup Q (pt H) := V.isEn (by have := V.six; omega)

theorem inS {j : ℕ} (hj : j < k.K) : pt (S j) ∈ starts Fam := (V.pic.sel.six ⟨j, hj⟩).start
theorem inE {j : ℕ} (hj : j < k.K) : pt (E j) ∈ ends Fam := (V.pic.sel.six ⟨j, hj⟩).last

theorem inP {j i : ℕ} (hj : j < k.K) (hi : i < 6) : pt (.w j i) ∈ pts Fam := (V.pic.sel.six ⟨j, hj⟩).live ⟨i, hi⟩

theorem posS {s : P} (hs : s ∈ starts Fam) : IsSt cup Q s ∧ 1 ≤ sec cup Q s := stuck_st V.ban V.iso.six V.iso.stuck hs
theorem posE {s : P} (hs : s ∈ ends Fam) : IsEn cup Q s ∧ 1 ≤ (labR cup Q s).2 := stuck_en V.ban V.iso.six V.iso.stuck hs

/-- All points of the later paths lie after `H`. -/
theorem H_lt {j i : ℕ} (h0 : 0 < j) (hj : j < k.K) (hi : i < 6) : pt H < pt (.w j i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have h1 : pt H < pt (.w (j + 1) 0) := V.gen.forced (.w 0 5, .w (j + 1) 0) (by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩))))))
    )
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact h1
  · exact h1.trans (V.lt hj hi0 hi)

theorem start_lt {i j : ℕ} (hij : i < j) (hj : j < k.K) : pt (S i) < pt (S j) := V.pic.start_lt (hij.trans hj) hj hij

theorem end_ne {i j : ℕ} (hi : i < k.K) (hj : j < k.K) (hij : i ≠ j) : pt (E i) ≠ pt (E j) :=
  V.pic.sel.ang.end_ne ⟨i, hi⟩ ⟨j, hj⟩ fun e => hij (Fin.mk.inj_iff.1 e)

theorem le_p {j i : ℕ} (hj : j < k.K) (hi : i < 6) : pt (.w j i) ≤ p := V.le_last _ (V.inP hj hi)

theorem p_end : ∃ m < k.K, pt (E m) = p := by
  obtain ⟨m, h⟩ := V.quota.last
  exact ⟨m, m.2, h⟩

theorem p_mem : p ∈ pts Fam := by
  obtain ⟨m, hm, h⟩ := V.p_end
  exact h ▸ V.inP hm (by norm_num)

theorem p_ends : p ∈ ends Fam := by
  obtain ⟨m, hm, h⟩ := V.p_end
  exact h ▸ V.inE hm

theorem pQ : p ∈ Q := V.pic.sub V.p_mem

theorem lt_p {j i : ℕ} (hj : j < k.K) (hi : i < 5) : pt (.w j i) < p := (V.lt hj hi (by norm_num)).trans_le (V.le_p hj (by norm_num))

theorem Hp : pt H < p := (V.H_lt (j := 1) (i := 0) (by norm_num) (by have := V.six; omega) (by norm_num)).trans (V.lt_p (by have := V.six; omega) (by norm_num))

/-- `last m`: the path `m` ends at `p`. -/
theorem last_iff {m : ℕ} (hm : m < k.K) : Tr (sem cup Q k pt) (last m) ↔ pt (E m) = p := by
  rw [tr_last]
  constructor
  · intro h
    obtain ⟨n, hn, e⟩ := V.p_end
    exact le_antisymm (V.le_p hm (by norm_num)) (e ▸ h n hn)
  · exact fun h i hi => h ▸ V.le_p hi (by norm_num)

theorem last_pos {m : ℕ} (hm : m < k.K) (h : pt (E m) = p) : 0 < m := by
  by_contra h0
  obtain rfl : m = 0 := by omega
  exact V.Hp.ne h

/-- A start lies before the last end. -/
theorem st_lt_p {s : P} (hs : s ∈ starts Fam) : s < p := by
  obtain ⟨D, hD, h1, h2⟩ := mem_starts.1 hs
  obtain ⟨r, hr, hrD⟩ := exists_six V.iso.six hD
  have h3 := h2 (r 0) (hrD ▸ mem_image_of_mem r (mem_univ 0))
  exact (h3.trans_lt (hr.mono (show (0 : Fin 6) < 5 by decide))).trans_le (V.le_last _ (hr.live 5))

omit V in
theorem mem_names {i : Nm} (h : i ∈ k.names) : (∃ j < k.K, ∃ a < 6, i = .w j a) ∨ (k.is .E = true ∧ (i = .ex 0 ∨ i = .ex 1)) ∨
    k.on 30 = true ∧ ∃ a < 6, i = .old 0 a := by
  simp only [Key.names, List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (Base.mem_pathNames h)
  · split_ifs at h with h1
    · exact Or.inr (Or.inl ⟨h1, by simpa using h⟩)
    · simp at h
  · split_ifs at h with h1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      exact Or.inr (Or.inr ⟨h1, a, List.mem_range.1 ha, rfl⟩)
    · simp at h

omit V in
theorem names_w {j i : ℕ} (hj : j < k.K) (hi : i < 6) : Base.Nm.w j i ∈ k.names := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp only [Key.pathNames, Frame.pathNames, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨j, hj, i, by simp; omega, rfl⟩

omit V in
theorem mem_live {i : Nm} : i ∈ k.ctx.live ↔ i ∈ k.names ∧ i ≠ .old 0 5 := by
  simp only [Ctx.live, List.mem_filter, bne_iff_ne]
  exact Iff.rfl

theorem live' {i : Nm} (h : i ∈ k.ctx.live) : pt i ∈ pts Fam := V.live i (mem_live.1 h).1

/-- All other live names lie strictly before the last end. -/
theorem live_lt {i : Nm} (h : i ∈ k.ctx.live) {m : ℕ} (hm : m < k.K) (hp : pt (E m) = p) (hne : i ≠ E m) : pt i < p := by
  obtain ⟨h1, h2⟩ := mem_live.1 h
  rcases mem_names h1 with ⟨j, hj, a, ha, rfl⟩ | ⟨hE, rfl | rfl⟩ | ⟨ho, a, ha, rfl⟩
  · by_cases h5 : a = 5
    · subst h5
      refine lt_of_le_of_ne (V.le_p hj ha) fun e => ?_
      have : j ≠ m := fun e => hne (by rw [e])
      exact V.end_ne hj hm this (e.trans hp.symm)
    · exact V.lt_p hj (by omega)
  · exact V.st_lt_p (V.ex hE).1
  · exact V.st_lt_p (V.ex hE).2
  · have h5 : a ≠ 5 := fun e => h2 (by rw [e])
    exact ((V.old ho).mono (a := ⟨a, ha⟩) (b := 5) (Fin.lt_def.2 (show a < 5 by omega))).trans_le (V.le_last _ ((V.old ho).live 5))

/-! ### Repetitions -/

theorem repS : ∃ j, 0 < j ∧ j < k.K ∧ lab cup Q (pt (S j)) = lab cup Q (pt x) := by
  obtain ⟨j, h1, h2⟩ := V.quota.repS
  exact ⟨j, Nat.pos_of_ne_zero fun e => h1 (by rw [e]; rfl), j.2, h2⟩

theorem repE : ∃ j < k.K, pt (E j) < p ∧ labR cup Q (pt (E j)) = labR cup Q p := by
  obtain ⟨j, h1, h2⟩ := V.quota.repE
  exact ⟨j, j.2, lt_of_le_of_ne (V.le_p j.2 (by norm_num)) h1, h2⟩

/-- "As L(x) repeats, this excludes 11 from every start". -/
theorem two_le {j : ℕ} (hj : j < k.K) : 2 ≤ (lab cup Q (pt (S j))).1 := by
  have key : ∀ j, 0 < j → j < k.K → 2 ≤ (lab cup Q (pt (S j))).1 := fun j h0 hj =>
    Base.not_11' V.ban V.isH (V.mem _) (V.H_lt h0 hj (by norm_num))
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · obtain ⟨i, h0, hi, e⟩ := V.repS
    exact e ▸ key i h0 hi
  · exact key j h0 hj

theorem labS_mem {j : ℕ} (hj : j < k.K) : lab cup Q (pt (S j)) ∈ codes := lab_mem_six V.ban (V.isSt hj) (V.posS (V.inS hj)).2

theorem labE_mem {j : ℕ} (hj : j < k.K) : labR cup Q (pt (E j)) ∈ codes := labR_mem_six V.ban (V.isEn hj) (V.posE (V.inE hj)).2

/-- For two corners also the ends have first digit at least 2. -/
theorem two_le' (h2 : k.det = 2) {j : ℕ} (hj : j < k.K) : 2 ≤ (labR cup Q (pt (E j))).1 := by
  obtain ⟨T, hp⟩ := V.two h2
  have K6 := V.six
  have key : ∀ j < k.K - 1, 2 ≤ (labR cup Q (pt (E j))).1 := fun j hj => by
    have h3 : pt (E j) < pt (S (k.K - 1)) := V.gen.forced (E j, S (k.K - 1)) (List.mem_append_right _ (by
      rw [ite_eq_left h2]
      exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
    exact Base.not_11 V.ban (V.isSt (by omega)) (V.mem _) h3
  by_cases h : j < k.K - 1
  · exact key j h
  · obtain rfl : j = k.K - 1 := by omega
    obtain ⟨i, hi, h1, h4⟩ := V.repE
    have : i ≠ k.K - 1 := fun e => h1.ne (e ▸ hp)
    rw [hp, ← h4]
    exact key i (by omega)

end Pict

/-! ### The clauses -/

variable (V : Pict cup Q k pt Fam p)

include V

theorem arc_ok {j : ℕ} (hj : j < k.K) : All (sem cup Q k pt) (k.ctx.arcC j) := by
  have B := V.ban
  have G := V.gen
  have h6 := V.path j hj
  unfold Ctx.arcC
  simp only [all_append]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [all_flatMap, all_append, all_ite, List.mem_range, all_cons, all_nil, good_cons, good_nil, or_false, and_true]
    refine fun a ha b hb hab => ⟨⟨?_, ?_⟩, fun d hd hbd => ?_⟩
    · exact (tr_I B G (by omega)).2 (Base.Six.rk_all V.rule h6 (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) hab)
    · exact (tr_O B G (by omega)).2 (Base.Six.rkO_all V.rule h6 (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) hab)
    · exact tr_sig.2 (h6.sgn (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) (k := ⟨d, hd⟩) hab hbd)
  · clauses B G
    exact h6.arc.toCc
  · clauses B G
    imps
    exact fun i _ => ⟨(V.isSt hj).two_le B (V.mem i), (V.isEn hj).two_le B (V.mem i)⟩
  · clauses B G
    have h1 := young_st B (V.isSt hj) (V.posS (V.inS hj)).2
    have h2 := young_en B (V.isEn hj) (V.posE (V.inE hj)).2
    exact ⟨h1.1 1, h2.1 1, h1.2.2, h2.2.2⟩

theorem corner_ok : All (sem cup Q k pt) k.ctx.cornerC := by
  have B := V.ban
  have G := V.gen
  have key : ∀ {i j l : Nm}, k.ctx.kn i j = true → k.ctx.kn j l = true → ¬ cup (pt i) (pt j) (pt l) → ¬ sgn cup (pt i) (pt j) (pt l) :=
    fun h1 h2 h => mt (sg_iff (lt_of_kn G h1) (lt_of_kn G h2)).1 h
  unfold Ctx.cornerC
  clauses B G
  refine fun i hi => ⟨fun h1 j hj h2 => key h1 h2 (V.iso.corner _ (V.live' hi) _ (V.live' hj) (lt_of_kn G h1) (lt_of_kn G h2)), fun hd =>
    ⟨fun h1 j hj h2 => ?_, fun h => ?_⟩⟩
  · exact key h1 h2 ((V.two hd).1.cornerY _ (V.live' hi) _ (V.live' hj) (lt_of_kn G h1) (lt_of_kn G h2))
  · rw [Bool.and_eq_true] at h
    exact (sg_iff (lt_of_kn G h.1) (lt_of_kn G h.2)).2 ((V.two hd).1.chord _ (V.live' hi) (lt_of_kn G h.1) (lt_of_kn G h.2))

theorem last_ok : All (sem cup Q k pt) k.ctx.lastC := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.lastC
  simp only [all_append, all_flatMap, all_ite, all_ite', all_cons, all_nil, good_cons, good_nil, good_map, tr_not, tr_lt G, tr_sig, or_false, and_true,
    List.mem_range, imp_or]
  constructor
  · obtain ⟨m, hm, h⟩ := V.p_end
    exact ⟨m, hm, (V.last_iff hm).2 h⟩
  · refine fun m hm i hi hne => ⟨fun h => ?_, fun h1 h => ?_⟩
    · have h := (V.last_iff hm).1 h
      rw [h]
      exact V.live_lt hi hm h hne
    · have h := (V.last_iff hm).1 h
      have h2 := V.live_lt hi hm h hne
      have h3 := lt_of_kn G h1.2.2
      rw [h]
      exact (sg_iff h3 h2).2 (V.chord h1.1 _ (V.live' hi) h3 h2)

theorem pair_ok {i j : ℕ} (hij : i < j) (hj : j < k.K) : All (sem cup Q k pt) (k.ctx.pairC i j) := by
  have B := V.ban
  have G := V.gen
  have hi : i < k.K := hij.trans hj
  have ang := V.pic.sel.ang
  have nij : (⟨i, hi⟩ : Fin k.frame.K) ≠ ⟨j, hj⟩ := fun e => hij.ne (Fin.mk.inj_iff.1 e)
  have orL : ∀ {a b : P} {p q : Prop}, (a = b → p ∨ q) → a < b ∨ b < a ∨ p ∨ q := fun {a b p q} h => by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr (h h1))
    · exact Or.inr (Or.inl h1)
  unfold Ctx.pairC
  simp only [all_append, all_flatMap, all_cons, all_nil, and_true]
  refine ⟨⟨⟨?_, fun n hn => ⟨?_, ?_⟩⟩, fun r hr => ⟨?_, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · clauses B G
    exact lt_or_gt_of_ne (V.end_ne hi hj hij.ne)
  · have hn := mem_five hn
    split_ifs with h
    · simp only [good_cons, good_nil, tr_not, tr_lt G, tr_I B G hn.1, tr_O B G (show 1 ≤ 5 - n by omega), or_false, imp_or]
      intro h1 h2 h3
      have := Base.overlap_lt B (V.pic.arc hi) (V.pic.arc hj) h1 (by omega) (by omega)
      omega
    · simp only [good_cons, good_nil, tr_not, tr_lt G, tr_I B G hn.1, or_false, imp_or]
      intro h1 h2 h3
      have := Base.overlap_lt B (V.pic.arc hi) (V.pic.arc hj) h1 (by omega) (one_le_rkO (V.mem _) (V.mem _) h3)
      omega
  · have hn := mem_five hn
    simp only [good_cons, good_nil, tr_not, tr_lt G, tr_I B G hn.1, tr_O B G (show 1 ≤ 6 - n by omega), or_false, imp_or]
    intro _ h2 h3
    have := Base.overlap_gt B (V.pic.arc hi) (V.pic.arc hj) (by omega) (by omega)
    omega
  · have hr := mem_four hr
    clauses B G
    exact orL fun h => not_and_or.1 (V.pic.cross hi hj hij.ne hr.1 hr.2 h)
  · have hr := mem_four hr
    clauses B G
    exact orL fun h => lt_or_gt_of_ne (ang.out_ne nij (a := ⟨r, by omega⟩) (b := ⟨r + 1, by omega⟩) rfl h)
  · have hr := mem_four hr
    clauses B G
    exact orL fun h => lt_or_gt_of_ne (ang.in_ne nij (a := ⟨r - 1, by omega⟩) (b := ⟨r, by omega⟩) (by simp only; omega) h)
  · clauses B G
    imps
    exact V.pic.first_lt hi hj hij
  · clauses B G
    imps
    exact V.pic.last_lt hi hj
  · clauses B G
    imps
    exact fun h1 h2 => V.pic.last_lt hj hi h2 h1

/-! ### Labels -/

omit V in
theorem tr_seen {r : Bool} {t : ℕ × ℕ} : Tr (sem cup Q k pt) (k.ctx.seen r t) ↔ ∃ j < k.K, lb cup Q r (pt (tip r j)) = t := by
  unfold Ctx.seen
  rw [sem_any]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
    exact ⟨j, hj, tr_tagb.1 h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨_, ⟨j, hj, rfl⟩, tr_tagb.2 h⟩

omit V in
theorem count_ok (B : Ban cup Q) (G : Gen cup Q k.frame pt) (r : Bool) {n : ℕ} (hc : ∀ j < k.K, lb cup Q r (pt (tip r j)) ∈ codes)
    (h11 : r = false ∨ k.det = 2 → ∀ j < k.K, 2 ≤ (lb cup Q r (pt (tip r j))).1)
    (hn : #(univ.image fun j : Fin k.K => lb cup Q r (pt (tip r j))) = n) : All (sem cup Q k pt) (k.ctx.countC r n) := by
  classical
  have nd : codes.Nodup := by decide
  have c6 : codes.length = 6 := rfl
  have mem : ∀ {t}, t ∈ (univ.image fun j : Fin k.K => lb cup Q r (pt (tip r j))) ↔ ∃ j < k.K, lb cup Q r (pt (tip r j)) = t := fun {t} => by
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => ⟨j, j.2, h⟩, fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, h⟩⟩
  unfold Ctx.countC
  simp only [all_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [all_flatMap, all_append, all_ite, all_cons, all_nil, good_map, good_cons, good_nil, tr_not, tr_tagb, or_false, and_true, List.mem_range]
    refine fun j hj => ⟨⟨_, hc j hj, rfl⟩, fun h e => ?_⟩
    have := h11 h j hj
    rw [e] at this
    norm_num at this
  · rw [all_flatMap]
    exact fun t _ => def_ok _
  · simp only [all_flatMap, all_ite', all_cons, all_nil, good_cons, good_nil, tr_not, tr_tagb, tr_lt G, or_false, and_true, imp_or]
    intro t _ u _ v _ _ h1 h2 h3
    cases r
    · exact (tr_I B G (by norm_num)).2 (three_le_rk_of_lab B.rule (G.mem _) (G.mem _) h3 (h1.trans h2.symm))
    · exact (tr_O B G (by norm_num)).2 (three_le_rkO_of_labR B.rule (G.mem _) (G.mem _) h3 (h1.trans h2.symm))
  · simp only [all_map, good_map, tr_not, tr_seen, List.mem_sublistsLen]
    intro s hs
    by_contra! h
    have h1 : s.toFinset ⊆ univ.image fun j : Fin k.K => lb cup Q r (pt (tip r j)) := fun t ht => mem.2 (h t (List.mem_toFinset.1 ht))
    have h2 := card_le_card h1
    rw [List.toFinset_card_of_nodup (nd.sublist hs.1), hs.2, hn] at h2
    omega
  · simp only [all_map, good_map, tr_seen, List.mem_sublistsLen]
    intro s hs
    by_contra! h
    have h1 : Disjoint s.toFinset (univ.image fun j : Fin k.K => lb cup Q r (pt (tip r j))) := disjoint_left.2 fun t ht ht' => by
      obtain ⟨j, hj, e⟩ := mem.1 ht'
      exact h t (List.mem_toFinset.1 ht) j hj e
    have h2 : s.toFinset ∪ (univ.image fun j : Fin k.K => lb cup Q r (pt (tip r j))) ⊆ codes.toFinset := by
      refine union_subset (fun t ht => List.mem_toFinset.2 (hs.1.subset (List.mem_toFinset.1 ht))) fun t ht => ?_
      obtain ⟨j, hj, e⟩ := mem.1 ht
      exact List.mem_toFinset.2 (e ▸ hc j hj)
    have h3 := card_le_card h2
    rw [card_union_of_disjoint h1, List.toFinset_card_of_nodup (nd.sublist hs.1), hs.2, hn, List.toFinset_card_of_nodup nd, c6] at h3
    omega

theorem rep_ok : All (sem cup Q k pt) k.ctx.repC := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.repC
  simp only [all_flatMap, all_append, all_map, all_cons, all_nil, good_append, good_cons, good_nil, good_map, tr_not, tr_tag, tr_tag', or_false, and_true,
    List.mem_range, mem_rg, List.mem_filter, bne_iff_ne, or_assoc]
  imps
  refine fun t _ => ⟨fun h => ?_, fun m hm h h1 => ?_⟩
  · obtain ⟨j, h0, hj, e⟩ := V.repS
    exact ⟨j, ⟨h0, hj⟩, e.trans h⟩
  · have h := (V.last_iff hm).1 h
    obtain ⟨j, hj, h2, e⟩ := V.repE
    exact ⟨j, ⟨hj, fun e => h2.ne (e ▸ h)⟩, e.trans (h ▸ h1)⟩

theorem base_ok : All (sem cup Q k pt) k.ctx.base := by
  have B := V.ban
  have G := V.gen
  unfold Ctx.base
  simp only [all_append]
  refine ⟨⟨⟨⟨⟨⟨⟨gen_ok V.pic.amb G, ?_⟩, corner_ok V⟩, last_ok V⟩, ?_⟩, ?_⟩, ?_⟩, rep_ok V⟩
  · rw [all_flatMap]
    exact fun j hj => arc_ok V (List.mem_range.1 hj)
  · simp only [all_flatMap, all_ite]
    exact fun i _ j hj hij => pair_ok V hij (List.mem_range.1 hj)
  · exact count_ok B G false (fun j hj => V.labS_mem hj) (fun _ j hj => V.two_le hj) V.quota.numS
  · exact count_ok B G true (fun j hj => V.labE_mem hj) (fun h j hj => V.two_le' (h.resolve_left (by simp)) hj) V.quota.numE

end Heptagon.Cover21.Isolated
