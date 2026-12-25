/- Origin: after A. Uyar and C. Rey Gonzalez (MIT), published/ES7/TRead.lean; abstract version (signs with the four-point rule instead of points of the plane). -/
module

public import GenT
public import ES7.SymGood
public import Heptagon.Signed44.Count
public import Heptagon.Signed44.Missing

/-! # Every terminal board satisfies the formula of T24 (`GenT.lean`)

Meaning of the atoms and literals on a `Board` of Uyar, and the clause families one by one. The geometric
content is in Uyar's `BoardRules`, `Labels` and `BoardLogic` (MIT); the layout of the proofs follows
`SelRead`, `SelFirst` and `SelRealise` of Rey González (MIT). This file is new in the port: Uyar's own
`TerminalModel` proves the same from a list of instructions that is not part of his source. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace ES7A.TGood
open GenT Sym
variable (D : Board) {i j k l r x y : ℕ} {b : Bool}

def val : Atom → Prop
  | .tru => True
  | .occupied i => D.used i
  | .count i k => D.count i k
  | .before i j => D.earlier i j
  | .live i j => D.live i j
  | .turn i j k => D.T i j k
  | .last i => D.lastAt i
  | .incoming c i j r => D.I c i j (r-1)
  | .label i j x y => D.label i j (x-1) (y-1)
  | .outgoing c i j r => D.O c i j (r-1)
  | .pred c i j k r => D.pred c i j k (r-1)
  | .four c i j k => D.A c i j k
  | .ends c i k => D.E c i k

theorem rT : reads (val D) T := by change val D .tru; simp [val]
theorem rF : ¬ reads (val D) F := by unfold F; rw [rNeg]; exact not_not.mpr (rT D)
theorem addG (c : List GenT.L) : Good (val D) (add c) ↔ Holds (val D) c :=
  Good.filtered (val D) (rT D) (rF D) c

theorem notF {l : GenT.L} (h : reads (val D) l) : isF l = false := by
  simp only [isF,beq_eq_false_iff_ne]
  rintro rfl
  exact rF D h

theorem isFno {l : GenT.L} (h : isF l = true) : ¬ reads (val D) l := by
  rw [beq_iff_eq.mp h]; exact rF D

theorem hMap {α : Type} (s : List α) (f : α → GenT.L) :
    Holds (val D) (s.map f) ↔ ∃ x ∈ s, reads (val D) (f x) := by
  constructor
  · rintro ⟨a,ha,va⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,hx,va⟩
  rintro ⟨x,hx,v⟩
  exact ⟨_,List.mem_map_of_mem hx,v⟩

/-! ### Shapes -/

theorem shEq (hi : i < 35) (hx : x < 4) : sh i x = column i x :=
  (show ∀ i : Fin 35, ∀ x : Fin 4, sh i x = column i x by decide +kernel) ⟨i,hi⟩ ⟨x,hx⟩

theorem colLe (hi : i < 35) (hx : x < 4) : column i x ≤ 3 :=
  (show ∀ i : Fin 35, ∀ x : Fin 4, column i x ≤ 3 by decide +kernel) ⟨i,hi⟩ ⟨x,hx⟩

/-! ### Order and live pairs -/

theorem lne (g : D.live i j) : i ≠ j := by rintro rfl; exact D.notSelf _ g

theorem force (hi : D.active i) (hj : D.active j) (ij : i < j) (f : fixed i j = true) :
    D.earlier i j := by
  refine D.forced i j (decide_eq_true ⟨ij,?_⟩) hi hj
  simp only [fixed,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at f
  by_cases lj : 35 ≤ j
  · exact .inl lj
  have f := f.resolve_left lj
  have h : ∀ x < 4, column i x ≤ column j x := fun x hx => by
    have := f x hx
    rwa [shEq (by omega) hx,shEq (by omega) hx] at this
  exact .inr ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

theorem rOrd (hi : D.active i) (hj : D.active j) (ne : i ≠ j) :
    reads (val D) (ord i j) ↔ D.earlier i j := by
  unfold ord
  split
  next ij =>
    split
    next f => exact iff_of_true (rT D) (force D hi hj ij f)
    exact Iff.rfl
  next ij =>
    have ji : j < i := by omega
    split
    next f => exact iff_of_false (rF D) (lt_asymm (force D hj hi ji f))
    rw [rNeg]
    change ¬ D.earlier j i ↔ _
    exact ⟨D.reverse_lt hj hi ne.symm,fun h g => lt_asymm h g⟩

theorem ordOk (g : D.live i j) : isF (ord i j) = false :=
  notF D ((rOrd D g.1 g.2.1 (lne D g)).mpr g.2.2)

theorem rLive : reads (val D) (GenT.live i j) ↔ D.live i j := by
  unfold GenT.live
  split
  next f => exact iff_of_false (rF D) fun g => by simp [ordOk D g] at f
  exact Iff.rfl

theorem tabL (t : Tabs) (i : ℕ) (lj : j < B) : t.L i j = GenT.live i j := by
  rw [Tabs.L,Memo.get_eq]
  unfold B at *
  congr 1 <;> omega
theorem tabA (t : Tabs) (i : ℕ) (lj : j < B) : t.A i j = allowed i j := by
  rw [Tabs.A,Memo.get_eq]
  unfold B at *
  congr 1 <;> omega

theorem small (h : i < 39) : i < B := h.trans (by decide)

theorem rL (t : Tabs) (i : ℕ) (lj : j < 39) : reads (val D) (t.L i j) ↔ D.live i j := by
  rw [tabL t i (small lj),rLive]

theorem rTurn (i j k : ℕ) : reads (val D) (GenT.turn i j k) ↔ D.T i j k := by
  have s12 : ∀ i j k, D.T i j k = D.T j i k := fun i j k => by
    rw [D.raw_eq,D.raw_eq]; exact D.raw12 i j k
  have s23 : ∀ i j k, D.T i j k = D.T i k j := fun i j k => by
    rw [D.raw_eq,D.raw_eq]; exact D.raw23 i j k
  have e1 : D.T j i k = D.T i j k := s12 _ _ _
  have e2 : D.T i k j = D.T i j k := s23 _ _ _
  have e3 : D.T k i j = D.T i j k := (s12 _ _ _).trans e2
  have e4 : D.T j k i = D.T i j k := (s23 _ _ _).trans e1
  have e5 : D.T k j i = D.T i j k := (s12 _ _ _).trans e4
  by_cases a : i < j <;> by_cases b : k < i <;> by_cases c : k < j <;>
    simp only [GenT.turn,sort3,a,b,c,ite_true,ite_false,Sym.rPos,val,e1,e2,e3,e4,e5]

theorem rSign (b : Bool) (i j k : ℕ) :
    reads (val D) ((GenT.turn i j k).col b) ↔ D.sign b i j k := by
  rw [Sym.rCol]
  cases b <;> simp [Board.sign,rTurn]

theorem rActive (hi : i < 39) : reads (val D) (GenT.active i) ↔ D.active i := by
  unfold GenT.active
  split
  next h => exact ⟨.inl,fun a => D.low a h⟩
  next h => exact iff_of_true (rT D) (.inr ⟨by omega,hi⟩)

/-! ### Labels and thresholds -/

theorem inDomain (lab : D.label i j x y) : (x+1,y+1) ∈ domain i j := by
  obtain ⟨hx,hy,src,dst⟩ := D.valid i j x y lab
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y+1,List.mem_filter.mpr
    ⟨mem_upto.mpr ⟨by omega,?_⟩,?_⟩,rfl⟩⟩
  · split
    next lj => have := dst lj; rw [shEq lj hx]; omega
    omega
  · by_cases li : i < 35
    · have := src li
      simp only [li,decide_true,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not,shEq li hx]
      omega
    simp [li]

theorem inAllowed (lab : D.label i j x y) : (x+1,y+1) ∈ allowed i j := by
  simpa [allowed,ordOk D lab.1.1] using inDomain D lab

theorem bounds (m : (x,y) ∈ allowed i j) : 1 ≤ x ∧ x ≤ 4 ∧ 1 ≤ y ∧ y ≤ 4 := by
  unfold allowed at m
  split at m
  · simp at m
  obtain ⟨a,ha,m⟩ := List.mem_flatMap.mp m
  obtain ⟨c,hc,e⟩ := List.mem_map.mp m
  have a4 := List.mem_range.mp ha
  have cr := mem_upto.mp (List.mem_filter.mp hc).1
  cases e
  split at cr
  next lj => have := colLe lj a4; rw [shEq lj a4] at cr; omega
  omega

theorem coordIn (b : Bool) (u : D.label i j x y) :
    (if b then x else y) + 1 ∈ coords b (allowed i j) :=
  List.mem_map.mpr ⟨_,inAllowed D u,by cases b <;> rfl⟩

theorem rankLt (b : Bool) (u : D.label i j x y) : (if b then x else y) < 4 := by
  have v := D.valid _ _ _ _ u
  cases b
  · exact v.2.1
  exact v.1

theorem rAux (b : Bool) (i j n r : ℕ) (pr : 1 ≤ r) (ln : 5 ≤ n+r) :
    reads (val D) (incAux b i j (coords b (allowed i j)) n r) ↔ D.I b i j (r-1) := by
  induction n generalizing r with
  | zero =>
    rw [incAux]
    refine iff_of_false (rF D) fun u => ?_
    obtain ⟨x,_,y,_,lab⟩ := D.hasLabel _ _ u.1
    have := (D.rank_iff b _ _ _ _ _ lab).mp u
    have := rankLt D b lab
    omega
  | succ n ih =>
    rw [incAux]
    split
    next all =>
      refine iff_of_false (rF D) fun u => ?_
      obtain ⟨x,_,y,_,lab⟩ := D.hasLabel _ _ u.1
      have lo := (D.rank_iff b _ _ _ _ _ lab).mp u
      have hi := of_decide_eq_true (List.all_eq_true.mp all _ (coordIn D b lab))
      omega
    split
    next all =>
      rw [rLive]
      refine ⟨fun g => ?_,fun u => u.1⟩
      obtain ⟨x,_,y,_,lab⟩ := D.hasLabel _ _ g
      have lo := of_decide_eq_true (List.all_eq_true.mp all _ (coordIn D b lab))
      exact (D.rank_iff b _ _ _ _ _ lab).mpr (by omega)
    split
    next absent =>
      rw [ih _ (by omega) (by omega),Nat.add_sub_cancel]
      constructor <;> intro u <;> obtain ⟨x,_,y,_,lab⟩ := D.hasLabel _ _ u.1 <;>
        apply (D.rank_iff b _ _ _ _ _ lab).mpr <;> have lo := (D.rank_iff b _ _ _ _ _ lab).mp u
      · omega
      have ne : (if b then x else y) + 1 ≠ r := by
        intro eq
        have a := coordIn D b lab
        rw [eq] at a
        simp at absent
        exact absent a
      omega
    exact Iff.rfl

theorem tabI (t : Tabs) (b : Bool) (li : i < B) (lj : j < B) (lr : r < 8) :
    t.I b i j r = incP b i j r := by
  rw [Tabs.I,Memo.get_eq]
  unfold B at li lj
  unfold incKey B
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> congr 1 <;>
    first | omega | (simp only [beq_iff_eq,beq_eq_false_iff_ne]; omega)

theorem rI (t : Tabs) (b : Bool) (li : i < 39) (lj : j < 39) (pr : 1 ≤ r) (lr : r < 8) :
    reads (val D) (t.I b i j r) ↔ D.I b i j (r-1) := by
  rw [tabI t b (small li) (small lj) lr,incP]
  exact rAux D b i j _ _ pr (by omega)

theorem rS (t : Tabs) (b : Bool) (li : i < 39) (lj : j < 39) (lr : r < 7) :
    reads (val D) (t.I b i j (r+1)) ↔ D.I b i j r := by
  rw [rI D t b li lj (by omega) (by omega),Nat.add_sub_cancel]

theorem rO (t : Tabs) (b : Bool) (i : ℕ) (lj : j < 39) (pr : 1 ≤ r) (lr : r ≤ 5) :
    reads (val D) (t.O b i j r) ↔ D.O b i j (r-1) := by
  unfold Tabs.O
  split
  next e => subst e; rw [rL D t i lj]; exact ⟨D.baseO b i j,fun h => h.1⟩
  split
  next h =>
    refine iff_of_false (rF D) fun o => ?_
    rcases h with h | h
    · have e : r = 5 := by omega
      subst e
      exact D.topO b i j o
    exact isFno D h ((rL D t i lj).mpr o.1)
  exact Iff.rfl

/-! ### Occupied names -/

theorem rCnt (i k : ℕ) : reads (val D) (cnt i k) ↔ D.count i k := by
  unfold cnt
  split
  next z => subst z; exact iff_of_true (rT D) (D.count0 i)
  split
  · exact Iff.rfl
  next h => exact iff_of_false (rF D) fun u => D.countHigh i k (decide_eq_true (by omega)) u

theorem rUsed (hi : i < 35) : reads (val D) (GenT.active i) ↔ D.used i := by
  simp [GenT.active,hi,val]

theorem rowBlock (hi : i < 35) (pk : 1 ≤ k) : Good (val D) (bRow i k) := by
  obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  unfold bRow
  simp only [Good.append,Good.branch,Good.decl,Good.empty,implies_true,and_self,true_and,addG,
    hCons,hNil,or_false,rNeg,rCnt D,rUsed D hi,Nat.add_sub_cancel]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact imp_iff_not_or.mp (D.growCount i (k+1))
  · exact imp_iff_not_or.mp fun h => imp_iff_not_or.mp fun u => D.incCount i k h u
  · exact imp_iff_not_or.mp fun h => .inr (D.prevCount i k h)
  · exact imp_iff_not_or.mp fun h => or_iff_not_imp_right.mpr fun u => D.sameCount i (k+1) h u

theorem activeBlock : Good (val D) bActive := by
  have de : Good (val D) (core.map fun i => Ev.decl (.occupied i)) := by simp [Good]
  unfold bActive
  simp only [Good.append,de,addG,hCons,hNil,or_false,true_and,rNeg,rCnt,Good.flat,
    rUsed D (by decide : 0 < 35),rUsed D (by decide : 1 < 35),rUsed D (by decide : 2 < 35),
    rUsed D (by decide : 3 < 35)]
  refine ⟨⟨⟨⟨⟨D.init0,D.init1⟩,?_⟩,?_⟩,D.total⟩,D.excess⟩
  · by_contra h
    rw [not_or] at h
    exact D.init2 h.1 h.2
  · exact fun i hi k hk => rowBlock D (List.mem_range.mp hi) (mem_upto.mp hk).1

/-! ### Order and transitivity -/

theorem liveOne (li : i < 39) (lj : j < 39) (ne : i ≠ j) : Good (val D) (bLive1 i j) := by
  unfold bLive1
  dsimp only
  split
  · exact Good.empty _
  have rg : reads (val D) (pos (.live i j)) ↔ D.live i j := Iff.rfl
  simp only [Good.append,Good.decl,true_and,addG,hCons,hNil,or_false,rNeg,rg,
    rActive D li,rActive D lj]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · exact imp_iff_not_or.mp fun g => g.1
  · exact imp_iff_not_or.mp fun g => g.2.1
  · exact imp_iff_not_or.mp fun g => (rOrd D g.1 g.2.1 ne).mpr g.2.2
  · exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun b =>
      imp_iff_not_or.mp fun o => ⟨a,b,(rOrd D a b ne).mp o⟩
  split
  next none =>
    simp only [addG,hCons,hNil,or_false,rNeg,rg]
    intro g
    obtain ⟨x,_,y,_,lab⟩ := D.hasLabel _ _ g
    have := inAllowed D lab
    simp [List.isEmpty_iff.mp none] at this
  exact Good.empty _

theorem liveBlock (ij : i < j) (lj : j < 39) : Good (val D) (bLive i j) := by
  have li := ij.trans lj
  unfold bLive
  rw [Good.append,Good.append]
  exact ⟨⟨by split <;> simp,liveOne D li lj ij.ne⟩,liveOne D lj li ij.ne'⟩

theorem permIn {g : List ℕ} {n : ℕ} (hg : ∀ i ∈ g, i < n) (q : (i,j,l) ∈ perms3 g) :
    i < n ∧ j < n ∧ l < n := by
  unfold perms3 at q
  split at q
  next a b c =>
    have la := hg a (by simp)
    have lb := hg b (by simp)
    have lc := hg c (by simp)
    simp at q
    rcases q with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨by assumption,by assumption,by assumption⟩
  simp at q

theorem comboIn {n : ℕ} {g : List ℕ} (hg : g ∈ combs n names) : ∀ i ∈ g, i < 39 :=
  fun _ hi => List.mem_range.mp ((combo hg).2.subset hi)

theorem turnBlock (t : Tabs) (g : List ℕ) (hg : g ∈ combs 3 names) :
    Good (val D) (bTurn t g) := by
  unfold bTurn
  rw [Good.append,Good.flat]
  refine ⟨by split <;> simp,?_⟩
  rintro ⟨i,j,l⟩ q
  obtain ⟨_,lj,ll⟩ := permIn (comboIn hg) q
  dsimp only
  split
  · exact Good.empty _
  simp only [addG,hCons,hNil,rNeg,rL D t _ lj,rL D t _ ll,or_false]
  exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun b => D.trans _ _ _ a b

/-! ### The last point and the four points after it -/

theorem orderedUpto (a b : ℕ) : (upto a b).Pairwise (· < ·) := by
  rw [upto,List.pairwise_map]
  exact List.pairwise_lt_range.imp (by intro i j ij; omega)

theorem tailBlock : Good (val D) bTail := by
  unfold bTail
  rw [Good.flat]
  intro g hg
  obtain ⟨len,sub⟩ := combo hg
  match g, len with
  | [i,j,k], _ =>
    have s := (orderedUpto 35 39).sublist sub
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at s
    have a := (mem_upto.mp (sub.subset (by simp : i ∈ [i,j,k]))).1
    have c := (mem_upto.mp (sub.subset (by simp : k ∈ [i,j,k]))).2
    simp only [addG,hCons,hNil,or_false,rTurn]
    exact D.tailT i j k (decide_eq_true ⟨a,s.1.1,s.2.1,c⟩)

theorem lastBlock (t : Tabs) (hi : i < 35) : Good (val D) (bLast t i) := by
  have rl : reads (val D) (pos (.last i)) ↔ D.lastAt i := Iff.rfl
  unfold bLast
  simp only [Good.append,Good.flat,Good.decl,true_and]
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [addG,hCons,hNil,rNeg,or_false,rl,rUsed D hi]
    exact imp_iff_not_or.mp (D.endLive i)
  · intro j hj
    have lj : j < 35 := List.mem_range.mp hj
    split
    · simp only [addG,hCons,hNil,rNeg,or_false,rl,rL D t i (by omega : j < 39)]
      exact imp_iff_not_or.mp fun h g => D.endNo i j (decide_eq_true lj) h g
    exact Good.empty _
  · intro g hg
    obtain ⟨len,sub⟩ := combo hg
    match g, len with
    | [j,k], _ =>
      have s := (orderedUpto 35 39).sublist sub
      simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq] at s
      have a := (mem_upto.mp (sub.subset (by simp : j ∈ [j,k]))).1
      have c := (mem_upto.mp (sub.subset (by simp : k ∈ [j,k]))).2
      simp only [addG,hCons,hNil,rNeg,or_false,rl,rTurn]
      exact imp_iff_not_or.mp (D.lastT i j k (decide_eq_true ⟨a,s.1,c⟩))

theorem someLastBlock : Good (val D) bSomeLast := by
  obtain ⟨i,li,h⟩ := D.existsLast
  rw [bSomeLast,addG,hMap]
  exact ⟨i,List.mem_range.mpr li,h⟩

/-! ### Incoming ranks and labels -/

theorem isVarGood (l : GenT.L) : Good (val D) (isVar l) := by
  unfold isVar; split <;> simp

theorem rLab (_hx : 1 ≤ x) (_hy : 1 ≤ y) : reads (val D) (pos (.label i j x y)) ↔
    D.label i j (x-1) (y-1) := Iff.rfl

theorem labelBlock (t : Tabs) (li : i < 39) (lj : j < 39) (m : (x,y) ∈ allowed i j) :
    Good (val D) (bLabel t i j x y) := by
  obtain ⟨x1,x4,y1,y4⟩ := bounds m
  unfold bLabel
  simp only [Good.append,Good.decl,true_and,addG,hCons,hNil,or_false,rNeg,rLab D x1 y1,
    rI D t true li lj x1 (by omega),rI D t false li lj y1 (by omega),
    rS D t true li lj (show x < 7 by omega),rS D t false li lj (show y < 7 by omega)]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · exact imp_iff_not_or.mp (D.lX _ _ _ _)
  · exact imp_iff_not_or.mp (D.lY _ _ _ _)
  · refine imp_iff_not_or.mp fun h => ?_
    have := D.lNX _ _ _ _ h
    rwa [show x-1+1 = x by omega] at this
  · refine imp_iff_not_or.mp fun h => ?_
    have := D.lNY _ _ _ _ h
    rwa [show y-1+1 = y by omega] at this

theorem incBlock (t : Tabs) (li : i < 39) (lj : j < 39) : Good (val D) (bInc t i j) := by
  unfold bInc
  dsimp only
  rw [Good.append,Good.append,Good.flat,Good.flat,tabA t i (small lj)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c _
    rw [Good.flat]
    intro r hr
    have range := mem_upto.mp (List.mem_reverse.mp hr)
    rw [Good.append]
    constructor
    · split
      · apply isVarGood
      exact Good.empty _
    split
    · simp only [addG,hCons,hNil,or_false,rNeg,rS D t c li lj (show r < 7 by omega),
        rI D t c li lj range.1 (by omega)]
      apply imp_iff_not_or.mp
      intro q
      exact D.downI c i j (r-1) (by rw [show r-1+1 = r by omega]; exact q)
    exact Good.empty _
  · rintro ⟨x,y⟩ m
    exact labelBlock D t li lj m
  split
  · exact Good.empty _
  rw [addG,hCons,rNeg,rL D t i lj,hMap]
  apply imp_iff_not_or.mp
  intro g
  obtain ⟨x,_,y,_,lab⟩ := D.hasLabel _ _ g
  exact ⟨_,inAllowed D lab,lab⟩

theorem cornerBlock (t : Tabs) (hj : j < 35) : Good (val D) (bCorner t j) := by
  unfold bCorner
  rw [Good.flat]
  intro x hx
  have hx := List.mem_range.mp hx
  by_cases drop : (if x < 3 then sh j (x+1) else 0) < sh j x
  · rw [ite_eq_left drop,addG,hCons,rNeg,rUsed D hj,hMap]
    apply imp_iff_not_or.mp
    intro u
    have pos : 0 < sh j x := by omega
    have e := shEq hj hx
    obtain ⟨i,li,lab⟩ := D.corner j x (sh j x - 1) (decide_eq_true ⟨hj,hx,by omega,fun h => by
      rw [ite_eq_left (by omega : x < 3),shEq hj h] at drop; omega⟩) u
    have m := inAllowed D lab
    rw [show sh j x - 1 + 1 = sh j x by omega] at m
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,lab⟩
    simp [lne D lab.1.1,tabA t i (small (by omega : j < 39)),m]
  rw [ite_eq_right drop]
  exact Good.empty _

/-! ### Outgoing ranks -/

theorem outBlock (t : Tabs) (c : Bool) (li : i < 39) (lj : j < 39) : Good (val D) (bOut t c i j) := by
  unfold bOut
  rw [Good.flat]
  intro r hr
  have br := mem_upto.mp hr
  rw [Good.append,Good.append]
  refine ⟨⟨by split <;> simp,?_⟩,?_⟩
  · simp only [addG,hCons,hNil,or_false,rNeg,rO D t c i lj (by omega : 1 ≤ r) (by omega),
      rO D t c i lj (by omega : 1 ≤ r-1) (by omega)]
    apply imp_iff_not_or.mp
    intro h
    exact D.downO c i j (r-1-1) (by rw [show r-1-1+1 = r-1 by omega]; exact h)
  · simp only [addG,hCons,hNil,or_false,rNeg,rO D t c i lj (by omega : 1 ≤ r) (by omega),
      rI D t c li lj (by omega : 1 ≤ 6-r) (by omega)]
    apply imp_iff_not_or.mp
    intro h g
    exact D.limit c i j (6-r-1) (r-1) (decide_eq_true (by omega)) g h

/-! ### Growth and predecessors -/

theorem growBlock (t : Tabs) (li : i < 39) (lj : j < 39) (lk : k < 39) :
    Good (val D) (bGrow t i j k) := by
  rw [bGrow,Good.flat]
  intro c _
  dsimp only
  rw [Good.flat]
  intro r hr
  have br := mem_upto.mp hr
  rw [Good.append,Good.append,Good.append]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · simp only [addG,hCons,hNil,rNeg,or_false,rSign D,rL D t _ lk,
      rI D t c li lj br.1 (by omega),rS D t c lj lk (show r < 7 by omega)]
    refine imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun m => ?_
    have := D.growI c i j k (r-1) a g m
    rwa [show r-1+1 = r by omega] at this
  · simp only [addG,hCons,hNil,rNeg,or_false,rSign D,rL D t _ lj,
      rO D t c j lk br.1 (by omega),rO D t c i lj (show 1 ≤ r+1 by omega) (by omega),Nat.add_sub_cancel]
    refine imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun m => ?_
    have := D.growO c i j k (r-1) a g m
    rwa [show r-1+1 = r by omega] at this
  · split
    · simp only [Good.append,addG,hCons,hNil,rNeg,or_false,rSign D,rL D t _ lk,rL D t _ lj,
        rI D t c li lj br.1 (by omega),rI D t c li lk br.1 (by omega),
        rI D t (!c) li lk br.1 (by omega),rI D t (!c) li lj br.1 (by omega)]
      constructor
      · exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun m =>
          D.raiseI c i j k (r-1) a g m
      · exact imp_iff_not_or.mp fun a => imp_iff_not_or.mp fun g => imp_iff_not_or.mp fun h =>
          imp_iff_not_or.mp fun m => D.lowerI (!c) i j k (r-1) a g h (by rwa [Bool.not_not])
    exact Good.empty _
  · split
    · have rw' : reads (val D) (pos (.pred c i j k r)) ↔ D.pred c i j k (r-1) := Iff.rfl
      simp only [Good.append,Good.decl,true_and,addG,hCons,hNil,rNeg,or_false,rw',rSign D,
        rL D t _ lk,rI D t c li lj br.1 (by omega)]
      exact ⟨⟨imp_iff_not_or.mp (D.pI c i j k (r-1)),imp_iff_not_or.mp (D.pT c i j k (r-1))⟩,
        imp_iff_not_or.mp (D.pL c i j k (r-1))⟩
    exact Good.empty _

theorem predBlock (t : Tabs) (c : Bool) (hj : j < 35) (hk : k < 35) :
    Good (val D) (bPred t c j k) := by
  unfold bPred
  split
  · exact Good.empty _
  rw [Good.flat]
  intro r hr
  have br := mem_upto.mp hr
  rw [addG,hCons,rNeg,hMap,rS D t c (by omega) (by omega) (show r < 7 by omega)]
  apply imp_iff_not_or.mp
  intro u
  obtain ⟨i,hi,p⟩ := D.hasPred c j k (r-1) (decide_eq_true hj)
    (by rw [show r-1+1 = r by omega]; exact u)
  have g := p.1.1
  have h := p.2.1
  have gh := D.trans _ _ _ g h
  refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,p⟩
  have n1 := notF D ((rL D t i (by omega : j < 39)).mpr g)
  have n2 := notF D ((rL D t j (by omega : k < 39)).mpr h)
  have n3 := notF D ((rL D t i (by omega : k < 39)).mpr gh)
  have n4 := notF D ((rI D t c (by omega) (by omega) br.1 (by omega)).mpr p.1)
  simp [lne D g,lne D gh,isTriple,n1,n2,n3,n4]

/-! ### Paths and four points -/

theorem pathsBlock (t : Tabs) (lj : j < 39) (lk : k < 39) (i : ℕ) :
    Good (val D) (bPaths t i j k) := by
  rw [bPaths,Good.flat]
  intro c _
  have r4 : reads (val D) (pos (.four c i j k)) ↔ D.A c i j k := Iff.rfl
  have r5 : reads (val D) (pos (.ends c i k)) ↔ D.E c i k := Iff.rfl
  simp only [Good.append,Good.decl,true_and,and_true,addG,hCons,hNil,rNeg,r4,r5,or_false,
    rL D t _ lj,rI D t c lj lk (by decide : 1 ≤ 3) (by decide),rSign D,← imp_iff_not_or]
  exact ⟨⟨⟨D.fourLive c i j k,D.fourI c i j k⟩,D.fourT c i j k⟩,D.fourE c i j k⟩

theorem packetBlock (t : Tabs) (i : ℕ) (lj : j < 39) (lk : k < 39) (ll : l < 39) :
    Good (val D) (bPacket t i j k l) := by
  have r4 : ∀ c i j l, reads (val D) (pos (.four c i j l)) ↔ D.A c i j l := fun _ _ _ _ => Iff.rfl
  have r5 : ∀ c i l, reads (val D) (pos (.ends c i l)) ↔ D.E c i l := fun _ _ _ => Iff.rfl
  have T1 : ∀ i j k, D.T i j k ↔ D.sign true i j k := fun _ _ _ => by simp [Board.sign]
  have T0 : ∀ i j k, ¬ D.T i j k ↔ D.sign false i j k := fun _ _ _ => by simp [Board.sign]
  -- a rule that holds for both colours gives both clauses
  have both : ∀ {a b d p q r : Prop}, (a → b → d → p → r → q) → (a → b → d → ¬p → ¬r → ¬q) →
      (¬a ∨ ¬b ∨ ¬d ∨ ¬p ∨ q ∨ ¬r) ∧ (¬a ∨ ¬b ∨ ¬d ∨ p ∨ ¬q ∨ r) := by
    intro a b d p q r h g
    by_cases a <;> by_cases b <;> by_cases d <;> by_cases p <;> by_cases q <;> by_cases r <;> simp_all
  have p0 := both (fun a b d u v => (T1 _ _ _).mpr (D.packet0 true i j k l a b d ((T1 _ _ _).mp u) ((T1 _ _ _).mp v)))
    (fun a b d u v => (T0 _ _ _).mpr (D.packet0 false i j k l a b d ((T0 _ _ _).mp u) ((T0 _ _ _).mp v)))
  have p1 := both (fun a b d u v => (T1 _ _ _).mpr (D.packet1 true i j k l a b d ((T1 _ _ _).mp u) ((T1 _ _ _).mp v)))
    (fun a b d u v => (T0 _ _ _).mpr (D.packet1 false i j k l a b d ((T0 _ _ _).mp u) ((T0 _ _ _).mp v)))
  have p2 := both (fun a b d u v => (T1 _ _ _).mpr (D.packet2 true i j k l a b d ((T1 _ _ _).mp u) ((T1 _ _ _).mp v)))
    (fun a b d u v => (T0 _ _ _).mpr (D.packet2 false i j k l a b d ((T0 _ _ _).mp u) ((T0 _ _ _).mp v)))
  have p3 := both (fun a b d u v => (T1 _ _ _).mpr (D.packet3 true i j k l a b d ((T1 _ _ _).mp u) ((T1 _ _ _).mp v)))
    (fun a b d u v => (T0 _ _ _).mpr (D.packet3 false i j k l a b d ((T0 _ _ _).mp u) ((T0 _ _ _).mp v)))
  simp only [bPacket,Good.append,Good.flat]
  refine ⟨?_,?_⟩
  · simp only [addG,hCons,hNil,rNeg,or_false,rTurn D,rL D t _ lj,rL D t _ lk,rL D t _ ll]
    exact ⟨⟨⟨⟨⟨⟨⟨p0.1,p0.2⟩,p1.1⟩,p1.2⟩,p2.1⟩,p2.2⟩,p3.1⟩,p3.2⟩
  intro c _
  constructor
  · split
    · simp only [addG,hCons,hNil,rNeg,r4,or_false,rSign D,rL D t _ lj,rL D t _ lk,rL D t _ ll,
        ← imp_iff_not_or]
      exact fun a b d u v => D.four c i j k l a b d u v
    exact Good.empty _
  split
  · simp only [addG,hCons,hNil,rNeg,r4,r5,or_false,rSign D,rL D t _ ll,← imp_iff_not_or]
    exact fun u d v w => D.polygon c i j k l u d v w
  exact Good.empty _

/-! ### All blocks -/

theorem pairIn (q : (i,j) ∈ pairs) : i < 39 ∧ j < 39 := by
  obtain ⟨xs,hxs,m⟩ := List.mem_flatMap.mp q
  split at m
  next a b =>
    have la := comboIn hxs a (by simp)
    have lb := comboIn hxs b (by simp)
    simp at m
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  simp at m

theorem tripleIn {t : Tabs} (q : (i,j,l) ∈ triples t) : i < 39 ∧ j < 39 ∧ l < 39 := by
  obtain ⟨xs,hxs,m⟩ := List.mem_flatMap.mp q
  exact permIn (comboIn hxs) (List.mem_filter.mp m).1

theorem firstBlock : Good (val D) [.decl .tru,.clause [T]] := by
  intro c hc
  simp only [List.mem_cons,reduceCtorEq,Ev.clause.injEq,List.not_mem_nil,or_false,false_or] at hc
  subst hc
  exact ⟨T,by simp,rT D⟩

/-- Every board satisfies the formula of T24. -/
theorem realise : Sym.Input GenT.blocks (val D) := by
  refine Input.of_blocks _ ?_
  unfold blocks
  dsimp only
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_cons,
    List.not_mem_nil,false_imp_iff,implies_true,and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨firstBlock D,activeBlock D⟩,?_⟩,?_⟩,tailBlock D⟩,?_⟩,someLastBlock D⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro g hg
    split
    next i j =>
      have sub := (combo hg).2
      have ord := List.pairwise_lt_range.sublist sub
      simp at ord
      exact liveBlock D ord (comboIn hg j (by simp))
    exact Good.empty _
  · exact fun g hg => turnBlock D _ g hg
  · exact fun i hi => lastBlock D _ (List.mem_range.mp hi)
  · rintro ⟨i,j⟩ m
    exact incBlock D _ (pairIn m).1 (pairIn m).2
  · exact fun j hj => cornerBlock D _ (List.mem_range.mp hj)
  · rintro ⟨i,j⟩ m
    exact outBlock D _ _ (pairIn m).1 (pairIn m).2
  · rintro ⟨i,j⟩ m
    exact outBlock D _ _ (pairIn m).1 (pairIn m).2
  · rintro ⟨i,j,k⟩ m
    obtain ⟨li,lj,lk⟩ := tripleIn m
    exact growBlock D _ li lj lk
  · intro j hj
    rw [Good.flat]
    exact fun k hk => predBlock D _ _ (List.mem_range.mp hj) (List.mem_range.mp hk)
  · intro j hj
    rw [Good.flat]
    exact fun k hk => predBlock D _ _ (List.mem_range.mp hj) (List.mem_range.mp hk)
  · rintro ⟨i,j,k⟩ m
    obtain ⟨_,lj,lk⟩ := tripleIn m
    exact pathsBlock D _ lj lk i
  intro g hg
  rw [Good.flat]
  intro o ho
  split
  next i j k l =>
    have sub : ∀ z ∈ [i,j,k,l], z < 39 := fun z h => comboIn hg z ((mem_orders ho).1 z h)
    exact packetBlock D _ i (sub _ (by simp)) (sub _ (by simp)) (sub _ (by simp))
  exact Good.empty _

end TGood

/-- The formula of T24 is unsatisfiable. -/
def T24Unsat : Prop := Sym.Unsat GenT.blocks

/-- `terminal_bound` of Uyar, with the formula as hypothesis. -/
theorem terminal_of_formula (u : T24Unsat) {S : Pattern} (F : Frame S) (gp : GeneralPosition S)
    (avoid : ¬ HasHeptagon S) : F.Terminal := by
  apply Frame.terminal_of_exact
  intro K W c x pat
  obtain ⟨D⟩ := to_window gp avoid pat
  obtain ⟨B⟩ := D.board
  exact u _ (TGood.realise B)

end ES7A

