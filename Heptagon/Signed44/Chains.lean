/- Origin: A. Uyar (MIT), published/ES7/Chains.lean; abstract version (signs with the four-point rule instead of points of the plane). -/
module

public import Heptagon.Signed44.Plane

/-! Ordered chains and the four-position sign rule. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace ES7A.Frame
open Finset
variable {S : Pattern} (F : Frame S)

/-- `true`: cup, `false`: cap. -/
def turn (_ : Frame S) (c : Bool) (x y z : ℝ) : Prop :=
  match c with
  | true => S.cup x y z
  | false => ¬ S.cup x y z

def chain (c : Bool) (T : Finset ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → F.turn c x y z

def Between (T : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ T ∧ b ∈ T ∧ ∀ x ∈ T, a ≤ x ∧ x ≤ b

def Has (c : Bool) (T : Finset ℝ) (n : ℕ) : Prop :=
  ∃ U ⊆ T, U.card = n ∧ F.chain c U

def Ends (c : Bool) (T : Finset ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∃ U ⊆ T, U.card = n ∧ F.chain c U ∧ x ∈ U ∧ ∀ y ∈ U, y ≤ x

def Starts (c : Bool) (T : Finset ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∃ U ⊆ T, U.card = n ∧ F.chain c U ∧ x ∈ U ∧ ∀ y ∈ U, x ≤ y

variable {F} {c : Bool} {T U : Finset ℝ} {a b d e : ℝ}

theorem chain.subset (h : F.chain c T) (sub : U ⊆ T) : F.chain c U :=
  fun i hi j hj k hk => h i (sub hi) j (sub hj) k (sub hk)

theorem Has.mono {n : ℕ} (h : F.Has c T n) (sub : T ⊆ U) : F.Has c U n := by
  obtain ⟨W,hw,hn,hc⟩ := h
  exact ⟨W,Subset.trans hw sub,hn,hc⟩

theorem Has.shrink {m n : ℕ} (h : F.Has c T n) (le : m ≤ n) : F.Has c T m := by
  obtain ⟨W,hw,hn,hc⟩ := h
  obtain ⟨V,hv,hcard⟩ := exists_subset_card_eq (le.trans_eq hn.symm)
  exact ⟨V,Subset.trans hv hw,hcard,hc.subset hv⟩

theorem turn.flip (h : F.turn c a b d) : ¬ F.turn (!c) a b d := by
  cases c <;> simp_all [turn]

theorem turn_cases (_ : GeneralPosition S) (c : Bool)
    (_ : a ∈ F.Q) (_ : b ∈ F.Q) (_ : d ∈ F.Q) (_ : a < b) (_ : b < d) :
    F.turn c a b d ∨ F.turn (!c) a b d := by
  cases c
  · simpa [turn] using (em (S.cup a b d)).symm
  · simpa [turn] using em (S.cup a b d)

/-- If the outer two turns agree, so do both inner ones. -/
theorem join (ha : a ∈ F.Q) (hb : b ∈ F.Q) (hd : d ∈ F.Q) (he : e ∈ F.Q)
    (ab : a < b) (bd : b < d) (de : d < e)
    (h₁ : F.turn c a b d) (h₂ : F.turn c b d e) :
    F.turn c a b e ∧ F.turn c a d e := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := S.rule a ha b hb d hd e he ab bd de
  cases c
  · exact ⟨fun n => g4 ⟨h₁,n,h₂⟩,fun n => g6 ⟨h₁,n,h₂⟩⟩
  · exact ⟨by_contra fun n => g3 ⟨h₁,n,h₂⟩,by_contra fun n => g5 ⟨h₁,n,h₂⟩⟩

theorem skip_right (ha : a ∈ F.Q) (hb : b ∈ F.Q) (hd : d ∈ F.Q) (he : e ∈ F.Q)
    (ab : a < b) (bd : b < d) (de : d < e)
    (h₁ : F.turn c a b d) (h₂ : F.turn c a d e) : F.turn c a b e := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := S.rule a ha b hb d hd e he ab bd de
  cases c
  · exact fun n => g2 ⟨h₁,n,h₂⟩
  · exact by_contra fun n => g1 ⟨h₁,n,h₂⟩

theorem skip_left (ha : a ∈ F.Q) (hb : b ∈ F.Q) (hd : d ∈ F.Q) (he : e ∈ F.Q)
    (ab : a < b) (bd : b < d) (de : d < e)
    (h₁ : F.turn c a b e) (h₂ : F.turn c b d e) : F.turn c a d e := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := S.rule a ha b hb d hd e he ab bd de
  cases c
  · exact fun n => g8 ⟨h₁,n,h₂⟩
  · exact by_contra fun n => g7 ⟨h₁,n,h₂⟩

theorem chain.append (ht : F.chain c T) (sub : T ⊆ F.Q)
    (ha : a ∈ T) (hb : b ∈ T) (he : e ∈ F.Q) (ab : a < b) (be : b < e)
    (last : ∀ i ∈ T, i ≠ b → i ≤ a) (h : F.turn c a b e) :
    F.chain c (insert e T) := by
  have mx : ∀ i ∈ T, i ≤ b := by
    intro i hi
    by_cases h' : i = b
    · exact h'.le
    exact (last i hi h').trans ab.le
  have edge : ∀ i ∈ T, i < b → F.turn c i b e := by
    intro i hi ib
    rcases (last i hi ib.ne).eq_or_lt with rfl | ia
    · exact h
    exact (join (sub hi) (sub ha) (sub hb) he ia ab be (ht _ hi _ ha _ hb ia ab) h).2
  intro i hi j hj k hk ij jk
  have ke : k ≤ e := (mem_insert.mp hk).elim (·.le) (fun h' => (mx k h').trans be.le)
  have ii := (mem_insert.mp hi).resolve_left ((ij.trans (jk.trans_le ke)).ne)
  have jj := (mem_insert.mp hj).resolve_left (jk.trans_le ke).ne
  rcases mem_insert.mp hk with rfl | kk
  · rcases (mx j jj).eq_or_lt with rfl | jb
    · exact edge i ii ij
    exact (join (sub ii) (sub jj) (sub hb) he ij jb be (ht _ ii _ jj _ hb ij jb) (edge j jj jb)).1
  exact ht _ ii _ jj _ kk ij jk

theorem chain.prepend (ht : F.chain c T) (sub : T ⊆ F.Q)
    (ha : a ∈ F.Q) (hb : b ∈ T) (hd : d ∈ T) (ab : a < b) (bd : b < d)
    (first : ∀ i ∈ T, i ≠ b → d ≤ i) (h : F.turn c a b d) :
    F.chain c (insert a T) := by
  have mn : ∀ i ∈ T, b ≤ i := by
    intro i hi
    by_cases h' : i = b
    · exact h'.ge
    exact bd.le.trans (first i hi h')
  have edge : ∀ i ∈ T, b < i → F.turn c a b i := by
    intro i hi bi
    rcases (first i hi bi.ne').eq_or_lt with rfl | di
    · exact h
    exact (join ha (sub hb) (sub hd) (sub hi) ab bd di h (ht _ hb _ hd _ hi bd di)).1
  intro i hi j hj k hk ij jk
  have ai : a ≤ i := (mem_insert.mp hi).elim (·.ge) (fun h' => ab.le.trans (mn i h'))
  have jj := (mem_insert.mp hj).resolve_left (ai.trans_lt ij).ne'
  have kk := (mem_insert.mp hk).resolve_left (ai.trans_lt (ij.trans jk)).ne'
  rcases mem_insert.mp hi with rfl | ii
  · rcases (mn j jj).eq_or_lt with rfl | bj
    · exact edge k kk jk
    exact (join ha (sub hb) (sub jj) (sub kk) ab bj jk (edge j jj bj) (ht _ hb _ jj _ kk bj jk)).2
  exact ht _ ii _ jj _ kk ij jk

end ES7A.Frame
