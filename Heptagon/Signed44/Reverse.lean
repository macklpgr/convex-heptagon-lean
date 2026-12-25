/- Origin: A. Uyar (MIT), published/ES7/Reverse.lean; abstract version (signs with the four-point rule instead of points of the plane). -/
module

public import Heptagon.Signed44.Reduction
public import Heptagon.Signed44.Ranks

/-! Reflection transports a terminal condition at the left endpoint to
one at the right. The mirror image has the places `-x` and the same signs, read backwards. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace ES7A
open Finset
theorem mem_neg {A : Finset ℝ} {i : ℝ} (h : i ∈ A.image Neg.neg) : -i ∈ A := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  simpa using hj

theorem image_neg {A : Finset ℝ} : (A.image Neg.neg).image Neg.neg = A := by
  ext i
  simp

/-- The mirror image: the places `-x`, the signs read backwards. -/
def Pattern.mirror (S : Pattern) : Pattern where
  Q := S.Q.image Neg.neg
  cup x y z := S.cup (-z) (-y) (-x)
  rule a ha b hb c hc d hd ab bc cd := by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := S.rule _ (mem_neg hd) _ (mem_neg hc) _ (mem_neg hb) _ (mem_neg ha)
      (neg_lt_neg cd) (neg_lt_neg bc) (neg_lt_neg ab)
    exact ⟨fun ⟨x,y,z⟩ => h7 ⟨z,y,x⟩,fun ⟨x,y,z⟩ => h8 ⟨z,y,x⟩,fun ⟨x,y,z⟩ => h5 ⟨z,y,x⟩,fun ⟨x,y,z⟩ => h6 ⟨z,y,x⟩,
      fun ⟨x,y,z⟩ => h3 ⟨z,y,x⟩,fun ⟨x,y,z⟩ => h4 ⟨z,y,x⟩,fun ⟨x,y,z⟩ => h1 ⟨z,y,x⟩,fun ⟨x,y,z⟩ => h2 ⟨z,y,x⟩⟩

variable {S : Pattern}

theorem GeneralPosition.mirror (_ : GeneralPosition S) : GeneralPosition S.mirror := trivial

theorem mirror_cup {T : Finset ℝ} (h : Heptagon.IsCup S.mirror.cup T) : Heptagon.IsCup S.cup (T.image Neg.neg) := by
  intro a ha b hb c hc ab bc
  have := h _ (mem_neg hc) _ (mem_neg hb) _ (mem_neg ha) (neg_lt_neg bc) (neg_lt_neg ab)
  simpa [Pattern.mirror] using this

theorem mirror_cap {T : Finset ℝ} (h : Heptagon.IsCap S.mirror.cup T) : Heptagon.IsCap S.cup (T.image Neg.neg) := by
  intro a ha b hb c hc ab bc
  have := h _ (mem_neg hc) _ (mem_neg hb) _ (mem_neg ha) (neg_lt_neg bc) (neg_lt_neg ab)
  simpa [Pattern.mirror] using this

theorem mirror_avoid (h : ¬ HasHeptagon S) : ¬ HasHeptagon S.mirror := by
  have sub : ∀ {T : Finset ℝ}, T ⊆ S.mirror.Q → T.image Neg.neg ⊆ S.Q := fun ht i hi => by
    simpa using mem_neg (ht (mem_neg hi))
  have cd : ∀ T : Finset ℝ, (T.image Neg.neg).card = T.card := fun T =>
    card_image_of_injective _ neg_injective
  have bt : ∀ {T : Finset ℝ} {a b : ℝ}, (∀ x ∈ T, a ≤ x ∧ x ≤ b) → ∀ x ∈ T.image Neg.neg, -b ≤ x ∧ x ≤ -a :=
    fun hT x hx => ⟨neg_le.mp (hT _ (mem_neg hx)).2,le_neg.mp (hT _ (mem_neg hx)).1⟩
  rintro (⟨T,ts,t6,ht⟩ | ⟨T,ts,U,us,a,b,ab,ht,hu,aT,bT,aU,bU,bt1,bt2,h9⟩)
  · exact h (.inl ⟨_,sub ts,by rw [cd,t6],mirror_cap ht⟩)
  · exact h (.inr ⟨_,sub ts,_,sub us,-b,-a,neg_lt_neg ab,mirror_cup ht,mirror_cap hu,
      mem_image_of_mem _ bT,mem_image_of_mem _ aT,mem_image_of_mem _ bU,mem_image_of_mem _ aU,bt bt1,bt bt2,
      by rw [cd,cd]; exact h9⟩)

namespace Frame
def reverse (_ : Frame S) : Frame S.mirror := ⟨⟩

variable {F : Frame S} {c : Bool} {T U : Finset ℝ} {a b d : ℝ} {n : ℕ}

theorem reverse_turn : F.reverse.turn c a b d ↔ F.turn c (-d) (-b) (-a) := Iff.rfl

theorem reverse_chain (h : F.chain c T) : F.reverse.chain c (T.image Neg.neg) := by
  intro a ha b hb d hd ab bd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  rw [reverse_turn,neg_neg,neg_neg,neg_neg]
  exact h z hz y hy x hx (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab)

theorem reverse_has (h : F.reverse.Has c (T.image Neg.neg) n) : F.Has c T n := by
  obtain ⟨W,hw,sz,ch⟩ := h
  refine ⟨W.image Neg.neg,?_,by rw [card_image_of_injective _ neg_injective,sz],?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hw hy)
    simpa using hz
  intro a ha b hb d hd ab bd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  exact reverse_turn.mp (ch z hz y hy x hx (neg_lt_neg_iff.mp bd) (neg_lt_neg_iff.mp ab))

end Frame

structure Window where
  S : Pattern
  gp : GeneralPosition S
  avoid : ¬ HasHeptagon S
  F : Frame S
  c : Bool
  K : Finset ℝ
  W : Finset ℝ
  x : ℝ
  bal : F.Balanced K
  sub : W ⊆ K
  size : W.card = 24
  no : ¬ F.Has (!c) W 5
  last : x ∈ W
  mx : ∀ i ∈ W, i ≤ x
  cup : F.Starts c K 5 x

theorem to_window {F : Frame S} {K W : Finset ℝ} {c : Bool} {x : ℝ}
    (gp : GeneralPosition S) (avoid : ¬ HasHeptagon S) (pat : F.T24Pattern K W c x) :
    Nonempty Window := by
  obtain ⟨bal,sub,sz,no,hx,(⟨mx,cup⟩ | ⟨mn,cup⟩)⟩ := pat
  · exact ⟨⟨S,gp,avoid,F,c,K,W,x,bal,sub,sz,no,hx,mx,cup⟩⟩
  refine ⟨⟨S.mirror,gp.mirror,mirror_avoid avoid,F.reverse,c,K.image Neg.neg,W.image Neg.neg,
    -x,⟨image_mono Neg.neg bal.1,fun d h => bal.2 d (Frame.reverse_has h)⟩,image_mono Neg.neg sub,
    by rw [card_image_of_injective _ neg_injective,sz],fun h => no (Frame.reverse_has h),
    mem_image_of_mem _ hx,?_,?_⟩⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact neg_le_neg (mn j hj)
  obtain ⟨U,hu,ul,ch,xu,mx⟩ := cup
  refine ⟨U.image Neg.neg,image_mono Neg.neg hu,by rw [card_image_of_injective _ neg_injective,ul],
    Frame.reverse_chain ch,mem_image_of_mem _ xu,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact neg_le_neg (mx _ hj)

end ES7A
