/- Origin: A. Uyar (MIT), published/ES7/Polygon.lean; abstract version (signs with the four-point rule instead of points of the plane). -/
module

public import Heptagon.Signed44.Chains

/-! The bounds for a single chain and for opposite chains. In the original they come from convex polygons, here they are the
definition of `HasHeptagon`. -/

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace ES7A.Frame
open Finset
variable {S : Pattern} {F : Frame S} {c : Bool} {T U : Finset ℝ} {a b : ℝ}

theorem chain_true : F.chain true T ↔ Heptagon.IsCup S.cup T := by
  simp [chain, turn, Heptagon.IsCup]

theorem chain_false : F.chain false T ↔ Heptagon.IsCap S.cup T := by
  simp [chain, turn, Heptagon.IsCap]

theorem polygon_bound (avoid : ¬ HasHeptagon S) (sub : T ⊆ F.Q) (sub' : U ⊆ F.Q)
    (tt : Between T a b) (uu : Between U a b) (hc : F.chain c T) (hd : F.chain (!c) U)
    (ab : a < b) : T.card + U.card ≤ 8 := by
  by_contra! h
  cases c
  · exact avoid (.inr ⟨U,sub',T,sub,a,b,ab,chain_true.1 hd,chain_false.1 hc,
      uu.1,uu.2.1,tt.1,tt.2.1,uu.2.2,tt.2.2,by omega⟩)
  · exact avoid (.inr ⟨T,sub,U,sub',a,b,ab,chain_true.1 hc,chain_false.1 hd,
      tt.1,tt.2.1,uu.1,uu.2.1,tt.2.2,uu.2.2,by omega⟩)

theorem cap_bound (avoid : ¬ HasHeptagon S) (sub : T ⊆ F.Q)
    (hc : F.chain false T) : T.card ≤ 5 := by
  by_contra! h
  obtain ⟨U,hu,h6⟩ := exists_subset_card_eq (show 6 ≤ T.card from h)
  exact avoid (.inl ⟨U,Subset.trans hu sub,h6,chain_false.1 (hc.subset hu)⟩)

/-- A 7-cup and the cap of its two ends have 9 points together. -/
theorem single_bound (avoid : ¬ HasHeptagon S) (sub : T ⊆ F.Q)
    (hc : F.chain c T) : T.card ≤ 6 := by
  by_contra! h
  obtain ⟨a,ha,mn⟩ := exists_min_image T id (card_pos.mp (by omega))
  obtain ⟨b,hb,mx⟩ := exists_max_image T id (card_pos.mp (by omega))
  have ab : a < b := by
    refine (show a ≤ b from mn b hb).lt_of_ne fun e => ?_
    have : T ⊆ {a} := fun x hx => mem_singleton.mpr
      ((show x ≤ a from e ▸ mx x hx).antisymm (mn x hx))
    have := card_le_card this
    rw [card_singleton] at this
    omega
  have two : F.chain (!c) {a,b} := by
    intro x hx y hy z hz xy yz
    simp only [mem_insert,mem_singleton] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first | exact absurd xy (lt_irrefl _) | exact absurd yz (lt_irrefl _) | exact absurd (xy.trans yz) (lt_irrefl _)
  have := polygon_bound avoid sub (U := {a,b}) (insert_subset (sub ha) (singleton_subset_iff.mpr (sub hb)))
    ⟨ha,hb,fun x hx => ⟨mn x hx,mx x hx⟩⟩
    ⟨mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _),fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨le_rfl,ab.le⟩
      · rw [mem_singleton.mp hx]; exact ⟨ab.le,le_rfl⟩⟩ hc two ab
  rw [card_pair ab.ne] at this
  omega

end ES7A.Frame
