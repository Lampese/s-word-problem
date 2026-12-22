import SC.Top
import SC.Least

/-!
The number of root contractions needed for stability. An internal
reduction preserves this number, a root contraction reduces it by one.
-/
namespace Starling
open BT

inductive Peek (f : Term) where
  | fixed : Stable f → Peek f
  | two (x y : Term) : Eval f (s ⬝ x ⬝ y) → Peek f

def peek (f) : Peek f :=
  match p : crown f with
  | .two x y => .two x y (by
      rcases casesHead f with h|rfl|⟨_,rfl⟩|⟨_,_,e⟩
      · rw [crown_dead h] at p; contradiction
      · rw [crown_zero] at p; contradiction
      · rw [crown_one] at p; contradiction
      rw [crown_two e] at p; cases p; exact e)
  | .dead | .zero | .one _ => .fixed (by
      intro _ _ e; rw [crown_two e] at p; contradiction)

local instance : WellFoundedRelation Term := ⟨Jump,jump_wf⟩

def height (t : Term) : Nat :=
  match t with
  | s => 0
  | f ⬝ z =>
    match peek f with
    | .fixed _ => 0
    | .two x y e => height (x ⬝ z ⬝ (y ⬝ z)) + 1
termination_by t
decreasing_by exact Jump.root e

theorem height_jump {u t} (k : Jump u t) : height t = height u + 1 := by
  cases k with
  | root e =>
    rw [height]
    split
    · exact (‹Stable _› _ _ e).elim
    · rename_i h _; cases e.unique h; rfl

theorem height_stop {f z} (p : Stable f) : height (f ⬝ z) = 0 := by
  rw [height]
  split
  · rfl
  · exact (p _ _ (by assumption)).elim

theorem Sensible.stable {f g} (h : Sensible f g) (p : Stable f) : Stable g := by
  intro x y e
  obtain ⟨_,_,q,_⟩ := h.symm.head e
  exact p _ _ q

theorem height_alike {f z g w} (p : Sensible f g) (q : Sensible z w) :
    height (f ⬝ z) = height (g ⬝ w) := by
  cases peek f with
  | fixed h => rw [height_stop h,height_stop (p.stable h)]
  | two x y e =>
    obtain ⟨_,_,h,i,j⟩ := p.head e
    rw [height_jump (.root e), height_jump (.root h),height_alike (i.app q) (j.app q)]
termination_by height (f ⬝ z)
decreasing_by rw [height_jump (.root e)]; omega

theorem Step.height_le {a b} (r : Step a b) : height b ≤ height a := by
  cases r with
  | root => rw [height_jump (.root (.two _ _))]; omega
  | left _ k => exact Nat.le_of_eq (height_alike (Red.single k).join.sensible (.refl _)).symm
  | right _ k => exact Nat.le_of_eq (height_alike (.refl _) (Red.single k).join.sensible).symm

theorem Red.height_le {a b} (r : Red a b) : height b ≤ height a := by
  induction r with
  | refl => exact Nat.le_refl _
  | cons h _ i => exact Nat.le_trans i h.height_le

theorem Direct.eq_height {f z t} (h : Direct f z t) :
    Starling.height (f ⬝ z) = Starling.height t := by
  obtain ⟨_,_,rfl,p,q⟩ := h
  exact height_alike p.join.sensible q.join.sensible

theorem height_direct {f z t} (r : Red (f ⬝ z) t) (h : height (f ⬝ z) ≤ height t) :
    Direct f z t := by
  rcases r.first with k | ⟨_,⟨_,_,e,rfl⟩,s⟩
  · exact k
  have := s.height_le
  rw [height_jump (.root e)] at h
  omega

theorem Direct.align {f z g w t} (d : Direct f z t) (r : Red (g ⬝ w) t)
    (h : height (g ⬝ w) ≤ height (f ⬝ z)) : Join f g ∧ Join z w := by
  have k := height_direct r (by rw [←d.eq_height]; exact h)
  obtain ⟨_,_,rfl,i,j⟩ := d
  obtain ⟨_,_,e,m,n⟩ := k
  cases e
  exact ⟨⟨_,i,m⟩,⟨_,j,n⟩⟩

end Starling
