import SC.First
import SC.BT.Equality

/-!
Standardize just the contraction at the root. The root has a finite
history even if there is no head normal form. No numerical table.
-/
namespace Starling
open BT

inductive Jump : Term → Term → Prop where
  | root {f x y z} : Eval f (s ⬝ x ⬝ y) → Jump (x ⬝ z ⬝ (y ⬝ z)) (f ⬝ z)

abbrev Top (t) := Acc Jump t

theorem Jump.red {t u} (p : Jump u t) : Red t u := by
  cases p with
  | root h => exact (h.red.left _).trans (.single (.root _ _ _))

theorem Jump.unique {t u v} (p : Jump u t) (q : Jump v t) : u = v := by
  cases p with
  | root e => cases q with | root h => cases e.unique h; rfl

theorem top_back {t u} (p : Jump u t) (q : Top u) : Top t := by
  constructor
  intro v r
  cases r.unique p; exact q

theorem top_push {f x y z} (e : Eval f (s ⬝ x ⬝ y)) (q : Top (x ⬝ z ⬝ (y ⬝ z))) :
    Top (f ⬝ z) := top_back (.root e) q

theorem top_stop {f z} (h : Stable f) : Top (f ⬝ z) := by
  constructor
  intro u r
  cases r with | root e => exact (h _ _ e).elim

theorem top_head {t} (h : HasHead t) : Top t := by
  obtain ⟨_,e⟩ := h
  induction e with
  | zero => constructor; intro _ j; cases j
  | one => exact top_stop (by intro x y e; cases e)
  | two => exact top_stop (by intro x y e; cases e.one_inv)
  | push e _ _ ih => exact top_push e ih

namespace Top

theorem high {a u v w} (t : Tower a) (p : Wide v) (q : Wide w)
    (d : Dull v) (e : Dull (u ⬝ v)) : Top (s ⬝ a ⬝ u ⬝ v ⬝ w) := by
  induction t generalizing u v with
  | base => exact top_push (h1 _ _) (top_stop (stable_none (d q)))
  | succ t ih =>
    have k := ih (p.up u) e (productDull p (p.up _))
    constructor
    intro b r
    cases r with
    | root h => exact k.inv (.root ((Eval.two _ _).unpush h))

theorem pair {b v w r} (p : Wide v) (q : Wide w) (a : Wide r)
    (d : Dull v) (e : Dull w) : Top (b ⬝ v ⬝ w ⬝ r) := by
  by_cases k : Wide b
  · exact top_stop (stable_none (productDull k p q))
  have t : Tower b := Classical.byContradiction k
  cases t with
  | base => exact top_push (.two _ _) (top_stop (stable_none (d a)))
  | succ t => exact high t q a e (productDull p q)

theorem cold {u v w} (o : Wide u) (p : Wide v) (q : Wide w)
    (d : Dull v) (e : Dull w) : Top (u ⬝ v ⬝ w) := by
  by_cases h : HasHead (u ⬝ v)
  · rcases (has_wide p).mp h with rfl | ⟨x,rfl⟩ | ⟨a,b,t,k⟩
    · exact (o .base).elim
    · exact top_push (.two _ _) (cold (fun j => o (.succ j)) q (q.up v)
        e (productDull p q))
    cases k with
    | base => exact top_push (.push t (.two _ _)) (top_stop (stable_none (d q)))
    | succ k =>
      cases k with
      | base => exact top_push (.push t (h1 _ _)) (pair p q (q.up _) d e)
      | succ k =>
        have r := high (u := b ⬝ v) (v := q2 b v) k ((p.up _).up _) q (dull2 p _) (dull3 p _)
        constructor
        intro c j
        cases j with
        | root m =>
          exact r.inv (.root ((Eval.two _ _).unpush (t.unpush m)))
  exact top_stop (stable_none h)
termination_by size u
decreasing_by subst_vars; simp only [size]; omega

theorem parts {u v x y} (o : Wide u) (p : Wide v) (e : Eval (u ⬝ v) (s ⬝ x ⬝ y)) :
    Wide x ∧ Wide y := by
  rcases e.has_last _ _ rfl _ _ rfl with ⟨rfl,rfl⟩ | ⟨_,rfl,i,_⟩
  · exact ⟨fun h => o (.succ h),p⟩
  have k : Wide x := fun h => p (i h)
  exact ⟨k,k.up _⟩

theorem three {u v w} (o : Wide u) (p : Wide v) (q : Wide w) : Top (u ⬝ v ⬝ w) := by
  constructor
  intro r j
  cases j with
  | root h =>
    obtain ⟨a,b⟩ := parts o p h
    constructor
    intro t k
    cases k with
    | root i =>
      obtain ⟨l,m⟩ := parts a q i
      exact cold l (q.up _) ((q.up _).up _) (productDull b q) (productDull m (q.up _))

theorem right {f z} (p : Wide z) : Top (f ⬝ z) := by
  constructor
  intro r j
  cases j with
  | @root _ x y _ e =>
    by_cases h : Tower x
    · exact top_head ((has_wide (p.up y)).mpr (h.ready _))
    exact three h p (p.up _)

theorem second {f z} (h : ∀ a, f ≠ s ⬝ a ⬝ s) : Top (f ⬝ z) := by
  constructor
  intro r j
  cases j with
  | @root _ x y _ e =>
    by_cases k : y = s
    · subst y; exact (h _ (last_s e)).elim
    exact right (wide_of_ne k _)

theorem nonzero {f z} (p : z ≠ s) : Top (f ⬝ z) := by
  constructor
  intro r j
  cases j with
  | @root _ x y _ e =>
    exact second (by intro a k; cases k; contradiction)

end Top

theorem top (t) : Top t := by
  cases t with
  | s => exact top_head ⟨_,.zero⟩
  | app f z =>
    constructor
    intro u j
    cases j
    exact Top.nonzero (by simp)

theorem jump_wf : WellFounded Jump := ⟨top⟩

end Starling
