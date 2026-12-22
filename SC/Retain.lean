import SC.Opaque

/-!
Preserving a distinction under left multiplication. A distinction is
called persistent when it survives any number of further arguments
in corresponding templates.
-/
namespace Starling.Cancel
open BT

inductive Collision : Nat → Term → Term → Prop where
  | here {a b} : Join a b → Collision 0 a b
  | more {a b x y n} : Twin x y → Collision n (a ⬝ x) (b ⬝ y) → Collision (n+1) a b

theorem Collision.after {n a b u v} (h : Collision n a b) (p : Red a u) (q : Red b v) :
    Collision n u v := by
  induction h generalizing u v with
  | here h => exact .here (h.after p q)
  | more t _ ih => exact .more t (ih (p.left _) (q.left _))

theorem Collision.dead {n a b} (h : Collision n a b) (p : ¬ HasHead a) (q : ¬ HasHead b) :
    Join a b := by
  induction h with
  | here h => exact h
  | more _ _ ih =>
    exact ((ih (none_app p _) (none_app q _)).stable (stable_none p) (stable_none q)).1

structure Persistent (z w : Term) : Prop where
  twin : Twin z w
  wide : Wide z
  distinct : ∀ {n}, ¬Collision n z w

namespace Persistent
variable {z w : Term}

theorem dead (p : ¬ HasHead z) (q : ¬ HasHead w) (j : ¬Join z w) : Persistent z w :=
  ⟨.dead p q, nohead_wide p, fun h => j (h.dead p q)⟩

theorem ne (p : Persistent z w) : ¬Join z w := fun j => p.distinct (.here j)

theorem app {a b} (p : Persistent z w) (k : Twin a b) :
    Persistent (z ⬝ a) (w ⬝ b) :=
  ⟨p.twin.app k,wide_of_ne p.wide.ne _,fun h => p.distinct (.more k h)⟩

theorem carry {a b} (p : Persistent z w) (k : Twin a b)
    (d : ¬HasHead z) (h : Join (a ⬝ z) (b ⬝ w)) : False :=
  p.ne (opaque_last k d (p.twin.none d) h)

/-- Every other member of the Fibonacci sequence carries the distinction.
When the distinction is on the right, one further wide argument makes
the carrier opaque. -/
theorem late {z w a y y' v v'} (p : Persistent z w) (k : Twin y y') (g : Twin v v')
    (t : Tower a) (uv : Wide v)
    (h : Join (s ⬝ a ⬝ y ⬝ z ⬝ v) (s ⬝ a ⬝ y' ⬝ w ⬝ v')) : False := by
  have j := h.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
  have f := k.app p.twin
  cases t with
  | base => exact ((p.app g).app (f.app g)).ne (j.after (.single (.root _ _ _)) (.single (.root _ _ _)))
  | succ t =>
    have i := j.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
    have m := p.app f
    cases t with
    | base =>
      exact (m.app g).carry (f.app g) (productDull p.wide (p.wide.up _) uv)
        (i.after (.single (.root _ _ _)) (.single (.root _ _ _)))
    | succ t => exact m.late f g t uv i
termination_by size a
decreasing_by simp_all only [size]; omega

/-- Descend through the second argument until a ready first argument is found. -/
theorem rotate {a b} (p : Persistent z w) (k : Twin a b)
    (j : Join (a ⬝ z) (b ⬝ w)) :
    ∃ c d i l, Twin c d ∧ Twin i l ∧
      Join (c ⬝ (i ⬝ z) ⬝ (z ⬝ (i ⬝ z))) (d ⬝ (l ⬝ w) ⬝ (w ⬝ (l ⬝ w))) := by
  have step : ∀ {u u' x y}, Twin u u' → Join (u ⬝ z) (u' ⬝ w) →
      Eval u (s ⬝ x ⬝ y) → Ready x →
      ∃ c d i l, Twin c d ∧ Twin i l ∧
        Join (c ⬝ (i ⬝ z) ⬝ (z ⬝ (i ⬝ z))) (d ⬝ (l ⬝ w) ⬝ (w ⬝ (l ⬝ w))) := by
    intro u u' x y r h e t
    obtain ⟨_,_,e',x',y'⟩ := r.head e
    have q := h.after (e.burst _) (e'.burst _)
    rcases t with rfl | ⟨_,rfl⟩ | ⟨_,_,v,wt⟩
    · cases x'.s_eq; exact (p.ne (q.children (.two _ _) (.two _ _)).1).elim
    · obtain ⟨_,rfl,a⟩ := x'.one
      exact ⟨_,_,_,_,a,y',q.after (.single (.root _ _ _)) (.single (.root _ _ _))⟩
    · obtain ⟨_,_,v',l,m⟩ := x'.head v
      cases l.tower wt
      exact (p.late m (y'.app p.twin) wt (p.wide.up _)
        (q.after ((v.red.left _).left _) ((v'.red.left _).left _))).elim
  induction settles a generalizing b with
  | stop k0 =>
    exact (p.ne (j.stable k0 (by
      intro _ _ e
      obtain ⟨_,_,q,_⟩ := k.symm.head e
      exact k0 _ _ q)).2).elim
  | seed m n =>
    have h : ∀ i, Ready (G i) := by
      intro i
      cases i with
      | zero => exact .inr (.inr ⟨_,_,.two _ _,.succ .base⟩)
      | succ => exact .inr (.inr ⟨_,_,.two _ _,.base⟩)
    cases m with
    | zero => exact step k j (z_zero _) (h _)
    | succ => exact step k j (z_succ _ _) (h _)
  | @more t x y e _ ih =>
    by_cases v : Ready x
    · exact step k j e v
    obtain ⟨_,_,e',x',y'⟩ := k.head e
    have h : ¬ HasHead (x ⬝ z) := fun j => v ((has_wide p.wide).mp j)
    have m := j.after (e.burst _) (e'.burst _)
    exact ih y' (m.stable (stable_none h) (stable_none ((x'.app p.twin).none h))).2

theorem cold {a b} (p : Persistent z w) (k : Twin a b)
    (d : Dull z) (h : Join (a ⬝ z) (b ⬝ w)) : False := by
  obtain ⟨_,_,_,_,x,y,j⟩ := p.rotate k h
  exact (p.app (y.app p.twin)).carry (x.app (y.app p.twin)) (d (p.wide.up _)) j

theorem retain {a b} (p : Persistent z w) (k : Twin a b)
    (h : Join (a ⬝ z) (b ⬝ w)) : False := by
  obtain ⟨_,_,_,_,x,y,j⟩ := p.rotate k h
  exact (p.app (y.app p.twin)).cold (x.app (y.app p.twin)) (productDull p.wide (p.wide.up _)) j

end Persistent
end Starling.Cancel
