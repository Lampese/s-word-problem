import SC.Socket

/-!
The bottom coefficients must meet along their second-child paths.
Synchronizing clocks gives a terminating algorithm, including when
both paths are infinite.
-/
namespace Starling
open BT Ray

theorem RayPath.clock {t u} (p : RayPath t u) : (Ray.clock t).infinite = (Ray.clock u).infinite :=
  (clock_path p).1

theorem z_to_zero (i j) : RayPath (Z i j) (Z 0 j) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact .cons (z_succ i j) ih

theorem z_later {i j n} (h : j ≤ n) : RayPath (Z i j) (Z 0 n) := by
  induction h with
  | refl => exact z_to_zero _ _
  | step h ih => exact ih.trans (.cons (z_zero _) (z_to_zero _ _))

def Ends (t u) := ∃ x y, RayPath t x ∧ RayPath u y ∧
  ((Stable x ∧ Stable y) ∨ x = y) ∧ (clock x).time = (clock y).time

theorem paths_end {t u} (h : (clock t).infinite = (clock u).infinite) : Ends t u := by
  obtain ⟨_,x,q,r⟩ := scan t
  obtain ⟨_,y,m,s⟩ := scan u
  rw [q.path.clock,m.path.clock] at h
  cases r with
  | stop p =>
    cases s with
    | stop k =>
      exact ⟨_,_,q.path,m.path,.inl ⟨p,k⟩,by rw [(clock_stop p).1,(clock_stop k).1]⟩
    | seed i j e => subst y; rw [(clock_stop p).1,(clock_seed _ _).1] at h; contradiction
  | seed i j e =>
    subst x
    cases s with
    | stop k => rw [(clock_stop k).1,(clock_seed _ _).1] at h; contradiction
    | seed a b l =>
      subst y
      exact ⟨_,_,q.path.trans (z_later (Nat.le_max_left j b)),
        m.path.trans (z_later (Nat.le_max_right j b)),.inr rfl,rfl⟩

def Prior (t u) := (clock t).infinite = (clock u).infinite ∧
    (clock u).time ≤ (clock t).time ∧ ¬Same t u

theorem Prior.notSeen {t u} (h : Prior t u) : ¬Sees u t := by
  rintro ⟨x,p,k⟩
  have a := clock_same k
  obtain ⟨_,b,d⟩ := clock_path p
  have l := h.2.1
  cases d (by rw [a] at *; omega)
  exact h.2.2 k.symm

inductive Lower : (Term × Term) → (Term × Term) → Prop where
  | left {f g x y} : Prior f g → Eval f (s ⬝ x ⬝ y) → Lower (y,g) (f,g)
  | right {f g x y} : Prior g f → Eval g (s ⬝ x ⬝ y) → Lower (f,y) (f,g)

theorem Prior.more {f g u v x y} (a : RayPath f u) (b : RayPath g v)
    (k : (Stable u ∧ Stable v) ∨ u = v) (l : (clock u).time = (clock v).time)
    (p : Prior f g) (e : Eval f (s ⬝ x ⬝ y)) : RayPath y u := by
  cases a with
  | cons h j => cases e.unique h; exact j
  | refl =>
    rcases k with q|rfl
    · exact (q.1 _ _ e).elim
    have d := p.2.1
    have r := clock_path b
    cases r.2.2 (by omega)
    exact (p.2.2 (.refl _)).elim

theorem lower_acc {f g u v} (a : RayPath f u) (b : RayPath g v)
    (k : (Stable u ∧ Stable v) ∨ u = v) (l : (clock u).time = (clock v).time) :
    Acc Lower (f,g) := by
  constructor
  intro t h
  cases h with
  | left p e => exact lower_acc (p.more a b k l e) b k l
  | right p e => exact lower_acc a (p.more b a (k.imp And.symm Eq.symm) l.symm e) k l
termination_by ((clock f).time - (clock u).time).toNat + ((clock g).time - (clock v).time).toNat
decreasing_by
  · have := (clock_path (p.more a b k l e)).2.1
    rw [(clock_step e).1]; simp only [Clock.up]; omega
  · have := (clock_path (p.more b a (k.imp And.symm Eq.symm) l.symm e)).2.1
    rw [(clock_step e).1]; simp only [Clock.up]; omega

theorem lower_wf : WellFounded Lower := by
  constructor
  rintro ⟨a,b⟩
  by_cases h : (clock a).infinite = (clock b).infinite
  · obtain ⟨_,_,p,r,k,l⟩ := paths_end h
    exact lower_acc p r k l
  constructor
  intro t e
  cases e with
  | left k => exact (h k.1).elim
  | right k => exact (h k.1.symm).elim

end Starling

namespace Starling
open BT Ray

theorem Socket.clocks {f g z w a b t} (p : Socket (f ⬝ z) a t)
    (q : Socket (g ⬝ w) b t) (h : Join z w) :
    (clock f).infinite = (clock g).infinite := by
  obtain ⟨_,_,u,_,i⟩ := p
  obtain ⟨_,_,v,_,j⟩ := q
  obtain ⟨_,_,d,k,_,l,r⟩ := Trace.bottom_at u
  obtain ⟨_,_,e,m,_,n,s⟩ := Trace.bottom_at v
  have x := d.trans i.suffix.1
  have y := e.trans j.suffix.1
  cases ((Suffix.up _ .here).trans x).aligned ((Suffix.up _ .here).trans y)
    (k.symm.trans (h.trans m))
  cases above_unique x y
  rw [l.clock,n.clock,clock_same (sensible_same (r.trans s.symm).sensible)]

def Anchored (f g z w a b t) :=
  Socket (f ⬝ z) a t ∧ Socket (g ⬝ w) b t ∧ Join z w

namespace Anchored

theorem flip {f g z w a b t} (p : Anchored f g z w a b t) :
    Anchored g f w z b a t := ⟨p.2.1,p.1,p.2.2.symm⟩

theorem move {f g z w a b t x y} (p : Anchored f g z w a b t)
    (h : Prior f g) (e : Eval f (s ⬝ x ⬝ y)) : Anchored y g z w a b t :=
  ⟨(p.1.force p.2.1 p.2.2 h.notSeen (.root e)).down (.up _ .here),p.2⟩

theorem result {f g z w a b t} (p : Anchored f g z w a b t)
    (h : Same f g) : Join f g := h.bottom p.2.2 p.1.below p.2.1.below

end Anchored

inductive Meeting (f g : Term) where
  | none (n : ∀ {z w a b t}, Anchored f g z w a b t → False)
  | hit (x y : Term) (l r : List Term) (p : Items f l x) (q : Items g r y)
      (h : Same x y)
      (keep : ∀ {z w a b t}, Anchored f g z w a b t → Anchored x y z w a b t)

def Meeting.flip {f g} : Meeting f g → Meeting g f
  | .none p => .none (fun a => p a.flip)
  | .hit x y l r p q h k => .hit y x r l q p h.symm (fun a => (k a.flip).flip)

def Meeting.before {f g x y} (k : Prior f g) (e : Eval f (s ⬝ x ⬝ y)) :
    Meeting y g → Meeting f g
  | .none p => .none (fun a => p (a.move k e))
  | .hit u v l r p q h i => .hit u v (x::l) r (.more e p) q h (fun a => i (a.move k e))

section
local instance (priority := high) : WellFoundedRelation (Term × Term) where
  rel := Lower
  wf := lower_wf

def meet (f g : Term) : Meeting f g :=
  if v : (clock f).infinite = (clock g).infinite then
    let _ := decideSame f g
    if h : Same f g then .hit f g [] [] (.done _) (.done _) h id
    else if le : (clock g).time ≤ (clock f).time then
      have k : Prior f g := ⟨v,le,h⟩
      match peek f with
      | .fixed p => .none (fun a => a.1.impossible a.2.1 a.2.2 k.notSeen p)
      | .two x y e => Meeting.before k e (meet y g)
    else
      have k : Prior g f := ⟨v.symm,by omega,fun m => h m.symm⟩
      match peek g with
      | .fixed p => .none (fun a => a.2.1.impossible a.1 a.2.2.symm k.notSeen p)
      | .two x y e => (Meeting.before k e (meet f y).flip).flip
  else .none (fun a => v (a.1.clocks a.2.1 a.2.2))
termination_by (f,g)
decreasing_by
  · exact Lower.left k e
  · exact Lower.right k e
end

end Starling
