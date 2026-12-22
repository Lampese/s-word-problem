import SC.Window
import SC.Row.Edge

/-!
Right rays over a base with a dull suffix. They cannot introduce
a new ready term except by applying a single tower to the base.
-/
namespace Starling
open BT

theorem Stable.below {x f z} (k : Stable f) (p : Below x (f ⬝ z)) :
    Join x (f ⬝ z) ∨ Below x z := by
  obtain ⟨_,_,a,b,h⟩ := p
  obtain ⟨_,_,rfl,_,e⟩ := k.split b
  cases h with
  | here => exact .inl ⟨_,a,b⟩
  | up _ t => exact .inr ⟨_,_,a,e,t⟩

theorem RayPath.under {f x} (p : RayPath f x) : Below x f := by
  induction p with
  | refl => exact Suffix.here.toBelow
  | cons h _ i => exact i.trans ((Suffix.up _ .here).toBelow.trans h.red.join.symm.below)

def Protected (z) := ∃ d, Dull d ∧ Below d z

namespace Protected

theorem up {z v} (h : Protected z) (p : Below z v) : Protected v := by
  obtain ⟨d,a,k⟩ := h
  exact ⟨d,a,k.trans p⟩

theorem add {z} (h : Protected z) (f) : Protected (f ⬝ z) :=
  h.up (Suffix.up _ .here).toBelow

theorem wide {z} (h : Protected z) : Wide z := by
  obtain ⟨_,d,_,_,l,r,k⟩ := h
  intro t
  cases (towerNormal t).eq r
  exact Row.wideUp k (wide_red (Row.dullWide d) l) t

theorem child {p x y q t} (k : Protected p) (e : Eval p (s ⬝ x ⬝ y)) (w : Wide q)
    (u : Eval (x ⬝ q ⬝ (y ⬝ q)) t) : Protected y := by
  obtain ⟨d,a,m⟩ := k
  have b : Stable (s ⬝ x) := by intro _ _ l; cases l.one_inv
  rcases b.below (m.trans e.red.join.below) with j|h
  · have c := ((j.trans e.red.join.symm).app (.refl q)).sensible.none (a w)
    exact (c ⟨_,.push e u⟩).elim
  exact ⟨d,a,h⟩

inductive Span (z : Term) : Term → Prop where
  | base : Span z z
  | single (f) : Span z (f ⬝ z)
  | more {g v} : Protected g → Span z v → Span z (g ⬝ v)

theorem Span.suf {z v} (h : Span z v) : Suffix z v := by
  induction h with
  | base => exact .here
  | single => exact .up _ .here
  | more _ _ i => exact .up _ i

theorem Span.protected {z v} (h : Span z v) (q : Protected z) : Protected v := by
  induction h with
  | base => exact q
  | single => exact q.add _
  | more _ _ i => exact i.add _

theorem Span.next {z t x y} (q : Protected z) (m : Span z t) (n : t ≠ z)
    (e : Eval t (s ⬝ x ⬝ y)) : Span z y := by
  suffices ∀ {t u}, Eval t u → ∀ {x y}, u = s ⬝ x ⬝ y → Span z t → t ≠ z → Span z y from
    this e rfl m n
  clear t x y m n e
  intro t u e
  induction e with
  | zero | one => intro _ _ h; cases h
  | two =>
    rintro _ _ h d n
    cases h
    cases d with
    | base => contradiction
    | single => exact .base
    | more _ k => exact k
  | @push f a b v _ e l _ ih =>
    rintro _ _ h d n
    have d' : Span z (a ⬝ v ⬝ (b ⬝ v)) := by
      cases d with
      | base => contradiction
      | single => exact .more (q.add _) (.single _)
      | more p k =>
        have w := k.protected q
        exact .more (w.add _) (.more (p.child e w.wide l) k)
    apply ih h d'
    intro k
    apply n
    exact (d.suf.cases'.resolve_right (fun m => no_proper_join m
      (k ▸ (Jump.root (z := v) e).red.join.symm))).symm

theorem ray {z f t} (q : Protected z) (p : RayPath (f ⬝ z) t) (r : Ready t) :
    Below t z ∨ ∃ a, Tower a ∧ t = a ⬝ z := by
  suffices ∀ {g}, RayPath g t → Span z g → Below t z ∨ ∃ a, Tower a ∧ t = a ⬝ z
    from this p (.single _)
  clear p f
  intro g h
  induction h with
  | refl =>
    intro d
    cases d with
    | base => exact .inl Suffix.here.toBelow
    | single => exact .inr ⟨_,(ready_wide q.wide).mp r,rfl⟩
    | more p k => exact (p.wide ((ready_wide (k.protected q).wide).mp r)).elim
  | @cons f _ _ _ h t i =>
    intro d
    by_cases n : f = z
    · subst z
      exact .inl (RayPath.cons h t).under
    exact i r (d.next q n h)

end Protected
end Starling

namespace Starling
open BT

theorem Stable.seen {p y f z t} (k : Stable p) (e : Join y z)
    (a : Below (p ⬝ y) t) (b : Below (f ⬝ z) t) :
    ∃ r, RayPath f r ∧ Join p r := by
  obtain ⟨_,_,u,v,j⟩ := a.shared_rays b e
  cases u with
  | refl => exact ⟨_,v,j⟩
  | cons h => exact (k _ _ h).elim

theorem Protected.unary {z f a t v} (q : Protected z)
    (h : Below (s ⬝ a ⬝ v) t) (m : Below (f ⬝ z ⬝ v) t) :
    Below a z := by
  have k : Stable (s ⬝ a) := by intro _ _ e; cases e.one_inv
  obtain ⟨r,p,j⟩ := k.seen (.refl _) h m
  obtain ⟨b,rfl,_⟩ := j.sensible.one
  rcases q.ray p (.inr (.inl ⟨_,rfl⟩)) with l | ⟨_,_,e⟩
  · exact (Suffix.up _ .here).toBelow.trans (j.below.trans l)
  cases e
  have k' : Stable s := by intro _ _ e; cases e
  exact (j.stable k' k').2.below

/-- Above a protected boundary, the first argument of every new
two-argument head is an earlier point of the same right spine. -/
theorem Protected.ordered {z f v a b} (q : Protected z)
    (p : Below v (f ⬝ z)) (e : Eval v (s ⬝ a ⬝ b)) (n : ¬Below b z) :
    Below a b := by
  have i := e.red.join.symm.below.trans p
  have k := (Suffix.up _ .here).toBelow.trans i
  obtain ⟨x,w,j,l,m⟩ := k.division n (fun u =>
    no_proper_join ⟨_,.here⟩ ((Suffix.up _ .here).toBelow.antisymm (i.trans u.symm.below)))
  exact ((q.up j).unary i m).trans l

theorem Protected.guarded {z f v a b} (q : Protected z) (u : Below f z)
    (p : Below v (f ⬝ z)) (e : Eval v (s ⬝ a ⬝ b)) (n : ¬Below v z) :
    Below a b := by
  by_cases h : Below b z
  · have k : Stable (s ⬝ a) := by intro _ _ i; cases i.one_inv
    have j : Below z b := by
      have t : Below z (f ⬝ z) := (Suffix.up f .here).toBelow
      rcases (t.compare p).resolve_right n with m
      exact (k.below (m.trans e.red.join.below)).resolve_left
        (fun l => n (e.red.join.below.trans l.symm.below))
    obtain ⟨_,l,i⟩ := k.seen (h.antisymm j) (e.red.join.symm.below.trans p) Suffix.here.toBelow
    exact (Suffix.up _ .here).toBelow.trans (i.below.trans (l.under.trans (u.trans j)))
  exact q.ordered p e h

end Starling
