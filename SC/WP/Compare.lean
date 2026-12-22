import SC.WP.Descent

/-! Three comparisons at a common base, DECISION (18)–(20). -/
namespace Starling.WP
variable {x y z f a b t u v w g r l p q s : Q} {D B C A : Class}

def Rigid (D C : Class) : Prop := ∀ {p q}, D p → C q → E p q → p = q

theorem Rigid.flip (h : Rigid D C) : Rigid C D := fun p q e => (h q p e.symm).symm

theorem Rigid.sub (h : Rigid D C) (i : Sub B D) (j : Sub A C) : Rigid B A :=
  fun p q => h (i p) (j q)

structure Context (D B C A : Class) : Prop where
  left : Stage D
  right : Stage C
  ext : Extra D B
  other : Extra C A
  self : Rigid D D
  second : Rigid C C
  low : Rigid D (Grow C A)
  high : Rigid (Grow D B) C

theorem Context.flip (h : Context D B C A) : Context C A D B :=
  ⟨h.right,h.left,h.other,h.ext,h.second,h.self,Rigid.flip h.high,Rigid.flip h.low⟩

theorem Context.d (h : Context D B C A) : Closed D := h.left.closed
theorem Context.c (h : Context D B C A) : Closed C := h.right.closed
theorem Context.top (h : Context D B C A) : Closed (Grow D B) := h.ext.closed h.d

theorem Context.atBase (h : Context D B C A) (o : Origin D B f x) (t : Origin C A g x)
    (i : Edge f x l x) (j : Edge g x r x) (e : E l r) : l = r := by
  rcases o.allowed with q|⟨q,_⟩
  · exact h.low (h.d.visible q i.initial) (h.flip.top.visible t.coeff j.initial) e
  rcases t.allowed with k|⟨k,_⟩
  · exact h.high (h.top.visible o.coeff i.initial) (h.c.visible k j.initial) e
  exact e.cone (q.cone.down i.initial.le) (k.cone.down j.initial.le)

/-- Parameter regimes of the common-base comparison. -/
inductive Mode (D B C A : Class) (f g x q : Q) : Prop where
  | small : D f → D g → Mode D B C A f g x q
  | near : D f → Grow D B x → Grow D B g → Lambda x g → Grow C A q → Mode D B C A f g x q
  | actual : Origin D B f x → Origin C A g x → Mode D B C A f g x q

theorem Mode.acc (k : Mode D B C A f g x q) (h : Context D B C A) :
    Acc Falls f ∧ Acc Falls g := by
  cases k with
  | small i j => exact ⟨h.left.falls i,h.left.falls j⟩
  | near i _ j => exact ⟨h.left.falls i,(h.left.grow h.ext).falls j⟩
  | actual i j => exact ⟨(h.left.grow h.ext).falls i.coeff,(h.right.grow h.other).falls j.coeff⟩

def Continue (D B C A : Class) (f g x : Q) : Prop :=
  ∃ a b v l r, Shift f x a v l ∧ Shift g x b v r ∧ (Falls a f ∨ Falls b g) ∧
    Mode D B C A a b v r ∧ E l r ∧ l ≠ r

theorem Context.restart (h : Context D B C A) (m : Heavy x) (k : Mode D B C A f g x q)
    (i : Zone f x p) (j : Zone g x q) (e : E p q) (n : p ≠ q) :
    Continue D B C A f g x := by
  cases k with
  | small a b =>
    obtain ⟨_,_,_,s,c,d,r,u⟩ := i.path.bad j.path (edgeSplits ..) (edgeSplits ..) e n
    rcases s.eq_or with eq|lt
    · subst_vars
      exact (u (h.self (h.d.visible a c.initial) (h.d.visible b d.initial) r)).elim
    obtain ⟨_,_,_,w,z,y⟩ := commonDescent m c d r u lt
    exact ⟨_,_,_,_,_,w,z,y,.small (w.keep h.d a) (z.keep h.d b),r,u⟩
  | near a b k o t =>
    have pth := j.path.merge (h.flip.top.segment t j.le) (edgeSplits ..) (internalSplits _)
    obtain ⟨_,_,_,s,c,⟨d,v⟩,r,u⟩ := i.path.bad pth (edgeSplits ..)
      ((edgeSplits ..).both (internalSplits _)) e n
    rcases s.eq_or with eq|lt
    · subst_vars
      exact (u (h.low (h.d.visible a c.initial) v.holds.1 r)).elim
    obtain ⟨_,_,_,w,z,y⟩ := commonDescent m c d r u lt
    refine ⟨_,_,_,_,_,w,z,y,?_,r,u⟩
    rcases z.near h.d h.ext k o with p|⟨p,q⟩
    · exact .small (w.keep h.d a) p
    have j := w.origin h.d h.ext (.small _ a b m)
    exact .near (w.keep h.d a) j.base p q v.holds.1
  | actual a b =>
    obtain ⟨_,_,_,s,c,d,r,u⟩ := i.path.bad j.path (edgeSplits ..) (edgeSplits ..) e n
    rcases s.eq_or with eq|lt
    · subst_vars
      exact (u (h.atBase a b c d r)).elim
    obtain ⟨_,_,_,w,z,y⟩ := commonDescent m c d r u lt
    exact ⟨_,_,_,_,_,w,z,y,.actual (w.origin h.d h.ext a) (z.origin h.c h.other b),r,u⟩

theorem pairInd {P : Q → Q → Prop} (kf : Acc Falls f) (kg : Acc Falls g)
    (step : ∀ f g, (∀ a b, (a = f ∨ Lower f a) → (b = g ∨ Lower g b) →
      (Falls a f ∨ Falls b g) → P a b) → P f g) : P f g := by
  induction kf generalizing g with
  | intro f _ i =>
    induction kg with
    | intro g h j =>
      apply step
      intro a b m n r
      rcases r with d|d
      · rcases n with rfl|u
        · exact i _ d (.intro _ h)
        exact i _ d (h _ u.fall)
      rcases m with rfl|u
      · exact j _ d
      exact i _ u.fall (h _ d)

theorem Context.common (h : Context D B C A) (m : Heavy x) (k : Mode D B C A f g x q)
    (i : Zone f x p) (j : Zone g x q) (e : E p q) : p = q := by
  let P := fun f g => ∀ {x p q}, Heavy x → Mode D B C A f g x q →
    Zone f x p → Zone g x q → E p q → p = q
  obtain ⟨u,v⟩ := k.acc h
  suffices P f g from this m k i j e
  apply pairInd u v
  intro f g ih x p q m k i j e
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,_,_,_,a,b,t,y,r,d⟩ := h.restart m k i j e n
  exact d (ih _ _ a.coeff b.coeff t (m.up a.le) y a.zone b.zone r)

theorem Context.same (h : Context D B C A) (o : Origin D B f x) (t : Origin C A g x)
    (i : Edge f x l w) (j : Edge g x r w) (e : E l r) : l = r :=
  e.cancel (h.common o.heavy (.actual o t) i.top j.top (e.mul (.refl _)))

end Starling.WP
