import SC.WP.Layer

/-! The two invariants of the successor construction. The induction
tracks the base and the coefficient together, so no closure principle
is used before it has been proved. -/
namespace Starling.WP
variable {D B C A : Class} {x y z f a b c d t u v w g r l p q : Q}

def Invariant (D B : Class) (t : Q) : Prop :=
  ∀ {a b}, S ◆ a ◆ b ⊑ᵣ t → ¬a ⊑ᵣ b → D a ∨ (Grow D B a ∧ Special b a)

theorem Invariant.down (h : Invariant D B t) (p : x ⊑ᵣ t) : Invariant D B x :=
  fun i j => h (i.trans p) j

theorem Closed.invariant (d : Closed D) (p : D t) (B : Class) : Invariant D B t :=
  fun h _ => .inl (d.left (d.down p h))

theorem Invariant.child (h : Invariant D B t) (p : S ◆ a ◆ b ⊑ᵣ t)
    (k : ¬ a ⊑ᵣ b) : Grow D B a :=
  (h p k).elim (fun i => .prev i) And.left

theorem Origin.rule (o : Origin D B f x) (d : Closed D) : Rule D f x :=
  o.allowed.elim (fun p => d.rule p _) (fun v => v.2)

theorem heavyEntry (d : Closed D) (h : Extra D B) (k : Grow D B f) (r : Rule D f x)
    (i : S ◆ a ◆ x ⊑ᵣ f ◆ x) (j : ¬ a ⊑ᵣ x) :
    D a ∨ (Grow D B a ∧ Special x a) := by
  have p := (i.terminal (.one _)).reach
  rcases (r p).resolve_left j with q|q
  · exact .inl q
  exact .inr ⟨h.down d k ((WP.down ..).trans p.le),q⟩

theorem heavyNew (d : Closed D) (h : Extra D B) (m : Heavy x) (k : Grow D B f)
    (r : Rule D f x) (i : S ◆ a ◆ b ⊑ᵣ f ◆ x) (j : ¬ a ⊑ᵣ b) (p : x ⊑ᵣ b) :
    D a ∨ (Grow D B a ∧ Special b a) := by
  cases p.antisymm (m.unordered i j)
  exact heavyEntry d h k r i j

theorem Invariant.extend (w : Invariant D B x) (d : Closed D) (h : Extra D B)
    (m : Heavy x) (k : Grow D B f) (r : Rule D f x) : Invariant D B (f ◆ x) := by
  intro a b i j
  rcases (WP.down ..).side ((WP.down _ _).trans i) with p|p
  · exact heavyNew d h m k r i j p
  exact w (i.cover (WP.down ..) p) j

/-- At the first upper subinterval the heavy test already applies. -/
theorem Extra.newAbove (h : Extra D B) (d : Closed D) (q : B f) (m : Light z)
    (k : Grow D B z) (i : S ◆ a ◆ b ⊑ᵣ f ◆ z) (j : ¬ a ⊑ᵣ b)
    (p : z ⊏ᵣ b) : D a ∨ (Grow D B a ∧ Special b a) := by
  obtain ⟨_,u,v⟩ := p.first ((WP.down _ _).trans i)
  induction u with
  | refl => exact ((under ..).not_ge (i.trans v)).elim
  | step _ ih =>
    rw [expand] at i
    rcases i.side (WP.down ..) with e|e
    · exact ih (h.lower q) e v
    have o := h.upper q m k
    exact heavyNew d h o.heavy o.coeff (o.rule d) i j ((Fixed.one _).adj e)

theorem Extra.drop (h : Extra D B) (p : B x) (i : Drop x y) : B y := by
  induction i with
  | refl => exact p
  | step _ k => exact k (h.lower p)

theorem Invariant.light (w : Invariant D B z) (d : Closed D) (h : Extra D B)
    (k : Grow D B z) (m : Light z) (p : D f) (r : Fixed f ∨ B f) :
    Invariant D B (f ◆ z) := by
  intro a b i j
  rcases (WP.down ..).side ((WP.down _ _).trans i) with u|u
  · rcases u.eq_or with e|e
    · subst b
      exact heavyEntry d h (.prev p) (d.rule p _) i j
    rcases r with l|l
    · exact (e.not_ge (l.adj ((under ..).thenLe i))).elim
    exact h.newAbove d l m k i j e
  exact w (i.cover (WP.down ..) u) j

def Partners (D : Class) (f x : Q) : Prop :=
  ∀ {a b}, S ◆ a ◆ b ≼ᵥ f → ¬ a ⊑ᵣ b → (D a ∧ D b) ∨ Lambda x b

structure Control (D B : Class) (f x : Q) : Prop where
  coeff : Grow D B f
  base : Grow D B x
  heavy : Heavy x
  rule : Rule D f x
  partners : Partners D f x
  cf : Invariant D B f
  bx : Invariant D B x

theorem Origin.control (o : Origin D B f x) (d : Closed D)
    (p : Invariant D B f) (q : Invariant D B x) : Control D B f x := by
  refine ⟨o.coeff,o.base,o.heavy,o.rule d,?_,p,q⟩
  intro a b i _
  rcases o.allowed with r|⟨r,_⟩
  · have c := d.down r i.le
    exact .inl ⟨d.left c,d.down c (WP.down ..)⟩
  exact .inr (r.down ((WP.down ..).trans i.le))

theorem Control.reach (c : Control D B f x) (d : Closed D) (h : Extra D B)
    (i : l ≼ᵥ f) : Control D B l x :=
  ⟨h.down d c.coeff i.le,c.base,c.heavy,Rule.reach c.rule i,
   fun j => c.partners (j.trans i),Invariant.down c.cf i.le,c.bx⟩

theorem Control.top (c : Control D B f x) (d : Closed D) (h : Extra D B) :
    Invariant D B (f ◆ x) :=
  Invariant.extend c.bx d h c.heavy c.coeff c.rule

theorem Control.unordered (c : Control D B f x)
    (i : S ◆ a ◆ b ≼ᵥ f) (j : ¬ a ⊑ᵣ b) :
    D a ∨ (Grow D B a ∧ Special b a ∧ Lambda x b) := by
  rcases c.partners i j with p|p
  · exact .inl p.1
  rcases c.cf i.le j with q|q
  · exact .inl q
  exact .inr ⟨q.1,q.2,p⟩

theorem Control.leftOrigin (c : Control D B f x) (i : S ◆ a ◆ b ≼ᵥ f)
    (j : ¬a ⊑ᵣ b) : Origin D B a x := by
  rcases c.unordered i j with q|⟨q,⟨m,n,_⟩,p⟩
  · exact .small _ q c.base c.heavy
  exact ⟨c.base,q,c.heavy,.inr ⟨p.trans m,fun r => (n.one r).elim⟩⟩

theorem Control.upper (c : Control D B f z) (d : Closed D) (h : Extra D B)
    (k : S ◆ a ◆ b ≼ᵥ f)
    (put : ∀ {p}, p ≼ᵥ f → Grow D B (p ◆ z)) : Control D B (a ◆ z) (b ◆ z) := by
  have r : b ≼ᵥ f := (Reach.right (.refl _)).trans k
  have q : Grow D B (a ◆ z) ∧ Invariant D B (a ◆ z) := by
    by_cases v : a ⊑ᵣ b
    · have l := (Reach.left v (.refl _)).trans k
      exact ⟨put l,(c.reach d h l).top d h⟩
    have o := c.leftOrigin k v
    exact ⟨o.top,Invariant.extend c.bx d h c.heavy o.coeff (o.rule d)⟩
  refine ⟨q.1,put r,c.heavy.add _,?_,?_,q.2,(c.reach d h r).top d h⟩
  · intro _ i
    exact .inl ((c.heavy.unary i).trans (WP.down ..))
  intro _ _ i j
  exact .inr (.inl ((c.heavy.unordered i.le j).trans (WP.down ..)))

theorem Origin.induct (o : Origin D B f x) (d : Closed D) (h : Extra D B)
    (p : Invariant D B f) (q : Invariant D B x) (i : Hist f x g w) :
    Control D B g w := by
  induction i with
  | start => exact o.control d p q
  | step r v ih => exact ih.upper d h v (fun a => o.zone (r.edge a).top)

theorem Origin.edgeInv (o : Origin D B f x) (d : Closed D) (h : Extra D B)
    (p : Invariant D B f) (q : Invariant D B x) (i : Edge f x l w) :
    Control D B l w := by
  obtain ⟨_,u,v⟩ := i
  exact (o.induct d h p q u).reach d h v

theorem Extra.invariant (h : Extra D B) (d : Closed D) (k : Grow D B t) :
    Invariant D B t := by
  induction k with
  | prev p => exact d.invariant p _
  | light v l f b i => exact i.light d h v l f b
  | @zone f x t i j m a z p q =>
    have o : Origin D B f x := ⟨i,j,m,a⟩
    obtain ⟨_,_,_,r,w⟩ := z
    intro _ _ u
    exact (o.edgeInv d h q p r).top d h (u.trans w)

theorem Origin.edge (o : Origin D B f x) (d : Closed D) (h : Extra D B)
    (i : Edge f x l w) : Control D B l w :=
  o.edgeInv d h (h.invariant d o.coeff) (h.invariant d o.base) i

theorem Extra.coeff (h : Extra D B) (d : Closed D) (i : Generated D B l w) :
    Grow D B l := by
  cases i with
  | prev p => exact .prev p.holds.1
  | light _ _ k => exact .prev k
  | edge o k => exact (o.edge d h k).coeff

theorem Extra.closed (h : Extra D B) (d : Closed D) : Closed (Grow D B) := by
  refine ⟨.prev d.root,fun p i => h.down d p i,?_,?_⟩
  · intro a b p
    by_cases i : a ⊑ᵣ b
    · exact h.down d p (i.trans (WP.down ..))
    exact Invariant.child (h.invariant d p) (.refl _) i
  intro t p
  apply (d.generate p).mono
  intro a b k
  exact ⟨_,h.splits,fun q => ⟨h.coeff d q,q.top⟩,k⟩

theorem Generated.locate (i : Generated D B l w) (n : ¬ D l) :
    ∃ f x, Origin D B f x ∧ Edge f x l w := by
  cases i with
  | prev p => exact (n p.holds.1).elim
  | light _ _ k => exact (n k).elim
  | edge o k => exact ⟨_,_,o,k⟩

end Starling.WP
