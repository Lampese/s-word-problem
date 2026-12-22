import SC.WP.History

/-! A successor layer. We use the whole zone of each generating edge
as a single inductive clause. -/
namespace Starling.WP
variable {D B C A : Class} {x y z f a b c d t u v w g r l p q : Q} {P : Edges}

def Sub (D C : Class) := ∀ {x}, D x → C x

theorem Sub.refl (D : Class) : Sub D D := fun p => p
theorem Sub.trans (i : Sub D C) (j : Sub C B) : Sub D B := fun p => j (i p)

/-- Edge labels which can be refined within a given class. -/
def Internal (D : Class) : Edges := fun f z =>
  ∃ P : Edges, Splits P ∧ (∀ {a b}, P a b → D a ∧ D (a ◆ b)) ∧ P f z

theorem internalSplits (D) : Splits (Internal D) :=
  ⟨fun ⟨_,i,j,q⟩ => ⟨_,i,j,i.lower q⟩,fun ⟨_,i,j,q⟩ => ⟨_,i,j,i.upper q⟩⟩

theorem Internal.holds (i : Internal D f z) : D f ∧ D (f ◆ z) := by
  obtain ⟨_,_,p,q⟩ := i
  exact p q

theorem Internal.up (i : Internal D f z) (h : Sub D C) : Internal C f z := by
  obtain ⟨_,s,p,q⟩ := i
  exact ⟨_,s,fun v => ⟨h (p v).1,h (p v).2⟩,q⟩

theorem Path.finish (h : Path P x t) (p : D x) (q : ∀ {a b}, P a b → D (a ◆ b)) :
    D t := by
  obtain ⟨_,i⟩ := h
  induction i with
  | nil => exact p
  | cons k _ _ _ j => exact j (q k)

structure Closed (D : Class) : Prop where
  root : D S
  down : ∀ {x y}, D y → x ⊑ᵣ y → D x
  left : ∀ {a b}, D (S ◆ a ◆ b) → D a
  paths : ∀ {t}, D t → Path (Internal D) S t

theorem Closed.visible (h : Closed D) (p : D y) (i : x ≼ᵥ y) : D x := h.down p i.le
theorem Closed.unary (h : Closed D) (p : D y) (i : S ◆ x ⊑ᵣ y) : D x :=
  h.down p ((WP.down _ _).trans i)

theorem Closed.segment (h : Closed D) (k : D t) (i : x ⊑ᵣ t) : Path (Internal D) x t :=
  ((h.paths k).cut (internalSplits _) (least _) i).2

def Special (x f : Q) : Prop := Lambda x f ∧ Quiet f ∧ Cold f

def Rule (D : Class) (f x : Q) : Prop :=
  ∀ {c}, S ◆ c ≼ᵥ f → c ⊑ᵣ x ∨ D c ∨ Special x c

def Admit (D : Class) (f x : Q) : Prop := D f ∨ Lambda x f ∧ Rule D f x

theorem Rule.reach (i : Rule D f x) (j : p ≼ᵥ f) : Rule D p x :=
  fun k => i (k.trans j)

theorem Closed.rule (d : Closed D) (k : D f) (x : Q) : Rule D f x :=
  fun i => .inr (.inl (d.unary k i.le))

theorem Admit.below (D : Class) (h : f ⊑ᵣ x) : Admit D f x :=
  .inr ⟨.inl h,fun i => .inl ((down ..).trans (i.le.trans h))⟩

inductive Grow (D B : Class) : Class where
  | prev {t : Q} : D t → Grow D B t
  | light {f z : Q} : Grow D B z → Light z → D f → (Fixed f ∨ B f) → Grow D B (f ◆ z)
  | zone {f x t : Q} : Grow D B x → Grow D B f → Heavy x → Admit D f x → Zone f x t →
      Grow D B t

theorem growSub (D B : Class) : Sub D (Grow D B) := fun h => .prev h

structure Origin (D B : Class) (f x : Q) : Prop where
  base : Grow D B x
  coeff : Grow D B f
  heavy : Heavy x
  allowed : Admit D f x

theorem Origin.zone (o : Origin D B f x) (i : Zone f x t) : Grow D B t :=
  .zone o.base o.coeff o.heavy o.allowed i

theorem Origin.top (o : Origin D B f x) : Grow D B (f ◆ x) :=
  o.zone (Edge.root _ _).top

theorem Origin.small (B : Class) (k : D f) (p : Grow D B x) (q : Heavy x) :
    Origin D B f x := ⟨p,.prev k,q,.inl k⟩

/-- Conditions on an optional extra set of operators at a light base. -/
structure Extra (D B : Class) : Prop where
  small : Sub B D
  heads : ∀ {f}, B f → Dead f ∨ ∃ a b, f = S ◆ a ◆ b ∧ B b
  upper : ∀ {a b z}, B (S ◆ a ◆ b) → Light z → Grow D B z → Origin D B (a ◆ z) (b ◆ z)

theorem Extra.lower (h : Extra D B) (k : B (S ◆ a ◆ b)) : B b := by
  obtain d|⟨_,_,e,w⟩ := h.heads k
  · exact (d (.two _ _)).elim
  exact (binary_inj e).2.symm ▸ w

theorem Extra.noOne (h : Extra D B) (k : B (S ◆ a)) : False := by
  obtain d|⟨_,_,e,_⟩ := h.heads k
  · exact d (.one _)
  exact unary_ne_two _ _ _ e

/-- Retain a layer-specific provenance for every edge. -/
inductive Generated (D B : Class) : Edges where
  | prev {f z : Q} : Internal D f z → Generated D B f z
  | light {f z : Q} : Grow D B z → Light z → D f → (Fixed f ∨ B f) → Generated D B f z
  | edge {f x l w : Q} : Origin D B f x → Edge f x l w → Generated D B l w

theorem Generated.top (h : Generated D B l w) : Grow D B (l ◆ w) := by
  cases h with
  | prev q => exact .prev q.holds.2
  | light i j k m => exact .light i j k m
  | edge o h => exact o.zone h.top

theorem Extra.splits (h : Extra D B) : Splits (Generated D B) := by
  constructor
  · intro a b z q
    cases q with
    | prev i => exact .prev ((internalSplits _).lower i)
    | light i j _ k =>
      have m := h.lower (k.resolve_left (fun f => f _ _ rfl))
      exact .light i j (h.small m) (.inr m)
    | edge o e => exact .edge o ((edgeSplits ..).lower e)
  intro a b z q
  cases q with
  | prev i => exact .prev ((internalSplits _).upper i)
  | light i j _ k =>
    have u := h.upper (k.resolve_left (fun f => f _ _ rfl)) j i
    exact .edge u (.root _ _)
  | edge o e => exact .edge o ((edgeSplits ..).upper e)

theorem Closed.generate (d : Closed D) (k : Grow D B t) : Path (Generated D B) S t := by
  induction k with
  | prev i => exact (d.paths i).mono (fun j => .prev j)
  | light v l f b i => exact i.append (.one (.light v l f b))
  | zone x f h a z i _ =>
    exact i.append (z.path.mono (fun q => .edge ⟨x,f,h,a⟩ q))

theorem Extra.down (h : Extra D B) (d : Closed D) (k : Grow D B t) (p : x ⊑ᵣ t) :
    Grow D B x :=
  ((d.generate k).cut h.splits (least _) p).1.finish (.prev d.root)
    (fun q => q.top)

end Starling.WP
