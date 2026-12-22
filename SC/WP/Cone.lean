import SC.WP.Align

/-! The cone of ordered splits. No hypothesis about the operators' head
normal forms is required. -/
namespace Starling.WP
variable {f g x y z u v t a b c d w : Q}

def AtBase (f z : Q) : Edges := fun a b => z ⊑ᵣ b ∧ (b = z → Drop f a)

theorem atBaseSplits (f z : Q) : Splits (AtBase f z) := by
  constructor
  · intro a b v h
    exact ⟨h.1,fun k => (h.2 k).trans (.step (.refl _))⟩
  intro a b v h
  have p := h.1.thenLt (under b v)
  exact ⟨p.le,fun k => (p.ne k.symm).elim⟩

theorem Lo.initial (p : z ⊑ᵣ x) (q : x ⊑ᵣ f ◆ z) : Path (AtBase f z) z x :=
  ((Path.one (P := AtBase f z) (f := f) (z := z) ⟨.refl _,fun _ => .refl _⟩).cut
    (atBaseSplits f z) p q).1

theorem Lt.first (p : z ⊏ᵣ x) (q : x ⊑ᵣ f ◆ z) : ∃ h, Drop f h ∧ h ◆ z ⊑ᵣ x := by
  obtain ⟨_,i,j⟩ := (p.le.initial q).start p
  exact ⟨_,i.2 rfl,j⟩

theorem Lo.shared (p : t ⊑ᵣ f ◆ z) (q : t ⊑ᵣ g ◆ z) (k : z ⊏ᵣ t) :
    ∃ h, Drop f h ∧ Drop g h := by
  obtain ⟨_,i,a⟩ := k.first p
  obtain ⟨_,j,b⟩ := k.first q
  obtain ⟨_,m,n⟩ := a.rays b
  exact ⟨_,i.trans m,j.trans n⟩

theorem Lo.reflectPart (h : f ⊑ᵣ g) (p : t ⊑ᵣ f ◆ z) (q : t ⊑ᵣ g ◆ z)
    (k : z ⊏ᵣ t) : f ◆ z ⊑ᵣ g ◆ z := by
  obtain ⟨_,m,n⟩ := p.shared q k
  exact (n.between m.le h).1.mul _

theorem Run.extendBase {l : Trail} (h : Run Join AnyEdge x y l) (p : z ⊏ᵣ x) :
    Run Join (AtBase f z) x y l := by
  induction h with
  | nil => exact .nil _
  | cons _ a b _ i =>
    exact .cons ⟨p.le,fun e => (p.ne e.symm).elim⟩ a b (i (p.trans (under ..)))

theorem E.cross (e : E x y) (i : z ⊏ᵣ x) (j : x ⊑ᵣ f ◆ z)
    (k : z ⊏ᵣ v) (m : v ⊑ᵣ g ◆ z) (n : v ⊑ᵣ y) :
    ∃ p q, Drop f p ∧ Drop g q ∧ E p q := by
  obtain ⟨_,d⟩ := n.path
  have a := i.le.initial j
  have b := (k.le.initial m).append ⟨_,d.extendBase k⟩
  obtain ⟨_,l,r⟩ := a.aligned b (atBaseSplits ..) (atBaseSplits ..) e
  obtain ⟨_,_,p,q,t⟩ := l.firstE r i
  exact ⟨_,_,p.2 rfl,q.2 rfl,t⟩

theorem E.rays (e : E x y) (i : z ⊏ᵣ x) (j : x ⊑ᵣ f ◆ z)
    (k : z ⊏ᵣ y) (m : y ⊑ᵣ g ◆ z) :
    ∃ p q, Drop f p ∧ Drop g q ∧ E p q := e.cross i j k m (.refl _)

theorem E.reflect (e : E x y) (h : f ⊑ᵣ g) (i : z ⊏ᵣ x) (j : x ⊑ᵣ f ◆ z)
    (k : z ⊏ᵣ v) (m : v ⊑ᵣ g ◆ z) (n : v ⊑ᵣ y) : f ◆ z ⊑ᵣ g ◆ z := by
  obtain ⟨_,_,p,q,a⟩ := e.cross i j k m n
  cases a.chain (p.le.trans h) q.le
  exact (q.between p.le h).1.mul _

def Cone (w x : Q) : Prop :=
  x ⊑ᵣ w ∨ ∃ a b z, a ⊑ᵣ b ∧ b ◆ z ⊑ᵣ w ∧ x ⊑ᵣ a ◆ z

theorem Cone.extend (p : a ⊑ᵣ b) (h : x ⊑ᵣ a ◆ z) : Cone (b ◆ z) x :=
  .inr ⟨_,_,_,p,.refl _,h⟩

theorem Cone.down (h : Cone w x) (p : y ⊑ᵣ x) : Cone w y := by
  rcases h with t|⟨_,_,_,a,b,c⟩
  · exact .inl (p.trans t)
  exact .inr ⟨_,_,_,a,b,p.trans c⟩

structure Branch (w x a b z : Q) : Prop where
  lower : a ⊑ᵣ b
  source : b ◆ z ⊑ᵣ w
  target : x ⊑ᵣ a ◆ z
  outside : ¬ x ⊑ᵣ w

theorem Branch.base (h : Branch w x a b z) : z ⊑ᵣ w := (WP.down _ _).trans h.source

theorem Branch.above (h : Branch w x a b z) : z ⊏ᵣ x :=
  (h.target.side (WP.down _ _)).resolve_left fun p => h.outside (p.trans h.base)

theorem Branch.escape (h : Branch w x a b z) (e : E x y)
    (k : z ⊏ᵣ t) (p : t ⊑ᵣ w) (q : t ⊑ᵣ y) : False := by
  apply h.outside
  apply h.target.trans
  apply Lo.trans _ h.source
  rcases p.cmp h.source with i|i
  · exact e.reflect h.lower h.above h.target k i q
  exact e.reflect h.lower h.above h.target (under ..) (.refl _) (i.trans q)

theorem Branch.low (h : Branch w x a b z) (e : E x y) (p : y ⊑ᵣ w) : False := by
  rcases p.side h.base with i|i
  · exact h.above.not_ge ((e.symm.order (i.trans h.above.le)) ▸ i)
  exact h.escape e i p (.refl _)

theorem Branch.underMeet (h : Branch w x a b z) (p : Drop b t) : a ⊑ᵣ t := by
  rcases h.lower.cmp p.le with k|k
  · exact k
  exact (h.outside (h.target.trans (((p.between k h.lower).1.mul _).trans h.source))).elim

theorem Branch.eq (h : Branch w x a b z) (k : Branch w y c d u) (e : E x y) :
    x = y := by
  have r : z = u := by
    rcases h.base.side k.base with m|m
    · rcases m.eq_or with l|l
      · exact l
      exact (h.escape e l k.base k.above.le).elim
    exact (k.escape e.symm m h.base h.above.le).elim
  subst u
  obtain ⟨_,p,q⟩ := h.source.rays k.source
  rcases (h.underMeet p).cmp (k.underMeet q) with l|l
  · have s := e.reflect l h.above h.target k.above k.target (.refl _)
    exact e.chain (h.target.trans s) k.target
  have s := e.symm.reflect l k.above k.target h.above h.target (.refl _)
  exact e.chain h.target (k.target.trans s)

theorem Cone.cases' (h : Cone w x) : x ⊑ᵣ w ∨ ∃ a b z, Branch w x a b z := by
  by_cases k : x ⊑ᵣ w
  · exact .inl k
  obtain ⟨_,_,_,p,q,r⟩ := h.resolve_left k
  exact .inr ⟨_,_,_,p,q,r,k⟩

theorem E.cone (e : E x y) (p : Cone w x) (q : Cone w y) : x = y := by
  rcases p.cases' with a|⟨_,_,_,a⟩ <;> rcases q.cases' with b|⟨_,_,_,b⟩
  · exact e.chain a b
  · exact (b.low e.symm a).elim
  · exact (a.low e b).elim
  exact a.eq b e

theorem E.transferCone (e : E x y) (h : Cone w y) (p : z ⊑ᵣ w) (a : z ⊏ᵣ x) :
    z ⊏ᵣ y := by
  obtain ⟨_,k,q⟩ := e.transfer a.le
  cases q.cone (.inl p) (h.down k)
  exact ⟨k,fun r => a.ne (r.trans (e.symm.order (r ▸ a.le)))⟩

end Starling.WP
