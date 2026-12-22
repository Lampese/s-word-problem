import SC.WP.Paths

/-! Transport of cuts. The first pair of coefficients that fails conversion
can retain any finite number of origins, by intersecting edge predicates. -/
namespace Starling.WP
open Level

variable {P A : Edges} {x y z f a b c t u : Q} {l r : Trail}

theorem exactFrame : Next Join = Join :=
  funext fun _ => funext fun _ => propext ⟨Next.down,Next.incl⟩

theorem limitFrameEq : Next Limit = Limit :=
  funext fun _ => funext fun _ => propext (next_limit ..)

theorem anySplits : Splits AnyEdge := ⟨fun _ => trivial,fun _ => trivial⟩

def Both (P A : Edges) : Edges := fun a b => P a b ∧ A a b

theorem Splits.both (p : Splits P) (k : Splits A) : Splits (Both P A) :=
  ⟨fun h => ⟨p.lower h.1,k.lower h.2⟩,fun h => ⟨p.upper h.1,k.upper h.2⟩⟩

theorem Run.merge (h : Run Join P x y l) (q : Run Join A x z l) :
    y = z ∧ Run Join (Both P A) x y l := by
  induction h with
  | nil => cases q; exact ⟨rfl,.nil _⟩
  | cons p a b _ i =>
    cases q with
    | cons k c _ t =>
      cases (liftJoin.mp a).trans (liftJoin.mp c).symm
      obtain ⟨e,j⟩ := i t
      exact ⟨e,.cons ⟨p,k⟩ a b j⟩

theorem Path.merge (h : Path P x y) (q : Path A x y) (p : Splits P) (a : Splits A) :
    Path (Both P A) x y := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := q
  obtain ⟨_,s,t⟩ := i.align j exactFrame (liftJoin.mpr rfl)
  exact ⟨_,((i.refine p s).merge (j.refine a t)).2⟩

theorem Path.cut (h : Path P x y) (p : Splits P) (a : x ⊑ᵣ z) (b : z ⊑ᵣ y) :
    Path P x z ∧ Path P z y := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := a.path
  obtain ⟨_,k⟩ := b.path
  obtain ⟨_,s,t⟩ := i.align (j.append k) exactFrame (liftJoin.mpr rfl)
  obtain ⟨_,_,rfl,u,_⟩ := t.divide
  obtain ⟨_,v,w⟩ := (i.refine p s).divide
  cases (v.merge (j.refine anySplits u)).1
  exact ⟨⟨_,v⟩,⟨_,w⟩⟩

theorem Path.start (h : Path P x y) (k : x ⊏ᵣ y) :
    ∃ f, P f x ∧ f ◆ x ⊑ᵣ y := by
  obtain ⟨_,t⟩ := h
  cases t with
  | nil => exact (k.ne rfl).elim
  | cons e _ _ d => exact ⟨_,e,d.le⟩

theorem Run.firstE (h : Run Limit P x y l) (k : Run Limit A x z l) (b : x ⊏ᵣ y) :
    ∃ f g, P f x ∧ A g x ∧ E f g := by
  cases h with
  | nil => exact (b.ne rfl).elim
  | cons p q =>
    cases k with
    | cons c d => exact ⟨_,_,p,c,E.trans q (E.symm d)⟩

theorem Run.bad (h : Run Limit P x y l) (k : Run Limit A x z l) (n : y ≠ z) :
    ∃ w f g, x ⊑ᵣ w ∧ P f w ∧ A g w ∧ E f g ∧ f ≠ g := by
  induction h with
  | nil => cases k; contradiction
  | @cons _ _ f _ _ _ p a _ _ i =>
    cases k with
    | @cons _ _ g _ _ _ q b _ d =>
      have e := E.trans a (E.symm b)
      by_cases j : f = g
      case pos =>
        subst g
        obtain ⟨_,_,_,r,u,v,t,s⟩ := i d n
        exact ⟨_,_,_,(down _ _).trans r,u,v,t,s⟩
      exact ⟨_,_,_,.refl _,p,q,e,j⟩

theorem Path.aligned (h : Path P x y) (k : Path A x z) (p : Splits P) (a : Splits A)
    (test : E y z) : ∃ t, Run Limit P x y t ∧ Run Limit A x z t := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := k
  obtain ⟨_,s,t⟩ := i.align j limitFrameEq test
  exact ⟨_,i.refine p s,j.refine a t⟩

theorem Path.bad (h : Path P x y) (k : Path A x z) (p : Splits P) (a : Splits A)
    (test : E y z) (n : y ≠ z) :
    ∃ w f g, x ⊑ᵣ w ∧ P f w ∧ A g w ∧ E f g ∧ f ≠ g := by
  obtain ⟨_,i,j⟩ := h.aligned k p a test
  exact i.bad j n

theorem Run.endE (h : Run Limit P x y l) (k : Run Limit A a z l) (e : E x a) :
    E y z := by
  induction h generalizing a with
  | nil => cases k; exact e
  | cons _ f _ _ i =>
    cases k with
    | cons _ g _ d => exact i d ((E.trans f (E.symm g)).mul e)

theorem E.transfer (h : E x y) (p : a ⊑ᵣ x) : ∃ b, b ⊑ᵣ y ∧ E a b := by
  obtain ⟨_,i⟩ := (least a).path
  obtain ⟨_,j⟩ := p.path
  obtain ⟨_,k⟩ := (least y).path
  obtain ⟨_,s,t⟩ := (i.append j).align k limitFrameEq h
  obtain ⟨_,_,rfl,u,_⟩ := s.divide
  obtain ⟨_,v,w⟩ := (k.refine anySplits t).divide
  exact ⟨_,w.le,(i.refine anySplits u).endE v (.refl _)⟩

theorem E.order (h : E x y) (i : x ⊑ᵣ y) : x = y := by
  obtain ⟨_,a,b⟩ := (Path.refl (P := AnyEdge) x).aligned i.path anySplits anySplits h
  by_cases k : x = y
  · exact k
  cases a with
  | nil => cases b; contradiction
  | cons _ _ _ t => exact ((under _ _).not_ge t.le).elim

theorem E.chain (h : E x y) (a : x ⊑ᵣ t) (b : y ⊑ᵣ t) : x = y := by
  rcases a.cmp b with k|k
  · exact h.order k
  exact (h.symm.order k).symm

theorem E.above (h : E x y) (n : x ≠ y) (a : x ⊑ᵣ t) (b : y ⊑ᵣ u)
    (c : z ⊑ᵣ t) (d : z ⊑ᵣ u) : z ⊏ᵣ x ∧ z ⊏ᵣ y := by
  rcases a.side c with l|l
  · exact (n (h.chain (l.trans d) b)).elim
  rcases b.side d with r|r
  · exact (n (h.chain a (r.trans c))).elim
  exact ⟨l,r⟩

end Starling.WP
