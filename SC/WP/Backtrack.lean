import SC.WP.Barrier

/-! Reconstruction of an orbit from an unordered last choice and
the strict decrease at a common initial base. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q} {D B : Class}

/-- Three ways to pay for a new starting coefficient. The last case
retains a unary-child step explicitly. -/
inductive Lower (f : Q) : Q → Prop where
  | unary {a : Q} : S ◆ a ≼ᵥ f → Lower f a
  | first {a b : Q} : S ◆ a ◆ b ≼ᵥ f → ¬a ⊑ᵣ b → Lower f a
  | next {a c : Q} : Lower f a → S ◆ c ≼ᵥ a → Lower f c

theorem Lower.fall (h : Lower f a) : Falls a f := by
  induction h with
  | unary p => exact p.fall
  | first p k => exact p.fallLeft k
  | next _ p i => exact p.fall.trans i

theorem Lower.near (h : Lower f a) (d : Closed D) (e : Extra D B)
    (k : Grow D B f) (p : Lambda x f) : D a ∨ (Grow D B a ∧ Lambda x a) := by
  induction h with
  | unary r =>
    have i := (down _ _).trans r.le
    exact .inr ⟨e.down d k i,p.down i⟩
  | first r m =>
    rcases e.invariant d k r.le m with h|⟨h,n,_⟩
    · exact .inl h
    exact .inr ⟨h,(p.down ((down ..).trans r.le)).trans n⟩
  | next _ q i =>
    rcases i with t|⟨t,n⟩
    · exact .inl (d.unary t q.le)
    exact .inr ⟨(e.closed d).unary t q.le,n.down ((down ..).trans q.le)⟩

theorem Hist.lowerAt (h : Hist f x g v) (i : x ⊏ᵣ v) (q : S ◆ a ◆ x ⊑ᵣ g) :
    Lower f a := by
  obtain ⟨p,w,c,d,m,k,rfl,rfl⟩ := h.last i
  rcases m.le.eq_or with e|e
  · subst w
    subst_vars
    cases m.initial
    have r := (q.terminal (.one _)).reach
    by_cases j : c ⊑ᵣ d
    · exact .unary (r.trans ((Reach.left j (.refl _)).trans k))
    exact .next (.first k j) r
  obtain ⟨_,_,l,r⟩ := m.front e
  have t := (q.cover (down ..) e).cover r.le (under ..)
  exact .unary ((t.terminal (.one _)).reach.trans ((Reach.right (.refl _)).trans l))

theorem Orbit.agree (o : Orbit s u b v) (i : s ⊏ᵣ x) (j : x ⊏ᵣ u)
    (h : Hist f x p (b ◆ v)) (k : Hist g x q (b ◆ v)) : p = q := by
  induction o generalizing p q with
  | start =>
    obtain ⟨_,_,a,c,rfl⟩ := Orbit.start.force i.le j h
    obtain ⟨_,_,d,r,rfl⟩ := Orbit.start.force i.le j k
    cases (c.le.cover (a.above j).le i).unique (r.le.cover (d.above j).le i)
    rfl
  | next o ih =>
    have n := j.thenLe o.next.le
    obtain ⟨_,_,a,c,rfl⟩ := o.next.force i.le n h
    obtain ⟨_,_,d,r,rfl⟩ := o.next.force i.le n k
    cases ih a d
    cases c.le.unique r.le
    rfl

theorem Orbit.chain (o : Orbit s u b v) (i : s ⊏ᵣ x) (j : x ⊏ᵣ u)
    (h : Edge f x p (b ◆ v)) (k : Edge g x q (b ◆ v)) (e : E p q) : p = q := by
  obtain ⟨_,t,c⟩ := h
  obtain ⟨_,z,r⟩ := k
  cases o.agree i j t z
  exact e.chain c.le r.le

theorem Orbit.lower (o : Orbit x u b v) (j : x ⊏ᵣ u) (h : Hist f x g (b ◆ v)) :
    ∃ a, Lower f a ∧ Edge f x (S ◆ a ◆ b) v ∧ g = a ◆ v := by
  induction o generalizing g with
  | start =>
    obtain ⟨_,_,p,r,m⟩ := Orbit.start.force (.refl _) j h
    exact ⟨_,p.lowerAt j r.le,p.edge r,m⟩
  | next o ih =>
    obtain ⟨_,_,p,r,m⟩ := o.next.force (.refl _) (j.thenLe o.next.le) h
    obtain ⟨_,i,_,rfl⟩ := ih p
    exact ⟨_,.next i (r.le.terminal (.one _)).reach,p.edge r,m⟩

theorem Orbit.lowerEdge (o : Orbit x u b v) (j : x ⊏ᵣ u) (h : Edge f x l (b ◆ v)) :
    ∃ a, Lower f a ∧ Last f x l (b ◆ v) a b v := by
  obtain ⟨_,p,r⟩ := h
  obtain ⟨_,i,k,rfl⟩ := o.lower j p
  exact ⟨_,i,k,rfl,r⟩

structure Repeat (x b v s u : Q) : Prop where
  orbit : Orbit s u b v
  low : s ⊑ᵣ x
  high : x ⊏ᵣ u
  witness : s ⊏ᵣ x → ∃ a, S ◆ a ◆ s ⊑ᵣ x ∧ ¬a ⊑ᵣ s

theorem Repeat.rise (p : Repeat x b v s u) : b ⊏ᵣ v := p.orbit.rise (p.low.thenLt p.high)
theorem Repeat.lt (p : Repeat x b v s u) : x ⊏ᵣ v := p.high.thenLe p.orbit.le
theorem Repeat.next (p : Repeat x b v s u) : Repeat x v (b ◆ v) s u :=
  ⟨p.orbit.next,p.low,p.high,p.witness⟩

theorem Hist.back (h : Hist f x g v) (k : Heavy x) (j : x ⊏ᵣ v)
    (p : S ◆ a ◆ b ≼ᵥ g) (q : ¬ a ⊑ᵣ b) : ∃ s u, Repeat x b v s u := by
  induction h generalizing a b with
  | start => exact (j.ne rfl).elim
  | @step r t c d h m ih =>
    have l := (k.up h.le).unordered p.le q
    rcases l.side h.le with i|i
    · refine ⟨_,_,.start,i,j,fun lt => ⟨_,?_,q⟩⟩
      exact p.le.cover (h.le.trans (down ..)) lt
    rcases l.eq_or with e|e
    · subst b
      have n : ¬c ⊑ᵣ d := by
        intro u
        obtain ⟨_,_,_,_,z,_,rfl,rfl⟩ := h.last i
        have v := (p.le.terminal (.one _)).reach.trans ((Reach.left u (.refl _)).trans m)
        exact q (((k.up z.le).unary v).trans (down ..))
      obtain ⟨_,_,w⟩ := ih i m n
      exact ⟨_,_,w.next⟩
    exact (q (h.zone.ordered k (p.le.cover (down ..) e) i)).elim

theorem Last.back (h : Last f x l w a b v) (k : Heavy x)
    (j : x ⊏ᵣ v) (q : ¬ a ⊑ᵣ b) : ∃ s u, Repeat x b v s u := by
  obtain ⟨_,m,p⟩ := h.choice
  exact m.back k j p q

end Starling.WP
