import SC.WP.Backtrack

/-! Common-base descent. This part is independent of which class
of starting pairs will be used in (18), (19), or (20). -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q} {D B : Class}

theorem Last.rebase (h : Last f x l w a b v) (k : ¬ a ⊑ᵣ b ∨ b ⊑ᵣ v)
    (d : Closed D) (e : Extra D B) (o : Origin D B f x) : Origin D B a v := by
  have m := o.edge d e h.choice
  by_cases i : a ⊑ᵣ b
  · have j := i.trans (k.resolve_left (fun n => n i))
    exact ⟨m.base,e.down d m.base j,m.heavy,.below _ j⟩
  exact m.leftOrigin (.refl _) i

structure Shift (f x a v l : Q) : Prop where
  le : x ⊑ᵣ v
  zone : Zone a v l
  coeff : a = f ∨ Lower f a
  origin : ∀ {D B : Class}, Closed D → Extra D B → Origin D B f x → Origin D B a v

theorem Shift.stay (h : Zone f x l) : Shift f x f x l :=
  ⟨.refl _,h,.inl rfl,fun _ _ o => o⟩

theorem Shift.keep (h : Shift f x a v l) (d : Closed D) (p : D f) : D a :=
  h.coeff.elim (fun i => i.symm ▸ p) (fun k => d.fall p k.fall)

theorem Shift.near (h : Shift f x a v l) (d : Closed D) (e : Extra D B)
    (k : Grow D B f) (p : Lambda x f) : D a ∨ (Grow D B a ∧ Lambda v a) := by
  rcases h.coeff with rfl|u
  · exact .inr ⟨k,p.up h.le⟩
  rcases u.near d e k p with i|⟨i,j⟩
  · exact .inl i
  exact .inr ⟨i,j.up h.le⟩

theorem Last.shift (h : Last f x l w a b v) (k : ¬a ⊑ᵣ b ∨ b ⊑ᵣ v)
    (j : Lower f a) (p : v ⊑ᵣ l) : Shift f x a v l :=
  ⟨h.choice.le,.simple p h.final.le,.inr j,fun d e o => h.rebase k d e o⟩

def Descend (f g x l r : Q) : Prop :=
  ∃ a b v, Shift f x a v l ∧ Shift g x b v r ∧ (Falls a f ∨ Falls b g)

theorem Descend.flip (h : Descend f g x l r) : Descend g f x r l := by
  obtain ⟨_,_,_,p,q,k⟩ := h
  exact ⟨_,_,_,q,p,k.symm⟩

theorem Repeat.descend (h : Repeat x b v s u) (j : Edge f x l (b ◆ v))
    (k : Edge g x r (b ◆ v)) (e : E l r) (n : l ≠ r) : Descend f g x l r := by
  rcases h.low.eq_or with eq|lt
  · subst s
    obtain ⟨_,i,m⟩ := h.orbit.lowerEdge h.high j
    obtain ⟨_,p,q⟩ := h.orbit.lowerEdge h.high k
    obtain ⟨y,z⟩ := e.above n m.final.le q.final.le (down ..) (down ..)
    exact ⟨_,_,_,m.shift (.inr h.rise.le) i y.le,q.shift (.inr h.rise.le) p z.le,
      .inl i.fall⟩
  exact (n (h.orbit.chain lt h.high j k e)).elim

theorem E.edgeAbove (e : E l r) (n : l ≠ r) (h : Edge f x l w) (k : Edge g x r w)
    (p : x ⊏ᵣ w) : x ⊏ᵣ l ∧ x ⊏ᵣ r := by
  obtain ⟨_,i,j⟩ := h
  obtain ⟨_,m,u⟩ := k
  exact e.above n j.le u.le (i.above p).le (m.above p).le

theorem shiftOrRepeat (m : Heavy x) (h : Edge f x l w) (k : Edge g x r w)
    (e : E l r) (n : l ≠ r) (p : x ⊏ᵣ w) :
    Descend f g x l r ∨
      ∃ a, Shift f x a x l ∧ (Falls a f ∨ Cone w l) := by
  obtain ⟨a,b,v,i⟩ := h.last p
  have u := (e.edgeAbove n h k p).1.le
  by_cases q : a ⊑ᵣ b
  · have t := i.ordered q
    exact .inr ⟨_,.stay (t.zone u),.inr t.cone⟩
  rcases i.choice.le.eq_or with eq|lt
  · subst v
    have d := Lower.first i.choice.initial q
    exact .inr ⟨_,i.shift (.inl q) d u,.inl d.fall⟩
  obtain ⟨_,_,s⟩ := i.back m lt q
  rw [i.base] at h k
  exact .inl (s.descend h k e n)

theorem commonDescent (m : Heavy x) (h : Edge f x l w) (k : Edge g x r w)
    (e : E l r) (n : l ≠ r) (p : x ⊏ᵣ w) : Descend f g x l r := by
  rcases shiftOrRepeat m h k e n p with d|⟨_,i,t⟩
  · exact d
  rcases shiftOrRepeat m k h e.symm (Ne.symm n) p with d|⟨_,j,u⟩
  · exact d.flip
  refine ⟨_,_,_,i,j,?_⟩
  rcases t with a|a
  · exact .inl a
  exact .inr (u.resolve_right (fun k => n (e.cone a k)))

end Starling.WP
