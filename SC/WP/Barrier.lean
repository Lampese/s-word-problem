import SC.WP.Rank

/-! Forced consecutive bases. The pair (b,v) names the last two
arguments before the endpoint b v, and (s,u) names the first two. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q}

inductive Orbit (s u : Q) : Q → Q → Prop where
  | start : Orbit s u s u
  | next {b v : Q} : Orbit s u b v → Orbit s u v (b ◆ v)

theorem Orbit.le (o : Orbit s u b v) : u ⊑ᵣ v := by
  induction o with
  | start => exact .refl _
  | next _ i => exact i.trans (down ..)

theorem Orbit.rise (o : Orbit s u b v) (h : s ⊏ᵣ u) : b ⊏ᵣ v := by
  cases o with
  | start => exact h
  | next => exact under ..

theorem crossNext (a : b ⊑ᵣ z) (p : z ⊏ᵣ v) (q : v ⊏ᵣ f ◆ z) :
    ∃ g, b ⊏ᵣ g ∧ g ◆ v ⊑ᵣ f ◆ z := by
  obtain ⟨_,_,i,_,j⟩ := inside p q
  exact ⟨_,(a.trans i).thenLt (under ..),j⟩

theorem Orbit.cross (o : Orbit s u b v) (h : s ⊑ᵣ z) (p : z ⊏ᵣ v) (q : v ⊏ᵣ f ◆ z) :
    ∃ g, b ⊏ᵣ g ∧ g ◆ v ⊑ᵣ f ◆ z := by
  induction o with
  | start => exact crossNext h p q
  | next _ i =>
    rcases (down ..).side p.le with k|k
    · exact crossNext k p q
    obtain ⟨_,r,m⟩ := i k ((under ..).trans q)
    obtain ⟨_,e⟩ := q.le.later m r
    exact ⟨_,under ..,e.trans m⟩

theorem Orbit.barrier (o : Orbit s u b v) (h : s ⊑ᵣ z) (p : z ⊏ᵣ v)
    (q : v ⊏ᵣ f ◆ z) (k : f ◆ z ⊑ᵣ b ◆ v) : False := by
  obtain ⟨_,r,m⟩ := o.cross h p q
  obtain ⟨_,e⟩ := (Lo.refl _).later (m.trans k) r
  exact (under _ _).not_ge ((e.trans m).trans k)

theorem Hist.front (h : Hist f x g w) (i : x ⊏ᵣ w) :
    ∃ a b, S ◆ a ◆ b ≼ᵥ f ∧ Hist (a ◆ x) (b ◆ x) g w := by
  induction h with
  | start => exact (i.ne rfl).elim
  | step h k ih =>
    rcases h.le.eq_or with e|e
    · subst_vars
      cases h.initial
      exact ⟨_,_,k,.start⟩
    obtain ⟨_,_,p,r⟩ := ih e
    exact ⟨_,_,p,r.step k⟩

theorem Hist.cut (h : Hist f x g w) (i : x ⊑ᵣ v) (j : v ⊑ᵣ w)
    (stop : ∀ {d z}, x ⊑ᵣ z → z ⊏ᵣ v → v ⊏ᵣ d ◆ z → d ◆ z ⊑ᵣ w → False) :
    ∃ p, Hist f x p v ∧ Hist p v g w := by
  induction h with
  | start =>
    cases i.antisymm j
    exact ⟨_,.start,.start⟩
  | step h k ih =>
    rcases j.eq_or with rfl|e
    · exact ⟨_,h.step k,.start⟩
    rcases j.side (down ..) with m|m
    · obtain ⟨_,p,q⟩ := ih m (fun a b c d => stop a b c (d.trans (down ..)))
      exact ⟨_,p,q.step k⟩
    exact (stop h.le m e (.refl _)).elim

theorem Hist.trapped (h : Hist f x g w) (p : f ◆ x ⊑ᵣ t) (q : w ⊑ᵣ t) :
    g ◆ w ⊑ᵣ t := by
  induction h with
  | start => exact p
  | @step u v a b _ i ih =>
    have j := ih ((down ..).trans q)
    have k := ((down _ _).trans i.le).through q j
    have d := (k.between (down ..) i.le).1.mul v
    rw [expand] at d
    exact d.trans j

theorem Hist.noInsert (h : Hist f v g (b ◆ v)) (m : b ⊑ᵣ f) :
    ∃ a, S ◆ a ◆ b ≼ᵥ f ∧ g = a ◆ v := by
  obtain ⟨a,d,i,j⟩ := h.front (under ..)
  have k := j.le
  rcases ((down _ _).trans i.le).side m with q|q
  · rcases q.eq_or with e|e
    · subst d
      exact ⟨_,i,j.initial⟩
    have n := i.le.cover m e
    have r := ((e.le.through k (.refl _)).between (down ..) n).1.mul v
    rw [expand] at r
    exact ((under ..).not_ge (j.trapped r (.refl _))).elim
  exact (q.ne (q.le.reflect k)).elim

theorem Orbit.force (o : Orbit s u b v) (i : s ⊑ᵣ x) (j : x ⊏ᵣ v)
    (h : Hist f x g (b ◆ v)) :
    ∃ p a, Hist f x p v ∧ S ◆ a ◆ b ≼ᵥ p ∧ g = a ◆ v := by
  induction o generalizing g with
  | start =>
    obtain ⟨_,k,l⟩ := h.cut j.le (down ..)
      (fun a => (Orbit.start (s := s) (u := u)).barrier (i.trans a))
    obtain ⟨_,p,q⟩ := l.noInsert (i.trans (k.above j).le)
    exact ⟨_,_,k,p,q⟩
  | @next b v o ih =>
    obtain ⟨r,k,l⟩ := h.cut j.le (down ..) (fun a => o.next.barrier (i.trans a))
    have m : v ⊑ᵣ r := by
      rcases (down ..).side j.le with t|t
      · exact t.trans (k.above j).le
      obtain ⟨_,_,_,_,rfl⟩ := ih t k
      exact down ..
    obtain ⟨_,p,q⟩ := l.noInsert m
    exact ⟨_,_,k,p,q⟩

theorem Orbit.last (o : Orbit s u b v) (i : s ⊑ᵣ x) (j : x ⊏ᵣ v)
    (h : Edge f x l (b ◆ v)) : ∃ a, Last f x l (b ◆ v) a b v := by
  obtain ⟨_,g,r⟩ := h
  obtain ⟨_,_,k,m,rfl⟩ := o.force i j g
  exact ⟨_,k.edge m,rfl,r⟩

end Starling.WP
