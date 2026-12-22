import SC.WP.Heavy

/-! The smaller enlargement at a light argument, CUTS (6) and (7). -/
namespace Starling.WP
variable {x y z f a b c d t u v w g : Q}

def Stripped (z t : Q) : Prop := ∀ {y}, z ⊏ᵣ y → y ⊑ᵣ t → Heavy y

theorem Stripped.up (p : Stripped z x) (q : z ⊏ᵣ x) (k : x ⊑ᵣ y) :
    Stripped z y := by
  intro t i j
  rcases j.cmp k with h|h
  · exact p i h
  exact (p q (.refl _)).up h

def Lambda (w x : Q) : Prop :=
  x ⊑ᵣ w ∨ ∃ a b z, a ⊑ᵣ b ∧ b ◆ z ⊑ᵣ w ∧ x ⊑ᵣ a ◆ z ∧ Light z ∧ Stripped z (a ◆ z)

theorem Lambda.extend (p : a ⊑ᵣ b) (h : Light z) (k : Stripped z (a ◆ z)) :
    Lambda (b ◆ z) (a ◆ z) := .inr ⟨_,_,_,p,.refl _,.refl _,h,k⟩

theorem Lambda.refl (x : Q) : Lambda x x := .inl (.refl _)
theorem Lambda.cone (p : Lambda w x) : Cone w x := by
  rcases p with h|⟨_,_,_,i,j,k,_⟩
  · exact .inl h
  exact .inr ⟨_,_,_,i,j,k⟩

theorem Lambda.down (p : Lambda w x) (h : y ⊑ᵣ x) : Lambda w y := by
  rcases p with t|⟨_,_,_,i,j,k,r,s⟩
  · exact .inl (h.trans t)
  exact .inr ⟨_,_,_,i,j,h.trans k,r,s⟩

theorem Lambda.up (p : Lambda w x) (h : w ⊑ᵣ t) : Lambda t x := by
  rcases p with q|⟨_,_,_,i,j,k,r,s⟩
  · exact .inl (q.trans h)
  exact .inr ⟨_,_,_,i,j.trans h,k,r,s⟩

theorem Lambda.trans (p : Lambda w x) (h : Lambda x v) : Lambda w v := by
  rcases h with m|⟨a,g,y,l,h,m,r,s⟩
  · exact p.down m
  apply Lambda.down _ m
  by_cases k : x ⊑ᵣ w
  · exact .inr ⟨_,_,_,l,h.trans k,.refl _,r,s⟩
  obtain ⟨d,c,z,i,j,q,_,b⟩ := p.resolve_left k
  have n := h.trans q
  have e := (WP.down _ _).trans n
  rcases e.side (WP.down _ _) with t|t
  · rcases t.eq_or with eq|u
    · subst y
      obtain ⟨_,f,g'⟩ := n.rays (.refl _)
      rcases l.cmp f.le with o|o
      · exact .inr ⟨_,_,_,(o.trans g'.le).trans i,j,.refl _,r,s⟩
      exact p.down (((f.between o l).1.mul _).trans h)
    rcases n.cmp (WP.down _ _) with v|v
    · exact .inr ⟨_,_,_,l,(v.trans (WP.down ..)).trans j,.refl _,r,s⟩
    obtain ⟨_,f,o⟩ := u.first v
    rcases l.cmp f.le with e'|e'
    · exact .inr ⟨_,_,_,e',(o.trans (WP.down ..)).trans j,.refl _,r,s⟩
    exact p.down (((f.between e' l).1.mul _).trans h)
  exact (b t e r).elim

theorem Lambda.common (p : Lambda w x) (i : Heavy v) (j : v ⊑ᵣ x) (k : v ⊑ᵣ w) :
    x ⊑ᵣ w := by
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,z,a,b,c,l,_⟩ := p.resolve_left n
  have h : Branch w x _ _ z := ⟨a,b,c,n⟩
  rcases (j.trans c).side (WP.down _ _) with r|r
  · exact i (l.down r)
  exact h.escape (.refl _) r k j

theorem Lambda.matchCold (p : Lambda b a) (c : Cold a)
    (e : E x y) (i : z ⊏ᵣ x) (j : x ⊑ᵣ a ◆ z) (k : z ⊏ᵣ y) (l : y ⊑ᵣ b ◆ z) :
    a ⊑ᵣ b := by
  obtain ⟨_,_,m,n,r⟩ := e.rays i j k l
  cases r.cone (p.cone.down m.le) (.inl n.le)
  exact p.common (c.drop m).heavy m.le n.le

end Starling.WP
