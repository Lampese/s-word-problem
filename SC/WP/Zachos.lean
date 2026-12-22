import SC.WP.Bounded

/-! A Zachos ray remains coinitial in its application interval after
dropping any finite number of binary heads. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g : Q}

def Zed (x : Q) : Prop := ∃ i j, x = cls (Z i j)
theorem zed (i j) : Zed (cls (Z i j)) := ⟨_,_,rfl⟩

theorem Zed.next (h : Zed x) : ∃ k y, x = S ◆ cls (G k) ◆ y ∧ Zed y := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨_,_,_,e⟩ := Row.zStep i j
  exact ⟨_,_,head_eq e,zed ..⟩

theorem Zed.child (h : Zed (S ◆ a ◆ b)) : (∃ k, a = cls (G k)) ∧ Zed b := by
  obtain ⟨_,_,e,n⟩ := h.next
  obtain ⟨rfl,rfl⟩ := binary_inj e
  exact ⟨⟨_,rfl⟩,n⟩

theorem Zed.drop (h : Zed x) (q : Drop x y) : Zed y := by
  induction q with
  | refl => exact h
  | step _ i => exact i h.child.2

theorem Zed.notFixed (h : Zed x) (k : Fixed x) : False := by
  obtain ⟨_,_,e,_⟩ := h.next
  exact k _ _ e

theorem g_zero : cls (G 0) = S ◆ (S ◆ S) ◆ (S ◆ S) := rfl
theorem g_succ (k) : cls (G (k+1)) = S ◆ S ◆ cls (G k) := rfl

theorem g_drop (k) : Drop (cls (G k)) (S ◆ S) := by
  induction k with
  | zero => rw [g_zero]; exact .step (.refl _)
  | succ k i => rw [g_succ]; exact .step i

theorem g_zero_ap (z) :
    cls (G 0) ◆ z = S ◆ (S ◆ S ◆ z) ◆ (z ◆ (S ◆ S ◆ z)) := by
  rw [g_zero,expand,expand]

theorem g_succ_ap (k z) : cls (G (k+1)) ◆ z = S ◆ z ◆ (cls (G k) ◆ z) := by
  rw [g_succ,expand]

theorem g_cold (k z) : Cold (cls (G k) ◆ z) := by
  induction k with
  | zero =>
    by_cases h : Drop z S
    · rw [g_zero_ap]
      exact (h.coldMul _).add _
    exact Cold.add h _
  | succ k i => rw [g_succ_ap]; exact i.add _

theorem g_disjoint (k) (p : Zed f) (h : Drop (cls (G k)) x) (q : Drop f x) : False := by
  rcases h.le.cmp (g_drop k).le with i|i
  · have e := (h.between i (g_drop k).le).2.stop (.one _)
    subst x
    exact (p.drop q).notFixed (.one _)
  exact ((p.drop q).drop ((g_drop k).between i h.le).2).notFixed (.one _)

/-- Contains a whole lower Zachos interval. -/
def Deep (z x : Q) : Prop := ∃ f, Zed f ∧ f ◆ z ⊑ᵣ x

theorem Zed.deep (p : Zed f) (z : Q) : Deep z (f ◆ z) := ⟨_,p,.refl _⟩

theorem Zed.lower (h : Zed f) (p : z ⊏ᵣ x) (q : x ⊑ᵣ f ◆ z) : Deep z x := by
  obtain ⟨_,i,j⟩ := p.first q
  exact ⟨_,h.drop i,j⟩

theorem Deep.up (p : Deep z x) (q : x ⊑ᵣ y) : Deep z y := by
  obtain ⟨_,i,j⟩ := p
  exact ⟨_,i,j.trans q⟩

theorem Deep.lt (p : Deep z x) : z ⊏ᵣ x := by
  obtain ⟨_,_,q⟩ := p
  exact (under _ _).thenLe q

theorem Deep.drop (p : Deep z x) (d : Drop x y) : Deep z y := by
  induction d with
  | refl => exact p
  | step _ i =>
    obtain ⟨_,r,h⟩ := p
    obtain ⟨_,_,rfl,k⟩ := r.next
    rw [expand] at h
    exact i ⟨_,k,(Fixed.one _).adj ((under ..).thenLe h)⟩

theorem Deep.cold (p : Deep z x) : Cold x := fun k =>
  (p.drop k).lt.not_ge (least _)

theorem Cold.newUnary (p : Cold z) (q : S ◆ x ⊑ᵣ f ◆ z) (h : z ⊏ᵣ S ◆ x) :
    x = z ∧ Drop f S := by
  have e := (p.bound q).antisymm (Fixed.s.adj h)
  subst x
  exact ⟨rfl,q.terminal .s⟩

theorem Zed.noUnary (h : Zed f) (p : z ⊏ᵣ S ◆ a) (q : S ◆ a ⊑ᵣ f ◆ z) : False := by
  obtain ⟨_,d,t⟩ := p.first q
  clear p
  induction d with
  | refl =>
    have e := (unary_factor (t.antisymm q)).1
    exact h.notFixed (e.symm ▸ Fixed.s)
  | step _ i =>
    obtain ⟨⟨_,rfl⟩,k⟩ := h.child
    rw [expand] at q
    rcases q.side (down ..) with b|b
    · exact i k b t
    exact g_cold _ _ ((k.deep _).cold.newUnary q b).2

end Starling.WP
