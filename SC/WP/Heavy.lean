import SC.WP.Visible

/-! The two restrictions on head shapes above a heavy argument, CUTS (5). -/
namespace Starling.WP
variable {x y z f a b c d t u v w : Q}

theorem Cold.bound (p : Cold x) (q : S ◆ c ⊑ᵣ f ◆ x) : c ⊑ᵣ x := by
  rcases ((down _ _).trans q).side (down ..) with h|k
  · exact h
  obtain ⟨g,v,i,_,j⟩ := inside k ((under ..).thenLe q)
  obtain ⟨_,m,n⟩ := j.rays q
  cases n.stop .s
  exact ((p.up i).add g m).elim

/-- Auxiliary set H in the protected case of the heavy-argument lemma. -/
inductive Hull (x : Q) : Q → Prop where
  | base : Hull x x
  | single (f : Q) : Hull x (f ◆ x)
  | prod {u v : Q} : Hull x u → Hull x v → Hull x (u ◆ v)
  | low {u v : Q} : Sheltered u → u ⊑ᵣ x → Hull x v → Hull x (u ◆ v)

theorem Hull.le (h : Hull x y) : x ⊑ᵣ y := by
  induction h with
  | base => exact .refl _
  | single => exact down ..
  | prod _ _ _ i | low _ _ _ i => exact i.trans (down ..)

theorem Hull.sheltered (h : Hull x y) (p : Sheltered x) : Sheltered y := p.up h.le

theorem hullOp (p : Sheltered x) (h : Hull x y ∨ (Sheltered y ∧ y ⊑ᵣ x)) :
    Sheltered y := h.elim (fun d => d.sheltered p) And.left

theorem Hull.bound (p : Sheltered x) (h : Hull x (f ◆ y)) (k : Active (f ◆ y)) :
    y ⊑ᵣ x := by
  generalize e : f ◆ y = t at h k
  cases h with
  | base => exact e ▸ down _ _
  | single g =>
    apply (thin_of_active p.fat k).fixed.adj
    rw [← e]
    exact under ..
  | prod a b => exact (idleProduct (a.sheltered p).fat (b.sheltered p).fat k).elim
  | low a _ b => exact (idleProduct a.fat (b.sheltered p).fat k).elim

theorem hullChild (p : Sheltered x)
    (h : Hull x (f ◆ y) ∨ (Sheltered (f ◆ y) ∧ f ◆ y ⊑ᵣ x))
    (k : Active (f ◆ y)) (i : Fixed f) : Sheltered y ∧ y ⊑ᵣ x :=
  ⟨(hullOp p h).child k i,h.elim (fun d => d.bound p k)
    (fun d => (down _ _).trans d.2)⟩

theorem hullLadder (t : Thin a) (l : Hull x z) (r : Hull x (b ◆ z))
    (e : S ◆ a ◆ b ◆ z = S ◆ u ◆ v) : Hull x u ∧ Hull x v := by
  obtain ⟨_,_,j,k⟩ := ladder (P := fun u v => Hull x u ∧ Hull x v)
    t ⟨l,r⟩ (fun q => ⟨q.2,.prod q.1 q.2⟩)
  obtain ⟨rfl,rfl⟩ := binary_inj (e.symm.trans j)
  exact k

def HullView (x y : Q) : Prop := Hull x y ∨ y ⊑ᵣ x

theorem hullProdView (p : Sheltered x) (h : Hull x f ∨ (Sheltered f ∧ f ⊑ᵣ x))
    (i : Hull x z) (e : f ◆ z = S ◆ a ◆ b) : HullView x a ∧ HullView x b := by
  have k : Head (f ◆ z) := e.symm ▸ Head.two a b
  rcases active_of_head (i.sheltered p).fat k with rfl|⟨_,rfl⟩|⟨_,_,rfl,d⟩
  · exact (unary_ne_two _ _ _ e).elim
  · obtain ⟨rfl,rfl⟩ := binary_inj e
    exact ⟨.inr (hullChild p h (.one _) .s).2,.inl i⟩
  obtain ⟨q,r⟩ := hullChild p h (.two d _) (.one _)
  obtain ⟨j,l⟩ := hullLadder d i (.low q r i) e
  exact ⟨.inl j,.inl l⟩

theorem HullView.step (p : Sheltered x) (h : HullView x (S ◆ a ◆ b)) :
    HullView x b ∧ (a ⊑ᵣ b → HullView x a) := by
  rcases h with m|m
  · generalize e : S ◆ a ◆ b = t at m
    cases m with
    | base =>
      have k : b ⊑ᵣ x := e ▸ down (S ◆ a) b
      exact ⟨.inr k,fun r => .inr (r.trans k)⟩
    | single f =>
      have k : Head (f ◆ x) := e ▸ Head.two _ _
      rcases active_of_head p.fat k with rfl|⟨_,rfl⟩|⟨_,_,rfl,d⟩
      · exact (unary_ne_two _ _ _ e.symm).elim
      · obtain ⟨rfl,rfl⟩ := binary_inj e
        exact ⟨.inl .base,fun r => .inr r⟩
      obtain ⟨j,l⟩ := hullLadder d (.base (x := x)) (.single _) e.symm
      exact ⟨.inl l,fun _ => .inl j⟩
    | prod l r =>
      obtain ⟨j,k⟩ := hullProdView p (.inl l) r e.symm
      exact ⟨k,fun _ => j⟩
    | low l t r =>
      obtain ⟨j,k⟩ := hullProdView p (.inr ⟨l,t⟩) r e.symm
      exact ⟨k,fun _ => j⟩
  have k := (down _ _).trans m
  exact ⟨.inr k,fun r => .inr (r.trans k)⟩

theorem Heavy.unary (p : Heavy x) (k : S ◆ c ≼ᵥ f ◆ x) : c ⊑ᵣ x := by
  rcases p.either with h|h
  · exact h.bound k.le
  rcases k.preserve (P := HullView x) (.inl (.single _)) (fun v => HullView.step h v)
    with t|t
  · exact t.bound h (.one _)
  exact (down _ _).trans t

theorem Heavy.ordered (p : Heavy x) (q : S ◆ a ◆ b ⊑ᵣ f ◆ x) (k : x ⊏ᵣ b) :
    a ⊑ᵣ b := by
  obtain ⟨_,_,i,j,m⟩ := inside k ((under ..).thenLe q)
  obtain ⟨_,r,d⟩ := m.rays q
  cases d.stop (.one _)
  exact ((p.up i).unary r.reach).trans j

theorem Heavy.unordered (p : Heavy x) (q : S ◆ a ◆ b ⊑ᵣ f ◆ x)
    (u : ¬ a ⊑ᵣ b) : b ⊑ᵣ x :=
  (((down _ _).trans q).side (down ..)).resolve_right fun k => u (p.ordered q k)

end Starling.WP
