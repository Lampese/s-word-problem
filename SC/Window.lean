import SC.Words

/-!
The base of a product cannot be moved across a coefficient that
precedes it on the right spine. In particular every left
multiplication is injective above the multiplier.
-/
namespace Starling

theorem Trace.division {f z l} (t : Trace f z l) {u w}
    (j : Join z u) (k : Suffix w (Starling.wrap l u)) :
    Suffix w u ∨ w = Starling.wrap l u ∨
    ∃ x v, Below z v ∧ Below v w ∧ Below (x ⬝ v ⬝ w) (f ⬝ z) := by
  induction t generalizing u with
  | leaf _ =>
    change Suffix w (_ ⬝ u) at k
    cases k with
    | here => exact .inr (.inl rfl)
    | up _ h => exact .inl h
  | @node f x y z l r e a _ i h =>
    rw [wrap_append] at k ⊢
    have d := (Jump.root (z := z) e).red.join.symm.below
    have q := a.wrap j
    rcases h q k with m | m | ⟨b,v,p,r,s⟩
    · rcases i j m with n | rfl | ⟨b,v,p,r,s⟩
      · exact .inl n
      · exact .inr (.inr ⟨x,z,Suffix.here.toBelow,(Suffix.up _ .here).toBelow.trans q.below,
          ((Join.refl _).app q.symm).below.trans d⟩)
      exact .inr (.inr ⟨b,v,p,r,s.trans ((Suffix.up _ .here).toBelow.trans d)⟩)
    · exact .inr (.inl m)
    exact .inr (.inr ⟨b,v,(Suffix.up _ .here).toBelow.trans p,r,s.trans d⟩)

/-- Each strict internal cut is the boundary of some split. -/
theorem Below.division {f z w} (p : Below w (f ⬝ z)) (a : ¬ Below w z)
    (b : ¬ Join w (f ⬝ z)) :
    ∃ x v, Below z v ∧ Below v w ∧ Below (x ⬝ v ⬝ w) (f ⬝ z) := by
  obtain ⟨_,u,k,r,h⟩ := p
  have t := Cuts.of_red r
  suffices ∀ {l}, Cuts (f ⬝ z) l → wrap l s = u →
      ∃ x v, Below z v ∧ Below v w ∧ Below (x ⬝ v ⬝ w) (f ⬝ z)
    from this t (word_wrap _)
  intro l c d
  cases c with
  | app i j =>
    rw [wrap_append] at d
    subst u
    rcases j.division i.wrap h with m | e | ⟨x,v,p,t,q⟩
    · exact (a (k.join.below.trans (m.toBelow.trans i.wrap.symm.below))).elim
    · cases e; exact (b ⟨_,k,r⟩).elim
    exact ⟨x,v,p,t.trans k.join.symm.below,((Join.refl _).app k.join).below.trans q⟩

theorem Words.window {f z w xs} (p : Below w (f ⬝ z)) (a : ¬Below w z)
    (b : ¬Join w (f ⬝ z)) (d : Words.Allowed z w xs) :
    ¬ Below (f ⬝ z) (wrap xs w) := by
  intro k
  obtain ⟨x,v,j,_,l⟩ := p.division a b
  have t : Words.Allowed v w xs := by
    cases xs with
    | nil => trivial
    | cons => exact ⟨d.1.trans j,d.2⟩
  exact barrier t x (l.trans k)

/-- An alternative last argument z either lies strictly below the
multiplier p or is no smaller than the original last argument w. -/
theorem Below.window {p w f z} (q : Below p z) (j : Join (p ⬝ w) (f ⬝ z)) :
    Below w z := by
  apply Classical.byContradiction
  intro h
  have k := (Suffix.up _ .here).toBelow.trans j.below
  exact Words.window (xs := [p]) k h (fun u =>
    no_proper_join ⟨_,.here⟩ (u.trans j.symm)) ⟨q,trivial⟩ j.symm.below

theorem Below.left_cancel {p w z} (a : Below p w) (b : Below p z) :
    Join (p ⬝ w) (p ⬝ z) ↔ Join w z :=
  ⟨fun j => (b.window j).antisymm (a.window j.symm),fun q => (Join.refl _).app q⟩

/-- Two products in which each argument extends the multiplier can
be equal only with both pairs aligned or in disjoint order. -/
theorem Below.disjoint {p w f z} (a : Below p w) (b : Below f z)
    (j : Join (p ⬝ w) (f ⬝ z)) :
    (Join p f ∧ Join w z) ∨ (Below z p ∧ ¬Join z p) ∨ (Below w f ∧ ¬Join w f) := by
  have c : Below w (p ⬝ w) := (Suffix.up p .here).toBelow
  have d : Below z (f ⬝ z) := (Suffix.up f .here).toBelow
  have v := c.trans j.below
  by_cases k : Below p z
  · have u := k.window j
    by_cases h : Below f w
    · have e := u.antisymm (h.window j.symm)
      refine .inl ⟨?_,e⟩
      rcases k.compare b with l|l
      · exact (l.cancel e).mp j
      exact ((l.cancel e.symm).mp j.symm).symm
    exact .inr (.inr ⟨(v.compare (b.trans d)).resolve_right h,fun r => h r.symm.below⟩)
  exact .inr (.inl ⟨(d.compare (a.trans v)).resolve_right k,fun r => k r.symm.below⟩)

end Starling
