import SC.Row.Tail
import SC.Meet
import SC.Subterm

/-!
Right application reflects the order on comparable operands. For p below f,
the images p z and f z have any common upper bound exactly when the
second-child ray of f goes through p modulo conversion.
-/
namespace Starling

theorem Proper.sub {x y} (p : Proper x y) : Sub x y := by
  obtain ⟨f,h⟩ := p
  induction h with
  | here => exact .right _ _
  | up _ _ ih => exact ih.trans (.right _ _)

theorem RayPath.small {x y} (p : RayPath x y) : x = y ∨ Sub y x := by
  induction p with
  | refl => exact .inl rfl
  | cons h _ ih =>
    have i := (Sub.right _ _).change (.refl _) h.red.join.symm
    rcases ih with rfl | k
    · exact .inr i
    exact .inr (k.trans i)

theorem RayPath.image {x y} (p : RayPath x y) (z) : Below (y ⬝ z) (x ⬝ z) := by
  induction p with
  | refl => exact Suffix.here.toBelow
  | cons h _ ih =>
    exact ih.trans ((Suffix.up _ .here).toBelow.trans (Jump.root h).red.join.symm.below)

theorem RayPath.swap {x y u} (p : RayPath x y) (h : Join x u) :
    ∃ v, RayPath u v ∧ Join y v := by
  induction p generalizing u with
  | refl => exact ⟨_,.refl _,h⟩
  | cons e _ ih =>
    obtain ⟨_,_,k,_,d⟩ := h.head e
    obtain ⟨_,a,b⟩ := ih d
    exact ⟨_,.cons k a,b⟩

/-- Two left children above one base have a common node on their rays
whenever the products are comparable. -/
theorem Below.rays {x y z w} (p : Below (x ⬝ z) (y ⬝ w)) (h : Join z w) :
    ∃ u v, RayPath x u ∧ RayPath y v ∧ Join u v := by
  obtain ⟨_,_,a,b,c⟩ := p
  obtain ⟨_,_,d,k,_,l,r⟩ := Trace.bottom_at a
  obtain ⟨_,_,e,m,_,n,s⟩ := Trace.bottom_at b
  have i := d.trans c
  cases ((Suffix.up _ .here).trans i).aligned ((Suffix.up _ .here).trans e)
    (k.symm.trans (h.trans m))
  cases above_unique i e
  exact ⟨_,_,l,n,r.trans s.symm⟩

theorem Below.shared_rays {x y z w t} (p : Below (x ⬝ z) t) (q : Below (y ⬝ w) t)
    (h : Join z w) : ∃ u v, RayPath x u ∧ RayPath y v ∧ Join u v := by
  rcases p.compare q with r | r
  · exact r.rays h
  obtain ⟨_,_,a,b,c⟩ := r.rays h.symm
  exact ⟨_,_,b,a,c.symm⟩

/-- A ray out of a right extension of p either passes through p or
stays strictly above it. -/
theorem Suffix.ray {p f t} (k : Suffix p f) (r : RayPath f t) :
    (RayPath f p ∧ RayPath p t) ∨ Proper p t := by
  induction r with
  | refl =>
    rcases k.cases' with rfl | h
    · exact .inl ⟨.refl _,.refl _⟩
    exact .inr h
  | cons e r ih =>
    rcases k.cases' with rfl | h
    · exact .inl ⟨.refl _,.cons e r⟩
    obtain ⟨_,m⟩ := h
    cases m with
    | here =>
      rcases ih (Row.suffixHead e _ _ rfl _ _ rfl) with ⟨a,b⟩ | b
      · exact .inl ⟨.cons e a,b⟩
      exact .inr b
    | up _ u =>
      rcases ih (((Suffix.up _ .here).trans u).trans
          (Row.suffixHead e _ _ rfl _ _ rfl)) with ⟨a,b⟩ | b
      · exact .inl ⟨.cons e a,b⟩
      exact .inr b

theorem Below.through {p f z w t} (a : Below p f) (u : Below (p ⬝ z) t)
    (v : Below (f ⬝ w) t) (h : Join z w) : ∃ x, RayPath f x ∧ Join x p := by
  obtain ⟨_,_,i,j,s⟩ := a
  obtain ⟨_,_,l,r,e⟩ := u.shared_rays v h
  obtain ⟨_,d,b⟩ := r.swap j.join
  rcases s.ray d with ⟨c,_⟩|q
  · obtain ⟨_,k,m⟩ := c.swap j.join.symm
    exact ⟨_,k,(i.join.trans m).symm⟩
  have g := q.sub.change i.join.symm (e.trans b).symm
  rcases l.small with rfl|k
  · exact (Sub.irreflexive _ g).elim
  exact (Sub.irreflexive _ (g.trans k)).elim

theorem Below.reflect {p f z w} (a : Below p f) (h : Join z w)
    (r : Below (f ⬝ w) (p ⬝ z)) : Join p f := by
  obtain ⟨_,k,e⟩ := a.through Suffix.here.toBelow r h
  cases k with
  | refl => exact e.symm
  | cons l q =>
    have d := (Jump.root l).red.join.symm.below.trans
      (r.trans ((e.symm.app h).below.trans (q.image _)))
    exact (no_proper_join ⟨_,.here⟩ ((Suffix.up _ .here).toBelow.antisymm d)).elim

theorem Below.cancel {p f z w} (a : Below p f) (h : Join z w) :
    Join (p ⬝ z) (f ⬝ w) ↔ Join p f :=
  ⟨fun r => a.reflect h r.symm.below,fun e => e.app h⟩

end Starling
