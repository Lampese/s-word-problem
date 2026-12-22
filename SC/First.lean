import SC.Lifting

/-!
Standardizing at the very first contraction of the root. When one
presentation must split, the deterministic expansion below works for
*every* common reduct, not just for a selected strategy.
-/
namespace Starling

theorem Batch.red {a b} (r : Batch a b) : Red a b := by
  induction r with
  | s => exact .refl _
  | app _ _ i j => exact i.app j
  | split => exact .single (.root _ _ _)

theorem Step.pull {a b x y} (p : Step a b) (e : Eval b (s ⬝ x ⬝ y)) :
    ∃ u v, Eval a (s ⬝ u ⬝ v) ∧ Red u x ∧ Red v y := by
  obtain ⟨_,g,h⟩ := p.batch.back e
  rcases g.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · cases h
  · cases h with
    | app k => cases k
  obtain ⟨_,_,k,q,r⟩ := redTwo h.red _ _ rfl
  cases k
  exact ⟨_,_,g,q,r⟩

def Burst (f z t) := ∃ x y, Eval f (s ⬝ x ⬝ y) ∧ t = x ⬝ z ⬝ (y ⬝ z)

theorem Burst.red {f z t} (p : Burst f z t) : Red (f ⬝ z) t := by
  obtain ⟨_,_,e,rfl⟩ := p
  exact (e.red.left _).trans (.single (.root _ _ _))

theorem Burst.unique {f z t u} (p : Burst f z t) (q : Burst f z u) : t = u := by
  obtain ⟨_,_,e,rfl⟩ := p
  obtain ⟨_,_,h,rfl⟩ := q
  cases e.unique h; rfl

/-- The root can stay fixed on a path to this target. -/
def Direct (f z t) := ∃ x y, t = x ⬝ y ∧ Red f x ∧ Red z y

theorem Red.first {f z t} (p : Red (f ⬝ z) t) :
    Direct f z t ∨ ∃ u, Burst f z u ∧ Red u t := by
  suffices ∀ {a t}, Red a t → ∀ f z, a = f ⬝ z → Direct f z t ∨ ∃ u, Burst f z u ∧ Red u t
    from this p _ _ rfl
  clear p
  intro a t q
  induction q with
  | refl => rintro _ _ rfl; exact .inl ⟨_,_,rfl,.refl _,.refl _⟩
  | cons h q ih =>
    rintro f z eq
    cases eq
    cases h with
    | root => exact .inr ⟨_,⟨_,_,.two _ _,rfl⟩,q⟩
    | left _ m =>
      rcases ih _ _ rfl with ⟨x,y,rfl,u,v⟩ | ⟨_,⟨x,y,e,rfl⟩,k⟩
      · exact .inl ⟨_,_,rfl,.cons m u,v⟩
      · obtain ⟨_,_,l,h,j⟩ := m.pull e
        exact .inr ⟨_,⟨_,_,l,rfl⟩,((h.left z).app (j.left z)).trans k⟩
    | right _ m =>
      rcases ih _ _ rfl with ⟨x,y,rfl,u,v⟩ | ⟨_,⟨x,y,e,rfl⟩,k⟩
      · exact .inl ⟨_,_,rfl,u,.cons m v⟩
      · exact .inr ⟨_,⟨_,_,e,rfl⟩,
          ((Red.right x (.single m)).app (Red.right y (.single m))).trans k⟩

theorem Direct.other {f z g w t} (d : Direct f z t) (r : Red (g ⬝ w) t) : Below w z := by
  obtain ⟨_,_,rfl,_,a⟩ := d
  exact r.last_below.trans a.join.symm.below

theorem Direct.sync {f z g w t} (d : Direct f z t) (r : Red (g ⬝ w) t) (j : Join z w) :
    Direct g w t := by
  rcases r.first with h | ⟨_,⟨_,_,_,rfl⟩,k⟩
  · exact h
  · obtain ⟨_,_,rfl,_,m⟩ := d
    exact (not_same_after_split (m.join.symm.trans j) k).elim

def Target (a b t) := Red a t ∧ Red b t

theorem Target.symm {a b t} (p : Target a b t) : Target b a t := ⟨p.2,p.1⟩

def FixedAt (f z v) := ∃ w, Direct f z w ∧ Red v w

theorem FixedAt.both {f z g w} (p : FixedAt f z (g ⬝ w)) (q : FixedAt g w (f ⬝ z)) :
    Join f g ∧ Join z w := by
  obtain ⟨_,h,r⟩ := p
  obtain ⟨_,k,l⟩ := q
  have j := (k.other l).antisymm (h.other r)
  have d := h.sync r j
  obtain ⟨_,_,rfl,i,_⟩ := h
  obtain ⟨_,_,e,m,_⟩ := d
  cases e
  exact ⟨⟨_,i,m⟩,j⟩

theorem must_split {f z v} (h : ¬ FixedAt f z v) (j : Join (f ⬝ z) v) :
    ∃ x y, Eval f (s ⬝ x ⬝ y) ∧
      ∀ w, Target (f ⬝ z) v w → Red (x ⬝ z ⬝ (y ⬝ z)) w := by
  obtain ⟨u,p,q⟩ := j
  rcases p.first with k | ⟨_,⟨x,y,e,rfl⟩,_⟩
  · exact (h ⟨_,k,q⟩).elim
  refine ⟨_,_,e,?_⟩
  intro t r
  rcases r.1.first with k | ⟨_,⟨_,_,e',rfl⟩,m⟩
  · exact (h ⟨_,k,r.2⟩).elim
  cases e.unique e'; exact m

end Starling
