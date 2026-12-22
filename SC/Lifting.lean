import SC.Convergence

/-!
Recovering the two factors inside one conversion class.

If f ~ g and z ~ w, then a proof of f z = g w in a controlled theory already
forces f = g and z = w in that same theory. Plain cancellation has no such
property. For the proof only the shape of the two product derivations matters.
-/
namespace Starling

/-- After an application has reduced to another application, its original
argument is a right suffix, up to conversion, of the new argument. -/
theorem Red.last_below {f z g w} (r : Red (f ⬝ z) (g ⬝ w)) : Below z w := by
  obtain ⟨v,q,h,k⟩ := Proper.red ⟨f,.here⟩ r
  have a : Suffix v w := by
    cases k with
    | here => exact .here
    | up _ u => exact (Suffix.up _ .here).trans u
  exact q.join.below.trans a.toBelow

theorem not_same_after_split {f z y w g} (h : Join z w)
    (r : Red (f ⬝ (y ⬝ w)) (g ⬝ z)) : False := by
  have i : Below (y ⬝ w) w := r.last_below.trans h.below
  have j : Below w (y ⬝ w) := (Suffix.up y .here).toBelow
  exact no_proper_join ⟨y,.here⟩ (j.antisymm i)

namespace Finite

theorem Fuse.lift {c f z t} (p : Fuse c f z t) {g w} (q : Fuse c g w t)
    (l : Join f g) (r : Join z w) : f = g ∧ z = w := by
  induction p generalizing g w with
  | keep _ =>
    cases q with
    | keep => exact ⟨rfl,rfl⟩
    | split _ a b e =>
      exact (not_same_after_split r ((a.red.app b.red).trans e.red)).elim
  | split _ a b e i j k =>
    cases q with
    | keep => exact (not_same_after_split r.symm ((a.red.app b.red).trans e.red)).elim
    | split _ u v h =>
      obtain ⟨x,y⟩ := l.children (.two _ _) (.two _ _)
      obtain ⟨hp,hq⟩ := k h (a.red.join.symm.trans ((x.app r).trans u.red.join))
        (b.red.join.symm.trans ((y.app r).trans v.red.join))
      cases hp; cases hq
      obtain ⟨rfl,rfl⟩ := i u x r
      obtain ⟨rfl,_⟩ := j v y r
      exact ⟨rfl,rfl⟩

theorem factor {c f g z w} (p : form c (f ⬝ z) = form c (g ⬝ w))
    (l : Join f g) (r : Join z w) : form c f = form c g ∧ form c z = form c w := by
  have k := (fuse_exists c (form c f) (form c z)).choose_spec
  have h := (fuse_exists c (form c g) (form c w)).choose_spec
  change Fuse c _ _ (form c (f ⬝ z)) at k
  change Fuse c _ _ (form c (g ⬝ w)) at h
  rw [← p] at h
  exact k.lift h ((form_red _ _).join.symm.trans (l.trans (form_red _ _).join))
    ((form_red _ _).join.symm.trans (r.trans (form_red _ _).join))

end Finite

namespace Controlled

theorem Merge.lift {d f z t} (p : Merge d f z t) {g w} (q : Merge d g w t)
    (l : Join f g) (r : Join z w) : f = g ∧ z = w := by
  induction p generalizing g w with
  | keep _ =>
    cases q with
    | keep => exact ⟨rfl,rfl⟩
    | split _ a b e =>
      exact (not_same_after_split r ((a.red.app b.red).trans e.red)).elim
  | split _ a b e i j k =>
    cases q with
    | keep => exact (not_same_after_split r.symm ((a.red.app b.red).trans e.red)).elim
    | split _ u v h =>
      obtain ⟨x,y⟩ := l.children (.two _ _) (.two _ _)
      obtain ⟨hp,hq⟩ := k h (a.red.join.symm.trans ((x.app r).trans u.red.join))
        (b.red.join.symm.trans ((y.app r).trans v.red.join))
      cases hp; cases hq
      obtain ⟨rfl,rfl⟩ := i u x r
      obtain ⟨rfl,_⟩ := j v y r
      exact ⟨rfl,rfl⟩

theorem factor {d f g z w} (p : norm d (f ⬝ z) = norm d (g ⬝ w))
    (l : Join f g) (r : Join z w) : norm d f = norm d g ∧ norm d z = norm d w := by
  have k := product_ok d (norm d f) (norm d z)
  have h := product_ok d (norm d g) (norm d w)
  change Merge d _ _ (norm d (f ⬝ z)) at k
  change Merge d _ _ (norm d (g ⬝ w)) at h
  rw [← p] at h
  exact k.lift h ((norm_red _ _).join.symm.trans (l.trans (norm_red _ _).join))
    ((norm_red _ _).join.symm.trans (r.trans (norm_red _ _).join))

theorem E.factor {c f g z w} (p : E c (f ⬝ z) (g ⬝ w))
    (l : Join f g) (r : Join z w) : E c f g ∧ E c z w := by
  rw [normal_iff] at p ⊢
  obtain ⟨a,b⟩ := Controlled.factor p l r
  exact ⟨a,(normal_iff _ _ _).mpr b⟩

end Controlled
end Starling
