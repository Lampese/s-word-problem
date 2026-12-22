import SC.Aligned

/-!
Right suffixes act freely on all their common upper bounds. The alphabet
may even grow as the word is read, with a one-letter delay.
-/
namespace Starling

/-- After matching a strictly smaller coefficient, the next coefficient
on the longer ray has the old base as a proper suffix. -/
theorem RayPath.rest {f t p} (r : RayPath f t) (h : Join t p) (j : ¬ Join p f) (z) :
    ∃ x, Below ((x ⬝ z) ⬝ (p ⬝ z)) (f ⬝ z) := by
  induction r with
  | refl => exact (j h.symm).elim
  | @cons f x y t e r ih =>
    have b := (Jump.root (z := z) e).red.join.symm.below
    by_cases q : Join p y
    · exact ⟨x,((Join.refl _).app (q.app (.refl z))).below.trans b⟩
    obtain ⟨a,k⟩ := ih h q
    exact ⟨a,k.trans ((Suffix.up _ .here).toBelow.trans b)⟩

theorem Below.after {p f z t} (a : Below p f) (k : ¬ Join p f)
    (u : Below (p ⬝ z) t) (v : Below (f ⬝ z) t) :
    ∃ x, Below ((x ⬝ z) ⬝ (p ⬝ z)) (f ⬝ z) := by
  obtain ⟨_,r,h⟩ := a.through u v (.refl _)
  exact r.rest h k _

namespace Words

/-- The first letter must lie below b. Every later letter must lie
below the base just before reading the previous letter. -/
def Allowed (b z : Term) : List Term → Prop
  | [] => True
  | p :: xs => Below p b ∧ Allowed z (p ⬝ z) xs

theorem constant {b z} {xs : List Term} (h : Below b z) (k : ∀ p ∈ xs, Below p b) :
    Allowed b z xs := by
  induction xs generalizing b z with
  | nil => trivial
  | cons p xs ih =>
    exact ⟨k p (.head _),ih (Suffix.up _ .here).toBelow
      (fun a l => (k a (.tail _ l)).trans h)⟩

/-- A word from the old alphabet cannot pass a new coefficient. -/
theorem barrier {b z} {xs : List Term} (a : Allowed b z xs) (x) :
    ¬ Below ((x ⬝ b) ⬝ z) (wrap xs z) := by
  induction xs generalizing b z x with
  | nil =>
    intro h
    exact no_proper_join ⟨_,.here⟩ ((Suffix.up _ .here).toBelow.antisymm h)
  | cons p xs ih =>
    intro h
    obtain ⟨k,r⟩ := a
    have d := k.trans (Suffix.up x .here).toBelow
    have j : ¬ Join p (x ⬝ b) := fun q =>
      no_proper_join ⟨_,.here⟩ ((Suffix.up _ .here).toBelow.antisymm (q.symm.below.trans k))
    obtain ⟨_,e⟩ := d.after j (wrap_suf xs (p ⬝ z)).toBelow h
    exact ih r _ (e.trans h)

theorem first {p q z xs ys} (k : Below p q) (a : Allowed z (p ⬝ z) xs)
    (h : Below (wrap (q::ys) z) (wrap (p::xs) z)) : Join p q := by
  apply Classical.byContradiction
  intro j
  obtain ⟨x,e⟩ := k.after j (wrap_suf xs (p ⬝ z)).toBelow
    ((wrap_suf ys (q ⬝ z)).toBelow.trans h)
  exact barrier a x (e.trans ((wrap_suf ys (q ⬝ z)).toBelow.trans h))

inductive Agree : List Term → List Term → Prop where
  | nil : Agree [] []
  | cons {p q xs ys} : Join p q → Agree xs ys → Agree (p::xs) (q::ys)

theorem Agree.join {xs ys} (r : Agree xs ys) {z w} (h : Join z w) :
    Join (wrap xs z) (wrap ys w) := by
  induction r generalizing z w with
  | nil => exact h
  | cons j _ ih => exact ih (j.app h)

theorem change {b c z w xs} (r : Allowed b z xs) (i : Join b c) (j : Join z w) :
    Allowed c w xs := by
  induction xs generalizing b c z w with
  | nil => trivial
  | cons _ _ ih => exact ⟨r.1.trans i.below, ih r.2 j ((Join.refl _).app j)⟩

theorem free {b z xs ys} (a : Allowed b z xs) (d : Allowed b z ys) :
    Join (wrap xs z) (wrap ys z) ↔ Agree xs ys := by
  refine ⟨fun h => ?_,fun r => r.join (.refl _)⟩
  induction xs generalizing b z ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons => exact (no_right_fixed_point _ _ _ h).elim
  | cons p xs ih =>
    cases ys with
    | nil => exact (no_right_fixed_point _ _ _ h.symm).elim
    | cons q ys =>
      have j : Join p q := by
        rcases a.1.compare d.1 with k | k
        · exact first k a.2 h.symm.below
        exact (first k d.2 h.below).symm
      have e := j.symm.app (.refl z)
      refine .cons j (ih a.2 (change d.2 (.refl _) e) (h.trans ?_))
      obtain ⟨_,r,s⟩ := e
      exact ⟨_,wrap_red ys r,wrap_red ys s⟩

theorem literal {z xs ys} (a : ∀ x ∈ xs, Suffix x z) (d : ∀ y ∈ ys, Suffix y z) :
    Join (wrap xs z) (wrap ys z) ↔ xs = ys := by
  rw [free (constant Suffix.here.toBelow (fun p l => (a p l).toBelow))
    (constant Suffix.here.toBelow (fun p l => (d p l).toBelow))]
  constructor
  · intro r
    induction r with
    | nil => rfl
    | @cons p q xs ys j _ ih =>
      have k : p = q := by
        rcases (a p (.head _)).compare (d q (.head _)) with e | e
        · exact e.cases'.resolve_right (fun v => no_proper_join v j)
        exact (e.cases'.resolve_right (fun v => no_proper_join v j.symm)).symm
      rw [k,ih (fun x l => a x (.tail _ l)) (fun y l => d y (.tail _ l))]
  intro e
  subst ys
  clear d a
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

end Words
end Starling
