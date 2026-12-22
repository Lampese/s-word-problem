import SC.Row.Finite

/-!
Neither a bare tail ending in S nor a tail of the form (S S)^k (S b).
Products of two such terms cannot reach an S or S b on their ray.
-/
namespace Starling.Row
open BT

def Nonzero (t) := ¬ RayPath t s
structure Inner (t : Term) : Prop where
  nz : Nonzero t
  out : ¬Pass t

theorem Nonzero.ne {t} (h : Nonzero t) : t ≠ s := by
  rintro rfl
  exact h (.refl _)

theorem Nonzero.up {t} (h : Nonzero t) (f) : Nonzero (f ⬝ t) := by
  intro l
  rcases via (.up _ .here) l with k|⟨_,_,e,_⟩
  · exact h k
  cases e

theorem Nonzero.back {t a b} (e : Eval t (s ⬝ a ⬝ b)) (h : Nonzero b) : Nonzero t := by
  intro p
  cases p with
  | refl => cases e
  | cons j k => cases j.unique e; exact h k

theorem Nonzero.tail {t u} (h : Nonzero t) (p : RayPath t u) : Nonzero u :=
  fun q => h (p.trans q)

theorem Pass.finish {t} (p : Pass t) : Finishes t := by
  induction p with
  | one => exact .one _
  | next e _ ih => exact .more e ih

theorem Pass.nz {t} (p : Pass t) : Nonzero t := by
  induction p with
  | one =>
    intro h
    cases h with | cons e => cases e.one_inv
  | next e _ ih => exact .back e ih

theorem Inner.wide {t} (p : Inner t) : Wide t := by
  intro k
  exact p.out (tallPass ⟨k,p.nz.ne⟩)

theorem Inner.up {t f} (h : Inner t) (a : f ≠ s) : Inner (f ⬝ t) := by
  refine ⟨h.nz.up _,?_⟩
  intro p
  cases p with
  | one => contradiction
  | next e k =>
    obtain ⟨_,rfl⟩ := (ss_info e _ rfl).2 _ _ rfl h.nz.ne
    exact h.out k

theorem Inner.back {t a b} (e : Eval t (s ⬝ a ⬝ b))
    (h : Nonzero b) (p : a ≠ s ∨ ¬Pass b) : Inner t := by
  refine ⟨.back e h,?_⟩
  intro u
  cases u with
  | one => cases e.one_inv
  | next f k =>
    cases f.unique e
    exact p.elim (fun n => n rfl) (fun n => n k)

theorem Inner.rise {u t} (k : RayPath t u) (h : Inner u) : Inner t := by
  induction k with
  | refl => exact h
  | cons e _ ih => exact .back e (ih h).nz (.inr (ih h).out)

theorem Inner.pair {x y t} (e : Eval t (s ⬝ x ⬝ y)) (p : Pass x) (q : Pass y) :
    Inner t := .back e q.nz (.inl p.ne)

theorem Chain_inner {t} (p : Chain t) : Inner t := by
  induction p with
  | base h k => exact .pair (.two _ _) (tallPass h) (tallPass k)
  | more _ _ ih => exact .back (.two _ _) ih.nz (.inr ih.out)

theorem Inner.next {f z x y} (p : Inner f) (q : Inner z)
    (e : Eval (f ⬝ z) (s ⬝ x ⬝ y)) : ∃ a b, y = a ⬝ b ∧ Inner a ∧ Inner b := by
  suffices ∀ {u v}, Eval u v → ∀ {f z x y}, u = f ⬝ z → v = s ⬝ x ⬝ y →
      Inner f → Inner z → ∃ a b, y = a ⬝ b ∧ Inner a ∧ Inner b from
    this e rfl rfl p q
  clear f z x y e p q
  intro u v e
  induction e with
  | zero | one => intro _ _ _ _ _ h; cases h
  | two => rintro _ _ _ _ h _ i _; cases h; exact (i.out (.one _)).elim
  | @push f a b z _ r t _ ih =>
    rintro _ _ _ _ h g p q
    cases h
    have d := p.nz.tail (.cons r (.refl _))
    by_cases n : a = s
    · subst a
      cases t.two_inv.symm.trans g
      exact ⟨_,_,rfl,⟨d,fun k => p.out (.next r k)⟩,q⟩
    exact ih rfl g (q.up n) (q.up d.ne)

theorem Inner.product {f z} (p : Inner f) (q : Inner z) : ¬ Finishes (f ⬝ z) := by
  suffices ∀ {t}, Finishes t → ∀ {f z}, t = f ⬝ z → Inner f → Inner z → False from
    fun k => this k rfl p q
  intro t k
  induction k with
  | zero => intro _ _ e; cases e
  | one => rintro _ _ e h _; cases e; exact h.nz.ne rfl
  | more e _ ih =>
    rintro _ _ rfl i j
    obtain ⟨_,_,r,a,b⟩ := i.next j e
    exact ih r a b

theorem finishPath {t u} (p : RayPath t u) (k : Finishes u) : Finishes t := by
  induction p with
  | refl => exact k
  | cons e _ ih => exact .more e (ih k)

theorem foreverWide {t} (h : ¬ Finishes t) : Wide t := by
  intro q
  cases q with
  | base => exact h .zero
  | succ => exact h (.one _)

end Starling.Row
