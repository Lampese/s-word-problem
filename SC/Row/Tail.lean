import SC.Row.Dead

/-! The terminal symbol S a preceded by zero or more S S nodes.
Applying such a term to z passes through z on the second-child ray. -/
namespace Starling.Row
open BT

inductive Pass : Term → Prop where
  | one (a) : Pass (s ⬝ a)
  | next {t u} : Eval t (s ⬝ s ⬝ u) → Pass u → Pass t

theorem Pass.path {a} (p : Pass a) (z) : RayPath (a ⬝ z) z := by
  induction p with
  | one => exact .cons (.two _ _) (.refl _)
  | next e _ ih => exact .cons (.push e (.two _ _)) ih

theorem Pass.ne {a} (p : Pass a) : a ≠ s := by
  rintro rfl
  cases p with | next e => cases e

theorem tallPass {a} (t : Tall a) : Pass a := by
  rcases t with ⟨h,n⟩
  cases h with
  | base => contradiction
  | succ => exact .one _

inductive Gate : Term → Term → Prop where
  | zach (m n z) : Gate (Z m n) z
  | back {f x y z} : Eval f (s ⬝ x ⬝ y) → Pass x → Pass y → RayPath z f → Gate f z

/-- All the terms on the ray are wide. -/
def Away (f : Term) := ∀ ⦃t⦄, RayPath f t → Wide t

theorem Away.wide {f} (h : Away f) : Wide f := h (.refl _)

theorem Away.dead {t} (h : ¬ HasHead t) : Away t := by
  intro u p
  cases p with
  | refl => exact deadWide h
  | cons h' => exact (h ⟨_,h'⟩).elim

theorem Away.one {z} (w : Wide z) : Away (s ⬝ z) := by
  intro u p
  cases p with
  | refl => exact w.up _
  | cons h => cases h.one_inv

theorem Away.back {f x y} (e : Eval f (s ⬝ x ⬝ y)) (p : Away y) : Away f := by
  intro t r
  cases r with
  | refl => exact fun g => g.no_eval2 e
  | cons h q => cases h.unique e; exact p q

theorem suffixHead {t u} (p : Eval t u) :
    ∀ x y, u = s ⬝ x ⬝ y → ∀ g z, t = g ⬝ z → Suffix z y := by
  induction p with
  | zero | one => simp
  | two => rintro _ _ h _ _ r; cases r; cases h; exact .here
  | push _ _ _ ih =>
    rintro _ _ h _ _ r
    cases r
    exact (Suffix.up _ .here).trans (ih _ _ h _ _ rfl)

theorem via {z f t} (k : Suffix z f) (p : RayPath f t) :
    RayPath z t ∨ ∃ a b, t = a ⬝ b ∧ Suffix z b := by
  induction p with
  | refl =>
    cases k with
    | here => exact .inl (.refl _)
    | up _ h => exact .inr ⟨_,_,rfl,h⟩
  | cons e _ ih =>
    cases k with
    | here => exact .inl (.cons e ‹_›)
    | up _ h => exact ih (h.trans (suffixHead e _ _ rfl _ _ rfl))

theorem wideUp {z t} (k : Suffix z t) (w : Wide z) : Wide t := by
  induction k with
  | here => exact w
  | up _ _ ih => exact ih.up _

theorem Away.up {z} (p : Away z) (f) : Away (f ⬝ z) := by
  intro t h
  rcases via (.up _ .here) h with q|⟨_,_,rfl,k⟩
  · exact p q
  exact (wideUp k p.wide).up _

theorem viaTall {z f t a b} (w : Wide z) (p : RayPath (f ⬝ z) t)
    (e : Eval t (s ⬝ a ⬝ b)) (k : Tower b) : RayPath z t := by
  rcases via (.up _ .here) p with q|⟨_,_,rfl,h⟩
  · exact q
  exact (wideUp (h.trans (suffixHead e _ _ rfl _ _ rfl)) w k).elim

end Starling.Row
