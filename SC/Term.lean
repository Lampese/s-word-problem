import Std

/-! Closed pure S terms.  `Eval` computes a head form, without evaluating its arguments. -/
namespace Starling

inductive Term where
  | s
  | app (f u : Term)
  deriving DecidableEq, Repr, Inhabited

export Term (s)
infixl:72 " ⬝ " => Term.app

def size : Term → Nat
  | s => 1
  | f ⬝ z => size f + size z

theorem size_pos (t : Term) : 0 < size t := by
  induction t <;> simp only [size] <;> omega

inductive Step : Term → Term → Prop where
  | root (x y z) : Step (s ⬝ x ⬝ y ⬝ z) (x ⬝ z ⬝ (y ⬝ z))
  | left {f g} (z) : Step f g → Step (f ⬝ z) (g ⬝ z)
  | right (f) {z w} : Step z w → Step (f ⬝ z) (f ⬝ w)

inductive Red : Term → Term → Prop where
  | refl (a) : Red a a
  | cons {a b c} : Step a b → Red b c → Red a c

namespace Red

theorem single {a b} (r : Step a b) : Red a b := .cons r (.refl _)

theorem trans {a b c} (r : Red a b) (s' : Red b c) : Red a c := by
  induction r with
  | refl => exact s'
  | cons h _ ih => exact .cons h (ih s')

theorem left {a b} (r : Red a b) (z) : Red (a ⬝ z) (b ⬝ z) := by
  induction r with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.left _ h) ih

theorem right (f) {a b} (r : Red a b) : Red (f ⬝ a) (f ⬝ b) := by
  induction r with
  | refl => exact .refl _
  | cons h _ ih => exact .cons (.right _ h) ih

theorem app {a b c d} (r : Red a b) (h : Red c d) : Red (a ⬝ c) (b ⬝ d) :=
  (r.left _).trans (right _ h)

end Red

inductive Eval : Term → Term → Prop where
  | zero : Eval s s
  | one (a) : Eval (s ⬝ a) (s ⬝ a)
  | two (a b) : Eval (s ⬝ a ⬝ b) (s ⬝ a ⬝ b)
  | push {f a b z u} : Eval f (s ⬝ a ⬝ b) → Eval (a ⬝ z ⬝ (b ⬝ z)) u → Eval (f ⬝ z) u

theorem Eval.red {t u} (h : Eval t u) : Red t u := by
  induction h with
  | zero | one | two => exact .refl _
  | push _ _ ih ih' => exact (ih.left _).trans (.cons (.root _ _ _) ih')

theorem Eval.form {t u} (h : Eval t u) :
    u = s ∨ (∃ x, u = s ⬝ x) ∨ ∃ x y, u = s ⬝ x ⬝ y := by
  induction h with
  | zero => exact .inl rfl
  | one => exact .inr (.inl ⟨_,rfl⟩)
  | two => exact .inr (.inr ⟨_,_,rfl⟩)
  | push _ _ _ ih => exact ih

theorem Eval.s_inv {u} (h : Eval s u) : u = s := by cases h; rfl

theorem Eval.one_inv {x u} (h : Eval (s ⬝ x) u) : u = s ⬝ x := by
  cases h with
  | one => rfl
  | push e => cases e

theorem Eval.two_inv {x y u} (h : Eval (s ⬝ x ⬝ y) u) : u = s ⬝ x ⬝ y := by
  cases h with
  | two => rfl
  | push e => cases e.one_inv

theorem Eval.unique {t u v} (h : Eval t u) (k : Eval t v) : u = v := by
  induction h generalizing v with
  | zero => exact k.s_inv.symm
  | one => exact k.one_inv.symm
  | two => exact k.two_inv.symm
  | push e _ ih ih' =>
    cases k with
    | one => cases e
    | two => cases e.one_inv
    | push p q =>
      obtain ⟨rfl,rfl⟩ := Term.app.inj (ih p) |>.imp_left (fun h => (Term.app.inj h).2)
      exact ih' q

inductive Head : Term → Term → Prop where
  | root (x y z) : Head (s ⬝ x ⬝ y ⬝ z) (x ⬝ z ⬝ (y ⬝ z))
  | left {f g} (z) : Head f g → Head (f ⬝ z) (g ⬝ z)

theorem Head.step {t u} (h : Head t u) : Step t u := by
  induction h with
  | root => exact .root _ _ _
  | left _ _ ih => exact .left _ ih

theorem Head.back {t u v} (h : Head t u) (q : Eval u v) : Eval t v := by
  induction h generalizing v with
  | root => exact .push (.two _ _) q
  | @left f g z p ih =>
    cases q with
    | one => cases p
    | two =>
      cases p with
      | left _ e => cases e
    | push a b => exact .push (ih a) b

theorem head_or_done (t : Term) : (∃ u, Head t u) ∨ Eval t t := by
  induction t with
  | s => exact .inr .zero
  | app f z ih _ =>
    rcases ih with ⟨g,p⟩ | h
    · exact .inl ⟨_, .left z p⟩
    rcases h.form with rfl | ⟨x,rfl⟩ | ⟨x,y,rfl⟩
    · exact .inr (.one _)
    · exact .inr (.two _ _)
    · exact .inl ⟨_, .root _ _ _⟩

/-- Finite descent through the second argument of two-argument head forms. -/
inductive Finishes : Term → Prop where
  | zero : Finishes s
  | one (a) : Finishes (s ⬝ a)
  | more {t x y} : Eval t (s ⬝ x ⬝ y) → Finishes y → Finishes t

end Starling
