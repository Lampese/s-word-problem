/-!
RTA problem 97, stated independently of the solution.
https://www.cs.tau.ac.il/~nachum/rtaloop/problems/97.html

A term is a finite binary tree with every leaf labelled S. A step
contracts one occurrence of the rule, anywhere. Conversion is a
finite path of such steps in either direction.
-/
namespace RTA97

inductive Expr where
  | S
  | app (f x : Expr)

open Expr

inductive Step : Expr → Expr → Prop where
  | root (x y z) : Step (app (app (app S x) y) z) (app (app x z) (app y z))
  | left {f g} (z) : Step f g → Step (app f z) (app g z)
  | right (f) {z w} : Step z w → Step (app f z) (app f w)

inductive Converts : Expr → Expr → Prop where
  | stop (a) : Converts a a
  | forward {a b c} : Step a b → Converts b c → Converts a c
  | backward {a b c} : Step b a → Converts b c → Converts a c

def Correct (answer : Expr → Expr → Bool) : Prop :=
  ∀ a b, answer a b = true ↔ Converts a b

end RTA97
