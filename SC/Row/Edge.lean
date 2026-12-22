import SC.BT.Trace
import SC.Top

/-!
Right-spine refinements. A node is a pair consisting of the left
factor and the entire suffix immediately below this factor.
-/
namespace Starling.Row
open BT

inductive Tree (stop : Term → Term → Prop) : Term → Term → Prop where
  | leaf {f z} : Stable f → Tree stop f z
  | cut {f z} : stop f z → Tree stop f z
  | fork {f x y z} : Eval f (s ⬝ x ⬝ y) → Tree stop y z →
      Tree stop (x ⬝ z) (y ⬝ z) → Tree stop f z

variable {R : Term → Term → Prop}

theorem Tree.mono {f z} {Q : Term → Term → Prop} (p : Tree R f z)
    (h : ∀ a b, R a b → Q a b) : Tree Q f z := by
  induction p with
  | leaf e => exact .leaf e
  | cut c => exact .cut (h _ _ c)
  | fork e _ _ a b => exact .fork e a b

def Blank (R : Term → Term → Prop) (f : Term) := ∀ ⦃z⦄, Wide z → Tree R f z

theorem deadWide {x} (d : ¬ HasHead x) : Wide x := by
  intro t
  cases t with
  | base => exact d ⟨_,.zero⟩
  | succ => exact d ⟨_,.one _⟩

theorem dullWide {x} (d : Dull x) : Wide x := by
  intro t
  apply d (no_tower_two (x := s) (y := s))
  cases t with
  | base => exact ⟨_,.one _⟩
  | succ => exact ⟨_,.two _ _⟩

theorem Tree.dead {x y} (h : ¬HasHead x) : Tree R x y := .leaf (stable_none h)

theorem Tree.dull {x y z} (d : Dull x) (w : Wide y) : Tree R (x ⬝ y) z := .dead (d w)

theorem Tree.zero (x) : Tree R Term.s x := .leaf (by intro a b e; cases e)
theorem Tree.one (x y) : Tree R (Starling.s ⬝ x) y :=
  .leaf (by intro a b e; cases e.one_inv)

theorem shuttle {a u v} (t : Tower a) (v' : Wide v)
    (d : Dull v) (e : ¬ HasHead (u ⬝ v)) :
    ∃ x y, Eval (s ⬝ a ⬝ u ⬝ v) (s ⬝ x ⬝ y) ∧ Dull x ∧ ¬ HasHead y := by
  induction t generalizing u v with
  | base => exact ⟨_,_,h1 _ _,d,e⟩
  | succ t ih =>
    obtain ⟨_,_,p,i,j⟩ := ih (v'.up _) (deadDull e) (d (v'.up _))
    exact ⟨_,_,.push (.two _ _) p,i,j⟩

theorem late {a b c x} (p : Eval a (s ⬝ (s ⬝ (s ⬝ (s ⬝ c))) ⬝ b)) (t : Tower c)
    (w : Wide x) : ∃ u v, Eval (a ⬝ x) (s ⬝ u ⬝ v) ∧ Dull u ∧ ¬HasHead v := by
  obtain ⟨_,_,q,i,j⟩ := shuttle (u := q2 b x) t (((w.up _).up _).up _)
    (dull3 w b) (dead4 w b)
  exact ⟨_,_,.push p (.push (.two _ _) (.push (.two _ _) q)),i,j⟩

/-- Only four shapes of the left factor need a recursive calculation.
In the last case the branch with a dull coefficient is already finished. -/
inductive Mode (R : Term → Term → Prop) (b x y : Term) : Prop where
  | done : Tree R (b ⬝ x) y → Mode R b x y
  | one {a} : b = s ⬝ a → Mode R b x y
  | two {c} : Eval b (s ⬝ s ⬝ c) → Mode R b x y
  | three {c} : Eval b (s ⬝ Iₛ ⬝ c) → Mode R b x y
  | four {c} : Eval b (s ⬝ Jₛ ⬝ c) → Mode R b x y

theorem mode (R b) {x y} (w : Wide x) (u : Wide y) : Mode R b x y := by
  by_cases h : HasHead (b ⬝ x)
  · rcases (has_wide w).mp h with rfl | ⟨_,rfl⟩ | ⟨_,_,e,t⟩
    · exact .done (.one _ _)
    · exact .one rfl
    cases t with
    | base => exact .two e
    | succ t =>
      cases t with
      | base => exact .three e
      | succ t =>
        cases t with
        | base => exact .four e
        | succ t =>
          obtain ⟨_,_,r,d,m⟩ := late e t w
          exact .done (.fork r (.dead m) (.dull d u))
  exact .done (.dead h)

theorem Tree.F {a x y} (p : Tree R x y) (q : Tree R (a ⬝ y) (x ⬝ y)) :
    Tree R (s ⬝ a ⬝ x) y := .fork (.two _ _) p q

theorem Tree.I {b c x y} (e : Eval b (s ⬝ s ⬝ c)) (p : Tree R (c ⬝ x) y)
    (q : Tree R (x ⬝ y) (c ⬝ x ⬝ y)) : Tree R (b ⬝ x) y :=
  .fork (.push e (.two _ _)) p q

theorem Tree.J {b c x y} (e : Eval b (s ⬝ Iₛ ⬝ c)) (p : Tree R (q2 c x) y)
    (q : Tree R (c ⬝ x ⬝ y) (q2 c x ⬝ y)) : Tree R (b ⬝ x) y :=
  .fork (.push e (h1 _ _)) p q

theorem Tree.K {b c x y} (e : Eval b (s ⬝ Jₛ ⬝ c)) (w : Wide x) (v : Wide y)
    (p : Tree R (q3 c x) y) : Tree R (b ⬝ x) y :=
  .fork (.push e (h2 _ _)) p (.dull (dull2 w _) v)

/-- The first upper branch of an unfinished expansion. -/
theorem branch {f z} (ok : ∀ i j, Tree R (Z i j) z) (p : ¬Tree R f z) :
    ∃ t a b, RayPath f t ∧ Eval t (s ⬝ a ⬝ b) ∧ ¬ R t z ∧ ¬ Tree R (a ⬝ z) (b ⬝ z) := by
  induction settles f with
  | seed => exact (p (ok _ _)).elim
  | stop k => exact (p (.leaf k)).elim
  | @more t a b e r ih =>
    by_cases q : Tree R b z
    · exact ⟨_,_,_,.refl _,e,fun h => p (.cut h),fun h => p (.fork e q h)⟩
    obtain ⟨_,_,_,l,h⟩ := ih q
    exact ⟨_,_,_,.cons e l,h⟩

end Starling.Row
