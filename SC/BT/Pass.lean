import SC.BT.Equality

/-!
A finite inspection along all infinite branches. P restricts the left
child at binary heads before reaching one of the stopping terms E.
-/
namespace Starling.BT

inductive Pass (P E : Term → Prop) : Term → Prop where
  | stop {t} : E t → Pass P E t
  | fin {t} : FinBT t → Pass P E t
  | one {a} : Pass P E a → Pass P E (s ⬝ a)
  | two {t a b} : Eval t (s ⬝ a ⬝ b) → P a → Pass P E a → Pass P E b → Pass P E t

def Quiet (a : Term) := ∀ ⦃q⦄, Chain q → ¬ Same a q
def Allows (z x : Term) := Quiet x ∨ x = z
abbrev To (P : Term → Prop) (z : Term) := Pass P (· = z)

namespace Pass
variable {P Q E F : Term → Prop} {a b t : Term}

theorem bind (p : Pass P E t) (h : ∀ {x}, P x → Q x)
    (k : ∀ {x}, E x → Pass Q F x) : Pass Q F t := by
  induction p with
  | stop r => exact k r
  | fin f => exact .fin f
  | one _ ih => exact .one ih
  | two e l _ _ i j => exact .two e (h l) i j

theorem thenTo (p : To P a t) (k : Pass P E a) : Pass P E t :=
  p.bind (fun x => x) (by rintro _ rfl; exact k)

theorem finish (p : Pass P E t) (k : ∀ {x}, E x → FinBT x) : FinBT t := by
  induction p with
  | stop r => exact k r
  | fin f => exact f
  | one _ ih => exact ih.one
  | two e _ _ _ i j => exact i.eval e j

theorem allow (p : Pass Quiet E t) (z) : Pass (Allows z) E t :=
  p.bind (fun h => .inl h) (fun h => .stop h)

theorem erase (p : Pass P E t) : Pass (fun _ => True) E t :=
  p.bind (fun _ => trivial) (fun h => .stop h)

end Pass

theorem Chain.ready {q} (p : Chain q) : Ready q := by
  cases p with
  | base h | more h =>
    exact .inr (.inr ⟨_,_,.two _ _,by first | exact h.1 | exact h⟩)

theorem quietDull {u} (d : Dull u) : Quiet u := by
  intro q h k
  have r := k.symm.normal h.normal
  exact d h.wide (((has_wide h.wide).mpr h.ready).back (r.left _))

theorem quietTower {a} (p : Tower a) : Quiet a := by
  intro q h k
  have e := (towerNormal p).eq (k.symm.normal h.normal)
  exact h.wide (e ▸ p)

theorem quietApp {b z} (t : Tall b) (w : Wide z) (d : Dull z) : Quiet (b ⬝ z) := by
  intro q h k
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ a =>
    obtain ⟨_,_,rfl,_,j⟩ := redTwo (k.symm.normal h.normal) _ _ rfl
    cases h with
    | base _ h => exact wide_red w j h.1
    | more _ h =>
      exact d h.wide (((has_wide h.wide).mpr h.ready).back (j.left _))

theorem quietInf {u} (h : ¬FinBT u) : Quiet u :=
  fun _ q k => h (k.symm.finite (fin_normal q.normal))

theorem quietFlow {p z} (h : Chain p) (w : Wide z) (d : Dull z) :
    To Quiet z (p ⬝ z) := by
  induction h with
  | @base a b t q =>
    have f := fin_dead (d (w.up b))
    have l := late w d (.inl q)
    rcases t with ⟨t,na⟩
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base =>
        refine .two (h2 _ _) (quietApp q w d) ?_ (.fin f)
        obtain ⟨q,hb⟩ := q
        cases q with
        | base => contradiction
        | succ v =>
          exact .two (.two _ _) (quietTower v) (.fin (fin_normal (towerNormal v))) (.stop rfl)
      | succ t =>
        cases t with
        | base => exact .fin (FinBT.eval (h3 _ _) f l)
        | succ t =>
          cases t with
          | base => exact .fin (FinBT.eval (h4 _ _) l (fin_dead (dead4 w _)))
          | succ t => exact .fin (finHigh t w)
  | @more a b t q ih =>
    have f := fin_dead (d (w.up b))
    have l := late w d (.inr q.wide)
    cases t with
    | base => exact .two (h1 _ _) (quietDull d) (.stop rfl) ih
    | succ t =>
      cases t with
      | base =>
        exact .two (h2 _ _) (quietDull (productDull q.wide w)) ih (.fin f)
      | succ t =>
        cases t with
        | base => exact .fin (FinBT.eval (h3 _ _) f l)
        | succ t =>
          cases t with
          | base => exact .fin (FinBT.eval (h4 _ _) l (fin_dead (dead4 w _)))
          | succ t => exact .fin (finHigh t w)

theorem quietThree {b z} (h : Chain z) (t : Tall b) : To Quiet (q2 b z) (q3 b z) := by
  have w := h.wide
  have v := (w.up b).up z
  have d := dull2 w b
  have a := quietFlow h v d
  have u := productDull w v
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ t =>
    cases t with
    | base => exact .two (h1 _ _) (quietDull d) (.stop rfl) a
    | succ t =>
      cases t with
      | base =>
        exact .two (h2 _ _) (quietDull u) a (.fin (fin_dead (d (v.up _))))
      | succ t =>
        cases t with
        | base =>
          exact .fin (FinBT.eval (h3 _ _) (fin_dead (d (v.up _))) (late v d (.inr w)))
        | succ t =>
          cases t with
          | base => exact .fin (FinBT.eval (h4 _ _) (late v d (.inr w)) (fin_dead (dead4 v _)))
          | succ t => exact .fin (finHigh t v)

end Starling.BT
