import SC.HeadCriterion

namespace Starling

inductive View : Term → Type where
  | zero : View s
  | one (a) : View (s ⬝ a)
  | two (a b) : View (s ⬝ a ⬝ b)
  | next {t} (u) : Head t u → View t

def view : (t : Term) → View t
  | s => .zero
  | f ⬝ z =>
    match view f with
    | .zero => .one _
    | .one a => .two a _
    | .two a b => .next _ (.root a b z)
    | .next _u p => .next _ (.left z p)

theorem Head.unique {a b c} (p : Head a b) (q : Head a c) : b = c := by
  induction p generalizing c with
  | root =>
    cases q with
    | root => rfl
    | left _ k => cases k with | left _ j => cases j with | left _ m => cases m
  | left _ p ih =>
    cases q with
    | root => cases p with | left _ j => cases j with | left _ m => cases m
    | left _ k => rw [ih k]

inductive HeadPath : Term → Term → Prop where
  | refl (a) : HeadPath a a
  | cons {t u v} : Head t u → HeadPath u v → HeadPath t v

theorem HeadPath.left {t u} (p : HeadPath t u) (z) : HeadPath (t ⬝ z) (u ⬝ z) := by
  induction p with
  | refl => exact .refl _
  | cons k _ ih => exact .cons (.left _ k) ih

theorem HeadPath.trans {t u v} (p : HeadPath t u) (q : HeadPath u v) : HeadPath t v := by
  induction p with
  | refl => exact q
  | cons k _ ih => exact .cons k (ih q)

theorem Eval.path {t u} (p : Eval t u) : HeadPath t u := by
  induction p with
  | zero | one | two => exact .refl _
  | push _ _ ih ik => exact (ih.left _).trans (.cons (.root _ _ _) ik)

theorem HeadPath.back {t u} (p : HeadPath t u) (e : Eval u u) : Eval t u := by
  induction p with
  | refl => exact e
  | cons q _ ih => exact q.back (ih e)

theorem Eval.done {t u} (p : Eval t u) : Eval u u := by
  rcases p.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · exact .zero
  · exact .one _
  · exact .two _ _

theorem Eval.no_head {t u v} (p : Eval t u) (h : Head u v) : False := by
  rcases p.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · cases h
  · cases h with | left _ k => cases k
  · cases h with | left _ k => cases k with | left _ m => cases m

theorem Head.has {t u} (r : Head t u) (h : HasHead t) : HasHead u := by
  obtain ⟨_,p⟩ := h
  cases p.path with
  | refl => exact (p.no_head r).elim
  | cons k l => cases r.unique k; exact ⟨_,l.back p.done⟩

namespace HeadCompute

structure Live where
  term : Term
  ok : HasHead term

def smaller (a b : Live) := Head b.term a.term

theorem wf : WellFounded smaller := by
  constructor
  rintro ⟨t,h⟩
  have r := h
  obtain ⟨u,e⟩ := r
  have d := e.done
  have l := e.path
  clear e
  suffices ∀ v, HeadPath v u → ∀ g, Acc smaller ⟨v,g⟩ by exact this t l _
  clear l h
  intro v p
  induction p with
  | refl =>
    intro g
    exact .intro _ fun _ r => (d.no_head r).elim
  | cons k _ ih =>
    intro g
    refine .intro _ ?_
    rintro ⟨_,_⟩ q
    cases k.unique q
    exact ih d _

local instance : WellFoundedRelation Live where
  rel := smaller
  wf := wf

def run (t : Term) (h : HasHead t) : {v // Eval t v} :=
  match view t with
  | .zero => ⟨_,.zero⟩
  | .one _ => ⟨_,.one _⟩
  | .two _ _ => ⟨_,.two _ _⟩
  | .next u p =>
    let k := run u (p.has h)
    ⟨k.1,p.back k.2⟩
termination_by (⟨t,h⟩ : Live)
decreasing_by exact p

end HeadCompute

def witnessedHead (t) (h : HasHead t) : {v // Eval t v} := HeadCompute.run t h

end Starling
