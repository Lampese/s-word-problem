import SC.Row.Run

/-! Extend the second-child ray through unary nodes. It visits only a
finite number of unary nodes, even on an infinite tree. -/
namespace Starling.Row
open BT Ray

inductive Unaries : Term → Nat → Prop where
  | none {t} : ¬Finishes t → Unaries t 0
  | zero : Unaries s 0
  | one {x n} : Unaries x n → Unaries (s ⬝ x) (n+1)
  | two {t a b n} : Eval t (s ⬝ a ⬝ b) → Unaries b n → Unaries t n

theorem Unaries.change {t u n} (p : Unaries t n) (k : Same t u) : Unaries u n := by
  induction p generalizing u with
  | none q => exact .none (fun j => q (sameFin k.symm j))
  | zero => rw [k.zero]; exact .zero
  | one _ ih =>
    obtain ⟨_,rfl,i⟩ := k.one
    exact .one (ih i)
  | two e _ ih =>
    obtain ⟨_,_,f,_,i⟩ := k.two e
    exact .two f (ih i)

theorem countUnary (t) : ∃ n, Unaries t n := by
  obtain ⟨_,r,q⟩ := forest t
  suffices ∀ {u}, Form u → ∃ n, Unaries u n by
    obtain ⟨_,p⟩ := this q
    exact ⟨_,p.change (sensible_same r.join.symm.sensible)⟩
  intro u h
  induction h with
  | dead d => exact ⟨_,.none (deadNever d)⟩
  | zero => exact ⟨_,.zero⟩
  | one _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.one p⟩
  | two _ _ _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.two (.two _ _) p⟩
  | pair a b => exact ⟨_,.none ((Chain_inner a).product (Chain_inner b))⟩
  | extra => exact ⟨_,.none (zNever _ _ _)⟩

theorem Unaries.down {t b n} (p : Unaries t n) (q : RayPath t (s ⬝ b)) :
    ∃ k, Unaries b k ∧ n = k+1 := by
  induction p with
  | none h => exact (h (finishPath q (.one _))).elim
  | zero => cases q with | cons e => cases e
  | one a =>
    cases q with
    | refl => exact ⟨_,a,rfl⟩
    | cons e => cases e.one_inv
  | two e _ ih =>
    cases q with
    | refl => cases e.one_inv
    | cons j h => cases e.unique j; exact ih h

theorem noUnaryReturn {t b} (q : RayPath t (s ⬝ b)) (h : Same t b) : False := by
  obtain ⟨n,k⟩ := countUnary t
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,r,e⟩ := k.down q
    exact ih m (by omega) (r.change h.symm)

theorem commonPath {t u x} (p : RayPath t x) (h : Same t u) :
    ∃ y, RayPath u y ∧ Same x y := by
  induction p generalizing u with
  | refl => exact ⟨_,.refl _,h⟩
  | cons e _ ih =>
    obtain ⟨_,_,i,_,b⟩ := h.two e
    obtain ⟨_,q,r⟩ := ih b
    exact ⟨_,.cons i q,r⟩

theorem raysCompare {t u v} (h : RayPath t u) (k : RayPath t v) :
    RayPath u v ∨ RayPath v u := by
  induction h with
  | refl => exact .inl k
  | cons e _ ih =>
    cases k with
    | refl => exact .inr (.cons e ‹_›)
    | cons j r => cases e.unique j; exact ih r

theorem unarySame {t u a b} (h : RayPath t (s ⬝ a)) (k : RayPath u (s ⬝ b))
    (p : Same t u) : Same a b := by
  obtain ⟨_,r,i⟩ := commonPath h p
  obtain ⟨_,rfl,d⟩ := i.one
  rcases raysCompare r k with q|q
  · cases q with
    | refl => exact d
    | cons e => cases e.one_inv
  cases q with
  | refl => exact d
  | cons e => cases e.one_inv

theorem Pass.same {f g} (h : Pass f) (p : Same f g) : Pass g := by
  induction h generalizing g with
  | one => obtain ⟨_,rfl,_⟩ := p.one; exact .one _
  | next e _ ih =>
    obtain ⟨_,_,j,a,b⟩ := p.two e
    cases a.zero
    exact .next j (ih b)

def Mark (f : Term) := ∃ x y, Eval f (s ⬝ x ⬝ y) ∧ Pass x ∧ Pass y

theorem Mark.inner {f} (h : Mark f) : Inner f := by
  obtain ⟨_,_,e,x,y⟩ := h
  exact .pair e x y

theorem Mark.same {f g} (h : Mark f) (p : Same f g) : Mark g := by
  obtain ⟨_,_,e,x,y⟩ := h
  obtain ⟨_,_,j,a,b⟩ := p.two e
  exact ⟨_,_,j,x.same a,y.same b⟩

theorem Pass.down {f g} (h : Pass f) (k : RayPath f g) : Pass g := by
  induction k with
  | refl => exact h
  | cons e _ ih =>
    cases h with
    | one => cases e.one_inv
    | next j p => cases j.unique e; exact ih p

theorem Mark.unique {f g} (h : Mark f) (k : Mark g) (p : RayPath f g) : f = g := by
  obtain ⟨_,_,e,_,w⟩ := h
  cases p with
  | refl => rfl
  | cons j p => cases j.unique e; exact (k.inner.out (w.down p)).elim

theorem Mark.align {f g z w} (h : Mark f) (k : Mark g)
    (a : RayPath z f) (b : RayPath w g) (d : Same z w) : Same f g := by
  obtain ⟨_,q,p⟩ := commonPath a d
  have n := h.same p
  rcases raysCompare q b with r|r
  · rwa [← n.unique k r]
  rwa [k.unique n r]

theorem clockFin {t} (h : Finishes t) : (clock t).infinite = false := by
  induction h with
  | zero => rw [(clock_stop (by intro a b e; cases e)).1]
  | one => rw [(clock_stop (by intro a b e; cases e.one_inv)).1]
  | more e _ ih => rw [(clock_step e).1]; exact ih

theorem Mark.finite {f} (h : Mark f) : (clock f).infinite = false := by
  obtain ⟨_,_,e,_,q⟩ := h
  exact clockFin (.more e q.finish)

end Starling.Row
