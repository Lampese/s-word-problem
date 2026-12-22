import SC.ForestTower

/-!
Two instances of one expression, with arbitrary terms without a head form
in corresponding holes. Head evaluation and reductions outside the holes
can be followed in the other instance.
-/
namespace Starling

inductive Twin : Term → Term → Prop where
  | dead {p q} : (¬ HasHead p) → (¬ HasHead q) → Twin p q
  | leaf : Twin s s
  | app {a b c d} : Twin a b → Twin c d → Twin (a ⬝ c) (b ⬝ d)

theorem nohead_wide {p} (h : ¬ HasHead p) : Wide p := by
  intro t
  cases t with
  | base => exact h ⟨_,.zero⟩
  | succ => exact h ⟨_,.one _⟩

theorem Eval.burst {f x y} (e : Eval f (s ⬝ x ⬝ y)) (z) :
    Red (f ⬝ z) (x ⬝ z ⬝ (y ⬝ z)) :=
  (e.red.left _).trans (.single (.root _ _ _))

theorem Join.after {a b u v} (h : Join a b) (p : Red a u) (q : Red b v) : Join u v :=
  p.join.symm.trans (h.trans q.join)

namespace Twin

theorem refl (a) : Twin a a := by
  induction a with
  | s => exact .leaf
  | app _ _ h k => exact .app h k

theorem symm {a b} (r : Twin a b) : Twin b a := by
  induction r with
  | dead h k => exact .dead k h
  | leaf => exact .leaf
  | app _ _ h k => exact .app h k

theorem s_eq {b} (r : Twin s b) : b = s := by
  cases r with
  | dead h => exact (h ⟨_,.zero⟩).elim
  | leaf => rfl

theorem one {x b} (r : Twin (s ⬝ x) b) : ∃ y, b = s ⬝ y ∧ Twin x y := by
  cases r with
  | dead h => exact (h ⟨_,.one _⟩).elim
  | app h k => rw [h.s_eq]; exact ⟨_,rfl,k⟩

theorem two {x y b} (r : Twin (s ⬝ x ⬝ y) b) :
    ∃ v w, b = s ⬝ v ⬝ w ∧ Twin x v ∧ Twin y w := by
  cases r with
  | dead h => exact (h ⟨_,.two _ _⟩).elim
  | app h k =>
    obtain ⟨_,rfl,l⟩ := h.one
    exact ⟨_,_,rfl,l,k⟩

theorem tower {x y} (r : Twin x y) (t : Tower x) : y = x := by
  induction t generalizing y with
  | base => exact r.s_eq
  | succ _ ih => obtain ⟨_,rfl,h⟩ := r.one; rw [ih h]

theorem wide {x y} (r : Twin x y) (t : Wide x) : Wide y :=
  fun k => t ((r.symm.tower k).symm ▸ k)

theorem eval {a b c} (r : Twin a b) (e : Eval a c) :
    ∃ d, Eval b d ∧ Twin c d := by
  induction e generalizing b with
  | zero => rw [r.s_eq]; exact ⟨_,.zero,.leaf⟩
  | one => obtain ⟨_,rfl,_⟩ := r.one; exact ⟨_,.one _,r⟩
  | two => obtain ⟨_,_,rfl,_⟩ := r.two; exact ⟨_,.two _ _,r⟩
  | push h k ih ik =>
    cases r with
    | dead n => exact (n ⟨_,.push h k⟩).elim
    | app f z =>
      obtain ⟨_,p,q⟩ := ih f
      obtain ⟨_,_,rfl,x,y⟩ := q.two
      obtain ⟨_,j,l⟩ := ik ((x.app z).app (y.app z))
      exact ⟨_,.push p j,l⟩

theorem head {a b x y} (r : Twin a b) (e : Eval a (s ⬝ x ⬝ y)) :
    ∃ u v, Eval b (s ⬝ u ⬝ v) ∧ Twin x u ∧ Twin y v := by
  obtain ⟨_,p,q⟩ := r.eval e
  obtain ⟨_,_,rfl,h⟩ := q.two
  exact ⟨_,_,p,h⟩

theorem none {a b} (r : Twin a b) (n : ¬ HasHead a) : ¬ HasHead b := by
  rintro ⟨_,p⟩
  obtain ⟨_,e,_⟩ := r.symm.eval p
  exact n ⟨_,e⟩

theorem step {a b t} (r : Twin a b) (e : Step a t) :
    ∃ u, Red b u ∧ Twin t u := by
  induction e generalizing b with
  | root =>
    cases r with
    | dead h k => exact ⟨_,.refl _,.dead (fun p => h (p.back (.single (.root _ _ _)))) k⟩
    | app f z =>
      obtain ⟨_,_,rfl,x,y⟩ := f.two
      exact ⟨_,.single (.root _ _ _),(x.app z).app (y.app z)⟩
  | left _ h ih =>
    cases r with
    | dead n k => exact ⟨_,.refl _,.dead (fun p => n (p.back (.single (.left _ h)))) k⟩
    | app f z =>
      obtain ⟨_,p,q⟩ := ih f
      exact ⟨_,p.left _,q.app z⟩
  | right _ h ih =>
    cases r with
    | dead n k => exact ⟨_,.refl _,.dead (fun p => n (p.back (.single (.right _ h)))) k⟩
    | app f z =>
      obtain ⟨_,p,q⟩ := ih z
      exact ⟨_,.right _ p,f.app q⟩

theorem red {a b t} (r : Twin a b) (e : Red a t) :
    ∃ u, Red b u ∧ Twin t u := by
  induction e generalizing b with
  | refl => exact ⟨_,.refl _,r⟩
  | cons h _ ih =>
    obtain ⟨_,p,q⟩ := r.step h
    obtain ⟨_,j,k⟩ := ih q
    exact ⟨_,p.trans j,k⟩

end Twin
end Starling
