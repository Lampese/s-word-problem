import SC.Tower

/-!
Right rays. A step takes the second argument of the computed head S x y.
The Zachos family is closed under the step. The goal is to show that *all*
infinite rays enter this family after finitely many steps.
-/
namespace Starling

def G : Nat → Term
  | 0 => Jₛ ⬝ Iₛ
  | n+1 => Iₛ ⬝ G n

abbrev Z (m n : Nat) := G m ⬝ G n

theorem G_wide (i) : Wide (G i) := by
  cases i <;> exact no_tower_two

theorem G_not_last_s (i) (p) : G i ≠ p ⬝ s := by
  cases i with
  | zero => simp [G,Iₛ]
  | succ i =>
    rintro h
    exact (G_wide i).ne (Term.app.inj h).2

theorem G_zero_inv {f} (e : Eval f (s ⬝ Iₛ ⬝ Iₛ)) : f = G 0 := by
  cases e with
  | two => rfl
  | push p q =>
    rcases q.has_last _ _ rfl _ _ rfl with ⟨eq,h⟩ | ⟨_,h,_⟩
    · cases eq; cases h
    · cases h

theorem G_succ_inv {f i} (e : Eval f (s ⬝ s ⬝ G i)) : f = G (i+1) := by
  cases e with
  | two => rfl
  | push p q =>
    rcases q.has_last _ _ rfl _ _ rfl with ⟨eq,h⟩ | ⟨_,h,_⟩
    · cases eq
      exact (G_not_last_s i _ h).elim
    · exact (G_not_last_s i _ h).elim

theorem z_zero (n) : Eval (Z 0 n) (s ⬝ G (n+1) ⬝ Z n (n+1)) :=
  .push (.two _ _) (.push (.two _ _) (.two _ _))

theorem z_succ (m n) : Eval (Z (m+1) n) (s ⬝ G n ⬝ Z m n) :=
  .push (.two _ _) (.two _ _)

inductive Settles : Term → Prop where
  | stop {t} : (∀ x y, ¬ Eval t (s ⬝ x ⬝ y)) → Settles t
  | seed (m n) : Settles (Z m n)
  | more {t x y} : Eval t (s ⬝ x ⬝ y) → Settles y → Settles t

namespace Ray

/-- A hypothetical infinite right ray that never hits a Zachos pair. -/
def Bad (t) := ¬ Settles t

theorem Bad.next {t} (h : Bad t) : ∃ x y, Eval t (s ⬝ x ⬝ y) ∧ Bad y := by
  by_cases k : ∃ x y, Eval t (s ⬝ x ⬝ y)
  · obtain ⟨x,y,e⟩ := k
    exact ⟨_,_,e,fun f => h (.more e f)⟩
  · exact (h (.stop fun _ _ e => k ⟨_,_,e⟩)).elim

theorem Bad.tail {t x y} (h : Bad t) (e : Eval t (s ⬝ x ⬝ y)) : Bad y :=
  fun f => h (.more e f)

theorem Bad.of_tail {t x y} (h : Bad y) (e : Eval t (s ⬝ x ⬝ y)) : Bad t := by
  rintro (k | ⟨m,n⟩ | ⟨q,r⟩)
  · exact k _ _ e
  · cases m with
    | zero => cases e.unique (z_zero n); exact h (.seed _ _)
    | succ m => cases e.unique (z_succ m n); exact h (.seed _ _)
  · cases e.unique q; exact h r

theorem Bad.wide {t} (h : Bad t) : Wide t := by
  obtain ⟨_,_,e,_⟩ := h.next
  exact fun k => k.no_eval2 e

theorem Bad.fork {f x y z} (h : Bad (f ⬝ z)) (e : Eval f (s ⬝ x ⬝ y)) :
    Bad (x ⬝ z ⬝ (y ⬝ z)) := by
  obtain ⟨_,_,p,r⟩ := h.next
  cases p with
  | two => cases e.one_inv
  | push p q => cases e.unique p; exact r.of_tail q

theorem Bad.drop {x y} (h : Bad (s ⬝ x ⬝ y)) : Bad y := h.tail (.two _ _)

theorem Bad.peel {f b z} (h : Bad (f ⬝ z)) (e : Eval f (s ⬝ s ⬝ b)) :
    Bad (b ⬝ z) := (h.fork e).drop

theorem Bad.turn {f b z} (h : Bad (f ⬝ z)) (e : Eval f (s ⬝ Iₛ ⬝ b)) :
    Bad (z ⬝ (b ⬝ z)) := (h.fork e).peel (.two _ _)

theorem Bad.noS {z} (h : Bad (s ⬝ z)) : False := by
  obtain ⟨_,_,p,_⟩ := h.next
  cases p.one_inv

theorem Bad.three {a b c} (h : Bad (a ⬝ b ⬝ c))
    (ha : Wide a) (hb : Wide b) (hc : Wide c) : False := by
  obtain ⟨_,_,p,_⟩ := h.next
  exact p.no_three ha hb hc

theorem Bad.top {g z} (h : Bad (g ⬝ z)) :
    (∃ x, g = s ⬝ x ∧ Bad z) ∨ ∃ a b, Eval g (s ⬝ a ⬝ b) := by
  obtain ⟨_,_,p,r⟩ := h.next
  cases p with
  | two => exact .inl ⟨_,rfl,r⟩
  | push e => exact .inr ⟨_,_,e⟩

/-- Beyond the third consecutive Fibonacci product, an attempted continuation
contains a product of three wide terms. -/
theorem Bad.tripleTower {a u v} (h : Bad (s ⬝ a ⬝ u ⬝ v))
    (hu : Wide u) (hv : Wide v)
    (du : ∀ w, Wide w → Bad (u ⬝ w) → False)
    (dv : ∀ w, Wide w → Bad (v ⬝ w) → False) : False := by
  induction a generalizing u v with
  | s => exact du _ hv (h.fork (.two _ _)).drop
  | app f r _ ih =>
    have k := h.fork (.two _ _)
    by_cases hf : f = s
    · subst f
      exact ih k hv (hv.up _) dv (fun _ hw p => p.three hu hv hw)
    · exact k.three (wide_of_ne hf _) hv (hv.up _)

theorem Bad.high {a b z} (h : Bad (s ⬝ (s ⬝ (s ⬝ a)) ⬝ b ⬝ z))
    (hb : Wide b) (hz : Wide z) : False := by
  have k := (h.fork (.two _ _)).fork (.two _ _)
  have he := hz.up b
  have hf := he.up z
  have dh := fun w hw (p : Bad (b ⬝ z ⬝ w)) => p.three hb hz hw
  have dk := fun w hw (p : Bad (z ⬝ (b ⬝ z) ⬝ w)) => p.three hz he hw
  exact k.tripleTower he hf dh dk

theorem Bad.four {a b z} (h : Bad (s ⬝ (s ⬝ (s ⬝ (s ⬝ a))) ⬝ b ⬝ z))
    (hz : Wide z) : False :=
  (h.fork (.two _ _)).high hz (hz.up _)

end Ray
end Starling
