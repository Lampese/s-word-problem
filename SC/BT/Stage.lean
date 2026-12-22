import SC.BT.Pass

/-!
Between two successive diagonal pairs all large normal left children
are the same chain. A final J multiplier already displays the chain
for the next stage, so the boundary is placed just before it.
-/
namespace Starling.BT

def showsNext : Term → Bool
  | s ⬝ a ⬝ b => if Tower b then a == Iₛ else showsNext b
  | _ => false

def boundary (p z : Term) :=
  if showsNext p then Jₛ ⬝ tip p ⬝ z else z ⬝ (tip p ⬝ z)

abbrev anchor (p) := boundary p p
abbrev grow (p) := tip p ⬝ p

theorem boundary_more {p} (k : Chain p) (a z) :
    boundary (s ⬝ a ⬝ p) z = boundary p z := by
  simp [boundary,showsNext,show ¬Tower p from k.wide,tip_more k]

theorem boundary_base {b} (k : Tall b) (a z) :
    boundary (s ⬝ a ⬝ b) z = if a = Iₛ then Jₛ ⬝ b ⬝ z else z ⬝ (b ⬝ z) := by
  simp [boundary,showsNext,k.1,tip_base k.1]

theorem between {p z} (a : Chain p) (b : Chain z) :
    To (Allows z) (boundary p z) (p ⬝ z) := by
  have w := b.wide
  induction a with
  | @base x y t u =>
    rw [boundary_base u]
    obtain ⟨t,n⟩ := t
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base => rw [ite_eq_left (show s ⬝ s = Iₛ from rfl)]; exact .stop rfl
      | succ t =>
        rw [ite_eq_right (by simp [Iₛ])]
        cases t with
        | base => exact .two (h3 _ _) (.inl (quietDull (dull2 w _))) (.stop rfl) ((quietThree b u).allow _)
        | succ t =>
          cases t with
          | base => exact .two (h4 _ _) (.inl (quietDull (dull3 w _))) ((quietThree b u).allow _) (.fin (fin_dead (dead4 w _)))
          | succ t => exact .fin (finHigh t w)
  | @more x y t u ih =>
    rw [boundary_more u]
    have d := productDull u.wide w
    have r := ((quietFlow b (w.up y) d).allow z).thenTo ih
    cases t with
    | base => exact .two (h1 _ _) (.inr rfl) (.fin (fin_normal b.normal)) ih
    | succ t =>
      cases t with
      | base => exact .two (h2 _ _) (.inl (quietDull d)) ih r
      | succ t =>
        cases t with
        | base => exact .two (h3 _ _) (.inl (quietDull (dull2 w _))) r (.fin (fin_dead (d ((w.up _).up z))))
        | succ t =>
          cases t with
          | base => exact .fin (FinBT.eval (h4 _ _) (fin_dead (d ((w.up _).up z))) (fin_dead (dead4 w _)))
          | succ t => exact .fin (finHigh t w)

theorem cross {p z} (a : Chain p) (b : Chain z) :
    To (fun _ => True) (z ⬝ (tip p ⬝ z)) (p ⬝ z) := by
  apply (between a b).erase.thenTo
  unfold boundary
  split
  · exact .two (h2 _ _) trivial (.fin (fin_normal (a.tall.chain b).normal)) (.stop rfl)
  · exact .stop rfl

def Displays (z t : Term) := ∃ y, Eval t (s ⬝ z ⬝ y)

theorem firstDisplay {p z} (a : Chain p) (b : Chain z)
    (k : strict p = true) (h : showsNext p = false) :
    ∃ t, To Quiet t (p ⬝ z) ∧ Displays z t := by
  induction a with
  | @base x y u v =>
    obtain ⟨u,n⟩ := u
    cases u with
    | base => contradiction
    | succ u =>
      cases u with
      | base => simp [showsNext,v.1,Iₛ] at h
      | succ u => contradiction
  | @more x y u v ih =>
    cases u with
    | base => exact ⟨_,.stop rfl,_,h1 _ _⟩
    | succ u =>
      cases u with
      | base =>
        have w : ¬Tower y := v.wide
        simp [strict,w] at k
        simp [showsNext,w] at h
        obtain ⟨_,m,l⟩ := ih k h
        have d := productDull v.wide b.wide
        exact ⟨_,.two (h2 _ _) (quietDull d) m ((quietFlow b (b.wide.up _) d).thenTo m),l⟩
      | succ => contradiction

structure Stage (p : Term) : Prop where
  chain : Chain p
  short : Short (tip p)
  seen : strict p = true

namespace Stage
variable {p : Term}

theorem grown (a : Stage p) : Chain (grow p) := a.chain.tall.chain a.chain

theorem next (a : Stage p) : Stage (grow p) := by
  refine ⟨a.grown,?_,strictAdd a.chain a.short a.seen⟩
  rw [tip_add a.chain.tall a.chain]; exact a.short

theorem wall (a : Stage p) : anchor (grow p) = boundary p (grow p) := by
  unfold anchor grow
  generalize eq : tip p = x
  have t := a.chain.tall
  rw [eq] at t
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ => exact boundary_more a.chain _ _

theorem advance (a : Stage p) : anchor p ≠ anchor (grow p) := by
  rw [a.wall]
  unfold anchor boundary grow
  have := size_pos (tip p)
  split <;> intro k <;> have j := congrArg size k <;> simp only [size] at j <;> omega

theorem segment (a : Stage p) : To (Allows (grow p)) (anchor (grow p)) (anchor p) := by
  rw [a.wall]
  have h := between a.chain a.grown
  unfold anchor
  conv => rhs; unfold boundary
  split
  · exact .two (h2 _ _) (.inr rfl) (.fin (fin_normal a.grown.normal)) h
  · exact h

theorem start (a : Stage p) : ∃ t, To Quiet t (anchor p) ∧ Displays (grow p) t := by
  unfold anchor boundary
  split
  · exact ⟨_,.stop rfl,_,h2 _ _⟩
  · exact firstDisplay a.chain a.grown a.seen (by simpa using ‹¬ showsNext p = true›)

end Stage
end Starling.BT
