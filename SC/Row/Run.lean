import SC.Row.Residue
import SC.Bottom

/-!
The greedy comparison relation. Either side may go first in a tie.
An arbitrary extra expansion, even far from the next coefficient,
cannot make an infinite comparison finite.
-/
namespace Starling.Row
open BT Ray

abbrev Pair := Trail × Trail

inductive Run : Pair → Pair → Prop where
  | take {f g z w l r} : Same f g → Same z w → Run (l,r) ((f,z)::l,(g,w)::r)
  | left {f g z w x y l r} : Prior f g → Eval f (s ⬝ x ⬝ y) →
      Run ((y,z)::(x ⬝ z,y ⬝ z)::l,(g,w)::r) ((f,z)::l,(g,w)::r)
  | right {f g z w x y l r} : Prior g f → Eval g (s ⬝ x ⬝ y) →
      Run ((f,z)::l,(y,w)::(x ⬝ w,y ⬝ w)::r) ((f,z)::l,(g,w)::r)

abbrev Halts (l r : Trail) := Acc Run (l,r)
def Diverges (l r : Trail) := ¬Halts l r

theorem Run.flip {u v} (h : Run u v) : Run u.swap v.swap := by
  cases h with
  | take p q => exact .take p.symm q.symm
  | left p e => exact .right p e
  | right p e => exact .left p e

theorem swapAcc {p} (h : Acc Run p) : Acc Run p.swap := by
  induction h with
  | intro p _ ih =>
    constructor
    intro q r
    have := ih _ r.flip
    simpa using this

theorem Diverges.flip {l r} (h : Diverges l r) : Diverges r l := fun q => h (swapAcc q)

theorem Diverges.next {l r} (p : Diverges l r) :
    ∃ a b, Run (a,b) (l,r) ∧ Diverges a b := by
  apply Classical.byContradiction
  intro k
  apply p
  constructor
  rintro ⟨a,b⟩ h
  exact Classical.byContradiction fun m => k ⟨a,b,h,m⟩

theorem Diverges.matching {f g z w l r} (p : Diverges ((f,z)::l) ((g,w)::r))
    (h : Same f g) : Same z w ∧ Diverges l r := by
  obtain ⟨_,_,u,q⟩ := p.next
  cases u with
  | take _ m => exact ⟨m,q⟩
  | left k => exact (k.2.2 h).elim
  | right k => exact (k.2.2 h.symm).elim

inductive Split : Trail → Trail → Prop where
  | atHead {l f z a b} : Eval f (s ⬝ a ⬝ b) →
      Split ((f,z)::l) ((b,z)::(a ⬝ z,b ⬝ z)::l)
  | later {l l' x} : Split l l' → Split (x::l) (x::l')

theorem Split.prepend {l l'} (h : Split l l') (u : Trail) : Split (u ++ l) (u ++ l') := by
  induction u with
  | nil => exact h
  | cons _ _ ih => exact .later ih

theorem priorDesc {f g x y} (p : Prior g f) (e : Eval f (s ⬝ x ⬝ y)) : Prior g y := by
  have a := (clock_step e).1
  obtain ⟨k,v,_⟩ := p
  rw [a] at k v
  simp only [Clock.up] at k v
  refine ⟨k,by omega,?_⟩
  intro h
  rw [clock_same h] at v
  omega

theorem priorSame {f g x y} (h : Same f g) (e : Eval f (s ⬝ x ⬝ y)) : Prior g y := by
  have a := (clock_step e).1
  rw [clock_same h] at a
  refine ⟨by rw [a]; rfl,by rw [a]; simp only [Clock.up]; omega,?_⟩
  intro k
  rw [clock_same k] at a
  have b := congrArg Clock.time a
  simp only [Clock.up] at b; omega

theorem unsplit {p : Pair} (k : Acc Run p) :
    ∀ {l}, Split l p.1 → Halts l p.2 := by
  induction k with
  | intro p d ih =>
    obtain ⟨u,v⟩ := p
    intro l q
    change Split l u at q
    change Halts l v
    cases q with
    | @later l l' x h =>
      obtain ⟨f,z⟩ := x
      constructor
      intro c a
      cases a with
      | take p m => exact ih _ (.take p m) h
      | left p e => exact ih _ (.left p e) (.later (.later h))
      | right p e => exact ih _ (.right p e) (.later h)
    | @atHead l f z x y e =>
      constructor
      intro c a
      cases a with
      | take h k =>
        obtain ⟨_,_,t,i,j⟩ := h.two e
        have q := d _ (.right (priorSame h e) t)
        exact (q.inv (.take j k)).inv (.take (i.mul k) (j.mul k))
      | left p r =>
        cases r.unique e
        exact Acc.intro _ d
      | right p r => exact ih _ (.right (priorDesc p e) r) (.atHead e)

theorem Diverges.split {l r t} (p : Diverges l r) (s : Split l t) : Diverges t r :=
  fun k => p (unsplit k s)

theorem Diverges.base {f g z w l r} (p : Diverges ((f,z)::l) ((g,w)::r)) : Same z w := by
  suffices ∀ (t : Term × Term) (i j : Trail),
      Diverges ((t.1,z)::i) ((t.2,w)::j) → Same z w from this (f,g) l r p
  intro t
  induction t using lower_wf.induction with
  | h t ih =>
    obtain ⟨_,_⟩ := t
    intro i j k
    obtain ⟨_,_,a,b⟩ := k.next
    cases a with
    | take _ m => exact m
    | left u e => exact ih _ (.left u e) _ _ b
    | right u e => exact ih _ (.right u e) _ _ b

theorem Diverges.clocks {f g z w l r} (p : Diverges ((f,z)::l) ((g,w)::r)) :
    (clock f).infinite = (clock g).infinite := by
  obtain ⟨_,_,a,_⟩ := p.next
  cases a with
  | take h => rw [clock_same h]
  | left k => exact k.1
  | right k => exact k.1.symm

theorem Diverges.terminal {f g z w l r} (p : Diverges ((f,z)::l) ((g,w)::r))
    (h : Stable f) (k : Stable g) : Same f g ∧ Diverges l r := by
  obtain ⟨_,_,a,b⟩ := p.next
  cases a with
  | take t => exact ⟨t,b⟩
  | left _ e => exact (h _ _ e).elim
  | right _ e => exact (k _ _ e).elim

inductive Expand : Trail → Trail → Prop where
  | refl (l) : Expand l l
  | trans {l r u} : Expand l r → Expand r u → Expand l u
  | pair {f x y z} : Eval f (s ⬝ x ⬝ y) → Expand [(f,z)] [(y,z),(x ⬝ z,y ⬝ z)]
  | append {l r u v} : Expand l r → Expand u v → Expand (l ++ u) (r ++ v)

theorem Expand.keep {l r t} (h : Expand l r) :
    ∀ {u v}, Diverges (u ++ (l ++ v)) t → Diverges (u ++ (r ++ v)) t := by
  induction h with
  | refl => exact fun p => p
  | trans _ _ i j => exact fun p => j (i p)
  | pair e =>
    intro u v k
    exact k.split ((Split.atHead e).prepend u)
  | @append l r x y _ _ i j =>
    intro u v k
    rw [List.append_assoc] at k ⊢
    have q := i k
    rw [←List.append_assoc] at q ⊢
    exact j q

theorem Diverges.expand {l r t} (h : Diverges l r) (k : Expand l t) : Diverges t r := by
  simpa using k.keep (u := []) (v := []) (by simpa using h)

end Starling.Row
