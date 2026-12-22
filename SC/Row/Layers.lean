import SC.Row.Decision

/-!
Bound only the number of moves to a left child. There is no bound
on right moves, the number of leaves, or the sizes of the arguments.
-/
namespace Starling.Row
open BT Trail

def leftDepth : Term → Nat
  | s => 0
  | f ⬝ z => max (leftDepth f + 1) (leftDepth z)

inductive Check (a b : Term) (n : Nat) where
  | no : ¬ Join a b → Check a b n
  | yes (t : Term) : Least a b t → Check a b n
  | more : (∀ t, Least a b t → n < leftDepth t) → Check a b n

def Check.tag {a b n} : Check a b n → Option Bool
  | .no _ => some false
  | .yes _ _ => some true
  | .more _ => none

inductive Group (p : Tests) (n : Nat) where
  | no (h : ¬ Cleared p)
  | yes (xs : List Term) (h : ∀ v, Sequence v p (wrap xs v))
  | more (h : ∀ {v t}, Sequence v p t → n+1 < leftDepth t)

theorem leftBound {v p t} (k : Sequence v p t) : leftDepth v ≤ leftDepth t := by
  induction k with
  | stop => exact Nat.le_refl _
  | next _ _ ih => rw [leftDepth] at ih; omega

def Group.add {n x y p} : Check x y n → Group p n → Group ((x,y)::p) n
  | .no h,_ => .no (fun c => h (c (x,y) List.mem_cons_self))
  | _,.no h => .no (fun c => h fun t i => c t (List.mem_cons_of_mem _ i))
  | .yes x i,.yes xs j => .yes (x::xs) (fun _ => .next i (j _))
  | .more h,_ => .more (by
      intro v t s
      cases s with
      | next x k =>
        have := h _ x
        have := leftBound k
        rw [leftDepth] at this; omega)
  | _,.more h => .more (by
      intro v t s
      cases s with
      | next _ k => exact h k)

def group {n} (f : ∀ x y, Check x y n) : ∀ p, Group p n
  | [] => .yes [] (fun _ => .stop _)
  | (x,y)::p => Group.add (f x y) (group f p)

def layers (n : Nat) (a b : Term) : Check a b n :=
  if e : a = b then .yes a (by
    subst b; exact ⟨⟨.refl _,.refl _⟩,fun _ h => h.1⟩)
  else
    match n with
    | 0 =>
      match a,b with
      | s,_ => .no (fun j => e j.left_s.symm)
      | _,s => .no (fun j => e j.symm.left_s)
      | _ ⬝ _, _ ⬝ _ => .more (by
          intro t j
          cases t with
          | s => cases j.1.1.join.symm.left_s
          | app => rw [leftDepth]; omega)
    | n+1 =>
      match compare a b with
      | .different h => .no h
      | .tests l _ ok spec =>
        match group (layers n) l with
        | .no h => .no (fun j => h (ok.mp j))
        | .yes xs p => .yes (wrap xs s) (spec.mpr (p s))
        | .more h => .more (fun _ j => h (spec.mp j))

def limited (a b : Term) (n : Nat) := ∃ t, Least a b t ∧ leftDepth t ≤ n

def limitedDecision (a b n) : Decidable (limited a b n) :=
  match layers n a b with
  | .no p => isFalse (fun ⟨_,l,_⟩ => p ⟨_,l.1⟩)
  | .more p => isFalse (fun ⟨_,l,k⟩ => Nat.not_lt_of_le k (p _ l))
  | .yes t p =>
    if h : leftDepth t ≤ n then isTrue ⟨_,p,h⟩ else isFalse (by
      rintro ⟨_,l,k⟩; cases p.unique l; exact h k)

theorem layers_iff (a b) : Join a b ↔ ∃ n, (layers n a b).tag = some true := by
  constructor
  · intro j
    obtain ⟨t,l⟩ := j.least
    refine ⟨leftDepth t,?_⟩
    cases layers (leftDepth t) a b with
    | no p => exact (p j).elim
    | yes => rfl
    | more p => exact (Nat.lt_irrefl _ (p t l)).elim
  rintro ⟨n,k⟩
  cases h : layers n a b with
  | no | more => simp [h,Check.tag] at k
  | yes _ p => exact ⟨_,p.1⟩

end Starling.Row
