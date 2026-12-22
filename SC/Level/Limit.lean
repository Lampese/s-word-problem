import SC.Level.Decide

/-!
The comparison at the limit is a fixed point. At each finite depth the
test is exactly the negative part of the verified layer algorithm.
-/
namespace Starling.Level
open Row BT Trail

variable {a b : Term}

theorem next_limit (a b) : Next Limit a b ↔ Limit a b := by
  refine ⟨Next.down,fun p => ?_⟩
  have t (n) : Check (At n) (Row.compare a b) := (next_iff _ _).mp (p (n+1))
  rw [next_iff]
  generalize Row.compare a b = c at t ⊢
  cases c with
  | different => exact (t 0 : False).elim
  | tests => exact fun j h n => t n j h

theorem limit_row (a b) : Limit a b ↔ Check Limit (Row.compare a b) :=
  (next_limit ..).symm.trans (next_iff ..)

theorem greatest {R : Rel} (h : ∀ {x y}, R x y → Same x y)
    (k : ∀ {x y}, R x y → Next R x y) (t : R a b) : Limit a b := by
  intro n
  induction n generalizing a b with
  | zero => exact h t
  | succ n ih => exact (k t).map ih

def Passed {p n} : Group p n → Prop
  | .no _ => False
  | _ => True

theorem passed_add {p n x y} (a : Row.Check x y n) (t : Group p n) :
    Passed (Group.add a t) ↔ a.tag ≠ some false ∧ Passed t := by
  cases a <;> cases t <;> simp [Passed,Group.add,Row.Check.tag]

theorem group_pass {n} (p : Tests) (k : Alike p)
    (h : ∀ a b, Same a b → ((layers n a b).tag ≠ some false ↔ At n a b)) :
    Passed (group (layers n) p) ↔ All (At n) p := by
  induction p with
  | nil => simp [group,Passed,All]
  | cons j l ih =>
    obtain ⟨x,y⟩ := j
    rw [group,passed_add,h _ _ (k _ List.mem_cons_self),
      ih (fun e m => k e (List.mem_cons_of_mem _ m))]
    simp [All]

theorem survives (n a b) :
    (layers (n+1) a b).tag ≠ some false ↔ At (n+1) a b := by
  have h : ∀ u v, Same u v → ((layers n u v).tag ≠ some false ↔ At n u v) := by
    intro u v k
    cases n with
    | zero =>
      have t : At 0 u v := k
      refine iff_of_true ?_ t
      rw [layers]
      split
      · simp [Row.Check.tag]
      rename_i e
      cases u with
      | s => exact (e k.zero.symm).elim
      | app => cases v with
        | s => exact (e k.symm.zero).elim
        | app => simp [Row.Check.tag]
    | succ m => exact survives m u v
  rw [layers]
  split
  · subst_vars
    exact iff_of_true (by simp [Row.Check.tag]) (Frame.refl _)
  rw [At,next_iff]
  cases Row.compare a b with
  | different => simp [Row.Check.tag,Check]
  | tests l i =>
    have u := group_pass l i h
    dsimp only [Check]
    generalize group (layers n) l = d at u ⊢
    cases d <;> simpa [Row.Check.tag,Check,Passed] using u
termination_by n

theorem rejects (a b) : ¬Limit a b ↔ ∃ n, (layers (n+1) a b).tag = some false := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro h
    exact p (fun n => down ((survives n a b).mp (fun k => h ⟨_,k⟩)))
  rintro ⟨n,k⟩ h
  exact (survives n a b).mpr (h _) k

def Unresolved (a b) := ∀ n, (layers (n+1) a b).tag = none

theorem unresolved (a b) : Unresolved a b ↔ Limit a b ∧ ¬ Join a b := by
  constructor
  · intro p
    constructor
    · exact fun n => down ((survives n a b).mp (by rw [p]; simp))
    intro j
    obtain ⟨t,m⟩ := j.least
    have d := p (leftDepth t)
    generalize layers (leftDepth t + 1) a b = c at d
    cases c with
    | no => contradiction
    | yes => contradiction
    | more k => have := k _ m; omega
  rintro ⟨p,h⟩ n
  have k := (survives n a b).mpr (p _)
  generalize layers (n+1) a b = c at k ⊢
  cases c with
  | no => exact (k rfl).elim
  | yes _ r => exact (h ⟨_,r.1⟩).elim
  | more => rfl

end Starling.Level
