import SC.Bohm

/-! How a chain propagates finiteness of a dull argument. -/
namespace Starling.BT

abbrev q1 (b z) := b ⬝ z
abbrev q2 (b z) := z ⬝ (b ⬝ z)
abbrev q3 (b z) := b ⬝ z ⬝ q2 b z
abbrev q4 (b z) := q2 b z ⬝ q3 b z
abbrev q5 (b z) := q3 b z ⬝ q4 b z

theorem h1 (b z) : Eval (s ⬝ s ⬝ b ⬝ z) (s ⬝ z ⬝ q1 b z) :=
  .push (.two _ _) (.two _ _)
theorem h2 (b z) : Eval (s ⬝ Iₛ ⬝ b ⬝ z) (s ⬝ q1 b z ⬝ q2 b z) :=
  .push (.two _ _) (h1 _ _)
theorem h3 (b z) : Eval (s ⬝ Jₛ ⬝ b ⬝ z) (s ⬝ q2 b z ⬝ q3 b z) :=
  .push (.two _ _) (h2 _ _)
theorem h4 (b z) : Eval (s ⬝ Kₛ ⬝ b ⬝ z) (s ⬝ q3 b z ⬝ q4 b z) :=
  .push (.two _ _) (h3 _ _)

theorem dull2 {z} (w : Wide z) (b) : Dull (q2 b z) := productDull w (w.up _)
theorem dull3 {z} (w : Wide z) (b) : Dull (q3 b z) := productDull (w.up _) ((w.up _).up _)
theorem dead4 {z} (w : Wide z) (b) : ¬HasHead (q4 b z) :=
  dull2 w _ (((w.up _).up _).up _)
theorem dead5 {z} (w : Wide z) (b) : ¬HasHead (q5 b z) :=
  dull3 w _ ((((w.up _).up _).up _).up _)

theorem finPush {a b z} (p : FinBT (a ⬝ z ⬝ (b ⬝ z))) : FinBT (s ⬝ a ⬝ b ⬝ z) :=
  p.change (Red.single (.root _ _ _)).join.symm

theorem finShuttle {a u v} (h : Tower a) (w : Wide v)
    (t : FinBT v) (q : FinBT (u ⬝ v)) (d : Dull v) (e : Dull (u ⬝ v)) :
    FinBT (s ⬝ a ⬝ u ⬝ v) := by
  induction h generalizing u v with
  | base => exact finPush (t.two q)
  | succ _ ih =>
    exact finPush (ih (w.up _) q (fin_dead (d (w.up _))) e (productDull w (w.up _)))

theorem finHigh {a b z} (t : Tower a) (w : Wide z) :
    FinBT (s ⬝ (s ⬝ (s ⬝ (s ⬝ (s ⬝ a)))) ⬝ b ⬝ z) := by
  iterate 4 apply finPush
  have x := dead4 w b
  have y := dead5 w b
  exact finShuttle t ((((w.up _).up _).up _).up _) (fin_dead x) (fin_dead y)
    (deadDull x) (deadDull y)

theorem tallFin {b z} (t : Tall b) (p : FinBT z) : FinBT (b ⬝ z) := by
  rcases t with ⟨t,h⟩
  cases t with
  | base => contradiction
  | succ u => exact (fin_normal (towerNormal u)).two p

theorem transfer3 {z b} (w : Wide z) (t : Tall b) (p : FinBT (q2 b z))
    (h : FinBT (z ⬝ q2 b z)) : FinBT (q3 b z) := by
  rcases t with ⟨t,nb⟩
  cases t with
  | base => contradiction
  | succ u =>
    exact finShuttle u ((w.up _).up _) p h (dull2 w _) (productDull w ((w.up _).up _))

theorem late {z b} (w : Wide z) (d : Dull z) (p : Tall b ∨ Wide b) : FinBT (q3 b z) := by
  rcases p with t|x
  · exact transfer3 w t (fin_dead (d (w.up _))) (fin_dead (d ((w.up _).up _)))
  exact fin_dead (productDull x w ((w.up _).up _))

/-- On a dull wide argument a chain either passes on that argument's
finiteness bit or always gives a finite tree. -/
def strict : Term → Bool
  | s ⬝ s ⬝ _ => true
  | s ⬝ (s ⬝ s) ⬝ b => if Tower b then true else strict b
  | _ => false

theorem strict_towerBlock {x b} : strict (s ⬝ (s ⬝ (s ⬝ x)) ⬝ b) = false := rfl

theorem flow {p z} (h : Chain p) (w : Wide z) (d : Dull z) :
    Via (p ⬝ z) z (strict p) := by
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
        have k : Via (s ⬝ Iₛ ⬝ b ⬝ z) (b ⬝ z) true := .left (h2 _ _) (fun _ => f)
        obtain ⟨q,hb⟩ := q
        cases q with
        | base => contradiction
        | @succ x v =>
          have r := k.trans (Via.right (.two x z) fun _ => fin_normal (towerNormal v))
          simpa [strict,Iₛ,Tower.succ v] using r
      | succ t =>
        cases t with
        | base => exact .off (FinBT.eval (h3 _ _) f l)
        | succ t =>
          cases t with
          | base => exact .off (FinBT.eval (h4 _ _) l (fin_dead (dead4 w _)))
          | succ t => exact .off (finHigh t w)
  | @more a b t q ih =>
    have f := fin_dead (d (w.up b))
    have l := late w d (.inr q.wide)
    cases t with
    | base => exact .left (h1 _ _) fun g => ih.back fun _ => g
    | succ t =>
      cases t with
      | base =>
        have r := (Via.left (h2 b z) fun _ => f).trans ih
        simpa [strict,Iₛ,show ¬ Tower b from q.wide] using r
      | succ t =>
        cases t with
        | base => exact .off (FinBT.eval (h3 _ _) f l)
        | succ t =>
          cases t with
          | base => exact .off (FinBT.eval (h4 _ _) l (fin_dead (dead4 w _)))
          | succ t => exact .off (finHigh t w)

end Starling.BT
