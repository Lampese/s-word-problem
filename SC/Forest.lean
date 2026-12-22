import SC.RayDecision
import SC.Rigid

/-!
Finite presentations of head trees, with two exceptional families.
The only leaves on which the head is not inspected are pairs of
right-associated chains of towers, and a Zachos pair applied to S.
-/
namespace Starling.BT

open Starling.Ray

def Tall (u) := Tower u ∧ u ≠ s

/-- A nonempty string of left multipliers of the form S T,
where T is a tower. The innermost multiplier is at least S (S S). -/
inductive Chain : Term → Prop where
  | base {a b} : Tall a → Tall b → Chain (s ⬝ a ⬝ b)
  | more {a b} : Tower a → Chain b → Chain (s ⬝ a ⬝ b)

theorem Chain.wide {t} (h : Chain t) : Wide t := by
  cases h <;> exact no_tower_two

theorem Chain.low {t} (h : Chain t) : Low t := by
  induction h with
  | base _ b => exact (tower_low b.1 b.2).up _
  | more _ _ ih => exact ih.up _

theorem gChain (m) : Chain (G m) := by
  induction m with
  | zero => exact .base ⟨.succ .base,by simp[Iₛ]⟩ ⟨.succ .base,by simp[Iₛ]⟩
  | succ _ h => exact .more .base h

theorem towerNormal {a} (h : Tower a) : Normal a := by
  induction h with
  | base => exact .s
  | succ _ h => exact h.one

theorem Chain.normal {t} (h : Chain t) : Normal t := by
  induction h with
  | base p q => exact (towerNormal p.1).two (towerNormal q.1)
  | more p _ q => exact (towerNormal p).two q

inductive Form : Term → Prop where
  | dead {t} : ¬ HasHead t → Form t
  | zero : Form s
  | one {x} : Form x → Form (s ⬝ x)
  | two {x y} : Form x → Form y → Form (s ⬝ x ⬝ y)
  | pair {x y} : Chain x → Chain y → Form (x ⬝ y)
  | extra (i j) : Form (Z i j ⬝ s)

def Tame (t) := ∃ v, Red t v ∧ Form v

theorem Form.tame {t} (p : Form t) : Tame t := ⟨_,.refl _,p⟩

theorem Tame.back {t u} (p : Tame u) (r : Red t u) : Tame t := by
  obtain ⟨_,h,q⟩ := p
  exact ⟨_,r.trans h,q⟩

theorem Tame.root {a b z} (h : Tame (a ⬝ z ⬝ (b ⬝ z))) : Tame (s ⬝ a ⬝ b ⬝ z) :=
  h.back (.single (.root _ _ _))

theorem Tame.one {x} (p : Tame x) : Tame (s ⬝ x) := by
  obtain ⟨_,r,h⟩ := p
  exact ⟨_,.right _ r,.one h⟩

theorem Tame.two {x y} (p : Tame x) (q : Tame y) : Tame (s ⬝ x ⬝ y) := by
  obtain ⟨_,r,h⟩ := p
  obtain ⟨_,s,k⟩ := q
  exact ⟨_,(Red.right _ r).app s,.two h k⟩

theorem towerForm {x} (p : Tower x) : Form x := by
  induction p with
  | base => exact .zero
  | succ _ ih => exact .one ih

theorem towerApp {x z} (p : Tower x) (q : Tame z) : Tame (x ⬝ z) := by
  cases p with
  | base => exact q.one
  | succ t => exact (towerForm t).tame.two q

theorem wide_red {a b} (w : Wide a) (p : Red a b) : Wide b := by
  intro t
  apply w
  clear w
  induction t generalizing a with
  | base => rw [p.join.symm.left_s]; exact .base
  | succ _ ih =>
    obtain ⟨_,_,rfl,i,j⟩ := (rigid (f := s) (z := _) (by intro x y e; cases e)
      (by intro x y z k _; cases k.symm.left_s)).factors p.join
    cases i.symm.left_s
    exact .succ (ih ((normal_join_iff (towerNormal ‹Tower _›)).mp j))

/-- The non-ready functions have no head form on any wide input. -/
def Dull (f) := ∀ ⦃v⦄, Wide v → ¬ HasHead (f ⬝ v)

theorem productDull {a b} (p : Wide a) (q : Wide b) : Dull (a ⬝ b) :=
  fun _ w ⟨_,e⟩ => e.no_three p q w

theorem deadDull {t} (p : ¬ HasHead t) : Dull t := fun v _ => none_app p v

theorem Dull.tame {f z} (h : Dull f) (w : Wide z) : Tame (f ⬝ z) := (Form.dead (h w)).tame

theorem deadBack {t u} (r : Red t u) (h : ¬ HasHead u) : ¬ HasHead t := by
  rintro ⟨v,e⟩
  rcases e.form with rfl | ⟨x,rfl⟩ | ⟨x,y,rfl⟩
  · rw [e.zero_eq] at r; exact h ⟨_, r.from_s.symm ▸ Eval.zero⟩
  · rw [e.one_eq] at r
    obtain ⟨_,rfl,_⟩ := redOne r _ rfl
    exact h ⟨_,.one _⟩
  · obtain ⟨_,_,i,_,_⟩ := r.join.head e
    exact h ⟨_,i⟩

theorem extra_dead (m n v) : ¬ HasHead (Z m n ⬝ s ⬝ v) := by
  have zh : ∃ k i j, Eval (Z m n) (s ⬝ G k ⬝ Z i j) := by
    cases m with
    | zero => exact ⟨_,_,_,z_zero _⟩
    | succ => exact ⟨_,_,_,z_succ _ _⟩
  obtain ⟨k,i,j,e⟩ := zh
  let w := Z i j ⬝ s
  have ww : Wide w := wide_of_ne (by simp [Z]) _
  apply deadBack (((e.red.left _).trans (.single (.root _ _ _))).left _)
  cases k with
  | zero =>
    apply none_app
    rw [has_wide ww]
    have p : Eval (G 0 ⬝ s) (s ⬝ (Iₛ ⬝ s) ⬝ (s ⬝ (Iₛ ⬝ s))) :=
      .push (.two _ _) (.push (.two _ _) (.two _ _))
    rintro (eq | ⟨_,eq⟩ | ⟨_,_,q,h⟩)
    · contradiction
    · cases eq
    · cases p.unique q
      exact no_tower_two h
  | succ k =>
    have e' : Eval (G (k+1) ⬝ s ⬝ w) (s ⬝ w ⬝ (G k ⬝ s ⬝ w)) :=
      .push (.push (.two _ _) (.two _ _)) (.two _ _)
    rw [has_push e' v,has_wide (wide_of_ne (by simp) _)]
    by_cases h : Tower v
    · rw [ready_tower h]
      rintro ((t|t) | ⟨p,hp,_⟩)
      · exact ww t
      · have d : ¬TwoS (Z i j) := by
          rw [twoS_app]
          rintro (r|⟨r,_⟩)
          · exact G_wide i (r.symm ▸ Tower.succ .base)
          · exact (G_wide j).ne r
        rw [show w = Z i j ⬝ s from rfl, twoS_app] at t
        rcases t with h|⟨_,h⟩
        · exact (G_wide i).ne (Term.app.inj h).1
        · exact d h
      · have e := (Term.app.inj hp).1
        exact (G_wide i).ne (Term.app.inj e).1
    · exact fun q => ww ((ready_wide h).mp q)

end Starling.BT
