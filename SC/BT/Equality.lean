import SC.Sensible
import SC.TreeDecision

/-! Equality of all finite observations, and a finite positive certificate. -/
namespace Starling.BT

inductive Crown where
  | dead
  | zero
  | one (a : Term)
  | two (a b : Term)
  deriving DecidableEq

def crown (t) :=
  match decideHead t with
  | isFalse _ => Crown.dead
  | isTrue k =>
    match (witnessedHead t k).val with
    | s => Crown.zero
    | s ⬝ x => Crown.one x
    | s ⬝ x ⬝ y => Crown.two x y
    | _ => Crown.dead

theorem crown_dead {t} (h : ¬ HasHead t) : crown t = .dead := by
  unfold crown
  split
  · rfl
  · contradiction

theorem crown_eval {t u} (e : Eval t u) : crown t =
    match u with
    | s => Crown.zero
    | s ⬝ x => Crown.one x
    | s ⬝ x ⬝ y => Crown.two x y
    | _ => Crown.dead := by
  unfold crown
  split
  · exact (‹¬ HasHead t› ⟨_,e⟩).elim
  · rw [(witnessedHead t ‹HasHead t›).property.unique e]
    rcases e.form with rfl|⟨_,rfl⟩|⟨_,_,rfl⟩ <;> rfl

theorem crown_zero : crown s = .zero := crown_eval .zero
theorem crown_one (x) : crown (s ⬝ x) = .one x := crown_eval (.one _)
theorem crown_two {t x y} (e : Eval t (s ⬝ x ⬝ y)) : crown t = .two x y := crown_eval e

theorem casesHead (t) : (¬HasHead t) ∨ t = s ∨ (∃ x, t = s ⬝ x) ∨
    ∃ x y, Eval t (s ⬝ x ⬝ y) := by
  by_cases h : HasHead t
  · obtain ⟨_,e⟩ := h
    rcases e.form with rfl|⟨_,rfl⟩|⟨_,_,rfl⟩
    · exact .inr (.inl e.zero_eq)
    · exact .inr (.inr (.inl ⟨_,e.one_eq⟩))
    · exact .inr (.inr (.inr ⟨_,_,e⟩))
  exact .inl h

inductive Trunc where
  | hole
  | dead
  | zero
  | one (a : Trunc)
  | two (a b : Trunc)
  deriving DecidableEq, Repr

def observe : Nat → Term → Trunc
  | 0, _ => .hole
  | n+1, t =>
    match crown t with
    | .dead => .dead
    | .zero => .zero
    | .one a => .one (observe n a)
    | .two a b => .two (observe n a) (observe n b)

def Same (t u) := ∀ n, observe n t = observe n u

namespace Same

theorem refl (a) : Same a a := fun _ => rfl
theorem symm {a b} (r : Same a b) : Same b a := fun n => (r n).symm
theorem trans {a b c} (r : Same a b) (p : Same b c) : Same a c := fun n => (r n).trans (p n)

theorem root {a b} (p : Same a b) : observe 1 a = observe 1 b := p 1

theorem dead {a b} (p : Same a b) (h : ¬ HasHead a) : ¬ HasHead b := by
  have k := p.root
  rcases casesHead b with q|rfl|⟨_,rfl⟩|⟨_,_,e⟩
  · exact q
  · simp [observe,crown_dead h,crown_zero] at k
  · simp [observe,crown_dead h,crown_one] at k
  · simp [observe,crown_dead h,crown_two e] at k

theorem zero {u} (p : Same s u) : u = s := by
  have k := p.root
  rcases casesHead u with q|rfl|⟨_,rfl⟩|⟨_,_,e⟩
  · simp [observe,crown_dead q,crown_zero] at k
  · rfl
  · simp [observe,crown_zero,crown_one] at k
  · simp [observe,crown_zero,crown_two e] at k

theorem one {x u} (p : Same (s ⬝ x) u) : ∃ y, u = s ⬝ y ∧ Same x y := by
  have k := p.root
  rcases casesHead u with q|rfl|⟨_,rfl⟩|⟨_,_,e⟩
  · simp [observe,crown_dead q,crown_one] at k
  · simp [observe,crown_zero,crown_one] at k
  · refine ⟨_,rfl,fun n => ?_⟩
    simpa [observe,crown_one] using p (n+1)
  · simp [observe,crown_one,crown_two e] at k

theorem parts {a b x y u v} (p : Same a b)
    (e : Eval a (s ⬝ x ⬝ y)) (f : Eval b (s ⬝ u ⬝ v)) : Same x u ∧ Same y v := by
  have h (n) := p (n+1)
  simp only [observe,crown_two e,crown_two f,Trunc.two.injEq] at h
  exact ⟨fun n => (h n).1,fun n => (h n).2⟩

theorem two {a b x y} (p : Same a b) (e : Eval a (s ⬝ x ⬝ y)) :
    ∃ u v, Eval b (s ⬝ u ⬝ v) ∧ Same x u ∧ Same y v := by
  have k := p.root
  rcases casesHead b with q|rfl|⟨_,rfl⟩|⟨_,_,f⟩
  · simp [observe,crown_dead q,crown_two e] at k
  · simp [observe,crown_zero,crown_two e] at k
  · simp [observe,crown_one,crown_two e] at k
  · exact ⟨_,_,f,p.parts e f⟩

theorem finite {a b} (p : Same a b) (f : FinBT a) : FinBT b := by
  obtain ⟨_,q⟩ := f
  induction q generalizing b with
  | dead h => exact fin_dead (p.dead h)
  | zero => rw [p.zero]; exact fin_s
  | one _ ih =>
    obtain ⟨_,rfl,h⟩ := p.one
    exact (ih h).one
  | two e _ _ i j =>
    obtain ⟨_,_,r,s,t⟩ := p.two e
    exact (i s).eval r (j t)

theorem normal {a b} (p : Same a b) (n : Normal a) : Red b a := by
  induction a generalizing b with
  | s => rw [p.zero]; exact .refl _
  | app f z i k =>
    obtain ⟨_,e⟩ := n.hasHead
    cases n.eq e.red
    rcases e.form with h | ⟨_,h⟩ | ⟨x,_,h⟩
    · contradiction
    · cases h
      obtain ⟨_,rfl,g⟩ := p.one
      exact .right _ (k g n.right)
    cases h
    obtain ⟨u,v,g,y,r⟩ := p.two (.two _ _)
    have t : Same (s ⬝ x) (s ⬝ u) := by
      intro m; cases m with
      | zero => rfl
      | succ m => simp [observe,crown_one,y m]
    exact g.red.trans ((i t n.left).app (k r n.right))

end Same

theorem sensible_same {t u} (p : Sensible t u) : Same t u := by
  intro n
  induction n generalizing t u with
  | zero => rfl
  | succ n ih =>
    rcases casesHead t with h|rfl|⟨_,rfl⟩|⟨_,_,e⟩
    · simp [observe,crown_dead h,crown_dead (p.none h)]
    · rw [p.leaf]
    · obtain ⟨_,rfl,q⟩ := p.one
      simp [observe,crown_one,ih q]
    · obtain ⟨_,_,f,k,l⟩ := p.head e
      simp [observe,crown_two e,crown_two f,ih k,ih l]

inductive Agree : Term → Term → Prop where
  | eq (t) : Agree t t
  | dead {t u} : (¬ HasHead t) → (¬ HasHead u) → Agree t u
  | one {x y} : Agree x y → Agree (s ⬝ x) (s ⬝ y)
  | two {t u a b x y} : Eval t (s ⬝ a ⬝ b) → Eval u (s ⬝ x ⬝ y) →
      Agree a x → Agree b y → Agree t u

theorem Agree.sensible {t u} (h : Agree t u) : Sensible t u := by
  induction h with
  | eq => exact .refl _
  | dead p q => exact .dead p q
  | one _ ih => exact (Sensible.refl _).app ih
  | two p q _ _ i j =>
    exact p.red.join.sensible.trans
      ((((Sensible.refl _).app i).app j).trans q.red.join.symm.sensible)

theorem Agree.symm {a b} (h : Agree a b) : Agree b a := by
  induction h with
  | eq => exact .eq _
  | dead p q => exact .dead q p
  | one _ ih => exact .one ih
  | two p q _ _ i j => exact .two q p i j

theorem Same.agree {a b} (p : Same a b) (f : FinBT a) : Agree a b := by
  obtain ⟨_,q⟩ := f
  induction q generalizing b with
  | dead h => exact .dead h (p.dead h)
  | zero => rw [p.zero]; exact .eq _
  | one _ ih =>
    obtain ⟨_,rfl,h⟩ := p.one
    exact (ih h).one
  | two e _ _ i j =>
    obtain ⟨_,_,r,s,t⟩ := p.two e
    exact .two e r (i s) (j t)

structure Gap (t u : Term) : Prop where
  same : Same t u
  fail : ¬ Agree t u

namespace Gap

theorem symm {a b} (p : Gap a b) : Gap b a := ⟨p.same.symm,fun h => p.fail h.symm⟩
theorem infinite {a b} (p : Gap a b) : ¬ FinBT a := fun h => p.fail (p.same.agree h)
theorem ne {a b} (p : Gap a b) : a ≠ b := by rintro rfl; exact p.fail (.eq _)

theorem child {a b x y u v} (p : Gap a b)
    (e : Eval a (s ⬝ x ⬝ y)) (f : Eval b (s ⬝ u ⬝ v)) :
    Gap x u ∨ Gap y v := by
  obtain ⟨i,j⟩ := p.same.parts e f
  by_cases h : Agree x u
  · exact .inr ⟨j,fun k => p.fail (.two e f h k)⟩
  exact .inl ⟨i,h⟩

end Gap
end Starling.BT
