import SC.ForestTower

/-! Height of the Böhm tree. A term without a head form contributes
one terminal symbol. Its arguments are not examined. -/
namespace Starling.BT

inductive Depth : Nat → Term → Prop where
  | dead {n t} : ¬ HasHead t → Depth n t
  | zero {n} : Depth n s
  | one {n a} : Depth n a → Depth (n+1) (s ⬝ a)
  | two {n t a b} : Eval t (s ⬝ a ⬝ b) → Depth n a → Depth n b → Depth (n+1) t

def FinBT (t : Term) := ∃ n, Depth n t

theorem Depth.mono {m n t} (p : Depth m t) (h : m ≤ n) : Depth n t := by
  induction p generalizing n with
  | dead e => exact .dead e
  | zero => exact .zero
  | one _ ih =>
    cases n with
    | zero => omega
    | succ k => exact .one (ih (by omega))
  | two e _ _ i j =>
    cases n with
    | zero => omega
    | succ k => exact .two e (i (by omega)) (j (by omega))

theorem headChange {a b} (j : Join a b) (h : HasHead a) : HasHead b := by
  obtain ⟨_,r,q⟩ := j
  apply HasHead.back q
  exact Classical.byContradiction fun k => deadBack r k h

theorem Depth.change {n t u} (p : Depth n t) (j : Join t u) : Depth n u := by
  induction p generalizing u with
  | dead e => exact .dead fun h => e (headChange j.symm h)
  | zero => rw [j.left_s]; exact .zero
  | @one n a _ ih =>
    obtain ⟨v,h⟩ := headChange j ⟨_,.one _⟩
    rcases h.form with rfl | ⟨b,rfl⟩ | ⟨_,_,rfl⟩
    · rw [h.zero_eq] at j; cases j.symm.left_s
    · rw [h.one_eq] at j ⊢
      exact .one (ih (j.stable (by intro _ _ e; cases e) (by intro _ _ e; cases e)).2)
    · obtain ⟨_,_,k,_⟩ := j.symm.head h
      cases k.one_inv
  | two e _ _ i k =>
    obtain ⟨_,_,h,a,b⟩ := j.head e
    exact .two h (i a) (k b)

theorem Depth.parts {n t a b} (p : Depth n t) (e : Eval t (s ⬝ a ⬝ b)) :
    ∃ k, k < n ∧ Depth k a ∧ Depth k b := by
  cases p with
  | dead h => exact (h ⟨_,e⟩).elim
  | zero => cases e
  | one => cases e.one_inv
  | two q i j => cases q.unique e; exact ⟨_,Nat.lt_succ_self _,i,j⟩

theorem FinBT.change {t u} (p : FinBT t) (j : Join t u) : FinBT u := by
  obtain ⟨_,a⟩ := p; exact ⟨_,a.change j⟩

theorem fin_join {t u} (j : Join t u) : FinBT t ↔ FinBT u :=
  ⟨fun p => p.change j,fun q => q.change j.symm⟩

theorem fin_dead {t} (d : ¬ HasHead t) : FinBT t := ⟨0,.dead d⟩
theorem fin_s : FinBT s := ⟨0,.zero⟩

theorem FinBT.one {t} (p : FinBT t) : FinBT (s ⬝ t) := by
  obtain ⟨n,d⟩ := p; exact ⟨n+1,.one d⟩

theorem fin_one {t} : FinBT (s ⬝ t) ↔ FinBT t := by
  refine ⟨?_,FinBT.one⟩
  rintro ⟨_,p⟩
  cases p with
  | one h => exact ⟨_,h⟩
  | dead h => exact (h ⟨_,.one _⟩).elim
  | two e => cases e.one_inv

theorem FinBT.eval {t x y} (e : Eval t (s ⬝ x ⬝ y)) (p : FinBT x) (q : FinBT y) : FinBT t := by
  obtain ⟨m,a⟩ := p
  obtain ⟨n,b⟩ := q
  exact ⟨m+n+1,.two e (a.mono (by omega)) (b.mono (by omega))⟩

theorem FinBT.two {x y} (p : FinBT x) (q : FinBT y) : FinBT (s ⬝ x ⬝ y) :=
  FinBT.eval (.two _ _) p q

theorem fin_eval {t x y} (e : Eval t (s ⬝ x ⬝ y)) :
    FinBT t ↔ FinBT x ∧ FinBT y := by
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨_,_,a,b⟩ := p.parts e
    exact ⟨⟨_,a⟩,⟨_,b⟩⟩
  · rintro ⟨p,q⟩; exact FinBT.eval e p q

theorem fin_normal {t} (p : Normal t) : FinBT t := by
  induction t with
  | s => exact fin_s
  | app f z ih iz =>
    have r := iz p.right
    obtain ⟨_,e⟩ := p.hasHead
    have d := p.eq e.red
    subst_vars
    rcases e.form with h | ⟨_,h⟩ | ⟨x,_,h⟩
    · contradiction
    · cases h; exact r.one
    cases h
    exact (fin_one.mp (ih p.left)).two r

/-- If the switch is off, the left tree is finite. If it is on, the
two trees are finite together, with strictly smaller depth on the right. -/
structure Via (t y : Term) (b : Bool) : Prop where
  back : (b = true → FinBT y) → FinBT t
  drop : b = true → ∀ ⦃n⦄, Depth n t → ∃ k, k < n ∧ Depth k y

namespace Via

theorem off {t y} (p : FinBT t) : Via t y false :=
  ⟨fun _ => p,by simp⟩

theorem iff {t y b} (v : Via t y b) : FinBT t ↔ (b = true → FinBT y) := by
  refine ⟨?_,v.back⟩
  rintro ⟨_,h⟩ e
  obtain ⟨_,_,p⟩ := v.drop e h
  exact ⟨_,p⟩

theorem left {t x y} (e : Eval t (s ⬝ x ⬝ y)) (p : FinBT x → FinBT y) : Via t x true := by
  refine ⟨fun h => FinBT.eval e (h rfl) (p (h rfl)),?_⟩
  intro _ n h
  obtain ⟨k,q,a,_⟩ := h.parts e
  exact ⟨_,q,a⟩

theorem right {t x y} (e : Eval t (s ⬝ x ⬝ y)) (p : FinBT y → FinBT x) : Via t y true := by
  refine ⟨fun h => FinBT.eval e (p (h rfl)) (h rfl),?_⟩
  intro _ n h
  obtain ⟨k,q,_,a⟩ := h.parts e
  exact ⟨_,q,a⟩

theorem both {t x y z b c} (e : Eval t (s ⬝ x ⬝ y)) (p : Via x z b) (q : Via y z c) :
    Via t z (b || c) := by
  refine ⟨fun h => FinBT.eval e (p.back fun i => h (by simp [i])) (q.back fun i => h (by simp [i])),?_⟩
  intro g n a
  obtain ⟨k,r,h,l⟩ := a.parts e
  rcases Bool.or_eq_true_iff.mp g with g|g
  · obtain ⟨_,i,j⟩ := p.drop g h
    exact ⟨_,Nat.lt_trans i r,j⟩
  obtain ⟨_,i,j⟩ := q.drop g l
  exact ⟨_,Nat.lt_trans i r,j⟩

theorem trans {x y z b c} (p : Via x y b) (q : Via y z c) : Via x z (b && c) := by
  refine ⟨fun h => p.back fun i => q.back fun j => h (by simp [i,j]),?_⟩
  intro g n a
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨_,k,d⟩ := p.drop i a
  obtain ⟨_,l,e⟩ := q.drop j d
  exact ⟨_,Nat.lt_trans l k,e⟩

end Via

end Starling.BT
