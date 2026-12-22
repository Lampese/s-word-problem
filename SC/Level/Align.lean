import SC.Level.Forest

/-!
Synchronization from either end. Clocks prevent a branch at the lower end
from matching an unsplit edge. Height does the same at the upper end.
-/
namespace Starling.Level
open BT Ray Frame

variable {R : Rel} [Frame R] {f g z w x y a b : Term} {l r u v t : Trail}

omit [Frame R] in
theorem Leaves.first (p : Leaves R f z l) :
    ∃ h k t x, l = (h,k)::t ∧ RayPath f x ∧ R x h ∧ R z k := by
  induction p with
  | one a b => exact ⟨_,_,_,_,rfl,.refl _,a,b⟩
  | two e _ _ i _ =>
    obtain ⟨_,_,_,_,rfl,p,h,k⟩ := i
    exact ⟨_,_,_,_,rfl,.cons e p,h,k⟩

theorem heights (p : Same f g) (q : Same z w) : height (f ⬝ z) = height (g ⬝ w) :=
  height_alike (same_iff_sensible.mp p) (same_iff_sensible.mp q)

theorem Leaves.last (p : Leaves R f z l) :
    ∃ h k t, l = t ++ [(h,k)] ∧ height (h ⬝ k) ≤ height (f ⬝ z) := by
  induction p with
  | one a b => exact ⟨_,_,[],rfl,Nat.le_of_eq (heights (same a).symm (same b).symm)⟩
  | two e _ _ _ i =>
    obtain ⟨_,_,_,rfl,d⟩ := i
    exact ⟨_,_,_,(List.append_assoc ..).symm,by rw [height_jump (.root e)]; omega⟩

theorem Leaves.low_ne (p : Leaves R y z l) (e : Eval f (s ⬝ x ⬝ y)) (h : Same f a)
    (t : (a,b)::u = l ++ v) : False := by
  obtain ⟨_,_,_,_,rfl,k,j,_⟩ := p.first
  cases t
  exact no_return _ ⟨_,_,_,e,k,h.trans (same j).symm⟩

theorem Leaves.high_ne (p : Leaves R (x ⬝ z) (y ⬝ z) l) (e : Eval f (s ⬝ x ⬝ y))
    (h : Same f a) (k : Same z b) (t : u ++ [(a,b)] = v ++ l) : False := by
  obtain ⟨_,_,_,rfl,d⟩ := p.last
  rw [← List.append_assoc] at t
  have r := congrArg List.getLast? t
  simp at r
  rcases r with ⟨rfl,rfl⟩
  rw [← heights h k, height_jump (.root e)] at d
  omega

theorem Leaves.lower (p : Leaves R f z l) (q : Leaves R g w r)
    (h : Same f g) (k : Same z w) (t : l ++ u = r ++ v) :
    R f g ∧ R z w ∧ u = v := by
  induction p generalizing g w r u v with
  | one i j =>
    cases q with
    | one m n =>
      simp only [List.singleton_append,List.cons.injEq,Prod.mk.injEq] at t
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := t
      exact ⟨Frame.trans i (Frame.sym m),Frame.trans j (Frame.sym n),rfl⟩
    | two e c _ =>
      rw [List.append_assoc] at t
      exact (c.low_ne e (h.symm.trans (same i)) t).elim
  | two e a _ ih ik =>
    cases q with
    | one i _ =>
      rw [List.append_assoc] at t
      exact (a.low_ne e (h.trans (same i)) t.symm).elim
    | two d m n =>
      rw [List.append_assoc,List.append_assoc] at t
      have s := h.parts e d
      obtain ⟨i,j,o⟩ := ih m s.2 k t
      obtain ⟨c,_,b⟩ := ik n (s.1.mul k) (s.2.mul k) o
      exact ⟨(fork h j e d).mpr ⟨i,c⟩,j,b⟩

theorem Leaves.upper (p : Leaves R f z l) (q : Leaves R g w r)
    (h : Same f g) (k : Same z w) (t : u ++ l = v ++ r) :
    R f g ∧ R z w ∧ u = v := by
  induction p generalizing g w r u v with
  | one i j =>
    cases q with
    | one m n =>
      have e := congrArg List.getLast? t
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨Frame.trans i (Frame.sym m),Frame.trans j (Frame.sym n),List.append_cancel_right t⟩
    | two e _ c =>
      rw [← List.append_assoc] at t
      exact (c.high_ne e (h.symm.trans (same i)) (k.symm.trans (same j)) t).elim
  | two e _ a ih ik =>
    cases q with
    | one i j =>
      rw [← List.append_assoc] at t
      exact (a.high_ne e (h.trans (same i)) (k.trans (same j)) t.symm).elim
    | two d m n =>
      rw [← List.append_assoc,← List.append_assoc] at t
      have s := h.parts e d
      obtain ⟨c,_,o⟩ := ik n (s.1.mul k) (s.2.mul k) t
      obtain ⟨i,j,b⟩ := ih m s.2 k o
      exact ⟨(fork h j e d).mpr ⟨i,c⟩,j,b⟩

theorem Match.base (p : Match R ((f,z)::l) ((g,w)::r)) :
    R z w ∧ ∃ x y, RayPath f x ∧ RayPath g y ∧ R x y := by
  obtain ⟨t,a,b⟩ := p
  generalize e : t = t' at b
  cases a with
  | cons h _ =>
    obtain ⟨_,_,_,_,a,m,i,j⟩ := h.first
    cases b with
    | cons t _ =>
      obtain ⟨_,_,_,_,d,n,c,k⟩ := t.first
      rw [a,d] at e
      simp only [List.cons_append,List.cons.injEq,Prod.mk.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,_⟩ := e
      exact ⟨Frame.trans j (Frame.sym k),_,_,m,n,Frame.trans i (Frame.sym c)⟩

theorem Match.take (p : Match R ((f,z)::l) ((g,w)::r)) (h : Same f g) :
    R f g ∧ R z w ∧ Match R l r := by
  have k := same p.base.1
  obtain ⟨t,a,b⟩ := p
  generalize e : t = t' at b
  cases a with
  | cons i l =>
    cases b with
    | cons j r =>
      obtain ⟨m,n,q⟩ := i.lower j h k e
      subst_vars
      exact ⟨m,n,_,l,r⟩

theorem Match.top (p : Match R (l ++ [(f,z)]) (r ++ [(g,w)]))
    (h : Same f g) (k : Same z w) : R f g ∧ R z w ∧ Match R l r := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,_,e,l,i⟩ := a.last
  obtain ⟨_,_,d,r,j⟩ := b.last
  obtain ⟨m,n,q⟩ := i.upper j h k (e.symm.trans d)
  subst_vars
  exact ⟨m,n,_,l,r⟩

end Starling.Level
