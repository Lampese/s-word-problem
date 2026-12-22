import SC.WP.Unequal

/-! Any stage is separated by the intersection of the finite tests.
The auxiliary induction on the second stage proves all the mixed
hypotheses needed by the successor case. -/
namespace Starling.WP
variable {D B C A : Class} {x y : Q}

theorem startRigid (D : Class) : Rigid D Start := by
  intro _ y _ k h
  change y = S at k
  subst y
  exact h.symm.zero

theorem Stage.extend (s : Stage D) (e : Extra D B) (k : Rigid D D)
    (t : Stage C) (h : Rigid C C) (p : Rigid D C) : Rigid (Grow D B) C := by
  induction t with
  | start => exact startRigid _
  | @grow C A t a ih =>
    have i : Sub C (Grow C A) := growSub C A
    have q : Rigid C C := Rigid.sub h i i
    intro _ _
    exact Context.rigid ⟨s,t,e,a,k,q,p,ih q (Rigid.sub p (Sub.refl _) i)⟩
  | @union F _ _ ih =>
    intro x y u v j
    obtain ⟨n,d⟩ := v
    have i : Sub (F n) (Union F) := unionSub F n
    exact ih n (Rigid.sub h i i) (Rigid.sub p (Sub.refl _) i) u d j

theorem Stage.rigid (s : Stage D) : Rigid D D := by
  induction s with
  | start => exact startRigid _
  | @grow D B s e i =>
    have m : Rigid (Grow D B) D := s.extend e i s i i
    intro _ _
    exact Context.rigid ⟨s,s,e,e,i,i,Rigid.flip m,m⟩
  | union _ w i =>
    intro _ _ u v h
    obtain ⟨m,p⟩ := u
    obtain ⟨n,q⟩ := v
    exact i (max m n) (w (Nat.le_max_left _ _) p) (w (Nat.le_max_right _ _) q) h

end Starling.WP
