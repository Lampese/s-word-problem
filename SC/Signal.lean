import SC.Twin

/-!
A hypothetical failure of cancellation of an argument without a head
form. The two functions are allowed to differ at any number of opaque
arguments of their own.
-/
namespace Starling.Cancel
open BT

def Loss (g) := ∃ g' r r', Twin g g' ∧ (¬HasHead r) ∧ (¬HasHead r') ∧
  ¬Join r r' ∧ Join (g ⬝ r) (g' ⬝ r')

theorem Loss.head {g} (l : Loss g) : ∃ a b, Eval g (s ⬝ a ⬝ b) := by
  obtain ⟨_,_,_,t,_,_,n,j⟩ := l
  apply Classical.byContradiction
  intro b
  exact n (j.stable (fun _ _ h => b ⟨_,_,h⟩) (by
    intro x y e
    obtain ⟨_,_,p,_⟩ := t.symm.head e
    exact b ⟨_,_,p⟩)).2

theorem Loss.alive {g} (l : Loss g) : HasHead g := by
  obtain ⟨_,_,e⟩ := l.head
  exact ⟨_,e⟩

theorem Loss.red {g u} (l : Loss g) (e : Red g u) : Loss u := by
  obtain ⟨_,_,_,t,h,k,n,j⟩ := l
  obtain ⟨_,v,p⟩ := t.red e
  exact ⟨_,_,_,p,h,k,n,j.after (e.left _) (v.left _)⟩

theorem Loss.two {g x y} (l : Loss g) (e : Eval g (s ⬝ x ⬝ y)) : Loss (s ⬝ x ⬝ y) :=
  l.red e.red

theorem Loss.dull {x y} (l : Loss (s ⬝ x ⬝ y)) (d : Dull x) : Loss x ∧ Loss y := by
  obtain ⟨_,_,_,t,h,k,n,j⟩ := l
  obtain ⟨_,_,rfl,u,v⟩ := t.two
  have a := d (nohead_wide h)
  have b := (u.app (.dead h k)).none a
  obtain ⟨p,q⟩ := (j.after (.single (.root _ _ _)) (.single (.root _ _ _))).stable
    (stable_none a) (stable_none b)
  exact ⟨⟨_,_,_,u,h,k,n,p⟩,⟨_,_,_,v,h,k,n,q⟩⟩

theorem Loss.notDead {x y} (l : Loss (s ⬝ x ⬝ y)) (d : ¬ HasHead x) : False :=
  d (l.dull (deadDull d)).1.alive

theorem Loss.zero {y} (l : Loss (s ⬝ s ⬝ y)) : False := by
  obtain ⟨_,_,_,t,_,_,n,j⟩ := l
  obtain ⟨_,_,rfl,u,_⟩ := t.two
  cases u.s_eq
  exact n ((j.after (.single (.root _ _ _)) (.single (.root _ _ _))).children
    (.two _ _) (.two _ _)).1

theorem Loss.one {a y} (l : Loss (s ⬝ (s ⬝ a) ⬝ y)) :
    ∃ r, (¬HasHead r) ∧ Loss (a ⬝ (y ⬝ r)) := by
  obtain ⟨_,r,r',t,h,k,n,j⟩ := l
  obtain ⟨_,_,rfl,u,v⟩ := t.two
  obtain ⟨_,rfl,w⟩ := u.one
  have u' := j.after (.single (.root _ _ _)) (.single (.root _ _ _))
  have p := u'.after (.single (.root _ _ _)) (.single (.root _ _ _))
  exact ⟨_,h,_,_,_,w.app (v.app (.dead h k)),none_app h _,none_app k _,
    fun j => n (j.stable (stable_none h) (stable_none k)).1,p⟩

/-- Two unequal opaque terms stay unequal when applied to arbitrary arguments. -/
structure ApartDead (a b : Term) : Prop where
  l : ¬ HasHead a
  r : ¬ HasHead b
  ne : ¬ Join a b

theorem ApartDead.app {a b} (d : ApartDead a b) (x y) :
    ApartDead (a ⬝ x) (b ⬝ y) :=
  ⟨none_app d.l _,none_app d.r _,fun j =>
    d.ne (j.stable (stable_none d.l) (stable_none d.r)).1⟩


theorem separate {x x' y y' z z'} (u : Twin x x') (v : Twin z z')
    (d : Dull x) (w : Wide z) (n : ApartDead y y')
    (j : Join (s ⬝ x ⬝ y ⬝ z) (s ⬝ x' ⬝ y' ⬝ z')) : False := by
  have h := d w
  have k := (u.app v).none h
  exact (n.app _ _).ne ((j.after (.single (.root _ _ _)) (.single (.root _ _ _))).stable
    (stable_none h) (stable_none k)).2

/-- The state with a dead first member and a wide multiplier. -/
theorem late {a x x' y y' z z'} (p : Tower a) (u : Twin y y') (v : Twin z z')
    (wy : Wide y) (w : Wide z) (n : ApartDead x x')
    (j : Join (s ⬝ a ⬝ y ⬝ x ⬝ z) (s ⬝ a ⬝ y' ⬝ x' ⬝ z')) : False := by
  cases p with
  | base =>
    have r := j.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
    exact ((n.app _ _).app _ _).ne (r.after (.single (.root _ _ _)) (.single (.root _ _ _)))
  | succ p =>
    have r := j.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
    have tt := Twin.dead n.l n.r
    cases p with
    | base =>
      have k := r.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
      exact separate (u.app tt) v (productDull wy (nohead_wide n.l)) w (n.app _ _) k
    | succ p =>
      have k := r.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
      have wa := (nohead_wide n.l).up y
      exact late p (u.app tt) v wa w (n.app _ _) k
termination_by size a
decreasing_by simp_all only [size]; omega

/-- Only the second tower can transmit a failure past a ready two-argument head. -/
theorem Loss.towerCase {x a b y} (l : Loss (s ⬝ x ⬝ y))
    (e : Eval x (s ⬝ a ⬝ b)) (p : Tower a) :
    a = Iₛ ∧ ∃ r, (¬ HasHead r) ∧ Loss (b ⬝ r ⬝ (y ⬝ r)) := by
  obtain ⟨_,r,r',t,h,k,n,j⟩ := l
  obtain ⟨_,_,rfl,u,v⟩ := t.two
  obtain ⟨_,_,q,aa,bb⟩ := u.head e
  cases aa.tower p
  let d : ApartDead r r' := ⟨h,k,n⟩
  have rr := Twin.dead h k
  have ht := bb.app rr
  have z := v.app rr
  have w := nohead_wide h
  have c := (j.after (.single (.root _ _ _)) (.single (.root _ _ _))).after
    ((e.red).left _ |>.left _) ((q.red).left _ |>.left _)
  have m := c.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
  cases p with
  | base =>
    exact (((d.app _ _).app _ _).ne (m.after (.single (.root _ _ _)) (.single (.root _ _ _)))).elim
  | succ p =>
    cases p with
    | base =>
      have j' := m.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
      have j'' := j'.after (.single (.root _ _ _)) (.single (.root _ _ _))
      exact ⟨rfl,r,h,_,_,_,ht.app z,none_app (none_app h _) _,
        none_app (none_app k _) _,fun l => ((d.app _ _).app _ _).ne l,j''⟩
    | succ p =>
      have j' := m.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
      exact (late p ht z (w.up b) (w.up _) (d.app _ _) j').elim

end Starling.Cancel
