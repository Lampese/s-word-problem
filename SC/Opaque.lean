import SC.Signal

/-!
Cancellation of a final argument without a head form. In the only
exceptional case the argument is carried into a new opaque application.
-/
namespace Starling.Cancel
open BT

theorem Loss.push {t a b z} (l : Loss (t ⬝ z)) (e : Eval t (s ⬝ a ⬝ b)) :
    Loss (a ⬝ z ⬝ (b ⬝ z)) := l.red (e.burst _)

theorem Loss.root {a b z} (l : Loss (s ⬝ a ⬝ b ⬝ z)) :
    Loss (a ⬝ z ⬝ (b ⬝ z)) := l.push (.two _ _)

theorem Loss.late {a x y} (l : Loss (s ⬝ a ⬝ y ⬝ x)) (p : Tower a)
    (w : Wide y) (d : ¬ HasHead x) : False := by
  cases p with
  | base => exact l.root.notDead d
  | succ p =>
    have v := nohead_wide d
    cases p with
    | base => exact none_app d _ (l.root.root.dull (productDull w v)).2.alive
    | succ p => exact l.root.root.late p (v.up _) (none_app d _)
termination_by size a
decreasing_by simp_all only [size]; omega

theorem Loss.anchor {f u v} (l : Loss (s ⬝ (f ⬝ u) ⬝ v))
    (p : ¬ HasHead u) (k : ¬ HasHead v) : False := by
  by_cases w : Wide f
  · exact k (l.dull (productDull w (nohead_wide p))).2.alive
  have t := Classical.byContradiction w
  change Tower f at t
  cases t with
  | base =>
    obtain ⟨_,_,a⟩ := l.one
    exact none_app p _ a.alive
  | succ t =>
    obtain ⟨_,_,_,a⟩ := l.towerCase (.two _ _) t
    exact none_app (none_app p _) _ a.alive

theorem Loss.sandwich {f y r} (l : Loss (f ⬝ r ⬝ (y ⬝ r))) (h : ¬ HasHead r) : False := by
  have w := nohead_wide h
  by_cases p : Wide f
  · exact productDull p w (w.up _) l.alive
  have t : Tower f := Classical.byContradiction p
  cases t with
  | base => exact l.notDead h
  | succ t =>
    cases t with
    | base => exact l.root.anchor h (none_app h _)
    | succ t => exact l.root.late t (w.up _) (none_app h _)

/-- The only ways a counterexample can continue. -/
theorem Loss.escape {x y} (l : Loss (s ⬝ x ⬝ y)) :
    (¬Ready x) ∧ Loss x ∧ Loss y ∨
    ∃ a r, x = s ⬝ a ∧ (¬HasHead r) ∧ Loss (a ⬝ (y ⬝ r)) := by
  by_cases a : Ready x
  · rcases a with rfl | ⟨_,rfl⟩ | ⟨_,_,e,t⟩
    · exact l.zero.elim
    · obtain ⟨_,h,k⟩ := l.one
      exact .inr ⟨_,_,rfl,h,k⟩
    · obtain ⟨_,_,h,k⟩ := l.towerCase e t
      exact (k.sandwich h).elim
  exact .inl ⟨a,l.dull (fun _ w h => a ((has_wide w).mp h))⟩

theorem Loss.top {f z} (l : Loss (f ⬝ z)) (w : Wide z) :
    (∃ x, f = s ⬝ x) ∨ ∃ a b, Tower a ∧ Loss (s ⬝ a ⬝ b ⬝ z) := by
  rcases (has_wide w).mp l.alive with rfl | h | ⟨_,_,e,t⟩
  · obtain ⟨_,_,p⟩ := l.head
    cases p.one_inv
  · exact .inl h
  exact .inr ⟨_,_,t,l.red (e.red.left _)⟩

theorem Loss.second {b z} (l : Loss (s ⬝ (b ⬝ z) ⬝ (z ⬝ (b ⬝ z)))) :
    Loss (z ⬝ (b ⬝ z)) ∨ ∃ r, (¬HasHead r) ∧ Loss (z ⬝ (z ⬝ (b ⬝ z) ⬝ r)) := by
  rcases l.escape with ⟨_,_,k⟩ | ⟨_,_,e,n,k⟩
  · exact .inl k
  · cases e; exact .inr ⟨_,n,k⟩

theorem Loss.dead {f r} (l : Loss (f ⬝ r)) (p : ¬ HasHead r) : False := by
  have w := nohead_wide p
  rcases l.top w with ⟨x,rfl⟩ | ⟨a,b,t,h⟩
  · rcases l.escape with ⟨_,_,h⟩ | ⟨_,_,rfl,_,h⟩
    · exact p h.alive
    · exact h.dead (none_app p _)
  cases t with
  | base => exact h.root.notDead p
  | succ t =>
    cases t with
    | base =>
      rcases h.root.root.second with k | ⟨_,_,k⟩ <;> exact none_app p _ k.alive
    | succ t => exact h.root.root.late t (w.up _) (none_app p _)
termination_by size f
decreasing_by simp_all only [size]; omega

theorem Loss.cold {f z} (l : Loss (f ⬝ z)) (w : Wide z) (d : Dull z) : Loss z := by
  rcases l.top w with ⟨x,rfl⟩ | ⟨a,b,t,h⟩
  · rcases l.escape with ⟨_,_,h⟩ | ⟨_,r,rfl,n,h⟩
    · exact h
    · exact (h.dead (d (nohead_wide n))).elim
  cases t with
  | base => exact (h.root.dull d).1
  | succ t =>
    have e := d (w.up b)
    cases t with
    | base =>
      rcases h.root.root.second with k | ⟨_,_,k⟩
      · exact (e k.alive).elim
      · exact (k.dead (none_app e _)).elim
    | succ t => exact (h.root.root.late t (w.up _) e).elim

/-- Descending through a nonempty string of products of two wide terms. -/
theorem Loss.high {t u v} (l : Loss (s ⬝ t ⬝ u ⬝ v)) (h : Tower t)
    (p : Wide u) (w : Wide v) (d : Dull v) : Loss v := by
  cases h with
  | base => exact (l.root.dull d).1
  | succ h =>
    cases h with
    | base => exact (d (w.up _) (l.root.root.dull (productDull p w)).2.alive).elim
    | succ h => exact (l.root.root.late h (w.up _) (d (w.up _))).elim

theorem Loss.mirror {z r b} (l : Loss (z ⬝ r ⬝ (b ⬝ (z ⬝ r))))
    (d : ¬ HasHead r) : False := by
  have w := (nohead_wide d).up z
  by_cases k : Wide z
  · exact productDull k (nohead_wide d) (w.up _) l.alive
  have t : Tower z := Classical.byContradiction k
  cases t with
  | base => exact l.notDead d
  | succ t =>
    cases t with
    | succ t => exact l.root.late t (w.up _) (none_app d _)
    | base =>
      rcases l.root.escape with ⟨_,_,p⟩ | ⟨_,_,eq,_,p⟩
      · exact none_app d _ p.alive
      · cases eq; exact p.dead (none_app (none_app d _) _)

theorem Loss.nested {f z r} (l : Loss (f ⬝ (z ⬝ r))) (d : ¬ HasHead r) : False := by
  have w := nohead_wide d
  have v := w.up z
  by_cases k : Wide z
  · exact (l.cold v (productDull k w)).dead d
  have t : Tower z := Classical.byContradiction k
  rcases l.top v with ⟨x,rfl⟩ | ⟨a,b,p,h⟩
  · rcases l.escape with ⟨_,_,h⟩ | ⟨_,_,rfl,n,h⟩
    · exact h.dead d
    · exact (h.cold (nohead_wide n |>.up _) (productDull v (nohead_wide n))).dead n
  cases p with
  | base =>
    rcases h.root.escape with ⟨e,_⟩ | ⟨_,_,eq,_,e⟩
    · exact e (t.ready _)
    · cases eq; exact none_app d _ e.alive
  | succ p =>
    cases p with
    | base =>
      rcases h.root.root.second with m | ⟨_,n,m⟩
      · exact m.mirror d
      · exact m.dead ((productDull v (v.up b)) (nohead_wide n))
    | succ p =>
      exact (h.root.root.high p (v.up _) ((v.up _).up _) (productDull v (v.up _))).mirror d

theorem no_loss (g) : ¬ Loss g := by
  induction settles g with
  | stop k =>
    intro h
    obtain ⟨_,_,e⟩ := h.head
    exact k _ _ e
  | seed m n =>
    intro h
    have kill : ∀ {i b}, Loss (s ⬝ G i ⬝ b) → False := by
      intro i _ l
      rcases l.escape with ⟨h,_⟩ | ⟨_,_,e,_⟩
      · apply h
        cases i with
        | zero => exact .inr (.inr ⟨_,_,.two _ _,.succ .base⟩)
        | succ => exact .inr (.inr ⟨_,_,.two _ _,.base⟩)
      · cases i <;> cases e
    cases m with
    | zero => exact kill (h.two (z_zero _))
    | succ => exact kill (h.two (z_succ _ _))
  | more e _ ih =>
    intro h
    rcases (h.two e).escape with ⟨_,_,k⟩ | ⟨_,_,_,n,k⟩
    · exact ih k
    · exact k.nested n

theorem opaque_last {f g x y} (r : Twin f g) (p : ¬HasHead x) (q : ¬HasHead y)
    (h : Join (f ⬝ x) (g ⬝ y)) : Join x y :=
  Classical.byContradiction fun k => no_loss f ⟨_,_,_,r,p,q,k,h⟩

end Starling.Cancel
