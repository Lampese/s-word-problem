import SC.NoRayLoop

/-! A trace is the bottom-to-top list of left children after refining
one application f z along the right spine. Each split creates two intervals.
The lists of any two refinements are prefix-incomparable unless equal. -/
namespace Starling

inductive Trace : Term → Term → List Term → Prop where
  | leaf {f h z} : Join f h → Trace f z [h]
  | node {f x y z u v} : Eval f (s ⬝ x ⬝ y) → Trace y z u →
      Trace (x ⬝ z) (y ⬝ z) v → Trace f z (u ++ v)

theorem Trace.change {a b z w l} (t : Trace a z l) (p : Join a b) (q : Join z w) :
    Trace b w l := by
  induction t generalizing b w with
  | leaf k => exact .leaf (p.symm.trans k)
  | node e _ _ left right =>
    obtain ⟨_,_,f,x,y⟩ := p.head e
    exact .node f (left y q) (right (x.app q) (y.app q))

theorem Trace.bottom {f z l} (t : Trace f z l) :
    ∃ h us a, l = h :: us ∧ RayPath f a ∧ Join a h := by
  induction t with
  | leaf k => exact ⟨_,[],_,rfl,.refl _,k⟩
  | node e _ _ left _ =>
    obtain ⟨_,_,_,rfl,p,q⟩ := left
    exact ⟨_,_,_,rfl,.cons e p,q⟩

theorem Trace.clash {f x y z l h u v} (k : Join f h)
    (e : Eval f (s ⬝ x ⬝ y)) (t : Trace y z l) (m : h :: u = l ++ v) : False := by
  obtain ⟨_,_,_,rfl,p,q⟩ := t.bottom
  cases m
  exact no_ray_loop _ ⟨_,_,_,e,p,k.trans q.symm⟩

/-- Two refinements of the same edge that agree up to the end of either
must end at the same place. -/
theorem Trace.align {f z u v} (p : Trace f z u) (q : Trace f z v)
    {a b} (e : u ++ a = v ++ b) : u = v ∧ a = b := by
  induction p generalizing v a b with
  | leaf k =>
    cases q with
    | leaf => simp at e; simp [e]
    | node h l r =>
      rw [List.append_assoc] at e
      exact (Trace.clash k h l e).elim
  | node h l r hl hr =>
    cases q with
    | leaf k =>
      rw [List.append_assoc] at e
      exact (Trace.clash k h l e.symm).elim
    | node g j k =>
      cases h.unique g
      rw [List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,m⟩ := hl j e
      obtain ⟨rfl,n⟩ := hr k m
      exact ⟨rfl,n⟩

/-- Refinements of all the edges of a starting term. -/
inductive Cuts : Term → List Term → Prop where
  | base : Cuts s []
  | app {f z l r} : Cuts z l → Trace f z r → Cuts (f ⬝ z) (l ++ r)

def word : Term → List Term
  | s => []
  | f ⬝ z => word z ++ [f]

theorem Cuts.self (t) : Cuts t (word t) := by
  induction t with
  | s => exact .base
  | app _ _ _ ih => exact .app ih (.leaf (.refl _))

theorem Cuts.back_step {t u l} (h : Step t u) (q : Cuts u l) : Cuts t l := by
  induction h generalizing l with
  | root x y z =>
    cases q with
    | app j k =>
      cases j with
      | app a b =>
        rw [List.append_assoc]
        exact .app a (.node (.two _ _) b k)
  | left _ p _ =>
    cases q with
    | app j k => exact .app j (k.change (Red.single p).join.symm (.refl _))
  | right _ p ih =>
    cases q with
    | app j k => exact .app (ih j) (k.change (.refl _) (Red.single p).join.symm)

theorem Cuts.of_red {t u} (p : Red t u) : Cuts t (word u) := by
  induction p with
  | refl => exact .self _
  | cons h _ ih => exact .back_step h ih

theorem Cuts.align {t u v} (p : Cuts t u) (q : Cuts t v)
    {a b} (e : u ++ a = v ++ b) : u = v ∧ a = b := by
  induction p generalizing v a b with
  | base => cases q; exact ⟨rfl,e⟩
  | app _ k ih =>
    cases q with
    | app j h =>
      rw [List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,m⟩ := ih j e
      obtain ⟨rfl,n⟩ := k.align h m
      exact ⟨rfl,n⟩

theorem noWordExtension {t u v} (p : Red t u) (q : Red t v) {a}
    (h : word u ++ a = word v) : a = [] :=
  ((Cuts.of_red p).align (Cuts.of_red q) (h.trans (List.append_nil _).symm)).2

end Starling
