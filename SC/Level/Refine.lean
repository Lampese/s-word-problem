import SC.Level.Align

/-! A single refinement of a congruence and the formula for its
restriction to corresponding products. -/
namespace Starling.Level
open BT Trail

def Next (R : Rel) (a b) := Match R (spine a) (spine b)

variable {R : Rel} [Frame R] {a b c d f g x y z w : Term} {l r : Trail}

theorem Leaves.wrap (p : Leaves R f z l) (h : R z w) :
    R (f ⬝ z) (Starling.wrap (l.map Prod.fst) w) := by
  induction p generalizing w with
  | one i _ => exact Frame.app i h
  | two e _ _ left right =>
    rw [List.map_append,wrap_append]
    exact Frame.trans (Frame.incl (Jump.root e).red.join) (right (left h))

theorem Forest.wrap (p : Forest R l r) (q : Covers l z a) (h : R z w) :
    R a (Starling.wrap (r.map Prod.fst) w) := by
  induction p generalizing z w with
  | nil => cases q with | stop j => exact Frame.trans (Frame.incl j.symm) h
  | cons i _ ih =>
    cases q with
    | step j k =>
      rw [List.map_append,wrap_append]
      exact ih k (i.wrap (Frame.trans (Frame.incl j.symm) h))

namespace Next

theorem down (p : Next R a b) : R a b := by
  obtain ⟨_,i,j⟩ := p
  exact Frame.trans (i.wrap (covered _) (Frame.refl _))
    (Frame.sym (j.wrap (covered _) (Frame.refl _)))

theorem refl (a) : Next R a a := Match.refl _
omit [Frame R] in
theorem symm (p : Next R a b) : Next R b a := Match.sym p
theorem trans (p : Next R a b) (q : Next R b c) : Next R a c := Match.trans p q

theorem mul (p : R a b) (q : Next R z w) : Next R (a ⬝ z) (b ⬝ w) :=
  Match.append q (Match.edge p q.down)

theorem factor (p : Same f g) (q : Same z w) :
    Next R (f ⬝ z) (g ⬝ w) ↔ R f g ∧ Next R z w := by
  refine ⟨fun m => ?_,fun k => mul k.1 k.2⟩
  have d := Match.top m p q
  exact ⟨d.1,d.2.2⟩

theorem step (h : Step a b) : Next R a b := by
  induction h with
  | root x y z =>
    simp only [Next,spine,List.append_assoc,List.singleton_append]
    exact Match.append (Match.refl _) (Match.step (.two _ _) _)
  | left _ _ i => exact mul i.down (refl _)
  | right _ _ i => exact mul (Frame.refl _) i

theorem red (h : Red a b) : Next R a b := by
  induction h with
  | refl => exact refl _
  | cons h _ i => exact (step h).trans i

theorem incl (j : Join a b) : Next R a b := by
  obtain ⟨_,i,k⟩ := j
  exact (red i).trans (red k).symm

theorem two (p : Same f g) (e : Eval f (s ⬝ x ⬝ y)) (i : Eval g (s ⬝ a ⬝ b)) :
    Next R f g ↔ R x a ∧ Next R y b := by
  have t := p.parts e i
  have r : Next R f (s ⬝ x ⬝ y) := red e.red
  have u : Next R g (s ⬝ a ⬝ b) := red i.red
  constructor
  · intro j
    have d := (factor ((Same.refl _).mul t.1) t.2).mp (r.symm.trans (j.trans u))
    exact ⟨Frame.unit d.1,d.2⟩
  rintro ⟨k,l⟩
  exact r.trans ((mul (Frame.app (Frame.refl _) k) l).trans u.symm)

end Next

instance nextFrame : Frame (Next R) where
  incl := Next.incl
  trans := Next.trans
  sym := Next.symm
  app p q := Next.mul p.down q
  same p := Frame.same p.down
  unit p := by
    obtain ⟨_,e,j⟩ := (Frame.same p.down).one
    cases e
    exact ((Next.factor (.refl _) j).mp p).2
  fork h k e r := by
    rw [Next.two h e r, Next.factor (h.parts e r).1 (Frame.same k.down)]
    exact ⟨fun l => ⟨l.2,l.1,k⟩,fun l => ⟨l.2.1,l.1⟩⟩

def At : Nat → Rel
  | 0 => Same
  | n+1 => Next (At n)

instance atFrame (n) : Frame (At n) := by
  induction n with
  | zero => exact sameFrame
  | succ n ih => exact @nextFrame (At n) ih

theorem down {n} (p : At (n+1) a b) : At n a b := Next.down p

theorem weak {m n} (p : At n a b) (h : m ≤ n) : At m a b := by
  induction h with
  | refl => exact p
  | step _ i => exact i (down p)

theorem mul {n} (p : At n f g) (q : At (n+1) z w) :
    At (n+1) (f ⬝ z) (g ⬝ w) := Next.mul p q

theorem factor (n) (p : Same f g) (q : Same z w) :
    At (n+1) (f ⬝ z) (g ⬝ w) ↔ At n f g ∧ At (n+1) z w := Next.factor p q

def Limit (a b) := ∀ n, At n a b

instance limitFrame : Frame Limit where
  incl j := fun _ => Frame.incl j
  trans p q := fun n => Frame.trans (p n) (q n)
  sym p := fun n => Frame.sym (p n)
  app p q := fun n => Frame.app (p n) (q n)
  same p := p 0
  unit p := fun n => Frame.unit (p n)
  fork h k e r :=
    ⟨fun p => ⟨fun n => ((Frame.fork h (k n) e r).mp (p n)).1,
      fun n => ((Frame.fork h (k n) e r).mp (p n)).2⟩,
      fun l n => (Frame.fork h (k n) e r).mpr ⟨l.1 n,l.2 n⟩⟩

theorem Limit.factor (p : Same f g) (q : Same z w) :
    Limit (f ⬝ z) (g ⬝ w) ↔ Limit f g ∧ Limit z w :=
  ⟨fun h => ⟨fun n => ((Level.factor n p q).mp (h (n+1))).1,
    fun n => down (((Level.factor n p q).mp (h (n+1))).2)⟩,fun l => Frame.app l.1 l.2⟩

end Starling.Level
