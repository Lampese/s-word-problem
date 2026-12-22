import SC.Forest

/-! Closure of the finite presentations under a wide right operand. -/
namespace Starling.BT

/-- While peeling a tower the two operands evolve by (u,v) ↦ (v,u v).
Once v and u v are dull, every later term in the sequence has no head form. -/
theorem shuttle {a u v} (h : Tower a) (w : Wide v)
    (t : Tame v) (q : Tame (u ⬝ v)) (d : Dull v) (e : Dull (u ⬝ v)) :
    Tame (s ⬝ a ⬝ u ⬝ v) := by
  induction h generalizing u v with
  | base => exact (t.two q).root
  | succ _ ih =>
    exact (ih (w.up _) q (d.tame (w.up _)) e (productDull w (w.up _))).root

theorem fib {a u v} (h : Tower a) (w : Wide v) (t : Tame v) (q : Tame (u ⬝ v))
    (p : Tame (v ⬝ (u ⬝ v))) (l : Tame (u ⬝ v ⬝ (v ⬝ (u ⬝ v)))) :
    Tame (s ⬝ a ⬝ u ⬝ v) := by
  cases h with
  | base => exact (t.two q).root
  | succ h =>
    apply Tame.root
    cases h with
    | base => exact (q.two p).root
    | succ h =>
      have x := w.up u
      have y := x.up v
      exact (shuttle h y p l (productDull w x) (productDull x y)).root

theorem dullApply {b v} (q : Tame v) (w : Wide v) (d : Dull v)
    (k : Tame (b ⬝ v)) (a) (ha : Tower a) : Tame (s ⬝ a ⬝ b ⬝ v) := by
  have x := w.up b
  have y := x.up v
  have p := d.tame x
  apply fib ha w q k p
  by_cases t : Tower b
  · cases t with
    | base => exact q.two p
    | succ h => exact shuttle h y p (d.tame y) (productDull w x) (productDull w y)
  exact (productDull t w).tame y

theorem dullRight {g v} (f : Tame g) (q : Tame v) (w : Wide v) (d : Dull v) :
    Tame (g ⬝ v) := by
  obtain ⟨_,r,f⟩ := f
  apply Tame.back _ (r.left v)
  clear r
  induction f with
  | dead e => exact (deadDull e).tame w
  | zero => exact q.one
  | one a => exact a.tame.two q
  | @two a b _ _ _ ih =>
    by_cases h : Tower a
    · exact dullApply q w d ih a h
    exact ((productDull h w).tame (w.up _)).root
  | pair a b => exact (productDull a.wide b.wide).tame w
  | extra i j => exact (Form.dead (extra_dead i j _)).tame

theorem combine {a u v} (h : Tower a) (w : Wide v) (t : Tame v)
    (q : Tame (u ⬝ v)) (p : Tame (v ⬝ (u ⬝ v))) : Tame (s ⬝ a ⬝ u ⬝ v) :=
  fib h w t q p (dullRight q p ((w.up _).up _) (productDull w (w.up _)))

theorem rightSingle {g z} (f : Tame g) (q : Tame z) (w : Wide z) : Tame (g ⬝ (s ⬝ z)) := by
  obtain ⟨_,r,f⟩ := f
  apply Tame.back _ (r.left _)
  clear r
  have x := w.up s
  induction f with
  | dead e => exact (deadDull e).tame x
  | zero => exact q.one.one
  | one a => exact a.tame.two q.one
  | @two a b _ _ _ ih =>
    by_cases h : Tower a
    · exact combine h x q.one ih (q.two ih)
    exact ((productDull h x).tame (x.up _)).root
  | pair a b => exact (productDull a.wide b.wide).tame x
  | extra i j => exact (Form.dead (extra_dead i j _)).tame

/-- Any failure has a chain as its left input and forces a diagonal
failure on the right input, with a nontrivial tower as multiplier. -/
theorem escape {g z} (f : Form g) (q : Tame z) (w : Wide z) (bad : ¬Tame (g ⬝ z)) :
    Chain g ∧ ∃ c, Tall c ∧ ¬Tame (z ⬝ (c ⬝ z)) := by
  induction f with
  | dead e => exact (bad ((deadDull e).tame w)).elim
  | zero => exact (bad q.one).elim
  | one a => exact (bad (a.tame.two q)).elim
  | pair a b => exact (bad ((productDull a.wide b.wide).tame w)).elim
  | extra i j => exact (bad (Form.dead (extra_dead i j _)).tame).elim
  | @two a b _ _ _ ih =>
    have ta : Tower a := Classical.byContradiction fun h =>
      bad ((productDull h w).tame (w.up _)).root
    by_cases r : Tame (b ⬝ z)
    · have h : ¬Tame (z ⬝ (b ⬝ z)) := fun p => bad (combine ta w q r p)
      have tb : Tower b := Classical.byContradiction fun x =>
        h (dullRight q r (w.up _) (productDull x w))
      have nb : b ≠ s := by rintro rfl; exact h (rightSingle q q w)
      have na : a ≠ s := by rintro rfl; exact bad (q.two r).root
      exact ⟨.base ⟨ta,na⟩ ⟨tb,nb⟩,b,⟨tb,nb⟩,h⟩
    obtain ⟨h,k⟩ := ih r
    exact ⟨.more ta h,k⟩

theorem wideApply {g z} (f : Form g) (q : Form z) (w : Wide z) : Tame (g ⬝ z) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,c,t,k⟩ := escape f q.tame w bad
  have y := (escape q (towerApp t.1 q.tame) (w.up _) k).1
  exact bad (Form.pair p y).tame

theorem wideRight {g z} (f : Tame g) (q : Tame z) (w : Wide z) : Tame (g ⬝ z) := by
  obtain ⟨_,r,a⟩ := f
  obtain ⟨_,u,b⟩ := q
  exact (wideApply a b (wide_red w u)).back (r.app u)

end Starling.BT
