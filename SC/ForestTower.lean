import SC.ForestWide

/-! Closure under a tower on the right, using the second-argument ray theorem. -/
namespace Starling.BT
open Starling.Ray

theorem lowTwo {x} (l : Low x) (q : TwoS x) : ∃ b, x = Iₛ ⬝ b ∧ Low b := by
  cases x with
  | s => obtain ⟨_,p⟩ := q; cases p
  | app f z =>
    rcases twoS_app.mp q with rfl | ⟨rfl,p⟩
    · exact ⟨_,rfl,l.tail (.two _ _)⟩
    · have h : f = s := l
      subst f
      obtain ⟨_,p⟩ := p; cases p

theorem lowCases {x u} (d : Low x) (t : Tower u) (k : Ready (x ⬝ u)) :
    Tower x ∨ ∃ b, x = Iₛ ⬝ b ∧ Low b := by
  rcases (ready_tower t).mp k with (h|q) | ⟨a,rfl,_⟩
  · exact .inl h
  · exact .inr (lowTwo d q)
  · cases (show s ⬝ a = s from d)

theorem lowWide {x u v} (d : Low x) (t : Tower u) (w : Wide v) (q : Tame v) :
    Tame (x ⬝ u ⬝ v) := by
  by_cases k : Ready (x ⬝ u)
  · rcases lowCases d t k with h | ⟨b,rfl,l⟩
    · exact wideRight (towerApp h (towerForm t).tame) q w
    have r := lowWide l t w q
    have z := wide_of_ne l.ne u
    have p := dullRight q r (w.up _) (productDull z w)
    exact (combine t w q r p).back ((Red.single (.root s b u)).left _)
  exact (Form.dead (fun p => k ((has_wide w).mp p))).tame
termination_by size x
decreasing_by subst x; simp [size]

/-- At a Zachos pair followed by a tall tower the immediate successor
of the pair becomes opaque, so it need never be opened. -/
theorem zDull (m n u) : Dull (Z m n ⬝ u) := by
  have zh : ∃ k i j, Eval (Z m n) (s ⬝ G k ⬝ Z i j) := by
    cases m with
    | zero => exact ⟨_,_,_,z_zero _⟩
    | succ => exact ⟨_,_,_,z_succ _ _⟩
  obtain ⟨k,i,j,e⟩ := zh
  intro v w
  apply deadBack (((e.red.left _).trans (.single (.root _ _ _))).left _)
  exact productDull (wide_of_ne (G_wide k).ne _) (wide_of_ne (by simp [Z]) _) w

theorem gQuiet (k) {u v} (t : Tall u) (w : Wide v) (d : Dull v) :
    Tame (G k ⬝ u ⬝ v) := by
  induction k with
  | zero =>
    apply Form.tame
    apply Form.dead
    rw [has_wide w]
    intro h
    rcases lowCases (gChain 0).low t.1 h with p | ⟨b,e,_⟩
    · exact G_wide 0 p
    · cases e
  | succ k ih =>
    apply Tame.back _ ((Red.single (.root s (G k) u)).left _)
    obtain ⟨t,nu⟩ := t
    cases t with
    | base => contradiction
    | @succ x t =>
      apply Tame.root
      have z := w.up (G k ⬝ (s ⬝ x))
      exact shuttle t z ih (d.tame z) (productDull (wide_of_ne (G_wide _).ne _) w)
        (productDull w z)

theorem zTower (m n) {u} (t : Tower u) : Tame (Z m n ⬝ u) := by
  by_cases h : u = s
  · subst u; exact (Form.extra m n).tame
  have zh : ∃ k i j, Eval (Z m n) (s ⬝ G k ⬝ Z i j) := by
    cases m with
    | zero => exact ⟨_,_,_,z_zero _⟩
    | succ => exact ⟨_,_,_,z_succ _ _⟩
  obtain ⟨k,i,j,e⟩ := zh
  exact (gQuiet k ⟨t,h⟩ (wide_of_ne (by simp [Z]) _) (zDull i j _)).back
    ((e.red.left _).trans (.single (.root _ _ _)))

/-- Above a solved suffix, all left operands are Low (end in S S). -/
inductive Linked (u : Term) : Term → Prop where
  | start {z} : Low z → Tame (z ⬝ u) → Linked u z
  | up {g z} : Low g → Linked u z → Linked u (g ⬝ z)

theorem Linked.low {u z} (l : Linked u z) : Low z := by
  induction l with
  | start d => exact d
  | up _ _ ih => exact ih.up _

theorem transfer {t a b} (e : Eval t (s ⬝ a ⬝ b)) {u}
    (l : Linked u t) : Tame (t ⬝ u) ∨ (a = s ∨ Low a) ∧ Linked u b := by
  suffices ∀ {t h}, Eval t h → Linked u t → ∀ a b, h = s ⬝ a ⬝ b →
      Tame (t ⬝ u) ∨ (a = s ∨ Low a) ∧ Linked u b from this e l _ _ rfl
  clear l e
  intro t h r
  induction r with
  | zero | one => intro _ _ _ e; cases e
  | two x y =>
    rintro k _ _ e
    cases e
    cases k with
    | start _ q => exact .inl q
    | up d l =>
      right
      exact ⟨by cases x with
        | s => exact .inl rfl
        | app => exact .inr d, l⟩
  | @push f x y z _ p q _ ih =>
    intro k a b eq
    cases k with
    | start _ q => exact .inl q
    | up d l =>
      rcases ih (.up (l.low.up x) (.up (d.tail p) l)) a b eq with k|k
      · exact .inl (k.back (((p.red.left _).trans (.single (.root _ _ _))).left _))
      exact .inr k

theorem linkedTower {u t} (p : Tower u) (d : Linked u t) : Tame (t ⬝ u) := by
  induction settles t with
  | seed m n => exact zTower _ _ p
  | @stop t k =>
    cases d with
    | start _ r => exact r
    | @up f z h l =>
      by_cases a : HasHead (f ⬝ z)
      · obtain ⟨_,e⟩ := a
        obtain ⟨_,_,rfl⟩ := e.two_of_app _ _ rfl h.ne
        exact (k _ _ e).elim
      exact (Form.dead (none_app a _)).tame
  | @more t a b e _ ih =>
    rcases transfer e d with k | ⟨h,l⟩
    · exact k
    have q := ih l
    have w := wide_of_ne l.low.ne u
    apply Tame.back _ ((e.red.left _).trans (.single (.root _ _ _)))
    rcases h with rfl|h
    · exact (towerForm p).tame.two q
    exact lowWide h p w q

theorem chainTower {u g} (p : Tower u) (d : Chain g) : Tame (g ⬝ u) := by
  induction d with
  | base x y =>
    exact linkedTower p (.up (tower_low (.succ x.1) (by simp))
      (.start (tower_low y.1 y.2) (towerApp y.1 (towerForm p).tame)))
  | more x y ih =>
    exact linkedTower p (.up (tower_low (.succ x) (by simp)) (.start y.low ih))

theorem chainPairTower {a b u} (p : Chain a) (q : Chain b) (t : Tower u) :
    Tame (a ⬝ b ⬝ u) :=
  linkedTower t (.up p.low (.start q.low (chainTower t q)))

theorem pairPush {x y u} (_t : Tower u) (ny : y ≠ s)
    (p : Tame (x ⬝ u)) (q : Tame (y ⬝ u)) : Tame (s ⬝ x ⬝ y ⬝ u) :=
  (wideRight p q (wide_of_ne ny _)).root

theorem doubleTower {f} (d : Form f) {u} (t : Tall u) :
    Tame (f ⬝ u) ∧ ∀ v, Tall v → Tame (f ⬝ u ⬝ v) := by
  suffices ∀ u, Tall u → Tame (f ⬝ u) ∧ ∀ v, Tall v → Tame (f ⬝ u ⬝ v)
    from this _ t
  clear t u
  induction d with
  | dead h =>
    exact fun _ _ => ⟨(Form.dead (none_app h _)).tame,
      fun _ _ => (Form.dead (none_app (none_app h _) _)).tame⟩
  | zero =>
    exact fun _ u => ⟨(towerForm u.1).tame.one,
      fun _ v => (towerForm u.1).tame.two (towerForm v.1).tame⟩
  | one x ih =>
    intro u t
    exact ⟨x.tame.two (towerForm t.1).tame,
      fun _ v => pairPush v.1 t.2 (ih _ v).1 (towerApp t.1 (towerForm v.1).tame)⟩
  | @two x y _ _ ih ik =>
    intro u t
    constructor
    · by_cases h : y = s
      · subst y
        exact ((ih u t).2 _ ⟨.succ t.1,by simp⟩).root
      exact pairPush t.1 h (ih _ t).1 (ik _ t).1
    intro v r
    have low := tower_low t.1 t.2
    exact (linkedTower r.1 (.up (low.up x) (.start (low.up y) ((ik u t).2 v r)))).back
      ((Red.single (.root x y u)).left v)
  | @pair x y p q =>
    intro u t
    refine ⟨chainPairTower p q t.1,fun v r => ?_⟩
    exact linkedTower r.1 (.up (q.low.up x)
      (.start (tower_low t.1 t.2) (towerApp t.1 (towerForm r.1).tame)))
  | extra i j =>
    exact fun _ _ => ⟨(Form.dead (extra_dead i j _)).tame,
      fun _ _ => (Form.dead (none_app (extra_dead i j _) _)).tame⟩

theorem tallRight {f u} (h : Tame f) (p : Tall u) : Tame (f ⬝ u) := by
  obtain ⟨_,r,q⟩ := h
  exact (doubleTower q p).1.back (r.left u)

theorem baseRight {f} (p : Form f) : Tame (f ⬝ s) := by
  induction p with
  | dead h => exact (Form.dead (none_app h _)).tame
  | zero => exact Form.zero.tame.one
  | one x => exact x.tame.two Form.zero.tame
  | @two x y _ _ a b =>
    by_cases h : y = s
    · subst y
      exact (tallRight a ⟨.succ .base,by simp⟩).root
    exact pairPush .base h a b
  | pair h k => exact chainPairTower h k .base
  | extra i j => exact (Form.dead (extra_dead i j _)).tame

/-- Every closed S term has a reduct in the finite grammar. -/
theorem forest (t) : Tame t := by
  induction t with
  | s => exact Form.zero.tame
  | app f z a b =>
    by_cases h : Tower z
    · by_cases k : z = s
      · subst z
        obtain ⟨_,r,p⟩ := a
        exact (baseRight p).back (r.left _)
      exact tallRight a ⟨h,k⟩
    exact wideRight a b h

end Starling.BT
