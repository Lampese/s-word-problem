import SC.Route

namespace Starling
namespace Ray

theorem Bad.rotate_ne {t b z} (p : Bad (t ⬝ z)) (e : Eval t (s ⬝ Jₛ ⬝ b))
    (w : Wide z) (hs : b ≠ s) (hi : b ≠ Iₛ) : False := by
  by_cases hb : Wide b
  · exact (p.rotate e).three hb w ((w.up _).up _)
  have tb : Tower b := Classical.byContradiction hb
  cases tb with
  | base => contradiction
  | succ tb =>
    cases tb with
    | base => contradiction
    | succ tb =>
      cases tb with
      | base => exact ((p.rotate e).turn (.two _ _)).three w (w.up _) (((w.up _).up _).up _)
      | succ => exact (p.rotate e).high w ((w.up _).up _)

/-- If x is wide and z is not S, then x z can only act by the shift
operation when applied to a wide argument of an exceptional pair. -/
theorem Bad.forced {x z u} (p : Bad (x ⬝ z ⬝ u)) (hx : Wide x) (nz : z ≠ s) (w : Wide u) :
    ∃ b, Eval (x ⬝ z) (s ⬝ Iₛ ⬝ b) := by
  rcases p.top with ⟨_,eq,_⟩ | ⟨a,b,e⟩
  · cases eq; exact (hx .base).elim
  by_cases h : Wide a
  · exact ((p.fork e).three h w (w.up _)).elim
  have t : Tower a := Classical.byContradiction h
  rcases e.has_last _ _ rfl _ _ rfl with ⟨rfl,_⟩ | ⟨r,rfl,_,le⟩
  · exact (hx (.succ t)).elim
  cases t with
  | base =>
    cases z with
    | s => contradiction
    | app f g =>
      have := size_pos f
      have := size_pos g
      simp only [size] at le
      omega
  | succ t =>
    cases t with
    | base => exact ⟨_,e⟩
    | succ t =>
      cases t with
      | base => exact (p.rotate_ne e w (by simp) (by simp [Iₛ])).elim
      | succ => exact ((p.fork e).high w (w.up _)).elim

theorem Bad.cold_app {x z} (p : Bad (x ⬝ z)) (hx : Wide x) (nz : z ≠ s) :
    Cold (x ⬝ z) := by
  have w := wide_of_ne hx.ne z
  by_cases d : Inert (x ⬝ z)
  · exact d.cold w
  have k : ∃ u, Wide u ∧ Bad (x ⬝ z ⬝ u) := by
    apply Classical.byContradiction
    exact fun h => d fun v q => h ⟨_,v,q⟩
  obtain ⟨_,v,q⟩ := k
  obtain ⟨_,e⟩ := q.forced hx nz v
  exact Shift.cold (fun _ f => f.turn e) w (p.tail e).wide

theorem Bad.lower {g z x y} (p : Bad (g ⬝ z)) (e : Eval g (s ⬝ x ⬝ y)) (ny : y ≠ s) :
    Bad (y ⬝ z) :=
  wide_right (wide_of_ne ny _) _ (p.fork e)

theorem Bad.narrow {g z x y} (p : Bad (g ⬝ z)) (e : Eval g (s ⬝ x ⬝ y)) (ny : y ≠ s)
    (t : Tower z) (nz : z ≠ s) : Tower x := by
  have q := p.lower e ny
  have wy : Wide y := fun h => (tower_bad h q).wide t
  apply Classical.byContradiction
  intro hx
  obtain ⟨_,f⟩ := (p.fork e).forced hx nz q.wide
  exact (q.cold_app wy nz).1 _ ((p.fork e).turn f)

/-- A permanent SS at the bottom of the right spine. -/
def Low : Term → Prop
  | s => False
  | a ⬝ s => a = s
  | _ ⬝ (b ⬝ c) => Low (b ⬝ c)

theorem Low.up {t} (h : Low t) (f) : Low (f ⬝ t) := by
  cases t with
  | s => exact False.elim h
  | app => exact h

theorem Low.eval {t u} (l : Low t) (e : Eval t u) : Low u := by
  induction e with
  | zero | one | two => exact l
  | @push f a b z u p q _ ih =>
    cases z with
    | s =>
      change f = s at l
      subst f
      cases p
    | app i j => exact ih (((show Low (i ⬝ j) from l).up b).up (a ⬝ (i ⬝ j)))

theorem Low.tail {t x y} (l : Low t) (e : Eval t (s ⬝ x ⬝ y)) : Low y := by
  have k := l.eval e
  cases y with
  | s => cases (show s ⬝ x = s from k)
  | app => exact k

theorem Low.ne {t} (h : Low t) : t ≠ s := by rintro rfl; exact h

theorem tower_low {z} (t : Tower z) (nz : z ≠ s) : Low z := by
  cases t with
  | base => contradiction
  | @succ a r =>
    by_cases h : a = s
    · subst a; exact (rfl : s = s)
    · exact (tower_low r h).up _
termination_by size z
decreasing_by simp_all [size]

theorem low_case (g) {z} (t : Tower z) (nz : z ≠ s) : Low g → ¬ Bad (g ⬝ z) := by
  induction g using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h g ih =>
    intro l p
    rcases p.top with ⟨_,_,b⟩ | ⟨x,y,e⟩
    · exact b.wide t
    have d := l.tail e
    exact ih _ (.step e (p.narrow e d.ne t nz)) d (p.lower e d.ne)

theorem tall_case (g) {z} (t : Tower z) (nz : z ≠ s) : ¬ Bad (g ⬝ z) := by
  induction g using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h g ih =>
    intro p
    rcases p.top with ⟨_,_,b⟩ | ⟨x,y,e⟩
    · exact b.wide t
    by_cases ny : y = s
    · subst y
      exact low_case _ (.succ t) (by simp) ((tower_low t nz).up _) (p.fork e)
    exact ih _ (.step e (p.narrow e ny t nz)) (p.lower e ny)

theorem G_s_inert (m) : Inert (G m ⬝ s) := by
  induction m with
  | zero =>
    intro u v p
    have e : Eval (G 0 ⬝ s) (s ⬝ (Iₛ ⬝ s) ⬝ (s ⬝ (Iₛ ⬝ s))) :=
      .push (.two _ _) (.push (.two _ _) (.two _ _))
    exact (p.fork e).three no_tower_two v (v.up _)
  | succ m ih =>
    intro u v p
    exact ih v (p.peel (.push (.two _ _) (.two _ _)))

theorem seed_s (m n) : ¬ Bad (Z m n ⬝ s) := by
  intro p
  cases m with
  | zero => exact G_s_inert _ (wide_of_ne (by simp [Z]) _) (p.fork (z_zero n))
  | succ m => exact G_s_inert _ (wide_of_ne (by simp [Z]) _) (p.fork (z_succ m n))

theorem base_case {g} (r : Settles g) : ¬ Bad (g ⬝ s) := by
  induction r with
  | seed m n => exact seed_s m n
  | stop k =>
    intro p
    rcases p.top with ⟨_,_,b⟩ | ⟨_,_,e⟩
    · exact b.wide .base
    · exact k _ _ e
  | @more t x y e _ ih =>
    intro p
    by_cases h : y = s
    · subst y; exact tall_case _ (.succ .base) (by simp) (p.fork e)
    · exact ih (p.lower e h)

end Ray

/-- Each deterministic second-argument ray either stops or reaches a literal
Zachos pair. In particular there are no other infinite behaviours. -/
theorem settles (t : Term) : Settles t := by
  induction t with
  | s => exact .stop (by intros _ _ p; cases p)
  | app f z a b =>
    apply Classical.byContradiction
    intro p
    by_cases w : Wide z
    · exact Ray.wide_right w f p b
    by_cases h : z = s
    · subst z; exact Ray.base_case a p
    · exact Ray.tall_case _ (Classical.byContradiction w) h p

end Starling
