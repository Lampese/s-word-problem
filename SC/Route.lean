import SC.Ray

namespace Starling.Ray

def Pass (g : Term) := ∀ {z}, Wide z → Bad (g ⬝ z) → Bad z
def Shift (g b : Term) := ∀ {z}, Wide z → Bad (g ⬝ z) → Bad (z ⬝ (b ⬝ z))
def Double (g : Term) := ∀ {z}, Wide z → Bad (g ⬝ z) → Bad (z ⬝ (z ⬝ (Iₛ ⬝ z)))

abbrev Before := Relation.TransGen TowerDown

theorem before_wf : WellFounded Before :=
  (show WellFounded TowerDown from ⟨towerDown_acc⟩).transGen

inductive Route (g : Term) : Prop where
  | pass : Pass g → Route g
  | shift {b} : Shift g b → (b = s ∨ Before b g) → (b = Iₛ → ∃ n, g = G n) → Route g
  | double : Double g → Route g

theorem routeS {g b} (e : Eval g (s ⬝ s ⬝ b)) (r : Route b) : Route g := by
  cases r with
  | pass h => exact .pass fun w p => h w (p.peel e)
  | double h => exact .double fun w p => h w (p.peel e)
  | shift h d k =>
    refine .shift (fun w p => h w (p.peel e)) (d.imp_right fun l => .tail l (.step e .base)) ?_
    intro eq
    obtain ⟨n,rfl⟩ := k eq
    exact ⟨_,G_succ_inv e⟩

theorem Bad.rotate {g b z} (p : Bad (g ⬝ z)) (e : Eval g (s ⬝ Jₛ ⬝ b)) :
    Bad (b ⬝ z ⬝ (z ⬝ (b ⬝ z))) :=
  (p.fork e).turn (.two _ _)

theorem routeJ {g b} (e : Eval g (s ⬝ Jₛ ⬝ b)) : Route g := by
  by_cases hb : Wide b
  · exact .pass fun w p => ((p.rotate e).three hb w ((w.up _).up _)).elim
  have t : Tower b := Classical.byContradiction hb
  cases t with
  | base =>
    exact .shift (b := s) (fun _ p => (p.rotate e).drop) (.inl rfl) (by simp [Iₛ])
  | @succ b tb =>
    cases tb with
    | base => exact .double fun _ p => (p.rotate e).peel (.two _ _)
    | @succ d td =>
      cases td with
      | base =>
        refine .pass fun w p => ?_
        have h := (p.rotate e).turn (.two _ _)
        exact (h.three w (w.up _) (((w.up _).up _).up _)).elim
      | succ => exact .pass fun w p => ((p.rotate e).high w ((w.up _).up _)).elim

theorem route (g) : Route g := by
  induction g using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h g ih =>
    by_cases h : ∃ a b, Eval g (s ⬝ a ⬝ b)
    · obtain ⟨a,b,e⟩ := h
      by_cases ha : Wide a
      · exact .pass fun w p => ((p.fork e).three ha w (w.up _)).elim
      have t : Tower a := Classical.byContradiction ha
      cases t with
      | base => exact routeS e (ih _ (.step e .base))
      | succ t =>
        cases t with
        | base =>
          exact .shift (b := b) (fun _ p => p.turn e)
            (.inr (.single (.step e (.succ .base))))
            (fun he => by subst b; exact ⟨0,G_zero_inv e⟩)
        | succ t =>
          cases t with
          | base => exact routeJ e
          | succ => exact .pass fun w p => ((p.fork e).high w (w.up _)).elim
    · refine .pass fun w p => ?_
      rcases p.top with ⟨_,_,r⟩ | k
      · exact r
      · exact (h k).elim

/-- S z can never be the right argument of an exceptional pair, even if z
itself has no head form. -/
theorem single_right {z} (w : Wide z) (g) : ¬ Bad (g ⬝ (s ⬝ z)) := by
  induction g using before_wf.induction with
  | h g ih =>
    intro p
    have wz := w.up s
    cases route g with
    | pass k => exact (k wz p).noS
    | double k => exact (k wz p).drop.drop.drop.noS
    | @shift b k d _ =>
      have q := (k wz p).drop
      rcases d with rfl | l
      · exact q.noS
      · exact ih _ l q

def Inert (z) := ∀ {v}, Wide v → Bad (z ⬝ v) → False

/-- Every product of two wide terms is inert on wide arguments. -/
theorem inert_pair {a b} (x : Wide a) (y : Wide b) : Inert (a ⬝ b) :=
  fun w p => p.three x y w

theorem inert_right {g z} (w : Wide z) (d : Inert z) (p : Bad (g ⬝ z)) : Bad z := by
  cases route g with
  | pass k => exact k w p
  | shift k => exact (d (w.up _) (k w p)).elim
  | double k => exact (d ((w.up _).up _) (k w p)).elim

def Hard (t) := ∀ {u}, Wide u → Inert u → Bad (t ⬝ u) → False

theorem high_inert {t z} (w : Wide z) (v : Wide t) (d : Hard t) (b) :
    ¬Bad (b ⬝ t ⬝ (z ⬝ (b ⬝ t))) := by
  intro p
  have w' := v.up b
  have u := w'.up z
  have k : Inert (z ⬝ (b ⬝ t)) := inert_pair w w'
  by_cases hb : Wide b
  · exact p.three hb v u
  have tb : Tower b := Classical.byContradiction hb
  cases tb with
  | base => exact single_right v _ p.drop
  | succ tb =>
    cases tb with
    | base => exact d u k (p.peel (.two _ _))
    | succ tb =>
      cases tb with
      | base => exact k (u.up _) (p.turn (.two _ _))
      | succ => exact p.high v u

def Cold (z) := (∀ b, ¬ Bad (z ⬝ (b ⬝ z))) ∧ ¬ Bad (z ⬝ (z ⬝ (Iₛ ⬝ z)))

theorem Inert.cold {z} (d : Inert z) (v : Wide z) : Cold z :=
  ⟨fun _ p => d (v.up _) p, fun p => d ((v.up _).up _) p⟩

theorem Shift.hard {z b} (r : Shift z b) : Hard z :=
  fun w d p => d (w.up _) (r w p)

theorem Double.hard {z} (r : Double z) : Hard z :=
  fun w d p => d ((w.up _).up _) (r w p)

theorem Shift.cold {z b} (r : Shift z b) (w : Wide z) (v : Wide b) : Cold z := by
  constructor
  · intro l p
    exact high_inert v w r.hard l (r (w.up _) p)
  · intro p
    exact r.hard ((w.up _).up _) (inert_pair w (w.up _)) p

theorem cold_right {g z} (w : Wide z) (d : Cold z) (p : Bad (g ⬝ z)) : Bad z := by
  cases route g with
  | pass k => exact k w p
  | shift k => exact (d.1 _ (k w p)).elim
  | double k => exact (d.2 (k w p)).elim

theorem cold_high {b z} (w : Wide z) (t : Tower b) (a : b ≠ s) (i : b ≠ Iₛ) :
    Cold (b ⬝ z) := by
  cases t with
  | base => contradiction
  | succ t =>
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base =>
        exact Shift.cold (b := z) (fun _ p => p.turn (.two _ _)) (w.up _) w
      | succ =>
        exact Inert.cold (fun v p => p.high w v) (w.up _)

theorem tower_bad {b z} (t : Tower b) (h : Bad (b ⬝ z)) : Bad z := by
  cases t with
  | base => exact h.noS.elim
  | succ => exact h.drop

/-- The diagonal case. The one exceptional shift is exactly G_m (G_{m+1}). -/
theorem diagonal {z} (w : Wide z) (p : Bad (z ⬝ (Iₛ ⬝ z))) : Bad z := by
  have v := w.up Iₛ
  cases route z with
  | pass h => exact (h v p).drop
  | double h =>
    have r := (h v p).peel (.two _ _)
    exact (h.hard ((v.up _).up _) (inert_pair v (v.up _)) r).elim
  | @shift b h _ k =>
    have q := (h v p).peel (.two _ _)
    by_cases hb : Wide b
    · exact (h.hard (v.up _) (inert_pair hb v) q).elim
    by_cases hs : b = s
    · subst b; exact (single_right v _ q).elim
    by_cases he : b = Iₛ
    · obtain ⟨n,rfl⟩ := k he
      exact (p (.seed n (n+1))).elim
    have d := cold_high v (Classical.byContradiction hb) hs he
    exact (d.1 _ (h (v.up _) q)).elim

theorem wide_right {z} (w : Wide z) (g) : Bad (g ⬝ z) → Bad z := by
  induction g using before_wf.induction with
  | h g ih =>
    intro p
    cases route g with
    | pass k => exact k w p
    | double k => exact diagonal w (inert_right ((w.up _).up _) (inert_pair w (w.up _)) (k w p))
    | @shift b k d _ =>
      have q := k w p
      by_cases hb : Wide b
      · rcases d with rfl | l
        · exact (hb .base).elim
        · exact ih _ l (inert_right (w.up _) (inert_pair hb w) q)
      have t : Tower b := Classical.byContradiction hb
      by_cases hs : b = s
      · subst b; exact (single_right w _ q).elim
      by_cases he : b = Iₛ
      · subst b; exact diagonal w q
      exact tower_bad t (cold_right (w.up _) (cold_high w t hs he) q)

end Starling.Ray
