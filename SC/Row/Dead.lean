import SC.Row.Edge

/-!
The base of an edge may have no head form. In this case only Zachos
cuts are ever needed. In particular no restriction is imposed on the
size or internal structure of a headless term.
-/
namespace Starling.Row
open BT

variable {R : Term → Term → Prop}

def Zero (R : Term → Term → Prop) (x : Term) :=
  ∀ ⦃n⦄, ¬HasHead n → Tree R x n

def Power (R : Term → Term → Prop) (x : Term) :=
  ∀ b, Zero R (b ⬝ x)

theorem vacant {m n} (a : ¬HasHead m) (b : ¬HasHead n) (c) :
    Blank R (c ⬝ m ⬝ n) := by
  intro y w
  by_cases k : Wide c
  · exact .dull (productDull k (deadWide a)) (deadWide b)
  have t : Tower c := Classical.byContradiction k
  cases t with
  | base => exact .F (.dead b) (.dead (none_app a _))
  | succ t =>
    obtain ⟨_,_,e,d,p⟩ := shuttle t (deadWide b) (deadDull b) (none_app a _)
    exact .fork e (.dead p) (.dull d w)

theorem deadPower {m} (a : ¬ HasHead m) (b : Term) {n} (d : ¬HasHead n) : Tree R (b ⬝ m) n := by
  have x := deadWide a
  have y := deadWide d
  cases mode R b x y with
  | done h => exact h
  | one e =>
    subst b
    exact .F (.dead a) (deadPower d _ (none_app a _))
  | two e => exact .I e (deadPower a _ d) (.dead (none_app a _))
  | three e => exact .J e (.dead (none_app a _)) (vacant a d _ (y.up _))
  | four e => exact .K e x y (vacant a (none_app a _) _ y)
termination_by size b
decreasing_by
  · subst_vars; simp [size]
  · have := (ss_info e _ rfl).1
    omega

theorem dullPower {x} (a : Dull x) (q : Zero R x) : Power R x := by
  intro b
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    intro n p
    have w := dullWide a
    have v := deadWide p
    cases mode R b w v with
    | done h => exact h
    | one e => subst b; exact .F (q p) (deadPower p _ (a v))
    | two e => exact .I e (ih _ (.step e .base) p) (.dead (a v))
    | three e => exact .J e (.dead (a (w.up _))) (deadPower p _ (none_app (a (w.up _)) _))
    | four e => exact .K e w v (deadPower (a (w.up _)) _ p)

theorem endDead {n} (p : ¬HasHead n) (c) : Zero R (c ⬝ n) := fun _ d => deadPower p c d

theorem powerRight {m y} (p : ¬HasHead m) (v : Wide y) (q : Power R y) (b) :
    Tree R (b ⬝ m) y := by
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    have w := deadWide p
    cases mode R b w v with
    | done h => exact h
    | one e => subst b; exact .F (.dead p) (q _ (none_app p _))
    | two e => exact .I e (ih _ (.step e .base)) (.dead (none_app p _))
    | three e => exact .J e (.dead (none_app p _)) (q _ (none_app (none_app p _) _))
    | four e => exact .K e w v (vacant p (none_app p _) _ v)

/-- To show that (v m) (c (v m)) is zero, it suffices to do so
for c (v m). Here v is a tower and m is headless. -/
theorem towerZero {m v u} (p : ¬HasHead m) (t : Tower v) (w : Wide u)
    (q : Zero R u) : Zero R (v ⬝ m ⬝ u) := by
  intro n d
  have y := deadWide d
  cases t with
  | base => exact .F (q d) (.dead (none_app p _))
  | succ t =>
    cases t with
    | base => exact .I (.two _ _) (.dead (none_app p _)) (deadPower d _ (none_app (none_app p _) _))
    | succ t =>
      cases t with
      | base => exact .J (.two _ _) (endDead (none_app p _) _ d) (.dead (none_app (none_app p _) _))
      | succ t =>
        cases t with
        | base => exact .K (.two _ _) w y (.dead (none_app (none_app p _) _))
        | succ t =>
          obtain ⟨_,_,e,j,k⟩ := late (b := m) (.two _ _) t w
          exact .fork e (.dead k) (.dull j y)

theorem towerPower {m v} (p : ¬HasHead m) (t : Tower v) : Power R (v ⬝ m) := by
  have w := (deadWide p).up v
  intro b
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    intro n d
    have u := deadWide d
    cases mode R b w u with
    | done h => exact h
    | one e =>
      subst b
      exact .F (endDead p _ d) (powerRight d (u.up _)
        (dullPower (productDull w u) (endDead d _)) _)
    | two e => exact .I e (ih _ (.step e .base) d) (vacant p d _ (u.up _))
    | three e =>
      have q := towerZero p t (w.up _) (ih _ (.step e (.succ .base)))
      exact .J e (q d) (powerRight d (u.up _)
        (dullPower (productDull ((w.up _).up _) u) (endDead d _)) _)
    | four e =>
      have q := towerZero p t (w.up _) (ih _ (.step e (.succ (.succ .base))))
      exact .K e w u (dullPower (dull2 w _) q _ d)

theorem powerMul {m} (d : ¬HasHead m) (v) : Power R (v ⬝ m) := by
  by_cases h : Tower v
  · exact towerPower d h
  exact dullPower (productDull h (deadWide d)) (endDead d _)

theorem deadBase {n} (ok : ∀ i j, Tree R (Z i j) n) (d : ¬ HasHead n) (f) :
    Tree R f n := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,b,v,_,_,_,q⟩ := branch ok p
  exact q (powerRight d ((deadWide d).up _) (powerMul d v) b)

end Starling.Row
