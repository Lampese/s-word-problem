import SC.Row.Shield

/-!
Two kinds of cuts suffice for a finite complete right-spine expansion.
One stops a Zachos ray. The other recognizes a return to a distinguished
pair already on the ray of the base.
-/
namespace Starling.Row
open BT

abbrev Good := Tree Gate

theorem awayEscape {f z} (a : Away f) (p : ¬Good f z) :
    ∃ x y, Wide y ∧ ¬Good (x ⬝ z) (y ⬝ z) := by
  obtain ⟨_,_,_,q,e,_,k⟩ := escape p
  exact ⟨_,_,a (q.trans (.cons e (.refl _))),k⟩

theorem dullEscape {f z} (a : Away f) (d : Dull z) (p : ¬Good f z) :
    (¬ RayPath z f) ∧ ∃ b, Wide b ∧ Pass b ∧ ¬ Good z (b ⬝ z) := by
  obtain ⟨t,x,b,r,e,n,k⟩ := escape p
  have v := dullWide d
  have w := a (r.trans (.cons e (.refl _)))
  obtain ⟨i,l⟩ := onDull d (v.up _) k
  obtain ⟨_,_,_,_,_,_,h⟩ := escape l
  have m := productDull w v
  have q := (onDull m ((v.up _).up _) h).2
  have j := (onDull d ((v.up _).up _) q).1
  exact ⟨fun u => n (.back e i j (u.trans r)),b,w,j,l⟩

theorem awayBase {z} (a : Away z) (f) : Good f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,x,b,_,_,_,q⟩ := escape p
  obtain ⟨_,_,v,k⟩ := awayEscape (a.up x) q
  obtain ⟨_,w,h,l,r⟩ := dullEscape ((a.up b).up _) (productDull v (a.wide.up _)) k
  exact (dullEscape ((a.up b).up _) (productDull h ((a.wide.up _).up _)) r).1 (l.path _)

theorem shieldEscape {f z} (d : Shield Gate z) (p : ¬Good f z) :
    (¬ RayPath z f) ∧ ∃ b, Pass b ∧ Shield Gate (b ⬝ z) ∧ ¬ Good z (b ⬝ z) := by
  obtain ⟨t,x,b,r,e,n,k⟩ := escape p
  obtain ⟨i,l⟩ := d.carry (d.wide.up _) (fun w => awayBase (d.away w)) k
  have j := d.tail (b := b) fun h => l (awayBase h _)
  refine ⟨fun u => n (.back e i j (u.trans r)),b,j,?_,l⟩
  by_cases t : Tower b
  · exact d.up ⟨t,j.ne⟩
  exact .dull (productDull t d.wide)

theorem shieldBase {z} (d : Shield Gate z) (f) : Good f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,l,h,r⟩ := shieldEscape d p
  exact (shieldEscape h r).1 (l.path _)

theorem tallEscape {f z} (w : Wide z) (p : ¬Good f z) :
    ∃ t a b, RayPath f t ∧ Eval t (s ⬝ a ⬝ b) ∧ ¬Gate t z ∧
      Tall b ∧ ¬Good (a ⬝ z) (b ⬝ z) := by
  obtain ⟨_,_,b,r,e,n,k⟩ := escape p
  refine ⟨_,_,_,r,e,n,⟨?_,?_⟩,k⟩
  · exact Classical.byContradiction fun d => k (shieldBase (.dull (productDull d w)) _)
  · rintro rfl
    exact k (awayBase (.one w) _)

theorem wideBase {z} (w : Wide z) (f) : Good f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,_,_,_,_,b,q⟩ := tallEscape w p
  obtain ⟨u,x,_,r,e,n,t,k⟩ := tallEscape (w.up _) q
  have a := viaTall w r e t.1
  have h : Tower x := by
    apply Classical.byContradiction
    intro d
    have m : Dull u := by
      intro _ v l
      rcases (has_wide v).mp l with rfl|⟨_,rfl⟩|⟨_,_,j,b⟩
      · cases e
      · cases e.one_inv
      cases j.unique e
      exact d b
    exact p (shieldBase (Shield.rise a (.dull m)) _)
  cases h with
  | base => exact k (.one _ _)
  | succ => exact n (.back e (.one _) (tallPass t) (((tallPass b).path _).trans a))

theorem towerEscape {f z} (p : ¬Good f z) :
    ∃ t a, RayPath f t ∧ Eval t (s ⬝ a ⬝ s) ∧ ¬Good (a ⬝ z) (s ⬝ z) := by
  obtain ⟨_,_,b,r,e,_,k⟩ := escape p
  by_cases h : b = s
  · subst b; exact ⟨_,_,r,e,k⟩
  exact (k (wideBase (wide_of_ne h _) _)).elim

theorem lowPath {t u} (k : Ray.Low t) (p : RayPath t u) : Ray.Low u := by
  induction p with
  | refl => exact k
  | cons e _ ih => exact ih (k.tail e)

theorem tallBase {z} (h : Tall z) (f) : Good f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,_,_,k⟩ := towerEscape p
  obtain ⟨_,_,r,e,_⟩ := towerEscape k
  exact ((lowPath ((Ray.tower_low h.1 h.2).up _) r).tail e).ne rfl

theorem finite (f z) : Good f z := by
  by_cases w : Wide z
  · exact wideBase w _
  by_cases k : z = s
  · subst z
    apply Classical.byContradiction
    intro p
    obtain ⟨_,_,_,_,h⟩ := towerEscape p
    exact h (tallBase ⟨.succ .base,by simp⟩ _)
  exact tallBase ⟨Classical.byContradiction w,k⟩ _

end Starling.Row
