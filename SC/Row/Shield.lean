import SC.Row.Tail

namespace Starling.Row
open BT

class WithZ (R : Term → Term → Prop) : Prop where
  stop : ∀ i j z, R (Z i j) z

instance : WithZ Gate := ⟨Gate.zach⟩

variable {R : Term → Term → Prop} [WithZ R]

theorem escape {f z} (p : ¬ Tree R f z) :
    ∃ t a b, RayPath f t ∧ Eval t (s ⬝ a ⬝ b) ∧ ¬ R t z ∧ ¬ Tree R (a ⬝ z) (b ⬝ z) :=
  branch (fun _ _ => .cut (WithZ.stop _ _ _)) p

theorem onDead {n} (d : ¬HasHead n) (f) : Tree R f n :=
  deadBase (fun _ _ => .cut (WithZ.stop _ _ _)) d f

theorem onDull {x y b} (d : Dull x) (v : Wide y)
    (p : ¬Tree R (b ⬝ x) y) : Pass b ∧ ¬Tree R x y := by
  have w := dullWide d
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    cases mode R b w v with
    | done h => exact (p h).elim
    | one e => subst b; exact ⟨.one _,fun h => p (.F h (onDead (d v) _))⟩
    | two e =>
      obtain ⟨a,r⟩ := ih _ (.step e .base) (fun u => p (.I e u (.dead (d v))))
      exact ⟨.next e a,r⟩
    | three e => exact (p (.J e (.dead (d (w.up _))) (onDead (none_app (d (w.up _)) _) _))).elim
    | @four c e =>
      apply False.elim
      apply p
      apply Tree.K e w v
      have m := d (w.up c)
      by_cases h : Tower c
      · cases h with
        | base => exact .F (.dead m) (.dead (d v))
        | succ t =>
          obtain ⟨_,_,a,b,k⟩ := shuttle t ((w.up _).up _) (deadDull m) (d ((w.up _).up _))
          exact .fork a (.dead k) (.dull b v)
      exact .dull (productDull h w) ((w.up _).up _)

theorem dullBlank {x} (d : Dull x) (r : Blank R x) (b) : Blank R (b ⬝ x) := by
  intro y v
  exact Classical.byContradiction fun p => (onDull d v p).2 (r v)

/-- Over a protected base the only possible obstruction to splitting
b x above y is the old obstruction to splitting x above y. -/
structure Shield (R : Term → Term → Prop) (x : Term) : Prop where
  wide : Wide x
  away : ∀ ⦃v⦄, Wide v → Away (x ⬝ v)
  blank : ∀ ⦃v⦄, Wide v → Blank R (x ⬝ v)

omit [WithZ R] in
theorem Shield.dull {x} (d : Dull x) : Shield R x :=
  ⟨dullWide d,fun _ w => Away.dead (d w), fun _ w _ _ => .dead (d w)⟩

theorem Shield.more {x y f} (e : Eval f (s ⬝ x ⬝ y)) (t : Tower x)
    (a : Shield R y) : Shield R f := by
  have k : ∀ ⦃z⦄, Wide z → ∃ u v, Eval (f ⬝ z) (s ⬝ u ⬝ v) ∧
      Dull v ∧ Away v ∧ Blank R v := by
    intro z w
    have d := productDull a.wide w
    have v := w.up y
    cases t with
    | base => exact ⟨_,_,.push e (.two _ _),d,a.away w,a.blank w⟩
    | succ t =>
      cases t with
      | base => exact ⟨_,_,.push e (h1 _ _),dull2 w _,(a.away w).up _,dullBlank d (a.blank w) _⟩
      | succ t =>
        cases t with
        | base =>
          have j : ¬HasHead (q3 y z) := d (v.up _)
          exact ⟨_,_,.push e (h2 _ _),deadDull j,.dead j,fun _ _ => .dead j⟩
        | succ t =>
          obtain ⟨_,_,q,_,h⟩ := late e t w
          exact ⟨_,_,q,deadDull h,.dead h,fun _ _ => .dead h⟩
  refine ⟨fun h => h.no_eval2 e,?_,?_⟩
  · intro _ w
    obtain ⟨_,_,p,_,h,_⟩ := k w
    exact .back p h
  · intro _ w _ v
    obtain ⟨_,_,p,d,_,b⟩ := k w
    exact .fork p (b v) (onDead (d v) _)

theorem Shield.up {z} (h : Shield R z) {b} (t : Tall b) : Shield R (b ⬝ z) := by
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ a => exact .more (.two _ _) a h

theorem Shield.rise {f u} (p : RayPath f u) (h : Shield R u) : Shield R f := by
  induction p with
  | refl => exact h
  | @cons f x y _ e _ ih =>
    by_cases t : Tower x
    · exact .more e t (ih h)
    apply Shield.dull
    intro z w k
    rcases (has_wide w).mp k with rfl|⟨_,rfl⟩|⟨_,_,j,b⟩
    · cases e
    · cases e.one_inv
    cases e.unique j
    exact t b

omit [WithZ R] in
theorem Shield.tail {z b} (d : Shield R z) (p : ¬ Away (b ⬝ z)) : Pass b := by
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    by_cases head : HasHead (b ⬝ z)
    · rcases (has_wide d.wide).mp head with rfl | ⟨_,rfl⟩ | ⟨_,_,e,t⟩
      · exact (p (.one d.wide)).elim
      · exact .one _
      cases t with
      | base => exact .next e (ih _ (.step e .base) (fun h => p (.back (.push e (.two _ _)) h)))
      | succ t =>
        cases t with
        | base => exact (p (.back (.push e (h1 _ _)) (d.away (d.wide.up _)))).elim
        | succ t =>
          cases t with
          | base => exact (p (.back (.push e (h2 _ _)) ((d.away (d.wide.up _)).up _))).elim
          | succ t =>
            obtain ⟨_,_,q,_,k⟩ := late e t d.wide
            exact (p (.back q (.dead k))).elim
    exact (p (.dead head)).elim

theorem Shield.carry {x b y} (d : Shield R x) (v : Wide y)
    (all : ∀ {w}, Wide w → ∀ g, Tree R g (x ⬝ w))
    (p : ¬Tree R (b ⬝ x) y) : Pass b ∧ ¬Tree R x y := by
  have w := d.wide
  induction b using (show WellFounded TowerDown from ⟨towerDown_acc⟩).induction with
  | h b ih =>
    cases mode R b w v with
    | done h => exact (p h).elim
    | one e => subst b; exact ⟨.one _,fun h => p (.F h (all v _))⟩
    | two e =>
      obtain ⟨a,r⟩ := ih _ (.step e .base) (fun u => p (.I e u (d.blank v (v.up _))))
      exact ⟨.next e a,r⟩
    | three e => exact (p (.J e (d.blank (w.up _) v) (onDead (dull2 w _ v) _))).elim
    | four e => exact (p (.K e w v (dullBlank (dull2 w _) (d.blank (w.up _)) _ v))).elim

end Starling.Row
