import SC.BT.Compare

/-! If the first tree has no headless leaf, the list of unresolved
leaf comparisons imposes no conditions. -/
namespace Starling.BT

inductive ReachesDead : Term → Prop where
  | here {t} : (¬HasHead t) → ReachesDead t
  | one {x} : ReachesDead x → ReachesDead (s ⬝ x)
  | left {t x y} : Eval t (s ⬝ x ⬝ y) → ReachesDead x → ReachesDead t
  | right {t x y} : Eval t (s ⬝ x ⬝ y) → ReachesDead y → ReachesDead t

def Productive (t) := ¬ReachesDead t

theorem ReachesDead.change {t u} (p : ReachesDead t) (h : Same t u) : ReachesDead u := by
  induction p generalizing u with
  | here d => exact .here (h.dead d)
  | one _ ih =>
    obtain ⟨_,rfl,i⟩ := h.one
    exact .one (ih i)
  | left e _ ih =>
    obtain ⟨_,_,f,i,_⟩ := h.two e
    exact .left f (ih i)
  | right e _ ih =>
    obtain ⟨_,_,f,_,i⟩ := h.two e
    exact .right f (ih i)

theorem Agree.join {t u} (p : Agree t u) (h : Productive t) : Join t u := by
  induction p with
  | eq => exact .refl _
  | dead d => exact (h (.here d)).elim
  | one _ ih => exact (Join.refl _).app (ih fun k => h k.one)
  | two e f _ _ i j =>
    exact (eval_join_iff e f).mpr ⟨i fun k => h (.left e k),j fun k => h (.right e k)⟩

theorem productive_iff {t u} (p : Productive t) : Join t u ↔ Same t u := by
  refine ⟨fun j => sensible_same j.sensible,fun h => ?_⟩
  obtain ⟨_,r,a⟩ := forest t
  obtain ⟨_,s,b⟩ := forest u
  have v := sensible_same r.join.sensible.symm
  have w := h.trans (sensible_same s.join.sensible)
  have q := complete (reaches_form a) (reaches_form b) (v.trans w)
  exact r.join.trans ((q.join fun d => p (d.change v)).trans s.join.symm)

def productiveDecision (t u) (p : Productive t) : Decidable (Join t u) :=
  @decidable_of_iff' _ _ (productive_iff p) (decideSame t u)

theorem context_iff {t u} (p : Same t u) (c : Context) :
    Join (c.fill t) (c.fill u) ↔ Join t u :=
  c.cancel_sensible (same_iff_sensible.mp p)

end Starling.BT
