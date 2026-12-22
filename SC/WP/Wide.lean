import SC.WP.ZResidual

/-! COVER §5. A class closed under application that can accept
one more wide light argument. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q}

structure Bright (x : Q) : Prop where
  light : Light x
  fat : Fat x

theorem Bright.mem (p : Bright x) : Final x := finalBasic.light p.light

theorem Light.bright (p : Light (f ◆ x)) : Bright (f ◆ x) := ⟨p,p.fat (app_ne_s _ _)⟩

structure Robust (f : Q) : Prop where
  fat : Fat f
  mem : Final f
  accepts : ∀ {y}, Bright y → Final (f ◆ y) ∧ Heavy (f ◆ y)

theorem Bright.robust (p : Bright f) : Robust f :=
  ⟨p.fat,p.mem,fun k => ⟨finalBasic.lightApp p.light k.light,(p.light.hot.coldMul _).heavy⟩⟩

theorem Robust.one (p : Robust f) : Robust (S ◆ f) := by
  refine ⟨p.fat.mul _,finalBasic.one p.mem,?_⟩
  intro _ k
  exact ⟨finalBasic.two p.mem k.mem,fun i => p.fat i.parts.1⟩

inductive Other : Class where
  | one {x : Q} : Robust x → Other (S ◆ x)
  | idle {x : Q} : Idle x → Robust x → Other x

def V (x : Q) := Bright x ∨ Other x

theorem Other.robust (k : Other x) : Robust x := by
  cases k with
  | one p => exact p.one
  | idle _ p => exact p

theorem V.robust (k : V x) : Robust x := k.elim Bright.robust Other.robust

theorem Robust.mul (p : Robust x) (q : Robust y) : Final (x ◆ y) := by
  by_cases k : Light y
  · exact (p.accepts ⟨k,q.fat⟩).1
  exact finalBasic.heavy p.mem q.mem k

theorem V.app (p : V x) (q : V y) (k : ∀ {z}, Bright z → Final (x ◆ y ◆ z)) :
    Other (x ◆ y) := by
  have i := p.robust
  have j := q.robust
  have u := idleProduct i.fat j.fat
  exact .idle u ⟨u.fat,i.mul j,fun h => ⟨k h,(u.dead h.fat).cold.heavy⟩⟩

theorem Other.mul (p : Other x) (q : V y) : Other (x ◆ y) := by
  apply V.app (.inr p) q
  intro z t
  cases p with
  | idle k r =>
    exact finalBasic.fixed (r.mul q.robust) t.mem (k.dead q.robust.fat).fixed
  | one a =>
    rw [expand]
    obtain ⟨m,n⟩ := q.robust.accepts t
    exact finalBasic.heavy (a.accepts t).1 m n

theorem Light.acts (p : Light x) (q : V y)
    (step : ∀ {v}, Other v → Other (y ◆ v)) : Other (x ◆ y) := by
  induction p with
  | s => exact .one q.robust
  | @two a b k t i =>
    have w : Bright (S ◆ a ◆ b) := ⟨.two k t,.two _ _⟩
    apply V.app (.inl w) q
    intro z h
    obtain ⟨_,_,e,l,r,_⟩ := ladder
      (P := fun u v => V u ∧ Other v ∧ Other (u ◆ v)) k ⟨q,i,step i⟩
      (fun r => ⟨.inr r.2.1,r.2.2,r.2.1.mul (.inr r.2.2)⟩)
    rw [e,expand]
    obtain ⟨m,n⟩ := r.robust.accepts h
    exact finalBasic.heavy (l.robust.accepts h).1 m n

theorem Light.actOther (p : Light x) (q : Other y) : Other (x ◆ y) :=
  p.acts (.inr q) (fun u => q.mul (.inr u))

theorem V.mul (p : V x) (q : V y) : V (x ◆ y) := by
  apply Or.inr
  rcases p with p|p
  · rcases q with q|q
    · exact p.light.acts (.inl q) (fun r => q.light.actOther r)
    exact p.light.actOther q
  exact p.mul q

theorem V.ladderApp (p : Thin a) (q : V z) (r : V (b ◆ z)) (k : Bright y) :
    Final (S ◆ a ◆ b ◆ z ◆ y) := by
  obtain ⟨_,_,e,i,j⟩ := ladder (P := fun u v => V u ∧ V v) p
    ⟨q,r⟩ (fun w => ⟨w.2,w.1.mul w.2⟩)
  rw [e,expand]
  obtain ⟨m,n⟩ := j.robust.accepts k
  exact finalBasic.heavy (i.robust.accepts k).1 m n

end Starling.WP
