import SC.WP.Separation

/-! Closing a stage by the ordinary rules, and the two families of
normal arguments needed for the coverage theorem. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q} {D B C A : Class}

def steps (D : Class) : Nat → Class
  | 0 => D
  | n+1 => Grow (steps D n) NoneAt

def Saturate (D : Class) : Class := Union (steps D)

theorem stepsInc (D) : Increasing (steps D) := by
  intro i j k
  induction k with
  | refl => exact Sub.refl _
  | step _ h => exact fun p => Grow.prev (h p)

theorem stepsStage (d : Stage D) (n) : Stage (steps D n) := by
  induction n with
  | zero => exact d
  | succ _ i => exact i.grow (noExtra _)

theorem Stage.saturate (d : Stage D) : Stage (Saturate D) :=
  .union (stepsStage d) (stepsInc _)

theorem saturation (D) : Sub D (Saturate D) := fun p => ⟨0,p⟩

/-- Stable operators and arbitrary operators at heavy bases. -/
structure Basic (D : Class) : Prop where
  closed : Closed D
  fixed : ∀ {f z}, D f → D z → Fixed f → D (f ◆ z)
  heavy : ∀ {f z}, D f → D z → Heavy z → D (f ◆ z)

theorem Saturate.apply (p : Saturate D f) (q : Saturate D z) (k : Fixed f ∨ Heavy z) :
    Saturate D (f ◆ z) := by
  obtain ⟨m,i⟩ := p
  obtain ⟨n,j⟩ := q
  have a := stepsInc D (Nat.le_max_left m n) i
  have b := stepsInc D (Nat.le_max_right m n) j
  refine ⟨max m n + 1,?_⟩
  by_cases r : Light z
  · exact .light (.prev b) r a (.inl (k.resolve_right (fun v => v r)))
  exact (Origin.small _ a (.prev b) r).top

theorem Stage.basic (d : Stage D) : Basic (Saturate D) :=
  ⟨d.saturate.closed,fun a b i => Saturate.apply a b (.inl i),
    fun a b i => Saturate.apply a b (.inr i)⟩

theorem Basic.root (d : Basic D) : D S := d.closed.root

theorem Basic.one (d : Basic D) (p : D a) : D (S ◆ a) := d.fixed d.root p .s

theorem Basic.two (d : Basic D) (p : D a) (q : D b) : D (S ◆ a ◆ b) :=
  d.fixed (d.one p) q (.one _)

theorem Basic.thin (d : Basic D) (p : Thin x) : D x := by
  obtain ⟨n,rfl⟩ := p
  induction n with
  | zero => exact d.root
  | succ _ i => exact d.one i

theorem Basic.thinApp (d : Basic D) (p : Thin f) (q : D z) : D (f ◆ z) :=
  d.fixed (d.thin p) q p.fixed

theorem Basic.light (d : Basic D) (p : Light x) : D x := by
  induction p with
  | s => exact d.root
  | two k _ i => exact d.two (d.thin k) i

theorem Basic.lightApp (d : Basic D) (p : Light x) (q : Light z) : D (x ◆ z) := by
  induction p with
  | s => exact d.one (d.light q)
  | two k l i =>
    rw [expand]
    exact d.heavy (d.thinApp k (d.light q)) i (l.hot.coldMul z).heavy

inductive Link : Class where
  | seed {a b : Q} : Thin a → Thin b → Link (S ◆ (S ◆ a) ◆ (S ◆ b))
  | more {a b : Q} : Thin a → Link b → Link (S ◆ a ◆ b)

theorem tallCls {x} (h : BT.Tall x) : ∃ t, cls x = S ◆ t ∧ Thin t := by
  obtain ⟨p,q⟩ := h
  cases p with
  | base => contradiction
  | @succ x k => exact ⟨cls x,rfl,tower_cls k⟩

theorem linkCls {x} (h : BT.Chain x) : Link (cls x) := by
  induction h with
  | base p q =>
    obtain ⟨_,i,a⟩ := tallCls p
    obtain ⟨_,j,b⟩ := tallCls q
    rw [cls_app,cls_app,cls_s,i,j]
    exact .seed a b
  | more k _ i => exact .more (tower_cls k) i

theorem Link.fat (p : Link x) : Fat x := by
  cases p <;> exact .two _ _

theorem Link.cold (p : Link x) : Cold x := by
  induction p with
  | seed => exact (Cold.one _).add _
  | more _ _ i => exact i.add _

theorem Link.active (p : Link x) : Active x := by
  cases p with
  | seed k _ => exact .two k.add _
  | more k _ => exact .two k _

theorem Basic.link (d : Basic D) (p : Link x) : D x := by
  induction p with
  | seed k l => exact d.two (d.thin k.add) (d.thin l.add)
  | more k _ i => exact d.two (d.thin k) i

theorem Link.apply (p : Link x) (q : Light z) : Cold (x ◆ z) := by
  induction p with
  | seed k b =>
    rw [expand,expand]
    exact (q.hot.coldMul _).add _
  | more _ _ i => rw [expand]; exact i.add _

theorem Basic.linkApp (d : Basic D) (p : Link x) (q : Light z) : D (x ◆ z) := by
  induction p with
  | seed k b =>
    rw [expand,expand]
    have w := Light.two b q
    exact d.heavy (d.thinApp k (d.light w)) (d.lightApp q w) (q.hot.coldMul _).heavy
  | more k r i =>
    rw [expand]
    exact d.heavy (d.thinApp k (d.light q)) i (r.apply q).heavy

def Initial := Saturate Start
theorem initialStage : Stage Initial := Stage.start.saturate
theorem initialBasic : Basic Initial := Stage.start.basic

end Starling.WP
