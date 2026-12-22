import SC.WP.Wide

/-! Coverage by the final stage. We induct on finite presentations
of the head trees, not on the head trees themselves. -/
namespace Starling.WP
variable {x y z f a b t u v w g : Q}

inductive Shown : Class where
  | s : Shown S
  | one {a : Q} : Shown a → Shown (S ◆ a)
  | two {a b : Q} : Shown a → Shown b → Shown (S ◆ a ◆ b)
  | dead {a : Q} : Dead a → Shown a
  | extra {a : Q} : Idle a → (∀ {z}, Light z → Final (a ◆ z)) → Shown a

theorem shown (x : Q) : Shown x := by
  obtain ⟨t,rfl⟩ := rep x
  obtain ⟨v,p,k⟩ := BT.forest t
  rw [sound p.join]
  clear p
  induction k with
  | zero => exact .s
  | one _ i => exact .one i
  | two _ _ i j => exact .two i j
  | dead p => exact .dead (Dead.cls_iff.mpr p)
  | pair a b =>
    have i := Pairs.pair (linkCls a) (linkCls b)
    exact .extra i.idle (fun q => finalSub (i.apply q))
  | extra i j =>
    have r := (zed i j).residual
    exact .extra r.idle (fun q => r.apply q)

def Twice (f : Q) : Prop := ∀ {z}, Bright z →
  Final (f ◆ z) ∧ ∀ {y}, Bright y → Final (f ◆ z ◆ y)

theorem Twice.idle (p : Idle f) (q : ∀ {z}, Light z → Final (f ◆ z)) : Twice f :=
  fun i => ⟨q i.light,fun j => finalBasic.fixed (q i.light) j.mem (p.dead i.fat).fixed⟩

theorem Twice.member (p : Twice f) (q : Bright z) : V (f ◆ z) := by
  by_cases k : Thin f
  · rcases k.cases' with rfl|⟨_,rfl,i⟩
    · exact .inr (.one q.robust)
    exact .inl (Light.two i q.light).bright
  have i := idleProduct k q.fat
  exact .inr (.idle i ⟨i.fat,(p q).1,fun j => ⟨(p q).2 j,(i.dead j.fat).cold.heavy⟩⟩)

theorem Twice.pair (p : Twice a) (q : Twice b) (k : Bright z) : Final (S ◆ a ◆ b ◆ z) := by
  rw [expand]
  by_cases i : Light (b ◆ z)
  · exact (p k).2 i.bright
  exact finalBasic.heavy (p k).1 (q k).1 i

theorem Shown.twice (h : Shown f) (m : Final f) : Twice f := by
  have d := finalBasic
  induction h with
  | s => exact fun {_} i => ⟨d.one i.mem,fun k => d.two i.mem k.mem⟩
  | dead p => exact fun {_} i => Twice.idle p.idle (fun k => d.fixed m (d.light k) p.fixed) i
  | extra p q => exact fun {_} i => Twice.idle p q i
  | one _ ih =>
    intro z i
    refine ⟨d.fixed m i.mem (.one _),?_⟩
    intro y k
    rw [expand]
    exact d.heavy (ih (d.closed.down m (down ..)) k).1 (d.lightApp i.light k.light)
      (i.light.hot.coldMul _).heavy
  | @two a b _ _ ih jh =>
    have p : Twice a := fun k => ih (d.closed.left m) k
    have q : Twice b := fun k => jh (d.closed.down m (down ..)) k
    intro z i
    have n := Twice.pair p q i
    refine ⟨n,?_⟩
    intro y k
    by_cases t : Thin a
    · exact V.ladderApp t (.inl i) (Twice.member q i) k
    exact d.fixed n k.mem ((Fat.idleTwo t b).dead i.fat).fixed

theorem Shown.last (h : Shown f) (m : Final f) : Final (f ◆ S) := by
  have d := finalBasic
  induction h with
  | s => exact d.one d.root
  | dead p => exact d.fixed m d.root p.fixed
  | extra _ k => exact k .s
  | one => exact d.fixed m d.root (.one _)
  | @two a b _ _ ih jh =>
    have p := ih (d.closed.left m)
    have q := jh (d.closed.down m (down ..))
    rw [expand]
    by_cases i : Light (b ◆ S)
    · exact ((shown _).twice p i.bright).1
    exact d.heavy p q i

theorem full (x : Q) : Final x := by
  induction x using Q.ind with
  | b => exact finalBasic.root
  | a f z i j =>
    by_cases l : Light z
    · by_cases s : z = S
      · subst z; exact (shown f).last i
      exact ((shown f).twice i ⟨l,l.fat s⟩).1
    exact finalBasic.heavy i j l

theorem E.eq (h : E x y) : x = y := finalStage.rigid (full x) (full y) h

end Starling.WP
