import SC.WP.Order

/-!
Right paths whose edges satisfy a predicate. A path has concrete labels
in a Trail, but its actual vertices and coefficients are conversion classes.
During matching the labels may record a coarser relation.
-/
namespace Starling.WP
open Level Trail

abbrev Edges := Q → Q → Prop

structure Splits (P : Edges) : Prop where
  lower : ∀ {a b z}, P (S ◆ a ◆ b) z → P b z
  upper : ∀ {a b z}, P (S ◆ a ◆ b) z → P (a ◆ z) (b ◆ z)

def AnyEdge : Edges := fun _ _ => True

inductive Run (R : Rel) [Frame R] (P : Edges) : Q → Q → Trail → Prop where
  | nil (x : Q) : Run R P x x []
  | cons {x y f : Q} {p q : Term} {l : Trail} :
     P f x → liftRel R f (cls p) → liftRel R x (cls q) →
     Run R P (f ◆ x) y l → Run R P x y ((p,q)::l)

def Path (P : Edges) (x y : Q) : Prop := ∃ l, Run Join P x y l

variable {P A : Edges} {x y z f a b c t u : Q} {l r : Trail} {R : Rel} [Frame R]

theorem Run.le (h : Run R P x y l) : x ⊑ᵣ y := by
  induction h with
  | nil => exact .refl _
  | cons _ _ _ _ i => exact (down _ _).trans i

theorem Run.append (h : Run R P x y l) (d : Run R P y z r) : Run R P x z (l ++ r) := by
  induction h with
  | nil => exact d
  | cons p a b _ i => exact .cons p a b (i d)

theorem Run.divide (h : Run R P x y (l ++ r)) :
    ∃ z, Run R P x z l ∧ Run R P z y r := by
  induction l generalizing x with
  | nil => exact ⟨_,.nil _,h⟩
  | cons p l i =>
    obtain ⟨_,_⟩ := p
    cases h with
    | cons k a b d =>
      obtain ⟨_,u,v⟩ := i d
      exact ⟨_,.cons k a b u,v⟩

theorem Run.mono (h : Run R P x y l) (k : ∀ {a b}, P a b → A a b) :
    Run R A x y l := by
  induction h with
  | nil => exact .nil _
  | cons p a b _ i => exact .cons (k p) a b i

theorem Path.le (h : Path P x y) : x ⊑ᵣ y := by
  obtain ⟨_,t⟩ := h
  exact t.le

theorem Path.refl (x : Q) : Path P x x := ⟨[],.nil x⟩

theorem Path.one (p : P f z) : Path P z (f ◆ z) := by
  obtain ⟨u,rfl⟩ := rep f
  obtain ⟨v,rfl⟩ := rep z
  exact ⟨[(u,v)],.cons p (liftJoin.mpr rfl) (liftJoin.mpr rfl) (.nil _)⟩

theorem Path.append (h : Path P x y) (k : Path P y z) : Path P x z := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact ⟨_,a.append b⟩

theorem Path.mono (h : Path P x y) (k : ∀ {a b}, P a b → A a b) : Path A x y := by
  obtain ⟨_,t⟩ := h
  exact ⟨_,t.mono k⟩

theorem suf_path {w v} (h : Suffix w v) : Path AnyEdge (cls w) (cls v) := by
  induction h with
  | here => exact .refl _
  | up g _ i => exact i.append (.one (f := cls g) trivial)

theorem Lo.path (h : x ⊑ᵣ y) : Path AnyEdge x y := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  obtain ⟨_,_,a,b,c⟩ := Lo.base.mp h
  rw [sound a.join,sound b.join]
  exact suf_path c

theorem Run.ofLeaves (e : Splits P) {g v}
    (p : P (cls g) (cls v)) (h : Leaves R g v l) :
    Run R P (cls v) (cls g ◆ cls v) l := by
  induction h with
  | one a b => exact .cons p (lift_base.mpr a) (lift_base.mpr b) (.nil _)
  | two q _ _ i j =>
    rw [head_eq q] at p ⊢
    rw [expand]
    exact (i (e.lower p)).append (j (e.upper p))

theorem Run.refine (h : Run Join P x y l) (e : Splits P) (k : Forest R l r) :
    Run R P x y r := by
  induction h generalizing r with
  | nil => cases k; exact .nil _
  | cons p a b _ i =>
    cases liftJoin.mp a
    cases liftJoin.mp b
    cases k with
    | cons c d => exact (Run.ofLeaves e p c).append (i d)

theorem Run.toMatch (h : Run Join P x y l) {v w} (a : cls v = x) (b : cls w = y) :
    Match R (spine v ++ l) (spine w) := by
  induction h generalizing v with
  | nil => rw [List.append_nil]; exact Next.incl (exactJoin (a.trans b.symm))
  | @cons x y f p q l k c d _ i =>
    rw [← List.singleton_append (x := (p,q)),← List.append_assoc]
    have r : Next R v q := Next.incl (exactJoin (a.trans (liftJoin.mp d)))
    have j : Match R (spine v ++ [(p,q)]) (spine (p ⬝ q)) := r.append (.refl _)
    exact (j.append (.refl _)).trans (i (v := p ⬝ q)
      (by rw [cls_app,← liftJoin.mp c,← liftJoin.mp d]) b)

theorem cancelTrail (l₀ : Trail)
    (h : Match R (l₀ ++ l) (l₀ ++ r)) : Match R l r := by
  induction l₀ with
  | nil => exact h
  | cons j _ i =>
    obtain ⟨_,_⟩ := j
    exact i (h.take (.refl _)).2.2

theorem Run.align (h : Run Join P x y l) (k : Run Join A x z r)
    (test : Next R = R) (u : liftRel R y z) : Match R l r := by
  obtain ⟨a,rfl⟩ := rep x
  obtain ⟨b,rfl⟩ := rep y
  obtain ⟨c,rfl⟩ := rep z
  have t : Next R b c := by rw [test]; exact lift_base.mp u
  exact cancelTrail (spine a) ((h.toMatch rfl rfl).trans
    (Match.trans t (k.toMatch rfl rfl).sym))

end Starling.WP
