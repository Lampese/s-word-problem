import SC.WP.Control

/-! No ordinal arithmetic is needed. A stage is built by adjoining
a successor or taking an increasing union. Accessibility of the two
strict moves (and hence their transitive closure) replaces the explicit
lexicographic rank in RANK (11). -/
namespace Starling.WP
variable {D B C A : Class} {x y z f a b c d t u v w g r l p q : Q}

def Start : Class := fun x => x = S
def NoneAt : Class := fun _ => False
def Union (F : Nat → Class) : Class := fun x => ∃ n, F n x
def Increasing (F : Nat → Class) : Prop := ∀ {i j}, i ≤ j → Sub (F i) (F j)

theorem noExtra (D) : Extra D NoneAt :=
  ⟨fun k => k.elim,fun k => k.elim,fun k => k.elim⟩

theorem startClosed : Closed Start where
  root := rfl
  down := by intro x y e p; change y = S at e; subst y; exact p.antisymm (least _)
  left := fun p => (app_ne_s _ _ p).elim
  paths := by intro t p; change t = S at p; subst t; exact .refl _

variable {F : Nat → Class}

theorem unionSub (F : Nat → Class) (n) : Sub (F n) (Union F) := fun p => ⟨n,p⟩

theorem unionClosed (p : ∀ i, Closed (F i)) : Closed (Union F) where
  root := ⟨0,(p 0).root⟩
  down := fun ⟨i,u⟩ h => ⟨i,(p i).down u h⟩
  left := fun ⟨i,u⟩ => ⟨i,(p i).left u⟩
  paths := fun ⟨i,u⟩ => ((p i).paths u).mono fun k => k.up (unionSub _ _)

inductive Stage : Class → Prop where
  | start : Stage Start
  | grow {D B : Class} : Stage D → Extra D B → Stage (Grow D B)
  | union {F : Nat → Class} : (∀ n, Stage (F n)) → Increasing F → Stage (Union F)

theorem Stage.closed (s : Stage D) : Closed D := by
  induction s with
  | start => exact startClosed
  | grow _ a i => exact a.closed i
  | union _ _ i => exact unionClosed i

/-- A visible unary node, or the unordered first child of a visible pair. -/
inductive Move : Q → Q → Prop where
  | unary {a f : Q} : S ◆ a ≼ᵥ f → Move a f
  | first {a b f : Q} : S ◆ a ◆ b ≼ᵥ f → ¬a ⊑ᵣ b → Move a f

abbrev Falls := Relation.TransGen Move

theorem Reach.fall (p : S ◆ c ≼ᵥ f) : Falls c f := .single (.unary p)

theorem Reach.fallLeft (p : S ◆ a ◆ b ≼ᵥ f) (q : ¬a ⊑ᵣ b) : Falls a f :=
  .single (.first p q)

theorem Closed.move (h : Closed D) (p : D f) (k : Move a f) : D a := by
  cases k with
  | unary q => exact h.unary p q.le
  | first q => exact h.left (h.visible p q)

theorem Closed.fall (h : Closed D) (p : D f) (k : Falls a f) : D a := by
  induction k with
  | single i => exact h.move p i
  | tail _ j ih => exact ih (h.move p j)

theorem Quiet.acc (k : Quiet f) : Acc Move f := by
  constructor
  intro a i
  cases i with
  | unary q => exact (k.one q).elim
  | first q u => exact (u (k.two q)).elim

theorem quietS : Quiet S := by
  constructor
  · intro _ h
    exact app_ne_s _ _ (h.fixed .s)
  intro _ _ h
  exact (app_ne_s _ _ (h.fixed .s)).elim

theorem growAcc (h : Extra D B) (d : Closed D) (s : ∀ {f}, D f → Acc Move f)
    (p : Grow D B f) : Acc Move f := by
  suffices ∀ n, ∀ {x}, unary x = n → Grow D B x → Acc Move x from this _ rfl p
  intro n
  induction n using Nat.strongRecOn with
  | ind _ ih =>
    intro x e k
    constructor
    intro a i
    cases i with
    | unary q =>
      exact ih _ (e ▸ q.le.unaryLt) rfl ((h.closed d).unary k q.le)
    | first q u =>
      rcases h.invariant d k q.le u with b|⟨_,_,b,_⟩
      · exact s b
      exact b.acc

theorem Stage.acc (s : Stage D) (p : D f) : Acc Move f := by
  induction s generalizing f with
  | start => change f = S at p; subst f; exact quietS.acc
  | grow d h i => exact growAcc h d.closed (fun k => i k) p
  | union _ _ i => obtain ⟨n,q⟩ := p; exact i n q

theorem Stage.falls (s : Stage D) (p : D f) : Acc Falls f := (s.acc p).transGen

end Starling.WP
