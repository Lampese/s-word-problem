import SC.WP.Safe

/-! The first additional family. The auxiliary tower products in
its definition keep the second head child in the same family. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q}

inductive Pairs : Class where
  | dead {x : Q} : Initial x → Dead x → Pairs x
  | pair {p q : Q} : Link p → Link q → Pairs (p ◆ q)
  | right {p q : Q} : Link p → Pairs q → Pairs (p ◆ q)
  | tower {a u q : Q} : Thin a → Pairs u → Link q → Pairs (S ◆ a ◆ u ◆ q)
  | both {a u q : Q} : Thin a → Pairs u → Pairs q → Pairs (S ◆ a ◆ u ◆ q)

theorem Pairs.idle (i : Pairs x) : Idle x := by
  induction i with
  | dead _ h => exact h.idle
  | pair p q => exact idleProduct p.fat q.fat
  | right p _ k => exact idleProduct p.fat k.fat
  | tower _ _ q => exact idleProduct (.two _ _) q.fat
  | both _ _ _ _ k => exact idleProduct (.two _ _) k.fat

theorem Pairs.small (i : Pairs x) : Initial x := by
  have h := initialBasic
  induction i with
  | dead p => exact p
  | pair p q => exact h.heavy (h.link p) (h.link q) q.cold.heavy
  | right p q k => exact h.heavy (h.link p) k q.idle.heavy
  | tower a _ q k => exact h.heavy (h.two (h.thin a) k) (h.link q) q.cold.heavy
  | both a _ q k r => exact h.heavy (h.two (h.thin a) k) r q.idle.heavy

def Either (x : Q) : Prop := Link x ∨ Pairs x

theorem Either.shape (h : Either x) : Shape Pairs x :=
  h.elim (fun p => .link p) (fun p => .own p)

theorem Either.fat (h : Either x) : Fat x := h.elim Link.fat (fun p => p.idle.fat)
theorem Either.heavy (h : Either x) : Heavy x :=
  h.elim (fun p => p.cold.heavy) (fun p => p.idle.heavy)
theorem Either.small (h : Either x) : Initial x :=
  h.elim initialBasic.link Pairs.small

theorem Pairs.withWide (i : Pairs x) (q : Initial y) (m : Heavy y) (n : Fat y) :
    Pairs (x ◆ y) :=
  .dead (initialBasic.heavy i.small q m) (i.idle.dead n)

theorem shapePair (i : Shape Pairs x) (q : Either y) : Pairs (x ◆ y) := by
  cases i with
  | link p => exact q.elim (fun k => .pair p k) (fun k => .right p k)
  | own p => exact p.withWide q.small q.heavy q.fat
  | tower k r => exact q.elim (fun m => .tower k r m) (fun m => .both k r m)

def PairForm (p : Q) : Prop :=
  ∃ x y, p = S ◆ x ◆ y ∧ x ⊑ᵣ y ∧ Shape Pairs x ∧ Pairs y

theorem pairLadder (k : Thin a) (l : Shape Pairs z) (m : Pairs (b ◆ z)) :
    PairForm (S ◆ a ◆ b ◆ z) := by
  obtain ⟨_,_,p,r⟩ := ladder
    (P := fun x y => x ⊑ᵣ y ∧ Shape Pairs x ∧ Pairs y)
    k ⟨down ..,l,m⟩ (fun w => ⟨down ..,.own w.2.2,shapePair w.2.1 (.inr w.2.2)⟩)
  exact ⟨_,_,p,r⟩

theorem linkForm (p : Link x) (q : Either y) : PairForm (x ◆ y) := by
  cases p with
  | seed t u =>
    rw [expand]
    apply pairLadder t
    · rcases q with r|r
      · exact .link (.more u r)
      exact .tower u r
    rcases q with r|r
    · exact .pair r (.more u r)
    exact r.withWide (initialBasic.two (initialBasic.thin u) r.small)
      (r.idle.heavy.add _) (.two _ _)
  | more t p => exact pairLadder t q.shape (shapePair (.link p) q)

theorem towerForm (k : Thin a) (p : Pairs x) (q : Either y) :
    PairForm (S ◆ a ◆ x ◆ y) :=
  pairLadder k q.shape (shapePair (.own p) q)

theorem pairsPool : Pool Pairs := by
  refine ⟨fun i => i.idle,?_⟩
  intro _ i
  cases i with
  | dead _ h => exact .inl h
  | pair p q => exact .inr (linkForm p (.inl q))
  | right p q => exact .inr (linkForm p (.inr q))
  | tower k p q => exact .inr (towerForm k p (.inl q))
  | both k p q => exact .inr (towerForm k p (.inr q))

theorem pairsExtra : Extra Initial Pairs :=
  pairsPool.extra initialBasic.closed (fun p => p.small) (Sub.refl _)

def Middle := Grow Initial Pairs
theorem middleStage : Stage Middle := initialStage.grow pairsExtra
theorem middleSub : Sub Initial Middle := growSub _ _

theorem Pairs.apply (i : Pairs x) (p : Light z) : Middle (x ◆ z) :=
  .light (.prev (initialBasic.light p)) p i.small (.inr i)

theorem zPair (m n) : Pairs (cls (Z m n)) :=
  .pair (linkCls (BT.gChain m)) (linkCls (BT.gChain n))

end Starling.WP
