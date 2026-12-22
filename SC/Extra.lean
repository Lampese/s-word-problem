import SC.Diagonal

/-! The second exceptional family, a Zachos pair applied to S. -/
namespace Starling.BT

def Live (m n : Nat) := m = 0 ∨ n ≠ 0

theorem extraNext (m n) (h : Live m n) :
    ∃ i j x, Live i j ∧ Eval (Z m n ⬝ s) (s ⬝ (Z i j ⬝ s) ⬝ x) := by
  cases m with
  | zero =>
    exact ⟨_,_,_,.inr (Nat.succ_ne_zero _),.push (z_zero _) (.push (h1 _ _) (.two _ _))⟩
  | succ m =>
    cases n with
    | zero => simp [Live] at h
    | succ n =>
      exact ⟨_,_,_,.inr (Nat.succ_ne_zero _),.push (z_succ _ _) (.push (h1 _ _) (.two _ _))⟩

theorem extra_iff (m n) : FinBT (Z m n ⬝ s) ↔ ¬ Live m n := by
  constructor
  · rintro ⟨k,p⟩ h
    induction k using Nat.strongRecOn generalizing m n with
    | ind _ ih =>
      obtain ⟨i,j,x,l,e⟩ := extraNext m n h
      obtain ⟨_,d,r,_⟩ := p.parts e
      exact ih _ d i j r l
  intro h
  have hn : n = 0 := Classical.byContradiction fun k => h (.inr k)
  subst n
  cases m with
  | zero => exact (h (.inl rfl)).elim
  | succ m =>
    apply fin_dead
    rw [has_push (z_succ _ _) _,has_wide (wide_of_ne (by simp[Z]) _)]
    intro k
    rcases lowCases (gChain 0).low .base k with t | ⟨_,q,_⟩
    · exact G_wide 0 t
    · cases q

def extraDecision (m n) : Decidable (FinBT (Z m n ⬝ s)) := by
  have h := extra_iff m n
  unfold Live at h
  exact decidable_of_iff' _ h

end Starling.BT
