import SC.View
import SC.Bound

namespace Starling

theorem HasHead.left {g z} (h : HasHead (g ⬝ z)) : HasHead g := by
  obtain ⟨_,p⟩ := h
  cases p with
  | one => exact ⟨_,.zero⟩
  | two => exact ⟨_,.one _⟩
  | push e => exact ⟨_,e⟩

theorem impossible_head {t a b c d} (e : Eval t (a ⬝ b ⬝ c ⬝ d)) : False := by
  have := e.form
  simp at this

theorem Eval.zero_eq {f} (p : Eval f s) : f = s := by
  cases f with
  | s => rfl
  | app a b =>
    by_cases h : a = s
    · subst a; cases p.one_inv
    obtain ⟨_,_,k⟩ := p.two_of_app _ _ rfl h
    cases k

theorem Eval.one_eq {f x} (p : Eval f (s ⬝ x)) : f = s ⬝ x := by
  cases f with
  | s => cases p
  | app a b =>
    by_cases h : a = s
    · subst a; exact p.one_inv.symm
    obtain ⟨_,_,k⟩ := p.two_of_app _ _ rfl h
    cases k

/-- Decide H(f z) when the head S a S of f is excluded. No recursive
call is needed once the head of f has been found. -/
def extendHead (f z) (guarded : ∀ a, f ≠ s ⬝ a ⬝ s) (p : Decidable (HasHead f)) :
    Decidable (HasHead (f ⬝ z)) :=
  match p with
  | isFalse h => isFalse (fun q => h q.left)
  | isTrue h =>
    let k := witnessedHead f h
    match eq : k.val with
    | s => isTrue (by
        have r : Eval f s := eq ▸ k.property
        rw [r.zero_eq]
        exact ⟨_,.one _⟩)
    | s ⬝ a => isTrue (by
        have r : Eval f (s ⬝ a) := eq ▸ k.property
        rw [r.one_eq]
        exact ⟨_,.two _ _⟩)
    | s ⬝ a ⬝ b =>
      let e : Eval f (s ⬝ a ⬝ b) := eq ▸ k.property
      let nb : b ≠ s := by intro eb; subst b; exact guarded a (last_s e)
      decidable_of_iff' _ ((has_push e z).trans (has_wide (wide_of_ne nb z)))
    | a ⬝ b ⬝ c ⬝ d => False.elim (impossible_head
        (eq ▸ k.property : Eval f (a ⬝ b ⬝ c ⬝ d)))

/-- Total, executable head normalization test, with no numerical certificate. -/
def decideHead (t) : Decidable (HasHead t) :=
  match t with
  | s => isTrue ⟨_,.zero⟩
  | f ⬝ z =>
    match f with
    | s ⬝ a ⬝ s =>
      if hz : z = s then
        let _ := decideHead (a ⬝ z ⬝ (s ⬝ z))
        decidable_of_iff' _ (has_push (.two a s) z)
      else
        let _ := extendHead (a ⬝ z) (s ⬝ z) (by simp [hz]) (decideHead (a ⬝ z))
        decidable_of_iff' _ (has_push (.two a s) z)
    | s => extendHead s z (by simp) (isTrue ⟨_,.zero⟩)
    | s ⬝ u => isTrue ⟨_,.two _ _⟩
    | s ⬝ a ⬝ (u ⬝ v) =>
      extendHead _ _ (by simp) (isTrue ⟨_,.two _ _⟩)
    | a ⬝ b ⬝ c ⬝ d =>
      extendHead _ _ (by simp) (decideHead (a ⬝ b ⬝ c ⬝ d))
termination_by (size t,debt t)
decreasing_by
  all_goals subst_vars
  all_goals first
    | apply Prod.Lex.left; simp only [size]; have := size_pos z; omega
    | have eq : size (s ⬝ a ⬝ s ⬝ s) = size (a ⬝ s ⬝ (s ⬝ s)) := by simp only [size]; omega
      rw [eq]
      exact Prod.Lex.right _ (Step.debt (.root a s s) eq)

end Starling
