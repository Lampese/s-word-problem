import SC.Extra

/-! Inspect a finite presentation and decide finiteness of its Böhm tree. -/
namespace Starling.BT

instance decTall (t) : Decidable (Tall t) := by unfold Tall; infer_instance

instance decChain (t : Term) : Decidable (Chain t) :=
  match t with
  | s ⬝ a ⬝ b =>
    let _ := decChain b
    decidable_of_iff (Tall a ∧ Tall b ∨ Tower a ∧ Chain b) (by
      constructor
      · rintro (⟨p,q⟩|⟨p,q⟩)
        · exact .base p q
        exact .more p q
      intro h; cases h with
      | base p q => exact .inl ⟨p,q⟩
      | more p q => exact .inr ⟨p,q⟩)
  | s => isFalse (by intro h; cases h)
  | x ⬝ y ⬝ z ⬝ v => isFalse (by intro h; cases h)
  | s ⬝ _ => isFalse (by intro h; cases h)

theorem one_iff {a} : Form (s ⬝ a) ↔ Form a := by
  refine ⟨?_,Form.one⟩
  intro p
  cases p with
  | one h => exact h
  | dead h => exact (h ⟨_,.one _⟩).elim
  | pair h => cases h

theorem two_iff {a b} : Form (s ⬝ a ⬝ b) ↔ Form a ∧ Form b := by
  refine ⟨?_,fun h => .two h.1 h.2⟩
  intro p
  generalize e : s ⬝ a ⬝ b = t at p
  cases p with
  | two l r => cases e; exact ⟨l,r⟩
  | dead h => cases e; exact (h ⟨_,.two _ _⟩).elim
  | zero | one => cases e
  | pair h => cases e; cases h
  | extra i j => exact ((G_wide i).ne (Term.app.inj (Term.app.inj e.symm).1).1).elim

def Extra (f z) := z = s ∧ (numberZ f).isSome = true
instance decExtra (f z) : Decidable (Extra f z) := by unfold Extra; infer_instance

theorem Extra.shape {f z} (q : Extra f z) : ∃ i j, f = Z i j ∧ z = s := by
  obtain ⟨h,n⟩ := q
  obtain ⟨⟨i,j⟩,k⟩ := Option.isSome_iff_exists.mp n
  exact ⟨i,j,numberZ_ok k,h⟩

theorem deep_iff {a b c d} : Form (a ⬝ b ⬝ c ⬝ d) ↔
    ¬HasHead (a ⬝ b ⬝ c ⬝ d) ∨ (Chain (a ⬝ b ⬝ c) ∧ Chain d) ∨ Extra (a ⬝ b ⬝ c) d := by
  constructor
  · intro p
    generalize e : a ⬝ b ⬝ c ⬝ d = t at p
    cases p with
    | dead h => cases e; exact .inl h
    | zero | one | two => cases e
    | pair x y => cases e; exact .inr (.inl ⟨x,y⟩)
    | extra i j =>
      obtain ⟨l,rfl⟩ := Term.app.inj e
      exact .inr (.inr ⟨rfl,by rw [l,numberZ_done]; rfl⟩)
  rintro (h|⟨p,q⟩|k)
  · exact .dead h
  · exact .pair p q
  obtain ⟨i,j,h,rfl⟩ := k.shape
  rw [h]; exact .extra i j

instance decForm (t : Term) : Decidable (Form t) :=
  match t with
  | s => isTrue .zero
  | s ⬝ a =>
    let _ := decForm a
    decidable_of_iff' _ one_iff
  | s ⬝ a ⬝ b =>
    let _ := decForm a
    let _ := decForm b
    decidable_of_iff' _ two_iff
  | a ⬝ b ⬝ c ⬝ d =>
    let _ := decideHead (a ⬝ b ⬝ c ⬝ d)
    decidable_of_iff' _ deep_iff

def inspectExtra (f z) (p : Extra f z) : Decidable (FinBT (f ⬝ z)) :=
  match h : numberZ f with
  | none => False.elim (by have k := p.2; simp [h] at k)
  | some (m,n) => by
    rw [numberZ_ok h,p.1]
    exact extraDecision m n

def presented (t) (r : Form t) : Decidable (FinBT t) :=
  match t with
  | s => isTrue fin_s
  | s ⬝ a =>
    let _ := presented a (one_iff.mp r)
    decidable_of_iff' _ fin_one
  | s ⬝ a ⬝ b =>
    let _ := presented a (two_iff.mp r).1
    let _ := presented b (two_iff.mp r).2
    decidable_of_iff' _ (fin_eval (.two a b))
  | a ⬝ b ⬝ c ⬝ d =>
    if h : Extra (a ⬝ b ⬝ c) d then inspectExtra _ _ h
    else if k : Chain (a ⬝ b ⬝ c) ∧ Chain d then chainDecision _ _ k.1 k.2
    else isTrue (fin_dead (by
      rcases deep_iff.mp r with p|p|p
      · exact p
      · exact (k p).elim
      exact (h p).elim))

end Starling.BT
