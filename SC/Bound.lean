import SC.Confluence

/-! Any reduction strategy decides reachability of a specified normal target
when cut off above its leaf count. A secondary measure gives a small proof
of termination even for steps that copy S. -/
namespace Starling

def charge (a b : Term) := if b = s then size a else 0
def debt : Term → Nat
  | s => 0
  | a ⬝ b => debt a + debt b + charge a b

theorem size_one {t} (h : size t = 1) : t = s := by
  cases t with
  | s => rfl
  | app a b =>
    have := size_pos a
    have := size_pos b
    rw [size] at h
    omega

theorem Step.same_leaf {a b} (r : Step a b) : a ≠ s ∧ b ≠ s := by cases r <;> simp

theorem Step.debt {a b} (r : Step a b) (h : size a = size b) :
    Starling.debt b < Starling.debt a := by
  induction r with
  | root x y z =>
    simp only [size] at h
    have hz : z = s := size_one (by omega)
    subst z
    simp [Starling.debt, charge, size]
    split <;> split <;> omega
  | left z r ih =>
    rw [size, size] at h
    have eq := Nat.add_right_cancel h
    specialize ih eq
    simp only [Starling.debt, charge, eq]
    omega
  | right f r ih =>
    rw [size, size] at h
    specialize ih (Nat.add_left_cancel h)
    simp only [Starling.debt, charge, r.same_leaf.1, r.same_leaf.2, ite_false]
    omega

abbrev Choice (t : Term) := (Normal t) ⊕' {u // Step t u}

def inner (f z : Term) (no : ∀ a b, f ≠ s ⬝ a ⬝ b) (p : Choice f) (q : Choice z) :
    Choice (f ⬝ z) :=
  match p, q with
  | .inr ⟨_,r⟩, _ => .inr ⟨_,.left z r⟩
  | _, .inr ⟨_,r⟩ => .inr ⟨_,.right _ r⟩
  | .inl nf, .inl nz => .inl (by
      intro u h
      cases h with
      | root a b => exact no a b rfl
      | left _ r => exact nf _ r
      | right _ r => exact nz _ r)

def pick (t : Term) : Choice t :=
  match t with
  | s => .inl (by intro b p; cases p)
  | f ⬝ z =>
    match f with
    | s ⬝ x ⬝ y => .inr ⟨_,.root x y z⟩
    | a ⬝ b ⬝ x ⬝ y =>
      inner _ _ (by simp) (pick (a ⬝ b ⬝ x ⬝ y)) (pick z)
    | s ⬝ x => inner _ _ (by simp) (pick (s ⬝ x)) (pick z)
    | s => inner _ _ (by simp) (pick s) (pick z)
termination_by size t
decreasing_by
  all_goals
    simp only [size]
    first | omega | (have := size_pos z; omega) | (have := size_pos a; omega)

theorem switch_step {t u n} (p : Step t u) (hn : Normal n) (r : Red t n) : Red u n := by
  obtain ⟨w,h,k⟩ := confluent (.single p) r
  rwa [hn.eq k] at h

def toNormal (t n : Term) (hn : Normal n) : Decidable (Red t n) :=
  if ht : size t ≤ size n then
    match pick t with
    | .inl h =>
      if e : n = t then isTrue (e ▸ Red.refl t)
      else isFalse (fun p => e (h.eq p))
    | .inr ⟨u,p⟩ =>
      if hu : size u ≤ size n then
        match toNormal u n hn with
        | isTrue r => isTrue (.cons p r)
        | isFalse h => isFalse (fun r => h (switch_step p hn r))
      else isFalse (fun r => hu (switch_step p hn r).size_le)
  else isFalse (fun r => ht r.size_le)
termination_by (size n - size t, debt t)
decreasing_by
  have := p.size_le
  by_cases he : size t = size u
  · rw [he]; exact Prod.Lex.right _ (p.debt he)
  · apply Prod.Lex.left; omega

end Starling
