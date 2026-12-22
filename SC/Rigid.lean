import SC.Sealed

/-!
A stable application has a unique factorization if its two children have no
common last operand, even allowing arbitrary presentations of those children.
-/
namespace Starling

/-- All presentations of f z as an application have these same two factors. -/
def Rigid (f z : Term) := ∀ ⦃a b⦄, Join (a ⬝ b) (f ⬝ z) → Join a f ∧ Join b z

def Apart (f z : Term) := ∀ x y w, Join (x ⬝ w) f → Join (y ⬝ w) z → False

/-- Inspect the last root contraction, if any. -/
theorem Red.last_root {a b t} (r : Red (a ⬝ b) t) :
    ∃ u v, t = u ⬝ v ∧
      ((Red a u ∧ Red b v) ∨ ∃ x y w, Red (x ⬝ w) u ∧ Red (y ⬝ w) v) := by
  suffices ∀ {src t}, Red src t → ∀ a b, src = a ⬝ b →
      ∃ u v, t = u ⬝ v ∧
        ((Red a u ∧ Red b v) ∨ ∃ x y w, Red (x ⬝ w) u ∧ Red (y ⬝ w) v) from
    this r _ _ rfl
  clear r
  intro src t p
  induction p with
  | refl => rintro a b rfl; exact ⟨_,_,rfl,.inl ⟨.refl _,.refl _⟩⟩
  | cons h _ ih =>
    rintro a b e
    cases e
    cases h with
    | root =>
      obtain ⟨_,_,e,k|k⟩ := ih _ _ rfl
      · exact ⟨_,_,e,.inr ⟨_,_,_,k⟩⟩
      · exact ⟨_,_,e,.inr k⟩
    | left _ m =>
      obtain ⟨_,_,e,k|k⟩ := ih _ _ rfl
      · exact ⟨_,_,e,.inl ⟨.cons m k.1,k.2⟩⟩
      · exact ⟨_,_,e,.inr k⟩
    | right _ m =>
      obtain ⟨_,_,e,k|k⟩ := ih _ _ rfl
      · exact ⟨_,_,e,.inl ⟨k.1,.cons m k.2⟩⟩
      · exact ⟨_,_,e,.inr k⟩

theorem rigid {f z} (h : Stable f) (p : Apart f z) : Rigid f z := by
  rintro a b ⟨_,r,q⟩
  obtain ⟨_,_,rfl,i,j⟩ := h.split q
  obtain ⟨_,_,e,k⟩ := r.last_root
  cases e
  rcases k with ⟨l,m⟩ | ⟨x,y,w,l,m⟩
  · exact ⟨⟨_,l,i⟩,⟨_,m,j⟩⟩
  · exact (p x y w ⟨_,l,i⟩ ⟨_,m,j⟩).elim

theorem Rigid.apart {a b f z} (p : Rigid a b) (q : Rigid f z) (n : ¬ Join b z) :
    Apart (a ⬝ b) (f ⬝ z) :=
  fun _ _ _ l r => n ((p l).2.symm.trans (q r).2)

theorem Rigid.next {a b} (p : Rigid a b) : Apart b (a ⬝ b) := by
  intro x y w h k
  have sub := (Sub.right x w).change (p k).2 h
  exact Sub.irreflexive _ sub

theorem stable_none {a} (h : ¬ HasHead a) : Stable a :=
  fun _ _ e => h ⟨_,e⟩

theorem none_app {a} (h : ¬ HasHead a) (b) : ¬ HasHead (a ⬝ b) :=
  fun e => h e.left

theorem Rigid.factors {f z t} (p : Rigid f z) (h : Join t (f ⬝ z)) :
    ∃ a b, t = a ⬝ b ∧ Join a f ∧ Join b z := by
  cases t with
  | s => cases h.left_s
  | app a b => exact ⟨_,_,rfl,p h⟩

/-- A lower bound on the size of *any* representative. -/
def Costs (t : Term) (n : Nat) := ∀ ⦃u⦄, Join u t → n ≤ size u

theorem Costs.one (t) : Costs t 1 := fun {_} _ => size_pos _

theorem Rigid.costs {f z m n} (p : Rigid f z) (a : Costs f m) (b : Costs z n) :
    Costs (f ⬝ z) (m+n) := by
  intro u j
  obtain ⟨_,_,rfl,i,k⟩ := p.factors j
  exact Nat.add_le_add (a i) (b k)

end Starling
