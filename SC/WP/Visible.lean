import SC.WP.Heads

/-! Light arguments, second-child paths and ordered first children.
The visible relation intentionally stops at a unary node. -/
namespace Starling.WP
variable {x y z f a b c d t u v : Q}

inductive Light : Q → Prop where
  | s : Light S
  | two {a b : Q} : Thin a → Light b → Light (S ◆ a ◆ b)

def Heavy (x : Q) : Prop := ¬ Light x
def Cold (x : Q) : Prop := ¬ Drop x S
def Sheltered (x : Q) : Prop := ∃ y, Idle y ∧ y ⊑ᵣ x

theorem Light.hot (p : Light x) : Drop x S := by
  induction p with
  | s => exact .refl _
  | two _ _ i => exact .step i

theorem Light.down (p : Light x) (h : y ⊑ᵣ x) : Light y := by
  induction p with
  | s => rw [h.antisymm (least _)]; exact .s
  | two t b i =>
    rcases (Fixed.one _).under h with rfl|k
    · exact .two t b
    exact i k

theorem Light.fat (p : Light x) (h : x ≠ S) : Fat x := by
  cases p with
  | s => contradiction
  | two => exact .two _ _

theorem Light.active (p : Light x) : Active x := by
  cases p with
  | s => exact .s
  | two t => exact .two t _

theorem Light.parts (p : Light (S ◆ a ◆ b)) : Thin a ∧ Light b := by
  generalize e : S ◆ a ◆ b = t at p
  cases p with
  | s => exact (app_ne_s _ _ e).elim
  | two k l =>
    obtain ⟨rfl,rfl⟩ := binary_inj e
    exact ⟨k,l⟩

theorem Heavy.up (p : Heavy x) (h : x ⊑ᵣ y) : Heavy y := fun k => p (k.down h)
theorem Heavy.add (p : Heavy x) (f : Q) : Heavy (f ◆ x) := p.up (down ..)
theorem Cold.heavy (p : Cold x) : Heavy x := fun k => p k.hot
theorem Idle.heavy (h : Idle x) : Heavy x := fun p => h p.active
theorem Dead.cold (p : Dead x) : Cold x :=
  fun k => p ((k.stop p.fixed) ▸ Head.s)
theorem Cold.one (a : Q) : Cold (S ◆ a) :=
  fun h => app_ne_s _ _ (h.stop (.one _)).symm

theorem Cold.up (p : Cold x) (h : x ⊑ᵣ y) : Cold y :=
  fun k => p (k.between (least _) h).2
theorem Cold.add (p : Cold x) (f : Q) : Cold (f ◆ x) := p.up (down ..)
theorem Cold.drop (p : Cold x) (k : Drop x y) : Cold y := fun h => p (k.trans h)
theorem Cold.ne (p : Cold x) : x ≠ S := by rintro rfl; exact p (.refl _)
theorem Drop.coldMul (p : Drop x S) (y : Q) : Cold (x ◆ y) :=
  (Cold.one y).up (p.mul y)

theorem Sheltered.up (p : Sheltered x) (h : x ⊑ᵣ y) : Sheltered y := by
  obtain ⟨_,d,k⟩ := p
  exact ⟨_,d,k.trans h⟩

theorem Sheltered.add (p : Sheltered x) (f : Q) : Sheltered (f ◆ x) := p.up (down ..)

theorem Sheltered.fat (p : Sheltered x) : Fat x := by
  obtain ⟨_,d,k⟩ := p
  exact d.fat.up k

theorem Sheltered.child (p : Sheltered (f ◆ z)) (h : Active (f ◆ z)) (k : Fixed f) :
    Sheltered z := by
  obtain ⟨_,d,a⟩ := p
  rcases k.under a with rfl|j
  · exact (d h).elim
  exact ⟨_,d,j⟩

theorem Drop.light (p : Drop x S) (n : ¬Sheltered x) : Light x := by
  suffices ∀ {y}, Drop x y → y = S → Light x from this p rfl
  intro y h
  clear p
  induction h with
  | refl => rintro rfl; exact .s
  | @step a b c _ i =>
    intro e
    have d : Thin a := Classical.byContradiction fun k => n ⟨_,Fat.idleTwo k b,.refl _⟩
    exact .two d (i (fun q => n (q.add _)) e)

theorem Heavy.either (h : Heavy x) : Cold x ∨ Sheltered x := by
  by_cases k : Drop x S
  · exact .inr (Classical.byContradiction fun n => h (k.light n))
  exact .inl k

inductive Reach : Q → Q → Prop where
  | refl (a : Q) : Reach a a
  | right {a b c : Q} : Reach c b → Reach c (S ◆ a ◆ b)
  | left {a b c : Q} : a ⊑ᵣ b → Reach c a → Reach c (S ◆ a ◆ b)

scoped infix:50 " ≼ᵥ " => Starling.WP.Reach

theorem Reach.le (p : x ≼ᵥ y) : x ⊑ᵣ y := by
  induction p with
  | refl => exact .refl _
  | right _ i => exact i.trans (down ..)
  | left h _ i => exact (i.trans h).trans (down ..)

theorem Reach.trans (p : x ≼ᵥ y) (q : y ≼ᵥ z) : x ≼ᵥ z := by
  induction q with
  | refl => exact p
  | right _ i => exact .right (i p)
  | left h _ i => exact .left h (i p)

theorem Drop.reach (p : Drop x y) : y ≼ᵥ x := by
  induction p with
  | refl => exact .refl _
  | step _ i => exact .right i

theorem Reach.binary (p : x ≼ᵥ S ◆ a ◆ b) :
    x = S ◆ a ◆ b ∨ x ≼ᵥ b ∨ (a ⊑ᵣ b ∧ x ≼ᵥ a) := by
  generalize e : S ◆ a ◆ b = v at p ⊢
  cases p with
  | refl => exact .inl rfl
  | right h =>
    obtain ⟨rfl,rfl⟩ := binary_inj e
    exact .inr (.inl h)
  | left k h =>
    obtain ⟨rfl,rfl⟩ := binary_inj e
    exact .inr (.inr ⟨k,h⟩)

theorem Reach.fixed (h : x ≼ᵥ y) (k : Fixed y) : x = y := by
  cases h with
  | refl => rfl
  | right | left => exact (k _ _ rfl).elim

theorem Reach.preserve {P : Q → Prop} (p : x ≼ᵥ y) (q : P y)
    (step : ∀ {a b}, P (S ◆ a ◆ b) → P b ∧ (a ⊑ᵣ b → P a)) : P x := by
  induction p with
  | refl => exact q
  | right _ i => exact i (step q).1
  | left h _ i => exact i ((step q).2 h)

structure Quiet (x : Q) : Prop where
  one : ∀ {a}, ¬(S ◆ a ≼ᵥ x)
  two : ∀ {a b}, S ◆ a ◆ b ≼ᵥ x → a ⊑ᵣ b

theorem Quiet.down (p : Quiet x) (h : y ≼ᵥ x) : Quiet y :=
  ⟨fun k => p.one (k.trans h),fun k => p.two (k.trans h)⟩

theorem Dead.quiet (p : Dead x) : Quiet x :=
  ⟨fun k => p ((k.fixed p.fixed) ▸ Head.one _),
   fun k => (p ((k.fixed p.fixed) ▸ Head.two _ _)).elim⟩

theorem quiet_of_closed {P : Q → Prop} (p : P x)
    (h : ∀ {a}, P a → Dead a ∨ ∃ b c, a = S ◆ b ◆ c ∧ b ⊑ᵣ c ∧ P b ∧ P c) :
    Quiet x := by
  have inv : ∀ {y}, y ≼ᵥ x → P y := by
    intro y r
    apply r.preserve p
    intro a b q
    obtain k|⟨_,_,e,_,u,v⟩ := h q
    · exact (k (.two _ _)).elim
    obtain ⟨rfl,rfl⟩ := binary_inj e
    exact ⟨v,fun _ => u⟩
  constructor
  · intro a t
    obtain k|⟨_,_,e,_⟩ := h (inv t)
    · exact k (.one _)
    exact unary_ne_two _ _ _ e
  intro a b t
  obtain k|⟨_,_,e,l,_⟩ := h (inv t)
  · exact (k (.two _ _)).elim
  obtain ⟨rfl,rfl⟩ := binary_inj e
  exact l

end Starling.WP
