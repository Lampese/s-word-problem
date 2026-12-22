import SC.WP.Unaries

/-! The two next applications with coefficients b r and (S b) r
cannot coexist on the same right spine under the hypotheses of BASES §2. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r : Q}

/-- Passing through the unary terminus, both before and after application. -/
def Passes (b c : Q) : Prop := Drop b (S ◆ c) ∧ ∀ z, Drop (b ◆ z) (S ◆ c ◆ z)

theorem Passes.one (c) : Passes (S ◆ c) c := ⟨.refl _,fun _ => .refl _⟩
theorem Passes.step (p : Passes b c) : Passes (S ◆ S ◆ b) c :=
  ⟨.step p.1,fun v => by rw [expand]; exact .step (p.2 v)⟩

theorem passFull {p} (k : Row.Pass p) : ∃ c, Passes (cls p) c := by
  induction k with
  | one a => exact ⟨_,.one (cls a)⟩
  | next e _ i =>
    obtain ⟨_,d⟩ := i
    rw [head_eq e]
    exact ⟨_,d.step⟩

theorem Drop.avoidsDead (p : Drop x y) (i : y ⊏ᵣ t) (j : t ⊑ᵣ x)
    (k : Dead t) : False :=
  i.ne ((p.between i.le j).2.stop k.fixed)

theorem Idle.passesAux (p : Idle r) (d : Drop x r) :
    ∀ {b}, x = b ◆ r → ∃ c, Passes b c := by
  induction d with
  | refl => exact fun e => ((under _ _).ne e).elim
  | @step u v r d i =>
    intro b e
    have h : Head (b ◆ r) := e ▸ Head.two _ _
    rcases active_of_head p.fat h with rfl|⟨c,rfl⟩|⟨a,c,rfl,j⟩
    · exact (unary_ne_two _ _ _ e.symm).elim
    · exact ⟨_,.one _⟩
    rcases j.cases' with rfl|⟨t,rfl,_⟩
    · rw [expand] at e
      obtain ⟨_,k⟩ := binary_inj e
      obtain ⟨_,w⟩ := i p k
      exact ⟨_,w.step⟩
    have q : Drop (S ◆ (S ◆ t) ◆ c ◆ r) r := e ▸ Drop.step (a := u) d
    rw [expand,expand] at q
    exact (q.avoidsDead ((under ..).trans (under ..)) (down ..)
      (p.dead (p.fat.mul _))).elim

theorem passes (h : Idle r ∨ Thin b) (d : Drop (b ◆ r) r) : ∃ c, Passes b c := by
  rcases h with p|p
  · exact p.passesAux d rfl
  rcases p.cases' with rfl|⟨_,rfl,_⟩
  · exact ((under ..).ne (d.stop (.one _))).elim
  exact ⟨_,.one _⟩

theorem noShareUnary (p : x ⊑ᵣ b ◆ r) (q : x ⊑ᵣ S ◆ b ◆ r) : x ⊑ᵣ r := by
  rcases p.side (down ..) with i|i
  · exact i
  have k := (down ..).reflectPart p q i
  exact ((under _ _).ne ((Lo.through (down ..) k (.refl _)).stop (.one _))).elim

theorem adjacent_aux (n : Nat) (m : unary b = n)
    (u : Fat r) (v : Idle w) (h : Idle r ∨ Thin b)
    (i : b ◆ r ◆ w ⊑ᵣ t) (j : S ◆ b ◆ r ◆ w ⊑ᵣ t) : False := by
  induction n using Nat.strongRecOn generalizing b r w with
  | ind _ ih =>
    obtain ⟨_,p,q⟩ := i.rays j
    have d := (p.between (noShareUnary p.le q.le) (down ..)).1
    obtain ⟨c,k⟩ := passes h d
    have a := (k.2 r).mul w
    have e := (k.2 w).mul (r ◆ w)
    rw [expand] at j a
    exact ih _ (m ▸ k.1.le.unaryLt) rfl v.fat (idleProduct u v.fat) (.inl v)
      (a.trans i) (e.trans j)

theorem adjacent (u : Fat r) (v : Idle w) (h : Idle r ∨ Thin b)
    (i : b ◆ r ◆ w ⊑ᵣ t) (j : S ◆ b ◆ r ◆ w ⊑ᵣ t) : False :=
  adjacent_aux _ rfl u v h i j

end Starling.WP
