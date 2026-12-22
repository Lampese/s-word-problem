import SC.WP.Basic

/-! A sufficient criterion for a set of additional operators, COVER (12).
Only a one-step closure condition is imposed, even for infinite rays. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q} {D B C A : Class}

inductive Shape (B : Class) : Class where
  | link {a : Q} : Link a → Shape B a
  | own {a : Q} : B a → Shape B a
  | tower {t u : Q} : Thin t → B u → Shape B (S ◆ t ◆ u)

structure Pool (B : Class) : Prop where
  idle : ∀ {f}, B f → Idle f
  form : ∀ {f}, B f → Dead f ∨ ∃ a b, f = S ◆ a ◆ b ∧ a ⊑ᵣ b ∧ Shape B a ∧ B b

theorem Pool.parts (h : Pool B) (k : B (S ◆ a ◆ b)) : a ⊑ᵣ b ∧ Shape B a ∧ B b := by
  obtain d|⟨_,_,e,r⟩ := h.form k
  · exact (d (.two _ _)).elim
  obtain ⟨rfl,rfl⟩ := binary_inj e
  exact r

theorem Pool.drop (h : Pool B) (i : B f) (j : Drop f t) : B t := by
  induction j with
  | refl => exact i
  | step _ k => exact k (h.parts i).2.2

theorem Pool.cold (h : Pool B) (i : B f) : Cold f :=
  fun k => h.idle (h.drop i k) .s

/-- A hot product would have to pass an immediately adjacent binary
head above the base. Its left factor would come from a unary operator
in the pool, which is impossible. -/
theorem Pool.coldApp (h : Pool B) (i : B f) (z : Q) : Cold (f ◆ z) := by
  intro k
  obtain ⟨_,d⟩ := (k.between (least z) (down ..)).1.before (under ..)
  exact h.idle (h.drop i (d.le.terminal (.one _))) (.one _)

theorem Pool.stripped (h : Pool B) (i : B f) (z : Q) : Stripped z (f ◆ z) := by
  intro x p q
  obtain ⟨_,d,k⟩ := p.first q
  exact ((h.coldApp (h.drop i d) _).up k).heavy

theorem Pool.shapeFat (h : Pool B) (k : Shape B a) : Fat a := by
  cases k with
  | link i => exact i.fat
  | own i => exact (h.idle i).fat
  | tower => exact .two _ _

theorem Pool.shapeCold (h : Pool B) (k : Shape B a) : Cold a := by
  cases k with
  | link i => exact i.cold
  | own i => exact h.cold i
  | tower _ i => exact (h.cold i).add _

theorem coldReady (p : Fat f) (c : Cold f) (h : Active (f ◆ S)) :
    ∃ t, f = S ◆ S ◆ t := by
  by_cases k : Head f
  · rcases k with rfl|⟨_,rfl⟩|⟨a,b,rfl⟩
    · exact (p .s).elim
    · have r : Fat _ := fun t => p (Thin.add t)
      exact (r.idleTwo _ h).elim
    have d : b ≠ S := (c.drop (.step (.refl _))).ne
    rw [expand] at h
    cases (thin_of_active (fat_of_ne d _) h).ofApp.1
    exact ⟨_,rfl⟩
  exact (Dead.up k _ h.head).elim

theorem Pool.idleApp (h : Pool B) (i : B f) (k : Light z) : Idle (f ◆ z) := by
  by_cases n : z = S
  · subst z
    intro w
    obtain ⟨_,e⟩ := coldReady (h.idle i).fat (h.cold i) w
    exact h.idle i (e.symm ▸ Active.two .s _)
  exact (h.idle i).dead (k.fat n) |>.idle

theorem Pool.ready (h : Pool B) (k : Shape B a) (i : Active (a ◆ S)) :
    ∃ t, a = S ◆ S ◆ t ∧ Shape B t := by
  obtain ⟨_,e⟩ := coldReady (h.shapeFat k) (h.shapeCold k) i
  cases k with
  | link l =>
    cases l with
    | seed => exact (app_ne_s _ _ (binary_inj e).1).elim
    | more _ m => exact ⟨_,congrArg (fun x => S ◆ x ◆ _) (binary_inj e).1,.link m⟩
  | own p => exact (h.idle p (e.symm ▸ Active.two .s _)).elim
  | tower _ p => exact ⟨_,congrArg (fun x => S ◆ x ◆ _) (binary_inj e).1,.own p⟩

def ShapesAt (B : Class) (t : Q) : Prop :=
  (∃ f, B f ∧ t = f ◆ S) ∨
    ∃ a b, Shape B a ∧ B b ∧ t = a ◆ S ◆ (b ◆ S)

theorem Pool.atTwo (h : Pool B) (k : Shape B a) (i : B b) :
    Dead (a ◆ S ◆ (b ◆ S)) ∨
      ∃ x y, a ◆ S ◆ (b ◆ S) = S ◆ x ◆ y ∧ x ⊑ᵣ y ∧ ShapesAt B x ∧ ShapesAt B y := by
  by_cases q : Head (a ◆ S ◆ (b ◆ S))
  · obtain ⟨t,rfl,p⟩ := h.ready k (active_of_head (h.idleApp i .s).fat q)
    rw [expand,expand]
    exact .inr ⟨_,_,rfl,down ..,.inl ⟨_,i,rfl⟩,.inr ⟨_,_,p,i,rfl⟩⟩
  exact .inl q

theorem Pool.quiet (h : Pool B) (i : B f) (k : Light z) : Quiet (f ◆ z) := by
  by_cases n : z = S
  · subst z
    apply quiet_of_closed (P := ShapesAt B) (.inl ⟨_,i,rfl⟩)
    rintro _ (⟨_,q,rfl⟩|⟨_,_,p,q,rfl⟩)
    · obtain d|⟨_,_,rfl,_,a,b⟩ := h.form q
      · exact .inl (d.up _)
      rw [expand]
      exact h.atTwo a b
    exact h.atTwo p q
  exact ((h.idle i).dead (k.fat n)).quiet

end Starling.WP
