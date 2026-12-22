import SC.First
import SC.Sealed

/-!
Any two convertible pure S terms have a least common reduct, ordered by
ordinary finite reduction. No reduction strategy is built into this order.
-/
namespace Starling

def LeastAt (n : Nat) := ∀ {a b t}, Target a b t → size t ≤ n →
  ∃ r, Target a b r ∧ ∀ u, Target a b u → size u ≤ n → Red r u

def ExactFactors (f z g w t) :=
  ∃ a b, Target f g a ∧ Target z w b ∧ Red (a ⬝ b) t

theorem ExactFactors.small {a b t} (r : Red (a ⬝ b) t) :
    size a < size t ∧ size b < size t := by
  have := r.size_le
  have := size_pos a
  have := size_pos b
  rw [size] at *
  omega

/-- Two reductions to a common target, starting with pairwise convertible
factors, can be made to agree on the two factors before touching the root. -/
theorem align_bounded (n) (small : LeastAt n) {t f g z w} (bound : size t ≤ n+1)
    (p : Target (f ⬝ z) (g ⬝ w) t) (l : Join f g) (r : Join z w) :
    ExactFactors f z g w t := by
  rcases p.1.first with h | ⟨_,⟨x,y,e,rfl⟩,i⟩
  · have j := h.sync p.2 r
    obtain ⟨_,_,rfl,u,v⟩ := h
    obtain ⟨_,_,k,o,m⟩ := j
    cases k
    exact ⟨_,_,⟨u,o⟩,⟨v,m⟩,.refl _⟩
  rcases p.2.first with h | ⟨_,⟨x',y',e',rfl⟩,i'⟩
  · obtain ⟨_,_,rfl,_,a⟩ := h
    exact (not_same_after_split (a.join.symm.trans r.symm) i).elim
  obtain ⟨h,k⟩ := l.children e e'
  obtain ⟨m,o,u,v,q⟩ := align_bounded n small bound ⟨i,i'⟩ (h.app r) (k.app r)
  obtain ⟨sm,so⟩ := ExactFactors.small q
  obtain ⟨a,b₁,ha,h₁,i₁⟩ := align_bounded n small (t := m) (by omega) u h r
  obtain ⟨b,b₂,hb,h₂,i₂⟩ := align_bounded n small (t := o) (by omega) v k r
  have s₁ := (ExactFactors.small i₁).2
  have s₂ := (ExactFactors.small i₂).2
  obtain ⟨c,hc,u⟩ := small h₁ (by omega)
  have m₁ := u b₁ h₁ (by omega)
  have m₂ := u b₂ h₂ (by omega)
  refine ⟨s ⬝ a ⬝ b,c,⟨e.red.trans (((Red.refl s).app ha.1).app hb.1),
    e'.red.trans (((Red.refl s).app ha.2).app hb.2)⟩,hc,?_⟩
  exact .cons (.root _ _ _)
    ((((Red.right _ m₁).trans i₁).app ((Red.right _ m₂).trans i₂)).trans q)
termination_by (size t, size t - size z)
decreasing_by
  all_goals first
    | apply Prod.Lex.left; omega
    | apply Prod.Lex.right
      have := size_pos y
      have h := i.size_le
      simp only [size] at *
      omega

def Bounded (n : Nat) (a b) :=
  ∃ r, Target a b r ∧ ∀ u, Target a b u → size u ≤ n → Red r u

theorem Bounded.swap {n a b} (p : Bounded n a b) : Bounded n b a := by
  obtain ⟨r,h,k⟩ := p
  exact ⟨_,h.symm,fun u t => k u t.symm⟩

theorem Bounded.back {n a u b} (p : Bounded n u b) (h : Red a u)
    (k : ∀ t, Target a b t → Red u t) : Bounded n a b := by
  obtain ⟨_,q,e⟩ := p
  exact ⟨_,⟨h.trans q.1,q.2⟩,fun v r => e _ ⟨k _ r,r.2⟩⟩

theorem bounded_apps (n) (small : LeastAt n) {t f g z w} (bound : size t ≤ n+1)
    (p : Target (f ⬝ z) (g ⬝ w) t) : Bounded (n+1) (f ⬝ z) (g ⬝ w) := by
  have j : Join (f ⬝ z) (g ⬝ w) := ⟨_,p⟩
  by_cases k : FixedAt f z (g ⬝ w)
  · by_cases h : FixedAt g w (f ⬝ z)
    · obtain ⟨l,r⟩ := k.both h
      obtain ⟨_,_,u,v,q⟩ := align_bounded n small bound p l r
      obtain ⟨sm,so⟩ := ExactFactors.small q
      obtain ⟨a,ha,ia⟩ := small u (by omega)
      obtain ⟨b,hb,ib⟩ := small v (by omega)
      refine ⟨a ⬝ b,⟨ha.1.app hb.1,ha.2.app hb.2⟩,?_⟩
      intro c hc sc
      obtain ⟨_,_,o,m,e⟩ := align_bounded n small sc hc l r
      obtain ⟨s₁,s₂⟩ := ExactFactors.small e
      exact ((ia _ o (by omega)).app (ib _ m (by omega))).trans e
    · obtain ⟨x,y,e,o⟩ := must_split h j.symm
      have m := o _ p.symm
      have u := bounded_apps n small bound ⟨p.1,m⟩
      exact (u.swap.back (Burst.red ⟨_,_,e,rfl⟩) o).swap
  · obtain ⟨x,y,e,o⟩ := must_split k j
    have m := o _ p
    have u := bounded_apps n small bound ⟨m,p.2⟩
    exact u.back (Burst.red ⟨_,_,e,rfl⟩) o
termination_by (size t - size z) + (size t - size w)
decreasing_by
  all_goals
    have := m.size_le
    have := size_pos y
    simp only [size] at *
    omega

theorem least_at (n) : LeastAt n := by
  induction n with
  | zero =>
    intro a b t _ h
    have := size_pos t
    omega
  | succ n ih =>
    intro a b t p h
    cases a with
    | s =>
      have j : Join s b := ⟨_,p⟩
      obtain rfl := j.left_s
      exact ⟨s,⟨.refl _,.refl _⟩,fun _ m _ => m.1⟩
    | app f z =>
      cases b with
      | s =>
        have j : Join s (f ⬝ z) := ⟨_,p.symm⟩
        cases j.left_s
      | app g w => exact bounded_apps n ih h p

def Least (a b t) := Target a b t ∧ ∀ u, Target a b u → Red t u

theorem Join.least {a b} (j : Join a b) : ∃ t, Least a b t := by
  obtain ⟨w,h,k⟩ := j
  obtain ⟨t,p,q⟩ := least_at (size w) (a := a) (b := b) ⟨h,k⟩ (Nat.le_refl _)
  refine ⟨_,p,?_⟩
  intro u r
  obtain ⟨_,l,i⟩ := least_at (size u + size w) r (by omega)
  exact (q _ l (i w ⟨h,k⟩ (by omega)).size_le).trans (i u r (by omega))

theorem factors_of_target {t f z g w} (p : Target (f ⬝ z) (g ⬝ w) t)
    (l : Join f g) (r : Join z w) : ExactFactors f z g w t :=
  align_bounded (size t) (least_at _) (by omega) p l r

theorem Least.app {f z g w a b} (p : Least f g a) (q : Least z w b) :
    Least (f ⬝ z) (g ⬝ w) (a ⬝ b) := by
  refine ⟨⟨p.1.1.app q.1.1,p.1.2.app q.1.2⟩,?_⟩
  intro t r
  obtain ⟨_,_,l,h,u⟩ := factors_of_target r ⟨_,p.1⟩ ⟨_,q.1⟩
  exact ((p.2 _ l).app (q.2 _ h)).trans u

theorem Red.eq_or_debt {a b} (r : Red a b) (h : size a = size b) :
    a = b ∨ debt b < debt a := by
  induction r with
  | refl => exact .inl rfl
  | cons p q ih =>
    have := p.size_le
    have := q.size_le
    have := p.debt (by omega)
    rcases ih (by omega) with rfl | k <;> omega

theorem Red.antisymm {a b} (p : Red a b) (q : Red b a) : a = b := by
  have e := Nat.le_antisymm p.size_le q.size_le
  rcases p.eq_or_debt e with rfl | h
  · rfl
  rcases q.eq_or_debt e.symm with rfl | k
  · rfl
  omega

theorem Least.unique {a b t u} (p : Least a b t) (q : Least a b u) : t = u :=
  (p.2 _ q.1).antisymm (q.2 _ p.1)

theorem Join.unique_least {a b} (p : Join a b) :
    ∃ t, Least a b t ∧ ∀ u, Least a b u → u = t := by
  obtain ⟨_,h⟩ := p.least
  exact ⟨_,h,fun _ e => e.unique h⟩

end Starling
