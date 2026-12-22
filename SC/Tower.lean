import SC.Term

/-! A tower is S, S S, S (S S), and so forth. No finite algebra is used here. -/
namespace Starling

abbrev Iₛ := s ⬝ s
abbrev Jₛ := s ⬝ Iₛ
abbrev Kₛ := s ⬝ Jₛ

inductive Tower : Term → Prop where
  | base : Tower s
  | succ {a} : Tower a → Tower (s ⬝ a)

def Wide (t : Term) := ¬ Tower t

theorem Tower.inv {a b} (h : Tower (a ⬝ b)) : a = s ∧ Tower b := by
  cases h
  exact ⟨rfl,by assumption⟩

theorem Wide.ne {a} (h : Wide a) : a ≠ s := by rintro rfl; exact h .base

theorem Wide.up {z} (h : Wide z) (f) : Wide (f ⬝ z) := fun p => h p.inv.2

theorem wide_of_ne {f} (h : f ≠ s) (z) : Wide (f ⬝ z) := fun p => h p.inv.1

theorem no_tower_two {x y} : Wide (s ⬝ x ⬝ y) := wide_of_ne (by simp) _

theorem Tower.no_eval2 {t x y} (h : Tower t) (p : Eval t (s ⬝ x ⬝ y)) : False := by
  cases h with
  | base => cases p
  | succ => cases p.one_inv

/-- A head form S S b cannot conceal growth of b. A nontrivial last
argument forces the head form to have been present already. -/
theorem ss_info {t u} (e : Eval t u) :
    ∀ b, u = s ⬝ s ⬝ b → size t = 2 + size b ∧
      ∀ f z, t = f ⬝ z → z ≠ s → f = s ⬝ s ∧ b = z := by
  induction e with
  | zero | one => simp
  | two a b =>
    rintro j h
    cases h
    refine ⟨by simp [size],?_⟩
    rintro f z h _
    cases h
    exact ⟨rfl,rfl⟩
  | @push f a b z u p q ih iq =>
    rintro j rfl
    obtain ⟨he,hj⟩ := (iq _ rfl).2 _ _ rfl (by simp)
    cases he
    subst j
    have d := (ih _ rfl).1
    refine ⟨by simp only [size]; omega,?_⟩
    intro g w hw
    cases hw
    simp

theorem Eval.has_last {t u} (p : Eval t u) :
    ∀ x y, u = s ⬝ x ⬝ y → ∀ g z, t = g ⬝ z →
      (g = s ⬝ x ∧ y = z) ∨ (∃ f, y = f ⬝ x ∧ (Tower x → Tower z) ∧ size z ≤ size x) := by
  induction p with
  | zero | one => simp
  | two a b => rintro _ _ h _ _ r; cases r; cases h; exact .inl ⟨rfl,rfl⟩
  | @push f a b z u p q _ ih =>
    rintro x y e _ _ eq
    cases eq
    rcases ih x y e _ _ rfl with ⟨g,yz⟩ | ⟨k,h,kz,sz⟩
    · cases g
      exact .inr ⟨_,yz,id,Nat.le_refl _⟩
    · have := size_pos b
      rw [size] at sz
      exact .inr ⟨_,h,fun hx => (kz hx).inv.2,by omega⟩

theorem Eval.two_of_app {t u} (p : Eval t u) :
    ∀ a b, t = a ⬝ b → a ≠ s → ∃ x y, u = s ⬝ x ⬝ y := by
  induction p with
  | zero => simp
  | one => rintro _ _ p h; cases p; contradiction
  | two => exact fun _ _ _ _ => ⟨_,_,rfl⟩
  | push _ _ _ ih => exact fun _ _ _ _ => ih _ _ rfl (by simp)

theorem Eval.wide_edges {t u} (e : Eval t u) :
    (∀ g z, t = g ⬝ z → Wide g → Wide z → ∃ x y, u = s ⬝ x ⬝ y ∧ Wide x) ∧
    (∀ a b c, t = a ⬝ b ⬝ c → Wide a → Wide b → Wide c → False) := by
  induction e with
  | zero => simp
  | one =>
    constructor
    · rintro _ _ p h _; cases p; exact (h .base).elim
    · simp
  | two x y =>
    constructor
    · rintro _ _ p h _; cases p; exact ⟨_,_,rfl,fun k => h (.succ k)⟩
    · rintro _ _ _ p h; cases p; exact (h .base).elim
  | @push f a b z u p q ip iq =>
    constructor
    · rintro _ _ r _ hz
      cases r
      obtain ⟨x,y,h⟩ := q.two_of_app _ _ rfl (by simp)
      refine ⟨x,y,h,?_⟩
      rcases q.has_last _ _ h _ _ rfl with ⟨k,_⟩ | ⟨_,_,k,_⟩
      · cases k; assumption
      · exact fun tx => hz (k tx).inv.2
    · rintro _ _ _ r h k m
      cases r
      obtain ⟨_,_,l,w⟩ := ip.1 _ _ rfl h k
      cases l
      exact iq.2 _ _ _ rfl w m (m.up _)

theorem Eval.no_three {a b c u} (e : Eval (a ⬝ b ⬝ c) u)
    (ha : Wide a) (hb : Wide b) (hc : Wide c) : False :=
  e.wide_edges.2 _ _ _ rfl ha hb hc

/-- Only steps with a tower in the first position count. -/
inductive TowerDown : Term → Term → Prop where
  | step {t x y} : Eval t (s ⬝ x ⬝ y) → Tower x → TowerDown y t

theorem tower_edge {t u} (e : Eval t u) :
    ∀ a b z x y, t = a ⬝ z ⬝ (b ⬝ z) → u = s ⬝ x ⬝ y → Tower x →
      Tower z ∧ (z ≠ s ∨ a ≠ s → x ≠ s) ∧
      ∃ p, y = p ⬝ x ∧ (a ≠ s → z ≠ s → Tower p) := by
  induction e with
  | zero | one => simp
  | two i j =>
    rintro a b z x y h g sm
    cases h
    cases g
    exact ⟨sm,by simp,b,rfl,by simp⟩
  | @push f i j w u p q _ iq =>
    rintro a b z x y h g sm
    cases h
    obtain ⟨hz,hx,m,rfl,hm⟩ := iq _ _ _ _ _ rfl g sm
    refine ⟨hz.inv.2,fun _ => hx (by simp),m,rfl,?_⟩
    intro _ nz
    by_cases hi : i = s
    · subst i
      obtain ⟨_,rfl⟩ := (ss_info p _ rfl).2 _ _ rfl nz
      have hj := q.two_inv
      rw [g] at hj
      cases hj
      exact hz.inv.2
    · exact hm hi (by simp)

theorem tower_acc {t} (h : Tower t) : Acc TowerDown t :=
  .intro _ (by rintro _ ⟨e,_⟩; exact (h.no_eval2 e).elim)

theorem tower_pair_acc {f z} (hf : Tower f) (hz : Tower z) : Acc TowerDown (f ⬝ z) := by
  refine .intro _ ?_
  rintro _ ⟨e,_⟩
  cases e with
  | two => exact tower_acc hz
  | push p => exact (hf.no_eval2 p).elim

theorem tower_arg_acc (f z) (hz : Tower z) : Acc TowerDown (f ⬝ z) := by
  refine .intro _ ?_
  rintro y ⟨e,sx⟩
  cases e with
  | two => exact tower_acc hz
  | @push _ a b _ _ p q =>
    by_cases ha : a = s
    · subst a
      have d := (ss_info p _ rfl).1
      cases q.two_inv
      exact tower_arg_acc b z hz
    · obtain ⟨_,hx,m,rfl,hm⟩ := tower_edge q _ _ _ _ _ rfl rfl sx
      by_cases h : z = s
      · have ns := hx (.inr ha)
        exact tower_arg_acc m _ sx
      · exact tower_pair_acc (hm ha h) sx
termination_by ((if z = s then 1 else 0 : Nat), size f)
decreasing_by
    · apply Prod.Lex.right; omega
    · apply Prod.Lex.left; simp [h,ns]

theorem towerDown_acc (t) : Acc TowerDown t := by
  induction t with
  | s => exact tower_acc .base
  | app f z _ ih =>
    refine .intro _ ?_
    rintro y ⟨e,sx⟩
    cases e with
    | two => exact ih
    | push p q =>
      have hz := (tower_edge q _ _ _ _ _ rfl rfl sx).1
      exact (tower_arg_acc f z hz).inv (.step (.push p q) sx)

end Starling
