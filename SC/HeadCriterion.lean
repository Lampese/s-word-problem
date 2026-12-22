import SC.Tower

/-!
A table-free head test. A term is ready if it can head-normalize when
applied to one wide argument. Testing readiness requires at most two
exceptional root contractions, plus two simple syntactic predicates.
-/

namespace Starling

def HasHead (t : Term) := ∃ u, Eval t u
def TwoS (t : Term) := ∃ b, Eval t (s ⬝ s ⬝ b)
def Ready (t : Term) := t = s ∨ (∃ x, t = s ⬝ x) ∨
    ∃ x y, Eval t (s ⬝ x ⬝ y) ∧ Tower x

theorem Eval.unpush {f a b z u} (p : Eval f (s ⬝ a ⬝ b)) (q : Eval (f ⬝ z) u) :
    Eval (a ⬝ z ⬝ (b ⬝ z)) u := by
  cases q with
  | one => cases p
  | two => cases p.one_inv
  | push k r => cases p.unique k; exact r

theorem has_push {f a b} (e : Eval f (s ⬝ a ⬝ b)) (z) :
    HasHead (f ⬝ z) ↔ HasHead (a ⬝ z ⬝ (b ⬝ z)) :=
  ⟨fun ⟨_,q⟩ => ⟨_,e.unpush q⟩,fun ⟨_,q⟩ => ⟨_,.push e q⟩⟩

theorem ready_push {f a b} (e : Eval f (s ⬝ a ⬝ b)) (z) :
    Ready (f ⬝ z) ↔ Ready (a ⬝ z ⬝ (b ⬝ z)) := by
  constructor
  · rintro (h | ⟨_,h⟩ | ⟨_,_,p,r⟩)
    · contradiction
    · cases h; cases e
    · exact .inr (.inr ⟨_,_,e.unpush p,r⟩)
  · rintro (h | ⟨_,h⟩ | ⟨_,_,p,r⟩)
    · contradiction
    · cases h
    · exact .inr (.inr ⟨_,_,.push e p,r⟩)

theorem Tower.accept {a} (h : Tower a) (b c) : HasHead (s ⬝ a ⬝ b ⬝ c) := by
  induction h generalizing b c with
  | base => exact ⟨_,.push (.two _ _) (.two _ _)⟩
  | succ _ ih => exact (has_push (.two _ _) _).mpr (ih _ _)

theorem has_wide {g z} (w : Wide z) : HasHead (g ⬝ z) ↔ Ready g := by
  constructor
  · rintro ⟨_,p⟩
    cases p with
    | one => exact .inl rfl
    | two => exact .inr (.inl ⟨_,rfl⟩)
    | push p q =>
      exact .inr (.inr ⟨_,_,p,Classical.byContradiction fun h => q.no_three h w (w.up _)⟩)
  · rintro (rfl | ⟨_,rfl⟩ | ⟨_,_,e,t⟩)
    · exact ⟨_,.one _⟩
    · exact ⟨_,.two _ _⟩
    · exact (has_push e z).mpr ((has_push (.two _ _) z).mp (t.accept _ _))

theorem Tower.ready {g} (h : Tower g) (z) : Ready (g ⬝ z) := by
  cases h with
  | base => exact .inr (.inl ⟨_,rfl⟩)
  | succ k => exact .inr (.inr ⟨_,_,.two _ _,k⟩)

theorem ready_wide {g z} (w : Wide z) : Ready (g ⬝ z) ↔ Tower g := by
  refine ⟨?_,fun t => t.ready z⟩
  rintro (h | ⟨_,h⟩ | ⟨_,_,e,t⟩)
  · contradiction
  · cases h; exact .base
  · rcases e.has_last _ _ rfl _ _ rfl with ⟨rfl,_⟩ | ⟨_,_,k,_⟩
    · exact .succ t
    · exact (w (k t)).elim

theorem last_s {f x} (e : Eval f (s ⬝ x ⬝ s)) : f = s ⬝ x ⬝ s := by
  cases e with
  | two => rfl
  | push _ q =>
    rcases q.has_last _ _ rfl _ _ rfl with ⟨_,h⟩ | ⟨_,h,_⟩ <;> cases h

theorem twoS_app {f z} : TwoS (f ⬝ z) ↔ (f = Iₛ ∨ z = s ∧ TwoS f) := by
  constructor
  · rintro ⟨b,e⟩
    cases e with
    | two => exact .inl rfl
    | @push _ x y _ _ p q =>
      rcases q.has_last _ _ rfl _ _ rfl with ⟨eq,_⟩ | ⟨_,_,_,le⟩
      · cases eq; exact .inr ⟨rfl,_,p⟩
      · have := size_pos y
        have := size_pos z
        simp only [size] at le
        omega
  · rintro (rfl | ⟨rfl,_,p⟩)
    · exact ⟨_,.two _ _⟩
    · exact ⟨_,.push p (.two _ _)⟩

theorem tower_app {f z} : Tower (f ⬝ z) ↔ f = s ∧ Tower z := by
  refine ⟨Tower.inv,?_⟩
  rintro ⟨rfl,h⟩
  exact .succ h

instance decTower (t : Term) : Decidable (Tower t) :=
  match t with
  | s => isTrue .base
  | _a ⬝ z =>
    let _ := decTower z
    decidable_of_iff' _ tower_app

instance decTwoS (t : Term) : Decidable (TwoS t) :=
  match t with
  | s => isFalse (by rintro ⟨_,p⟩; cases p)
  | a ⬝ z =>
    let _ := decTwoS a
    decidable_of_iff' _ twoS_app

def Basic (f) := Tower f ∨ TwoS f
instance decBasic (f) : Decidable (Basic f) := by unfold Basic; infer_instance

theorem ready_tower {f z} (t : Tower z) :
    Ready (f ⬝ z) ↔ Basic f ∨ ∃ p, f = s ⬝ p ⬝ s ∧ Ready (p ⬝ z ⬝ (s ⬝ z)) := by
  constructor
  · rintro (h | ⟨_,h⟩ | ⟨_,_,e,u⟩)
    · contradiction
    · cases h; exact .inl (.inl .base)
    · cases e with
      | two => exact .inl (.inl (.succ u))
      | @push _ x y _ _ p q =>
        have r : Ready (x ⬝ z ⬝ (y ⬝ z)) := .inr (.inr ⟨_,_,q,u⟩)
        by_cases h : y = s
        · subst y; exact .inr ⟨_,last_s p,r⟩
        · have e := (ready_wide (wide_of_ne h _)).mp r
          obtain rfl := e.inv.1
          exact .inl (.inr ⟨_,p⟩)
  · rintro ((h | ⟨_,e⟩) | ⟨_,rfl,r⟩)
    · exact h.ready _
    · exact .inr (.inr ⟨_,_,.push e (.two _ _),t⟩)
    · exact (ready_push (.two _ _) _).mpr r

def readyTest : Nat → Term → Term → Bool
  | 0, f, _ => decide (Basic f)
  | n+1, s ⬝ p ⬝ s, z => decide (Basic (s ⬝ p ⬝ s)) || readyTest n (p ⬝ z) (s ⬝ z)
  | _+1, f, _ => decide (Basic f)

theorem readyTest_iff {n f z} (h : Tower z)
    (room : (∀ p, f ≠ s ⬝ p ⬝ s) ∨ (1 ≤ n ∧ z ≠ s) ∨ 2 ≤ n) :
    readyTest n f z = true ↔ Ready (f ⬝ z) := by
  rw [ready_tower h]
  induction n generalizing f z with
  | zero =>
    have k : ∀ p, f ≠ s ⬝ p ⬝ s := by simpa using room
    simp [readyTest,k]
  | succ n ih =>
    by_cases v : ∃ p, f = s ⬝ p ⬝ s
    · obtain ⟨p,rfl⟩ := v
      have r : (∀ a, p ⬝ z ≠ s ⬝ a ⬝ s) ∨ 1 ≤ n ∧ s ⬝ z ≠ s ∨ 2 ≤ n := by
        rcases room with a | ⟨_,a⟩ | a
        · exact (a p rfl).elim
        · exact .inl (by simp [a])
        · exact .inr (.inl ⟨by omega,by simp⟩)
      simp [readyTest,(ih (.succ h) r).trans (ready_tower (.succ h)).symm]
    · have l : ∀ a, f ≠ s ⬝ a ⬝ s := fun a k => v ⟨_,k⟩
      rw [readyTest] <;> first | exact l | simp [l]

instance decReady (t : Term) : Decidable (Ready t) :=
  match t with
  | s => isTrue (.inl rfl)
  | f ⬝ z =>
    if h : Tower z then decidable_of_iff (readyTest 2 f z = true) (readyTest_iff h (by omega))
    else decidable_of_iff' _ (ready_wide h)

end Starling
