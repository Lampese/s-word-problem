import SC.WP.Cone

/-! Head facts used below. The tower of index 0 is S. -/
namespace Starling.WP
variable {x y z f a b c d t u : Q}

def tower : Nat → Q
  | 0 => S
  | n+1 => S ◆ tower n

def Thin (x : Q) := ∃ n, x = tower n
def Fat (x : Q) := ¬ Thin x

def Head (x : Q) : Prop := x = S ∨ (∃ a, x = S ◆ a) ∨ ∃ a b, x = S ◆ a ◆ b
def Dead (x : Q) := ¬Head x

def Active (x : Q) : Prop :=
  x = S ∨ (∃ a, x = S ◆ a) ∨ ∃ a b, x = S ◆ a ◆ b ∧ Thin a
def Idle (x : Q) := ¬ Active x

theorem Head.s : Head S := .inl rfl
theorem Head.one (a : Q) : Head (S ◆ a) := .inr (.inl ⟨_,rfl⟩)
theorem Head.two (a b : Q) : Head (S ◆ a ◆ b) := .inr (.inr ⟨_,_,rfl⟩)
theorem Active.s : Active S := .inl rfl
theorem Active.one (a : Q) : Active (S ◆ a) := .inr (.inl ⟨_,rfl⟩)
theorem Active.two (d : Thin a) (b : Q) : Active (S ◆ a ◆ b) :=
  .inr (.inr ⟨_,_,rfl,d⟩)
theorem Active.head (h : Active f) : Head f := by
  rcases h with rfl|⟨_,rfl⟩|⟨_,_,rfl,_⟩
  · exact .s
  · exact .one _
  exact .two _ _

theorem cls_unary {p} (h : cls p = S ◆ a) : ∃ t, p = s ⬝ t ∧ cls t = a := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl,_⟩ := BT.Same.one (Level.Frame.same (R := Join) (exactJoin h.symm))
  exact ⟨_,rfl,unary_inj h⟩

theorem unary_factor (h : f ◆ z = S ◆ a) : f = S ∧ z = a := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  obtain ⟨_,e,q⟩ := cls_unary h
  cases e
  exact ⟨rfl,q⟩

theorem Head.cls_iff {p} : Head (cls p) ↔ HasHead p := by
  constructor
  · rintro (e|⟨_,e⟩|⟨a,b,e⟩)
    · cases (exactJoin e.symm).left_s
      exact ⟨_,.zero⟩
    · obtain ⟨_,rfl,_⟩ := cls_unary e
      exact ⟨_,.one _⟩
    obtain ⟨_,rfl⟩ := rep a
    obtain ⟨_,rfl⟩ := rep b
    obtain ⟨_,_,k,_⟩ := (exactJoin e.symm).head (.two _ _)
    exact ⟨_,k⟩
  rintro ⟨_,p⟩
  rw [sound p.red.join]
  rcases p.form with rfl|⟨a,rfl⟩|⟨a,b,rfl⟩
  · exact .s
  · exact .one (cls a)
  exact .two (cls a) (cls b)

theorem Dead.cls_iff {p} : Dead (cls p) ↔ ¬HasHead p := not_congr Head.cls_iff

theorem Dead.up (h : Dead f) (z : Q) : Dead (f ◆ z) := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  exact Dead.cls_iff.mpr (none_app (Dead.cls_iff.mp h) _)

theorem Dead.fixed (h : Dead f) : Fixed f := fun a b e => h (e.symm ▸ Head.two a b)
theorem Dead.idle (h : Dead f) : Idle f := fun e => h e.head

theorem tower_cls {p} (h : Tower p) : Thin (cls p) := by
  induction h with
  | base => exact ⟨0,rfl⟩
  | succ _ i =>
    obtain ⟨n,e⟩ := i
    exact ⟨n+1,congrArg (ap S) e⟩

theorem Thin.s : Thin S := ⟨0,rfl⟩
theorem Thin.add (h : Thin a) : Thin (S ◆ a) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n+1,rfl⟩

theorem Thin.cases' (h : Thin a) : a = S ∨ ∃ b, a = S ◆ b ∧ Thin b := by
  obtain ⟨_|n,rfl⟩ := h
  · exact .inl rfl
  exact .inr ⟨_,rfl,n,rfl⟩

theorem Thin.ofApp (h : Thin (f ◆ z)) : f = S ∧ Thin z := by
  obtain ⟨_,e,k⟩ := h.cases'.resolve_left (app_ne_s _ _)
  obtain ⟨i,rfl⟩ := unary_factor e
  exact ⟨i,k⟩

theorem Thin.down (h : Thin f) (k : x ⊑ᵣ f) : Thin x := by
  obtain ⟨n,rfl⟩ := h
  induction n with
  | zero => rw [k.antisymm (least _)]; exact .s
  | succ n i =>
    rcases Fixed.s.under k with rfl|t
    · exact ⟨n+1,rfl⟩
    exact i t

theorem Thin.fixed (h : Thin f) : Fixed f := by
  rcases h.cases' with rfl|⟨_,rfl,_⟩
  · exact .s
  exact .one _

theorem Thin.active (h : Thin f) : Active f := by
  rcases h.cases' with rfl|⟨_,rfl,_⟩
  · exact .s
  exact .one _

theorem Thin.apply (h : Thin f) (x : Q) : Active (f ◆ x) := by
  rcases h.cases' with rfl|⟨_,rfl,k⟩
  · exact .one _
  exact .two k _

theorem Fat.ne (h : Fat f) : f ≠ S := fun k => h (k.symm ▸ Thin.s)
theorem Fat.up (h : Fat f) (k : f ⊑ᵣ z) : Fat z := fun a => h (a.down k)
theorem Fat.mul (h : Fat z) (f : Q) : Fat (f ◆ z) := h.up (down ..)
theorem fat_of_ne (n : f ≠ S) (z : Q) : Fat (f ◆ z) := fun h => n h.ofApp.1
theorem Fat.two (a b : Q) : Fat (S ◆ a ◆ b) := fat_of_ne (app_ne_s _ _) _
theorem Fat.cls_wide {p} (h : Fat (cls p)) : Wide p := fun i => h (tower_cls i)
theorem Fat.idleTwo (h : Fat a) (b : Q) : Idle (S ◆ a ◆ b) := by
  rintro (e|⟨_,e⟩|⟨_,_,e,k⟩)
  · exact app_ne_s _ _ e
  · exact unary_ne_two _ _ _ e.symm
  exact h ((binary_inj e).1.symm ▸ k)

theorem Idle.fat (h : Idle f) : Fat f := fun t => h t.active
theorem Dead.fat (h : Dead f) : Fat f := h.idle.fat

/-- A head form above a wide argument forces a ready operator. -/
theorem active_of_head (w : Fat z) (h : Head (f ◆ z)) : Active f := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  rcases (has_wide w.cls_wide).mp (Head.cls_iff.mp h) with e|⟨r,e⟩|⟨_,_,e,v⟩
  · cases e; exact .s
  · cases e; exact .one (cls r)
  exact .inr (.inr ⟨_,_,head_eq e,tower_cls v⟩)

theorem Idle.dead (p : Idle f) (w : Fat z) : Dead (f ◆ z) :=
  fun h => p (active_of_head w h)

theorem Dead.three (h : Fat a) (k : Fat b) (w : Fat z) : Dead (a ◆ b ◆ z) := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  obtain ⟨_,rfl⟩ := rep z
  exact Dead.cls_iff.mpr fun ⟨_,e⟩ => e.no_three h.cls_wide k.cls_wide w.cls_wide

/-- A simultaneous induction on the two consecutive terms of the tower recursion. -/
theorem ladder {P : Q → Q → Prop} (d : Thin a)
    (start : P z (b ◆ z)) (next : ∀ {u v}, P u v → P v (u ◆ v)) :
    ∃ x y, S ◆ a ◆ b ◆ z = S ◆ x ◆ y ∧ P x y := by
  suffices ∀ {p u v : Q}, Thin p → P u v → ∃ x y, p ◆ u ◆ v = S ◆ x ◆ y ∧ P x y by
    rw [expand]
    exact this d start
  intro p u v t
  obtain ⟨n,rfl⟩ := t
  induction n generalizing u v with
  | zero => exact fun m => ⟨_,_,rfl,m⟩
  | succ n i =>
    intro m
    rw [tower,expand]
    exact i (next m)

theorem Active.present (h : Active f) (z : Q) : Head (f ◆ z) := by
  rcases h with rfl|⟨_,rfl⟩|⟨_,_,rfl,k⟩
  · exact .one _
  · exact .two _ _
  obtain ⟨_,_,e,_⟩ := ladder (P := fun _ _ => True) (b := _) (z := z) k trivial
    (fun _ => trivial)
  exact .inr (.inr ⟨_,_,e⟩)

theorem idleProduct (p : Fat a) (q : Fat b) : Idle (a ◆ b) :=
  fun h => Dead.three p q (Fat.two S S) (h.present _)

theorem thin_of_active (w : Fat z) (h : Active (f ◆ z)) : Thin f :=
  Classical.byContradiction fun p => idleProduct p w h

end Starling.WP
