import SC.WP.Lambda

/-! A finite cover suffices for both of our numerical measures. Its least
length decreases under strict inclusion. None of these lists is computed
by the decision procedure. -/
namespace Starling.WP
abbrev Class := Q → Prop

def Covers (P : Class) (l : List Q) : Prop := ∀ {x}, P x → x ∈ l
def Bounded (P : Class) : Prop := ∃ l, Covers P l

variable {P A B : Class} {x y z f a b c d t u v w : Q}

theorem Bounded.one (x : Q) : Bounded (fun t => t = x) :=
  ⟨[x],fun h => List.mem_singleton.mpr h⟩

theorem Bounded.empty (h : ∀ {x}, P x → False) : Bounded P :=
  ⟨[],fun p => (h p).elim⟩

theorem Bounded.mono (h : Bounded A) (p : ∀ {x}, P x → A x) : Bounded P := by
  obtain ⟨_,u⟩ := h
  exact ⟨_,fun k => u (p k)⟩

theorem Bounded.combine (h : Bounded A) (k : Bounded B)
    (p : ∀ {x}, P x → A x ∨ B x) : Bounded P := by
  obtain ⟨l,u⟩ := h
  obtain ⟨r,v⟩ := k
  exact ⟨l ++ r,fun q => List.mem_append.mpr ((p q).imp (fun a => u a) (fun b => v b))⟩

theorem minimalNat (T : Nat → Prop) (h : ∃ n, T n) : ∃ n, T n ∧ ∀ m, T m → n ≤ m := by
  obtain ⟨n,d⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ m, m < n ∧ T m
    · obtain ⟨m,i,j⟩ := q
      exact ih m i j
    exact ⟨n,d,fun m v => Nat.le_of_not_gt (fun k => q ⟨m,k,v⟩)⟩

theorem Bounded.minimal (p : Bounded P) :
    ∃ l, Covers P l ∧ ∀ r, Covers P r → l.length ≤ r.length := by
  obtain ⟨l,u⟩ := p
  obtain ⟨_,⟨r,i,rfl⟩,j⟩ := minimalNat (fun n => ∃ r, Covers P r ∧ r.length = n)
    ⟨_,l,u,rfl⟩
  exact ⟨r,i,fun v q => j _ ⟨_,q,rfl⟩⟩

noncomputable def Bounded.size (p : Bounded P) : Nat := p.minimal.choose.length

theorem Bounded.sizeLe (p : Bounded P) (a : Bounded A) (i : ∀ {x}, P x → A x) :
    p.size ≤ a.size :=
  p.minimal.choose_spec.2 _ (fun h => a.minimal.choose_spec.1 (i h))

open Classical in
theorem Bounded.sizeLt (p : Bounded P) (a : Bounded A) (i : ∀ {x}, P x → A x)
    (q : A x) (k : ¬P x) : p.size < a.size := by
  let l := a.minimal.choose
  have v : Covers A l := a.minimal.choose_spec.1
  have r : Covers P (l.erase x) := by
    intro t h
    have d : t ≠ x := fun e => k (e ▸ h)
    exact (List.mem_erase_of_ne d).mpr (v (i h))
  have b : p.size ≤ (l.erase x).length := p.minimal.choose_spec.2 _ r
  have j := List.length_pos_of_mem (v q)
  rw [List.length_erase_of_mem (v q)] at b
  change _ < l.length
  omega

end Starling.WP
