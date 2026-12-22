import SC.BT.Complete

/-! A finite positive certificate reduces full conversion to finitely
many comparisons of pairs without head forms. -/
namespace Starling.BT

abbrev Tests := List (Term × Term)

def Cleared (l : Tests) := ∀ p ∈ l, Join p.1 p.2
def Opaque (l : Tests) := ∀ p ∈ l, ¬HasHead p.1 ∧ ¬HasHead p.2

structure Correct (t u : Term) (l : Tests) : Prop where
  equal : Same t u
  silent : Opaque l
  spec : Join t u ↔ Cleared l

namespace Correct

theorem same (t) : Correct t t [] :=
  ⟨.refl _,by simp [Opaque],by simp [Cleared,Join.refl t]⟩

theorem dead {a b} (p : ¬ HasHead a) (q : ¬ HasHead b) : Correct a b [(a,b)] :=
  ⟨sensible_same (.dead p q),by simp [Opaque,p,q],by simp [Cleared]⟩

theorem one {x y l} (t : Correct x y l) : Correct (s ⬝ x) (s ⬝ y) l := by
  refine ⟨sensible_same ((Sensible.refl s).app (same_iff_sensible.mp t.equal)),t.silent,?_⟩
  rw [Same.factor (.refl _) t.equal, t.spec]
  exact and_iff_right (Join.refl _)

theorem two {x y t u a b l m} (e : Eval t (s ⬝ x ⬝ y)) (f : Eval u (s ⬝ a ⬝ b))
    (p : Correct x a l) (q : Correct y b m) : Correct t u (l ++ m) := by
  have j := ((Sensible.refl s).app (same_iff_sensible.mp p.equal)).app (same_iff_sensible.mp q.equal)
  refine ⟨sensible_same (e.red.join.sensible.trans (j.trans f.red.join.symm.sensible)),?_,?_⟩
  · intro r h
    rcases List.mem_append.mp h with k | k
    · exact p.silent _ k
    · exact q.silent _ k
  rw [eval_join_iff e f,p.spec,q.spec]
  simp only [Cleared,List.forall_mem_append]

end Correct

def resolve : Nat → Term → Term → Option Tests
  | 0, _, _ => none
  | n+1, t, u =>
    if t = u then some [] else
    match crown t, crown u with
    | .dead, .dead => some [(t,u)]
    | .one a, .one b => resolve n a b
    | .two a b, .two x y => do
      let l ← resolve n a x
      let m ← resolve n b y
      return l ++ m
    | _, _ => none

theorem resolve_sound {n t u l} (k : resolve n t u = some l) : Correct t u l := by
  induction n generalizing t u l with
  | zero => contradiction
  | succ n ih =>
    by_cases h : t = u
    · subst u; simp [resolve] at k; subst l; exact .same _
    rcases casesHead t with p|rfl|⟨_,rfl⟩|⟨_,_,p⟩ <;>
      rcases casesHead u with q|rfl|⟨_,rfl⟩|⟨_,_,q⟩ <;>
      simp only [resolve,h,crown_zero,crown_one] at k
    all_goals try first | rw [crown_two p] at k | rw [crown_dead p] at k
    all_goals try first | rw [crown_two q] at k | rw [crown_dead q] at k
    all_goals try contradiction
    · cases k; exact .dead p q
    · exact (ih k).one
    · simp [Option.bind_eq_some_iff] at k
      obtain ⟨_,r,_,s,rfl⟩ := k
      exact .two p q (ih r) (ih s)

theorem Agree.resolves {t u} (p : Agree t u) : ∃ n, ∀ k ≥ n, ∃ l, resolve k t u = some l := by
  induction p with
  | eq =>
    refine ⟨1,?_⟩
    rintro (_|k) m
    · omega
    exact ⟨[],by simp [resolve]⟩
  | dead a b =>
    refine ⟨1,?_⟩
    rintro (_|k) m
    · omega
    rw [resolve]; split
    · exact ⟨_,rfl⟩
    rw [crown_dead a,crown_dead b]; exact ⟨_,rfl⟩
  | one _ ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+1,?_⟩
    rintro (_|k) m
    · omega
    rw [resolve]; split
    · exact ⟨_,rfl⟩
    rw [crown_one,crown_one]; exact h _ (by omega)
  | two e f _ _ i j =>
    obtain ⟨n,h⟩ := i
    obtain ⟨m,r⟩ := j
    refine ⟨n+m+1,?_⟩
    rintro (_|k) l
    · omega
    obtain ⟨_,a⟩ := h k (by omega)
    obtain ⟨_,b⟩ := r k (by omega)
    rw [resolve]; split
    · exact ⟨_,rfl⟩
    simp [crown_two e,crown_two f,a,b]

end Starling.BT
