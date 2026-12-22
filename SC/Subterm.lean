import SC.Finite

namespace Starling

/-- Syntactic one-hole context. Both branches are allowed. -/
inductive Context where
  | hole
  | left (k : Context) (b : Term)
  | right (a : Term) (k : Context)
  deriving DecidableEq, Repr

namespace Context

def fill : Context → Term → Term
  | .hole, t => t
  | .left c b, t => c.fill t ⬝ b
  | .right a c, t => a ⬝ c.fill t

def comp : Context → Context → Context
  | .hole, c => c
  | .left k b, c => .left (k.comp c) b
  | .right a k, c => .right a (k.comp c)

theorem fill_comp (d c t) : (comp d c).fill t = d.fill (c.fill t) := by
  induction d <;> simp_all [fill,comp]

theorem comp_ne {d} (h : d ≠ hole) (c) : d.comp c ≠ hole := by
  cases d <;> simp_all [comp]

theorem inside (c t) : Inside t (fill c t) := by
  induction c with
  | hole => exact .here
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

theorem size_ge (c t) : size t ≤ size (fill c t) := by
  induction c with
  | hole => exact Nat.le_refl _
  | left _ _ ih | right _ _ ih => simp only [fill,size]; omega

theorem size_gt {c} (h : c ≠ hole) (t) : size t < size (fill c t) := by
  cases c with
  | hole => contradiction
  | left k u | right u k =>
    have := k.size_ge t
    have := size_pos u
    simp only [fill,size]
    omega

theorem join {t u} (p : Join t u) (c) : Join (fill c t) (fill c u) := by
  induction c with
  | hole => exact p
  | left _ _ ih => exact ih.app (.refl _)
  | right _ _ ih => exact (Join.refl _).app ih

/-- Fixed points are impossible for *every* proper context. -/
theorem no_fixed_point {c} (h : c ≠ hole) (t) : ¬ Join t (fill c t) := by
  intro j
  have e := no_subterm_join (c.inside t) j
  have k := size_gt h t
  exact Nat.lt_irrefl _ (e ▸ k : size (c.fill t) < size (c.fill t))

end Context

/-- Proper subterm order modulo conversion. It need not be well-founded. -/
def Sub (a b) := ∃ k : Context, k ≠ .hole ∧ Join (k.fill a) b

namespace Sub

theorem irreflexive (a) : ¬Sub a a := by
  rintro ⟨_,h,j⟩
  exact Context.no_fixed_point h a j.symm

theorem left (a b) : Sub a (a ⬝ b) := ⟨.left .hole b,by simp,.refl _⟩
theorem right (a b) : Sub b (a ⬝ b) := ⟨.right a .hole,by simp,.refl _⟩

theorem change {a b u v} (h : Sub a b) (p : Join a u) (q : Join b v) : Sub u v := by
  obtain ⟨k,d,j⟩ := h
  exact ⟨_,d,(Context.join p.symm k).trans (j.trans q)⟩

theorem trans {a b c} (p : Sub a b) (q : Sub b c) : Sub a c := by
  obtain ⟨k,_,u⟩ := p
  obtain ⟨l,d,v⟩ := q
  exact ⟨_,l.comp_ne d k,by rw [Context.fill_comp]; exact (Context.join u l).trans v⟩

open Classical in
noncomputable def rank (cs : List Term) (z : Term) : Nat :=
  match cs with
  | [] => 0
  | x :: xs => (if Sub x z then 1 else 0) + rank xs z

theorem rank_bound (cs t) : rank cs t ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [rank,List.length_cons]; split <;> omega

theorem rank_mono {x y} (h : Sub x y) (cs) : rank cs x ≤ rank cs y := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    rw [rank,rank]
    by_cases k : Sub z x
    · rw [ite_eq_left k,ite_eq_left (k.trans h)]; omega
    · rw [ite_eq_right k]; omega

theorem rank_lt {x y cs} (h : Sub x y) (m : x ∈ cs) : rank cs x < rank cs y := by
  induction cs with
  | nil => simp at m
  | cons z zs ih =>
    rw [rank,rank]
    rcases List.mem_cons.mp m with rfl | m
    · rw [ite_eq_right (irreflexive _),ite_eq_left h]
      have := rank_mono h zs
      omega
    · specialize ih m
      by_cases k : Sub z x
      · rw [ite_eq_left k,ite_eq_left (k.trans h)]; omega
      · rw [ite_eq_right k]; omega

end Sub
end Starling
