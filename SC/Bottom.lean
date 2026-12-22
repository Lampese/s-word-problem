import SC.Expose

/-!
Expose the least common reduct, bottom to top along its entire right
spine. Unfinished runs still give necessary, independent comparisons
and a strict lower bound on the length of the spine.
-/
namespace Starling.Trail
open BT

inductive Sheet (l r : Trail) (n : Nat) where
  | no (h : ∀ {a b k}, Linked l r a b k → ¬ Join a b)
  | work (p : Tests) (done : Bool) (h : Plan l r p done)
      (length : done = false → p.length = n)

def prepend {l r f z g w a b n}
    (h : Same f g)
    (keep : ∀ {x y k}, Linked l r x y k → Linked ((f,z)::a) ((g,w)::b) x y k) :
    Sheet a b n → Sheet l r (n+1)
  | .no bad => .no (fun i j => bad ((keep i).advance ((keep i).equal h j)) j)
  | .work p d i m => .work ((f,g)::p) d (Plan.step h keep i) (fun u => by simp [m u])

def schedule (n : Nat) (l r : Trail) : Sheet l r n :=
  match l,r with
  | [],[] => .work [] true Plan.stop (by simp)
  | [],_::_ => .no (fun h => h.over)
  | _::_,[] => .no (fun h => h.flip.over ∘ Join.symm)
  | (f,z)::l,(g,w)::r =>
    match n with
    | 0 => .work [] false Plan.openEnd (by simp)
    | n+1 =>
      match expose f g z w l r with
      | .clash h => .no h
      | .ready _ _ _ _ xs ys h k => prepend h k (schedule n xs ys)

theorem baseSuffix (t) : Suffix s t := by
  induction t with
  | s => exact .here
  | app _ _ _ ih => exact .up _ ih

structure Result (a b : Term) (n : Nat) (p : Tests) (d : Bool) : Prop where
  alike : Alike p
  required : Join a b → Cleared p
  sufficient : d → Cleared p → Join a b
  prefixAt : ∀ {t u}, Least a b t → Sequence s p u → Suffix u t
  exactAt : d → ∀ {t}, Least a b t ↔ Sequence s p t
  longer : d = false → ∀ {t}, Least a b t → n < (word t).length

theorem Plan.result {a b n p d} (h : Plan (spine a) (spine b) p d)
    (len : d = false → p.length = n) : Result a b n p d := by
  have q := linked a b
  have e := h.iff q
  refine ⟨h.alike,e.1,e.2,fun j k => (h.place q j (baseSuffix _) (.refl _) k).1,?_,?_⟩
  · intro l t
    constructor
    · intro j
      obtain ⟨_,r⟩ := Sequence.exists_of (e.1 ⟨_,j.1⟩) s
      cases (h.place q j (baseSuffix _) (.refl _) r).2.1 l
      exact r
    intro k
    have v : Cleared p := by
      suffices ∀ {z p u}, Sequence z p u → Cleared p from this k
      intro z ps u r
      induction r with
      | stop => simp [Cleared]
      | next x _ ih => exact List.forall_mem_cons.mpr ⟨⟨_,x.1⟩,ih⟩
    obtain ⟨_,j⟩ := (e.2 l v).least
    cases (h.place q j (baseSuffix _) (.refl _) k).2.1 l
    exact j
  intro l t j
  obtain ⟨_,r⟩ := Sequence.exists_of (e.1 ⟨_,j.1⟩) s
  obtain ⟨_,_,u⟩ := ((h.place q j (baseSuffix _) (.refl _) r).2.2 l).add
  rw [← len l,←u,List.length_append,r.length,List.length_cons]
  omega

inductive Layout (a b : Term) (n : Nat) where
  | different (p : ¬ Join a b)
  | tests (l : Tests) (d : Bool) (h : Result a b n l d)

def bottom (n : Nat) (a b : Term) : Layout a b n :=
  match schedule n (spine a) (spine b) with
  | .no h => .different (h (linked a b))
  | .work p d h l => .tests p d (h.result l)

end Starling.Trail
