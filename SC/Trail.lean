import SC.Meet
import SC.Front

/-!
A stack stores each coefficient together with the base at the moment it
was exposed. Earlier copies may have been reduced differently. This is
why the base belongs to a stack entry rather than to the whole stack.
-/
namespace Starling
open BT Ray

abbrev Trail := List (Term × Term)

namespace Trail

def spine : Term → Trail
  | s => []
  | f ⬝ z => spine z ++ [(f,z)]

inductive Covers : Trail → Term → Term → Prop where
  | stop {z a} : Join z a → Covers [] z a
  | step {l f z w a} : Join z w → Covers l (f ⬝ w) a → Covers ((f,w)::l) z a

def Held (l : Trail) (a t : Term) := ∀ p ∈ l, Socket (p.1 ⬝ p.2) a t

theorem Covers.replace {xs z w a} (p : Covers xs z a) (k : Join w z) : Covers xs w a := by
  cases p with
  | stop h => exact .stop (k.trans h)
  | step h m => exact .step (k.trans h) m

theorem Covers.rise {xs z a b} (p : Covers xs z a) (f) (q : Join a b) :
    Covers (xs ++ [(f,b)]) z (f ⬝ b) := by
  induction p with
  | stop h => exact .step (h.trans q) (.stop (.refl _))
  | step h _ ih => exact .step h (ih q)

theorem covered (a) : Covers (spine a) s a := by
  induction a with
  | s => exact .stop (.refl _)
  | app f z _ ih => exact ih.rise _ (.refl _)

theorem position {p a} (h : p ∈ spine a) : Suffix (p.1 ⬝ p.2) a := by
  induction a with
  | s => cases h
  | app f z _ ih =>
    rw [spine,List.mem_append] at h
    rcases h with k|k
    · exact .up _ (ih k)
    · simp at k; cases k; exact .here

theorem held {a t} (p : Red a t) : Held (spine a) a t :=
  fun _ h => (position h).socket p

theorem Covers.more {xs f z w a} (p : Covers ((f,w)::xs) z a) : Sub z a := by
  have aux : ∀ {xs v u b}, Covers xs u b → Sub v u → Sub v b := by
    intro l v u b r
    induction r with
    | stop j => exact fun m => m.change (.refl _) j
    | step j _ ih =>
      intro m
      exact ih ((m.change (.refl _) j).trans (.right _ _))
  cases p with
  | step q r => exact aux r ((Sub.right _ _).change q.symm (.refl _))

theorem Held.tail {p l a t} (h : Held (p::l) a t) : Held l a t :=
  fun _ k => h _ (List.mem_cons_of_mem _ k)

theorem Held.head {f z l a t} (h : Held ((f,z)::l) a t) : Socket (f ⬝ z) a t :=
  h _ List.mem_cons_self

theorem Held.add {f z l a t} (h : Held l a t) (p : Socket (f ⬝ z) a t) :
    Held ((f,z)::l) a t := by
  intro q k
  rcases List.mem_cons.mp k with rfl|e
  · exact p
  exact h _ e

/-- Certificate carried when a pair of trails is scanned from the bottom. -/
structure Linked (l r : Trail) (a b k : Term) : Prop where
  left : Covers l k a
  right : Covers r k b
  held : ∀ t, Least a b t → Held l a t ∧ Held r b t

theorem linked (a b) : Linked (spine a) (spine b) a b s :=
  ⟨covered a,covered b,fun _ h => ⟨held h.1.1,held h.1.2⟩⟩

namespace Linked
variable {l r : Trail} {a b k f g z w x y : Term}

theorem flip (h : Linked l r a b k) : Linked r l b a k :=
  ⟨h.right,h.left,fun _ j => (h.held _ j.flip).symm⟩

theorem stop (h : Linked [] [] a b k) : Join a b := by
  have p := h.left
  have q := h.right
  cases p with
  | stop i => cases q with | stop j => exact i.symm.trans j

theorem over (h : Linked [] ((f,z)::r) a b k) : ¬ Join a b := by
  intro j
  have p := h.left
  cases p with
  | stop i => exact Sub.irreflexive _ (h.right.more.change (.refl _) (i.trans j).symm)

theorem base (h : Linked ((f,z)::l) ((g,w)::r) a b k) : Join z w ∧ Join z k := by
  obtain ⟨p,q,_⟩ := h
  cases p with
  | step i => cases q with | step j => exact ⟨i.symm.trans j,i.symm⟩

theorem grounded (h : Linked ((f,z)::l) ((g,w)::r) a b k) {t} (j : Least a b t) :
    Anchored f g z w a b t :=
  ⟨(h.held _ j).1.head,(h.held _ j).2.head,h.base.1⟩

theorem shift (h : Linked ((f,z)::l) ((g,w)::r) a b k) (p : Prior f g)
    (e : Eval f (s ⬝ x ⬝ y)) :
    Linked ((y,z)::(x ⬝ z,y ⬝ z)::l) ((g,w)::r) a b k := by
  refine ⟨?_,h.right,fun t j => ?_⟩
  · have a := h.left
    cases a with
    | step v u => exact .step v (.step (.refl _) (u.replace (Jump.root e).red.join.symm))
  obtain ⟨u,v⟩ := h.held t j
  have r := u.head.force v.head h.base.1 p.notSeen (.root e)
  exact ⟨(u.tail.add r).add (r.down (.up _ .here)),v⟩

theorem advance (h : Linked ((f,z)::l) ((g,w)::r) a b k) (i : Join f g) :
    Linked l r a b (f ⬝ z) := by
  have p := h.left
  have q := h.right
  cases p with
  | step _ m =>
    cases q with
    | step _ n =>
      exact ⟨m,n.replace (i.app h.base.1),fun _ j => ⟨(h.held _ j).1.tail,(h.held _ j).2.tail⟩⟩

theorem equal (h : Linked ((f,z)::l) ((g,w)::r) a b k) (s : Same f g)
    (j : Join a b) : Join f g := by
  obtain ⟨_,i⟩ := j.least
  exact (h.grounded i).result s

theorem stitch {t u v} (h : Linked ((f,z)::l) ((g,w)::r) a b k) (j : Least a b t)
    (p : Suffix v t) (q : Join k v) (i : Least f g u) : Suffix (u ⬝ v) t := by
  have d := h.grounded j
  obtain ⟨_,e⟩ := d.2.2.least
  have m := Socket.suffix j d.1 d.2.1 (i.app e)
  cases p.aligned ((Suffix.up _ .here).trans m)
    (q.symm.trans (h.base.2.symm.trans e.1.1.join))
  exact m

end Linked
end Trail
end Starling
