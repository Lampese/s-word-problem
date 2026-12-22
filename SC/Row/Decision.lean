import SC.Row.Termination

/-!
The complete right spine of the least common reduct can be specified by
finitely many comparisons of coefficients, with no bound supplied by
the caller. The coefficients themselves may still need recursive work.
-/
namespace Starling.Row
open BT Ray Trail

inductive Verdict (l r : Trail) where
  | no (p : ∀ {a b k}, Linked l r a b k → ¬ Join a b)
  | yes (q : Tests) (p : Plan l r q true)

def Verdict.back {l r u v}
    (k : ∀ {a b x}, Linked l r a b x → Linked u v a b x) :
    Verdict u v → Verdict l r
  | .no h => .no (fun i => h (k i))
  | .yes q p => .yes q ⟨p.alike,fun i => p.iff (k i),fun i => p.place (k i)⟩

def Verdict.push {l r f g z w} (h : Same f g) :
    Verdict l r → Verdict ((f,z)::l) ((g,w)::r)
  | .no n => .no (fun k j => n (k.advance (k.equal h j)) j)
  | .yes q p => .yes ((f,g)::q) (Plan.step h id p)

section
local instance (priority := high) : WellFoundedRelation (Trail × Trail) where
  rel := Run
  wf := run_wf

def solve (l r : Trail) : Verdict l r :=
  match l,r with
  | [],[] => .yes [] .stop
  | [],_::_ => .no (fun h => h.over)
  | _::_,[] => .no (fun h => h.flip.over ∘ Join.symm)
  | (f,z)::xs,(g,w)::ys =>
    if h : (clock f).infinite = (clock g).infinite then
      match decideSame f g with
      | isTrue t =>
        match decideSame z w with
        | isTrue b => .push t (solve xs ys)
        | isFalse b => .no (fun i => (b (sensible_same i.base.1.sensible)).elim)
      | isFalse n =>
        if k : (clock g).time ≤ (clock f).time then
          have a : Prior f g := ⟨h,k,n⟩
          match peek f with
          | .fixed p => .no (fun i => i.impossible (fun d =>
              d.1.impossible d.2.1 d.2.2 a.notSeen p))
          | .two x y e => .back (fun i => i.shift a e)
              (solve ((y,z)::(x ⬝ z,y ⬝ z)::xs) ((g,w)::ys))
        else
          have a : Prior g f := ⟨h.symm,by omega,fun t => n t.symm⟩
          match peek g with
          | .fixed p => .no (fun i => i.impossible (fun d =>
              d.2.1.impossible d.1 d.2.2.symm a.notSeen p))
          | .two x y e => .back (fun i => (i.flip.shift a e).flip)
              (solve ((f,z)::xs) ((y,w)::(x ⬝ w,y ⬝ w)::ys))
    else .no (fun i => i.impossible (fun d => h (d.1.clocks d.2.1 d.2.2)))
termination_by (l,r)
decreasing_by
  · exact Run.take t b
  · exact Run.left a e
  · exact Run.right a e

end

inductive Answer (a b : Term) where
  | different (p : ¬ Join a b)
  | tests (l : Tests) (ok : Alike l) (iff : Join a b ↔ Cleared l)
      (exactAt : ∀ {t}, Least a b t ↔ Sequence s l t)

def compare (a b : Term) : Answer a b :=
  match solve (spine a) (spine b) with
  | .no p => .different (p (linked _ _))
  | .yes l h =>
    let k := h.result (n := l.length) (fun _ => rfl)
    .tests l k.alike ⟨k.required,k.sufficient rfl⟩ (k.exactAt rfl)

end Starling.Row
