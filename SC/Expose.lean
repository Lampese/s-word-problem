import SC.Trail

/-!
Expose one matched pair of left coefficients by merging second-child
paths. Only the current bottom entries of the two trails are split.
-/
namespace Starling.Trail
open BT Ray

inductive Exposed (l r : Trail) where
  | clash (bad : ∀ {a b k}, Linked l r a b k → ¬ Join a b)
  | ready (f z g w : Term) (s t : Trail) (h : Same f g)
      (keep : ∀ {a b k}, Linked l r a b k → Linked ((f,z)::s) ((g,w)::t) a b k)

def Exposed.before {l r u v : Trail}
    (p : ∀ {a b k}, Linked l r a b k → Linked u v a b k) :
    Exposed u v → Exposed l r
  | .clash h => .clash (fun t => h (p t))
  | .ready f z g w xs t h d => .ready f z g w xs t h (fun u => d (p u))

theorem Linked.impossible {l r f g z w a b k}
    (p : Linked ((f,z)::l) ((g,w)::r) a b k)
    (n : ∀ {t}, Anchored f g z w a b t → False) : ¬ Join a b := by
  intro j
  obtain ⟨_,h⟩ := j.least
  exact n (p.grounded h)

section
local instance (priority := high) : WellFoundedRelation (Term × Term) where
  rel := Lower
  wf := lower_wf

def expose (f g z w : Term) (l r : Trail) : Exposed ((f,z)::l) ((g,w)::r) :=
  if v : (clock f).infinite = (clock g).infinite then
    let _ := decideSame f g
    if h : Same f g then .ready f z g w l r h id
    else if le : (clock g).time ≤ (clock f).time then
      have k : Prior f g := ⟨v,le,h⟩
      match peek f with
      | .fixed p => .clash (fun i => i.impossible (fun a =>
          a.1.impossible a.2.1 a.2.2 k.notSeen p))
      | .two x y e => Exposed.before (fun i => i.shift k e)
          (expose y g z w ((x ⬝ z,y ⬝ z)::l) r)
    else
      have k : Prior g f := ⟨v.symm,by omega,fun m => h m.symm⟩
      match peek g with
      | .fixed p => .clash (fun i => i.impossible (fun a =>
          a.2.1.impossible a.1 a.2.2.symm k.notSeen p))
      | .two x y e => Exposed.before (fun i => (i.flip.shift k e).flip)
          (expose f y z w l ((x ⬝ w,y ⬝ w)::r))
  else .clash (fun i => i.impossible (fun a => v (a.1.clocks a.2.1 a.2.2)))
termination_by (f,g)
decreasing_by
  · exact Lower.left k e
  · exact Lower.right k e
end

inductive Sequence : Term → Tests → Term → Prop where
  | stop (v) : Sequence v [] v
  | next {v p f g u t} : Least f g u → Sequence (u ⬝ v) p t → Sequence v ((f,g)::p) t

theorem Sequence.length {v p t} (h : Sequence v p t) :
    (word t).length = (word v).length + p.length := by
  induction h with
  | stop => rfl
  | next _ _ ih =>
    simp only [word,List.length_append,List.length_cons,List.length_nil] at *
    omega

theorem Sequence.exists_of {p} (k : Cleared p) (v) : ∃ t, Sequence v p t := by
  induction p generalizing v with
  | nil => exact ⟨_,.stop _⟩
  | cons h p ih =>
    obtain ⟨x,y⟩ := h
    obtain ⟨u,i⟩ := (k (x,y) List.mem_cons_self).least
    obtain ⟨t,g⟩ := ih (fun q r => k q (List.mem_cons_of_mem _ r)) (u ⬝ v)
    exact ⟨t,.next i g⟩

theorem Sequence.unique {v p t u} (h : Sequence v p t) (k : Sequence v p u) : t = u := by
  induction h with
  | stop => cases k; rfl
  | next x _ ih =>
    cases k with
    | next y q => cases x.unique y; exact ih q

def Alike (p : Tests) := ∀ j ∈ p, Same j.1 j.2

structure Plan (l r : Trail) (p : Tests) (done : Bool) : Prop where
  alike : Alike p
  iff : ∀ {a b k}, Linked l r a b k → (Join a b → Cleared p) ∧ (done → Cleared p → Join a b)
  place : ∀ {a b k t v u}, Linked l r a b k → Least a b t → Suffix v t → Join k v →
    Sequence v p u → Suffix u t ∧ (done → u = t) ∧ (done = false → Proper u t)

theorem Plan.stop : Plan [] [] [] true := by
  refine ⟨by simp [Alike], fun j => ⟨by simp [Cleared],fun _ _ => j.stop⟩,?_⟩
  intro a b k t v u h l d j s
  cases s
  have p := h.left
  cases p with
  | stop i =>
    have e := d.aligned .here (j.symm.trans (i.trans l.1.1.join))
    exact ⟨d,fun _ => e,by simp⟩

theorem Plan.openEnd {f z l r} : Plan ((f,z)::l) r [] false := by
  refine ⟨by simp [Alike],by simp [Cleared],?_⟩
  intro a b k t v u h m p q s
  cases s
  refine ⟨p,by simp,fun _ => ?_⟩
  rcases p.cases' with e|w
  · subst v
    exact (Sub.irreflexive _ (h.left.more.change q m.1.1.join)).elim
  exact w

theorem Plan.step {l r f z g w a b p d}
    (e : Same f g)
    (keep : ∀ {x y k}, Linked l r x y k → Linked ((f,z)::a) ((g,w)::b) x y k)
    (s : Plan a b p d) : Plan l r ((f,g)::p) d := by
  refine ⟨?_,?_,?_⟩
  · intro j h
    rcases List.mem_cons.mp h with rfl|q
    · exact e
    exact s.alike _ q
  · intro x y k i
    have j := keep i
    simp only [Cleared,List.forall_mem_cons]
    refine ⟨fun h => ⟨j.equal e h, (s.iff (j.advance (j.equal e h))).1 h⟩,?_⟩
    rintro h ⟨u,v⟩
    exact (s.iff (j.advance u)).2 h v
  intro x y k t v u i h b j q
  cases q with
  | next m n =>
    have a := keep i
    exact s.place (a.advance ⟨_,m.1⟩) h (a.stitch h b j m)
      (m.1.1.join.app (a.base.2.trans j)) n

end Starling.Trail
