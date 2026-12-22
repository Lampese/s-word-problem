import SC.Height
import SC.BT.Compare

/-!
Expose the root of the least common reduct, without being given an
equality witness. The two recursive problems have matching Böhm trees.
-/
namespace Starling
open BT

theorem height_forced {f z g w m} (j : Jump m (f ⬝ z))
    (le : height (g ⬝ w) ≤ height (f ⬝ z))
    (ne : ¬(Same f g ∧ Same z w)) :
    ∀ t, Target (f ⬝ z) (g ⬝ w) t → Red m t := by
  intro t k
  rcases k.1.first with d|⟨_,⟨_,_,e,rfl⟩,r⟩
  · obtain ⟨p,q⟩ := d.align k.2 le
    exact (ne ⟨sensible_same p.sensible,sensible_same q.sensible⟩).elim
  cases j.unique (.root e)
  exact r

theorem height_reject {f z g w} (p : Stable f)
    (le : height (g ⬝ w) ≤ height (f ⬝ z))
    (ne : ¬(Same f g ∧ Same z w)) : ¬ Join (f ⬝ z) (g ⬝ w) := by
  rintro ⟨_,h,q⟩
  obtain ⟨a,b⟩ := Direct.align (p.split h) q le
  exact ne ⟨sensible_same a.sensible,sensible_same b.sensible⟩

theorem Least.flip {a b t} (p : Least a b t) : Least b a t :=
  ⟨p.1.symm,fun _ k => p.2 _ k.symm⟩

theorem least_back {a b m t} (r : Red a m) (k : ∀ t, Target a b t → Red m t) :
    Least a b t ↔ Least m b t :=
  ⟨fun p => ⟨⟨k _ p.1,p.1.2⟩,fun _ h => p.2 _ ⟨r.trans h.1,h.2⟩⟩,
   fun p => ⟨⟨r.trans p.1.1,p.1.2⟩,fun _ h => p.2 _ ⟨k _ h,h.2⟩⟩⟩

def Branch (a b f g z w) :=
    Same f g ∧ Same z w ∧
    ∀ t, Least a b t ↔ ∃ x y, t = x ⬝ y ∧ Least f g x ∧ Least z w y

theorem Branch.join {a b f g z w} (p : Branch a b f g z w) :
    Join a b ↔ Join f g ∧ Join z w := by
  constructor
  · intro j
    obtain ⟨t,l⟩ := j.least
    obtain ⟨_,_,_,x,y⟩ := (p.2.2 _).mp l
    exact ⟨⟨_,x.1⟩,⟨_,y.1⟩⟩
  rintro ⟨i,j⟩
  obtain ⟨x,l⟩ := i.least
  obtain ⟨y,r⟩ := j.least
  exact ⟨_,((p.2.2 _).mpr ⟨_,_,rfl,l,r⟩).1⟩

theorem Branch.here {f g z w} (i : Same f g) (j : Same z w) :
    Branch (f ⬝ z) (g ⬝ w) f g z w := by
  refine ⟨i,j,fun t => ⟨?_,?_⟩⟩
  · intro p
    have h : Join (f ⬝ z) (g ⬝ w) := ⟨_,p.1⟩
    obtain ⟨l,r⟩ := (i.factor j).mp h
    obtain ⟨x,u⟩ := l.least
    obtain ⟨y,v⟩ := r.least
    exact ⟨x,y,p.unique (u.app v),u,v⟩
  rintro ⟨_,_,rfl,l,r⟩
  exact l.app r

inductive Front (a b : Term) where
  | reject (p : ¬ Join a b)
  | finish (t : Term) (p : Least a b t)
  | branch (f g z w : Term) (p : Branch a b f g z w)

def Front.flip {a b} : Front a b → Front b a
  | .reject p => .reject (fun j => p j.symm)
  | .finish t p => .finish t p.flip
  | .branch f g z w p => .branch g f w z (by
      refine ⟨p.1.symm,p.2.1.symm,fun t => ⟨?_,?_⟩⟩
      · intro h
        obtain ⟨_,_,rfl,u,v⟩ := (p.2.2 _).mp h.flip
        exact ⟨_,_,rfl,u.flip,v.flip⟩
      rintro ⟨_,_,rfl,u,v⟩
      exact ((p.2.2 _).mpr ⟨_,_,rfl,u.flip,v.flip⟩).flip)

def Front.back {a b m} (r : Red a m) (k : ∀ t, Target a b t → Red m t) :
    Front m b → Front a b
  | .reject p => .reject (fun ⟨_,j⟩ => p ⟨_,k _ j,j.2⟩)
  | .finish t p => .finish t ((least_back r k).mpr p)
  | .branch f g z w p => .branch f g z w
      ⟨p.1,p.2.1,fun t => (least_back r k).trans (p.2.2 t)⟩

def front (a b : Term) : Front a b :=
  if e : a = b then .finish a (by
    subst b; exact ⟨⟨.refl _,.refl _⟩,fun _ h => h.1⟩)
  else
    match a,b with
    | s,_ => .reject (fun j => e j.left_s.symm)
    | _,s => .reject (fun j => e j.symm.left_s)
    | f ⬝ z, g ⬝ w =>
      let _ := decideSame f g
      let _ := decideSame z w
      if h : Same f g ∧ Same z w then .branch f g z w (.here h.1 h.2)
      else if le : height (g ⬝ w) ≤ height (f ⬝ z) then
        match peek f with
        | .fixed p => .reject (height_reject p le h)
        | .two x y p =>
          let j : Jump (x ⬝ z ⬝ (y ⬝ z)) (f ⬝ z) := .root p
          Front.back j.red (height_forced j le h) (front (x ⬝ z ⬝ (y ⬝ z)) (g ⬝ w))
      else
        have k : ¬(Same g f ∧ Same w z) := fun r => h ⟨r.1.symm,r.2.symm⟩
        match peek g with
        | .fixed p => .reject (fun j => height_reject p (by omega) k j.symm)
        | .two x y p =>
          let j : Jump (x ⬝ w ⬝ (y ⬝ w)) (g ⬝ w) := .root p
          (Front.back j.red (height_forced j (by omega) k)
            (front (x ⬝ w ⬝ (y ⬝ w)) (f ⬝ z))).flip
termination_by height a + height b
decreasing_by
  all_goals have := height_jump j; omega

end Starling
