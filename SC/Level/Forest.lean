import SC.Row.Layers

/-!
Right-spine refinements over a comparison relation R.
The actual initial suffix is carried on each coefficient.
-/
namespace Starling.Level
open BT

abbrev Rel := Term → Term → Prop

class Frame (R : Rel) : Prop where
  incl : ∀ {t u}, Join t u → R t u
  sym : ∀ {t u}, R t u → R u t
  trans : ∀ {t u v}, R t u → R u v → R t v
  app : ∀ {f g z w}, R f g → R z w → R (f ⬝ z) (g ⬝ w)
  same : ∀ {t u}, R t u → Same t u
  unit : ∀ {x y}, R (s ⬝ x) (s ⬝ y) → R x y
  fork : ∀ {f g z w x y a b}, Same f g → R z w →
    Eval f (s ⬝ x ⬝ y) → Eval g (s ⬝ a ⬝ b) →
    (R f g ↔ R y b ∧ R (x ⬝ z) (a ⬝ w))

namespace Frame
variable {R : Rel} [Frame R]

theorem refl (t) : R t t := incl (.refl _)

theorem jump {f g z w x y} (p : R f g) (q : R z w) (h : Eval f (s ⬝ x ⬝ y)) :
    ∃ a b, Eval g (s ⬝ a ⬝ b) ∧ R y b ∧ R (x ⬝ z) (a ⬝ w) := by
  obtain ⟨_,_,e,_⟩ := (same p).two h
  exact ⟨_,_,e,(fork (same p) q h e).mp p⟩

end Frame

instance sameFrame : Frame Same where
  incl j := sensible_same j.sensible
  sym := Same.symm
  trans := Same.trans
  app := Same.mul
  same := id
  unit h := by obtain ⟨_,e,j⟩ := h.one; cases e; exact j
  fork h k e r :=
    ⟨fun _ => ⟨(h.parts e r).2,(h.parts e r).1.mul k⟩,fun _ => h⟩

instance joinFrame : Frame Join where
  incl := id
  sym := Join.symm
  trans := Join.trans
  app := Join.app
  same j := sensible_same j.sensible
  unit h := by
    obtain ⟨_,e,j⟩ := (sensible_same h.sensible).one
    cases e
    exact (((Same.refl _).factor j).mp h).2
  fork h k e r := by
    rw [eval_join_iff e r,(h.parts e r).1.factor (sensible_same k.sensible)]
    exact ⟨fun l => ⟨l.2,l.1,k⟩,fun l => ⟨l.2.1,l.1⟩⟩

inductive Leaves (R : Rel) : Term → Term → Trail → Prop where
  | one {f g z w} : R f g → R z w → Leaves R f z [(g,w)]
  | two {f z x y l r} : Eval f (s ⬝ x ⬝ y) → Leaves R y z l →
      Leaves R (x ⬝ z) (y ⬝ z) r → Leaves R f z (l ++ r)

inductive Forest (R : Rel) : Trail → Trail → Prop where
  | nil : Forest R [] []
  | cons {f z l r t} : Leaves R f z l → Forest R r t → Forest R ((f,z)::r) (l ++ t)

def Match (R : Rel) (l r : Trail) := ∃ t, Forest R l t ∧ Forest R r t

variable {R : Rel} {f g z w x y : Term} {l r u v t : Trail}

theorem Leaves.forest (p : Leaves R f z l) : Forest R [(f,z)] l := by
  simpa only [List.append_nil] using Forest.cons p .nil

theorem Forest.append (p : Forest R l r) (q : Forest R u v) :
    Forest R (l ++ u) (r ++ v) := by
  induction p with
  | nil => exact q
  | cons a _ i => rw [List.cons_append,List.append_assoc]; exact .cons a i

theorem Forest.divide (p : Forest R (l ++ r) t) :
    ∃ u v, t = u ++ v ∧ Forest R l u ∧ Forest R r v := by
  induction l generalizing t with
  | nil => exact ⟨[],_,rfl,.nil,p⟩
  | cons _ l ih =>
    cases p with
    | cons a b =>
      obtain ⟨_,_,rfl,k,j⟩ := ih b
      exact ⟨_,_,(List.append_assoc ..).symm,.cons a k,j⟩

theorem Forest.one (p : Forest R [(f,z)] l) : Leaves R f z l := by
  cases p with
  | cons a b => cases b; simpa using a

theorem Forest.last (p : Forest R (l ++ [(f,z)]) t) :
    ∃ u v, t = u ++ v ∧ Forest R l u ∧ Leaves R f z v := by
  obtain ⟨_,_,e,a,b⟩ := p.divide
  exact ⟨_,_,e,a,b.one⟩

theorem Forest.map {Q : Rel} (p : Forest R l r) (i : ∀ {a b}, R a b → Q a b) :
    Forest Q l r := by
  induction p with
  | nil => exact .nil
  | cons a _ ih =>
    refine .cons ?_ ih
    clear ih
    induction a with
    | one p q => exact .one (i p) (i q)
    | two e _ _ x y => exact .two e x y

theorem Match.map {Q : Rel} (p : Match R l r) (i : ∀ {a b}, R a b → Q a b) :
    Match Q l r := by
  obtain ⟨_,a,b⟩ := p
  exact ⟨_,a.map i,b.map i⟩

theorem Match.sym (p : Match R l r) : Match R r l := by
  obtain ⟨_,a,b⟩ := p; exact ⟨_,b,a⟩

theorem Match.append (p : Match R l r) (q : Match R u v) :
    Match R (l ++ u) (r ++ v) := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,d,e⟩ := q
  exact ⟨_,a.append d,b.append e⟩

variable [Frame R]
open Frame

theorem Forest.refl (l) : Forest R l l := by
  induction l with
  | nil => exact .nil
  | cons h _ i =>
    obtain ⟨_,_⟩ := h
    exact .cons (.one (Frame.refl _) (Frame.refl _)) i

theorem Leaves.change (p : Leaves R f z l) (a : R f g) (b : R z w) :
    Leaves R g w l := by
  induction p generalizing g w with
  | one k i => exact .one (trans (sym a) k) (trans (sym b) i)
  | two e _ _ i j =>
    obtain ⟨_,_,d,k,m⟩ := jump a b e
    exact .two d (i k b) (j m (app k b))

theorem Leaves.trans (p : Leaves R f z l) (q : Forest R l t) : Leaves R f z t := by
  induction p generalizing t with
  | one a b => exact q.one.change (sym a) (sym b)
  | two e _ _ i j =>
    obtain ⟨_,_,rfl,h,k⟩ := q.divide
    exact .two e (i h) (j k)

theorem Forest.trans (p : Forest R l r) (q : Forest R r t) : Forest R l t := by
  induction p generalizing t with
  | nil => exact q
  | cons a _ i =>
    obtain ⟨_,_,rfl,h,k⟩ := q.divide
    exact .cons (a.trans h) (i k)

theorem Leaves.common (p : Leaves R f z l) (q : Leaves R f z r) : Match R l r := by
  induction p generalizing r with
  | one a b => exact ⟨_,(q.change a b).forest,.refl _⟩
  | two e x y i j =>
    cases q with
    | one a b => exact ⟨_,.refl _,((Leaves.two e x y).change a b).forest⟩
    | two k a b => cases k.unique e; exact (i a).append (j b)

theorem Forest.common (p : Forest R t l) (q : Forest R t r) : Match R l r := by
  induction p generalizing r with
  | nil => cases q; exact ⟨_,.nil,.nil⟩
  | cons h _ i => cases q with | cons a b => exact (h.common a).append (i b)

theorem Match.refl (l) : Match R l l := ⟨_,.refl _,.refl _⟩

theorem Match.trans (p : Match R l r) (q : Match R r t) : Match R l t := by
  obtain ⟨_,a,b⟩ := p
  obtain ⟨_,h,k⟩ := q
  obtain ⟨_,u,v⟩ := b.common h
  exact ⟨_,a.trans u,k.trans v⟩

theorem Match.edge (a : R f g) (b : R z w) : Match R [(f,z)] [(g,w)] :=
  ⟨_,(Leaves.one a b).forest,.refl _⟩

theorem Match.step (e : Eval f (s ⬝ x ⬝ y)) (z) :
    Match R [(f,z)] [(y,z),(x ⬝ z,y ⬝ z)] :=
  ⟨_,(Leaves.two e (.one (Frame.refl _) (Frame.refl _))
    (.one (Frame.refl _) (Frame.refl _))).forest,.refl _⟩

end Starling.Level
