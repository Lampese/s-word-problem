import SC.Least

/-!
Rightmost subterms can be held back, including under duplication.
Every shared right endpoint occurs literally in the least common reduct.
-/
namespace Starling

/-- t contains w on the right, and u is obtained by replacing it with z. -/
inductive Plug (w z : Term) : Term → Term → Prop where
  | here : Plug w z w z
  | up (a) {x y} : Plug w z x y → Plug w z (a ⬝ x) (a ⬝ y)

namespace Plug

theorem suffix {w z t u} (p : Plug w z t u) : Suffix w t ∧ Suffix z u := by
  induction p with
  | here => exact ⟨.here,.here⟩
  | up a _ ih => exact ⟨.up a ih.1,.up a ih.2⟩

theorem red {w z t u} (p : Plug w z t u) (r : Red z w) : Red u t := by
  induction p with
  | here => exact r
  | up a _ ih => exact .right a ih

theorem lift {w z t u b} (p : Plug w z t u) (r : Red z b) :
    ∃ v, Red u v ∧ Plug w b t v := by
  induction p with
  | here => exact ⟨_,r,.here⟩
  | up a _ ih =>
    obtain ⟨_,s,k⟩ := ih
    exact ⟨_,.right _ s,.up _ k⟩

theorem unique {w z t u v} (p : Plug w z t u) (q : Plug w z t v) : u = v := by
  induction p generalizing v with
  | here =>
    cases q with
    | here => rfl
    | up _ h =>
      have := h.suffix.1.le
      rename_i a _ _
      have := size_pos a
      rw [size] at *; omega
  | up a k ih =>
    cases q with
    | here =>
      have := k.suffix.1.le
      have := size_pos a
      rw [size] at *; omega
    | up _ h => rw [ih h]

theorem step {w z t u v} (p : Plug w z t u) (r : Red z w) (s : Step t v) :
    ∃ w' u', Red z w' ∧ Red u u' ∧ Plug w' z v u' := by
  induction p generalizing v with
  | here => exact ⟨_,_,r.trans (.single s),.refl _,.here⟩
  | up a p ih =>
    cases s with
    | root x y => exact ⟨_,_,r,.cons (.root _ _ _)
        (((p.red r).right x).left _),.up _ (.up _ p)⟩
    | left _ k => exact ⟨_,_,r,.single (.left _ k),.up _ p⟩
    | right _ k =>
      obtain ⟨_,_,h,s,q⟩ := ih k
      exact ⟨_,_,h,.right _ s,.up _ q⟩

theorem follow {w z t u v} (p : Plug w z t u) (r : Red z w) (s : Red t v) :
    ∃ w' u', Red z w' ∧ Red u u' ∧ Plug w' z v u' := by
  induction s generalizing w u with
  | refl => exact ⟨_,_,r,.refl _,p⟩
  | cons h _ ih =>
    obtain ⟨_,_,q,i,k⟩ := p.step r h
    obtain ⟨_,_,a,b,c⟩ := ih k q
    exact ⟨_,_,a,i.trans b,c⟩

end Plug

theorem Suffix.plug {z t} (p : Suffix z t) : Plug z z t t := by
  induction p with
  | here => exact .here
  | up _ _ ih => exact .up _ ih

theorem Suffix.aligned {x y t} (p : Suffix x t) (q : Suffix y t) (j : Join x y) : x = y := by
  rcases p.compare q with r|r
  · rcases r.cases' with e|k
    · exact e
    exact (no_proper_join k j).elim
  rcases r.cases' with e|k
  · exact e.symm
  exact (no_proper_join k j.symm).elim

theorem Least.suffix {a b t x y u} (h : Least a b t)
    (p : Suffix x a) (q : Suffix y b) (l : Least x y u) : Suffix u t := by
  obtain ⟨_,_,i,r,k⟩ := p.plug.follow (.refl _) h.1.1
  obtain ⟨_,_,j,s,m⟩ := q.plug.follow (.refl _) h.1.2
  have e := k.suffix.1.aligned m.suffix.1
    (i.join.symm.trans (l.1.1.join.trans (l.1.2.join.symm.trans j.join)))
  cases e
  obtain ⟨_,v,g⟩ := k.lift l.1.1
  obtain ⟨_,w,f⟩ := m.lift l.1.2
  cases g.unique f
  have c := h.2 _ ⟨r.trans v,s.trans w⟩
  cases c.antisymm (g.red (l.2 _ ⟨i,j⟩))
  exact g.suffix.2

end Starling
