import SC.Replace
import SC.Clock

/-!
For a fixed target, track a rightmost occurrence that can still be
replaced by any other reduct of the source at that occurrence.
-/
namespace Starling
open BT

theorem Plug.self {w z t u} (p : Plug w z t u) : Plug w w t t := by
  induction p with
  | here => exact .here
  | up _ _ ih => exact .up _ ih

theorem Plug.compose {x y a b c d} (p : Plug a b c d) (q : Plug x y a b) :
    Plug x y c d := by
  induction p with
  | here => exact q
  | up _ _ ih => exact .up _ ih

/-- Only the final copy of a right argument is tracked. -/
def Socket (z a t : Term) := ∃ x u, Red z x ∧ Red a u ∧ Plug x z t u

theorem Suffix.socket {z a t} (p : Suffix z a) (r : Red a t) : Socket z a t :=
  p.plug.follow (.refl _) r

theorem Socket.down {a t z w} (p : Socket z a t) (h : Suffix w z) : Socket w a t := by
  obtain ⟨_,_,r,s,k⟩ := p
  obtain ⟨_,_,d,e,m⟩ := h.socket r
  obtain ⟨_,v,q⟩ := k.lift e
  exact ⟨_,_,d,s.trans v,q.compose m⟩

theorem Socket.suffix {a b t x y u} (h : Least a b t)
    (p : Socket x a t) (q : Socket y b t) (l : Least x y u) : Suffix u t := by
  obtain ⟨_,_,i,r,k⟩ := p
  obtain ⟨_,_,j,s,m⟩ := q
  have e := k.suffix.1.aligned m.suffix.1
    (i.join.symm.trans (l.1.1.join.trans (l.1.2.join.symm.trans j.join)))
  cases e
  obtain ⟨_,v,g⟩ := k.lift l.1.1
  obtain ⟨_,w,f⟩ := m.lift l.1.2
  cases g.unique f
  have c := h.2 _ ⟨r.trans v,s.trans w⟩
  cases c.antisymm (g.red (l.2 _ ⟨i,j⟩))
  exact g.suffix.2

theorem Socket.below {z a t} (p : Socket z a t) : Below z t := by
  obtain ⟨_,_,r,_,k⟩ := p
  exact ⟨_,_,r,.refl _,k.suffix.1⟩

theorem Trace.wrap {f z l} (t : Trace f z l) :
    ∀ {w}, Join z w → Join (f ⬝ z) (Starling.wrap l w) := by
  induction t with
  | leaf k => exact fun j => k.app j
  | node h _ _ left right =>
    intro w j
    rw [wrap_append]
    exact (Jump.root h).red.join.trans (right (left j))

theorem Cuts.wrap {t l} (p : Cuts t l) : Join t (Starling.wrap l s) := by
  induction p with
  | base => exact .refl _
  | app _ k ih => rw [wrap_append]; exact k.wrap ih

theorem word_wrap (t) : wrap (word t) s = t := by
  induction t with
  | s => rfl
  | app a b _ i => rw [word,wrap_append,i]; rfl

theorem Trace.bottom_at {f z u} (r : Red (f ⬝ z) u) :
    ∃ h w, Suffix (h ⬝ w) u ∧ Join z w ∧ ∃ x, RayPath f x ∧ Join x h := by
  have k := Cuts.of_red r
  suffices ∀ {l}, Cuts (f ⬝ z) l →
      ∃ h w, Suffix (h ⬝ w) (Starling.wrap l s) ∧ Join z w ∧
        ∃ x, RayPath f x ∧ Join x h by
    simpa only [word_wrap] using this k
  intro l t
  cases t with
  | app p q =>
    obtain ⟨_,_,_,rfl,i,j⟩ := q.bottom
    rw [wrap_append]
    exact ⟨_,_,wrap_suf _ _,p.wrap,_,i,j⟩

def Sees (g f : Term) := ∃ x, RayPath g x ∧ Same x f

theorem Direct.seen {f g z w x y t} (p : Direct f z x) (q : Red (g ⬝ w) y)
    (a : Suffix x t) (b : Suffix y t) (h : Join z w) : Sees g f := by
  obtain ⟨_,_,rfl,j,k⟩ := p
  obtain ⟨_,_,d,v,_,i,m⟩ := Trace.bottom_at q
  have e := d.trans b
  cases ((Suffix.up _ .here).trans a).aligned ((Suffix.up _ .here).trans e)
    (k.join.symm.trans (h.trans v))
  cases above_unique a e
  exact ⟨_,i,sensible_same (m.trans j.join.symm).sensible⟩

theorem Socket.force {f g z w a b t u} (p : Socket (f ⬝ z) a t)
    (q : Socket (g ⬝ w) b t) (h : Join z w) (n : ¬Sees g f)
    (j : Jump u (f ⬝ z)) : Socket u a t := by
  obtain ⟨_,_,i,r,k⟩ := p
  obtain ⟨_,_,v,_,m⟩ := q
  rcases i.first with d|⟨_,⟨_,_,e,rfl⟩,l⟩
  · exact (n (d.seen v k.suffix.1 m.suffix.1 h)).elim
  cases j.unique (.root e)
  obtain ⟨_,x,y⟩ := k.lift j.red
  exact ⟨_,_,l,r.trans x,y⟩

theorem Socket.impossible {f g z w a b t} (p : Socket (f ⬝ z) a t)
    (q : Socket (g ⬝ w) b t) (h : Join z w) (n : ¬Sees g f) (j : Stable f) : False := by
  obtain ⟨_,_,i,_,k⟩ := p
  obtain ⟨_,_,v,_,m⟩ := q
  exact n (Direct.seen (j.split i) v k.suffix.1 m.suffix.1 h)

end Starling
