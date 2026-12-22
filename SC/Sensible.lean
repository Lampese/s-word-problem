import SC.Cancel
import SC.Bohm

/-!
The least congruence extending conversion and identifying all terms
without a head form. On any two fixed congruence classes, application
is injective modulo the original conversion relation.
-/
namespace Starling

theorem Twin.trans {a b c} (p : Twin a b) (q : Twin b c) : Twin a c := by
  induction p generalizing c with
  | dead h k => exact .dead h (q.none k)
  | leaf => exact q
  | app f z i j =>
    cases q with
    | dead h k => exact .dead ((f.app z).symm.none h) k
    | app p q => exact .app (i p) (j q)

def Sensible (a b) := ∃ x y, Red a x ∧ Red b y ∧ Twin x y

theorem Twin.sensible {a b} (r : Twin a b) : Sensible a b :=
  ⟨_,_,.refl _,.refl _,r⟩

theorem Join.sensible {a b} (j : Join a b) : Sensible a b := by
  obtain ⟨_,r,q⟩ := j
  exact ⟨_,_,r,q,.refl _⟩

namespace Sensible
theorem refl (a) : Sensible a a := (Twin.refl _).sensible

theorem dead {a b} (p : ¬ HasHead a) (q : ¬ HasHead b) : Sensible a b :=
  (Twin.dead p q).sensible

theorem symm {a b} (r : Sensible a b) : Sensible b a := by
  obtain ⟨_,_,p,q,k⟩ := r
  exact ⟨_,_,q,p,k.symm⟩

theorem trans {a b c} (r : Sensible a b) (s : Sensible b c) : Sensible a c := by
  obtain ⟨_,_,p,q,k⟩ := r
  obtain ⟨_,_,x,y,z⟩ := s
  obtain ⟨_,u,v⟩ := confluent q x
  obtain ⟨_,i,j⟩ := k.symm.red u
  obtain ⟨_,l,m⟩ := z.red v
  exact ⟨_,_,p.trans i,y.trans l,j.symm.trans m⟩

theorem app {a b x y} (f : Sensible a b) (g : Sensible x y) :
    Sensible (a ⬝ x) (b ⬝ y) := by
  obtain ⟨_,_,p,q,k⟩ := f
  obtain ⟨_,_,x,y,z⟩ := g
  exact ⟨_,_,p.app x,q.app y,k.app z⟩

theorem least {r : Term → Term → Prop}
    (conv : ∀ {t u}, Join t u → r t u)
    (collapse : ∀ {t u}, (¬HasHead t) → (¬HasHead u) → r t u)
    (compose : ∀ {t u v}, r t u → r u v → r t v)
    (mul : ∀ {t u v w}, r t u → r v w → r (t ⬝ v) (u ⬝ w))
    {a b} (h : Sensible a b) : r a b := by
  obtain ⟨_,_,p,q,k⟩ := h
  refine compose (conv p.join) (compose ?_ (conv q.join.symm))
  clear p q
  induction k with
  | dead a b => exact collapse a b
  | leaf => exact conv (.refl _)
  | app _ _ x y => exact mul x y

theorem factor {a b x y} (f : Sensible a b) (g : Sensible x y)
    (h : Join (a ⬝ x) (b ⬝ y)) : Join a b ∧ Join x y := by
  obtain ⟨_,_,p,q,k⟩ := f
  obtain ⟨_,_,u,v,z⟩ := g
  obtain ⟨i,j⟩ := k.factor z (h.after (p.app u) (q.app v))
  exact ⟨p.join.trans (i.trans q.join.symm),u.join.trans (j.trans v.join.symm)⟩

theorem iff {a b x y} (f : Sensible a b) (g : Sensible x y) :
    Join (a ⬝ x) (b ⬝ y) ↔ Join a b ∧ Join x y :=
  ⟨f.factor g,fun k => k.1.app k.2⟩

theorem none {a b} (r : Sensible a b) (h : ¬ HasHead a) : ¬ HasHead b := by
  obtain ⟨_,_,p,q,k⟩ := r
  exact BT.deadBack q (k.none fun x => h (x.back p))

theorem head {a b x y} (r : Sensible a b) (e : Eval a (s ⬝ x ⬝ y)) :
    ∃ i j, Eval b (s ⬝ i ⬝ j) ∧ Sensible x i ∧ Sensible y j := by
  obtain ⟨_,_,p,q,k⟩ := r
  obtain ⟨_,_,u,h,l⟩ := p.join.head e
  obtain ⟨_,_,v,f,g⟩ := k.head u
  obtain ⟨_,_,w,m,n⟩ := q.join.symm.head v
  exact ⟨_,_,w,h.sensible.trans (f.sensible.trans m.sensible),
    l.sensible.trans (g.sensible.trans n.sensible)⟩

theorem leaf {u} (h : Sensible s u) : u = s := by
  obtain ⟨_,_,p,q,k⟩ := h
  cases p.from_s
  cases k.s_eq
  exact q.join.symm.left_s

theorem one {x u} (h : Sensible (s ⬝ x) u) : ∃ y, u = s ⬝ y ∧ Sensible x y := by
  obtain ⟨_,_,p,q,k⟩ := h
  obtain ⟨_,rfl,i⟩ := redOne p _ rfl
  obtain ⟨_,rfl,j⟩ := k.one
  obtain ⟨_,e⟩ := HasHead.back q ⟨_,.one _⟩
  rcases e.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · rw [e.zero_eq] at q; cases q.from_s
  · rw [e.one_eq] at q ⊢
    obtain ⟨_,g,m⟩ := redOne q _ rfl
    cases g
    exact ⟨_,rfl,_,_,i,m,j⟩
  · obtain ⟨_,_,a,_⟩ := q.join.head e
    cases a.one_inv

end Sensible

theorem Context.cancel_sensible {a b} (h : Sensible a b) (c : Context) :
    Join (c.fill a) (c.fill b) ↔ Join a b := by
  obtain ⟨_,_,p,q,k⟩ := h
  refine ⟨fun j => ?_,fun j => join j c⟩
  exact p.join.trans (((c.injective k).mp
    ((c.join p.join).symm.trans (j.trans (c.join q.join)))).trans q.join.symm)

end Starling
