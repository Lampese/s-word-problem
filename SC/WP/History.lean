import SC.WP.Spans

/-! Histories of successive upper splits. A history carries an initial
and a final pair of coefficient and base. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q}

inductive Hist (f x : Q) : Q → Q → Prop where
  | start : Hist f x f x
  | step {g v a b : Q} : Hist f x g v → S ◆ a ◆ b ≼ᵥ g →
      Hist f x (a ◆ v) (b ◆ v)

def Edge (f x l w : Q) : Prop := ∃ g, Hist f x g w ∧ l ≼ᵥ g

def Zone (f x t : Q) : Prop := x ⊑ᵣ t ∧ ∃ l w, Edge f x l w ∧ t ⊑ᵣ l ◆ w

theorem Hist.edge (h : Hist f x g w) (r : l ≼ᵥ g) : Edge f x l w :=
  ⟨_,h,r⟩

theorem Hist.le (h : Hist f x g w) : x ⊑ᵣ w := by
  induction h with
  | start => exact .refl _
  | step _ _ i => exact i.trans (down ..)

theorem Hist.initialAux (h : Hist f x g w) (e : x = w) : g = f := by
  cases h with
  | start => rfl
  | step m => exact ((m.le.thenLt (under _ _)).ne e).elim

theorem Hist.initial (h : Hist f x g x) : g = f := h.initialAux rfl

theorem Hist.last (h : Hist f x g w) (p : x ⊏ᵣ w) :
    ∃ r v a b, Hist f x r v ∧ S ◆ a ◆ b ≼ᵥ r ∧ g = a ◆ v ∧ w = b ◆ v := by
  cases h with
  | start => exact (p.ne rfl).elim
  | step m n => exact ⟨_,_,_,_,m,n,rfl,rfl⟩

theorem Hist.above (h : Hist f x g w) (p : x ⊏ᵣ w) : x ⊏ᵣ g := by
  obtain ⟨_,_,_,_,d,_,rfl,_⟩ := h.last p
  exact d.le.thenLt (under ..)

theorem Edge.le (h : Edge f x l w) : x ⊑ᵣ w := by
  obtain ⟨_,i,_⟩ := h
  exact i.le

theorem Edge.initial (h : Edge f x l x) : l ≼ᵥ f := by
  obtain ⟨_,i,j⟩ := h
  exact i.initial ▸ j

theorem Edge.above (h : Edge f x l w) (p : x ⊏ᵣ w) : l ⊑ᵣ x ∨ x ⊏ᵣ l := by
  obtain ⟨_,i,j⟩ := h
  exact j.le.side (i.above p).le

theorem Edge.reach (h : Edge f x l w) (r : p ≼ᵥ l) : Edge f x p w := by
  obtain ⟨_,i,j⟩ := h
  exact i.edge (r.trans j)

theorem Edge.root (f x) : Edge f x f x := ⟨_,.start,.refl _⟩

theorem edgeSplits (f x) : Splits (Edge f x) := by
  constructor
  · intro a b z h
    exact h.reach (.right (.refl _))
  rintro a b z ⟨_,i,j⟩
  exact (i.step j).edge (.refl _)

theorem Hist.path (h : Hist f x g w) : Path (Edge f x) x w := by
  induction h with
  | start => exact .refl _
  | step h r i => exact i.append (.one (h.edge ((Reach.right (.refl _)).trans r)))

theorem Edge.path (h : Edge f x l w) : Path (Edge f x) x (l ◆ w) := by
  obtain ⟨_,i,j⟩ := h
  exact i.path.append (.one (i.edge j))

theorem Edge.zone (h : Edge f x l w) (p : x ⊑ᵣ t) (q : t ⊑ᵣ l ◆ w) : Zone f x t :=
  ⟨p,_,_,h,q⟩

theorem Edge.top (h : Edge f x l w) : Zone f x (l ◆ w) :=
  h.zone (h.le.trans (down ..)) (.refl _)

theorem Edge.base (h : Edge f x l w) : Zone f x w := h.zone h.le (down ..)

theorem Hist.zone (h : Hist f x g w) : Zone f x w := (h.edge (.refl _)).base

theorem Zone.simple (p : x ⊑ᵣ t) (q : t ⊑ᵣ f ◆ x) : Zone f x t :=
  (Edge.root _ _).zone p q

theorem Zone.le (h : Zone f x t) : x ⊑ᵣ t := h.1

theorem Zone.path (h : Zone f x t) : Path (Edge f x) x t := by
  obtain ⟨a,_,_,p,q⟩ := h
  exact (p.path.cut (edgeSplits ..) a q).1

theorem Zone.after (h : Zone f x t) (a : x ⊑ᵣ v) (b : v ⊑ᵣ t) : Path (Edge f x) v t :=
  (h.path.cut (edgeSplits ..) a b).2

theorem Edge.ordered (h : Edge f x l w) (m : Heavy x)
    (j : S ◆ a ◆ b ⊑ᵣ l ◆ w) (k : x ⊏ᵣ b) : a ⊑ᵣ b := by
  obtain ⟨_,i,r⟩ := h
  induction i generalizing l with
  | start => exact m.ordered j k
  | @step p v c d h t ih =>
    rcases ((down _ _).trans j).side (down ..) with b'|b'
    · rcases b'.eq_or with e|e
      · subst b
        exact ((m.up h.le).unary ((j.terminal (.one _)).reach.trans r)).trans (down ..)
      exact ih (j.cover (down ..) e) ((Reach.right (.refl _)).trans t)
    exact (m.up (h.le.trans (down _ _))).ordered j b'

theorem Zone.ordered (h : Zone f x t) (m : Heavy x)
    (j : S ◆ a ◆ b ⊑ᵣ t) (k : x ⊏ᵣ b) : a ⊑ᵣ b := by
  obtain ⟨_,_,_,p,q⟩ := h
  exact p.ordered m (j.trans q) k

/-- An ordered final step leaves the coefficient in the cone of
the final base, and above X it stays inside the same zone. -/
structure OrderedEnd (f x l w : Q) : Prop where
  cone : Cone w l
  zone : x ⊑ᵣ l → Zone f x l

structure Last (f x l w a b v : Q) : Prop where
  choice : Edge f x (S ◆ a ◆ b) v
  base : w = b ◆ v
  final : l ≼ᵥ a ◆ v

theorem Last.ordered (h : Last f x l w a b v) (k : a ⊑ᵣ b) : OrderedEnd f x l w := by
  obtain ⟨i,rfl,q⟩ := h
  exact ⟨.extend k q.le,fun p => (i.reach (.left k (.refl _))).zone p q.le⟩

theorem Last.lt (h : Last f x l w a b v) : v ⊏ᵣ w := h.base.symm ▸ under _ _

theorem Edge.last (h : Edge f x l w) (k : x ⊏ᵣ w) :
    ∃ a b v, Last f x l w a b v := by
  obtain ⟨_,m,r⟩ := h
  obtain ⟨_,_,_,_,q,t,rfl,e⟩ := m.last k
  exact ⟨_,_,_,q.edge t,e,r⟩

end Starling.WP
