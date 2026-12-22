import SC.WP.Quotient
import SC.Protected

/-! Second-child paths and immediate edges in the quotient. -/
namespace Starling.WP
variable {x y z f g a b c d t u v : Q}

def Fixed (f : Q) : Prop := ∀ a b, f ≠ S ◆ a ◆ b
theorem Fixed.s : Fixed S := fun _ _ e => app_ne_s _ _ e.symm
theorem Fixed.one (a : Q) : Fixed (S ◆ a) := unary_ne_two a

theorem Fixed.cls_iff {p} : Fixed (cls p) ↔ Stable p := by
  constructor
  · intro h _ _ e
    exact h _ _ (head_eq e)
  intro k a b
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  intro t
  obtain ⟨_,_,e,_⟩ := (exactJoin t.symm).head (.two _ _)
  exact k _ _ e

theorem Fixed.under (h : Fixed f) (p : x ⊑ᵣ f ◆ z) : x = f ◆ z ∨ x ⊑ᵣ z := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  obtain ⟨_,rfl⟩ := rep x
  exact Or.imp sound id ((Fixed.cls_iff.mp h).below (Lo.base.mp p))

theorem Fixed.adj (h : Fixed f) (p : x ⊏ᵣ f ◆ z) : x ⊑ᵣ z :=
  (h.under p.le).resolve_left p.ne

theorem Fixed.next (h : Fixed f) (p : z ⊏ᵣ t) (q : f ◆ z ⊑ᵣ u) (k : t ⊑ᵣ u) :
    f ◆ z ⊑ᵣ t :=
  (q.side k).resolve_right fun r => p.not_ge (h.adj r)

theorem Lo.cover (p : S ◆ a ◆ b ⊑ᵣ f) (q : z ⊑ᵣ f) (h : b ⊏ᵣ z) :
    S ◆ a ◆ b ⊑ᵣ z := (Fixed.one _).next h p q

theorem Lo.unique (p : S ◆ a ◆ b ⊑ᵣ f) (q : S ◆ c ◆ b ⊑ᵣ f) : a = c :=
  (binary_inj ((p.cover q (under _ _)).antisymm (q.cover p (under _ _)))).1

inductive Drop : Q → Q → Prop where
  | refl (a : Q) : Drop a a
  | step {a b c : Q} : Drop b c → Drop (S ◆ a ◆ b) c

theorem Drop.ofPath {p q} (h : RayPath p q) : Drop (cls p) (cls q) := by
  induction h with
  | refl => exact .refl _
  | cons e _ i => rw [head_eq e]; exact .step i

theorem Drop.trans (p : Drop a b) (q : Drop b c) : Drop a c := by
  induction p with
  | refl => exact q
  | step _ i => exact .step (i q)

theorem Drop.le (p : Drop a b) : b ⊑ᵣ a := by
  induction p with
  | refl => exact .refl _
  | step _ i => exact i.trans (down ..)

theorem Drop.more (p : Drop a b) (n : a ≠ b) :
    ∃ c d, a = S ◆ c ◆ d ∧ Drop d b := by
  cases p with
  | refl => contradiction
  | step h => exact ⟨_,_,rfl,h⟩

theorem Drop.stop (p : Drop a b) (h : Fixed a) : b = a := by
  cases p with
  | refl => rfl
  | step => exact (h _ _ rfl).elim

theorem Drop.tail (p : Drop (S ◆ a ◆ b) c) : c = S ◆ a ◆ b ∨ Drop b c := by
  generalize e : S ◆ a ◆ b = t at p ⊢
  cases p with
  | refl => exact .inl rfl
  | step h => cases (binary_inj e).2; exact .inr h

theorem Drop.between (p : Drop a b) (q : b ⊑ᵣ c) (k : c ⊑ᵣ a) :
    Drop a c ∧ Drop c b := by
  induction p with
  | refl => cases q.antisymm k; exact ⟨.refl _,.refl _⟩
  | step l i =>
    rcases (Fixed.one _).under k with rfl|u
    · exact ⟨.refl _,.step l⟩
    obtain ⟨r,s⟩ := i q u
    exact ⟨.step r,s⟩

theorem Drop.mul (p : Drop a b) (z : Q) : b ◆ z ⊑ᵣ a ◆ z := by
  induction p with
  | refl => exact .refl _
  | step _ i => rw [expand]; exact i.trans (down ..)

theorem Drop.before (p : Drop a b) (k : b ⊏ᵣ a) :
    ∃ u, Drop a (S ◆ u ◆ b) := by
  induction p with
  | refl => exact (k.ne rfl).elim
  | step h i =>
    rcases h.le.eq_or with rfl|p
    · exact ⟨_,.refl _⟩
    obtain ⟨u,v⟩ := i p
    exact ⟨u,.step v⟩

theorem Drop.strictMul (p : Drop a b) (h : b ⊏ᵣ a) (z : Q) : b ◆ z ⊏ᵣ a ◆ z := by
  obtain ⟨u,k⟩ := p.before h
  have t := k.mul z
  rw [expand] at t
  exact (under _ _).thenLe t

theorem Lo.rays (p : a ◆ z ⊑ᵣ t) (q : b ◆ z ⊑ᵣ t) : ∃ h, Drop a h ∧ Drop b h := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  obtain ⟨_,rfl⟩ := rep z
  obtain ⟨_,rfl⟩ := rep t
  obtain ⟨_,_,r,s,k⟩ := (Lo.base.mp p).shared_rays (Lo.base.mp q) (.refl _)
  exact ⟨_,Drop.ofPath r, (sound k).symm ▸ Drop.ofPath s⟩

theorem Lo.through (h : a ⊑ᵣ b) (p : a ◆ z ⊑ᵣ t) (q : b ◆ z ⊑ᵣ t) : Drop b a := by
  obtain ⟨_,k,r⟩ := p.rays q
  exact (r.between k.le h).1

theorem Lo.reflect (h : a ⊑ᵣ b) (p : b ◆ z ⊑ᵣ a ◆ z) : a = b := by
  rcases h.eq_or with e|k
  · exact e
  exact ((h.through (.refl _) p).strictMul k z).not_ge p |>.elim

theorem Lo.terminal (h : g ◆ z ⊑ᵣ f ◆ z) (k : Fixed g) : Drop f g := by
  obtain ⟨_,p,q⟩ := h.rays (.refl _)
  cases p.stop k
  exact q

theorem Lo.later (h : a ◆ z ⊑ᵣ t) (p : b ◆ z ⊑ᵣ t) (k : a ⊏ᵣ b) :
    ∃ d, d ◆ z ◆ (a ◆ z) ⊑ᵣ b ◆ z := by
  obtain ⟨d,r⟩ := (k.le.through h p).before k
  have i := r.mul z
  rw [expand] at i
  exact ⟨_,i⟩

/-- Cut inside an elementary interval. -/
theorem inside (h : z ⊏ᵣ x) (p : x ⊏ᵣ f ◆ z) :
    ∃ g v, z ⊑ᵣ v ∧ v ⊑ᵣ x ∧ g ◆ v ◆ x ⊑ᵣ f ◆ z := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep z
  obtain ⟨l,r,a,b,c⟩ := (Lo.base.mp p.le).division h.not_ge (fun e => p.ne (sound e))
  exact ⟨cls l,cls r,a,b,c⟩

end Starling.WP
