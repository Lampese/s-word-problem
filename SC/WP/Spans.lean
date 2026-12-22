import SC.WP.Adjacent

/-! Segments containing only finitely many possible origins for
an application spanning a prescribed upper cut. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r : Q}

def Across (t z : Q) : Prop := ∃ h, t ⊑ᵣ h ◆ z
def Starts (t u v : Q) : Prop := Bounded (fun z => u ⊑ᵣ z ∧ z ⊏ᵣ v ∧ Across t z)
def Short (t f z : Q) : Prop := f ◆ z ⊑ᵣ t → Starts t z (f ◆ z)

theorem Starts.join (p : Starts t u v) (q : Starts t v w) (i : v ⊑ᵣ w) :
    Starts t u w := by
  apply Bounded.combine p q
  rintro _ ⟨j,l,h⟩
  rcases i.side l.le with k|k
  · exact .inr ⟨k,l,h⟩
  exact .inl ⟨j,k,h⟩

theorem Short.pair (p : Short t b z) (q : Short t (a ◆ z) (b ◆ z)) :
    Short t (S ◆ a ◆ b) z := by
  unfold Short
  rw [expand]
  intro k
  exact (p ((down ..).trans k)).join (q k) (down ..)

theorem Short.only (k : ∀ {x}, f ◆ z ⊑ᵣ t → z ⊏ᵣ x → x ⊏ᵣ f ◆ z → Across t x → False) :
    Short t f z := by
  intro p
  apply (Bounded.one z).mono
  rintro _ ⟨q,h,d⟩
  exact (q.eq_or.resolve_right fun i => k p i h d).symm

theorem Fixed.short (p : Fixed f) (z t : Q) : Short t f z :=
  Short.only fun _ i j _ => i.not_ge (p.adj j)

/-- Transfer the finiteness proof upwards across any finite refinement. -/
def ShortAll (t : Q) (l : Trail) : Prop := ∀ p ∈ l, Short t (cls p.1) (cls p.2)

theorem ShortAll.back {l r} (h : Row.Expand l r) (q : ShortAll t r) : ShortAll t l := by
  induction h with
  | refl => exact q
  | trans _ _ i j => exact i (j q)
  | pair e =>
    intro p h
    obtain rfl := List.mem_singleton.mp h
    have a := q _ List.mem_cons_self
    have b := q _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [head_eq e]
    exact .pair a b
  | append _ _ i j =>
    have r := List.forall_mem_append.mp q
    exact List.forall_mem_append.mpr ⟨i r.1,j r.2⟩

theorem ShortAll.restore {p v r} (h : Row.Expand [(p,v)] r) (q : ShortAll t r) :
    Short t (cls p) (cls v) := q.back h _ List.mem_cons_self

theorem Zed.skip (p : Zed f) (k) (r : Q)
    (j : cls (G k) ◆ r ◆ (f ◆ r) ⊑ᵣ t) : Short t f r := by
  apply Short.only
  rintro x _ i h ⟨_,q⟩
  obtain ⟨_,_,u,v,w⟩ := inside h (((under ..).thenLe j).thenLe q)
  obtain ⟨_,l,m⟩ := w.rays (j.trans q)
  have d := (((p.lower i h.le).up u).up (down ..)).drop l
  rcases l.le.cmp (down ..) with b|b
  · obtain ⟨_,a,c⟩ := m.le.shared (b.trans v) d.lt
    exact g_disjoint k p a c
  obtain ⟨_,a,c⟩ := (b.trans m.le).shared v (i.thenLe u)
  exact g_disjoint k p a c

theorem shortUnder {l n} (h : Row.Under n l) (d : n ≤ 4) (t : Q) : ShortAll t l := by
  induction n using Nat.strongRecOn generalizing l with
  | ind _ ih =>
    intro a u
    obtain ⟨f,z⟩ := a
    have q := h.2 _ u
    change Row.level f z < _ at q
    have m : Row.Atom f z := h.1 _ u
    change Short t (cls f) (cls z)
    cases m with
    | fixed k => exact (Fixed.cls_iff.mpr k).short _ _
    | repeatable k => rw [Row.level_mark k] at q; omega
    | zach i j e =>
      subst f
      rw [Row.level_z] at q
      obtain ⟨k,a,b,e⟩ := Row.zStep i j
      obtain ⟨_,g,s⟩ := Row.zLower k a b z
      have r := ShortAll.restore g (ih _ q s (Nat.le_trans (Nat.le_of_lt q) d))
      rw [head_eq e]
      intro h
      exact Short.pair ((zed a b).skip k _ ((expand ..) ▸ h)) r h

theorem zed_short (i j) (z : Term) (t : Q) : Short t (cls (Z i j)) (cls z) := by
  obtain ⟨_,h,q⟩ := Row.closeQuiet (f := Z i j) (z := z) (.cut ⟨_,_,rfl⟩)
  exact ShortAll.restore h (shortUnder q (Nat.le_refl _) t)

theorem passShort {p} (k : Row.Pass p) (z t : Q) : Short t (cls p) z := by
  induction k with
  | one a => exact (Fixed.one (cls a)).short _ _
  | next e _ i => rw [head_eq e]; exact .pair i ((Fixed.one z).short _ _)

theorem returnShort (i : S ◆ b ◆ r ⊑ᵣ f ◆ r) (j : f ◆ r ⊑ᵣ w)
    (k : b ◆ r ◆ w ⊑ᵣ t) (u : Fat r) (v : Idle w) (h : Idle r ∨ Thin b) :
    Short t f r := by
  apply Short.only
  rintro x _ l m ⟨_,q⟩
  have p := i.cover m.le l
  obtain ⟨a₀,_,c,_,n⟩ := inside (m.thenLe j) (((under ..).thenLe k).thenLe q)
  obtain ⟨_,s,d⟩ := n.rays (k.trans q)
  have a := p.trans (c.trans (down a₀ _))
  rcases s.le.cmp a with e|e
  · have o := noShareUnary d.le e
    have y := (s.between (o.trans (down ..)) a).1
    exact adjacent u v h (k.trans q) ((y.mul w).trans n)
  exact (under _ _).not_ge (noShareUnary (e.trans d.le) (.refl _))

theorem returnOnce {p z x y} (e : Eval p (s ⬝ x ⬝ y)) (i : Row.Pass x) (j : Row.Pass y)
    (k : RayPath z p) (h : Short t (cls p) (cls (y ⬝ z))) :
    Short t (cls p) (cls z) := by
  have m := Row.Inner.pair e i j
  obtain ⟨_,g,s⟩ := Row.remainder ((i.path z).trans k) m
    (Row.Inner.rise ((j.path z).trans k) m)
  have q : Short t (cls (x ⬝ z)) (cls (y ⬝ z)) := by
    apply ShortAll.restore g
    intro a u
    rcases List.mem_cons.mp u with rfl|u
    · exact h
    exact shortUnder s (Nat.le_refl _) t _ u
  rw [head_eq e]
  exact Short.pair (passShort j _ _) q

theorem returnTwice {p z x y} (e : Eval p (s ⬝ x ⬝ y)) (i : Row.Pass x) (j : Row.Pass y)
    (k : RayPath z p) : Short t (cls p) (cls z) := by
  intro o
  apply returnOnce e i j k _ o
  apply returnOnce e i j ((j.path z).trans k)
  let a := cls x
  let d := cls y
  let r := cls z
  let f := cls p
  let u := d ◆ r
  let v := d ◆ u
  let w := r ◆ v
  obtain ⟨b,h⟩ := passFull j
  have eq : f = S ◆ a ◆ d := head_eq e
  have l : Drop r f := Drop.ofPath k
  have m : Fat r := ((Fat.two a d).up (eq ▸ l.le))
  have s : Fat u := m.mul _
  have g : Fat v := s.mul _
  have c : Idle v ∨ Thin b := by
    by_cases q : Thin d
    · exact .inr ((q.down h.1.le).ofApp.2)
    exact .inl (idleProduct q s)
  have dr : Drop (a ◆ r) r := Drop.ofPath (i.path z)
  have du : Drop (a ◆ u) u := Drop.ofPath (i.path (y ⬝ z))
  have head : S ◆ b ◆ v ⊑ᵣ f ◆ v := by
    rw [eq,expand]
    exact (h.2 v).le.trans (down ..)
  have step : f ◆ u ⊑ᵣ f ◆ r := by
    have y := (dr.trans l).mul u
    exact y.trans (by rw [eq,expand]; exact .refl _)
  have step' : u ◆ v ⊑ᵣ f ◆ u := by
    rw [eq,expand]
    exact du.mul _
  have top : b ◆ v ◆ w ⊑ᵣ u ◆ v := by
    have t := (h.2 r).mul v
    rw [expand] at t
    exact t
  exact returnShort head (l.mul v) (top.trans (step'.trans (step.trans o))) g
    (idleProduct m g) c

theorem short (f z t : Q) : Short t f z := by
  obtain ⟨a,rfl⟩ := rep f
  obtain ⟨b,rfl⟩ := rep z
  have h := Row.finite a b
  induction h with
  | leaf k => exact (Fixed.cls_iff.mpr k).short _ _
  | cut g =>
    cases g with
    | zach => exact zed_short _ _ _ _
    | back e i j k => exact returnTwice e i j k
  | fork e _ _ i j => rw [head_eq e]; exact .pair i j

theorem starts (x t : Q) : Starts t S x ∨ ¬x ⊑ᵣ t := by
  induction x using Q.ind with
  | b => exact .inl (.empty fun ⟨i,j,_⟩ => j.not_ge i)
  | a f z _ h =>
    rcases h with m|m
    · by_cases j : f ◆ z ⊑ᵣ t
      · exact .inl (m.join (short f z t j) (down ..))
      exact .inr j
    exact .inr fun p => m ((down ..).trans p)

def Crossing (y z : Q) : Class := fun v => z ⊏ᵣ v ∧ v ⊏ᵣ y ∧ Across y v

theorem crossing (y z : Q) : Bounded (Crossing y z) :=
  Bounded.mono ((starts y y).resolve_right (fun k => k (.refl _)))
    (fun ⟨_,q,p⟩ => ⟨least _,q,p⟩)

noncomputable def gap (x y : Q) := (crossing y x).size

theorem gapLt (h : x ⊏ᵣ z) (k : z ⊏ᵣ y) (i : y ⊑ᵣ f ◆ z) : gap z y < gap x y :=
  (crossing _ _).sizeLt (crossing _ _) (fun ⟨j,l,a⟩ => ⟨h.trans j,l,a⟩)
    (x := z) ⟨h,k,_,i⟩ (fun ⟨j,_⟩ => j.ne rfl)

end Starling.WP
