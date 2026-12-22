import SC.WP.Compare

/-! A disagreement on a common base. First compare the coefficients
against points on the known chain. Then move a cut from one side to
the other. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q} {D B C A : Class}

theorem Context.line (h : Context D B C A) (o : Origin D B f x)
    (k : Edge f x l w) (i : x ⊏ᵣ w) (j : p ⊑ᵣ l) (m : q ⊑ᵣ w) (n : Grow C A q)
    (e : E p q) : p = q := by
  obtain ⟨a,b,v,t⟩ := k.last i
  by_cases z : a ⊑ᵣ b
  · exact e.cone ((t.ordered z).cone.down j) (.inl m)
  have ctrl := o.edge h.d h.ext t.choice
  have jp := j.trans t.final.le
  rw [t.base] at m
  apply Classical.byContradiction
  intro u
  obtain ⟨r,s⟩ := e.above u jp m (down ..) (down ..)
  rcases ctrl.unordered (.refl _) z with d|⟨_,⟨j,_,c⟩,_⟩
  · have y := Zone.simple r.le jp
    have w := Zone.simple s.le m
    rcases ctrl.partners (.refl _) z with g|g
    · exact u (h.common ctrl.heavy (.small d g.2) y w e)
    have b := h.top.down ctrl.coeff (down ..)
    exact u (h.common ctrl.heavy (.near d ctrl.base b g n) y w e)
  exact z (j.matchCold c e r jp s m)

structure Clash (D B C A : Class) (f x g y l r w : Q) : Prop where
  ctx : Context D B C A
  src : Origin D B f x
  dst : Origin C A g y
  first : Edge f x l w
  second : Edge g y r w
  test : E l r
  ne : l ≠ r

theorem Clash.flip (h : Clash D B C A f x g y l r w) : Clash C A D B g y f x r l w :=
  ⟨h.ctx.flip,h.dst,h.src,h.second,h.first,h.test.symm,Ne.symm h.ne⟩

theorem Clash.coeff (h : Clash D B C A f x g y l r w) : Grow D B l :=
  (h.src.edge h.ctx.d h.ctx.ext h.first).coeff

theorem Clash.diff (h : Clash D B C A f x g y l r w) : x ≠ y := by
  rintro rfl
  exact h.ne (h.ctx.same h.src h.dst h.first h.second h.test)

theorem Clash.out (h : Clash D B C A f x g y l r w) (k : x ⊏ᵣ w) : ¬r ⊑ᵣ w :=
  fun i => h.ne (h.ctx.line h.src h.first k (.refl _) i h.flip.coeff h.test)

theorem Clash.transfer (h : Clash D B C A f x g y l r w) (k : x ⊏ᵣ w)
    (i : u ⊑ᵣ w) (j : Grow C A u) (p : u ⊏ᵣ r) : u ⊏ᵣ l := by
  obtain ⟨_,m,e⟩ := h.test.symm.transfer p.le
  cases h.ctx.line h.src h.first k m i j e.symm
  exact ⟨m,fun eq => h.ne (h.test.order (eq ▸ p.le))⟩

/-- When one side is still at its initial base, a shared heavy
suffix forces the coefficient back onto the base chain. -/
theorem Clash.positive (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ y) : y ⊏ᵣ w := by
  rcases h.second.le.eq_or with eq|lt
  · subst w
    rcases h.dst.allowed with q|⟨q,_⟩
    · exact (h.ne (h.ctx.high h.coeff (h.ctx.c.visible q h.second.initial) h.test)).elim
    have a := q.down h.second.initial.le
    rcases h.first.above i with p|p
    · exact (h.ne (h.test.cone (.inl (p.trans i.le)) a.cone)).elim
    have m := h.test.transferCone a.cone i.le p
    exact (h.out i (a.common h.src.heavy m.le i.le)).elim
  exact lt

theorem Clash.shared (h : Clash D B C A f x g y l r w)
    (o : Origin D B a v) (t : Origin C A b v) (k : l ⊑ᵣ a ◆ v) (m : r ⊑ᵣ b ◆ v) :
    False := by
  obtain ⟨u,n⟩ := h.test.above h.ne k m (down ..) (down ..)
  exact h.ne (h.ctx.common o.heavy (.actual o t) (.simple u.le k) (.simple n.le m) h.test)

theorem Clash.synchronized (h : Clash D B C A f x g y l r w)
    (p : Last f x l w a b v) (q : Last g y r w c b v) (i : b ⊑ᵣ v) : False :=
  h.shared (p.rebase (.inr i) h.ctx.d h.ctx.ext h.src)
    (q.rebase (.inr i) h.ctx.c h.ctx.other h.dst) p.final.le q.final.le

theorem Clash.noOrbit (h : Clash D B C A f x g y l r w)
    (p : Last f x l w a b v) (m : Repeat x b v s u) (i : s ⊑ᵣ y) (j : y ⊏ᵣ v) :
    False := by
  have e := p.base
  subst w
  obtain ⟨_,q⟩ := m.orbit.last i j h.second
  exact h.synchronized p q m.rise.le

theorem Orbit.lowerChoice (o : Orbit x u b v) (j : x ⊏ᵣ u)
    (h : Edge f x (S ◆ a ◆ b) v) : Lower f a := by
  obtain ⟨_,p,r⟩ := h
  cases o with
  | start => exact p.lowerAt j r.le
  | next o =>
    obtain ⟨_,i,_,rfl⟩ := o.lower j p
    exact .next i (r.le.terminal (.one _)).reach

theorem Clash.leftBound (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ y)
    (p : Last f x l w a b v) (n : ¬a ⊑ᵣ b) : v ⊑ᵣ y := by
  rcases p.lt.le.side h.second.le with k|k
  · exact k
  obtain ⟨_,_,m⟩ := p.back h.src.heavy (i.trans k) n
  exact (h.noOrbit p m (m.low.trans i.le) k).elim

theorem Clash.rightLower (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ y)
    (p : Last g y r w a b v) (n : ¬a ⊑ᵣ b) : Lower g a := by
  rcases p.choice.le.eq_or with eq|lt
  · subst v
    exact .first p.choice.initial n
  obtain ⟨_,_,m⟩ := p.back h.dst.heavy lt n
  rcases m.low.eq_or with eq|k
  · subst_vars
    exact m.orbit.lowerChoice m.high p.choice
  obtain ⟨_,j,q⟩ := m.witness k
  rcases m.low.side i.le with u|u
  · exact (h.flip.noOrbit p m u (i.trans lt)).elim
  exact (q (h.first.base.ordered h.src.heavy (j.trans h.second.le) u)).elim

end Starling.WP
