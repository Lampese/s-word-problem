import SC.WP.Clash

/-! Comparisons starting at different bases, DECISION §4. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q s : Q} {D B C A : Class}

structure Advance (D B : Class) (x l w a v : Q) : Prop where
  origin : Origin D B a v
  le : x ⊑ᵣ v
  lt : v ⊏ᵣ w
  zone : Zone a v l

theorem Clash.stay (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ w) (j : y ⊏ᵣ w)
    (k : OrderedEnd f x l w) : Advance D B x l w f x := by
  have p := (h.first.above i).resolve_left (fun q => h.flip.out j (q.trans i.le))
  exact ⟨h.src,.refl _,i,k.zone p.le⟩

theorem Clash.change (h : Clash D B C A f x g y l r w) (j : y ⊏ᵣ w)
    (p : Last f x l w a b v) (k : ¬ a ⊑ᵣ b) : Advance D B x l w a v := by
  have i := p.rebase (.inl k) h.ctx.d h.ctx.ext h.src
  have q := (p.final.le.side (down ..)).resolve_left fun q => h.flip.out j (q.trans p.lt.le)
  exact ⟨i,p.choice.le,p.lt,.simple q.le p.final.le⟩

theorem Clash.leftStep (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ y) :
    ∃ a v, Advance D B x l w a v ∧ v ⊑ᵣ y ∧
      (Cone w l ∨ (v = x ∧ Falls a f) ∨ (x ⊏ᵣ v ∧ Across y v)) := by
  have q := h.positive i
  obtain ⟨a,b,v,p⟩ := h.first.last (i.trans q)
  by_cases k : a ⊑ᵣ b
  · have m := p.ordered k
    exact ⟨_,_,h.stay (i.trans q) q m,i.le,.inl m.cone⟩
  refine ⟨_,_,h.change q p k,h.leftBound i p k,.inr ?_⟩
  rcases p.choice.le.eq_or with e|e
  · subst v
    exact .inl ⟨rfl,p.choice.initial.fallLeft k⟩
  exact .inr ⟨e,_,p.base ▸ q.le⟩

theorem Clash.rightStep (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ y) :
    (Advance C A y r w g y ∧ Cone w r) ∨ ∃ b u, Advance C A y r w b u ∧ Falls b g := by
  have q := h.positive i
  obtain ⟨a,b,v,p⟩ := h.second.last q
  by_cases k : a ⊑ᵣ b
  · have m := p.ordered k
    exact .inl ⟨h.flip.stay q (i.trans q) m,m.cone⟩
  exact .inr ⟨_,_,h.flip.change (i.trans q) p k,(h.rightLower i p k).fall⟩

theorem Clash.restart (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ y)
    (m : Advance D B x l w a v) (n : Advance C A y r w b u) (k : v ⊑ᵣ u) :
    v ⊏ᵣ u ∧ ∃ l' r' w', Clash D B C A a v b u l' r' w' := by
  have j := h.positive i
  have p := (n.zone.le.eq_or.resolve_left (fun e => h.out (i.trans j) (e ▸ n.lt.le)))
  have q := h.transfer (i.trans j) n.lt.le n.origin.base p
  have vpath := m.zone.after k q.le
  obtain ⟨_,_,_,_,s,t,e,d⟩ := vpath.bad n.zone.path (edgeSplits ..) (edgeSplits ..) h.test h.ne
  have z : Clash D B C A _ _ _ _ _ _ _ := ⟨h.ctx,m.origin,n.origin,s,t,e,d⟩
  exact ⟨⟨k,z.diff⟩,_,_,_,z⟩

/-- The order on (right coefficient, number of eligible cuts, left
coefficient). The indices may be proofs of membership in different stages. -/
def Smaller (g : Q) (m : Nat) (f b : Q) (n : Nat) (a : Q) : Prop :=
  Falls b g ∨ (b = g ∧ (n < m ∨ (n = m ∧ Falls a f)))

theorem Clash.smaller (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ y) :
    ∃ a v b u l' r' w', Clash D B C A a v b u l' r' w' ∧ v ⊏ᵣ u ∧
      Smaller g (gap x y) f b (gap v u) a := by
  obtain ⟨_,_,m,k,d⟩ := h.leftStep i
  rcases h.rightStep i with ⟨n,t⟩|⟨_,_,n,t⟩
  · obtain ⟨j,_,_,_,q⟩ := h.restart i m n k
    refine ⟨_,_,_,_,_,_,_,q,j,.inr ⟨rfl,?_⟩⟩
    rcases d with c|⟨rfl,d⟩|⟨v,_,p⟩
    · exact (h.ne (h.test.cone c t)).elim
    · exact .inr ⟨rfl,d⟩
    exact .inl (gapLt v j p)
  obtain ⟨j,_,_,_,q⟩ := h.restart i m n (k.trans n.le)
  exact ⟨_,_,_,_,_,_,_,q,j,.inl t⟩

theorem tripleInd {P : Q → Nat → Q → Prop} (kg : Acc Falls g) (m : Nat)
    (kf : Acc Falls f)
    (step : ∀ g m f, (∀ b n a, Acc Falls b → Acc Falls a → Smaller g m f b n a →
      P b n a) → P g m f) : P g m f := by
  induction kg generalizing m f with
  | intro g _ j =>
    induction m using Nat.strongRecOn generalizing f with
    | ind m u =>
      induction kf with
      | intro f _ i =>
        apply step
        rintro b n a _ k (p|⟨rfl,p|⟨rfl,p⟩⟩)
        · exact j b p _ k
        · exact u n p k
        exact i a p

def NoClash (D B C A : Class) (g : Q) (m : Nat) (f : Q) : Prop :=
  ∀ {x y l r w}, gap x y = m → x ⊏ᵣ y → Clash D B C A f x g y l r w → False

theorem Clash.impossible (h : Clash D B C A f x g y l r w) (i : x ⊏ᵣ y) : False := by
  have a := (h.ctx.left.grow h.ctx.ext).falls h.src.coeff
  have b := (h.ctx.right.grow h.ctx.other).falls h.dst.coeff
  suffices NoClash D B C A g (gap x y) f from this rfl i h
  apply tripleInd b _ a
  intro g m f ih x y l r w e i h
  subst m
  obtain ⟨_,_,_,_,_,_,_,q,k,t⟩ := h.smaller i
  have a := (q.ctx.left.grow q.ctx.ext).falls q.src.coeff
  have b := (q.ctx.right.grow q.ctx.other).falls q.dst.coeff
  exact ih _ _ _ b a t rfl k q

theorem Clash.false (h : Clash D B C A f x g y l r w) : False := by
  rcases h.first.le.side h.second.le with k|k
  · exact h.impossible ⟨k,h.diff⟩
  exact h.flip.impossible k

theorem Context.rigid (h : Context D B C A) : Rigid (Grow D B) (Grow C A) := by
  intro p q i j e
  apply Classical.byContradiction
  intro n
  obtain ⟨_,_,_,_,s,t,k,d⟩ := (h.d.generate i).bad (h.c.generate j)
    h.ext.splits h.other.splits e n
  obtain ⟨_,_,a,b⟩ := s.locate (fun p => d (h.low p (h.other.coeff h.c t) k))
  obtain ⟨_,_,u,v⟩ := t.locate (fun q => d (h.high (h.ext.coeff h.d s) q k))
  exact Clash.false ⟨h,a,u,b,v,k,d⟩

end Starling.WP
