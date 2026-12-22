import SC.Row.Flat

/-! A complete turn of a returning pair. -/
namespace Starling.Row
open BT Ray

/-- After the first letter the remaining letters are copies of S z.
Their bases still have z on the second-child ray. -/
inductive Copies (z : Term) : Trail → Prop where
  | nil : Copies z []
  | cons {t l} : RayPath t z → Copies z l → Copies z ((s ⬝ z,t)::l)

theorem Copies.snoc {z l} (c : Copies z l) {t} (h : RayPath t z) :
    Copies z (l ++ [(s ⬝ z,t)]) := by
  induction c with
  | nil => exact .cons h .nil
  | cons p _ ih => exact .cons p ih

theorem letters {y} (p : Pass y) (z) :
    ∃ b l, RayPath y (s ⬝ b) ∧ Copies z l ∧ Expand [(y,z)] ((s ⬝ b,z)::l) := by
  induction p with
  | one b => exact ⟨_,_,.refl _,.nil,.refl _⟩
  | next e h ih =>
    obtain ⟨_,_,q,c,k⟩ := ih
    exact ⟨_,_,.cons e q,c.snoc (h.path z),.trans (.pair e) (k.append (.refl [_]))⟩

theorem remainder {v f w} (r : RayPath v f) (p : Inner f) (k : Inner w) :
    ∃ l, Expand [(v,w)] ((f,w)::l) ∧ Light l := by
  induction r with
  | refl => exact ⟨[],.refl _,.nil _⟩
  | @cons _ a _ _ e q ih =>
    obtain ⟨_,u,x⟩ := ih p
    obtain ⟨_,v,y⟩ := closeQuiet (residue (Inner.rise q p) k a)
    exact ⟨_,.trans (.pair e) (u.append v),x.add y⟩

theorem turn {f z} (m : Mark f) (q : RayPath z f) :
    ∃ b w l r, RayPath z (s ⬝ b) ∧ RayPath w f ∧ Copies z l ∧ Light r ∧
      Expand [(f,z)] ((s ⬝ b,z)::(l ++ (f,w)::r)) := by
  obtain ⟨x,y,e,h,k⟩ := m
  have p := Inner.pair e h k
  obtain ⟨_,_,a,c,t⟩ := letters k z
  have d := (k.path z).trans q
  obtain ⟨_,u,l⟩ := remainder ((h.path z).trans q) p (Inner.rise d p)
  exact ⟨_,_,_,_,q.trans (.cons e a),d,c,l,.trans (.pair e) (t.append u)⟩

theorem Diverges.turn {f z l r} (h : Diverges ((f,z)::l) r) (m : Mark f) (q : RayPath z f) :
    ∃ b w u v, RayPath z (s ⬝ b) ∧ RayPath w f ∧ Copies z u ∧ Light v ∧
      Diverges ((s ⬝ b,z)::(u ++ (f,w)::(v ++ l))) r := by
  obtain ⟨b,w,u,v,k,a,c,d,e⟩ := Row.turn m q
  have j := h.expand (e.append (.refl l))
  exact ⟨_,_,_,_,k,a,c,d,by simpa using j⟩

theorem singleStable (x) : Stable (s ⬝ x) := by
  intro _ _ e
  cases e.one_inv

theorem Diverges.shifted {z w f u l r b}
    (h : Diverges ((s ⬝ z,w)::l) ((f,u)::r))
    (p : RayPath w z) (a : RayPath z (s ⬝ b))
    (m : Mark f) (q : RayPath u f) : False := by
  obtain ⟨_,_,_,_,c,_,_,_,i⟩ := h.flip.turn m q
  have j := (i.flip.terminal (singleStable _) (singleStable _)).1
  obtain ⟨_,e,t⟩ := j.one
  cases e
  exact noUnaryReturn a (t.trans (unarySame c (p.trans a) h.base.symm))

theorem Diverges.leftEmpty {l} (p : Diverges [] l) : False := by
  obtain ⟨_,_,h,_⟩ := p.next
  cases h

theorem Diverges.noSeed {f z i j w l r} (p : Diverges ((f,z)::l) ((Z i j,w)::r))
    (a : (clock f).infinite = false) : False := by
  have e := p.clocks
  rw [a,(clock_seed _ _).1] at e
  contradiction

theorem Diverges.consume {t l r z b} (p : Diverges (t ++ l) r) (q : Flat r)
    (h : Copies z t) (k : RayPath z (s ⬝ b)) :
    ∃ u v, r = u ++ v ∧ Flat v ∧ Diverges l v := by
  induction h generalizing r with
  | nil => exact ⟨[],_,rfl,q,p⟩
  | cons a _ ih =>
    cases r with
    | nil => exact p.flip.leftEmpty.elim
    | cons o r =>
      obtain ⟨f,w⟩ := o
      rw [List.cons_append] at p
      obtain ⟨e,g⟩ := q.more
      cases e with
      | fixed x =>
        obtain ⟨u,v,rfl,h,m⟩ := ih (p.terminal (singleStable _) x).2 g
        exact ⟨_::u,_,rfl,h,m⟩
      | zach i j e =>
        subst f
        exact (p.noSeed (by rw [(clock_stop (singleStable _)).1])).elim
      | repeatable m r => exact (p.shifted a k m r).elim

theorem Diverges.peel {l r f z}
    (p : Diverges ((f,z)::l) r) (q : Flat r)
    (m : Mark f) (h : RayPath z f) :
    ∃ t u v, Light t ∧ r = u ++ v ∧ Flat v ∧ Diverges (t ++ l) v := by
  induction r using (measure List.length).wf.induction generalizing l z with
  | h r ih =>
    cases r with
    | nil => exact p.flip.leftEmpty.elim
    | cons o r =>
      obtain ⟨g,w⟩ := o
      obtain ⟨a,d⟩ := q.more
      cases a with
      | fixed k =>
        obtain ⟨_,x,_,u,c,b,e,j,t⟩ := p.turn m h
        obtain ⟨v,y,rfl,s,i⟩ := (t.terminal (singleStable _) k).2.consume d e c
        have lt : y.length < ((g,w)::(v ++ y)).length := by simp; omega
        obtain ⟨n,o,r,z,rfl,x,l⟩ := ih y lt i s b
        exact ⟨_,(g,w)::(v ++ o),_,z.add j,by simp,x,by simpa using l⟩
      | zach i j e => subst g; exact (p.noSeed m.finite).elim
      | repeatable n k =>
        exact ⟨[],[_],_,.nil _,rfl,d,(p.matching (m.align n h k p.base)).2⟩

end Starling.Row
