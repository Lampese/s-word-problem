import SC.BT.Productive

/-!
Right-spine refinements can be synchronized using equality of Böhm
trees of the coefficients, before any conversion witnesses are known.
-/
namespace Starling
open BT

theorem BT.Same.mul {a b c d} (p : Same a b) (q : Same c d) :
    Same (a ⬝ c) (b ⬝ d) :=
  sensible_same ((same_iff_sensible.mp p).app (same_iff_sensible.mp q))

def Return (t : Term) :=
  ∃ x y u, Eval t (s ⬝ x ⬝ y) ∧ RayPath y u ∧ Same t u

theorem Return.advance {t x y} (l : Return t) (e : Eval t (s ⬝ x ⬝ y)) : Return y := by
  obtain ⟨_,_,_,f,p,r⟩ := l
  cases e.unique f
  obtain ⟨_,_,k,_,b⟩ := r.two e
  cases p with
  | refl => exact ⟨_,_,_,k,.refl _,b⟩
  | cons g q => exact ⟨_,_,_,g,q.trans (.cons k (.refl _)),b⟩

theorem no_pos_return (m n) : ¬ Return (Z (m+1) n) := by
  induction m with
  | zero =>
    rintro ⟨_,_,_,e,p,r⟩
    cases e.unique (z_succ 0 n)
    have h : Ray.Higher n (Z 0 n) := ⟨0,n,rfl,by simp⟩
    obtain ⟨_,_,k,a,_⟩ := r.two (z_succ 0 n)
    obtain ⟨_,lt,rfl⟩ := ((h.path p).advance k).2
    have q := congrArg size ((G_normal _).eq (a.normal (G_normal _)))
    simp only [G_size] at q
    omega
  | succ m ih => exact fun p => ih (p.advance (z_succ _ _))

theorem no_return (t) : ¬ Return t := by
  induction settles t with
  | stop k =>
    rintro ⟨_,_,_,e,_⟩
    exact k _ _ e
  | seed m n =>
    intro p
    cases m with
    | succ => exact no_pos_return _ _ p
    | zero =>
      have q := p.advance (z_zero n)
      cases n with
      | succ => exact no_pos_return _ _ q
      | zero => exact no_pos_return _ _ (q.advance (z_zero 1))
  | more e _ ih => exact fun l => ih (l.advance e)

theorem Trace.tree_clash {f x y z l h u v} (k : Same f h)
    (e : Eval f (s ⬝ x ⬝ y)) (t : Trace y z l) (m : h :: u = l ++ v) : False := by
  obtain ⟨_,_,_,rfl,p,q⟩ := t.bottom
  cases m
  exact no_return _ ⟨_,_,_,e,p,k.trans (sensible_same q.symm.sensible)⟩

theorem Trace.tree_align {f z g w u v} (p : Trace f z u) (q : Trace g w v)
    (k : Same f g) (j : Same z w)
    {a b} (e : u ++ a = v ++ b) : u = v ∧ a = b := by
  induction p generalizing g w v a b with
  | leaf l =>
    cases q with
    | leaf => simp at e; simp [e]
    | node h r _ =>
      rw [List.append_assoc] at e
      exact (Trace.tree_clash (k.symm.trans (sensible_same l.sensible)) h r e).elim
  | node h _ _ hl hr =>
    cases q with
    | leaf l =>
      rw [List.append_assoc] at e
      exact (Trace.tree_clash (k.trans (sensible_same l.sensible)) h ‹_› e.symm).elim
    | node r x y =>
      have s := k.parts h r
      rw [List.append_assoc,List.append_assoc] at e
      obtain ⟨rfl,m⟩ := hl x s.2 j e
      obtain ⟨rfl,n⟩ := hr y (s.1.mul j) (s.2.mul j) m
      exact ⟨rfl,n⟩

end Starling

namespace Starling
open BT

theorem Same.bottom_below {f g z} (k : Same f g) (p : Below (f ⬝ z) (g ⬝ z)) : Join f g := by
  obtain ⟨_,_,u,v,w⟩ := p
  rcases w.cases' with rfl | d
  · exact (k.factor (.refl _ )).mp ⟨_,u,v⟩ |>.1
  obtain ⟨_,_,e⟩ := d.add
  have bad : ∀ {i j m : List Term}, Cuts (f ⬝ z) i → Cuts (g ⬝ z) j → i ++ m = j → m = [] := by
    intro i j m r s l
    cases r with
    | app a b =>
      cases s with
      | app c d =>
        rw [List.append_assoc] at l
        obtain ⟨_,x⟩ := a.align c l
        exact (b.tree_align d k (.refl _) (x.trans (List.append_nil _).symm)).2
  cases bad (Cuts.of_red u) (Cuts.of_red v) e

theorem BT.Same.bottom {f g z w a} (k : Same f g) (h : Join z w)
    (p : Below (f ⬝ z) a) (q : Below (g ⬝ w) a) : Join f g := by
  have r := ((Join.refl g).app h).below.trans q
  rcases p.compare r with m | m
  · exact Same.bottom_below k m
  exact (Same.bottom_below k.symm m).symm

theorem BT.Same.lower {f g z w xs ys} (k : Same f g) (h : Join z w)
    (j : Join (wrap xs (f ⬝ z)) (wrap ys (g ⬝ w))) : Join f g :=
  k.bottom h ((wrap_suf _ _).toBelow.trans j.below) (wrap_suf _ _).toBelow

end Starling
