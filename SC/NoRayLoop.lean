import SC.Join
import SC.Classification

namespace Starling

theorem Normal.s : Normal Term.s := by intro _ p; cases p

theorem Normal.one {x} (hx : Normal x) : Normal (Term.s ⬝ x) := by
  intro _ p
  cases p with
  | left _ k => cases k
  | right _ k => exact hx _ k

theorem Normal.two {x y} (hx : Normal x) (hy : Normal y) :
    Normal (Term.s ⬝ x ⬝ y) := by
  intro _ p
  cases p with
  | left _ k => exact hx.one _ k
  | right _ k => exact hy _ k

theorem G_normal (n) : Normal (G n) := by
  induction n with
  | zero => exact .two (.one .s) (.one .s)
  | succ n ih => exact .two .s ih

theorem G_size (n) : size (G n) = 2*n+5 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [G,Iₛ,size,ih]; omega

inductive RayPath : Term → Term → Prop where
  | refl (a) : RayPath a a
  | cons {t x y u} : Eval t (s ⬝ x ⬝ y) → RayPath y u → RayPath t u

theorem RayPath.trans {t u v} (p : RayPath t u) (q : RayPath u v) : RayPath t v := by
  induction p with
  | refl => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem RayPath.change {t u v} (p : RayPath t u) (k : Join t v) :
    ∃ w, RayPath v w ∧ Join u w := by
  induction p generalizing v with
  | refl => exact ⟨_,.refl _,k⟩
  | cons e _ ih =>
    obtain ⟨_,_,f,_,b⟩ := k.head e
    obtain ⟨_,q,r⟩ := ih b
    exact ⟨_,.cons f q,r⟩

def RayLoop (t) := ∃ x y u, Eval t (s ⬝ x ⬝ y) ∧ RayPath y u ∧ Join t u

theorem RayLoop.advance {t x y} (l : RayLoop t) (e : Eval t (s ⬝ x ⬝ y)) : RayLoop y := by
  obtain ⟨_,_,_,f,p,r⟩ := l
  cases e.unique f
  obtain ⟨_,_,k,_,b⟩ := r.head e
  cases p with
  | refl => exact ⟨_,_,_,k,.refl _,b⟩
  | cons g q => exact ⟨_,_,_,g,q.trans (.cons k (.refl _)),b⟩

namespace Ray

def Higher (n : Nat) (t : Term) :=
  ∃ i j, t = Z i j ∧ n < (if i = 0 then j+1 else j)

theorem Higher.advance {n t x y} (h : Higher n t) (e : Eval t (s ⬝ x ⬝ y)) :
    Higher n y ∧ ∃ k, n < k ∧ x = G k := by
  obtain ⟨i,j,rfl,h⟩ := h
  cases i with
  | zero =>
    cases e.unique (z_zero j)
    simp at h
    exact ⟨⟨_,_,rfl,by split <;> omega⟩,_,h,rfl⟩
  | succ i =>
    cases e.unique (z_succ i j)
    simp at h
    exact ⟨⟨_,_,rfl,by split <;> omega⟩,_,h,rfl⟩

theorem Higher.path {n t v} (h : Higher n t) (p : RayPath t v) : Higher n v := by
  induction p with
  | refl => exact h
  | cons e _ ih => exact ih (h.advance e).1

theorem one_no_loop (n) : ¬ RayLoop (Z 1 n) := by
  rintro ⟨_,_,_,e,p,r⟩
  cases e.unique (z_succ 0 n)
  have h : Higher n (Z 0 n) := ⟨0,n,rfl,by simp⟩
  obtain ⟨_,_,k,a,_⟩ := r.head (z_succ 0 n)
  obtain ⟨_,lt,rfl⟩ := ((h.path p).advance k).2
  have q := congrArg size (a.normal (G_normal _) (G_normal _))
  simp only [G_size] at q
  omega

theorem pos_no_loop (m n) : ¬ RayLoop (Z (m+1) n) := by
  induction m with
  | zero => exact one_no_loop n
  | succ m ih => exact fun p => ih (p.advance (z_succ _ _))

theorem seed_no_loop (m n) : ¬ RayLoop (Z m n) := by
  intro p
  cases m with
  | succ => exact pos_no_loop _ _ p
  | zero =>
    have q := p.advance (z_zero n)
    cases n with
    | succ => exact pos_no_loop _ _ q
    | zero => exact pos_no_loop _ _ (q.advance (z_zero 1))

end Ray

theorem no_ray_loop (t) : ¬ RayLoop t := by
  induction settles t with
  | stop k =>
    rintro ⟨_,_,_,e,_⟩
    exact k _ _ e
  | seed m n => exact Ray.seed_no_loop m n
  | more e _ ih => exact fun l => ih (l.advance e)

end Starling
