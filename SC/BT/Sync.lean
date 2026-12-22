import SC.BT.Stage

/-! Synchronizing two finite inspections at the first new visible chain. -/
namespace Starling.BT

structure Closed (F : Term → Prop) : Prop where
  one : ∀ {a}, F (s ⬝ a) → ¬ FinBT a → F a
  two : ∀ {t a b}, F t → Eval t (s ⬝ a ⬝ b) →
    (¬ FinBT a → F a) ∧ (¬ FinBT b → F b)

theorem Closed.either {F G} (p : Closed F) (q : Closed G) :
    Closed (fun x => F x ∨ G x) := by
  constructor
  · rintro a (h|h) f
    · exact .inl (p.one h f)
    · exact .inr (q.one h f)
  · rintro _ _ _ (h|h) e
    · exact ⟨fun f => .inl ((p.two h e).1 f),fun f => .inl ((p.two h e).2 f)⟩
    · exact ⟨fun f => .inr ((q.two h e).1 f),fun f => .inr ((q.two h e).2 f)⟩

theorem Pass.reach {P E F G t u} (p : Pass P E t) (f : Closed F) (g : Closed G)
    (a : F t) (b : G u) (h : Gap t u) : ∃ v w, E v ∧ F v ∧ G w ∧ Gap v w := by
  induction p generalizing u with
  | stop k => exact ⟨_,_,k,a,b,h⟩
  | fin k => exact (h.infinite k).elim
  | one _ ih =>
    obtain ⟨_,rfl,i⟩ := h.same.one
    have q : Gap _ _ := ⟨i,fun s => h.fail (.one s)⟩
    exact ih (f.one a q.infinite) (g.one b q.symm.infinite) q
  | two e _ _ _ i m =>
    obtain ⟨_,_,r,_⟩ := h.same.two e
    rcases h.child e r with z|z
    · exact i ((f.two a e).1 z.infinite) ((g.two b r).1 z.symm.infinite) z
    · exact m ((f.two a e).2 z.infinite) ((g.two b r).2 z.symm.infinite) z

theorem Closed.all : Closed (fun _ => True) :=
  ⟨fun _ _ => trivial,fun _ _ => ⟨fun _ => trivial,fun _ => trivial⟩⟩

theorem Pass.two_inv {P E t a b} (p : Pass P E t) (e : Eval t (s ⬝ a ⬝ b))
    (i : ¬FinBT t) (h : ¬ E t) : P a ∧ Pass P E a ∧ Pass P E b := by
  cases p with
  | stop k => contradiction
  | fin k => contradiction
  | one => cases e.one_inv
  | two k u v w => cases e.unique k; exact ⟨u,v,w⟩

theorem Pass.one_inv {P E a} (p : Pass P E (s ⬝ a)) (i : ¬FinBT a)
    (h : ¬ E (s ⬝ a)) : Pass P E a := by
  cases p with
  | stop => contradiction
  | fin k => exact (i (fin_one.mp k)).elim
  | one k => exact k
  | two k => cases k.one_inv

theorem edge_gap {P t z q} (p : To P z t) (d : Displays q z)
    (k : ∀ {y}, P y → ¬ Same y q) (h : Gap t z) : False := by
  obtain ⟨_,e⟩ := d
  obtain ⟨_,_,f,i,_⟩ := h.same.symm.two e
  exact k (p.two_inv f h.infinite h.ne).1 i.symm

theorem synchronize {P t u z q} (p : To P z t) (r : To P z u) (d : Displays q z)
    (k : ∀ {y}, P y → ¬ Same y q) (h : Gap t u) : False := by
  induction p generalizing u with
  | stop e => subst_vars; exact edge_gap r d k h.symm
  | fin f => exact h.infinite f
  | @one a i ih =>
    by_cases e : u = z
    · subst u; exact edge_gap i.one d k h
    obtain ⟨_,rfl,s⟩ := h.same.one
    have f : Gap _ _ := ⟨s,fun v => h.fail (.one v)⟩
    exact ih (r.one_inv f.symm.infinite e) f
  | two e l a b i j =>
    by_cases w : u = z
    · subst u; exact edge_gap (.two e l a b) d k h
    obtain ⟨_,_,f,_⟩ := h.same.two e
    obtain ⟨_,y,m⟩ := r.two_inv f h.symm.infinite w
    rcases h.child e f with c|c
    · exact i y c
    · exact j m c

/-- All remaining infinite paths are in the current stage or at its boundary. -/
def Regular (t : Term) := ∃ q, Stage q ∧ To (Allows q) (anchor q) t

theorem Stage.regular {p} (k : Stage p) : Regular (p ⬝ grow p) :=
  ⟨_,k.next,k.wall.symm ▸ between k.chain k.grown⟩

namespace Regular

theorem now {t} (p : Regular t) : ∃ q, Stage q ∧ To (Allows q) (anchor q) t ∧ t ≠ anchor q := by
  obtain ⟨q,a,b⟩ := p
  by_cases h : t = anchor q
  · subst t; exact ⟨_,a.next,a.segment,a.advance⟩
  exact ⟨_,a,b,h⟩

theorem closed : Closed Regular := by
  constructor
  · intro a h i
    obtain ⟨_,p,b,k⟩ := h.now
    exact ⟨_,p,b.one_inv i k⟩
  · intro t a b h e
    obtain ⟨_,p,r,k⟩ := h.now
    have u : ¬FinBT a → ¬FinBT t := fun v f => v ((fin_eval e).mp f).1
    have v : ¬FinBT b → ¬FinBT t := fun i f => i ((fin_eval e).mp f).2
    exact ⟨fun i => ⟨_,p,(r.two_inv e (u i) k).2.1⟩,fun i => ⟨_,p,(r.two_inv e (v i) k).2.2⟩⟩

theorem mark {u q t} (p : Regular u) (f : ¬FinBT u)
    (e : Eval u (s ⬝ t ⬝ q)) {x} (a : Chain x) (h : Same t x) :
    Stage x ∧ To (Allows x) (anchor x) u := by
  obtain ⟨_,v,r,k⟩ := p.now
  rcases (r.two_inv e f k).1 with l|rfl
  · exact (l a h).elim
  have eq := v.chain.normal.eq (h.symm.normal a.normal)
  subst_vars
  exact ⟨v,r⟩

theorem spot {F t u} (f : Closed F) (p : Regular t) (b : F u) (g : Gap t u) :
    ∃ x v w, Chain x ∧ Displays x v ∧ Regular v ∧ F w ∧ Gap v w := by
  obtain ⟨q,k,r⟩ := p
  obtain ⟨a,w,d⟩ := k.start
  have m := r.erase.thenTo w.erase
  obtain ⟨_,_,rfl,l,j,h⟩ := m.reach closed f ⟨_,k,r⟩ b g
  exact ⟨_,_,_,k.grown,d,l,j,h⟩

theorem complete {t u} (p : Regular t) (b : Regular u) (g : Gap t u) : False := by
  obtain ⟨x,v,w,c,⟨_,e⟩,m,n,h⟩ := spot closed p b g
  obtain ⟨k,i⟩ := m.mark h.infinite e c (.refl _)
  obtain ⟨_,_,f,y,_⟩ := h.same.two e
  obtain ⟨_,j⟩ := n.mark h.symm.infinite f c y.symm
  obtain ⟨a,r,d⟩ := k.start
  apply synchronize (i.thenTo (r.allow x)) (j.thenTo (r.allow x)) d _ h
  rintro y (q|equal) h
  · exact q k.grown h
  · subst y; have eq := c.normal.eq (h.symm.normal k.grown.normal)
    have z := congrArg size eq
    have := size_pos (tip x)
    simp only [size] at z
    omega

end Regular
end Starling.BT
