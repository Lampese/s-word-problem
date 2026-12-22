import SC.BT.QuietRay

/-! The second family without visible chains consists of finite right
combs of copies of the next infinite tree, terminated by a dead leaf. -/
namespace Starling.BT

abbrev R (m n) := Z m n ⬝ s

inductive Comb (a : Term) : Nat → Term → Prop where
  | zero {t} : (¬HasHead t) → Comb a 0 t
  | more {t b n} : Eval t (s ⬝ a ⬝ b) → Comb a n b → Comb a (n+1) t

namespace Comb

theorem length {a b m n t u} (p : Comb a m t) (q : Comb b n u) (h : Same t u) : m = n := by
  induction p generalizing n u with
  | zero d =>
    cases q with
    | zero => rfl
    | more e => exact ((h.dead d) ⟨_,e⟩).elim
  | more e _ ih =>
    cases q with
    | zero d => exact ((h.symm.dead d) ⟨_,e⟩).elim
    | more f k => exact congrArg Nat.succ (ih k (h.parts e f).2)

theorem agree {a b m n t u} (p : Comb a m t) (q : Comb b n u) (h : Same t u)
    (k : Agree a b) : Agree t u := by
  cases p.length q h
  induction p generalizing u with
  | zero d => exact .dead d (h.dead d)
  | more e _ ih =>
    cases q with
    | more f l => exact .two e f k (ih (h.parts e f).2 l)

theorem head {a b m n t u} (p : Comb a (m+1) t) (q : Comb b (n+1) u)
    (h : Same t u) : Same a b := by
  cases p with
  | more e =>
    cases q with
    | more f => exact (h.parts e f).1

theorem exists_mul {a} (w : Wide a) (n) : Comb a n (G n ⬝ s ⬝ a) := by
  induction n with
  | zero =>
    apply Comb.zero
    rw [has_wide w]
    have e : Eval (G 0 ⬝ s) (s ⬝ (Iₛ ⬝ s) ⬝ (s ⬝ (Iₛ ⬝ s))) := h2 _ _
    rintro (eq|⟨_,eq⟩|⟨_,_,p,t⟩)
    · contradiction
    · cases eq
    · cases p.unique e; exact no_tower_two t
  | succ n ih => exact .more (.push (h1 _ _) (.two _ _)) ih

end Comb

theorem R_wide (m n) : Wide (R m n) := wide_of_ne (by simp [Z]) _

theorem R_run {m n} (l : Live m n) :
    Comb (R (phase m n).1 (phase m n).2) (phase m n).2 (R m n) := by
  cases m with
  | zero => exact .more (.push (z_zero _) (.push (h1 _ _) (.two _ _))) (Comb.exists_mul (R_wide n (n+1)) n)
  | succ m =>
    cases n with
    | zero => simp [Live] at l
    | succ n => exact .more (.push (z_succ _ _) (.push (h1 _ _) (.two _ _))) (Comb.exists_mul (R_wide m (n+1)) n)

theorem R_inf {m n} (l : Live m n) : ¬FinBT (R m n) :=
  fun h => ((extra_iff _ _).mp h) l

theorem R_live {m n} (l : ¬FinBT (R m n)) : Live m n :=
  Classical.byContradiction fun k => l ((extra_iff _ _).mpr k)

theorem positive {m n} (l : Live m n) : ∃ k, (phase m n).2 = k+1 := by
  cases m with
  | zero => exact ⟨_,rfl⟩
  | succ m =>
    cases n with
    | zero => simp [Live] at l
    | succ => exact ⟨_,rfl⟩

theorem Live.progress {m n} (l : Live m n) : Live (phase m n).1 (phase m n).2 := by
  obtain ⟨_,e⟩ := positive l
  exact .inr (by rw [e]; simp)

theorem R_signal : Signal R := by
  intro m n i j h w
  have l := R_live h
  have k := R_live (fun x => h (w.symm.finite x))
  have p := R_run l
  have q := R_run k
  refine ⟨p.length q w,R_inf l.progress,?_⟩
  obtain ⟨_,e⟩ := positive l
  obtain ⟨_,f⟩ := positive k
  generalize (phase m n).1 = a, (phase i j).1 = b at *
  revert p q
  generalize (phase m n).2 = x, (phase i j).2 = y at *
  subst_vars
  exact fun p q => p.head q w

theorem R_agree {m n i j} (l : Live m n) (k : Live i j)
    (h : Same (R m n) (R i j)) : Agree (R m n) (R i j) := by
  have e := R_signal.identify (R_inf l) h
  apply (R_run l).agree (R_run k) h
  rw [e]
  exact .eq _

def Fan (t : Term) := ∃ m n k, Live m n ∧ Comb (R m n) (k+1) t

namespace Fan

theorem start {m n} (l : Live m n) : Fan (R m n) := by
  obtain ⟨k,e⟩ := positive l
  exact ⟨_,_,k,l.progress,e ▸ R_run l⟩

theorem shape {t} (p : Fan t) : ∃ x y, Eval t (s ⬝ x ⬝ y) ∧ Fan x ∧ ¬FinBT x ∧
    ((¬HasHead y) ∨ (Fan y ∧ ¬FinBT y)) := by
  obtain ⟨_,_,k,l,a⟩ := p
  cases a with
  | more e q =>
    refine ⟨_,_,e,start l,R_inf l,?_⟩
    cases q with
    | zero h => exact .inl h
    | more u r => exact .inr ⟨⟨_,_,_,l,.more u r⟩,fun h => R_inf l ((fin_eval u).mp h).1⟩

theorem closed : Closed Fan := by
  constructor
  · intro _ h _
    obtain ⟨_,_,e,_⟩ := h.shape
    cases e.one_inv
  · intro _ _ _ h e
    obtain ⟨_,_,f,w,_,k⟩ := h.shape
    cases e.unique f
    refine ⟨fun _ => w,fun i => ?_⟩
    rcases k with d|k
    · exact (i (fin_dead d)).elim
    exact k.1

theorem complete {t u} (p : Fan t) (q : Fan u) (g : Gap t u) : False := by
  obtain ⟨_,_,_,h,a⟩ := p
  obtain ⟨_,_,_,l,b⟩ := q
  exact g.fail (a.agree b g.same (R_agree h l (a.head b g.same)))

/-- A silent ray always has a headed, finite right child. In a comb
the right child is either headless or infinite. -/
theorem disjoint {t u} (p : Fan t) (q : Silent u) (h : Same t u) : False := by
  obtain ⟨_,_,e,_,_,a⟩ := p.shape
  obtain ⟨m,n,rfl⟩ := q
  obtain ⟨_,f,b⟩ := H_run m n
  have r := (h.parts e f).2
  rcases a with d|k
  · generalize (phase m n).2 = a at b
    cases b with
    | base j | succ j => exact r.dead d ⟨_,j⟩
  exact k.2 (r.symm.finite b.finite)

end Fan
end Starling.BT
