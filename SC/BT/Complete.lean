import SC.BT.Comb

/-!
Every infinite branch of a finite presentation reaches one of the
three regions. Equal trees admit a finite certificate on presentations.
-/
namespace Starling.BT

def Region (t) := Regular t ∨ Silent t ∨ Fan t

theorem region_closed : Closed Region :=
  Regular.closed.either (Silent.closed.either Fan.closed)

theorem no_mark {t} (h : Silent t ∨ Fan t) : ∃ a b, Eval t (s ⬝ a ⬝ b) ∧ Quiet a := by
  rcases h with p | p
  · obtain ⟨_,_,e,_,w,_⟩ := p.shape
    exact ⟨_,_,e,quietInf w⟩
  obtain ⟨_,_,e,_,w,_⟩ := p.shape
  exact ⟨_,_,e,quietInf w⟩

theorem marked_gap {t u} (a : Regular t) (b : Silent u ∨ Fan u) (h : Gap t u) : False := by
  obtain ⟨_,_,_,x,⟨_,e⟩,_,d,k⟩ := Regular.spot (Silent.closed.either Fan.closed) a b h
  obtain ⟨_,_,f,i⟩ := no_mark d
  exact i x (k.same.parts e f).1.symm

theorem region_gap {t u} (a : Region t) (b : Region u) (h : Gap t u) : False := by
  rcases a with r | k
  · rcases b with q|q
    · exact r.complete q h
    · exact marked_gap r q h
  rcases b with r|k'
  · exact marked_gap r k h.symm
  rcases k with z|z <;> rcases k' with w|w
  · exact z.complete w h
  · exact w.disjoint z h.same.symm
  · exact z.disjoint w h.same
  · exact z.complete w h

abbrev Reaches (t) := Pass (fun _ => True) Region t

/-- If the tip is J, an infinite trajectory with a false strictness
bit has exactly one possible chain shape. -/
theorem hidden {p} (a : Chain p) (e : tip p = Jₛ)
    (k : strict p = false) (h : gate p false = true) : ∃ n, p = H n := by
  induction a with
  | @base x y t u =>
    rw [tip_base u.1] at e
    subst y
    rw [gate_base u.1] at h
    obtain ⟨t,n⟩ := t
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base => simp [strict,Tower.succ (.succ .base)] at k
      | succ t =>
        cases t with
        | base => exact ⟨0,rfl⟩
        | succ t => cases t <;> contradiction
  | @more x y t u ih =>
    rw [tip_more u] at e
    rw [gate_more u] at h
    have d := Bool.and_eq_true_iff.mp h
    cases t with
    | base => contradiction
    | succ t =>
      cases t with
      | base =>
        simp [strict,show ¬Tower y from u.wide] at k
        obtain ⟨n,rfl⟩ := ih e k d.2
        exact ⟨n+1,rfl⟩
      | succ t =>
        have v := d.1
        cases t <;> contradiction

theorem diagonal {p} (a : Chain p) (s : Short (tip p)) : Reaches (p ⬝ grow p) := by
  by_cases k : strict p = true
  · exact .stop (.inl (Stage.regular ⟨a,s,k⟩))
  by_cases f : FinBT (p ⬝ grow p)
  · exact .fin f
  rcases s with e | e
  · have t : Stage (grow p) := by
      refine ⟨a.tall.chain a,?_,?_⟩
      · rw [tip_add a.tall a,e]; exact .inl rfl
      · unfold grow; rw [e]; rfl
    have r := t.regular
    unfold grow at r
    rw [tip_add a.tall a] at r
    exact (cross a t.chain).thenTo (.stop (.inl r))
  have g : gate p (strict (grow p)) = true := Classical.byContradiction fun m =>
    f ((pairVia a (a.tall.chain a)).back fun j => (m j).elim)
  have w : strict p = false := Bool.eq_false_iff.mpr k
  have v : strict (grow p) = false := by
    unfold grow; rw [e]; simp [strict,show ¬Tower p from a.wide,w]
  rw [v] at g
  obtain ⟨n,r⟩ := hidden a e w g
  apply Pass.stop
  right; left
  exact ⟨n,n+1,by unfold grow; rw [e,r]; rfl⟩

theorem pair_reaches {p q} (a : Chain p) (b : Chain q) : Reaches (p ⬝ q) := by
  by_cases k : FinBT (p ⬝ q)
  · exact .fin k
  apply (cross a b).thenTo
  have r : Runs q (tip p) := Classical.byContradiction fun x =>
    k ((chain_iff a b).mpr (fun _ => x))
  have c := a.tall.chain b
  apply (cross b c).thenTo
  have u : Short (tip q) := by
    rcases r.2 with z|z
    · exact z.2
    exact .inl z.2
  have t := diagonal c (by rw [tip_add a.tall b]; exact u)
  unfold grow at t
  rwa [tip_add a.tall b] at t

theorem reaches_form {t} (p : Form t) : Reaches t := by
  induction p with
  | dead h => exact .fin (fin_dead h)
  | zero => exact .fin fin_s
  | one _ ih => exact .one ih
  | two _ _ i j => exact .two (.two _ _) trivial i j
  | pair h k => exact pair_reaches h k
  | extra i j =>
    by_cases h : Live i j
    · exact .stop (.inr (.inr (Fan.start h)))
    exact .fin ((extra_iff _ _).mpr h)

theorem complete {t u} (p : Reaches t) (q : Reaches u) (h : Same t u) : Agree t u := by
  apply Classical.byContradiction
  intro k
  -- Keep the presentation condition on the other side during the first inspection.
  have r : Closed Reaches := by
    constructor
    · intro z c i
      by_cases e : Region (s ⬝ z)
      · exact .stop (region_closed.one e i)
      exact c.one_inv i e
    intro x y z c e
    by_cases l : Region x
    · exact ⟨fun i => .stop ((region_closed.two l e).1 i),fun i => .stop ((region_closed.two l e).2 i)⟩
    exact ⟨fun i => (c.two_inv e (fun f => i ((fin_eval e).mp f).1) l).2.1,
      fun i => (c.two_inv e (fun f => i ((fin_eval e).mp f).2) l).2.2⟩
  obtain ⟨_,_,a,_,b,j⟩ := p.reach Closed.all r trivial q (Gap.mk h k)
  obtain ⟨_,_,l,_,m,g⟩ := b.reach Closed.all region_closed trivial a j.symm
  exact region_gap l m g

theorem same_iff_sensible {a b} : Same a b ↔ Sensible a b := by
  refine ⟨fun h => ?_,sensible_same⟩
  obtain ⟨_,p,r⟩ := forest a
  obtain ⟨_,q,s⟩ := forest b
  have k := (sensible_same p.join.sensible.symm).trans (h.trans (sensible_same q.join.sensible))
  exact p.join.sensible.trans
    ((complete (reaches_form r) (reaches_form s) k).sensible.trans q.join.symm.sensible)

theorem Same.factor {a b x y} (f : Same a b) (g : Same x y) :
    Join (a ⬝ x) (b ⬝ y) ↔ Join a b ∧ Join x y :=
  (same_iff_sensible.mp f).iff (same_iff_sensible.mp g)

end Starling.BT
