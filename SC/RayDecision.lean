import SC.Sealed
import SC.NoRayLoop

/-! Running the ray classifier and comparing a Zachos pair to any input. -/
namespace Starling

def numberG : Term → Option Nat
  | s ⬝ (s ⬝ s) ⬝ (s ⬝ s) => some 0
  | s ⬝ s ⬝ a => (numberG a).map Nat.succ
  | _ => none

theorem numberG_done (i) : numberG (G i) = some i := by
  induction i with
  | zero => rfl
  | succ i ih => change (numberG (G i)).map Nat.succ = _; simp [ih]

theorem numberG_ok {t i} (h : numberG t = some i) : t = G i := by
  induction t generalizing i with
  | s => contradiction
  | app f z _ ih =>
    unfold numberG at h
    split at h
    · cases h; assumption
    · rename_i e; cases e
      obtain ⟨j,p,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih p]; rfl
    · contradiction

def numberZ : Term → Option (Nat × Nat)
  | s => none
  | x ⬝ y => do return (← numberG x, ← numberG y)

theorem numberZ_done (i j) : numberZ (Z i j) = some (i,j) := by
  simp [numberZ,numberG_done]

theorem numberZ_ok {t i j} (h : numberZ t = some (i,j)) : t = Z i j := by
  cases t with
  | s => contradiction
  | app x y =>
    cases a : numberG x <;> cases b : numberG y <;> simp [numberZ,a,b] at h
    obtain ⟨rfl,rfl⟩ := h
    rw [numberG_ok a,numberG_ok b]

/-- A transition is taken only before entering the explicit infinite family. -/
inductive Advance : Term → Term → Prop where
  | step {t x y} : numberZ t = none → Eval t (s ⬝ x ⬝ y) → Advance y t

theorem advance_wf : WellFounded Advance := by
  constructor
  intro t
  induction settles t with
  | stop k =>
    exact .intro _ (by rintro _ ⟨_,e⟩; exact (k _ _ e).elim)
  | seed =>
    exact .intro _ (by rintro _ ⟨h,_⟩; rw [numberZ_done] at h; contradiction)
  | more e _ ih =>
    refine .intro _ ?_
    rintro _ ⟨_,p⟩
    cases e.unique p
    exact ih

inductive Inspect (t : Term) : Type where
  | stop : Stable t → Inspect t
  | seed (i j) : t = Z i j → Inspect t
  | next (x y) : Eval t (s ⬝ x ⬝ y) → Advance y t → Inspect t

def inspect (t) : Inspect t :=
  match h : numberZ t with
  | some (i,j) => .seed i j (numberZ_ok h)
  | none =>
    match decideHead t with
    | isFalse k => .stop fun _ _ e => k ⟨_,e⟩
    | isTrue k =>
      let q := witnessedHead t k
      match e : q.val with
      | s => .stop (by intro _ _ p; cases (q.property.unique p).symm.trans e)
      | s ⬝ _ => .stop (by intro _ _ p; cases (q.property.unique p).symm.trans e)
      | s ⬝ a ⬝ b =>
        let f : Eval t (s ⬝ a ⬝ b) := e ▸ q.property
        .next a b f (.step h f)
      | _ ⬝ _ ⬝ _ ⬝ _ => False.elim (impossible_head (e ▸ q.property : Eval t (_ ⬝ _ ⬝ _ ⬝ _)))

inductive Exit (t : Term) : Type where
  | stop : Stable t → Exit t
  | seed (i j) : t = Z i j → Exit t

inductive Items : Term → List Term → Term → Prop where
  | done (t) : Items t [] t
  | more {t x y l u} : Eval t (s ⬝ x ⬝ y) → Items y l u → Items t (x::l) u

structure Scan (t : Term) where
  items : List Term
  last : Term
  proof : Items t items last
  result : Exit last

theorem Items.path {t u l} (p : Items t l u) : RayPath t u := by
  induction p with
  | done => exact .refl _
  | more e _ ih => exact .cons e ih

theorem Items.expand {t u l} (p : Items t l u) (z) :
    Red (t ⬝ z) (wrap (l.reverse.map (fun x => x ⬝ z)) (u ⬝ z)) := by
  induction p with
  | done => exact .refl _
  | more e _ ih =>
    rw [List.reverse_cons,List.map_append,wrap_append]
    exact (e.red.left _).trans (.cons (.root _ _ _) (.right _ ih))

section Computation
local instance (priority := high) : WellFoundedRelation Term where
  rel := Advance
  wf := advance_wf

def scan (t : Term) : Scan t :=
  match inspect t with
  | .stop h => ⟨[],t,.done t,.stop h⟩
  | .seed i j e => ⟨[],t,.done t,.seed i j e⟩
  | .next x y e _lt =>
    let k := scan y
    ⟨x :: k.items,k.last,.more e k.proof,k.result⟩
termination_by t
decreasing_by exact _lt

end Computation

theorem eval_join_iff {t u x y p q} (e : Eval t (s ⬝ x ⬝ y)) (f : Eval u (s ⬝ p ⬝ q)) :
    Join t u ↔ Join x p ∧ Join y q := by
  refine ⟨fun j => j.children e f,?_⟩
  rintro ⟨a,b⟩
  exact e.red.join.trans ((((Join.refl _).app a).app b).trans f.red.join.symm)

theorem G_join {m n} (j : Join (G m) (G n)) : m = n := by
  have hh := congrArg size (j.normal (G_normal _) (G_normal _))
  simp only [G_size] at hh
  omega

theorem Z_indices {m n i j} (h : Join (Z (m+1) n) (Z (i+1) j)) : m = i ∧ n = j := by
  have k := h.children (z_succ _ _) (z_succ _ _)
  obtain rfl := G_join k.1
  refine ⟨?_,rfl⟩
  have l := k.2
  clear h k
  induction m generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      have := G_join (l.children (z_zero _) (z_succ _ _)).1
      omega
  | succ m ih =>
    cases i with
    | zero =>
      have := G_join (l.children (z_succ _ _) (z_zero _)).1
      omega
    | succ i => exact congrArg Nat.succ (ih (l.children (z_succ _ _) (z_succ _ _)).2)

def phase : Nat → Nat → Nat × Nat
  | 0, n => (n,n+1)
  | m+1,n => (m,n)

theorem Z_phase (m n) : Join (Z m n) (Z ((phase m n).1+1) (phase m n).2) := by
  cases m with
  | zero => exact (z_zero n).red.join.trans (z_succ n (n+1)).red.join.symm
  | succ => exact .refl _

theorem Z_join_iff (m n i j) : Join (Z m n) (Z i j) ↔ phase m n = phase i j := by
  constructor
  · intro h
    have d := Z_indices ((Z_phase _ _).symm.trans (h.trans (Z_phase _ _)))
    exact Prod.ext d.1 d.2
  · intro e
    have p := Z_phase m n
    rw [e] at p
    exact p.trans (Z_phase i j).symm

theorem normal_join_iff {t u} (h : Normal u) : Join t u ↔ Red t u := by
  constructor
  · rintro ⟨_,p,q⟩; rwa [h.eq q] at p
  · exact Red.join

section Computation
local instance (priority := high) : WellFoundedRelation Term where
  rel := Advance
  wf := advance_wf

def ZDecision (t : Term) (i j : Nat) : Decidable (Join t (Z i j)) :=
  match inspect t with
  | .stop h => isFalse (by
      intro r
      cases i with
      | zero =>
        obtain ⟨_,_,p,_⟩ := r.symm.head (z_zero _)
        exact h _ _ p
      | succ =>
        obtain ⟨_,_,p,_⟩ := r.symm.head (z_succ _ _)
        exact h _ _ p)
  | .seed _ _ e => by rw [e]; exact decidable_of_iff' _ (Z_join_iff _ _ _ _)
  | .next x y e _lt =>
    match i with
    | 0 =>
      let _ := ZDecision y j (j+1)
      let _ : Decidable (Join x (G (j+1))) :=
        @decidable_of_iff' _ _ (normal_join_iff (G_normal _)) (toNormal _ _ (G_normal _))
      decidable_of_iff' _ (eval_join_iff e (z_zero j))
    | i+1 =>
      let _ := ZDecision y i j
      let _ : Decidable (Join x (G j)) :=
        @decidable_of_iff' _ _ (normal_join_iff (G_normal _)) (toNormal _ _ (G_normal _))
      decidable_of_iff' _ (eval_join_iff e (z_succ i j))
termination_by t
decreasing_by all_goals exact _lt

end Computation
end Starling
