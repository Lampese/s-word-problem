import SC.Chains

/-! A diagonal chain trajectory has at most three tests before it
stops or enters a region where every further test succeeds. -/
namespace Starling.BT

def Short (x : Term) := x = Iₛ ∨ x = Jₛ
def Moves (p x : Term) := gate p (strict (x ⬝ p)) = true
def Runs (p x : Term) := Moves p x ∧
  ((Short x ∧ Short (tip p)) ∨ (x = Kₛ ∧ tip p = Iₛ))

instance decShort (x) : Decidable (Short x) := by unfold Short; infer_instance
instance decMoves (p x) : Decidable (Moves p x) := by unfold Moves; infer_instance
instance decRuns (p x) : Decidable (Runs p x) := by unfold Runs; infer_instance

theorem monotoneGate {p a b} (r : Chain p) (e : a = true → b = true)
    (h : gate p a = true) : gate p b = true := by
  induction r with
  | @base x y t u =>
    rw [gate_base u.1] at *
    unfold terminal at *
    split at h <;> first | contradiction | exact h | exact e h
  | @more x y t u ih =>
    rw [gate_more u] at h ⊢
    obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih m⟩
    unfold prefixBit at *
    split at l <;> first | contradiction | exact l | exact e l

theorem bitAdd {x p b} (r : Chain p) (h : Short x) :
    gate (x ⬝ p) b = gate p b := by
  rcases h with rfl|rfl <;> rw [gate_more r] <;> rfl

theorem strictAdd {x p} (r : Chain p) (h : Short x) :
    strict p = true → strict (x ⬝ p) = true := by
  rcases h with rfl|rfl
  · intro; rfl
  simp [strict,show ¬Tower p from r.wide]

theorem Runs.next {p x} (d : Runs p x) (q : Chain p) (t : Tall x) :
    Runs (x ⬝ p) (tip p) := by
  unfold Runs Moves
  rw [tip_add t q]
  obtain ⟨m,h|⟨rfl,k⟩⟩ := d
  · rw [bitAdd q h.1]
    exact ⟨monotoneGate q (strictAdd (t.chain q) h.2) m,.inl ⟨h.2,h.2⟩⟩
  rw [k,gate_more q]
  have g : gate p true = true := monotoneGate q (fun _ => rfl) m
  exact ⟨by change (true && gate p true) = true; simpa, .inl ⟨.inl rfl,.inl rfl⟩⟩

theorem runsInfinite {p x} (q : Chain p) (t : Tall x) (d : Runs p x) : ¬FinBT (p ⬝ (x ⬝ p)) := by
  rintro ⟨n,h⟩
  induction n using Nat.strongRecOn generalizing p x with
  | ind _ ih =>
    obtain ⟨_,l,e⟩ := (pairVia q (t.chain q)).drop d.1 h
    exact ih _ l (t.chain q) q.tall (d.next q t) e

theorem nextShape {p x} (q : Chain p) (t : Tall x) (h : Moves (x ⬝ p) (tip p)) :
    Short x ∨ x = Kₛ ∧ tip p = Iₛ := by
  unfold Moves at h
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ t =>
    rw [gate_more q] at h
    have d := (Bool.and_eq_true_iff.mp h).1
    cases t with
    | base => exact .inl (.inl rfl)
    | succ t =>
      cases t with
      | base => exact .inl (.inr rfl)
      | succ t =>
        cases t with
        | succ => contradiction
        | base =>
          right
          refine ⟨rfl,?_⟩
          change strict (tip p ⬝ (Kₛ ⬝ p)) = true at d
          have a := q.tall
          generalize tip p = u at *
          obtain ⟨a,n⟩ := a
          cases a with
          | base => contradiction
          | succ t =>
            cases t with
            | base => rfl
            | succ t =>
              cases t with
              | base =>
                have w : ¬Tower (Kₛ ⬝ p) := no_tower_two
                simp [strict,w,Kₛ,Jₛ,Iₛ] at d
              | succ => contradiction

theorem diag_iff {p x} (q : Chain p) (t : Tall x) : FinBT (p ⬝ (x ⬝ p)) ↔ ¬Runs p x := by
  constructor
  · exact fun h k => runsInfinite q t k h
  intro k
  apply (pairVia q (t.chain q)).back
  intro s
  apply (pairVia (t.chain q) (q.tall.chain (t.chain q))).back
  intro h
  rw [tip_add t q]
  apply (pairVia (q.tall.chain (t.chain q)) (q.tall.chain (q.tall.chain (t.chain q)))).back
  intro u
  exfalso
  apply k
  refine ⟨s,?_⟩
  rcases nextShape q t h with a|a
  · have l : Moves (tip p ⬝ (x ⬝ p)) (tip (x ⬝ p)) := by rwa [tip_add t q]
    rcases nextShape (t.chain q) q.tall l with b|⟨b,e⟩
    · exact .inl ⟨a,b⟩
    rw [tip_add t q,b] at e
    contradiction
  exact .inr a

theorem chain_iff {p q} (a : Chain p) (b : Chain q) :
    FinBT (p ⬝ q) ↔ (gate p (strict q) = true → ¬ Runs q (tip p)) := by
  rw [(pairVia a b).iff]
  exact imp_congr_right (fun _ => diag_iff b a.tall)

def chainDecision (p q) (a : Chain p) (b : Chain q) : Decidable (FinBT (p ⬝ q)) :=
  decidable_of_iff' _ (chain_iff a b)

end Starling.BT
