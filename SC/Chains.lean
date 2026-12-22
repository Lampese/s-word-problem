import SC.Flow

/-! Exact transition from a pair of tower chains to the next pair. -/
namespace Starling.BT

/-- The last tower in the chain. -/
def tip : Term → Term
  | s ⬝ _ ⬝ b => if Tower b then b else tip b
  | _ => s

theorem tip_base {a b} (t : Tower b) : tip (s ⬝ a ⬝ b) = b := by simp [tip,t]

theorem tip_more {a b} (h : Chain b) : tip (s ⬝ a ⬝ b) = tip b := by
  simp [tip,show ¬Tower b from h.wide]

theorem Chain.tall {p} (q : Chain p) : Tall (tip p) := by
  induction q with
  | base _ b => rw [tip_base b.1]; exact b
  | more _ b ih => rw [tip_more b]; exact ih

theorem Tall.chain {x p} (h : Tall x) (q : Chain p) : Chain (x ⬝ p) := by
  obtain ⟨x,n⟩ := h
  cases x with
  | base => contradiction
  | succ a => exact .more a q

theorem tip_add {x p} (h : Tall x) (q : Chain p) : tip (x ⬝ p) = tip p := by
  obtain ⟨x,n⟩ := h
  cases x with
  | base => contradiction
  | succ a => exact tip_more q

def terminal : Term → Term → Bool → Bool
  | s ⬝ s, _, _ => true
  | s ⬝ (s ⬝ s), _, _ => true
  | s ⬝ (s ⬝ (s ⬝ s)), s ⬝ s, _ => true
  | s ⬝ (s ⬝ (s ⬝ s)), s ⬝ (s ⬝ s), d => d
  | _, _, _ => false

def prefixBit : Term → Bool → Bool
  | s, _ => true
  | s ⬝ s, _ => true
  | s ⬝ (s ⬝ s), d => d
  | _, _ => false

def gate : Term → Bool → Bool
  | s ⬝ a ⬝ b, d =>
    if Tower b then terminal a b d else prefixBit a d && gate b d
  | _, _ => false

theorem gate_base {a b d} (t : Tower b) : gate (s ⬝ a ⬝ b) d = terminal a b d := by
  simp [gate,t]
theorem gate_more {a b d} (h : Chain b) :
    gate (s ⬝ a ⬝ b) d = (prefixBit a d && gate b d) := by
  simp [gate,show ¬Tower b from h.wide]

theorem short3 {a z} (q : Tower a) (w : Wide z) :
    FinBT (q3 (s ⬝ (s ⬝ (s ⬝ a))) z) := by
  let b := s ⬝ (s ⬝ (s ⬝ a))
  have v := (w.up b).up z
  have d := dull2 w b
  have p := d (v.up z)
  have f := productDull w v ((v.up z).up (q2 b z))
  apply finPush
  apply finPush
  exact finShuttle q ((v.up z).up _) (fin_dead p) (fin_dead f) (deadDull p) (deadDull f)

theorem baseVia {a b z} (t : Tall a) (p : Tall b) (h : Chain z) :
    Via (s ⬝ a ⬝ b ⬝ z) (q2 b z) (terminal a b (strict z)) := by
  have w := h.wide
  have u := flow h ((w.up b).up _) (dull2 w b)
  have fin := fin_dead (dead4 w b)
  obtain ⟨t,n⟩ := t
  cases t with
  | base => contradiction
  | succ t =>
    cases t with
    | base => exact .right (h2 _ _) (fun _ => tallFin p (fin_normal h.normal))
    | succ t =>
      cases t with
      | base => exact .left (h3 _ _) fun k => transfer3 w p k (u.back fun _ => k)
      | succ t =>
        cases t with
        | succ t => exact .off (finHigh t w)
        | base =>
          have l := Via.left (h4 b z) (fun _ => fin)
          obtain ⟨p,nb⟩ := p
          cases p with
          | base => contradiction
          | succ t =>
            cases t with
            | base =>
              exact l.trans (.left (h1 _ _) fun k => u.back fun _ => k)
            | succ t =>
              cases t with
              | base =>
                have g := Via.left (h2 z (q2 Jₛ z)) fun _ =>
                  fin_dead (dull2 w _ (((w.up _).up _).up _))
                simpa [terminal,Kₛ,Jₛ,Iₛ,q2] using l.trans (g.trans u)
              | succ t => exact .off (l.back fun _ => short3 t w)

theorem pairVia {p z} (r : Chain p) (h : Chain z) :
    Via (p ⬝ z) (q2 (tip p) z) (gate p (strict z)) := by
  induction r with
  | base t b =>
    rw [tip_base b.1,gate_base b.1]
    exact baseVia t b h
  | @more a b t q ih =>
    rw [tip_more q,gate_more q]
    have w := h.wide
    have d := productDull q.wide w
    have l := flow h (w.up _) d
    have f := fin_dead (d ((w.up b).up z))
    apply Via.trans _ ih
    cases t with
    | base => exact .right (h1 _ _) fun _ => fin_normal h.normal
    | succ t =>
      cases t with
      | base => exact .left (h2 _ _) fun k => l.back fun _ => k
      | succ t =>
        cases t with
        | base => simpa [prefixBit] using Via.both (h3 _ _) l (Via.off f)
        | succ t =>
          cases t with
          | base => exact .off (FinBT.eval (h4 _ _) f (fin_dead (dead4 w _)))
          | succ t => exact .off (finHigh t w)

end Starling.BT
