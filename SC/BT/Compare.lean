import SC.BT.Reduce

/-! Total comparison of Böhm trees, including infinite ones. The
positive branch also returns every remaining headless comparison. -/
namespace Starling.BT

inductive Result (t u : Term) where
  | diff (depth : Nat) (h : observe depth t ≠ observe depth u)
  | matchAt (l : Tests) (ok : Correct t u l)

def Done (t u : Term) (n : Nat) :=
  observe n t ≠ observe n u ∨ (∃ l, resolve n t u = some l)

theorem eventually {t u} (p : Form t) (q : Form u) : ∃ n, Done t u n := by
  by_cases k : Same t u
  · obtain ⟨_,h⟩ := (complete (reaches_form p) (reaches_form q) k).resolves
    exact ⟨_,.inr (h _ (Nat.le_refl _))⟩
  apply Classical.byContradiction
  exact fun h => k fun n => Classical.byContradiction fun e => h ⟨n,.inl e⟩

def seek (t u) (k : ∃ n, Done t u n) (n : Nat) (le : n ≤ Classical.choose k) : Result t u :=
  match h : resolve n t u with
  | some l => .matchAt l (resolve_sound h)
  | none =>
    if d : observe n t = observe n u then
      have r : n ≠ Classical.choose k := by
        intro e
        have m := Classical.choose_spec k
        rw [← e] at m
        rcases m with i|⟨_,i⟩
        · contradiction
        · rw [h] at i; contradiction
      seek t u k (n+1) (by omega)
    else .diff n d
termination_by Classical.choose k - n
decreasing_by omega

def precompare (t u) : Result t u :=
  let v := presentation t
  let w := presentation u
  have p := v.property.1
  have q := w.property.1
  have i := sensible_same p.join.sensible
  have j := sensible_same q.join.sensible
  match seek v.val w.val (eventually v.property.2 w.property.2) 0 (Nat.zero_le _) with
  | .diff k h => .diff k fun e => h ((i k).symm.trans (e.trans (j k)))
  | .matchAt l h => .matchAt l ⟨i.trans (h.equal.trans j.symm),h.silent,
      ⟨fun g => h.spec.mp (g.after p q),
       fun a => p.join.trans ((h.spec.mpr a).trans q.join.symm)⟩⟩

/-! Try the two crowns together before searching for finite presentations.
Every answer here has a proof. Exhausting the probe just delegates to
the unbounded comparison, so its depth cannot affect the result. -/
private inductive Probe (p : Prop) where
  | yes : p → Probe p
  | no : ¬ p → Probe p
  | unknown : Probe p

private def Probe.both {p q : Prop} (x : Probe p) (y : Unit → Probe q) : Probe (p ∧ q) :=
  match x with
  | .no h => .no fun k => h k.1
  | .yes h =>
    match y () with
    | .no g => .no fun k => g k.2
    | .yes g => .yes ⟨h,g⟩
    | .unknown => .unknown
  | .unknown =>
    match y () with
    | .no g => .no fun k => g k.2
    | _ => .unknown

private def sameCrown : Crown → Crown → Prop
  | .zero, .zero | .dead, .dead => True
  | .one a, .one b => Same a b
  | .two a b, .two x y => Same a x ∧ Same b y
  | _, _ => False

private theorem sameCrown_iff (t u) : Same t u ↔ sameCrown (crown t) (crown u) := by
  have h : Same t u ↔ ∀ n, observe (n+1) t = observe (n+1) u :=
    ⟨fun i n => i _,fun i n => by cases n with | zero => rfl | succ n => exact i n⟩
  rw [h]
  simp only [observe]
  cases crown t <;> cases crown u <;> simp [sameCrown, Same, forall_and]

private def probeCrown (d : ∀ t u, Probe (Same t u)) :
    ∀ a b, Probe (sameCrown a b)
  | .zero, .zero | .dead, .dead => .yes trivial
  | .one a, .one b => d a b
  | .two a b, .two x y => .both (d a x) (fun _ => d b y)
  | .zero, .dead | .zero, .one _ | .zero, .two _ _
  | .dead, .zero | .dead, .one _ | .dead, .two _ _
  | .one _, .zero | .one _, .dead | .one _, .two _ _
  | .two _ _, .zero | .two _ _, .dead | .two _ _, .one _ => .no id

private def probe : Nat → ∀ a b, Probe (Same a b)
  | 0, _, _ => .unknown
  | n+1, a, b =>
    if h : a = b then .yes (h ▸ Same.refl a) else
    match probeCrown (probe n) (crown a) (crown b) with
    | .yes k => .yes ((sameCrown_iff a b).mpr k)
    | .no k => .no (fun s => k ((sameCrown_iff a b).mp s))
    | .unknown => .unknown

def decideSame (t u) : Decidable (Same t u) :=
  match probe 8 t u with
  | .yes k => isTrue k
  | .no k => isFalse k
  | .unknown =>
    match precompare t u with
    | .diff n k => isFalse fun g => k (g n)
    | .matchAt _ h => isTrue h.equal

def decideSensible (t u) : Decidable (Sensible t u) :=
  @decidable_of_iff _ _ same_iff_sensible (decideSame t u)

def oracles (d : ∀ a b, (¬HasHead a) → (¬HasHead b) → Decidable (Join a b)) :
    ∀ l, Opaque l → Decidable (Cleared l)
  | [], _ => isTrue (by simp [Cleared])
  | (a,b) :: l, h =>
    let k := h (a,b) (by simp)
    let e := d a b k.1 k.2
    let m := oracles d l (fun p t => h p (List.mem_cons_of_mem _ t))
    decidable_of_iff (Join a b ∧ Cleared l) (by simp only [Cleared,List.forall_mem_cons])

/-- An oracle for just the headless pairs suffices. -/
def decideVia (d : ∀ a b, (¬HasHead a) → (¬HasHead b) → Decidable (Join a b))
    (t u) : Decidable (Join t u) :=
  match precompare t u with
  | .diff n k => isFalse fun g => k (sensible_same g.sensible n)
  | .matchAt _ h => @decidable_of_iff' _ _ h.spec (oracles d _ h.silent)

end Starling.BT
