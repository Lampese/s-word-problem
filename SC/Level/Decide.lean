import SC.Level.Refine

/-! The unbounded right-spine algorithm is uniform in the label relation. -/
namespace Starling.Level
open Row BT Trail Ray

variable {R : Rel} [Frame R] {a b k f g z w x y : Term} {l r u v : Trail}

omit [Frame R] in
theorem Match.over : ¬Match R [] ((f,z)::l) := by
  rintro ⟨_,i,j⟩
  cases j with
  | cons h _ =>
    obtain ⟨_,_,_,_,d,_⟩ := h.first
    subst_vars
    cases i

theorem Match.clocks (p : Match R ((f,z)::l) ((g,w)::r)) :
    (clock f).infinite = (clock g).infinite := by
  obtain ⟨_,_,_,h,k,i⟩ := p.base
  rw [h.clock,k.clock,clock_same (Frame.same i)]

theorem Match.seen (p : Match R ((f,z)::l) ((g,w)::r)) (k : Stable f) : Sees g f := by
  obtain ⟨_,_,_,a,b,i⟩ := p.base
  cases a with
  | refl => exact ⟨_,b,(Frame.same i).symm⟩
  | cons e _ => exact (k _ _ e).elim

omit [Frame R] in
theorem Match.swap : Match R l r ↔ Match R r l := ⟨Match.sym,Match.sym⟩

theorem Match.shift (e : Eval f (s ⬝ x ⬝ y)) :
    Match R ((f,z)::l) r ↔ Match R ((y,z)::(x ⬝ z,y ⬝ z)::l) r := by
  have t := (Match.step (R := R) e z).append (Match.refl l)
  exact ⟨fun p => t.sym.trans p,fun p => t.trans p⟩

def Basis (R : Rel) (l r : Trail) :=
  ∃ z w a b, R z w ∧ Covers l z a ∧ Covers r w b

theorem Basis.flip (p : Basis R l r) : Basis R r l := by
  obtain ⟨_,_,_,_,i,h,k⟩ := p
  exact ⟨_,_,_,_,Frame.sym i,k,h⟩

omit [Frame R] in
theorem Basis.shift (p : Basis R ((f,z)::l) r) (e : Eval f (s ⬝ x ⬝ y)) :
    Basis R ((y,z)::(x ⬝ z,y ⬝ z)::l) r := by
  obtain ⟨_,_,_,_,i,h,k⟩ := p
  cases h with
  | step j q =>
    exact ⟨_,_,_,_,i,.step j (.step (.refl _) (q.replace (Jump.root e).red.join.symm)),k⟩

theorem Basis.base (p : Basis R ((f,z)::l) ((g,w)::r)) : R z w := by
  obtain ⟨_,_,_,_,i,h,k⟩ := p
  cases h with
  | step j =>
    cases k with
    | step d => exact Frame.trans (Frame.incl j.symm) (Frame.trans i (Frame.incl d))

theorem Basis.tail (p : Basis R ((f,z)::l) ((g,w)::r)) (t : R f g) : Basis R l r := by
  have a := p.base
  obtain ⟨_,_,_,_,_,h,k⟩ := p
  cases h with
  | step _ i => cases k with
    | step _ j => exact ⟨_,_,_,_,Frame.app t a,i,j⟩

def All (R : Rel) (p : Tests) := ∀ j ∈ p, R j.1 j.2

def Passes (R : Rel) {l r} : Verdict l r → Prop
  | .no _ => False
  | .yes q _ => All R q

omit [Frame R] in
theorem passes_back (k : ∀ {a b x}, Linked l r a b x → Linked u v a b x) (q : Verdict u v) :
    Passes R (Verdict.back k q) ↔ Passes R q := by
  cases q <;> rfl

omit [Frame R] in
theorem passes_push (h : Same f g) (q : Verdict l r) :
    Passes R (Verdict.push (z := z) (w := w) h q) ↔ R f g ∧ Passes R q := by
  cases q <;> simp [Verdict.push,Passes,All]

theorem solve_spec (l r) (p : Basis R l r) : Passes R (solve l r) ↔ Match R l r := by
  suffices ∀ t : Pair, Basis R t.1 t.2 → (Passes R (solve t.1 t.2) ↔ Match R t.1 t.2)
    from this (l,r) p
  intro t
  induction t using run_wf.induction with
  | h t ih =>
    obtain ⟨l,r⟩ := t
    intro b
    change Basis R l r at b
    change Passes R (solve l r) ↔ Match R l r
    rw [solve.eq_def]
    match l,r with
    | [],[] => exact ⟨fun _ => .refl _,fun _ => by simp [Passes,All]⟩
    | [],(_ ,_)::_ => exact ⟨False.elim,Match.over⟩
    | (_ ,_)::_,[] => exact ⟨False.elim,fun k => Match.over k.sym⟩
    | (f,z)::xs,(g,w)::ys =>
      dsimp only
      split
      · rename_i h
        split
        · rename_i t _
          split
          · rename_i k _
            rw [passes_push]
            constructor
            · rintro ⟨i,j⟩
              have v := (ih _ (Run.take t k) (b.tail i)).mp j
              exact (Match.edge i b.base).append v
            intro m
            have d := m.take t
            exact ⟨d.1,(ih _ (Run.take t k) (b.tail d.1)).mpr d.2.2⟩
          · rename_i k _
            exact ⟨False.elim,fun _ => k (Frame.same b.base)⟩
        · rename_i n _
          split
          · rename_i k
            have a : Prior f g := ⟨h,k,n⟩
            split
            · rename_i i _
              exact ⟨False.elim,fun m => a.notSeen (m.seen i)⟩
            · rename_i e _
              rw [passes_back,Match.shift e]
              exact ih _ (Run.left a e) (b.shift e)
          · rename_i k
            have a : Prior g f := ⟨h.symm,by omega,fun t => n t.symm⟩
            split
            · rename_i i _
              exact ⟨False.elim,fun m => a.notSeen (m.sym.seen i)⟩
            · rename_i e _
              rw [passes_back,Match.swap,Match.shift e,Match.swap]
              exact ih _ (Run.right a e) (b.flip.shift e).flip
              exact fun d => (d.flip.shift a e).flip
      · rename_i h
        exact ⟨False.elim,fun m => h m.clocks⟩

def Check (R : Rel) {a b} : Answer a b → Prop
  | .different _ => False
  | .tests l _ _ _ => All R l

theorem next_iff (a b) : Next R a b ↔ Check R (Row.compare a b) := by
  have k := solve_spec (spine a) (spine b) (R := R)
    ⟨_,_,_,_,Frame.refl _,covered _,covered _⟩
  unfold Next
  rw [← k,Row.compare]
  cases solve (spine a) (spine b) <;> rfl

def checkAll {R : Rel} (d : ∀ a b, Decidable (R a b)) : ∀ p, Decidable (All R p)
  | [] => isTrue (by simp [All])
  | (x,y)::p =>
    match d x y with
    | isFalse h => isFalse (fun u => h (u _ List.mem_cons_self))
    | isTrue h =>
      match checkAll d p with
      | isTrue k => isTrue (by
          intro j m
          rcases List.mem_cons.mp m with rfl|e
          · exact h
          exact k _ e)
      | isFalse k => isFalse (fun u => k fun j m => u _ (List.mem_cons_of_mem _ m))

def inspect {R : Rel} (d : ∀ a b, Decidable (R a b)) {a b} :
    (q : Answer a b) → Decidable (Check R q)
  | .different _ => isFalse id
  | .tests l _ _ _ => checkAll d l

def decideLevel : ∀ n a b, Decidable (At n a b)
  | 0,a,b => decideSame a b
  | n+1,a,b => @decidable_of_iff' _ _ (@next_iff (At n) _ a b) (inspect (decideLevel n) _)

end Starling.Level
