import SC.Controlled

namespace Starling.Controlled

/-- Only trigger values strictly below the current input can be queried. -/
def Agree (d e : List Term) (t : Term) := ∀ w, Sub w t → (w ∈ d ↔ w ∈ e)

theorem Agree.below' {a b d e} (h : Agree d e b) (p : Sub a b) : Agree d e a :=
  fun _ m => h _ (m.trans p)

theorem Agree.change {a b d e} (h : Agree d e b) (p : Join a b) : Agree d e a :=
  fun _ m => h _ (m.change (.refl _) p)

theorem Merge.swap {f z t d e} (p : Merge d f z t) (h : Agree d e (f ⬝ z)) : Merge e f z t := by
  induction p with
  | keep k =>
    exact .keep (fun ⟨m,r⟩ => k ⟨(h _ (.right _ _)).mpr m,r⟩)
  | @split x y z u v t m p q _ i j k =>
    have r := (Red.single (Step.root x y z)).join
    have a := h.change r.symm
    exact .split ((h _ (.right _ _)).mp m) (i (a.below' (.left _ _)))
      (j (a.below' (.right _ _))) (k (a.change (p.red.app q.red).join.symm))

theorem norm_agree {d e t} (h : Agree d e t) : norm d t = norm e t := by
  induction t with
  | s => rfl
  | app f z i j =>
    rw [norm,norm,← i (h.below' (.left _ _)),← j (h.below' (.right _ _))]
    have k := h.change ((norm_red d f).app (norm_red d z)).join.symm
    exact ((product_ok _ _ _).swap k).unique (product_ok _ _ _)

def approx (c : List Term) : Nat → Term → Term
  | 0 => id
  | n+1 => norm (table c n)

theorem approx_red (c n t) : Red t (approx c n t) := by
  cases n with
  | zero => exact .refl _
  | succ => exact norm_red _ _

theorem mem_table {w c n} : w ∈ table c n ↔ ∃ x ∈ c, approx c n x = w := by
  cases n <;> simp [table, approx]

theorem stabilize (c : List Term) (n) (t) (bound : Sub.rank c t ≤ n) :
    norm (table c n) t = norm (table c (n+1)) t := by
  induction n generalizing t with
  | _ =>
    apply norm_agree
    intro w h
    rw [mem_table,mem_table]
    refine exists_congr fun a => and_congr_right fun m => ?_
    have l : Join a w → Sub.rank c a < Sub.rank c t :=
      fun j => (h.change j.symm (.refl _)).rank_lt m
    constructor
    · intro e
      have k := l (by rw [← e]; exact (approx_red _ _ _).join)
      first
      | omega
      | rename_i ih; exact (ih a (by omega)).symm.trans e
    · intro e
      have k := l (by rw [← e]; exact (approx_red _ _ _).join)
      first
      | omega
      | rename_i ih; exact (ih a (by omega)).trans e

def triggers (c : List Term) := table c (c.length+1)

theorem supported (c) : ∀ t ∈ c, norm (triggers c) t ∈ triggers c := by
  intro t m
  exact mem_table.mpr ⟨_,m,stabilize c c.length t (Sub.rank_bound _ _)⟩

theorem normal_iff (c : List Term) (a b) :
    E c a b ↔ norm (triggers c) a = norm (triggers c) b := by
  refine ⟨fun h => h.preserves (supported c),?_⟩
  intro e
  have k : Covered c (triggers c) := covered _ _
  have j := norm_admissible k a
  rw [e] at j
  exact j.trans (norm_admissible k b).symm

def decision (c : List Term) (a b) : Decidable (E c a b) :=
  decidable_of_iff' _ (normal_iff c a b)

theorem Step.finite {a b} (r : Starling.Step a b) : ∃ c, E c a b := by
  induction r with
  | root _ _ z => exact ⟨[z],.root _ _ (by simp)⟩
  | left _ _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,p.app (.refl _)⟩
  | right _ _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,(E.refl _).app p⟩

theorem Red.finite {a b} (r : Starling.Red a b) : ∃ c, E c a b := by
  induction r with
  | refl => exact ⟨[],.refl _⟩
  | cons h _ ih =>
    obtain ⟨c,p⟩ := Step.finite h
    obtain ⟨d,q⟩ := ih
    exact ⟨c ++ d,(p.mono fun _ k => List.mem_append_left _ k).trans
      (q.mono fun _ l => List.mem_append_right _ l)⟩

theorem join_iff {a b} : Join a b ↔ ∃ c, E c a b := by
  constructor
  · rintro ⟨_,r,s⟩
    obtain ⟨c,p⟩ := Red.finite r
    obtain ⟨d,q⟩ := Red.finite s
    exact ⟨c ++ d,(p.mono fun _ k => List.mem_append_left _ k).trans
      (q.mono fun _ l => List.mem_append_right _ l).symm⟩
  · rintro ⟨_,p⟩; exact p.join

end Starling.Controlled
