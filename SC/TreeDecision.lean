import SC.Presentation

/-! A table-free decision procedure. Search only for a finite
presentation. Finiteness of its tree takes no further search. -/
namespace Starling

def topStep : Term → Term → List Term
  | s ⬝ a ⬝ b, z => [a ⬝ z ⬝ (b ⬝ z)]
  | _, _ => []

def steps : Term → List Term
  | s => []
  | f ⬝ z =>
    topStep f z ++ (steps f).map (· ⬝ z) ++ (steps z).map (f ⬝ ·)

theorem step_mem {a b} (r : Step a b) : b ∈ steps a := by
  induction r with
  | root => simp [steps,topStep]
  | left _ _ ih => rw [steps]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩))
  | right _ _ ih => rw [steps]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem mem_step {a b} (h : b ∈ steps a) : Step a b := by
  induction a generalizing b with
  | s => contradiction
  | app f z i j =>
    simp only [steps,List.mem_append,List.mem_map] at h
    rcases h with ((q | ⟨_,p,rfl⟩) | ⟨_,p,rfl⟩)
    · unfold topStep at q
      split at q
      · obtain rfl := List.mem_singleton.mp q; exact .root _ _ _
      contradiction
    · exact .left _ (i p)
    exact .right _ (j p)

namespace BT

def wave (l : List Term) := (l.flatMap steps).eraseDups

def found (l : List Term) := l.find? (fun v => decide (Form v))

theorem empty_iff {l} : found l = none ↔ ∀ v ∈ l, ¬Form v := by
  simp [found,List.find?_eq_none]

def reaches (t) (l : List Term) := ∀ v ∈ l, Red t v

theorem reaches.wave {t l} (p : reaches t l) : reaches t (BT.wave l) := by
  intro v m
  rw [BT.wave,List.mem_eraseDups,List.mem_flatMap] at m
  obtain ⟨_,h,k⟩ := m
  exact (p _ h).trans (.single (mem_step k))

def Search (a b : List Term) := b ≠ [] ∧ found b = none ∧ a = wave b

theorem accWave {t v} (p : Red t v) (q : Form v) {l} (m : t ∈ l) : Acc Search l := by
  induction p generalizing l with
  | refl => exact .intro _ fun _ h => ((empty_iff.mp h.2.1) _ m q).elim
  | cons h _ ih =>
    refine .intro _ ?_
    rintro a ⟨_,_,rfl⟩
    exact ih q (by rw [wave,List.mem_eraseDups,List.mem_flatMap]; exact ⟨_,m,step_mem h⟩)

theorem searchWF : WellFounded Search := by
  constructor
  intro l
  cases l with
  | nil =>
    exact .intro _ fun _ h => (h.1 rfl).elim
  | cons t l =>
    obtain ⟨_,r,h⟩ := forest t
    exact accWave r h (by simp)

theorem nonempty {l} (n : l ≠ []) (p : found l = none) : wave l ≠ [] := by
  intro h
  obtain ⟨t,m⟩ := List.exists_mem_of_ne_nil _ n
  obtain ⟨_,r,q⟩ := forest t
  cases r with
  | refl => exact empty_iff.mp p _ m q
  | @cons _ b _ e _ =>
    have w : b ∈ wave l := by
      rw [wave,List.mem_eraseDups,List.mem_flatMap]
      exact ⟨_,m,step_mem e⟩
    simp [h] at w

abbrev Presentation (t) := {u // Red t u ∧ Form u}

section
local instance (priority := high) : WellFoundedRelation (List Term) where
  rel := Search
  wf := searchWF

def browse (t) (l : List Term) (r : reaches t l) (n : l ≠ []) : Presentation t :=
  match h : found l with
  | some v => ⟨v,r _ (List.mem_of_find?_eq_some h),
      by have p := List.find?_some h; exact of_decide_eq_true p⟩
  | none => browse t (wave l) r.wave (nonempty n h)
termination_by l
decreasing_by exact ⟨n,h,rfl⟩
end

def presentation (t) : Presentation t :=
  browse t [t] (by intro _ m; obtain rfl := List.mem_singleton.mp m; exact .refl _) (by simp)

def decision (t : Term) : Decidable (FinBT t) :=
  let v := presentation t
  @decidable_of_iff' _ _ (fin_join v.property.1.join) (presented v.val v.property.2)

end BT
end Starling
