import SC.Order

/-!
For any finite list of conversion classes, turn on the S rule exactly
when the third argument belongs to the list. This needs no decision
procedure for conversion. The construction is used only as a theorem.

Each application is evaluated bottom up. At a split the two small calls
keep the input z and shrink the coefficient. The final call has a larger
right suffix and a strictly smaller remaining rank.
-/

namespace Starling
namespace Finite

def Enabled (c : List Term) (z : Term) := ∃ x ∈ c, Join z x

open Classical in
noncomputable def rank (c : List Term) (z : Term) : Nat :=
  match c with
  | [] => 0
  | a :: cs => (if Below z a then 1 else 0) + rank cs z

theorem rank_le {u v} (h : Below u v) (c) : rank c v ≤ rank c u := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons a c ih =>
    rw [rank,rank]
    split <;> split
    · omega
    · rename_i k l; exact (l (h.trans k)).elim
    · omega
    · omega

theorem rank_lt {u v c} (h : Below u v) (n : ¬ Join u v) (e : Enabled c u) :
    rank c v < rank c u := by
  induction c with
  | nil => simp [Enabled] at e
  | cons a c ih =>
    obtain ⟨x,m,j⟩ := e
    rw [rank,rank]
    rcases List.mem_cons.mp m with rfl | m
    · have l : ¬ Below v x := fun k => n (h.antisymm (k.trans j.symm.below))
      rw [ite_eq_right l,ite_eq_left j.below]
      have := rank_le h c
      omega
    · specialize ih ⟨_,m,j⟩
      by_cases k : Below v a
      · rw [ite_eq_left k,ite_eq_left (h.trans k)]; omega
      · rw [ite_eq_right k]; omega

theorem larger {z v} (y) (r : Red (y ⬝ z) v) : Below z v ∧ ¬ Join z v := by
  have b : Suffix z (y ⬝ z) := .up _ .here
  exact ⟨b.toBelow.trans r.join.below,fun j =>
    no_proper_join ⟨y,.here⟩ (j.trans r.join.symm)⟩

def Active (c : List Term) (f z) := Enabled c z ∧ ∃ x y, f = s ⬝ x ⬝ y

inductive Fuse (c : List Term) : Term → Term → Term → Prop where
  | keep {a b} : ¬ Active c a b → Fuse c a b (a ⬝ b)
  | split {x y z p q r} : Enabled c z → Fuse c x z p → Fuse c y z q → Fuse c p q r →
      Fuse c (s ⬝ x ⬝ y) z r

theorem Fuse.red {c f z t} (p : Fuse c f z t) : Red (f ⬝ z) t := by
  induction p with
  | keep => exact .refl _
  | split _ _ _ _ h k l => exact .cons (.root _ _ _) ((h.app k).trans l)

theorem Fuse.unique {c f z t u} (p : Fuse c f z t) (q : Fuse c f z u) : t = u := by
  induction p generalizing u with
  | keep h =>
    cases q with
    | keep => rfl
    | split e => exact (h ⟨e,_,_,rfl⟩).elim
  | split e _ _ _ ih ik il =>
    cases q with
    | keep h => exact (h ⟨e,_,_,rfl⟩).elim
    | split _ a b r => cases ih a; cases ik b; exact il r

theorem fuse_exists (c f z) : ∃ t, Fuse c f z t := by
  by_cases h : Active c f z
  · obtain ⟨e,x,y,rfl⟩ := h
    obtain ⟨p,hp⟩ := fuse_exists c x z
    obtain ⟨q,hq⟩ := fuse_exists c y z
    have d := larger _ hq.red
    have lt := rank_lt d.1 d.2 e
    obtain ⟨r,hr⟩ := fuse_exists c p q
    exact ⟨_,.split e hp hq hr⟩
  · exact ⟨_,.keep h⟩
termination_by (rank c z,size f)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ lt
    | apply Prod.Lex.right; subst_vars; simp only [size]; omega

noncomputable def fuse (c f z) := (fuse_exists c f z).choose

theorem Fuse.eq {c f z t} (p : Fuse c f z t) : fuse c f z = t :=
  (fuse_exists c f z).choose_spec.unique p

theorem fuse_red (c f z) : Red (f ⬝ z) (fuse c f z) := (fuse_exists c f z).choose_spec.red

noncomputable def form (c : List Term) : Term → Term
  | s => s
  | f ⬝ z => fuse c (form c f) (form c z)

theorem form_red (c t) : Red t (form c t) := by
  induction t with
  | s => exact .refl _
  | app _ _ ih ik => exact (ih.app ik).trans (fuse_red _ _ _)

theorem form_split {c z} (e : Enabled c z) (x y) :
    form c (s ⬝ x ⬝ y ⬝ z) = form c (x ⬝ z ⬝ (y ⬝ z)) := by
  obtain ⟨a,m,j⟩ := e
  have h : Enabled c (form c z) := ⟨a,m,(form_red _ _).join.symm.trans j⟩
  have q : ∀ u, fuse c s u = s ⬝ u :=
    fun u => Fuse.eq (.keep (by rintro ⟨_,_,_,k⟩; cases k))
  have r : ∀ u v, fuse c (s ⬝ u) v = s ⬝ u ⬝ v :=
    fun u v => Fuse.eq (.keep (by rintro ⟨_,_,_,k⟩; cases k))
  simp only [form,q,r]
  exact Fuse.eq (.split h (fuse_exists _ _ _).choose_spec (fuse_exists _ _ _).choose_spec
    (fuse_exists _ _ _).choose_spec)

def Captures (w : List Term) (a b) :=
  ∀ c, (∀ t ∈ w, t ∈ c) → form c a = form c b

theorem captured_step {a b} (r : Step a b) : ∃ w, Captures w a b := by
  induction r with
  | root x y z =>
    exact ⟨[z],fun _ h => form_split ⟨z,h _ (by simp),.refl _⟩ _ _⟩
  | left _ _ ih =>
    obtain ⟨w,k⟩ := ih
    exact ⟨w,fun c h => by rw [form,form,k c h]⟩
  | right _ _ ih =>
    obtain ⟨w,k⟩ := ih
    exact ⟨w,fun c h => by rw [form,form,k c h]⟩

theorem captured_red {a b} (r : Red a b) : ∃ w, Captures w a b := by
  induction r with
  | refl => exact ⟨[],fun _ _ => rfl⟩
  | cons r _ ih =>
    obtain ⟨w,k⟩ := captured_step r
    obtain ⟨v,l⟩ := ih
    refine ⟨w ++ v,fun c h => ?_⟩
    exact (k c fun x m => h x (List.mem_append_left _ m)).trans
      (l c fun x m => h x (List.mem_append_right _ m))

theorem captured {a b} (j : Join a b) : ∃ w, Captures w a b := by
  obtain ⟨_,r,s⟩ := j
  obtain ⟨w,k⟩ := captured_red r
  obtain ⟨v,l⟩ := captured_red s
  refine ⟨w ++ v,fun c h => ?_⟩
  exact (k c fun x m => h x (List.mem_append_left _ m)).trans
    (l c fun x m => h x (List.mem_append_right _ m)).symm

theorem characterisation {a b} : Join a b ↔ ∃ c, form c a = form c b := by
  constructor
  · intro j
    obtain ⟨w,h⟩ := captured j
    exact ⟨w,h w fun _ m => m⟩
  · rintro ⟨c,h⟩
    have p := form_red c a
    rw [h] at p
    exact ⟨_,p,form_red c b⟩

theorem add_size (c f z) : size (form c f) + size (form c z) ≤ size (form c (f ⬝ z)) :=
  (fuse_red c (form c f) (form c z)).size_le

end Finite

/-- Literal subterms. -/
inductive Inside (a : Term) : Term → Prop where
  | here : Inside a a
  | left {f} (z) : Inside a f → Inside a (f ⬝ z)
  | right {z} (f) : Inside a z → Inside a (f ⬝ z)

theorem Inside.form_le {a b} (h : Inside a b) (c) :
    size (Finite.form c a) ≤ size (Finite.form c b) := by
  induction h with
  | here => exact Nat.le_refl _
  | left z _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _)
      (Finite.add_size _ _ _))
  | right f _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_left _ _)
      (Finite.add_size _ _ _))

/-- No closed S term is convertible to a proper subterm, with arbitrary
turns between the left and right branches. -/
theorem no_subterm_join {a b} (h : Inside a b) (j : Join a b) : a = b := by
  obtain ⟨c,eq⟩ := Finite.characterisation.mp j
  cases h with
  | here => rfl
  | @left f z k =>
    have i := k.form_le c
    have q := Finite.add_size c f z
    have r := size_pos (Finite.form c z)
    rw [eq] at i
    omega
  | @right z f k =>
    have i := k.form_le c
    have q := Finite.add_size c f z
    have r := size_pos (Finite.form c f)
    rw [eq] at i
    omega

end Starling
