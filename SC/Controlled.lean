import SC.Subterm

/-!
For a finite list c of closed terms, E c is the least congruence with
S x y z = x z (y z) for all x,y and for each literal z in c. The words
x and y are unrestricted. This is a decidable theory, uniformly in c.
-/
namespace Starling.Controlled

inductive E (c : List Term) : Term → Term → Prop where
  | refl (a) : E c a a
  | symm {a b} : E c a b → E c b a
  | trans {a b d} : E c a b → E c b d → E c a d
  | app {a b f g} : E c a b → E c f g → E c (a ⬝ f) (b ⬝ g)
  | root (x y) {z} : z ∈ c → E c (s ⬝ x ⬝ y ⬝ z) (x ⬝ z ⬝ (y ⬝ z))

theorem E.join {c a b} (r : E c a b) : Join a b := by
  induction r with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | app _ _ i j => exact i.app j
  | root => exact (Red.single (.root _ _ _)).join

theorem E.mono {a b c d} (r : E c a b) (h : ∀ t ∈ c, t ∈ d) : E d a b := by
  induction r with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | app _ _ i j => exact i.app j
  | root _ _ m => exact .root _ _ (h _ m)

theorem E.root_eq {c z u} (j : E c u z) (m : u ∈ c) (x y) :
    E c (s ⬝ x ⬝ y ⬝ z) (x ⬝ z ⬝ (y ⬝ z)) :=
  ((E.refl _).app j.symm).trans ((E.root x y m).trans
    (((E.refl _).app j).app ((E.refl _).app j)))

def cap (d : List Term) := (d.map size).sum + 1

theorem cap_gt {d t} (m : t ∈ d) : size t < cap d := by
  induction d with
  | nil => simp at m
  | cons a d ih =>
    rcases List.mem_cons.mp m with rfl | m
    · simp [cap]; omega
    · specialize ih m; simp [cap] at *; omega

def Hit (d : List Term) (f z) := z ∈ d ∧ ∃ x y, f = s ⬝ x ⬝ y

inductive Merge (d : List Term) : Term → Term → Term → Prop where
  | keep {a b} : ¬ Hit d a b → Merge d a b (a ⬝ b)
  | split {x y z p q r} : z ∈ d → Merge d x z p → Merge d y z q → Merge d p q r →
      Merge d (s ⬝ x ⬝ y) z r

theorem Merge.red {d f z u} (h : Merge d f z u) : Red (f ⬝ z) u := by
  induction h with
  | keep => exact .refl _
  | split _ _ _ _ i j k => exact .cons (.root _ _ _) ((i.app j).trans k)

theorem Merge.unique {d f z t u} (p : Merge d f z t) (q : Merge d f z u) : t = u := by
  induction p generalizing u with
  | keep h =>
    cases q with
    | keep => rfl
    | split e => exact (h ⟨e,_,_,rfl⟩).elim
  | split e _ _ _ ih ik il =>
    cases q with
    | keep h => exact (h ⟨e,_,_,rfl⟩).elim
    | split _ a b r => cases ih a; cases ik b; exact il r

def merge (d : List Term) (f z) : {v // Merge d f z v} :=
  match f with
  | s ⬝ x ⬝ y =>
    if h : z ∈ d then
      let p := merge d x z
      let q := merge d y z
      let r := merge d p.val q.val
      ⟨_,.split h p.property q.property r.property⟩
    else ⟨_,.keep (fun k => h k.1)⟩
  | s => ⟨_,.keep (by rintro ⟨_,_,_,k⟩; cases k)⟩
  | s ⬝ _ => ⟨_,.keep (by rintro ⟨_,_,_,k⟩; cases k)⟩
  | _ ⬝ _ ⬝ _ ⬝ _ => ⟨_,.keep (by rintro ⟨_,_,_,k⟩; cases k)⟩
termination_by (cap d - size z, size f)
decreasing_by
  all_goals first
    | apply Prod.Lex.right; simp only [size]; omega
    | apply Prod.Lex.left
      have l := cap_gt h
      have k := q.property.red.size_le
      rw [size] at k
      have := size_pos y
      show cap d - size q.val < cap d - size z; omega

def product (d : List Term) (x y : Term) : Term := (merge d x y).val

theorem product_ok (d x y) : Merge d x y (product d x y) := (merge _ _ _).property

def norm (d : List Term) : Term → Term
  | s => s
  | a ⬝ b => product d (norm d a) (norm d b)

theorem norm_red (d t) : Red t (norm d t) := by
  induction t with
  | s => exact .refl _
  | app _ _ p q => exact (p.app q).trans (product_ok _ _ _).red

theorem norm_root {d z} (m : norm d z ∈ d) (x y) :
    norm d (s ⬝ x ⬝ y ⬝ z) = norm d (x ⬝ z ⬝ (y ⬝ z)) := by
  have q : ∀ u, product d s u = s ⬝ u :=
    fun u => (product_ok _ _ _).unique (.keep (by rintro ⟨_,_,_,k⟩; cases k))
  have r : ∀ u v, product d (s ⬝ u) v = s ⬝ u ⬝ v :=
    fun u v => (product_ok _ _ _).unique (.keep (by rintro ⟨_,_,_,k⟩; cases k))
  simp only [norm,q,r]
  exact (product_ok _ _ _).unique
    (.split m (product_ok _ _ _) (product_ok _ _ _) (product_ok _ _ _))

theorem E.preserves {c d a b} (p : E c a b) (k : ∀ z ∈ c, norm d z ∈ d) :
    norm d a = norm d b := by
  induction p with
  | refl => rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | app _ _ i j => simp only [norm,i,j]
  | root _ _ h => exact norm_root (k _ h) _ _

def Covered (c d : List Term) := ∀ v ∈ d, ∃ u ∈ c, E c u v

theorem Merge.admissible {c d f z u} (h : Merge d f z u) (k : Covered c d) :
    E c (f ⬝ z) u := by
  induction h with
  | keep => exact .refl _
  | split m _ _ _ i j l =>
    obtain ⟨_,p,q⟩ := k _ m
    exact (q.root_eq p _ _).trans ((i.app j).trans l)

theorem norm_admissible {c d} (k : Covered c d) (x) : E c x (norm d x) := by
  induction x with
  | s => exact .refl _
  | app _ _ i j => exact (i.app j).trans ((product_ok _ _ _).admissible k)

/-- The first list is the literal source list. Each new list is obtained
by normalizing the source list with the preceding list as triggers. -/
def table (c : List Term) : Nat → List Term
  | 0 => c
  | n+1 => c.map (norm (table c n))

theorem covered (c n) : Covered c (table c n) := by
  induction n with
  | zero => exact fun x m => ⟨x,m,.refl _⟩
  | succ n ih =>
    intro x h
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
    exact ⟨_,m,norm_admissible ih _⟩

end Starling.Controlled
