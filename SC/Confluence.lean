import SC.Term

/-! Parallel reduction, confluence, and the size bound for reachability. -/
namespace Starling

inductive Par : Term → Term → Prop where
  | s : Par s s
  | app {a b c d} : Par a c → Par b d → Par (a ⬝ b) (c ⬝ d)
  | split {a b c x y z} :
      Par a x → Par b y → Par c z → Par (Term.s ⬝ a ⬝ b ⬝ c) (x ⬝ z ⬝ (y ⬝ z))

theorem Par.refl (t : Term) : Par t t := by
  induction t with
  | s => exact .s
  | app _ _ f z => exact .app f z

theorem Step.par {a b} (p : Step a b) : Par a b := by
  induction p with
  | root => exact .split (.refl _) (.refl _) (.refl _)
  | left _ _ ih => exact .app ih (.refl _)
  | right _ _ ih => exact .app (.refl _) ih

theorem Par.red {a b} (p : Par a b) : Red a b := by
  induction p with
  | s => exact .refl _
  | app _ _ h k => exact h.app k
  | split _ _ _ a b c =>
    exact ((((Red.refl Term.s).app a).app b).app c).trans (.single (.root _ _ _))

def full : Term → Term
  | s => s
  | s ⬝ x ⬝ y ⬝ z => full x ⬝ full z ⬝ (full y ⬝ full z)
  | f ⬝ z => full f ⬝ full z

theorem Par.full {a b} (p : Par a b) : Par b (Starling.full a) := by
  induction p with
  | s => exact .s
  | split _ _ _ x y z => rw [Starling.full]; exact .app (.app x z) (.app y z)
  | @app a b c d f g x y =>
    cases a with
    | s => exact .app x y
    | app a j =>
      cases a with
      | s => exact .app x y
      | app a i =>
        cases a with
        | app => exact .app x y
        | s =>
          cases f; rename_i l _; cases l; rename_i l' _; cases l'
          change Par _ (Term.s ⬝ Starling.full i ⬝ Starling.full j) at x
          cases x with
          | app r q =>
            cases r with
            | app l h =>
              cases l
              exact .split h q y

theorem strip {a b c} (p : Red a b) (q : Par a c) :
    ∃ d, Par b d ∧ Red c d := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl _⟩
  | cons h _ ih =>
    obtain ⟨d,r,g⟩ := ih h.par.full
    exact ⟨d,r,q.full.red.trans g⟩

theorem confluent {a b c} (p : Red a b) (q : Red a c) :
    ∃ d, Red b d ∧ Red c d := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl _⟩
  | cons h _ ih =>
    obtain ⟨d,r,g⟩ := strip q h.par
    obtain ⟨t,u,v⟩ := ih g
    exact ⟨t,u,r.red.trans v⟩

def Normal (a : Term) : Prop := ∀ b, ¬Step a b

theorem Normal.eq {a b} (h : Normal a) (p : Red a b) : b = a := by
  cases p with
  | refl => rfl
  | cons r => exact (h _ r).elim

theorem Normal.right {f z} (h : Normal (f ⬝ z)) : Normal z :=
  fun _ r => h _ (.right f r)

theorem Normal.left {f z} (h : Normal (f ⬝ z)) : Normal f :=
  fun _ r => h _ (.left z r)

theorem Step.size_le {a b} (p : Step a b) : size a ≤ size b := by
  induction p with
  | root x y z =>
    have := size_pos z
    simp only [size]
    omega
  | left _ _ ih | right _ _ ih => simp only [size]; omega

theorem Red.size_le {a b} (p : Red a b) : size a ≤ size b := by
  induction p with
  | refl => exact Nat.le_refl _
  | cons h _ ih => exact Nat.le_trans h.size_le ih

end Starling
