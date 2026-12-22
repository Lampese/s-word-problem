import SC.Confluence
import SC.Tower

/-! Common reducts and invariance of the two arguments of a head form. -/
namespace Starling

def Join (a b) := ∃ c, Red a c ∧ Red b c

theorem Red.join {a b} (r : Red a b) : Join a b := ⟨_,r,.refl _⟩

namespace Join
theorem refl (a) : Join a a := (Red.refl _).join
theorem symm {a b} (p : Join a b) : Join b a := by
  obtain ⟨c,h,k⟩ := p
  exact ⟨_,k,h⟩
theorem trans {a b c} (p : Join a b) (q : Join b c) : Join a c := by
  obtain ⟨_,h,k⟩ := p
  obtain ⟨_,l,m⟩ := q
  obtain ⟨_,r,s'⟩ := confluent k l
  exact ⟨_,h.trans r,m.trans s'⟩
theorem app {a b c d} (p : Join a b) (q : Join c d) : Join (a ⬝ c) (b ⬝ d) := by
  obtain ⟨_,h,k⟩ := p
  obtain ⟨_,l,m⟩ := q
  exact ⟨_,h.app l,k.app m⟩
theorem normal {a b} (p : Join a b) (ha : Normal a) (hb : Normal b) : a = b := by
  obtain ⟨_,h,k⟩ := p
  exact (ha.eq h).symm.trans (hb.eq k)
end Join

theorem Red.from_s {t} (p : Red s t) : t = s := by
  cases p with
  | refl => rfl
  | cons k => cases k

theorem redOne {f t} (p : Red f t) : ∀ a, f = s ⬝ a → ∃ b, t = s ⬝ b ∧ Red a b := by
  induction p with
  | refl => intros; subst_vars; exact ⟨_,rfl,.refl _⟩
  | cons r _ ih =>
    rintro a eq
    cases eq
    cases r with
    | left _ k => cases k
    | right _ k =>
      obtain ⟨_,e,q⟩ := ih _ rfl
      exact ⟨_,e,.cons k q⟩

theorem redTwo {f t} (p : Red f t) :
    ∀ x y, f = s ⬝ x ⬝ y → ∃ u v, t = s ⬝ u ⬝ v ∧ Red x u ∧ Red y v := by
  induction p with
  | refl => rintro _ _ rfl; exact ⟨_,_,rfl,.refl _,.refl _⟩
  | cons r _ ih =>
    rintro x y eq
    cases eq
    cases r with
    | left _ k =>
      cases k with
      | left _ j => cases j
      | right _ j =>
        obtain ⟨_,_,e,q,a⟩ := ih _ _ rfl
        exact ⟨_,_,e,.cons j q,a⟩
    | right _ k =>
      obtain ⟨_,_,e,q,a⟩ := ih _ _ rfl
      exact ⟨_,_,e,q,.cons k a⟩

theorem Join.children {a b x y u v} (p : Join a b) (e : Eval a (s ⬝ x ⬝ y))
    (h : Eval b (s ⬝ u ⬝ v)) : Join x u ∧ Join y v := by
  obtain ⟨_,k,l⟩ := e.red.join.symm.trans (p.trans h.red.join)
  obtain ⟨_,_,rfl,m,n⟩ := redTwo k _ _ rfl
  obtain ⟨_,_,j,q,r⟩ := redTwo l _ _ rfl
  cases j
  exact ⟨⟨_,m,q⟩,⟨_,n,r⟩⟩

/-- A parallel step without nested contractions. It is enough for the
backward head lemma, since a contracted argument may be copied. -/
inductive Batch : Term → Term → Prop where
  | s : Batch s s
  | app {a b c d} : Batch a c → Batch b d → Batch (a ⬝ b) (c ⬝ d)
  | split (a b c) : Batch (Term.s ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))

theorem Batch.refl (t) : Batch t t := by
  induction t with
  | s => exact .s
  | app _ _ ih ik => exact .app ih ik

theorem Step.batch {a b} (p : Step a b) : Batch a b := by
  induction p with
  | root => exact .split _ _ _
  | left _ _ ih => exact .app ih (.refl _)
  | right _ _ ih => exact .app (.refl _) ih

theorem Batch.back {a b c} (p : Batch a b) (e : Eval b c) :
    ∃ d, Eval a d ∧ Batch d c := by
  induction e generalizing a with
  | zero => cases p; exact ⟨_,.zero,.s⟩
  | one =>
    cases p with
    | app k r => cases k; exact ⟨_,.one _,.app .s r⟩
  | two =>
    cases p with
    | app k r =>
      cases k with
      | app j h => cases j; exact ⟨_,.two _ _,.app (.app .s h) r⟩
    | split => exact ⟨_,.push (.two _ _) (.two _ _), .refl _⟩
  | push k r ih ir =>
    cases p with
    | split => exact ⟨_,.push (.two _ _) (.push k r),.refl _⟩
    | app f z =>
      obtain ⟨_,g,h⟩ := ih f
      rcases g.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
      · cases h
      · cases h with
        | app l => cases l
      cases h with
      | app l j =>
        cases l with
        | app _ i =>
          obtain ⟨_,e,t⟩ := ir (.app (.app i z) (.app j z))
          exact ⟨_,.push g e,t⟩

theorem Step.back_two {a b x y} (p : Step a b) (e : Eval b (s ⬝ x ⬝ y)) :
    ∃ u v, Eval a (s ⬝ u ⬝ v) := by
  obtain ⟨_,g,h⟩ := p.batch.back e
  rcases g.form with rfl | ⟨_,rfl⟩ | ⟨_,_,rfl⟩
  · cases h
  · cases h with
    | app l => cases l
  · exact ⟨_,_,g⟩

theorem Red.back_two {a b x y} (p : Red a b) (e : Eval b (s ⬝ x ⬝ y)) :
    ∃ u v, Eval a (s ⬝ u ⬝ v) := by
  induction p with
  | refl => exact ⟨_,_,e⟩
  | cons k _ ih =>
    obtain ⟨_,_,d⟩ := ih e
    exact k.back_two d

theorem Join.head {a b x y} (p : Join a b) (e : Eval a (s ⬝ x ⬝ y)) :
    ∃ u v, Eval b (s ⬝ u ⬝ v) ∧ Join x u ∧ Join y v := by
  obtain ⟨_,r,k⟩ := e.red.join.symm.trans p
  obtain ⟨_,_,rfl,_⟩ := redTwo r _ _ rfl
  obtain ⟨_,_,h⟩ := k.back_two (.two _ _)
  exact ⟨_,_,h,p.children e h⟩

end Starling
