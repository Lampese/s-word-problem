import SC.Subterm
import SC.HeadDecision

/-!
Relative normal forms. A fixed term with no head form may be used
as an opaque symbol. In otherwise normal expressions, replacing the
symbol by this term reflects equality, even if it is applied to arguments.
-/
namespace Starling

def Stable (f) := ∀ x y, ¬ Eval f (s ⬝ x ⬝ y)

theorem Stable.red {f g} (h : Stable f) (p : Red f g) : Stable g := by
  intro x y e
  obtain ⟨_,_,u⟩ := p.back_two e
  exact h _ _ u

theorem Stable.split {f z w} (h : Stable f) (p : Red (f ⬝ z) w) :
    ∃ a b, w = a ⬝ b ∧ Red f a ∧ Red z b := by
  suffices ∀ {t w}, Red t w → ∀ f z, t = f ⬝ z → Stable f →
      ∃ a b, w = a ⬝ b ∧ Red f a ∧ Red z b from this p _ _ rfl h
  clear h p
  intro t w r
  induction r with
  | refl => rintro _ _ rfl _; exact ⟨_,_,rfl,.refl _,.refl _⟩
  | cons k _ ih =>
    rintro f z eq h
    cases eq
    cases k with
    | root => exact (h _ _ (.two _ _)).elim
    | left _ u =>
      obtain ⟨_,_,e,x,y⟩ := ih _ _ rfl (h.red (.single u))
      exact ⟨_,_,e,.cons u x,y⟩
    | right _ u =>
      obtain ⟨_,_,e,x,y⟩ := ih _ _ rfl h
      exact ⟨_,_,e,x,.cons u y⟩

theorem Join.stable {a b f g} (p : Join (a ⬝ b) (f ⬝ g)) (h : Stable a) (k : Stable f) :
    Join a f ∧ Join b g := by
  obtain ⟨_,r,t⟩ := p
  obtain ⟨_,_,rfl,q,z⟩ := h.split r
  obtain ⟨_,_,e,u,v⟩ := k.split t
  cases e
  exact ⟨⟨_,q,u⟩,⟨_,z,v⟩⟩

theorem Join.left_s {t} (p : Join s t) : t = s := by
  obtain ⟨_,h,q⟩ := p
  rw [h.from_s] at q
  cases q with
  | refl => rfl
  | cons k l =>
    have e : ∀ {f u}, Red f u → u = s → f = s := by
      intro f u r
      induction r with
      | refl => exact id
      | cons a _ ih => exact fun m => (a.same_leaf.2 (ih m)).elim
    exact (k.same_leaf.2 (e l rfl)).elim

theorem Normal.hasHead {t} (p : Normal t) : HasHead t := by
  rcases head_or_done t with ⟨_,h⟩ | e
  · exact (p _ h.step).elim
  · exact ⟨_,e⟩

theorem HasHead.back {t u} (p : Red t u) (h : HasHead u) : HasHead t := by
  obtain ⟨_,e⟩ := h
  induction p with
  | refl => exact ⟨_,e⟩
  | cons k _ ih =>
    obtain ⟨_,q⟩ := ih e
    obtain ⟨_,r,_⟩ := k.batch.back q
    exact ⟨_,r⟩

/-- Syntactically normal outside occurrences of b, with fixed roots. -/
inductive Sealed (b : Term) : Term → Prop where
  | atom : Sealed b b
  | leaf : Sealed b s
  | app {f z} : Stable f → Sealed b f → Sealed b z → Sealed b (f ⬝ z)

theorem Sealed.or_normal {b t} (p : Sealed b t) : Inside b t ∨ Normal t := by
  induction p with
  | atom => exact .inl .here
  | leaf => exact .inr .s
  | app h _ _ i j =>
    rcases i with e | a
    · exact .inl (.left _ e)
    rcases j with e | c
    · exact .inl (.right _ e)
    right
    intro w k
    cases k with
    | root => exact h _ _ (.two _ _)
    | left _ r => exact a _ r
    | right _ r => exact c _ r

theorem Sealed.atom_eq {b t} (p : Sealed b t) (u : ¬ HasHead b) (j : Join b t) : b = t := by
  rcases p.or_normal with h | h
  · exact no_subterm_join h j
  obtain ⟨_,k,r⟩ := j
  rw [h.eq r] at k
  exact (u (HasHead.back k h.hasHead)).elim

theorem Sealed.eq {b t u} (p : Sealed b t) (q : Sealed b u)
    (n : ¬ HasHead b) (j : Join t u) : t = u := by
  induction p generalizing u with
  | atom => exact q.atom_eq n j
  | leaf => exact j.left_s.symm
  | app h f g i k =>
    cases q with
    | atom => exact ((Sealed.app h f g).atom_eq n j.symm).symm
    | leaf => exact j.symm.left_s
    | app a r s =>
      obtain ⟨x,y⟩ := j.stable h a
      rw [i r x,k s y]

def sealedDecision {a b c t u} (r : Red a t) (v : Red c u)
    (p : Sealed b t) (q : Sealed b u) (n : ¬ HasHead b) : Decidable (Join a c) :=
  if e : t = u then isTrue (by subst u; exact ⟨_,r,v⟩)
  else isFalse fun k => e (p.eq q n (r.join.symm.trans (k.trans v.join)))

end Starling
