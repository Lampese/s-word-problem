import SC.Spine

/-! The proper right-suffix order on conversion classes. -/
namespace Starling

def Proper (a b) := ∃ f, Suffix (f ⬝ a) b
def Below (a b) := ∃ x y, Red a x ∧ Red b y ∧ Suffix x y

theorem Proper.suffix {a b} (p : Proper a b) : Suffix a b := by
  obtain ⟨f,h⟩ := p
  exact (Suffix.up f .here).trans h

theorem Suffix.cases' {a b} (p : Suffix a b) : a = b ∨ Proper a b := by
  induction p with
  | here => exact .inl rfl
  | up a _ ih =>
    rcases ih with rfl | ⟨_,k⟩
    · exact .inr ⟨a,.here⟩
    · exact .inr ⟨_,.up _ k⟩

theorem Suffix.compare {a b t} (p : Suffix a t) (q : Suffix b t) :
    Suffix a b ∨ Suffix b a := by
  induction p with
  | here => exact .inr q
  | up a k ih =>
    cases q with
    | here => exact .inl (.up _ k)
    | up _ j => exact ih j

theorem Suffix.add {a b} (p : Suffix a b) : ∃ w, word a ++ w = word b := by
  induction p with
  | here => exact ⟨[],List.append_nil _⟩
  | up f _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_ ++ [f],by rw [← List.append_assoc,h,word]⟩

theorem Proper.add {a b} (p : Proper a b) : ∃ f w, word a ++ (f :: w) = word b := by
  obtain ⟨f,h⟩ := p
  obtain ⟨w,k⟩ := h.add
  rw [word,List.append_assoc] at k
  exact ⟨_,_,k⟩

theorem Proper.step {a b c} (p : Proper a b) (r : Step b c) :
    ∃ d, Red a d ∧ Proper d c := by
  obtain ⟨f,h⟩ := p
  induction h generalizing c with
  | here =>
    cases r with
    | root => exact ⟨_,.refl _,_,.up _ .here⟩
    | left => exact ⟨_,.refl _,_,.here⟩
    | right _ k => exact ⟨_,.single k,_,.here⟩
  | up _ h ih =>
    cases r with
    | root => exact ⟨_,.refl _,_,.up _ (.up _ h)⟩
    | left => exact ⟨_,.refl _,_,.up _ h⟩
    | right _ k =>
      obtain ⟨_,q,_,s⟩ := ih k
      exact ⟨_,q,_,.up _ s⟩

theorem Proper.red {a b c} (p : Proper a b) (r : Red b c) :
    ∃ d, Red a d ∧ Proper d c := by
  induction r generalizing a with
  | refl => exact ⟨_,.refl _,p⟩
  | cons k _ ih =>
    obtain ⟨_,q,s⟩ := p.step k
    obtain ⟨_,v,w⟩ := ih s
    exact ⟨_,q.trans v,w⟩

theorem Suffix.red {a b c} (p : Suffix a b) (r : Red b c) :
    ∃ d, Red a d ∧ Suffix d c := by
  rcases p.cases' with rfl | k
  · exact ⟨_,r,.here⟩
  obtain ⟨_,q,l⟩ := k.red r
  exact ⟨_,q,l.suffix⟩

theorem no_proper_join {a b} (h : Proper a b) (j : Join a b) : False := by
  obtain ⟨_,r,k⟩ := j
  obtain ⟨_,s,v⟩ := h.red k
  obtain ⟨_,_,e⟩ := v.add
  cases noWordExtension s r e

/-- No nonempty sequence of left multiplications fixes a conversion class. -/
theorem no_right_fixed_point (t f) (xs) : ¬ Join t (wrap xs (f ⬝ t)) :=
  fun p => no_proper_join ⟨_,wrap_suf _ _⟩ p

theorem Suffix.toBelow {a b} (h : Suffix a b) : Below a b :=
  ⟨_,_,.refl _,.refl _,h⟩

theorem Join.below {a b} (j : Join a b) : Below a b := by
  obtain ⟨_,r,k⟩ := j
  exact ⟨_,_,r,k,.here⟩

theorem Suffix.replace {a b w} (h : Suffix a b) (r : Red a w) :
    ∃ z, Red b z ∧ Suffix w z := by
  induction h with
  | here => exact ⟨_,r,.here⟩
  | up g _ ih =>
    obtain ⟨_,m,e⟩ := ih
    exact ⟨_,.right g m,.up _ e⟩

theorem Below.trans {a b c} (p : Below a b) (q : Below b c) : Below a c := by
  obtain ⟨_,_,i,j,s⟩ := p
  obtain ⟨_,_,k,l,t⟩ := q
  obtain ⟨_,u,v⟩ := confluent j k
  obtain ⟨_,d,r⟩ := s.red u
  obtain ⟨_,m,e⟩ := t.replace v
  exact ⟨_,_,i.trans d,l.trans m,r.trans e⟩

theorem Below.compare {a b c} (p : Below a c) (q : Below b c) : Below a b ∨ Below b a := by
  obtain ⟨_,_,i,j,s⟩ := p
  obtain ⟨_,_,k,l,t⟩ := q
  obtain ⟨_,u,v⟩ := confluent j l
  obtain ⟨_,d,r⟩ := s.red u
  obtain ⟨_,e,w⟩ := t.red v
  rcases r.compare w with h | h
  · exact .inl ⟨_,_,i.trans d,k.trans e,h⟩
  · exact .inr ⟨_,_,k.trans e,i.trans d,h⟩

theorem Below.antisymm {a b} (p : Below a b) (q : Below b a) : Join a b := by
  obtain ⟨_,_,i,j,s⟩ := p
  obtain ⟨_,_,k,l,t⟩ := q
  obtain ⟨_,u,v⟩ := confluent j k
  obtain ⟨_,d,r⟩ := s.red u
  rcases r.cases' with e | ⟨_,h⟩
  · cases e; exact ⟨_,i.trans d,k.trans v⟩
  obtain ⟨_,m,e⟩ := t.replace v
  exact (no_proper_join ⟨_,h.trans e⟩ ((i.trans d).join.symm.trans (l.trans m).join)).elim

end Starling
