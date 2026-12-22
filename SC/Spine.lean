import SC.Cut

namespace Starling

/-- Suffix w t means that w is on the rightmost path of t, endpoints included. -/
inductive Suffix (w : Term) : Term → Prop where
  | here : Suffix w w
  | up {t} (a) : Suffix w t → Suffix w (a ⬝ t)

theorem Suffix.trans {w t u} (p : Suffix w t) (q : Suffix t u) : Suffix w u := by
  induction q with
  | here => exact p
  | up a _ ih => exact .up a ih

theorem Suffix.le {w t} (p : Suffix w t) : size w ≤ size t := by
  induction p with
  | here => exact Nat.le_refl _
  | up _ _ ih => rw [size]; omega

theorem Suffix.nf {w t} (p : Suffix w t) (h : Normal t) : Normal w := by
  induction p with
  | here => exact h
  | up _ _ ih => exact ih h.right

theorem Suffix.keep {w t u} (p : Suffix w t) (h : Normal w) (r : Step t u) :
    Suffix w u := by
  induction p generalizing u with
  | here => exact (h _ r).elim
  | up a p ih =>
    cases r with
    | root => exact .up _ (.up _ p)
    | left => exact .up _ p
    | right _ k => exact .up _ (ih k)

theorem Suffix.stays {w t u} (p : Suffix w t) (h : Normal w) (r : Red t u) :
    Suffix w u := by
  induction r with
  | refl => exact p
  | cons k _ ih => exact ih (p.keep h k)

def Occurs (n t : Term) := ∃ u, Red t u ∧ Suffix n u

theorem occurs_iff {n t u} (h : Normal n) (p : Red t u) : Occurs n t ↔ Occurs n u := by
  constructor
  · rintro ⟨v,q,sf⟩
    obtain ⟨w,r,k⟩ := confluent p q
    exact ⟨w,r,sf.stays h k⟩
  · rintro ⟨v,q,sf⟩
    exact ⟨v,p.trans q,sf⟩

theorem above_unique {w f g t} (p : Suffix (f ⬝ w) t) (q : Suffix (g ⬝ w) t) : f = g := by
  induction p with
  | here =>
    cases q with
    | here => rfl
    | up _ r =>
      have := r.le
      have := size_pos g
      simp only [size] at *
      omega
  | up a r ih =>
    cases q with
    | here =>
      have := r.le
      have := size_pos f
      simp only [size] at *
      omega
    | up _ q => exact ih q

/-- A list of pending left children, bottom to top. -/
def wrap (xs : List Term) (w : Term) : Term :=
  xs.foldl (fun u x => x ⬝ u) w

theorem wrap_suf (xs : List Term) (w) : Suffix w (wrap xs w) := by
  induction xs generalizing w with
  | nil => exact .here
  | cons a xs ih => exact (Suffix.up a .here).trans (ih _)

theorem wrap_red (xs : List Term) {t u} (p : Red t u) : Red (wrap xs t) (wrap xs u) := by
  induction xs generalizing t u with
  | nil => exact p
  | cons a xs ih => exact ih (.right a p)

theorem wrap_append (xs ys : List Term) (w) : wrap (xs ++ ys) w = wrap ys (wrap xs w) := by
  simp [wrap,List.foldl_append]

end Starling
