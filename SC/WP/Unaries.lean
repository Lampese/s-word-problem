import SC.WP.Zachos

/-! Finiteness of all unary right suffixes, including those hidden
beyond a non-terminating binary-head ray. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g : Q}

theorem passUnary {p} (k : Row.Pass p) : ∃ c, Drop (cls p) (S ◆ c) := by
  induction k with
  | one a => exact ⟨cls a,.refl _⟩
  | next e _ i =>
    obtain ⟨_,d⟩ := i
    rw [head_eq e]
    exact ⟨_,.step d⟩

theorem passCold {p} (k : Row.Pass p) : Cold (cls p) := by
  obtain ⟨_,d⟩ := passUnary k
  exact (Cold.one _).up d.le

theorem markCold {p} (k : Row.Mark p) : Cold (cls p) := by
  obtain ⟨_,_,e,_,m⟩ := k
  rw [head_eq e]
  exact (passCold m).add _

def Unaries (t a : Q) : Prop := S ◆ a ⊑ᵣ t

theorem unaries_right (f z) (p : Bounded (Unaries z)) : Bounded (Unaries (f ◆ z)) := by
  obtain ⟨r,rfl⟩ := rep f
  obtain ⟨w,rfl⟩ := rep z
  have k := Row.finite r w
  induction k with
  | @leaf f z h =>
    apply p.combine (Bounded.one (cls z))
    intro a q
    rcases (Fixed.cls_iff.mpr h).under q with e|e
    · exact .inr (unary_factor e.symm).2.symm
    exact .inl e
  | @cut f z h =>
    cases h with
    | zach _ _ _ =>
      apply p.mono
      intro a q
      rcases Lo.side q (down ..) with i|i
      · exact i
      exact ((zed ..).noUnary i q).elim
    | back e h k r =>
      have c := (markCold ⟨_,_,e,h,k⟩).up (Drop.ofPath r).le
      apply p.combine (Bounded.one (cls z))
      intro a q
      rcases Lo.side q (down ..) with i|i
      · exact .inl i
      exact .inr (c.newUnary q i).1
  | fork e _ _ i j =>
    rw [head_eq e,expand]
    exact j (i p)

theorem unaries (x : Q) : Bounded (Unaries x) := by
  induction x using Q.ind with
  | b => exact .empty fun p => app_ne_s _ _ (Lo.antisymm p (least _))
  | a _ _ _ i => exact unaries_right _ _ i

noncomputable def unary (x : Q) := (unaries x).size

theorem Lo.unary (p : x ⊑ᵣ y) : unary x ≤ unary y :=
  (unaries _).sizeLe (unaries _) (fun q => Lo.trans q p)

theorem Lo.unaryLt (p : S ◆ x ⊑ᵣ y) : WP.unary x < WP.unary y :=
  (unaries _).sizeLt (unaries _) (fun q => Lo.trans q ((down _ _).trans p))
    (x := x) p (under ..).not_ge

end Starling.WP
