import SC.Row.Unary

/-! Flatten a finite refinement tree. The levels of the non-stable
leaves record a strict decrease for all newly created side branches. -/
namespace Starling.Row
open BT Ray

def tag (z : Term) := if Tower z then 3 else
  match decideHead z with
  | isTrue _ => 2
  | isFalse _ => 1

theorem tag_high (z) (t : Tower z) : tag z = 3 := by simp [tag,t]

theorem tag_low {z} (t : ¬ HasHead z) : tag z = 1 := by
  simp only [tag,ite_eq_right (deadWide t)]
  split
  · contradiction
  · rfl

theorem tag_mid {z} (w : Wide z) (t : HasHead z) : tag z = 2 := by
  simp only [tag,ite_eq_right w]
  split
  · rfl
  · contradiction

theorem tag_bound (z) : 1 ≤ tag z ∧ tag z ≤ 3 := by
  unfold tag
  split
  · decide
  split <;> decide

theorem tag_wide {z} (w : Wide z) : tag z < 3 := by
  simp only [tag,ite_eq_right w]
  split <;> decide

noncomputable def level (f z : Term) :=
  if (clock f).infinite then tag z else
    match peek f with
    | .fixed _ => 0
    | .two .. => 4

theorem level_stable {f z} (h : Stable f) : level f z = 0 := by
  unfold level
  rw [(clock_stop h).1]
  cases peek f with
  | fixed => rfl
  | two _ _ e => exact (h _ _ e).elim

theorem level_mark {f z} (h : Mark f) : level f z = 4 := by
  unfold level
  rw [h.finite]
  obtain ⟨_,_,e,_,_⟩ := h
  cases peek f with
  | fixed n => exact (n _ _ e).elim
  | two => rfl

theorem level_z (i j z) : level (Z i j) z = tag z := by
  unfold level
  rw [(clock_seed _ _).1]
  rfl

inductive Atom (f z : Term) : Prop where
  | fixed : Stable f → Atom f z
  | zach (m n) : f = Z m n → Atom f z
  | repeatable : Mark f → RayPath z f → Atom f z

def Flat (l : Trail) := ∀ p ∈ l, Atom p.1 p.2
def Under (n : Nat) (l : Trail) := Flat l ∧ ∀ p ∈ l, level p.1 p.2 < n
abbrev Light := Under 4

theorem Flat.nil : Flat [] := by simp [Flat]

theorem Flat.cons {f z l} (a : Atom f z) (b : Flat l) : Flat ((f,z)::l) := by
  intro p h
  rcases List.mem_cons.mp h with rfl|k
  · exact a
  exact b _ k

theorem Flat.more {f z l} (h : Flat ((f,z)::l)) : Atom f z ∧ Flat l :=
  ⟨h _ List.mem_cons_self,fun _ k => h _ (List.mem_cons_of_mem _ k)⟩

theorem Flat.add {u v} (h : Flat u) (k : Flat v) : Flat (u ++ v) :=
  List.forall_mem_append.mpr ⟨h,k⟩

theorem Under.nil (n) : Under n [] := ⟨.nil,by simp⟩

theorem Under.add {n u v} (h : Under n u) (k : Under n v) : Under n (u ++ v) :=
  ⟨h.1.add k.1,List.forall_mem_append.mpr ⟨h.2,k.2⟩⟩

theorem Under.one {f z n} (a : Atom f z) (b : level f z < n) :
    Under n [(f,z)] := ⟨.cons a .nil,by simpa using b⟩

theorem Tree.close {R : Term → Term → Prop} {f z n} (h : Tree R f z) (hn : 0 < n)
    (test : ∀ a b, Suffix z b → R a b → Atom a b ∧ level a b < n) :
    ∃ l, Expand [(f,z)] l ∧ Under n l := by
  induction h with
  | leaf k =>
    exact ⟨_,.refl _,.one (.fixed k) (by rwa [level_stable k])⟩
  | cut k =>
    obtain ⟨a,b⟩ := test _ _ .here k
    exact ⟨_,.refl _,.one a b⟩
  | fork e _ _ i j =>
    obtain ⟨_,x,h⟩ := i test
    obtain ⟨_,y,k⟩ := j fun _ _ r => test _ _ ((Suffix.up _ .here).trans r)
    exact ⟨_,.trans (.pair e) (x.append y),h.add k⟩

theorem closeQuiet {f z} (p : Quiet f z) : ∃ l, Expand [(f,z)] l ∧ Light l := by
  apply p.close (by decide)
  rintro _ u _ ⟨i,j,rfl⟩
  exact ⟨.zach i j rfl,by rw [level_z]; have := tag_bound u; omega⟩

theorem closeEdge (f z) : ∃ l, Expand [(f,z)] l ∧ Flat l := by
  have k := finite f z
  suffices ∃ l, Expand [(f,z)] l ∧ Under 5 l by
    obtain ⟨l,g,q⟩ := this
    exact ⟨l,g,q.1⟩
  apply k.close (by decide)
  intro x y _ g
  cases g with
  | zach i j => exact ⟨.zach i j rfl,by rw [level_z]; have := tag_bound y; omega⟩
  | back e a b r =>
    have h : Mark x := ⟨_,_,e,a,b⟩
    exact ⟨.repeatable h r,by rw [level_mark h]; decide⟩

theorem closeTrail (l : Trail) : ∃ v, Expand l v ∧ Flat v := by
  induction l with
  | nil => exact ⟨_,.refl _,.nil⟩
  | cons p _ ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨_,g,a⟩ := closeEdge x y
    obtain ⟨_,h,b⟩ := ih
    exact ⟨_,g.append h,a.add b⟩

end Starling.Row
