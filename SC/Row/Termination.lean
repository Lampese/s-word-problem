import SC.Row.Zachos

/-! Termination of the greedy, bottom-up comparison of one entire row. -/
namespace Starling.Row
open BT Ray

noncomputable def count (i : Nat) : Trail → Nat
  | [] => 0
  | (f,z)::l => (if level f z = i then 1 else 0) + count i l

theorem count_add (i) (l r : Trail) : count i (l ++ r) = count i l + count i r := by
  induction l with
  | nil => simp [count]
  | cons p _ ih =>
    obtain ⟨_,_⟩ := p
    simp [count,ih,Nat.add_assoc]

theorem Under.zero {n l} (k : Under n l) {i} (h : n ≤ i) : count i l = 0 := by
  induction l with
  | nil => rfl
  | cons p _ ih =>
    obtain ⟨a,b⟩ := p
    have d : level a b < n := k.2 _ List.mem_cons_self
    have q := ih ⟨k.1.more.2,fun _ e => k.2 _ (List.mem_cons_of_mem _ e)⟩
    simp only [count,ite_eq_right (show level a b ≠ i by omega),q,Nat.zero_add]

def Failed (l r : Trail) := Flat l ∧ Flat r ∧ Diverges l r

theorem Failed.flip {l r} (h : Failed l r) : Failed r l := ⟨h.2.1,h.1,h.2.2.flip⟩
theorem Failed.left {l r} (h : Failed l r) : l ≠ [] :=
  fun e => (e ▸ h.2.2 : Diverges [] r).leftEmpty

/-- Two occurrences of a stable letter disappear, or at least one
cut disappears and only lower levels can increase in number. -/
def Smaller (a b l r : Trail) :=
  (∃ i, 1 ≤ i ∧ i ≤ 4 ∧
    count i a + count i b < count i l + count i r ∧
    ∀ j, i < j → j ≤ 4 → count j a + count j b = count j l + count j r) ∨
  ((∀ j, 1 ≤ j → count j a + count j b = count j l + count j r) ∧
    a.length+b.length < l.length+r.length)

theorem Smaller.flip {a b l r} (p : Smaller a b l r) : Smaller b a r l := by
  unfold Smaller at *
  simpa only [Nat.add_comm] using p

theorem Failed.repeated {f z l r} (h : Failed ((f,z)::l) r) (m : Mark f) (p : RayPath z f) :
    ∃ a b, Failed a b ∧ Smaller a b ((f,z)::l) r := by
  obtain ⟨t,u,v,k,rfl,x,y⟩ := h.2.2.peel h.2.1 m p
  refine ⟨_,_,⟨k.1.add h.1.more.2,x,y⟩,.inl ⟨4,by decide,by decide,?_,by intros; omega⟩⟩
  simp only [count_add,count,level_mark m,k.zero (Nat.le_refl _),ite_true]
  omega

theorem Failed.zachs {m n i j z w l r}
    (h : Failed ((Z m n,z)::l) ((Z i j,w)::r)) :
    ∃ a b, Failed a b ∧ Smaller a b ((Z m n,z)::l) ((Z i j,w)::r) := by
  obtain ⟨u,v,k,q,p⟩ := h.2.2.seeds
  have t := tag_bound z
  have y := tag_same h.2.2.base
  refine ⟨_,_,⟨k.1.add h.1.more.2,q.1.add h.2.1.more.2,p⟩,.inl ⟨tag z,t.1,by omega,?_,?_⟩⟩
  · simp only [count_add,count,level_z,←y,k.zero (Nat.le_refl _),q.zero (Nat.le_refl _),ite_true]
    omega
  · intro j d _
    simp only [count_add,count,level_z,←y,k.zero (Nat.le_of_lt d),q.zero (Nat.le_of_lt d),
      ite_eq_right (Nat.ne_of_lt d)]

theorem Failed.step {l r} (h : Failed l r) :
    ∃ a b, Failed a b ∧ Smaller a b l r := by
  cases l with
  | nil => exact (h.left rfl).elim
  | cons u l =>
    cases r with
    | nil => exact (h.flip.left rfl).elim
    | cons v r =>
      obtain ⟨f,z⟩ := u
      obtain ⟨g,w⟩ := v
      obtain ⟨p,q,d⟩ := h
      obtain ⟨a,x⟩ := p.more
      obtain ⟨b,y⟩ := q.more
      have h := (show Failed _ _ from ⟨p,q,d⟩)
      cases a with
      | repeatable m r => exact h.repeated m r
      | zach i j e =>
        subst f
        cases b with
        | zach k m e => subst g; exact h.zachs
        | fixed u => exact (d.flip.noSeed (by rw [(clock_stop u).1])).elim
        | repeatable m _ => exact (d.flip.noSeed m.finite).elim
      | fixed u =>
        cases b with
        | repeatable m r =>
          obtain ⟨_,_,v,k⟩ := h.flip.repeated m r
          exact ⟨_,_,v.flip,k.flip⟩
        | zach i j e => subst g; exact (d.noSeed (by rw [(clock_stop u).1])).elim
        | fixed v =>
          refine ⟨_,_,⟨x,y,(d.terminal u v).2⟩,.inr ⟨?_,by simp; omega⟩⟩
          intro j t
          simp [count,level_stable u,level_stable v,show 0 ≠ j by omega]

theorem noFailure {l r} (h : Failed l r) : False := by
  obtain ⟨a,b,d,k⟩ := h.step
  exact noFailure d
termination_by (count 4 l + count 4 r, count 3 l + count 3 r, count 2 l + count 2 r,
    count 1 l + count 1 r, l.length + r.length)
decreasing_by
  rcases k with ⟨i,u,v,p,q⟩|⟨e,g⟩
  · have x := q 4
    have y := q 3
    have z := q 2
    have t : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases t with rfl|rfl|rfl|rfl
    · rw [x (by decide) (by decide),y (by decide) (by decide),z (by decide) (by decide)]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ p)))
    · rw [x (by decide) (by decide),y (by decide) (by decide)]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ p))
    · rw [x (by decide) (by decide)]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ p)
    · exact Prod.Lex.left _ _ p
  rw [e 4 (by decide),e 3 (by decide),e 2 (by decide),e 1 (by decide)]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ g)))

theorem run_wf : WellFounded Run := by
  constructor
  rintro ⟨l,r⟩
  apply Classical.byContradiction
  intro k
  obtain ⟨_,a,p⟩ := closeTrail l
  obtain ⟨_,b,q⟩ := closeTrail r
  exact noFailure ⟨q,p,((show Diverges l r from k).expand a).flip.expand b⟩

end Starling.Row
