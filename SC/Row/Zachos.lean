import SC.Row.Turn

namespace Starling.Row
open BT Ray

theorem sameWide {a b} (h : Same a b) (w : Wide a) : Wide b := by
  intro t
  exact wide_red w (h.symm.normal (towerNormal t)) t

theorem tag_same {a b} (h : Same a b) : tag a = tag b := by
  by_cases t : Tower a
  · have u : Tower b := Classical.byContradiction fun p => sameWide h.symm p t
    rw [tag_high _ t,tag_high _ u]
  have u := sameWide h t
  by_cases d : HasHead a
  · have k : HasHead b := Classical.byContradiction fun p => h.symm.dead p d
    rw [tag_mid t d,tag_mid u k]
  rw [tag_low d,tag_low (h.dead d)]

theorem zLower (k i j z) : ∃ t,
    Expand [(G k ⬝ z,Z i j ⬝ z)] t ∧ Under (tag z) t := by
  have v := dullWide (zDull i j z)
  by_cases h : Tower z
  · rw [tag_high _ h]
    apply (zResidue k i j z).close (by decide)
    rintro _ u x ⟨m,n,rfl⟩
    exact ⟨.zach m n rfl,by rw [level_z]; exact tag_wide (wideUp x v)⟩
  have a : ¬ HasHead (Z i j ⬝ z) := productDull (G_wide _) (G_wide _) h
  by_cases b : HasHead z
  · rw [tag_mid h b]
    have q : Tree (fun f w => Seed f w ∧ ¬HasHead w) (G k ⬝ z) (Z i j ⬝ z) :=
      deadBase (fun _ _ => .cut ⟨⟨_,_,rfl⟩,a⟩) a _
    apply q.close (by decide)
    rintro _ _ _ ⟨⟨m,n,rfl⟩,d⟩
    exact ⟨.zach m n rfl,by rw [level_z,tag_low d]; decide⟩
  rw [tag_low b]
  have q : Tree (fun _ _ => False) (G k ⬝ z) (Z i j ⬝ z) := deadPower b _ a
  exact q.close (by decide) (by intros; contradiction)

theorem seeded {m n t} (p : RayPath (Z m n) t) (z) :
    ∃ l, Expand [(Z m n,z)] ((t,z)::l) ∧ Under (tag z) l := by
  suffices ∀ {u t}, RayPath u t → ∀ {i j}, u = Z i j →
      ∃ l, Expand [(u,z)] ((t,z)::l) ∧ Under (tag z) l from this p rfl
  intro u t h
  induction h with
  | refl => exact fun _ => ⟨[],.refl _,.nil _⟩
  | cons e _ ih =>
    rintro i j rfl
    obtain ⟨k,a,b,r⟩ := zStep i j
    cases r.unique e
    obtain ⟨_,q,s⟩ := ih (i := a) (j := b) rfl
    obtain ⟨_,t,h⟩ := zLower k a b z
    exact ⟨_,.trans (.pair r) (q.append t),s.add h⟩

theorem Diverges.seeds {m n i j z w l r}
    (p : Diverges ((Z m n,z)::l) ((Z i j,w)::r)) :
    ∃ u v, Under (tag z) u ∧ Under (tag z) v ∧ Diverges (u ++ l) (v ++ r) := by
  let k := max n j
  obtain ⟨u,x,b⟩ := seeded (m := m) (z_later (show n ≤ k from Nat.le_max_left _ _)) z
  obtain ⟨v,y,c⟩ := seeded (m := i) (z_later (show j ≤ k from Nat.le_max_right _ _)) w
  have q := ((p.expand (x.append (.refl l))).flip.expand (y.append (.refl r))).flip
  exact ⟨u,v,b,tag_same p.base ▸ c,(q.matching (.refl _)).2⟩

end Starling.Row
