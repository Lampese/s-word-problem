import SC.Level.Limit
import SC.Aligned

/-!
The algebra of conversion classes, with the right-suffix order and the
limit of the decidable tests. All subsequent operations on this quotient
are used in proofs only.
-/
namespace Starling.WP
open Level

def conv : Setoid Term := ⟨Join, Join.refl, Join.symm, Join.trans⟩
def Q := Quotient conv
def cls (t : Term) : Q := Quotient.mk conv t

theorem rep (x : Q) : ∃ t, cls t = x := Quotient.exists_rep (s := conv) x

theorem sound {x y} (e : Join x y) : cls x = cls y := Quotient.sound (s := conv) e
theorem exactJoin {x y} (e : cls x = cls y) : Join x y := Quotient.exact (s := conv) e

def S : Q := cls s

def ap (x y : Q) : Q :=
  Quotient.liftOn₂ (s₁ := conv) (s₂ := conv) x y (fun a b => cls (a ⬝ b))
    fun _ _ _ _ h k => sound (Join.app h k)

scoped infixl:72 " ◆ " => Starling.WP.ap

theorem cls_app (f z) : cls (f ⬝ z) = cls f ◆ cls z := rfl
theorem cls_s : cls s = S := rfl

theorem Q.ind {P : Q → Prop} (x : Q) (b : P S)
    (a : ∀ f z, P f → P z → P (f ◆ z)) : P x := by
  obtain ⟨t,rfl⟩ := rep x
  induction t with
  | s => exact b
  | app _ _ i j => exact a _ _ i j

theorem expand (x y z : Q) : S ◆ x ◆ y ◆ z = x ◆ z ◆ (y ◆ z) := by
  obtain ⟨a,rfl⟩ := rep x
  obtain ⟨b,rfl⟩ := rep y
  obtain ⟨c,rfl⟩ := rep z
  exact sound (Red.single (.root a b c)).join

theorem head_eq {f a b} (e : Eval f (s ⬝ a ⬝ b)) :
    cls f = S ◆ cls a ◆ cls b := sound e.red.join

def liftRel (R : Rel) [Frame R] (x y : Q) : Prop :=
  Quotient.liftOn₂ (s₁ := conv) (s₂ := conv) x y R fun _ _ _ _ i j =>
    propext ⟨fun h => Frame.trans (Frame.incl (Join.symm i)) (Frame.trans h (Frame.incl j)),
             fun h => Frame.trans (Frame.incl i) (Frame.trans h (Frame.incl (Join.symm j)))⟩

def E := liftRel Limit

def Lo (x y : Q) : Prop :=
  Quotient.liftOn₂ (s₁ := conv) (s₂ := conv) x y Below fun _ _ _ _ i j =>
    propext ⟨fun h => (Join.symm i).below.trans (h.trans (Join.below j)),
             fun h => (Join.below i).trans (h.trans (Join.symm j).below)⟩

def Lt (x y : Q) := Lo x y ∧ x ≠ y
scoped infix:50 " ⊑ᵣ " => Starling.WP.Lo
scoped infix:50 " ⊏ᵣ " => Starling.WP.Lt

variable {x y z w f g a b c d : Q}

theorem E.base {u v} : E (cls u) (cls v) ↔ Limit u v := Iff.rfl
theorem Lo.base {u v} : cls u ⊑ᵣ cls v ↔ Below u v := Iff.rfl
theorem lift_base {R : Rel} [Frame R] {u v} : liftRel R (cls u) (cls v) ↔ R u v := Iff.rfl

theorem liftJoin : liftRel Join x y ↔ x = y := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact ⟨sound,exactJoin⟩

theorem E.refl (x : Q) : E x x := by
  obtain ⟨t,rfl⟩ := rep x
  exact E.base.mpr (Frame.refl t)

theorem E.symm (h : E x y) : E y x := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact E.base.mpr (Frame.sym (E.base.mp h))

theorem E.trans (h : E x y) (k : E y z) : E x z := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  obtain ⟨_,rfl⟩ := rep z
  exact E.base.mpr (Frame.trans (E.base.mp h) (E.base.mp k))

theorem E.mul (h : E f g) (k : E x y) : E (f ◆ x) (g ◆ y) := by
  obtain ⟨_,rfl⟩ := rep f
  obtain ⟨_,rfl⟩ := rep g
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact E.base.mpr (Frame.app (E.base.mp h) (E.base.mp k))

theorem E.cancel (h : E f g) (e : f ◆ x = g ◆ x) : f = g := by
  obtain ⟨u,rfl⟩ := rep f
  obtain ⟨v,rfl⟩ := rep g
  obtain ⟨w,rfl⟩ := rep x
  exact sound (((Frame.same (E.base.mp h)).factor (.refl w)).mp (exactJoin e)).1

theorem E.zero (h : E S x) : x = S := by
  obtain ⟨t,rfl⟩ := rep x
  exact congrArg cls (Frame.same (E.base.mp h)).zero

theorem Lo.refl (x : Q) : x ⊑ᵣ x := by
  obtain ⟨t,rfl⟩ := rep x
  exact Lo.base.mpr (Join.refl t).below

theorem Lo.trans (h : x ⊑ᵣ y) (k : y ⊑ᵣ z) : x ⊑ᵣ z := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  obtain ⟨_,rfl⟩ := rep z
  exact Lo.base.mpr ((Lo.base.mp h).trans (Lo.base.mp k))

theorem Lo.cmp (h : x ⊑ᵣ w) (k : y ⊑ᵣ w) : x ⊑ᵣ y ∨ y ⊑ᵣ x := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  obtain ⟨_,rfl⟩ := rep w
  exact (Lo.base.mp h).compare (Lo.base.mp k)

theorem Lo.antisymm (h : x ⊑ᵣ y) (k : y ⊑ᵣ x) : x = y := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact sound ((Lo.base.mp h).antisymm (Lo.base.mp k))

theorem Lo.eq_or (h : x ⊑ᵣ y) : x = y ∨ x ⊏ᵣ y := by
  by_cases a : x = y
  · exact .inl a
  exact .inr ⟨h,a⟩

theorem Lo.side (h : x ⊑ᵣ w) (k : y ⊑ᵣ w) : x ⊑ᵣ y ∨ y ⊏ᵣ x := by
  rcases h.cmp k with p|p
  · exact .inl p
  rcases p.eq_or with rfl|a
  · exact .inl (.refl _)
  exact .inr a

theorem Lt.le (p : x ⊏ᵣ y) : x ⊑ᵣ y := p.1
theorem Lt.ne (p : x ⊏ᵣ y) : x ≠ y := p.2
theorem Lt.not_ge (p : x ⊏ᵣ y) : ¬ y ⊑ᵣ x := fun h => p.ne (p.le.antisymm h)
theorem Lt.thenLe (p : x ⊏ᵣ y) (h : y ⊑ᵣ z) : x ⊏ᵣ z :=
  ⟨p.le.trans h,fun e => p.not_ge (e.symm ▸ h)⟩
theorem Lo.thenLt (p : x ⊑ᵣ y) (h : y ⊏ᵣ z) : x ⊏ᵣ z :=
  ⟨p.trans h.le,fun e => h.not_ge (e ▸ p)⟩
theorem Lt.trans (p : x ⊏ᵣ y) (h : y ⊏ᵣ z) : x ⊏ᵣ z := p.thenLe h.le

theorem under (f z : Q) : z ⊏ᵣ f ◆ z := by
  obtain ⟨f,rfl⟩ := rep f
  obtain ⟨z,rfl⟩ := rep z
  exact ⟨Lo.base.mpr (Suffix.up _ .here).toBelow,
    fun k => no_proper_join ⟨f,.here⟩ (exactJoin k)⟩

theorem down (f z : Q) : z ⊑ᵣ f ◆ z := (under f z).le

theorem least (x : Q) : S ⊑ᵣ x := Q.ind x (.refl _) fun f z _ h => h.trans (down f z)
theorem app_ne_s (f z : Q) : f ◆ z ≠ S := fun k =>
  (under f z).not_ge (k.symm ▸ least z : f ◆ z ⊑ᵣ z)

theorem unary_inj (h : S ◆ x = S ◆ y) : x = y := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep y
  exact sound (Level.Frame.unit (R := Join) (exactJoin h))

theorem binary_inj (h : S ◆ a ◆ b = S ◆ c ◆ d) : a = c ∧ b = d := by
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  obtain ⟨_,rfl⟩ := rep c
  obtain ⟨_,rfl⟩ := rep d
  obtain ⟨i,j⟩ := (exactJoin h).children (.two _ _) (.two _ _)
  exact ⟨sound i,sound j⟩

theorem unary_ne_two (x a b : Q) : S ◆ x ≠ S ◆ a ◆ b := by
  obtain ⟨_,rfl⟩ := rep x
  obtain ⟨_,rfl⟩ := rep a
  obtain ⟨_,rfl⟩ := rep b
  intro e
  obtain ⟨_,k,_⟩ := BT.Same.one (Frame.same (R := Join) (exactJoin e))
  cases k

end Starling.WP
