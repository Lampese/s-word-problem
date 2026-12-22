import SC.Row.Shape

/-!
Opening a cut at a returning pair creates exactly one new returning
pair. All other pieces need, at most, cuts at Zachos pairs.
-/
namespace Starling.Row
open BT

def Seed (f _ : Term) := ∃ i j, f = Z i j
instance : WithZ Seed := ⟨fun _ _ _ => ⟨_,_,rfl⟩⟩

abbrev Quiet := Tree Seed

variable {C : Term → Term → Prop} [WithZ C]

theorem blankBase {x} (d : Dull x) (q : Blank C x) (f) : Tree C f x := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,_,_,_,_,u⟩ := escape p
  exact u (dullBlank d q _ ((dullWide d).up _))

theorem shieldCarry {x b y} (d : Shield C x) (v : Wide y)
    (p : ¬Tree C (b ⬝ x) y) : Pass b ∧ ¬Tree C x y :=
  d.carry v (fun w => blankBase (productDull d.wide w) (d.blank w)) p

theorem shieldNever {x f} (d : Shield C x) (h : ¬ Finishes f) : Tree C f x := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,b,r,e,_,k⟩ := escape p
  have n : ¬Finishes b := fun u => h (finishPath (r.trans (.cons e (.refl _))) u)
  have a : Blank C (b ⬝ x) := fun _ v => Classical.byContradiction
    fun u => n (shieldCarry d v u).1.finish
  exact k (blankBase (productDull (foreverWide n) d.wide) a _)

theorem neverBase {z f} (d : Dull z) (h : ¬ Finishes z) (k : Nonzero f) :
    Tree C f z := by
  apply Classical.byContradiction
  intro p
  obtain ⟨_,_,b,r,e,_,m⟩ := escape p
  have a : Shield C (b ⬝ z) := by
    by_cases t : Tower b
    · exact (Shield.dull d).up ⟨t,(k.tail (r.trans (.cons e (.refl _)))).ne⟩
    exact .dull (productDull t (dullWide d))
  exact (onDull d ((dullWide d).up _) m).2 (shieldNever a h)

theorem residue {b w} (p : Inner b) (q : Inner w) (a) : Quiet (a ⬝ w) (b ⬝ w) :=
  neverBase (productDull p.wide q.wide) (p.product q) (q.nz.up _)

omit [WithZ C] in
theorem passFull {f} (h : Pass f) (z) : Tree C f z := by
  induction h with
  | one => exact .one _ _
  | next e _ ih => exact .fork e ih (.one _ _)

theorem noPassDull {x} (p : Dull x) : ¬Pass x := by
  intro h
  have w := no_tower_two (x := s) (y := s)
  apply p w
  cases h with
  | one => exact ⟨_,.two _ _⟩
  | next e => exact ⟨_,.push e (.two _ _)⟩

theorem nonzeroLow {z} (h : Ray.Low z) : Nonzero z :=
  fun p => (lowPath h p).ne rfl

theorem nonzeroG (m) {z} (k : Tower z) : Nonzero (G m ⬝ z) := by
  by_cases n : z = s
  · subst z
    induction m with
    | zero => exact .back (h2 _ _) (Pass.one _).nz
    | succ _ ih => exact .back (h1 _ _) ih
  exact nonzeroLow ((Ray.tower_low k n).up _)

theorem passTwo {f z} (p : Pass (f ⬝ z)) (n : f ≠ s) : TwoS (f ⬝ z) := by
  cases p with
  | one => contradiction
  | next e => exact ⟨_,e⟩

theorem innerG (m) {z} (k : Tall z) : Inner (G m ⬝ z) := by
  refine ⟨nonzeroG m k.1,?_⟩
  intro p
  have g := passTwo p (G_wide m).ne
  rcases twoS_app.mp g with e|j
  · exact G_wide m (by rw [e]; exact .succ .base)
  exact k.2 j.1

theorem sameFin {t u} (p : Same t u) (k : Finishes t) : Finishes u := by
  induction k generalizing u with
  | zero => rw [p.zero]; exact .zero
  | one => obtain ⟨_,rfl,_⟩ := p.one; exact .one _
  | more e _ ih =>
    obtain ⟨_,_,r,_,b⟩ := p.two e
    exact .more r (ih b)

theorem deadNever {t} (p : ¬ HasHead t) : ¬ Finishes t := by
  intro h
  cases h with
  | zero => exact p ⟨_,.zero⟩
  | one => exact p ⟨_,.one _⟩
  | more e => exact p ⟨_,e⟩

theorem combNever {t a n} (p : Comb a n t) : ¬ Finishes t := by
  induction p with
  | zero d => exact deadNever d
  | more e _ ih =>
    intro h
    cases h with
    | zero => cases e
    | one => cases e.one_inv
    | more j r => cases j.unique e; exact ih r

theorem zStep (m n) : ∃ k i j, Eval (Z m n) (s ⬝ G k ⬝ Z i j) := by
  cases m with
  | zero => exact ⟨_,_,_,z_zero _⟩
  | succ => exact ⟨_,_,_,z_succ _ _⟩

theorem zNever (m n z) : ¬Finishes (Z m n ⬝ z) := by
  obtain ⟨k,i,j,e⟩ := zStep m n
  intro f
  have u := sameFin (sensible_same (Jump.root (z := z) e).red.join.sensible) f
  by_cases t : Tower z
  · by_cases h : z = s
    · subst z
      exact combNever (Comb.exists_mul (R_wide i j) k) u
    have d : Inner (Z i j ⬝ z) :=
      ⟨nonzeroLow ((Ray.tower_low t h).up _),noPassDull (zDull _ _ _)⟩
    exact (innerG k ⟨t,h⟩).product d u
  exact deadNever (productDull (G_wide _) (G_wide _) t) f

theorem zResidue (k i j z) : Quiet (G k ⬝ z) (Z i j ⬝ z) := by
  by_cases t : Tower z
  · exact neverBase (zDull _ _ _) (zNever _ _ _) (nonzeroG _ t)
  exact onDead (productDull (G_wide _) (G_wide _) t) _

end Starling.Row
