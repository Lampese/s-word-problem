import SC.BT.Trace
import SC.Height

/-!
Count a finite second-child path upwards from its end. For an infinite
one, count backwards from its phase on the Zachos trajectory. Every
second-child move subtracts exactly one.
-/
namespace Starling
open BT

namespace Ray

def tri : Nat → Int
  | 0 => 0
  | n+1 => tri n + n + 1

structure Clock where
  infinite : Bool
  time : Int
  deriving DecidableEq, Repr

def Clock.up (k : Clock) : Clock := ⟨k.infinite,k.time+1⟩
def point (i j : Nat) : Clock := ⟨true,(i : Int) - tri j⟩

def clock (t) :=
  let v := scan t
  match v.result with
  | .stop _ => Clock.mk false v.items.length
  | .seed i j _ => Clock.mk true ((point i j).time + v.items.length)

def delay (t) := (scan t).items.length

theorem clock_seed (i j) : clock (Z i j) = point i j ∧ delay (Z i j) = 0 := by
  have h : ∀ {i j} (u : Inspect (Z i j)), ∃ h, u = .seed i j h := by
    intro i j u
    cases u with
    | stop e =>
      cases i with
      | zero => exact (e _ _ (z_zero _)).elim
      | succ => exact (e _ _ (z_succ _ _)).elim
    | seed a b p =>
      have e := congrArg numberZ p
      rw [numberZ_done,numberZ_done] at e
      cases e; exact ⟨_,rfl⟩
    | next _ _ _ l => cases l with | step p => rw [numberZ_done] at p; contradiction
  obtain ⟨_,p⟩ := h (inspect (Z i j))
  unfold clock delay
  rw [scan,p]; simp [point]

theorem clock_stop {t} (h : Stable t) : clock t = ⟨false,0⟩ ∧ delay t = 0 := by
  unfold clock delay
  rw [scan]
  cases inspect t with
  | stop => exact ⟨rfl,rfl⟩
  | seed i j p =>
    subst t
    cases i with
    | zero => exact (h _ _ (z_zero _)).elim
    | succ => exact (h _ _ (z_succ _ _)).elim
  | next _ _ e => exact (h _ _ e).elim

theorem clock_step {t x y} (e : Eval t (s ⬝ x ⬝ y)) :
    clock t = (clock y).up ∧ (delay t = delay y + 1 ∨ (∃ i j, t = Z i j) ∧ delay y = 0) := by
  cases h : inspect t with
  | stop p => exact (p _ _ e).elim
  | seed i j p =>
    subst t
    cases i with
    | zero =>
      cases e.unique (z_zero j)
      rw [(clock_seed _ _).1,(clock_seed _ _).1]
      refine ⟨?_,.inr ⟨⟨_,_,rfl⟩,(clock_seed _ _).2⟩⟩
      simp only [point,Clock.up,tri]; congr 1; omega
    | succ i =>
      cases e.unique (z_succ i j)
      rw [(clock_seed _ _).1,(clock_seed _ _).1]
      refine ⟨?_,.inr ⟨⟨_,_,rfl⟩,(clock_seed _ _).2⟩⟩
      simp only [point,Clock.up]; congr 1; omega
  | next a b p q =>
    cases e.unique p
    unfold clock delay
    rw [scan,h]
    cases v : (scan y).result <;> simp [Clock.up,v,Int.add_assoc]

theorem normal_live {t} (h : Normal t) : Productive t := by
  intro r
  induction r with
  | here d => exact d h.hasHead
  | one _ ih => exact ih h.right
  | left e _ ih =>
    cases h.eq e.red
    exact ih h.left.right
  | right e _ ih =>
    cases h.eq e.red
    exact ih h.right

theorem seed_live (i j) : Productive (Z i j) := by
  intro k
  generalize e : Z i j = t at k
  induction k generalizing i j with
  | here d =>
    subst_vars
    cases i with
    | zero => exact d ⟨_,z_zero _⟩
    | succ => exact d ⟨_,z_succ _ _⟩
  | one => exact (G_wide i).ne (Term.app.inj e).1
  | left q h _ =>
    subst_vars
    cases i with
    | zero => cases q.unique (z_zero j); exact normal_live (G_normal _) h
    | succ => cases q.unique (z_succ _ _); exact normal_live (G_normal _) h
  | right q _ ih =>
    subst_vars
    cases i with
    | zero => cases q.unique (z_zero j); exact ih _ _ rfl
    | succ => cases q.unique (z_succ _ _); exact ih _ _ rfl

theorem seed_same {i j m n} (h : Same (Z i j) (Z m n)) :
    point i j = point m n := by
  have r : Join (Z i j) (Z m n) := (productive_iff (seed_live _ _)).mpr h
  have e := (Z_join_iff _ _ _ _).mp r
  have a : ∀ i j, point i j = (point (phase i j).1 (phase i j).2).up := by
    intro x y
    cases x <;> simp [phase,point,Clock.up,tri] <;> omega
  rw [a i j,a m n,e]

theorem clock_same {t u} (k : Same t u) : clock t = clock u := by
  cases peek t with
  | fixed p =>
    rw [(clock_stop p).1,(clock_stop ((same_iff_sensible.mp k).stable p)).1]
  | two x y e =>
    obtain ⟨_,v,h,_,q⟩ := k.two e
    have a := (clock_step e).2
    have b := (clock_step h).2
    by_cases w : delay y + delay v < delay t + delay u
    · rw [(clock_step e).1,(clock_step h).1,clock_same q]
    rcases a with a | ⟨⟨i,j,rfl⟩,s⟩
    · rcases b with b|⟨_,b⟩ <;> omega
    rcases b with b | ⟨⟨m,n,rfl⟩,_⟩
    · omega
    rw [(clock_seed _ _).1,(clock_seed _ _).1,seed_same k]
termination_by delay t + delay u
decreasing_by exact w

theorem clock_path {t u} (p : RayPath t u) :
    (clock t).infinite = (clock u).infinite ∧
    (clock u).time ≤ (clock t).time ∧ ((clock u).time = (clock t).time → t = u) := by
  induction p with
  | refl => exact ⟨rfl,Int.le_refl _,fun _ => rfl⟩
  | cons e _ ih =>
    rw [(clock_step e).1]
    simp only [Clock.up]
    exact ⟨ih.1,by omega,by omega⟩

end Ray
end Starling
