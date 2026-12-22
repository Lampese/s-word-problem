import SC.BT.Sync

/-!
The silent diagonal with tip J and no visible chain. Here the finite
trees to the right of the unique infinite branch encode the phase.
-/
namespace Starling.BT

def Signal (T : Nat → Nat → Term) :=
  ∀ {m n i j}, ¬FinBT (T m n) → Same (T m n) (T i j) →
  (phase m n).2 = (phase i j).2 ∧ ¬FinBT (T (phase m n).1 (phase m n).2) ∧
  Same (T (phase m n).1 (phase m n).2) (T (phase i j).1 (phase i j).2)

theorem Signal.identify {T} (s : Signal T) {m n i j} (k : ¬FinBT (T m n))
    (p : Same (T m n) (T i j)) : phase m n = phase i j := by
  have aux : ∀ a b c, ¬FinBT (T a c) → Same (T a c) (T b c) → a = b := by
    intro a
    induction a with
    | zero =>
      intro b c h w
      cases b with
      | zero => rfl
      | succ =>
        have e := (s h w).1
        simp [phase] at e
    | succ a ih =>
      intro b c h w
      cases b with
      | zero =>
        have e := (s h w).1
        simp [phase] at e
      | succ b =>
        obtain ⟨_,f,g⟩ := s h w
        exact congrArg Nat.succ (ih b c f g)
  obtain ⟨e,f,r⟩ := s k p
  rw [←e] at r
  exact Prod.ext (aux _ _ _ f r) e

def H : Nat → Term
  | 0 => Kₛ ⬝ Jₛ
  | n+1 => Jₛ ⬝ H n

abbrev HPair (m n) := H m ⬝ H n

theorem H_chain (n) : Chain (H n) := by
  induction n with
  | zero =>
    exact .base ⟨.succ (.succ .base),by simp[Jₛ]⟩ ⟨.succ (.succ .base),by simp[Jₛ]⟩
  | succ _ ih => exact .more (.succ .base) ih

inductive Score : Nat → Term → Prop where
  | base {t x y a b} : Eval t (s ⬝ x ⬝ y) → (¬HasHead x) → Eval y (s ⬝ a ⬝ b) →
      (¬HasHead a) → (¬HasHead b) → Score 0 t
  | succ {n t x y} : Eval t (s ⬝ x ⬝ y) → Score n x → (¬HasHead y) → Score (n+1) t

theorem Score.finite {n t} (p : Score n t) : FinBT t := by
  induction p with
  | base e h k a b => exact FinBT.eval e (fin_dead h) (FinBT.eval k (fin_dead a) (fin_dead b))
  | succ e _ h i => exact FinBT.eval e i (fin_dead h)

theorem Score.unique {m n x y} (p : Score m x) (q : Score n y) (k : Same x y) : m = n := by
  induction p generalizing n y with
  | base e _ h _ _ =>
    cases q with
    | base => rfl
    | succ g _ d => exact (((k.parts e g).2.symm.dead d) ⟨_,h⟩).elim
  | succ e _ d ih =>
    cases q with
    | base g _ h _ _ => exact (((k.parts e g).2.dead d) ⟨_,h⟩).elim
    | succ g q _ => exact congrArg Nat.succ (ih q (k.parts e g).1)

theorem H_score {w} (p : Wide w) (d : Dull w) (n) : Score n (H n ⬝ w) := by
  induction n with
  | zero =>
    have v := (p.up Jₛ).up w
    exact .base (h3 _ _) (d (p.up _)) (h2 _ _) (d v) (dull2 p _ (v.up w))
  | succ n ih =>
    exact .succ (h2 _ _) ih (d (p.up _))

theorem H_run (m n) : ∃ t,
    Eval (HPair m n) (s ⬝ HPair (phase m n).1 (phase m n).2 ⬝ t) ∧
    Score (phase m n).2 t := by
  cases m with
  | zero =>
    exact ⟨_,h3 _ _,H_score (w := HPair n (n+1)) ((H_chain _).wide.up _) (productDull (H_chain _).wide (H_chain _).wide) (n+1)⟩
  | succ m =>
    exact ⟨_,h2 _ _,H_score ((H_chain _).wide.up _) (productDull (H_chain _).wide (H_chain _).wide) n⟩

theorem H_infinite (m n) : ¬FinBT (HPair m n) := by
  rintro ⟨k,h⟩
  induction k using Nat.strongRecOn generalizing m n with
  | ind _ ih =>
    obtain ⟨_,e,_⟩ := H_run m n
    obtain ⟨_,p,q,_⟩ := h.parts e
    exact ih _ p _ _ q

theorem H_signal : Signal HPair := by
  intro m n i j _ h
  obtain ⟨_,e,k⟩ := H_run m n
  obtain ⟨_,f,l⟩ := H_run i j
  obtain ⟨a,b⟩ := h.parts e f
  exact ⟨k.unique l b,H_infinite _ _,a⟩

def Silent (t : Term) := ∃ m n, t = HPair m n

namespace Silent

theorem shape {t} (p : Silent t) :
    ∃ x y, Eval t (s ⬝ x ⬝ y) ∧ Silent x ∧ ¬FinBT x ∧ FinBT y := by
  obtain ⟨m,n,rfl⟩ := p
  obtain ⟨_,e,k⟩ := H_run m n
  exact ⟨_,_,e,⟨_,_,rfl⟩,H_infinite _ _,k.finite⟩

theorem closed : Closed Silent := by
  constructor
  · intro _ h _
    obtain ⟨_,_,e,_⟩ := h.shape
    cases e.one_inv
  · intro _ _ _ h e
    obtain ⟨_,_,f,w,_,k⟩ := h.shape
    cases e.unique f
    exact ⟨fun _ => w,fun i => (i k).elim⟩

theorem complete {t u} (p : Silent t) (q : Silent u) (k : Gap t u) : False := by
  obtain ⟨m,n,rfl⟩ := p
  obtain ⟨i,j,rfl⟩ := q
  have z := H_signal.identify k.infinite k.same
  obtain ⟨_,e,h⟩ := H_run m n
  obtain ⟨_,f,_⟩ := H_run i j
  rw [z] at e
  exact k.fail (.two e f (.eq _) ((k.same.parts e f).2.agree h.finite))

end Silent
end Starling.BT
