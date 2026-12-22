import SC.WP.Pool

/-! Control of unary children in the tower case of the extra rule. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q} {D B P : Class}

def Safe (P : Class) (t : Q) : Prop := ∀ {c}, S ◆ c ≼ᵥ t → P c

theorem Quiet.safe (k : Quiet t) (P : Class) : Safe P t := fun v => (k.one v).elim

theorem Safe.one (i : P c) : Safe P (S ◆ c) := by
  intro u r
  exact (unary_inj (r.fixed (.one _))).symm ▸ i

theorem Safe.two (i : Safe P a) (j : Safe P b) : Safe P (S ◆ a ◆ b) := by
  intro u r
  rcases r.binary with e|k|⟨_,k⟩
  · exact (unary_ne_two _ _ _ e).elim
  · exact j k
  exact i k

inductive Shielded (P : Class) : Class where
  | idle {u : Q} : Idle u → Safe P u → Shielded P u
  | one {u : Q} : Idle u → Safe P u → P u → Shielded P (S ◆ u)

theorem Shielded.safe (i : Shielded P t) : Safe P t := by
  cases i with
  | idle _ k => exact fun r => k r
  | one _ _ k => exact fun r => Safe.one k r

theorem Shielded.fat (i : Shielded P t) : Fat t := by
  cases i with
  | idle k => exact k.fat
  | one k => exact k.fat.mul _

theorem Shielded.mul (i : Shielded P x) (j : Shielded P y) : Shielded P (x ◆ y) := by
  cases i with
  | idle k => exact .idle (k.dead j.fat).idle ((k.dead j.fat).quiet.safe P)
  | one k p => exact .idle (k.fat.idleTwo _) (Safe.two p j.safe)

theorem shieldLadder (k : Thin a) (i : Shielded P z) (j : Shielded P (b ◆ z)) :
    Safe P (S ◆ a ◆ b ◆ z) := by
  obtain ⟨_,_,e,r,v⟩ := ladder (P := fun u v => Shielded P u ∧ Shielded P v)
    k ⟨i,j⟩ (fun w => ⟨w.2,w.1.mul w.2⟩)
  rw [e]
  exact fun q => Safe.two r.safe v.safe q

theorem Light.shield (p : Light t) (k : Idle u) (i : Safe P u) (j : P u) :
    Shielded P (t ◆ u) := by
  induction p with
  | s => exact .one k i j
  | two q _ r =>
    exact .idle (idleProduct (.two _ _) k.fat) (shieldLadder q (.idle k i) r)

theorem lightTowerSafe (m : Thin a) (p : Light z) (k : Idle (b ◆ z))
    (i : Safe P (b ◆ z)) (j : P (b ◆ z)) (w : Safe P z) :
    Safe P (S ◆ a ◆ b ◆ z) := by
  rcases m.cases' with rfl|⟨_,rfl,u⟩
  · rw [expand]
    exact fun r => Safe.two w i r
  rw [expand]
  exact fun r => shieldLadder u (.idle k i) (p.shield k i j) r

theorem Pool.origin (h : Pool B) (d : Closed D) (s : Sub B D)
    (all : Sub Initial D) (p : Shape B a) (j : B b) (i : a ⊑ᵣ b)
    (k : Light z) (v : Grow D B z) : Origin D B (a ◆ z) (b ◆ z) := by
  have add : ∀ {f}, B f → Grow D B (f ◆ z) := fun r => .light v k (s r) (.inr r)
  have w := (h.coldApp j z).heavy
  cases p with
  | link l => exact .small _ (all (initialBasic.linkApp l k)) (add j) w
  | own r =>
    have t := Lambda.extend i k (h.stripped r z)
    exact ⟨add j,add r,w,.inr ⟨t,fun m => ((h.quiet r k).one m).elim⟩⟩
  | @tower a u t r =>
    have m := (h.coldApp r z).heavy
    have q : u ◆ z ⊏ᵣ S ◆ a ◆ u ◆ z := by rw [expand]; exact under ..
    have n : Grow D B (S ◆ a ◆ u ◆ z) := by
      rw [expand]
      exact (Origin.small _ (all (initialBasic.thinApp t (initialBasic.light k))) (add r) m).top
    have e : Stripped z (S ◆ a ◆ u ◆ z) := Stripped.up (h.stripped r z) (under ..) q.le
    have lam := Lambda.extend i k e
    refine ⟨add j,n,w,.inr ⟨lam,?_⟩⟩
    let P := fun c => c ⊑ᵣ b ◆ z ∨ D c ∨ Special (b ◆ z) c
    have g : P (u ◆ z) :=
      .inr (.inr ⟨lam.down q.le,h.quiet r k,h.coldApp r z⟩)
    have y : Safe P z := fun a => .inr (.inl (d.unary (all (initialBasic.light k)) a.le))
    intro c r₁
    exact lightTowerSafe t k (h.idleApp r k) ((h.quiet r k).safe P) g y r₁

theorem Pool.extra (h : Pool B) (d : Closed D) (s : Sub B D) (all : Sub Initial D) :
    Extra D B := by
  refine ⟨s,?_,?_⟩
  · intro _ k
    rcases h.form k with r|⟨_,_,e,_,_,b⟩
    · exact .inl r
    exact .inr ⟨_,_,e,b⟩
  intro _ _ _ q k v
  obtain ⟨i,a,b⟩ := h.parts q
  exact h.origin d s all a b i k v

end Starling.WP
