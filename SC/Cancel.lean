import SC.Retain

/-!
Arbitrary contexts preserve distinctions between headless terms. This
includes contexts with many holes and simultaneous, independent changes
in all holes.
-/
namespace Starling.Cancel

theorem Persistent.liftTower {a z w y y' v v' n} (p : Persistent z w) (t : Tower a)
    (k : Twin y y') (g : Twin v v')
    (ih : ∀ {f f' x x'}, Persistent x x' → Twin f f' → ¬Collision n (f ⬝ x) (f' ⬝ x'))
    (h : Collision n (s ⬝ a ⬝ y ⬝ z ⬝ v) (s ⬝ a ⬝ y' ⬝ w ⬝ v')) : False := by
  have j := h.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
  have f := k.app p.twin
  cases t with
  | base =>
    exact ((p.app g).app (f.app g)).distinct (j.after (.single (.root _ _ _)) (.single (.root _ _ _)))
  | succ t =>
    have i := j.after ((Red.single (.root _ _ _)).left _) ((Red.single (.root _ _ _)).left _)
    have m := p.app f
    cases t with
    | base =>
      exact ih (m.app g) (f.app g) (i.after (.single (.root _ _ _)) (.single (.root _ _ _)))
    | succ t => exact m.liftTower t f g ih i
termination_by size a
decreasing_by simp_all only [size]; omega

theorem Persistent.left {f g z w} (p : Persistent z w) (r : Twin f g) :
    Persistent (f ⬝ z) (g ⬝ w) := by
  refine ⟨r.app p.twin,p.wide.up _,?_⟩
  intro n
  induction n generalizing f g z w with
  | zero => rintro ⟨h⟩; exact p.retain r h
  | succ n ih =>
    intro h
    by_cases q : HasHead (f ⬝ z)
    · cases h with
      | @more _ _ x y _ a h =>
        rcases (has_wide p.wide).mp q with rfl | ⟨_,rfl⟩ | ⟨_,_,u,t⟩
        · cases r.s_eq
          cases h with
          | here j => exact p.ne (j.children (.two _ _) (.two _ _)).1
          | more b j =>
            exact ((p.app b).app (a.app b)).distinct
              (j.after (.single (.root _ _ _)) (.single (.root _ _ _)))
        · obtain ⟨_,rfl,s⟩ := r.one
          exact ih (p.app a) (s.app a) (h.after (.single (.root _ _ _)) (.single (.root _ _ _)))
        · obtain ⟨_,_,u',l,m⟩ := r.head u
          cases l.tower t
          exact p.liftTower t m a ih (h.after ((u.red.left _).left _) ((u'.red.left _).left _))
    exact p.retain r (h.dead q ((r.app p.twin).none q))

/-- In a common template, a single mismatch in an opaque input suffices. -/
theorem apart {a b} (r : Twin a b) (h : ¬ Join a b) : Persistent a b := by
  induction r with
  | dead p q => exact .dead p q h
  | leaf => exact (h (.refl _)).elim
  | @app a b x y f z ih ik =>
    by_cases p : Join a b
    · exact (ik (fun q => h (p.app q))).left f
    · exact (ih p).app z

end Cancel

/-- Componentwise injectivity on each template of opaque inputs. -/
theorem Twin.factor {a b x y} (f : Twin a b) (g : Twin x y)
    (p : Join (a ⬝ x) (b ⬝ y)) : Join a b ∧ Join x y :=
  ⟨Classical.byContradiction fun h => ((Cancel.apart f h).app g).ne p,
   Classical.byContradiction fun h => ((Cancel.apart g h).left f).ne p⟩

theorem Twin.iff {a b x y} (f : Twin a b) (g : Twin x y) :
    Join (a ⬝ x) (b ⬝ y) ↔ Join a b ∧ Join x y :=
  ⟨f.factor g,fun k => k.1.app k.2⟩

theorem Context.twin {a b} (h : Twin a b) (c : Context) : Twin (c.fill a) (c.fill b) := by
  induction c with
  | hole => exact h
  | left _ _ ih => exact ih.app (.refl _)
  | right _ _ ih => exact (Twin.refl _).app ih

theorem Context.injective {a b} (h : Twin a b) (c : Context) :
    Join (c.fill a) (c.fill b) ↔ Join a b := by
  refine ⟨?_,fun j => join j c⟩
  induction c with
  | hole => exact id
  | left c _ ih => exact fun j => ih (((c.twin h).factor (.refl _)) j).1
  | right _ c ih => exact fun j => ih (((Twin.refl _).factor (c.twin h)) j).2

theorem Context.cancel {a b} (p : ¬HasHead a) (q : ¬HasHead b) (c : Context) :
    Join (c.fill a) (c.fill b) ↔ Join a b := c.injective (.dead p q)

end Starling
