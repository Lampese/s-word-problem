import SC.WP.LinkPairs

/-! Second extra family. Taking all indices k works since G k S is
already in the initial layer and the base is heavy. -/
namespace Starling.WP
variable {x y z f a b c d t u v w g r l p q : Q}

def Residual (t : Q) : Prop := ∃ k f, Zed f ∧ t = cls (G k) ◆ S ◆ (f ◆ S)

theorem Zed.pair (p : Zed f) : Pairs f := by
  obtain ⟨_,_,rfl⟩ := p
  exact zPair ..

theorem Zed.residual (p : Zed f) : Residual (f ◆ S) := by
  obtain ⟨_,_,rfl,i⟩ := p.next
  exact ⟨_,_,i,expand ..⟩

theorem Zed.idleS (p : Zed f) : Idle (f ◆ S) := pairsPool.idleApp p.pair .s

theorem g_link (k) : Link (cls (G k)) := linkCls (BT.gChain _)

theorem Residual.small (p : Residual t) : Middle t := by
  obtain ⟨k,_,i,rfl⟩ := p
  exact (Origin.small _ (initialBasic.linkApp (g_link k) .s) (i.pair.apply .s)
    i.idleS.heavy).top

theorem Residual.idle (p : Residual t) : Idle t := by
  obtain ⟨k,_,i,rfl⟩ := p
  exact idleProduct (fat_of_ne (g_link k).fat.ne _) i.idleS.fat

theorem residualPool : Pool Residual := by
  refine ⟨fun i => i.idle,?_⟩
  rintro _ ⟨k,f,i,rfl⟩
  cases k with
  | zero =>
    rw [g_zero_ap]
    exact .inl (((Fat.two _ _).idleTwo _).dead i.idleS.fat)
  | succ k =>
    rw [g_succ_ap,expand]
    exact .inr ⟨_,_,rfl,down ..,.own i.residual,k,_,i,rfl⟩

theorem residualExtra : Extra Middle Residual :=
  residualPool.extra middleStage.closed (fun p => p.small) (fun p => middleSub p)

def Final := Saturate (Grow Middle Residual)
theorem finalStage : Stage Final := (middleStage.grow residualExtra).saturate
theorem finalBasic : Basic Final := (middleStage.grow residualExtra).basic
theorem finalSub : Sub Middle Final := fun p => saturation _ (.prev p)

theorem Residual.apply (i : Residual x) (p : Light z) : Final (x ◆ z) :=
  saturation _ (.light (.prev (middleSub (initialBasic.light p))) p i.small (.inr i))

end Starling.WP
