import SC.Problem97
import SC.WP.Decision

/-! Transport the algorithm to the independent finite-path definition. -/
namespace RTA97

def encode : Expr → Starling.Term
  | .S => .s
  | .app f x => .app (encode f) (encode x)

def decode : Starling.Term → Expr
  | .s => .S
  | .app f x => .app (decode f) (decode x)

theorem roundtrip (a : Expr) : decode (encode a) = a := by
  induction a <;> simp_all [encode,decode]

theorem Step.encodeStep {a b} (h : Step a b) : Starling.Step (encode a) (encode b) := by
  induction h with
  | root => exact .root ..
  | left _ _ i => exact .left _ i
  | right _ _ i => exact .right _ i

theorem decodeStep {a b} (h : Starling.Step a b) : Step (decode a) (decode b) := by
  induction h with
  | root => exact .root ..
  | left _ _ i => exact .left _ i
  | right _ _ i => exact .right _ i

theorem Converts.join {a b} (p : Converts a b) : Starling.Join (encode a) (encode b) := by
  induction p with
  | stop => exact .refl _
  | forward h _ i => exact (Starling.Red.single h.encodeStep).join.trans i
  | backward h _ i => exact (Starling.Red.single h.encodeStep).join.symm.trans i

theorem path {a b c} (p : Starling.Red a b) (q : Converts (decode b) c) :
    Converts (decode a) c := by
  induction p with
  | refl => exact q
  | cons h _ i => exact .forward (decodeStep h) (i q)

theorem back {a b c} (p : Starling.Red a b) (q : Converts (decode a) c) :
    Converts (decode b) c := by
  induction p with
  | refl => exact q
  | cons h _ i => exact i (.backward (decodeStep h) q)

theorem specification (a b : Expr) : Converts a b ↔ Starling.Join (encode a) (encode b) := by
  refine ⟨Converts.join,?_⟩
  rintro ⟨_,p,q⟩
  simpa only [roundtrip] using path p (back q (.stop _))

def decideConversion (a b : Expr) : Decidable (Converts a b) :=
  @decidable_of_iff' _ _ (specification a b) (Starling.decision (encode a) (encode b))

def answer (a b : Expr) : Bool := @decide _ (decideConversion a b)

theorem correct : Correct answer := by
  intro a b
  letI := decideConversion a b
  exact decide_eq_true_iff

end RTA97
