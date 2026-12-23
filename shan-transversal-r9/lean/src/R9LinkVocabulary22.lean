import B51Four5444PinIntegrated
import ShanDenseFanoSemanticCensus
namespace ShanRankNineArithmetic.ProofLink
open ShanDenseSemantics
def R37 : Prop := ∀ H E : List Mask, FanoSemanticRow 24 3 7 H E → False
def R36 : Prop := ∀ H E : List Mask, FanoSemanticRow 24 3 6 H E → False
def Coefficient : Prop := ∀ (H : Hypergraph) (t : Nat), H.Valid → H.Tau t → 10*t ≤ H.n + H.m
def Matcher : Prop := B51Geometry.Dense14Matcher
def LastTwo : Prop := R37 → R36 → Coefficient
theorem concatenate (a : Matcher → Coefficient) (b : R37 → R36 → Matcher) : LastTwo :=
  fun p q => a (b p q)
end ShanRankNineArithmetic.ProofLink
