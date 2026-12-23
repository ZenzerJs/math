import Loose5443PhysicalGate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace ShanRankNineArithmetic.B51Geometry.LooseTransport20
open B51Zero
def shortlistA (S N : List Nat) := (okMatch 5 (List.range 10)).filter (fun A =>
  looseApart S A && looseApart N A && !looseRainbowThree S N A)
def shortlistM (v : Nat) (S N : List Nat) :=
  (okMatch 4 (domain v)).filter (fun M=>looseApart S M && looseApart N M && !looseRainbowThree S N M)
def pairTest (S N A M : List Nat) := !looseApart M A || looseRainbowThree S M A || looseRainbowThree N M A || pinRainbow S N M A
def fastSN (v : Nat) (S N : List Nat) :=
  (shortlistA S N).all (fun A => (shortlistM v S N).all (pairTest S N A))
theorem checkSN_of_fast {v : Nat} {S N : List Nat} (h : fastSN v S N=true) : checkSN v S N=true := by
  apply List.all_eq_true.mpr
  intro M hM
  apply List.all_eq_true.mpr
  intro A hA
  by_cases hs : looseApart S A = true
  · by_cases hn : looseApart N A = true
    · cases hmx : looseRainbowThree S N A with
      | true => simp
      | false =>
        have ha : A∈shortlistA S N := List.mem_filter.mpr ⟨hA,by simp [hs,hn,hmx]⟩
        have ha' := List.all_eq_true.mp (List.all_eq_true.mp h A ha) M hM
        simpa only [hs,hn,Bool.and_self,Bool.true_and,hmx,Bool.or_false,pairTest] using ha'
    · simp [hn]
  · simp [hs]
#print axioms checkSN_of_fast
end ShanRankNineArithmetic.B51Geometry.LooseTransport20
