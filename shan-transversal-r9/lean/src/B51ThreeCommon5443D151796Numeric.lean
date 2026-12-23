import B51ThreeCommon5443D151796Rows0
import B51ThreeCommon5443D151796Rows1
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry
theorem d15Numeric {S N M A : List Nat}
    (hS : S=d15S0∨S=d15S1) (hN : N∈d15N1Rep S) (hM : M∈d15N2 S N) (hA : A∈common5533Full S N)
    (hAM : looseApart A M=true) (hSMA : commonRainbowThree S M A=false)
    (hNMA : commonRainbowThree N M A=false) : pinRainbow A S N M=true := by
  have hh : (d15N1Rep S).all (d15Check S)=true := by
    rcases hS with rfl|rfl
    · exact d15Checked0
    · exact d15Checked1
  have hc := List.all_eq_true.mp hh _ hN
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hc _ hA) _ hM
  simpa [hAM,hSMA,hNMA] using ht

#print axioms d15Hue_normalize
#print axioms d15_short_normalize
#print axioms d15_near_normalize
#print axioms d15Numeric
end B51ThreeCommon
