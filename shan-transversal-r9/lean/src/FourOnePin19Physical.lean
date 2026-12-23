import FourOnePin19G900
import FourOnePin19Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin19Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : False :=
  FourOnePin19.noModel (FourOnePin19Prefix963 h hs)
#print FourOnePin19Pins
#print axioms FourOnePin19Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
