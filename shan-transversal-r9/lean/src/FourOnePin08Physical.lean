import FourOnePin08G1260
import FourOnePin08Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
theorem FourOnePin08Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : False :=
  FourOnePin08.noModel (FourOnePin08Prefix1371 h hs)
#print FourOnePin08Pins
#print axioms FourOnePin08Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
