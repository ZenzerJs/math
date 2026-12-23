import FourPaschPin05G720
import FourPaschPin05Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
theorem FourPaschPin05Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : False :=
  FourPaschPin05.noModel (FourPaschPin05Prefix865 h hs)
#print FourPaschPin05Pins
#print axioms FourPaschPin05Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
