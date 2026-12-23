import FourPaschPin06G900
import FourPaschPin06Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
theorem FourPaschPin06Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : False :=
  FourPaschPin06.noModel (FourPaschPin06Prefix974 h hs)
#print FourPaschPin06Pins
#print axioms FourPaschPin06Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
