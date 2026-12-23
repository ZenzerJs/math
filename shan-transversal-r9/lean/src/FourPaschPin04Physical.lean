import FourPaschPin04G720
import FourPaschPin04Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
theorem FourPaschPin04Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : False :=
  FourPaschPin04.noModel (FourPaschPin04Prefix739 h hs)
#print FourPaschPin04Pins
#print axioms FourPaschPin04Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
