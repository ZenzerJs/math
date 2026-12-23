import FourPaschPin07G900
import FourPaschPin07Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
theorem FourPaschPin07Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : False :=
  FourPaschPin07.noModel (FourPaschPin07Prefix923 h hs)
#print FourPaschPin07Pins
#print axioms FourPaschPin07Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
