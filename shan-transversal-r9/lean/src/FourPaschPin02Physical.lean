import FourPaschPin02G540
import FourPaschPin02Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
theorem FourPaschPin02Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin02Pins,chosen rs p) : False :=
  FourPaschPin02.noModel (FourPaschPin02Prefix688 h hs)
#print FourPaschPin02Pins
#print axioms FourPaschPin02Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
