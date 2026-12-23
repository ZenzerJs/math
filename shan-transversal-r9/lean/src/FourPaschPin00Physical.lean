import FourPaschPin00G540
import FourPaschPin00Complete

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
theorem FourPaschPin00Excluded {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : False :=
  FourPaschPin00.noModel (FourPaschPin00Prefix570 h hs)
#print FourPaschPin00Pins
#print axioms FourPaschPin00Excluded

end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
