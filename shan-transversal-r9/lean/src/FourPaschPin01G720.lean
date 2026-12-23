import FourPaschPin01G540

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin01t720 : Array Tag := #[.forbidden [(0,96),(1,514),(2,257),(3,12)],.forbidden [(0,66),(1,144),(2,516),(3,264)],.forbidden [(0,66),(1,144),(2,516),(3,33)],.forbidden [(0,513),(1,144),(2,258),(3,12)],.forbidden [(0,513),(1,96),(2,258),(3,144)],.forbidden [(0,513),(1,144),(2,96),(3,258)],.given (0,513),.given (1,514),.given (2,516),.given (3,576)]
private theorem FourPaschPin01pass720 : chunk FourPaschPin01.db FourPaschPin01Pins 720 FourPaschPin01t720 = true := by decide +kernel
theorem FourPaschPin01Prefix730 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 730 :=
  appendChunk h hs (FourPaschPin01Prefix720 h hs) FourPaschPin01pass720
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
