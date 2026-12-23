import FourPaschPin04G540

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin04t720 : Array Tag := #[.forbidden [(0,80),(1,514),(2,12),(3,160)],.forbidden [(0,513),(1,272),(2,96),(3,130)],.forbidden [(0,130),(1,272),(2,33),(3,576)],.forbidden [(0,12),(1,65),(2,528),(3,130)],.forbidden [(0,80),(1,514),(2,384),(3,12)],.forbidden [(0,80),(1,514),(2,12),(3,33)],.forbidden [(0,513),(1,68),(2,136),(3,288)],.forbidden [(0,132),(2,528),(3,42)],.forbidden [(0,80),(1,514),(2,12),(3,288)],.forbidden [(0,144),(1,514),(2,96),(3,257)],.forbidden [(0,12),(1,129),(2,528),(3,258)],.forbidden [(0,66),(1,33),(2,528),(3,264)],.forbidden [(0,513),(1,144),(2,12),(3,258)],.forbidden [(0,513),(1,96),(2,258),(3,144)],.forbidden [(0,513),(1,144),(2,96),(3,258)],.given (0,513),.given (1,514),.given (2,528)]
private theorem FourPaschPin04pass720 : chunk FourPaschPin04.db FourPaschPin04Pins 720 FourPaschPin04t720 = true := by decide +kernel
theorem FourPaschPin04Prefix738 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 738 :=
  appendChunk h hs (FourPaschPin04Prefix720 h hs) FourPaschPin04pass720
private def FourPaschPin04t738 : Array Tag := #[.given (3,576)]
private theorem FourPaschPin04pass738 : chunk FourPaschPin04.db FourPaschPin04Pins 738 FourPaschPin04t738 = true := by decide +kernel
theorem FourPaschPin04Prefix739 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 739 :=
  appendChunk h hs (FourPaschPin04Prefix738 h hs) FourPaschPin04pass738
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
