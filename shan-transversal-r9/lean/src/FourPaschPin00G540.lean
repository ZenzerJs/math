import FourPaschPin00G360

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin00t540 : Array Tag := #[.forbidden [(0,160),(1,514),(2,257),(3,80)],.forbidden [(0,272),(1,514),(2,65),(3,160)],.forbidden [(0,513),(2,66),(3,384)],.forbidden [(0,513),(1,384),(3,66)],.forbidden [(0,160),(1,264),(2,516),(3,65)],.forbidden [(0,513),(1,132),(2,72),(3,288)],.forbidden [(0,68),(1,514),(2,160)],.forbidden [(0,68),(1,514),(3,160)],.forbidden [(0,160),(1,514),(3,68)],.forbidden [(1,514),(2,160),(3,68)],.forbidden [(0,96),(1,264),(2,516),(3,129)],.forbidden [(0,68),(1,514),(2,264),(3,144)],.forbidden [(0,144),(1,514),(2,264),(3,68)],.forbidden [(0,513),(1,68),(2,136),(3,288)],.forbidden [(0,136),(1,272),(2,516),(3,66)],.forbidden [(0,80),(1,514),(2,129),(3,288)],.forbidden [(0,72),(1,272),(2,516),(3,130)],.forbidden [(0,130),(1,72),(2,516),(3,272)]]
private theorem FourPaschPin00pass540 : chunk FourPaschPin00.db FourPaschPin00Pins 540 FourPaschPin00t540 = true := by decide +kernel
theorem FourPaschPin00Prefix558 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 558 :=
  appendChunk h hs (FourPaschPin00Prefix540 h hs) FourPaschPin00pass540
private def FourPaschPin00t558 : Array Tag := #[.forbidden [(0,160),(1,72),(2,516),(3,257)],.forbidden [(0,513),(1,96),(2,264),(3,132)],.forbidden [(0,513),(1,132),(2,264),(3,96)],.forbidden [(0,144),(1,514),(2,257),(3,96)],.forbidden [(0,132),(1,96),(2,257),(3,520)],.forbidden [(0,144),(1,68),(2,258),(3,520)],.forbidden [(0,513),(1,96),(2,258),(3,144)],.forbidden [(0,513),(1,144),(2,258),(3,96)],.given (0,513),.given (1,514),.given (2,516),.given (3,520)]
private theorem FourPaschPin00pass558 : chunk FourPaschPin00.db FourPaschPin00Pins 558 FourPaschPin00t558 = true := by decide +kernel
theorem FourPaschPin00Prefix570 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin00Pins,chosen rs p) : Prefix (actual rs) FourPaschPin00.db 570 :=
  appendChunk h hs (FourPaschPin00Prefix558 h hs) FourPaschPin00pass558
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
