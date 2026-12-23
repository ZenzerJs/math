import FourOnePin15G540

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin15t720 : Array Tag := #[.forbidden [(0,264),(1,516),(2,129),(3,34)],.forbidden [(0,136),(1,516),(2,34),(3,257)],.forbidden [(0,257),(1,516),(2,34),(3,136)],.forbidden [(0,136),(1,516),(2,257),(3,34)],.forbidden [(0,514),(1,24),(2,257),(3,160)],.forbidden [(0,132),(1,24),(2,34),(3,576)],.forbidden [(0,20),(1,136),(2,257),(3,576)],.forbidden [(0,20),(1,257),(2,136),(3,576)],.forbidden [(0,136),(1,516),(2,257),(3,48)],.forbidden [(0,257),(1,516),(2,136),(3,48)],.forbidden [(0,136),(1,34),(2,257),(3,576)],.forbidden [(0,257),(1,34),(2,136),(3,576)],.forbidden [(0,136),(1,257),(2,34),(3,576)],.forbidden [(0,129),(1,40),(2,258),(3,576)],.forbidden [(0,257),(1,516),(2,40),(3,130)],.forbidden [(0,257),(1,516),(2,130),(3,40)],.forbidden [(0,40),(1,516),(2,257),(3,144)],.forbidden [(0,257),(1,516),(2,40),(3,144)]]
private theorem FourOnePin15pass720 : chunk FourOnePin15.db FourOnePin15Pins 720 FourOnePin15t720 = true := by decide +kernel
theorem FourOnePin15Prefix738 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 738 :=
  appendChunk h hs (FourOnePin15Prefix720 h hs) FourOnePin15pass720
private def FourOnePin15t738 : Array Tag := #[.forbidden [(0,514),(1,40),(2,320),(3,129)],.forbidden [(0,514),(1,257),(2,132),(3,40)],.forbidden [(0,514),(2,73),(3,48)],.forbidden [(0,257),(1,516),(2,130),(3,24)],.forbidden [(0,514),(1,264),(2,68),(3,129)],.forbidden [(0,40),(1,257),(2,528),(3,130)],.forbidden [(0,257),(1,40),(2,528),(3,130)],.forbidden [(0,514),(1,40),(2,129),(3,260)],.given (0,514),.given (1,516),.given (2,528),.given (3,576)]
private theorem FourOnePin15pass738 : chunk FourOnePin15.db FourOnePin15Pins 738 FourOnePin15t738 = true := by decide +kernel
theorem FourOnePin15Prefix750 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 750 :=
  appendChunk h hs (FourOnePin15Prefix738 h hs) FourOnePin15pass738
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
