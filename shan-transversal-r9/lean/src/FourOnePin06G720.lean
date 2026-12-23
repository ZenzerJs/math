import FourOnePin06G540

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin06t720 : Array Tag := #[.forbidden [(0,144),(1,37),(3,576)],.forbidden [(1,37),(2,144),(3,576)],.forbidden [(0,288),(2,80),(3,129)],.forbidden [(0,20),(1,514),(2,192),(3,257)],.forbidden [(0,34),(1,24),(2,68),(3,384)],.forbidden [(0,48),(1,264),(2,68),(3,129)],.forbidden [(0,48),(1,514),(2,68),(3,264)],.forbidden [(0,264),(1,514),(2,68),(3,48)],.forbidden [(0,20),(1,257),(2,544),(3,136)],.forbidden [(0,24),(1,257),(2,132),(3,576)],.forbidden [(0,80),(1,514),(2,132),(3,40)],.forbidden [(0,132),(1,514),(2,80),(3,40)],.forbidden [(0,40),(1,514),(2,129),(3,272)],.forbidden [(0,68),(1,514),(2,272),(3,129)],.forbidden [(0,48),(1,264),(2,68),(3,130)],.forbidden [(0,513),(1,136),(2,68),(3,48)],.forbidden [(0,48),(1,514),(2,264),(3,129)],.forbidden [(0,264),(1,514),(2,129),(3,48)]]
private theorem FourOnePin06pass720 : chunk FourOnePin06.db FourOnePin06Pins 720 FourOnePin06t720 = true := by decide +kernel
theorem FourOnePin06Prefix738 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 738 :=
  appendChunk h hs (FourOnePin06Prefix720 h hs) FourOnePin06pass720
private def FourOnePin06t738 : Array Tag := #[.forbidden [(0,24),(1,129),(2,544),(3,260)],.forbidden [(0,24),(1,260),(2,544),(3,129)],.forbidden [(0,260),(1,129),(2,544),(3,24)],.forbidden [(0,264),(1,20),(2,129),(3,576)],.forbidden [(0,264),(1,129),(2,20),(3,576)],.forbidden [(0,48),(1,514),(2,68),(3,136)],.forbidden [(0,136),(1,514),(2,68),(3,48)],.forbidden [(0,513),(1,20),(2,264),(3,160)],.forbidden [(0,34),(1,24),(2,260),(3,576)],.forbidden [(0,20),(1,257),(2,136),(3,576)],.forbidden [(0,20),(1,514),(2,129),(3,264)],.forbidden [(0,264),(1,514),(2,20),(3,129)],.forbidden [(0,264),(1,514),(2,129),(3,20)],.forbidden [(0,258),(1,129),(2,20),(3,576)],.forbidden [(0,40),(1,514),(2,68),(3,144)],.forbidden [(0,68),(1,514),(2,144),(3,40)],.forbidden [(0,48),(1,514),(2,73)],.forbidden [(0,513),(1,24),(2,192),(3,260)]]
private theorem FourOnePin06pass738 : chunk FourOnePin06.db FourOnePin06Pins 738 FourOnePin06t738 = true := by decide +kernel
theorem FourOnePin06Prefix756 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 756 :=
  appendChunk h hs (FourOnePin06Prefix738 h hs) FourOnePin06pass738
private def FourOnePin06t756 : Array Tag := #[.forbidden [(0,513),(1,264),(2,68),(3,48)],.forbidden [(0,24),(1,514),(2,129),(3,260)],.forbidden [(0,260),(1,514),(2,24),(3,129)],.forbidden [(0,260),(1,514),(2,129),(3,24)],.given (0,513),.given (1,514),.given (2,544),.given (3,576)]
private theorem FourOnePin06pass756 : chunk FourOnePin06.db FourOnePin06Pins 756 FourOnePin06t756 = true := by decide +kernel
theorem FourOnePin06Prefix764 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 764 :=
  appendChunk h hs (FourOnePin06Prefix756 h hs) FourOnePin06pass756
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
