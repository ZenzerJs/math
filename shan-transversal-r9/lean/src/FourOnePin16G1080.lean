import FourOnePin16G900

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin16t1080 : Array Tag := #[.forbidden [(0,73),(1,516),(2,160)],.forbidden [(0,160),(1,516),(2,73)],.forbidden [(0,192),(1,272),(3,37)],.forbidden [(0,514),(1,48),(2,129),(3,264)],.forbidden [(0,129),(1,516),(2,40),(3,66)],.forbidden [(0,129),(1,516),(2,66),(3,40)],.forbidden [(0,514),(1,24),(2,160),(3,257)],.forbidden [(0,132),(1,257),(2,34),(3,80)],.forbidden [(0,514),(1,257),(2,160),(3,68)],.forbidden [(0,514),(1,257),(2,40),(3,20)],.forbidden [(0,288),(1,66),(2,129),(3,20)],.forbidden [(0,514),(1,264),(2,129),(3,20)],.forbidden [(0,129),(1,516),(2,288),(3,66)],.forbidden [(0,288),(1,516),(2,129),(3,66)],.forbidden [(0,68),(1,136),(2,528),(3,257)],.forbidden [(0,257),(1,136),(2,528),(3,68)],.forbidden [(0,257),(1,516),(2,130),(3,40)],.forbidden [(0,96),(1,516),(2,258),(3,24)]]
private theorem FourOnePin16pass1080 : chunk FourOnePin16.db FourOnePin16Pins 1080 FourOnePin16t1080 = true := by decide +kernel
theorem FourOnePin16Prefix1098 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 1098 :=
  appendChunk h hs (FourOnePin16Prefix1080 h hs) FourOnePin16pass1080
private def FourOnePin16t1098 : Array Tag := #[.forbidden [(0,129),(1,258),(2,96),(3,24)],.forbidden [(0,144),(1,516),(2,40),(3,257)],.forbidden [(0,144),(1,516),(2,257),(3,40)],.forbidden [(0,288),(1,66),(2,132),(3,24)],.forbidden [(0,514),(1,136),(2,257),(3,68)],.forbidden [(0,37),(1,144),(3,66)],.forbidden [(0,144),(2,37),(3,66)],.forbidden [(0,37),(1,66),(3,640)],.forbidden [(0,37),(2,66),(3,640)],.forbidden [(0,288),(1,24),(2,129),(3,68)],.forbidden [(0,514),(1,24),(2,129),(3,68)],.forbidden [(0,514),(1,40),(2,129),(3,320)],.forbidden [(0,136),(1,516),(2,66),(3,257)],.forbidden [(0,129),(1,264),(2,528),(3,68)],.forbidden [(0,514),(1,144),(2,40),(3,68)],.forbidden [(0,514),(1,73),(3,48)],.forbidden [(0,514),(2,73),(3,48)],.forbidden [(0,514),(1,144),(2,73)]]
private theorem FourOnePin16pass1098 : chunk FourOnePin16.db FourOnePin16Pins 1098 FourOnePin16t1098 = true := by decide +kernel
theorem FourOnePin16Prefix1116 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 1116 :=
  appendChunk h hs (FourOnePin16Prefix1098 h hs) FourOnePin16pass1098
private def FourOnePin16t1116 : Array Tag := #[.forbidden [(0,514),(1,144),(3,73)],.forbidden [(0,514),(1,264),(2,129),(3,68)],.forbidden [(0,129),(1,516),(2,66),(3,264)],.forbidden [(0,257),(1,516),(2,160),(3,66)],.forbidden [(0,514),(1,40),(2,129),(3,260)],.given (0,514),.given (1,516),.given (2,528),.given (3,640)]
private theorem FourOnePin16pass1116 : chunk FourOnePin16.db FourOnePin16Pins 1116 FourOnePin16t1116 = true := by decide +kernel
theorem FourOnePin16Prefix1125 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 1125 :=
  appendChunk h hs (FourOnePin16Prefix1116 h hs) FourOnePin16pass1116
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
