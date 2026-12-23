import FourOnePin17G900

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin17t1080 : Array Tag := #[.forbidden [(0,514),(1,24),(2,160),(3,257)],.forbidden [(0,514),(1,160),(2,257),(3,24)],.forbidden [(0,132),(1,24),(2,576),(3,34)],.forbidden [(0,132),(1,34),(2,576),(3,24)],.forbidden [(0,514),(1,160),(2,257),(3,68)],.forbidden [(0,514),(1,40),(2,20),(3,257)],.forbidden [(0,514),(1,257),(2,20),(3,40)],.forbidden [(0,514),(1,40),(2,257),(3,20)],.forbidden [(0,40),(1,192),(2,20),(3,257)],.forbidden [(0,40),(1,192),(2,257),(3,20)],.forbidden [(0,24),(1,34),(2,576),(3,260)],.forbidden [(0,260),(1,24),(2,576),(3,34)],.forbidden [(0,20),(1,136),(2,576),(3,257)],.forbidden [(0,136),(1,516),(2,48),(3,257)],.forbidden [(0,136),(1,34),(2,576),(3,257)],.forbidden [(0,40),(1,129),(2,576),(3,258)],.forbidden [(0,129),(1,40),(2,576),(3,258)],.forbidden [(0,129),(1,258),(2,576),(3,40)]]
private theorem FourOnePin17pass1080 : chunk FourOnePin17.db FourOnePin17Pins 1080 FourOnePin17t1080 = true := by decide +kernel
theorem FourOnePin17Prefix1098 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin17Pins,chosen rs p) : Prefix (actual rs) FourOnePin17.db 1098 :=
  appendChunk h hs (FourOnePin17Prefix1080 h hs) FourOnePin17pass1080
private def FourOnePin17t1098 : Array Tag := #[.forbidden [(0,514),(1,129),(2,264),(3,20)],.forbidden [(0,514),(1,264),(2,129),(3,20)],.forbidden [(0,129),(1,516),(2,288),(3,66)],.forbidden [(0,288),(1,516),(2,129),(3,66)],.forbidden [(0,129),(1,24),(2,34),(3,260)],.forbidden [(0,24),(1,129),(2,576),(3,34)],.forbidden [(0,129),(1,24),(2,576),(3,34)],.forbidden [(0,48),(1,66),(2,129),(3,264)],.forbidden [(0,20),(1,129),(2,576),(3,258)],.forbidden [(0,129),(1,516),(2,24),(3,258)],.forbidden [(0,40),(1,516),(2,130),(3,257)],.forbidden [(0,257),(1,516),(2,130),(3,40)],.forbidden [(0,96),(1,516),(2,258),(3,24)],.forbidden [(0,320),(1,136),(2,20),(3,34)],.forbidden [(0,40),(1,516),(2,144),(3,257)],.forbidden [(0,144),(1,516),(2,257),(3,40)],.forbidden [(0,288),(1,24),(2,132),(3,66)],.forbidden [(0,514),(1,257),(2,136),(3,68)]]
private theorem FourOnePin17pass1098 : chunk FourOnePin17.db FourOnePin17Pins 1098 FourOnePin17t1098 = true := by decide +kernel
theorem FourOnePin17Prefix1116 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin17Pins,chosen rs p) : Prefix (actual rs) FourOnePin17.db 1116 :=
  appendChunk h hs (FourOnePin17Prefix1098 h hs) FourOnePin17pass1098
private def FourOnePin17t1116 : Array Tag := #[.forbidden [(0,37),(1,66),(3,640)],.forbidden [(1,66),(2,37),(3,640)],.forbidden [(0,514),(1,24),(2,129),(3,68)],.forbidden [(0,514),(1,40),(2,129),(3,320)],.forbidden [(0,514),(1,257),(2,132),(3,40)],.forbidden [(0,514),(1,48),(3,73)],.forbidden [(0,514),(1,73),(3,48)],.forbidden [(0,514),(1,24),(2,132),(3,257)],.forbidden [(0,257),(1,516),(2,130),(3,24)],.forbidden [(0,514),(1,24),(2,129),(3,260)],.forbidden [(0,514),(1,129),(2,24),(3,260)],.forbidden [(0,514),(1,129),(2,260),(3,24)],.given (0,514),.given (1,516),.given (2,576),.given (3,640)]
private theorem FourOnePin17pass1116 : chunk FourOnePin17.db FourOnePin17Pins 1116 FourOnePin17t1116 = true := by decide +kernel
theorem FourOnePin17Prefix1132 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin17Pins,chosen rs p) : Prefix (actual rs) FourOnePin17.db 1132 :=
  appendChunk h hs (FourOnePin17Prefix1116 h hs) FourOnePin17pass1116
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
