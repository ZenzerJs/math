import FourOnePin19G720

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin19t900 : Array Tag := #[.forbidden [(0,514),(1,264),(2,68),(3,48)],.forbidden [(0,37),(1,528),(3,384)],.forbidden [(0,384),(1,528),(3,37)],.forbidden [(0,129),(1,258),(2,68),(3,48)],.forbidden [(0,20),(1,136),(2,544),(3,257)],.forbidden [(0,20),(1,257),(2,544),(3,136)],.forbidden [(0,136),(1,257),(2,544),(3,20)],.forbidden [(0,24),(1,132),(2,257),(3,576)],.forbidden [(0,24),(1,257),(2,132),(3,576)],.forbidden [(0,132),(1,257),(2,24),(3,576)],.forbidden [(0,24),(1,34),(2,257),(3,576)],.forbidden [(0,514),(1,96),(2,260),(3,24)],.forbidden [(0,514),(1,40),(2,129),(3,272)],.forbidden [(0,192),(2,272),(3,37)],.forbidden [(0,20),(1,96),(2,130),(3,257)],.forbidden [(0,514),(1,129),(2,264),(3,48)],.forbidden [(0,514),(1,264),(2,129),(3,48)],.forbidden [(0,272),(1,73),(2,544)]]
private theorem FourOnePin19pass900 : chunk FourOnePin19.db FourOnePin19Pins 900 FourOnePin19t900 = true := by decide +kernel
theorem FourOnePin19Prefix918 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 918 :=
  appendChunk h hs (FourOnePin19Prefix900 h hs) FourOnePin19pass900
private def FourOnePin19t918 : Array Tag := #[.forbidden [(0,73),(1,258),(2,544)],.forbidden [(0,24),(1,129),(2,544),(3,260)],.forbidden [(0,24),(1,260),(2,544),(3,129)],.forbidden [(0,129),(1,260),(2,544),(3,24)],.forbidden [(0,20),(1,129),(2,264),(3,576)],.forbidden [(0,20),(1,264),(2,129),(3,576)],.forbidden [(0,129),(1,264),(2,20),(3,576)],.forbidden [(0,264),(1,129),(2,20),(3,576)],.forbidden [(0,514),(1,136),(2,68),(3,48)],.forbidden [(0,514),(1,160),(2,24),(3,257)],.forbidden [(0,514),(1,257),(2,24),(3,160)],.forbidden [(0,24),(1,34),(2,132),(3,576)],.forbidden [(0,514),(1,40),(2,257),(3,20)],.forbidden [(0,257),(1,66),(2,544),(3,132)],.forbidden [(0,20),(1,66),(2,544),(3,264)],.forbidden [(0,20),(1,66),(2,544),(3,129)],.forbidden [(0,20),(1,136),(2,257),(3,576)],.forbidden [(0,20),(1,257),(2,136),(3,576)]]
private theorem FourOnePin19pass918 : chunk FourOnePin19.db FourOnePin19Pins 918 FourOnePin19t918 = true := by decide +kernel
theorem FourOnePin19Prefix936 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 936 :=
  appendChunk h hs (FourOnePin19Prefix918 h hs) FourOnePin19pass918
private def FourOnePin19t936 : Array Tag := #[.forbidden [(0,136),(1,257),(2,20),(3,576)],.forbidden [(0,68),(1,129),(2,544),(3,24)],.forbidden [(0,514),(1,264),(2,20),(3,129)],.forbidden [(0,24),(1,34),(2,129),(3,576)],.forbidden [(0,20),(1,66),(2,136),(3,288)],.forbidden [(0,129),(1,258),(2,20),(3,576)],.forbidden [(0,68),(1,528),(2,129),(3,258)],.forbidden [(0,129),(1,528),(2,68),(3,258)],.forbidden [(0,68),(1,528),(2,136),(3,257)],.forbidden [(0,24),(1,96),(2,129),(3,258)],.forbidden [(0,514),(1,136),(2,68),(3,257)],.forbidden [(0,514),(1,129),(2,320),(3,40)],.forbidden [(0,514),(1,40),(2,68),(3,144)],.forbidden [(0,68),(1,258),(2,544),(3,129)],.forbidden [(0,129),(1,68),(2,544),(3,258)],.forbidden [(0,514),(1,132),(2,257),(3,40)],.forbidden [(0,80),(1,34),(2,264),(3,132)],.forbidden [(0,514),(1,132),(2,24),(3,257)]]
private theorem FourOnePin19pass936 : chunk FourOnePin19.db FourOnePin19Pins 936 FourOnePin19t936 = true := by decide +kernel
theorem FourOnePin19Prefix954 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 954 :=
  appendChunk h hs (FourOnePin19Prefix936 h hs) FourOnePin19pass936
private def FourOnePin19t954 : Array Tag := #[.forbidden [(0,514),(1,132),(2,257),(3,24)],.forbidden [(0,514),(1,129),(2,68),(3,264)],.forbidden [(0,514),(1,264),(2,68),(3,129)],.forbidden [(0,40),(1,528),(2,257),(3,130)],.forbidden [(0,514),(1,129),(2,260),(3,40)],.given (0,514),.given (1,528),.given (2,544),.given (3,576)]
private theorem FourOnePin19pass954 : chunk FourOnePin19.db FourOnePin19Pins 954 FourOnePin19t954 = true := by decide +kernel
theorem FourOnePin19Prefix963 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin19Pins,chosen rs p) : Prefix (actual rs) FourOnePin19.db 963 :=
  appendChunk h hs (FourOnePin19Prefix954 h hs) FourOnePin19pass954
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
