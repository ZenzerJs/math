import FourOnePin01G720

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin01t900 : Array Tag := #[.forbidden [(0,66),(1,129),(2,516),(3,40)],.forbidden [(0,34),(1,264),(2,516),(3,129)],.forbidden [(0,264),(1,129),(2,516),(3,34)],.forbidden [(0,34),(1,136),(2,516),(3,257)],.forbidden [(0,160),(1,514),(2,24),(3,257)],.forbidden [(0,513),(1,20),(2,160),(3,66)],.forbidden [(0,513),(1,68),(2,34),(3,264)],.forbidden [(0,260),(1,40),(2,66),(3,528)],.forbidden [(0,24),(1,160),(2,516),(3,66)],.forbidden [(0,48),(1,136),(2,516),(3,257)],.forbidden [(0,48),(1,257),(2,516),(3,136)],.forbidden [(0,66),(1,129),(2,516),(3,288)],.forbidden [(0,68),(1,129),(2,258),(3,528)],.forbidden [(0,136),(1,68),(2,257),(3,528)],.forbidden [(0,130),(1,257),(2,516),(3,40)],.forbidden [(0,513),(1,136),(2,288),(3,66)],.forbidden [(0,513),(1,288),(2,136),(3,66)],.forbidden [(0,24),(1,96),(2,516),(3,258)]]
private theorem FourOnePin01pass900 : chunk FourOnePin01.db FourOnePin01Pins 900 FourOnePin01t900 = true := by decide +kernel
theorem FourOnePin01Prefix918 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 918 :=
  appendChunk h hs (FourOnePin01Prefix900 h hs) FourOnePin01pass900
private def FourOnePin01t918 : Array Tag := #[.forbidden [(0,96),(1,24),(2,516),(3,258)],.forbidden [(0,40),(1,144),(2,516),(3,257)],.forbidden [(0,144),(1,40),(2,516),(3,257)],.forbidden [(0,136),(1,514),(2,257),(3,68)],.forbidden [(0,320),(1,514),(2,40),(3,129)],.forbidden [(0,513),(1,24),(2,160),(3,68)],.forbidden [(0,513),(1,192),(2,40),(3,258)],.forbidden [(0,513),(1,132),(2,40),(3,258)],.forbidden [(0,136),(1,257),(2,516),(3,66)],.forbidden [(0,68),(1,129),(2,264),(3,528)],.forbidden [(0,132),(1,514),(2,40),(3,257)],.forbidden [(0,48),(1,514),(2,73)],.forbidden [(1,514),(2,48),(3,73)],.forbidden [(0,144),(1,514),(2,73)],.forbidden [(0,144),(1,514),(3,73)],.forbidden [(0,24),(1,96),(2,516),(3,130)],.forbidden [(0,130),(1,24),(2,516),(3,96)],.forbidden [(0,132),(1,514),(2,24),(3,257)]]
private theorem FourOnePin01pass918 : chunk FourOnePin01.db FourOnePin01Pins 918 FourOnePin01t918 = true := by decide +kernel
theorem FourOnePin01Prefix936 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 936 :=
  appendChunk h hs (FourOnePin01Prefix918 h hs) FourOnePin01pass918
private def FourOnePin01t936 : Array Tag := #[.forbidden [(0,513),(1,144),(2,40),(3,66)],.forbidden [(0,513),(1,260),(2,40),(3,66)],.forbidden [(0,513),(1,24),(2,192),(3,260)],.forbidden [(0,513),(1,68),(2,48),(3,264)],.forbidden [(0,68),(1,514),(2,264),(3,129)],.forbidden [(0,66),(1,160),(2,516),(3,257)],.forbidden [(0,130),(1,257),(2,40),(3,528)],.given (0,513),.given (1,514),.given (2,516),.given (3,528)]
private theorem FourOnePin01pass936 : chunk FourOnePin01.db FourOnePin01Pins 936 FourOnePin01t936 = true := by decide +kernel
theorem FourOnePin01Prefix947 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 947 :=
  appendChunk h hs (FourOnePin01Prefix936 h hs) FourOnePin01pass936
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
