import FourOnePin00G720

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin00t900 : Array Tag := #[.forbidden [(0,513),(1,68),(2,136),(3,48)],.forbidden [(0,132),(1,40),(2,258),(3,80)],.forbidden [(0,130),(1,96),(2,516),(3,257)],.forbidden [(0,130),(1,257),(2,516),(3,96)],.forbidden [(0,264),(1,514),(2,48),(3,129)],.forbidden [(0,264),(1,514),(2,129),(3,48)],.forbidden [(0,96),(1,514),(2,136),(3,20)],.forbidden [(0,136),(1,514),(2,96),(3,20)],.forbidden [(0,258),(1,73),(3,20)],.forbidden [(1,73),(2,258),(3,20)],.forbidden [(0,258),(2,73),(3,20)],.forbidden [(0,264),(1,48),(2,516),(3,66)],.forbidden [(0,513),(1,80),(2,136),(3,260)],.forbidden [(0,513),(1,136),(2,96),(3,258)],.forbidden [(0,34),(1,257),(2,192),(3,520)],.forbidden [(0,264),(1,129),(2,516),(3,34)],.forbidden [(0,24),(1,514),(2,257),(3,160)],.forbidden [(0,160),(1,514),(2,24),(3,257)]]
private theorem FourOnePin00pass900 : chunk FourOnePin00.db FourOnePin00Pins 900 FourOnePin00t900 = true := by decide +kernel
theorem FourOnePin00Prefix918 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 918 :=
  appendChunk h hs (FourOnePin00Prefix900 h hs) FourOnePin00pass900
private def FourOnePin00t918 : Array Tag := #[.forbidden [(0,34),(1,132),(2,257),(3,80)],.forbidden [(0,513),(1,160),(2,66),(3,20)],.forbidden [(0,513),(1,264),(2,66),(3,20)],.forbidden [(0,513),(1,136),(2,34),(3,68)],.forbidden [(0,513),(1,68),(2,136),(3,34)],.forbidden [(0,513),(1,20),(2,136),(3,288)],.forbidden [(0,513),(1,288),(2,136),(3,20)],.forbidden [(0,513),(1,260),(2,136),(3,48)],.forbidden [(0,513),(1,192),(2,264),(3,20)],.forbidden [(0,513),(1,264),(2,192),(3,20)],.forbidden [(0,513),(1,20),(2,264),(3,160)],.forbidden [(0,513),(1,160),(2,264),(3,20)],.forbidden [(0,66),(1,48),(2,129),(3,520)],.forbidden [(0,48),(1,68),(2,257),(3,520)],.forbidden [(0,132),(1,80),(2,257),(3,520)],.forbidden [(0,34),(1,129),(2,272),(3,520)],.forbidden [(0,48),(1,68),(2,130),(3,520)],.forbidden [(0,264),(1,514),(2,129),(3,20)]]
private theorem FourOnePin00pass918 : chunk FourOnePin00.db FourOnePin00Pins 918 FourOnePin00t918 = true := by decide +kernel
theorem FourOnePin00Prefix936 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 936 :=
  appendChunk h hs (FourOnePin00Prefix918 h hs) FourOnePin00pass918
private def FourOnePin00t936 : Array Tag := #[.forbidden [(0,264),(1,129),(2,66),(3,48)],.forbidden [(0,320),(1,20),(2,129),(3,520)],.forbidden [(0,130),(1,40),(2,516),(3,257)],.forbidden [(0,144),(1,68),(2,257),(3,520)],.forbidden [(0,144),(1,40),(2,516),(3,257)],.forbidden [(0,513),(1,40),(2,192),(3,258)],.forbidden [(0,258),(1,68),(2,129),(3,520)],.forbidden [(0,513),(1,40),(2,258),(3,132)],.forbidden [(0,513),(1,132),(2,24),(3,288)],.forbidden [(0,513),(1,288),(2,24),(3,132)],.forbidden [(0,40),(1,514),(2,257),(3,132)],.forbidden [(0,20),(1,257),(2,130),(3,520)],.forbidden [(0,130),(1,20),(2,257),(3,520)],.forbidden [(1,514),(2,73),(3,48)],.forbidden [(0,144),(1,514),(2,73)],.forbidden [(1,514),(2,73),(3,144)],.forbidden [(0,130),(1,24),(2,516),(3,96)],.forbidden [(0,513),(1,260),(2,130),(3,80)]]
private theorem FourOnePin00pass936 : chunk FourOnePin00.db FourOnePin00Pins 936 FourOnePin00t936 = true := by decide +kernel
theorem FourOnePin00Prefix954 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 954 :=
  appendChunk h hs (FourOnePin00Prefix936 h hs) FourOnePin00pass936
private def FourOnePin00t954 : Array Tag := #[.forbidden [(0,132),(1,48),(2,257),(3,520)],.forbidden [(0,34),(1,129),(2,320),(3,520)],.forbidden [(0,132),(1,514),(2,24),(3,257)],.forbidden [(0,513),(1,24),(2,192),(3,260)],.forbidden [(0,513),(1,192),(2,24),(3,260)],.forbidden [(0,260),(1,514),(2,24),(3,129)],.forbidden [(0,513),(1,136),(2,66),(3,48)],.forbidden [(0,513),(1,96),(2,264),(3,20)],.forbidden [(0,513),(1,264),(2,96),(3,20)],.forbidden [(0,513),(1,20),(2,96),(3,130)],.forbidden [(0,513),(1,96),(2,130),(3,20)],.forbidden [(0,264),(1,514),(2,129),(3,68)],.forbidden [(0,264),(1,129),(2,516),(3,66)],.forbidden [(0,80),(1,37),(3,520)],.forbidden [(1,37),(2,80),(3,520)],.forbidden [(1,37),(2,320),(3,520)],.forbidden [(0,260),(1,514),(2,40),(3,129)],.given (0,513)]
private theorem FourOnePin00pass954 : chunk FourOnePin00.db FourOnePin00Pins 954 FourOnePin00t954 = true := by decide +kernel
theorem FourOnePin00Prefix972 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 972 :=
  appendChunk h hs (FourOnePin00Prefix954 h hs) FourOnePin00pass954
private def FourOnePin00t972 : Array Tag := #[.given (1,514),.given (2,516),.given (3,520)]
private theorem FourOnePin00pass972 : chunk FourOnePin00.db FourOnePin00Pins 972 FourOnePin00t972 = true := by decide +kernel
theorem FourOnePin00Prefix975 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 975 :=
  appendChunk h hs (FourOnePin00Prefix972 h hs) FourOnePin00pass972
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
