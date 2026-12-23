import FourOnePin10G900

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin10t1080 : Array Tag := #[.forbidden [(0,136),(1,258),(2,68),(3,48)],.forbidden [(1,73),(2,544),(3,272)],.forbidden [(1,73),(2,544),(3,258)],.forbidden [(1,258),(2,544),(3,73)],.forbidden [(0,34),(1,68),(2,129),(3,24)],.forbidden [(0,34),(1,68),(2,24),(3,257)],.forbidden [(0,513),(1,160),(2,66),(3,20)],.forbidden [(0,513),(1,34),(2,136),(3,68)],.forbidden [(0,513),(1,68),(2,136),(3,34)],.forbidden [(0,513),(1,288),(2,136),(3,20)],.forbidden [(0,513),(1,34),(2,68),(3,264)],.forbidden [(0,132),(1,66),(2,544),(3,257)],.forbidden [(0,513),(1,136),(2,272),(3,34)],.forbidden [(0,24),(1,68),(2,129),(3,258)],.forbidden [(0,513),(1,130),(2,260),(3,24)],.forbidden [(0,68),(1,528),(2,129),(3,258)],.forbidden [(0,68),(1,528),(2,136),(3,257)],.forbidden [(0,136),(1,528),(2,68),(3,257)]]
private theorem FourOnePin10pass1080 : chunk FourOnePin10.db FourOnePin10Pins 1080 FourOnePin10t1080 = true := by decide +kernel
theorem FourOnePin10Prefix1098 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 1098 :=
  appendChunk h hs (FourOnePin10Prefix1080 h hs) FourOnePin10pass1080
private def FourOnePin10t1098 : Array Tag := #[.forbidden [(0,513),(1,66),(2,136),(3,288)],.forbidden [(0,513),(1,136),(2,66),(3,288)],.forbidden [(0,513),(1,68),(2,144),(3,258)],.forbidden [(0,513),(1,258),(2,144),(3,68)],.forbidden [(0,34),(1,68),(2,144),(3,257)],.forbidden [(0,66),(1,37),(3,640)],.forbidden [(1,37),(2,66),(3,640)],.forbidden [(0,513),(1,160),(2,24),(3,68)],.forbidden [(0,513),(1,160),(2,68),(3,24)],.forbidden [(0,513),(1,68),(2,24),(3,258)],.forbidden [(0,513),(1,258),(2,68),(3,24)],.forbidden [(0,513),(1,192),(2,258),(3,40)],.forbidden [(0,513),(1,258),(2,192),(3,40)],.forbidden [(0,513),(1,132),(2,258),(3,40)],.forbidden [(0,513),(1,258),(2,132),(3,40)],.forbidden [(0,513),(1,288),(2,132),(3,24)],.forbidden [(0,258),(1,129),(2,544),(3,68)],.forbidden [(0,132),(1,34),(2,264),(3,80)]]
private theorem FourOnePin10pass1098 : chunk FourOnePin10.db FourOnePin10Pins 1098 FourOnePin10t1098 = true := by decide +kernel
theorem FourOnePin10Prefix1116 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 1116 :=
  appendChunk h hs (FourOnePin10Prefix1098 h hs) FourOnePin10pass1098
private def FourOnePin10t1116 : Array Tag := #[.forbidden [(0,513),(1,40),(2,144),(3,66)],.forbidden [(0,513),(1,260),(2,66),(3,40)],.forbidden [(0,513),(1,130),(2,68),(3,264)],.forbidden [(0,513),(1,34),(2,24),(3,320)],.forbidden [(0,513),(1,34),(2,320),(3,24)],.forbidden [(0,513),(1,264),(2,20),(3,96)],.forbidden [(0,513),(1,132),(2,66),(3,288)],.forbidden [(0,513),(1,288),(2,132),(3,66)],.given (0,513),.given (1,528),.given (2,544),.given (3,640)]
private theorem FourOnePin10pass1116 : chunk FourOnePin10.db FourOnePin10Pins 1116 FourOnePin10t1116 = true := by decide +kernel
theorem FourOnePin10Prefix1128 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 1128 :=
  appendChunk h hs (FourOnePin10Prefix1116 h hs) FourOnePin10pass1116
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
