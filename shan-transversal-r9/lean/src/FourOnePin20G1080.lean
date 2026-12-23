import FourOnePin20G900

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin20t1080 : Array Tag := #[.forbidden [(0,144),(2,544),(3,73)],.forbidden [(0,40),(1,258),(2,132),(3,80)],.forbidden [(0,73),(2,544),(3,272)],.forbidden [(0,272),(2,544),(3,73)],.forbidden [(1,73),(2,544),(3,258)],.forbidden [(1,258),(2,544),(3,73)],.forbidden [(0,24),(1,129),(2,544),(3,260)],.forbidden [(0,129),(1,260),(2,544),(3,24)],.forbidden [(0,514),(1,136),(2,68),(3,48)],.forbidden [(0,129),(1,40),(2,272),(3,66)],.forbidden [(0,160),(1,257),(2,24),(3,68)],.forbidden [(0,132),(1,34),(2,80),(3,257)],.forbidden [(0,514),(1,160),(2,68),(3,257)],.forbidden [(0,514),(1,160),(2,257),(3,68)],.forbidden [(0,514),(1,257),(2,20),(3,40)],.forbidden [(0,40),(1,528),(2,66),(3,260)],.forbidden [(0,260),(1,528),(2,66),(3,40)],.forbidden [(0,132),(1,66),(2,544),(3,257)]]
private theorem FourOnePin20pass1080 : chunk FourOnePin20.db FourOnePin20Pins 1080 FourOnePin20t1080 = true := by decide +kernel
theorem FourOnePin20Prefix1098 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 1098 :=
  appendChunk h hs (FourOnePin20Prefix1080 h hs) FourOnePin20pass1080
private def FourOnePin20t1098 : Array Tag := #[.forbidden [(0,132),(1,257),(2,544),(3,66)],.forbidden [(0,136),(1,34),(2,68),(3,272)],.forbidden [(0,24),(1,160),(2,257),(3,66)],.forbidden [(0,160),(1,257),(2,66),(3,24)],.forbidden [(0,20),(1,66),(2,544),(3,264)],.forbidden [(0,129),(1,68),(2,544),(3,24)],.forbidden [(0,288),(1,136),(2,66),(3,20)],.forbidden [(0,129),(1,528),(2,68),(3,258)],.forbidden [(0,129),(1,528),(2,258),(3,68)],.forbidden [(0,68),(1,528),(2,136),(3,257)],.forbidden [(0,136),(1,528),(2,68),(3,257)],.forbidden [(0,257),(1,528),(2,136),(3,68)],.forbidden [(0,129),(1,96),(2,24),(3,258)],.forbidden [(0,96),(1,129),(2,258),(3,24)],.forbidden [(0,144),(1,40),(2,257),(3,66)],.forbidden [(0,514),(1,68),(2,136),(3,257)],.forbidden [(0,514),(1,136),(2,68),(3,257)],.forbidden [(0,514),(1,257),(2,136),(3,68)]]
private theorem FourOnePin20pass1098 : chunk FourOnePin20.db FourOnePin20Pins 1098 FourOnePin20t1098 = true := by decide +kernel
theorem FourOnePin20Prefix1116 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 1116 :=
  appendChunk h hs (FourOnePin20Prefix1098 h hs) FourOnePin20pass1098
private def FourOnePin20t1116 : Array Tag := #[.forbidden [(0,144),(1,37),(3,66)],.forbidden [(0,37),(1,66),(3,640)],.forbidden [(0,37),(2,66),(3,640)],.forbidden [(1,37),(2,66),(3,640)],.forbidden [(0,514),(1,129),(2,68),(3,24)],.forbidden [(0,514),(1,320),(2,129),(3,40)],.forbidden [(0,129),(1,528),(2,68),(3,264)],.forbidden [(0,129),(1,528),(2,264),(3,68)],.forbidden [(0,68),(1,129),(2,544),(3,258)],.forbidden [(0,129),(1,68),(2,544),(3,258)],.forbidden [(0,129),(1,258),(2,544),(3,68)],.forbidden [(0,514),(1,257),(2,132),(3,40)],.forbidden [(0,514),(1,73),(3,48)],.forbidden [(0,514),(2,73),(3,48)],.forbidden [(0,514),(1,73),(2,144)],.forbidden [(0,514),(2,144),(3,73)],.forbidden [(0,514),(1,129),(2,24),(3,260)],.forbidden [(0,144),(1,34),(2,68),(3,264)]]
private theorem FourOnePin20pass1116 : chunk FourOnePin20.db FourOnePin20Pins 1116 FourOnePin20t1116 = true := by decide +kernel
theorem FourOnePin20Prefix1134 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 1134 :=
  appendChunk h hs (FourOnePin20Prefix1116 h hs) FourOnePin20pass1116
private def FourOnePin20t1134 : Array Tag := #[.forbidden [(0,514),(1,129),(2,68),(3,264)],.forbidden [(0,514),(1,260),(2,129),(3,40)],.given (0,514),.given (1,528),.given (2,544),.given (3,640)]
private theorem FourOnePin20pass1134 : chunk FourOnePin20.db FourOnePin20Pins 1134 FourOnePin20t1134 = true := by decide +kernel
theorem FourOnePin20Prefix1140 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 1140 :=
  appendChunk h hs (FourOnePin20Prefix1134 h hs) FourOnePin20pass1134
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
