import FourOnePin13G1080

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin13t1260 : Array Tag := #[.forbidden [(0,132),(1,48),(2,520),(3,257)],.forbidden [(0,129),(1,34),(2,520),(3,320)],.forbidden [(0,514),(1,24),(2,132),(3,257)],.forbidden [(0,514),(1,257),(2,132),(3,24)],.forbidden [(0,24),(1,516),(2,130),(3,257)],.forbidden [(0,257),(1,516),(2,130),(3,24)],.forbidden [(0,68),(1,34),(2,520),(3,272)],.forbidden [(0,514),(1,24),(2,129),(3,260)],.forbidden [(0,514),(1,129),(2,260),(3,24)],.forbidden [(0,129),(1,34),(2,520),(3,260)],.forbidden [(0,68),(1,130),(2,520),(3,257)],.forbidden [(0,264),(1,144),(2,34),(3,68)],.forbidden [(0,514),(1,264),(2,129),(3,68)],.forbidden [(0,160),(1,516),(2,66),(3,257)],.forbidden [(0,37),(2,520),(3,80)],.forbidden [(0,37),(2,520),(3,320)],.forbidden [(0,320),(2,520),(3,37)],.forbidden [(1,320),(2,520),(3,37)]]
private theorem FourOnePin13pass1260 : chunk FourOnePin13.db FourOnePin13Pins 1260 FourOnePin13t1260 = true := by decide +kernel
theorem FourOnePin13Prefix1278 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 1278 :=
  appendChunk h hs (FourOnePin13Prefix1260 h hs) FourOnePin13pass1260
private def FourOnePin13t1278 : Array Tag := #[.forbidden [(0,20),(1,66),(2,520),(3,288)],.forbidden [(0,288),(1,66),(2,520),(3,20)],.forbidden [(0,514),(1,40),(2,129),(3,260)],.given (0,514),.given (1,516),.given (2,520),.given (3,640)]
private theorem FourOnePin13pass1278 : chunk FourOnePin13.db FourOnePin13Pins 1278 FourOnePin13t1278 = true := by decide +kernel
theorem FourOnePin13Prefix1285 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 1285 :=
  appendChunk h hs (FourOnePin13Prefix1278 h hs) FourOnePin13pass1278
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
