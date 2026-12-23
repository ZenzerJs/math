import FourOnePin11G1080

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin11t1260 : Array Tag := #[.forbidden [(0,513),(1,260),(2,40),(3,66)],.forbidden [(0,513),(1,66),(2,260),(3,40)],.forbidden [(0,513),(1,264),(2,68),(3,130)],.forbidden [(0,513),(1,130),(2,264),(3,68)],.forbidden [(0,513),(1,132),(2,24),(3,34)],.forbidden [(0,513),(1,136),(2,48),(3,66)],.forbidden [(0,513),(1,34),(2,264),(3,144)],.forbidden [(0,513),(1,264),(2,34),(3,144)],.forbidden [(0,513),(1,96),(2,264),(3,20)],.forbidden [(0,513),(1,130),(2,96),(3,20)],.forbidden [(0,513),(1,288),(2,66),(3,132)],.forbidden [(0,513),(1,132),(2,288),(3,66)],.forbidden [(0,40),(1,528),(2,257),(3,130)],.forbidden [(0,130),(1,528),(2,257),(3,40)],.forbidden [(0,513),(1,264),(2,66),(3,48)],.given (0,513),.given (1,528),.given (2,640)]
private theorem FourOnePin11pass1260 : chunk FourOnePin11.db FourOnePin11Pins 1260 FourOnePin11t1260 = true := by decide +kernel
theorem FourOnePin11Prefix1278 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 1278 :=
  appendChunk h hs (FourOnePin11Prefix1260 h hs) FourOnePin11pass1260
private def FourOnePin11t1278 : Array Tag := #[.given (3,768)]
private theorem FourOnePin11pass1278 : chunk FourOnePin11.db FourOnePin11Pins 1278 FourOnePin11t1278 = true := by decide +kernel
theorem FourOnePin11Prefix1279 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin11Pins,chosen rs p) : Prefix (actual rs) FourOnePin11.db 1279 :=
  appendChunk h hs (FourOnePin11Prefix1278 h hs) FourOnePin11pass1278
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
