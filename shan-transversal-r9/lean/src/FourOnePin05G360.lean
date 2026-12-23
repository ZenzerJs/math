import FourOnePin05G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin05t360 : Array Tag := #[.sameRow 3 130 640,.sameRow 3 132 640,.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 258 264,.sameRow 3 258 272,.sameRow 3 258 288,.sameRow 3 258 320,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 260 320,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320,.sameRow 3 272 288]
private theorem FourOnePin05pass360 : chunk FourOnePin05.db FourOnePin05Pins 360 FourOnePin05t360 = true := by decide +kernel
theorem FourOnePin05Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 378 :=
  appendChunk h hs (FourOnePin05Prefix360 h hs) FourOnePin05pass360
private def FourOnePin05t378 : Array Tag := #[.sameRow 3 272 320,.sameRow 3 288 320,.sameRow 3 384 640,.sameRow 3 516 640,.sameRow 3 520 640,.sameRow 3 544 640,.sameRow 3 576 640,.sameRow 3 640 768,.sameBlock 0 1 20,.sameBlock 0 1 24,.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 68,.sameBlock 0 1 80,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160]
private theorem FourOnePin05pass378 : chunk FourOnePin05.db FourOnePin05Pins 378 FourOnePin05t378 = true := by decide +kernel
theorem FourOnePin05Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 396 :=
  appendChunk h hs (FourOnePin05Prefix378 h hs) FourOnePin05pass378
private def FourOnePin05t396 : Array Tag := #[.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 2 34,.sameBlock 0 2 40,.sameBlock 0 2 66,.sameBlock 0 2 68,.sameBlock 0 2 96,.sameBlock 0 2 130,.sameBlock 0 2 132,.sameBlock 0 2 136,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 258]
private theorem FourOnePin05pass396 : chunk FourOnePin05.db FourOnePin05Pins 396 FourOnePin05t396 = true := by decide +kernel
theorem FourOnePin05Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 414 :=
  appendChunk h hs (FourOnePin05Prefix396 h hs) FourOnePin05pass396
private def FourOnePin05t414 : Array Tag := #[.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 3 24,.sameBlock 0 3 34,.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 66,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 258,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 288,.sameBlock 0 3 320]
private theorem FourOnePin05pass414 : chunk FourOnePin05.db FourOnePin05Pins 414 FourOnePin05t414 = true := by decide +kernel
theorem FourOnePin05Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 432 :=
  appendChunk h hs (FourOnePin05Prefix414 h hs) FourOnePin05pass414
private def FourOnePin05t432 : Array Tag := #[.twoTriples 0 3 14 19,.sameBlock 1 2 40,.sameBlock 1 2 68,.sameBlock 1 2 73,.sameBlock 1 2 129,.sameBlock 1 2 132,.sameBlock 1 2 136,.sameBlock 1 2 160,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 514,.twoTriples 1 2 37 73,.twoTriples 1 2 73 14]
private theorem FourOnePin05pass432 : chunk FourOnePin05.db FourOnePin05Pins 432 FourOnePin05t432 = true := by decide +kernel
theorem FourOnePin05Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 450 :=
  appendChunk h hs (FourOnePin05Prefix432 h hs) FourOnePin05pass432
private def FourOnePin05t450 : Array Tag := #[.twoTriples 1 2 73 37,.sameBlock 1 3 24,.sameBlock 1 3 40,.sameBlock 1 3 48,.sameBlock 1 3 68,.sameBlock 1 3 80,.sameBlock 1 3 96,.sameBlock 1 3 257,.sameBlock 1 3 260,.sameBlock 1 3 264,.sameBlock 1 3 272,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 514,.twoTriples 1 3 37 19,.twoTriples 1 3 37 73,.twoTriples 1 3 73 19,.twoTriples 1 3 73 37]
private theorem FourOnePin05pass450 : chunk FourOnePin05.db FourOnePin05Pins 450 FourOnePin05t450 = true := by decide +kernel
theorem FourOnePin05Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 468 :=
  appendChunk h hs (FourOnePin05Prefix450 h hs) FourOnePin05pass450
private def FourOnePin05t468 : Array Tag := #[.sameBlock 2 3 37,.sameBlock 2 3 40,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 96,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260,.sameBlock 2 3 264,.sameBlock 2 3 288,.sameBlock 2 3 320,.sameBlock 2 3 528,.twoTriples 2 3 14 19,.twoTriples 2 3 37 19,.twoTriples 2 3 37 73,.twoTriples 2 3 73 19,.twoTriples 2 3 73 37,.forbidden [(0,48),(1,257),(3,640)]]
private theorem FourOnePin05pass468 : chunk FourOnePin05.db FourOnePin05Pins 468 FourOnePin05t468 = true := by decide +kernel
theorem FourOnePin05Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 486 :=
  appendChunk h hs (FourOnePin05Prefix468 h hs) FourOnePin05pass468
private def FourOnePin05t486 : Array Tag := #[.forbidden [(0,48),(2,257),(3,640)],.forbidden [(1,48),(2,257),(3,640)],.forbidden [(1,132),(2,258),(3,48)],.forbidden [(0,68),(1,136),(3,288)],.forbidden [(0,68),(2,136),(3,288)],.forbidden [(0,136),(1,68),(3,288)],.forbidden [(1,68),(2,136),(3,288)],.forbidden [(0,288),(1,136),(2,68)],.forbidden [(0,136),(1,288),(3,68)],.forbidden [(0,136),(2,288),(3,68)],.forbidden [(0,288),(1,136),(3,68)],.forbidden [(1,136),(2,288),(3,68)],.forbidden [(1,288),(2,136),(3,68)],.forbidden [(0,20),(1,288),(3,640)],.forbidden [(0,20),(2,288),(3,640)],.forbidden [(0,288),(1,20),(3,640)],.forbidden [(1,20),(2,288),(3,640)],.forbidden [(0,14),(1,288),(3,640)]]
private theorem FourOnePin05pass486 : chunk FourOnePin05.db FourOnePin05Pins 486 FourOnePin05t486 = true := by decide +kernel
theorem FourOnePin05Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 504 :=
  appendChunk h hs (FourOnePin05Prefix486 h hs) FourOnePin05pass486
private def FourOnePin05t504 : Array Tag := #[.forbidden [(0,14),(2,288),(3,640)],.forbidden [(0,288),(2,14),(3,640)],.forbidden [(1,288),(2,14),(3,640)],.forbidden [(0,513),(1,384),(3,14)],.forbidden [(0,513),(2,384),(3,14)],.forbidden [(0,48),(1,514),(2,260)],.forbidden [(0,48),(1,514),(3,260)],.forbidden [(0,260),(1,514),(3,48)],.forbidden [(1,514),(2,260),(3,48)],.forbidden [(0,513),(1,48),(2,384)],.forbidden [(0,513),(1,384),(3,48)],.forbidden [(0,513),(2,384),(3,48)],.forbidden [(0,513),(1,80),(2,14)],.forbidden [(0,136),(1,514),(2,320)],.forbidden [(0,136),(1,514),(3,320)],.forbidden [(0,320),(1,514),(2,136)],.forbidden [(1,514),(2,136),(3,320)],.forbidden [(0,513),(1,192),(2,14)]]
private theorem FourOnePin05pass504 : chunk FourOnePin05.db FourOnePin05Pins 504 FourOnePin05t504 = true := by decide +kernel
theorem FourOnePin05Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 522 :=
  appendChunk h hs (FourOnePin05Prefix504 h hs) FourOnePin05pass504
private def FourOnePin05t522 : Array Tag := #[.forbidden [(0,513),(1,192),(3,14)],.forbidden [(0,513),(2,192),(3,14)],.forbidden [(0,192),(2,257),(3,48)],.forbidden [(0,20),(1,514),(2,160)],.forbidden [(0,160),(1,514),(3,20)],.forbidden [(1,514),(2,160),(3,20)],.forbidden [(0,513),(1,48),(2,192)],.forbidden [(0,513),(1,192),(3,48)],.forbidden [(0,513),(2,192),(3,48)],.forbidden [(0,96),(2,132),(3,264)],.forbidden [(0,132),(1,96),(2,264)],.forbidden [(0,132),(1,96),(3,264)],.forbidden [(1,96),(2,132),(3,264)],.forbidden [(0,132),(2,96),(3,264)],.forbidden [(0,264),(1,132),(2,96)],.forbidden [(0,132),(1,264),(3,96)],.forbidden [(0,132),(2,264),(3,96)],.forbidden [(0,264),(1,132),(3,96)]]
private theorem FourOnePin05pass522 : chunk FourOnePin05.db FourOnePin05Pins 522 FourOnePin05t522 = true := by decide +kernel
theorem FourOnePin05Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 540 :=
  appendChunk h hs (FourOnePin05Prefix522 h hs) FourOnePin05pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
