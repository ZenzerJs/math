import FourOnePin13G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin13t360 : Array Tag := #[.sameRow 3 66 320,.sameRow 3 68 80,.sameRow 3 68 260,.sameRow 3 73 257,.sameRow 3 73 320,.sameRow 3 80 96,.sameRow 3 80 272,.sameRow 3 80 320,.sameRow 3 96 288,.sameRow 3 96 320,.sameRow 3 129 640,.sameRow 3 130 640,.sameRow 3 132 640,.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 257 264]
private theorem FourOnePin13pass360 : chunk FourOnePin13.db FourOnePin13Pins 360 FourOnePin13t360 = true := by decide +kernel
theorem FourOnePin13Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 378 :=
  appendChunk h hs (FourOnePin13Prefix360 h hs) FourOnePin13pass360
private def FourOnePin13t378 : Array Tag := #[.sameRow 3 257 272,.sameRow 3 257 288,.sameRow 3 257 320,.sameRow 3 258 288,.sameRow 3 258 320,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 264 272,.sameRow 3 272 288,.sameRow 3 272 320,.sameRow 3 288 320,.sameRow 3 384 640,.sameRow 3 513 640,.sameRow 3 528 640,.sameRow 3 544 640,.sameRow 3 576 640,.sameRow 3 640 768,.sameBlock 0 1 24]
private theorem FourOnePin13pass378 : chunk FourOnePin13.db FourOnePin13Pins 378 FourOnePin13t378 = true := by decide +kernel
theorem FourOnePin13Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 396 :=
  appendChunk h hs (FourOnePin13Prefix378 h hs) FourOnePin13pass378
private def FourOnePin13t396 : Array Tag := #[.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 129,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 514,.twoTriples 0 1 37 19,.twoTriples 0 1 37 73]
private theorem FourOnePin13pass396 : chunk FourOnePin13.db FourOnePin13Pins 396 FourOnePin13t396 = true := by decide +kernel
theorem FourOnePin13Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 414 :=
  appendChunk h hs (FourOnePin13Prefix396 h hs) FourOnePin13pass396
private def FourOnePin13t414 : Array Tag := #[.twoTriples 0 1 73 19,.sameBlock 0 2 20,.sameBlock 0 2 48,.sameBlock 0 2 68,.sameBlock 0 2 80,.sameBlock 0 2 96,.sameBlock 0 2 129,.sameBlock 0 2 132,.sameBlock 0 2 144,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 257,.sameBlock 0 2 260,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 2 514]
private theorem FourOnePin13pass414 : chunk FourOnePin13.db FourOnePin13Pins 414 FourOnePin13t414 = true := by decide +kernel
theorem FourOnePin13Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 432 :=
  appendChunk h hs (FourOnePin13Prefix414 h hs) FourOnePin13pass414
private def FourOnePin13t432 : Array Tag := #[.twoTriples 0 2 37 19,.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 257,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 320,.sameBlock 0 3 514,.twoTriples 0 3 37 19,.twoTriples 0 3 37 73,.sameBlock 1 2 34]
private theorem FourOnePin13pass432 : chunk FourOnePin13.db FourOnePin13Pins 432 FourOnePin13t432 = true := by decide +kernel
theorem FourOnePin13Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 450 :=
  appendChunk h hs (FourOnePin13Prefix432 h hs) FourOnePin13pass432
private def FourOnePin13t450 : Array Tag := #[.sameBlock 1 2 48,.sameBlock 1 2 66,.sameBlock 1 2 80,.sameBlock 1 2 96,.sameBlock 1 2 129,.sameBlock 1 2 130,.sameBlock 1 2 144,.sameBlock 1 2 160,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 272,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 516,.twoTriples 1 2 19 37,.sameBlock 1 3 24]
private theorem FourOnePin13pass450 : chunk FourOnePin13.db FourOnePin13Pins 450 FourOnePin13t450 = true := by decide +kernel
theorem FourOnePin13Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 468 :=
  appendChunk h hs (FourOnePin13Prefix450 h hs) FourOnePin13pass450
private def FourOnePin13t468 : Array Tag := #[.sameBlock 1 3 34,.sameBlock 1 3 40,.sameBlock 1 3 48,.sameBlock 1 3 66,.sameBlock 1 3 80,.sameBlock 1 3 96,.sameBlock 1 3 257,.sameBlock 1 3 258,.sameBlock 1 3 264,.sameBlock 1 3 272,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 516,.sameBlock 2 3 20,.sameBlock 2 3 34,.sameBlock 2 3 48,.sameBlock 2 3 66,.sameBlock 2 3 68]
private theorem FourOnePin13pass468 : chunk FourOnePin13.db FourOnePin13Pins 468 FourOnePin13t468 = true := by decide +kernel
theorem FourOnePin13Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 486 :=
  appendChunk h hs (FourOnePin13Prefix468 h hs) FourOnePin13pass468
private def FourOnePin13t486 : Array Tag := #[.sameBlock 2 3 80,.sameBlock 2 3 96,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260,.sameBlock 2 3 272,.sameBlock 2 3 288,.sameBlock 2 3 320,.sameBlock 2 3 520,.forbidden [(0,48),(1,257),(3,640)],.forbidden [(0,48),(2,257),(3,640)],.forbidden [(0,257),(1,48),(3,640)],.forbidden [(1,48),(2,257),(3,640)],.forbidden [(0,257),(2,48),(3,640)],.forbidden [(1,257),(2,48),(3,640)],.forbidden [(0,132),(1,258),(3,48)],.forbidden [(1,136),(2,288),(3,68)],.forbidden [(0,20),(1,288),(3,640)]]
private theorem FourOnePin13pass486 : chunk FourOnePin13.db FourOnePin13Pins 486 FourOnePin13t486 = true := by decide +kernel
theorem FourOnePin13Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 504 :=
  appendChunk h hs (FourOnePin13Prefix486 h hs) FourOnePin13pass486
private def FourOnePin13t504 : Array Tag := #[.forbidden [(0,20),(2,288),(3,640)],.forbidden [(0,288),(2,20),(3,640)],.forbidden [(1,288),(2,20),(3,640)],.forbidden [(1,384),(2,96),(3,14)],.forbidden [(0,514),(1,48),(2,260)],.forbidden [(0,514),(1,48),(3,260)],.forbidden [(0,514),(2,48),(3,260)],.forbidden [(0,514),(2,260),(3,48)],.forbidden [(0,514),(1,136),(2,320)],.forbidden [(0,514),(1,136),(3,320)],.forbidden [(0,48),(1,192),(3,257)],.forbidden [(0,48),(2,192),(3,257)],.forbidden [(0,192),(1,48),(3,257)],.forbidden [(1,48),(2,192),(3,257)],.forbidden [(0,192),(2,48),(3,257)],.forbidden [(1,192),(2,48),(3,257)],.forbidden [(0,257),(2,192),(3,48)],.forbidden [(1,257),(2,192),(3,48)]]
private theorem FourOnePin13pass504 : chunk FourOnePin13.db FourOnePin13Pins 504 FourOnePin13t504 = true := by decide +kernel
theorem FourOnePin13Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 522 :=
  appendChunk h hs (FourOnePin13Prefix504 h hs) FourOnePin13pass504
private def FourOnePin13t522 : Array Tag := #[.forbidden [(0,514),(1,160),(2,20)],.forbidden [(0,514),(1,160),(3,20)],.forbidden [(0,514),(2,160),(3,20)],.forbidden [(0,144),(1,516),(2,258)],.forbidden [(0,144),(1,516),(3,258)],.forbidden [(1,516),(2,144),(3,258)],.forbidden [(1,264),(2,132),(3,96)],.forbidden [(0,80),(1,258),(2,520)],.forbidden [(0,80),(2,520),(3,258)],.forbidden [(1,80),(2,520),(3,258)],.forbidden [(1,258),(2,520),(3,80)],.forbidden [(0,48),(1,516),(2,258)],.forbidden [(0,48),(1,516),(3,258)],.forbidden [(1,516),(2,48),(3,258)],.forbidden [(1,516),(2,258),(3,48)],.forbidden [(0,136),(1,516),(2,96)],.forbidden [(0,136),(1,516),(3,96)],.forbidden [(0,136),(2,258),(3,80)]]
private theorem FourOnePin13pass522 : chunk FourOnePin13.db FourOnePin13Pins 522 FourOnePin13t522 = true := by decide +kernel
theorem FourOnePin13Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 540 :=
  appendChunk h hs (FourOnePin13Prefix522 h hs) FourOnePin13pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
