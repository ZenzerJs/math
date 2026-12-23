import FourOnePin21G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin21t360 : Array Tag := #[.sameRow 3 68 73,.sameRow 3 68 80,.sameRow 3 68 96,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 73 96,.sameRow 3 73 129,.sameRow 3 73 136,.sameRow 3 73 192,.sameRow 3 80 96,.sameRow 3 80 144,.sameRow 3 80 192,.sameRow 3 96 160,.sameRow 3 96 192,.sameRow 3 129 132,.sameRow 3 129 136,.sameRow 3 129 144,.sameRow 3 129 160]
private theorem FourOnePin21pass360 : chunk FourOnePin21.db FourOnePin21Pins 360 FourOnePin21t360 = true := by decide +kernel
theorem FourOnePin21Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 378 :=
  appendChunk h hs (FourOnePin21Prefix360 h hs) FourOnePin21pass360
private def FourOnePin21t378 : Array Tag := #[.sameRow 3 129 192,.sameRow 3 130 144,.sameRow 3 130 192,.sameRow 3 132 136,.sameRow 3 132 144,.sameRow 3 132 160,.sameRow 3 132 192,.sameRow 3 136 144,.sameRow 3 136 160,.sameRow 3 136 192,.sameRow 3 144 160,.sameRow 3 144 192,.sameRow 3 160 192,.sameRow 3 257 768,.sameRow 3 258 768,.sameRow 3 260 768,.sameRow 3 264 768,.sameRow 3 272 768]
private theorem FourOnePin21pass378 : chunk FourOnePin21.db FourOnePin21Pins 378 FourOnePin21t378 = true := by decide +kernel
theorem FourOnePin21Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 396 :=
  appendChunk h hs (FourOnePin21Prefix378 h hs) FourOnePin21pass378
private def FourOnePin21t396 : Array Tag := #[.sameRow 3 288 768,.sameRow 3 320 768,.sameRow 3 384 768,.sameRow 3 513 768,.sameRow 3 516 768,.sameRow 3 520 768,.sameRow 3 544 768,.sameRow 3 576 768,.sameBlock 0 1 40,.sameBlock 0 1 68,.sameBlock 0 1 96,.sameBlock 0 1 129,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 260]
private theorem FourOnePin21pass396 : chunk FourOnePin21.db FourOnePin21Pins 396 FourOnePin21t396 = true := by decide +kernel
theorem FourOnePin21Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 414 :=
  appendChunk h hs (FourOnePin21Prefix396 h hs) FourOnePin21pass396
private def FourOnePin21t414 : Array Tag := #[.sameBlock 0 1 264,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 514,.twoTriples 0 1 37 14,.twoTriples 0 1 37 73,.twoTriples 0 1 73 14,.twoTriples 0 1 73 37,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 40,.sameBlock 0 2 48,.sameBlock 0 2 68,.sameBlock 0 2 80,.sameBlock 0 2 96,.sameBlock 0 2 257,.sameBlock 0 2 260]
private theorem FourOnePin21pass414 : chunk FourOnePin21.db FourOnePin21Pins 414 FourOnePin21t414 = true := by decide +kernel
theorem FourOnePin21Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 432 :=
  appendChunk h hs (FourOnePin21Prefix414 h hs) FourOnePin21pass414
private def FourOnePin21t432 : Array Tag := #[.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 514,.twoTriples 0 2 37 14,.twoTriples 0 2 37 19,.twoTriples 0 2 37 73,.twoTriples 0 2 73 14,.twoTriples 0 2 73 19,.twoTriples 0 2 73 37,.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 37,.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 68,.sameBlock 0 3 80]
private theorem FourOnePin21pass432 : chunk FourOnePin21.db FourOnePin21Pins 432 FourOnePin21t432 = true := by decide +kernel
theorem FourOnePin21Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 450 :=
  appendChunk h hs (FourOnePin21Prefix432 h hs) FourOnePin21pass432
private def FourOnePin21t450 : Array Tag := #[.sameBlock 0 3 96,.sameBlock 0 3 129,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144,.sameBlock 0 3 160,.sameBlock 0 3 192,.sameBlock 0 3 514,.twoTriples 0 3 37 14,.twoTriples 0 3 37 19,.twoTriples 0 3 37 73,.twoTriples 0 3 73 14,.twoTriples 0 3 73 19,.twoTriples 0 3 73 37,.sameBlock 1 2 34,.sameBlock 1 2 40,.sameBlock 1 2 66,.sameBlock 1 2 68]
private theorem FourOnePin21pass450 : chunk FourOnePin21.db FourOnePin21Pins 450 FourOnePin21t450 = true := by decide +kernel
theorem FourOnePin21Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 468 :=
  appendChunk h hs (FourOnePin21Prefix450 h hs) FourOnePin21pass450
private def FourOnePin21t468 : Array Tag := #[.sameBlock 1 2 96,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 528,.twoTriples 1 2 14 19,.twoTriples 1 2 14 37,.twoTriples 1 2 37 14,.twoTriples 1 2 37 19,.twoTriples 1 2 37 73,.twoTriples 1 2 73 19,.twoTriples 1 2 73 37,.sameBlock 1 3 34,.sameBlock 1 3 40,.sameBlock 1 3 66]
private theorem FourOnePin21pass468 : chunk FourOnePin21.db FourOnePin21Pins 468 FourOnePin21t468 = true := by decide +kernel
theorem FourOnePin21Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 486 :=
  appendChunk h hs (FourOnePin21Prefix468 h hs) FourOnePin21pass468
private def FourOnePin21t486 : Array Tag := #[.sameBlock 1 3 68,.sameBlock 1 3 96,.sameBlock 1 3 129,.sameBlock 1 3 130,.sameBlock 1 3 132,.sameBlock 1 3 136,.sameBlock 1 3 160,.sameBlock 1 3 192,.sameBlock 1 3 528,.twoTriples 1 3 14 19,.twoTriples 1 3 14 37,.twoTriples 1 3 37 19,.twoTriples 1 3 37 73,.twoTriples 1 3 73 19,.twoTriples 1 3 73 37,.sameBlock 2 3 20,.sameBlock 2 3 34,.sameBlock 2 3 40]
private theorem FourOnePin21pass486 : chunk FourOnePin21.db FourOnePin21Pins 486 FourOnePin21t486 = true := by decide +kernel
theorem FourOnePin21Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 504 :=
  appendChunk h hs (FourOnePin21Prefix486 h hs) FourOnePin21pass486
private def FourOnePin21t504 : Array Tag := #[.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 80,.sameBlock 2 3 96,.sameBlock 2 3 640,.twoTriples 2 3 14 37,.twoTriples 2 3 19 37,.twoTriples 2 3 19 73,.twoTriples 2 3 37 19,.twoTriples 2 3 37 73,.twoTriples 2 3 73 19,.twoTriples 2 3 73 37,.forbidden [(0,48),(1,257),(2,640)],.forbidden [(0,257),(2,640),(3,48)],.forbidden [(1,257),(2,640),(3,48)],.forbidden [(0,40),(1,132),(3,768)],.forbidden [(0,132),(1,40),(3,768)],.forbidden [(0,132),(2,40),(3,768)]]
private theorem FourOnePin21pass504 : chunk FourOnePin21.db FourOnePin21Pins 504 FourOnePin21t504 = true := by decide +kernel
theorem FourOnePin21Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 522 :=
  appendChunk h hs (FourOnePin21Prefix504 h hs) FourOnePin21pass504
private def FourOnePin21t522 : Array Tag := #[.forbidden [(1,132),(2,40),(3,768)],.forbidden [(0,68),(2,288),(3,136)],.forbidden [(0,288),(1,68),(3,136)],.forbidden [(1,68),(2,288),(3,136)],.forbidden [(0,288),(2,68),(3,136)],.forbidden [(1,288),(2,68),(3,136)],.forbidden [(0,20),(1,288),(2,640)],.forbidden [(0,288),(2,640),(3,20)],.forbidden [(1,288),(2,640),(3,20)],.forbidden [(0,288),(1,14),(2,640)],.forbidden [(0,288),(2,640),(3,14)],.forbidden [(1,288),(2,640),(3,14)],.forbidden [(0,136),(1,66),(3,768)],.forbidden [(0,136),(2,66),(3,768)],.forbidden [(1,136),(2,66),(3,768)],.forbidden [(0,257),(1,14),(2,640)],.forbidden [(0,257),(2,640),(3,14)],.forbidden [(0,68),(1,136),(3,768)]]
private theorem FourOnePin21pass522 : chunk FourOnePin21.db FourOnePin21Pins 522 FourOnePin21t522 = true := by decide +kernel
theorem FourOnePin21Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 540 :=
  appendChunk h hs (FourOnePin21Prefix522 h hs) FourOnePin21pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
