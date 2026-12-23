import FourOnePin23G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin23t360 : Array Tag := #[.sameRow 3 66 80,.sameRow 3 66 130,.sameRow 3 66 192,.sameRow 3 68 73,.sameRow 3 68 80,.sameRow 3 68 96,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 73 80,.sameRow 3 73 129,.sameRow 3 73 136,.sameRow 3 73 192,.sameRow 3 80 144,.sameRow 3 80 192,.sameRow 3 96 160,.sameRow 3 96 192,.sameRow 3 129 136,.sameRow 3 129 160]
private theorem FourOnePin23pass360 : chunk FourOnePin23.db FourOnePin23Pins 360 FourOnePin23t360 = true := by decide +kernel
theorem FourOnePin23Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 378 :=
  appendChunk h hs (FourOnePin23Prefix360 h hs) FourOnePin23pass360
private def FourOnePin23t378 : Array Tag := #[.sameRow 3 129 192,.sameRow 3 130 136,.sameRow 3 130 144,.sameRow 3 130 192,.sameRow 3 132 136,.sameRow 3 132 144,.sameRow 3 132 192,.sameRow 3 136 160,.sameRow 3 136 192,.sameRow 3 144 192,.sameRow 3 160 192,.sameRow 3 257 768,.sameRow 3 258 768,.sameRow 3 260 768,.sameRow 3 264 768,.sameRow 3 272 768,.sameRow 3 288 768,.sameRow 3 320 768]
private theorem FourOnePin23pass378 : chunk FourOnePin23.db FourOnePin23Pins 378 FourOnePin23t378 = true := by decide +kernel
theorem FourOnePin23Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 396 :=
  appendChunk h hs (FourOnePin23Prefix378 h hs) FourOnePin23pass378
private def FourOnePin23t396 : Array Tag := #[.sameRow 3 384 768,.sameRow 3 513 768,.sameRow 3 516 768,.sameRow 3 520 768,.sameRow 3 528 768,.sameRow 3 576 768,.sameBlock 0 1 20,.sameBlock 0 1 24,.sameBlock 0 1 68,.sameBlock 0 1 129,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 272]
private theorem FourOnePin23pass396 : chunk FourOnePin23.db FourOnePin23Pins 396 FourOnePin23t396 = true := by decide +kernel
theorem FourOnePin23Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 414 :=
  appendChunk h hs (FourOnePin23Prefix396 h hs) FourOnePin23pass396
private def FourOnePin23t414 : Array Tag := #[.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 514,.twoTriples 0 1 37 19,.twoTriples 0 1 37 73,.twoTriples 0 1 73 14,.twoTriples 0 1 73 19,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 37,.sameBlock 0 2 48,.sameBlock 0 2 68,.sameBlock 0 2 73,.sameBlock 0 2 80,.sameBlock 0 2 96,.sameBlock 0 2 257,.sameBlock 0 2 260,.sameBlock 0 2 264]
private theorem FourOnePin23pass414 : chunk FourOnePin23.db FourOnePin23Pins 414 FourOnePin23t414 = true := by decide +kernel
theorem FourOnePin23Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 432 :=
  appendChunk h hs (FourOnePin23Prefix414 h hs) FourOnePin23pass414
private def FourOnePin23t432 : Array Tag := #[.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 514,.twoTriples 0 2 37 19,.twoTriples 0 2 73 14,.twoTriples 0 2 73 19,.twoTriples 0 2 73 37,.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 129,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144]
private theorem FourOnePin23pass432 : chunk FourOnePin23.db FourOnePin23Pins 432 FourOnePin23t432 = true := by decide +kernel
theorem FourOnePin23Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 450 :=
  appendChunk h hs (FourOnePin23Prefix432 h hs) FourOnePin23pass432
private def FourOnePin23t450 : Array Tag := #[.sameBlock 0 3 160,.sameBlock 0 3 192,.sameBlock 0 3 514,.twoTriples 0 3 37 19,.twoTriples 0 3 73 14,.twoTriples 0 3 73 19,.twoTriples 0 3 73 37,.sameBlock 1 2 19,.sameBlock 1 2 20,.sameBlock 1 2 24,.sameBlock 1 2 66,.sameBlock 1 2 68,.sameBlock 1 2 80,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 272]
private theorem FourOnePin23pass450 : chunk FourOnePin23.db FourOnePin23Pins 450 FourOnePin23t450 = true := by decide +kernel
theorem FourOnePin23Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 468 :=
  appendChunk h hs (FourOnePin23Prefix450 h hs) FourOnePin23pass450
private def FourOnePin23t468 : Array Tag := #[.sameBlock 1 2 320,.sameBlock 1 2 544,.twoTriples 1 2 14 19,.twoTriples 1 2 19 14,.twoTriples 1 2 19 37,.twoTriples 1 2 19 73,.twoTriples 1 2 73 19,.twoTriples 1 2 73 37,.sameBlock 1 3 19,.sameBlock 1 3 20,.sameBlock 1 3 24,.sameBlock 1 3 66,.sameBlock 1 3 68,.sameBlock 1 3 80,.sameBlock 1 3 129,.sameBlock 1 3 130,.sameBlock 1 3 132,.sameBlock 1 3 144]
private theorem FourOnePin23pass468 : chunk FourOnePin23.db FourOnePin23Pins 468 FourOnePin23t468 = true := by decide +kernel
theorem FourOnePin23Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 486 :=
  appendChunk h hs (FourOnePin23Prefix468 h hs) FourOnePin23pass468
private def FourOnePin23t486 : Array Tag := #[.sameBlock 1 3 192,.sameBlock 1 3 544,.twoTriples 1 3 14 19,.twoTriples 1 3 19 37,.twoTriples 1 3 19 73,.twoTriples 1 3 73 19,.twoTriples 1 3 73 37,.sameBlock 2 3 19,.sameBlock 2 3 20,.sameBlock 2 3 24,.sameBlock 2 3 40,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 80,.sameBlock 2 3 640,.twoTriples 2 3 14 19,.twoTriples 2 3 19 14,.twoTriples 2 3 19 37]
private theorem FourOnePin23pass486 : chunk FourOnePin23.db FourOnePin23Pins 486 FourOnePin23t486 = true := by decide +kernel
theorem FourOnePin23Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 504 :=
  appendChunk h hs (FourOnePin23Prefix486 h hs) FourOnePin23pass486
private def FourOnePin23t504 : Array Tag := #[.twoTriples 2 3 19 73,.twoTriples 2 3 37 73,.twoTriples 2 3 73 19,.twoTriples 2 3 73 37,.forbidden [(0,48),(1,257),(2,640)],.forbidden [(0,257),(2,640),(3,48)],.forbidden [(1,257),(2,640),(3,48)],.forbidden [(0,48),(1,258),(3,132)],.forbidden [(0,40),(1,132),(3,768)],.forbidden [(0,132),(2,40),(3,768)],.forbidden [(1,132),(2,40),(3,768)],.forbidden [(1,68),(2,288),(3,136)],.forbidden [(0,288),(2,68),(3,136)],.forbidden [(1,136),(2,288),(3,68)],.forbidden [(0,288),(1,20),(2,640)],.forbidden [(0,288),(2,640),(3,20)],.forbidden [(0,288),(1,14),(2,640)],.forbidden [(0,288),(2,640),(3,14)]]
private theorem FourOnePin23pass504 : chunk FourOnePin23.db FourOnePin23Pins 504 FourOnePin23t504 = true := by decide +kernel
theorem FourOnePin23Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 522 :=
  appendChunk h hs (FourOnePin23Prefix504 h hs) FourOnePin23pass504
private def FourOnePin23t522 : Array Tag := #[.forbidden [(0,136),(1,66),(3,768)],.forbidden [(0,136),(2,66),(3,768)],.forbidden [(1,136),(2,66),(3,768)],.forbidden [(0,257),(1,14),(2,640)],.forbidden [(1,257),(2,640),(3,14)],.forbidden [(0,68),(1,136),(3,768)],.forbidden [(0,136),(1,68),(3,768)],.forbidden [(0,136),(2,68),(3,768)],.forbidden [(1,136),(2,68),(3,768)],.forbidden [(0,132),(2,34),(3,768)],.forbidden [(1,132),(2,34),(3,768)],.forbidden [(0,80),(1,136),(3,768)],.forbidden [(0,136),(1,80),(3,768)],.forbidden [(0,136),(2,80),(3,768)],.forbidden [(1,136),(2,80),(3,768)],.forbidden [(0,20),(1,130),(3,768)],.forbidden [(1,130),(2,20),(3,768)],.forbidden [(0,96),(1,136),(3,768)]]
private theorem FourOnePin23pass522 : chunk FourOnePin23.db FourOnePin23Pins 522 FourOnePin23t522 = true := by decide +kernel
theorem FourOnePin23Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 540 :=
  appendChunk h hs (FourOnePin23Prefix522 h hs) FourOnePin23pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
