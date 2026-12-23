import FourOnePin25G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin25t360 : Array Tag := #[.sameRow 3 130 136,.sameRow 3 130 144,.sameRow 3 130 160,.sameRow 3 130 192,.sameRow 3 132 136,.sameRow 3 132 192,.sameRow 3 136 160,.sameRow 3 136 192,.sameRow 3 160 192,.sameRow 3 257 768,.sameRow 3 258 768,.sameRow 3 260 768,.sameRow 3 264 768,.sameRow 3 272 768,.sameRow 3 288 768,.sameRow 3 320 768,.sameRow 3 384 768,.sameRow 3 513 768]
private theorem FourOnePin25pass360 : chunk FourOnePin25.db FourOnePin25Pins 360 FourOnePin25t360 = true := by decide +kernel
theorem FourOnePin25Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 378 :=
  appendChunk h hs (FourOnePin25Prefix360 h hs) FourOnePin25pass360
private def FourOnePin25t378 : Array Tag := #[.sameRow 3 514 768,.sameRow 3 516 768,.sameRow 3 520 768,.sameRow 3 576 768,.sameBlock 0 1 14,.sameBlock 0 1 66,.sameBlock 0 1 68,.sameBlock 0 1 129,.sameBlock 0 1 130,.sameBlock 0 1 136,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 258,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 528]
private theorem FourOnePin25pass378 : chunk FourOnePin25.db FourOnePin25Pins 378 FourOnePin25t378 = true := by decide +kernel
theorem FourOnePin25Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 396 :=
  appendChunk h hs (FourOnePin25Prefix378 h hs) FourOnePin25pass378
private def FourOnePin25t396 : Array Tag := #[.twoTriples 0 1 14 19,.twoTriples 0 1 14 73,.twoTriples 0 1 37 19,.twoTriples 0 1 37 73,.twoTriples 0 1 73 14,.twoTriples 0 1 73 19,.sameBlock 0 2 34,.sameBlock 0 2 40,.sameBlock 0 2 66,.sameBlock 0 2 68,.sameBlock 0 2 96,.sameBlock 0 2 257,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 528]
private theorem FourOnePin25pass396 : chunk FourOnePin25.db FourOnePin25Pins 396 FourOnePin25t396 = true := by decide +kernel
theorem FourOnePin25Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 414 :=
  appendChunk h hs (FourOnePin25Prefix396 h hs) FourOnePin25pass396
private def FourOnePin25t414 : Array Tag := #[.twoTriples 0 2 14 19,.twoTriples 0 2 14 73,.twoTriples 0 2 37 73,.twoTriples 0 2 73 37,.sameBlock 0 3 40,.sameBlock 0 3 66,.sameBlock 0 3 68,.sameBlock 0 3 96,.sameBlock 0 3 129,.sameBlock 0 3 130,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 160,.sameBlock 0 3 192,.sameBlock 0 3 528,.twoTriples 0 3 14 37,.twoTriples 0 3 14 73,.twoTriples 0 3 73 19]
private theorem FourOnePin25pass414 : chunk FourOnePin25.db FourOnePin25Pins 414 FourOnePin25t414 = true := by decide +kernel
theorem FourOnePin25Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 432 :=
  appendChunk h hs (FourOnePin25Prefix414 h hs) FourOnePin25pass414
private def FourOnePin25t432 : Array Tag := #[.twoTriples 0 3 73 37,.sameBlock 1 2 19,.sameBlock 1 2 20,.sameBlock 1 2 24,.sameBlock 1 2 66,.sameBlock 1 2 68,.sameBlock 1 2 80,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 320,.sameBlock 1 2 544,.twoTriples 1 2 14 37,.twoTriples 1 2 14 73,.twoTriples 1 2 19 73,.twoTriples 1 2 73 19,.twoTriples 1 2 73 37]
private theorem FourOnePin25pass432 : chunk FourOnePin25.db FourOnePin25Pins 432 FourOnePin25t432 = true := by decide +kernel
theorem FourOnePin25Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 450 :=
  appendChunk h hs (FourOnePin25Prefix432 h hs) FourOnePin25pass432
private def FourOnePin25t450 : Array Tag := #[.sameBlock 1 3 19,.sameBlock 1 3 20,.sameBlock 1 3 24,.sameBlock 1 3 66,.sameBlock 1 3 68,.sameBlock 1 3 80,.sameBlock 1 3 129,.sameBlock 1 3 130,.sameBlock 1 3 132,.sameBlock 1 3 136,.sameBlock 1 3 144,.sameBlock 1 3 192,.sameBlock 1 3 544,.twoTriples 1 3 14 37,.twoTriples 1 3 19 14,.twoTriples 1 3 19 37,.twoTriples 1 3 19 73,.twoTriples 1 3 73 19]
private theorem FourOnePin25pass450 : chunk FourOnePin25.db FourOnePin25Pins 450 FourOnePin25t450 = true := by decide +kernel
theorem FourOnePin25Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 468 :=
  appendChunk h hs (FourOnePin25Prefix450 h hs) FourOnePin25pass450
private def FourOnePin25t468 : Array Tag := #[.twoTriples 1 3 73 37,.sameBlock 2 3 24,.sameBlock 2 3 40,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 80,.sameBlock 2 3 96,.sameBlock 2 3 640,.twoTriples 2 3 14 37,.twoTriples 2 3 73 14,.twoTriples 2 3 73 19,.twoTriples 2 3 73 37,.forbidden [(0,257),(2,640),(3,48)],.forbidden [(1,257),(2,640),(3,48)],.forbidden [(0,40),(1,132),(3,768)],.forbidden [(0,132),(2,40),(3,768)],.forbidden [(1,68),(2,288),(3,136)],.forbidden [(1,136),(2,288),(3,68)]]
private theorem FourOnePin25pass468 : chunk FourOnePin25.db FourOnePin25Pins 468 FourOnePin25t468 = true := by decide +kernel
theorem FourOnePin25Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 486 :=
  appendChunk h hs (FourOnePin25Prefix468 h hs) FourOnePin25pass468
private def FourOnePin25t486 : Array Tag := #[.forbidden [(0,288),(1,20),(2,640)],.forbidden [(0,288),(2,640),(3,20)],.forbidden [(0,288),(1,14),(2,640)],.forbidden [(0,288),(2,640),(3,14)],.forbidden [(0,66),(1,136),(3,768)],.forbidden [(0,136),(1,66),(3,768)],.forbidden [(0,136),(2,66),(3,768)],.forbidden [(1,136),(2,66),(3,768)],.forbidden [(0,14),(1,257),(2,640)],.forbidden [(0,257),(1,14),(2,640)],.forbidden [(0,257),(2,640),(3,14)],.forbidden [(1,257),(2,640),(3,14)],.forbidden [(0,68),(1,136),(3,768)],.forbidden [(0,136),(1,68),(3,768)],.forbidden [(0,136),(2,68),(3,768)],.forbidden [(1,136),(2,68),(3,768)],.forbidden [(0,34),(1,132),(3,768)],.forbidden [(0,132),(2,34),(3,768)]]
private theorem FourOnePin25pass486 : chunk FourOnePin25.db FourOnePin25Pins 486 FourOnePin25t486 = true := by decide +kernel
theorem FourOnePin25Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 504 :=
  appendChunk h hs (FourOnePin25Prefix486 h hs) FourOnePin25pass486
private def FourOnePin25t504 : Array Tag := #[.forbidden [(0,384),(1,14),(2,96)],.forbidden [(0,136),(1,80),(3,768)],.forbidden [(0,136),(2,80),(3,768)],.forbidden [(1,136),(2,80),(3,768)],.forbidden [(0,130),(1,20),(3,768)],.forbidden [(0,130),(2,20),(3,768)],.forbidden [(1,130),(2,20),(3,768)],.forbidden [(0,96),(1,136),(3,768)],.forbidden [(0,136),(2,96),(3,768)],.forbidden [(1,136),(2,96),(3,768)],.forbidden [(0,130),(1,80),(3,768)],.forbidden [(0,130),(2,80),(3,768)],.forbidden [(0,257),(1,192),(2,48)],.forbidden [(0,160),(2,20),(3,768)],.forbidden [(0,192),(1,24),(3,768)],.forbidden [(0,192),(2,24),(3,768)],.forbidden [(1,192),(2,24),(3,768)],.forbidden [(1,132),(2,264),(3,96)]]
private theorem FourOnePin25pass504 : chunk FourOnePin25.db FourOnePin25Pins 504 FourOnePin25t504 = true := by decide +kernel
theorem FourOnePin25Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 522 :=
  appendChunk h hs (FourOnePin25Prefix504 h hs) FourOnePin25pass504
private def FourOnePin25t522 : Array Tag := #[.forbidden [(0,258),(2,80),(3,136)],.forbidden [(0,136),(2,258),(3,80)],.forbidden [(0,528),(1,257),(2,96)],.forbidden [(0,528),(1,257),(3,96)],.forbidden [(0,528),(2,257),(3,96)],.forbidden [(0,528),(1,136),(2,258)],.forbidden [(0,528),(1,258),(3,136)],.forbidden [(0,528),(2,258),(3,136)],.forbidden [(0,136),(1,544),(2,260)],.forbidden [(0,260),(1,544),(3,136)],.forbidden [(1,544),(2,260),(3,136)],.forbidden [(0,257),(1,544),(3,144)],.forbidden [(1,544),(2,257),(3,144)],.forbidden [(0,258),(1,544),(3,144)],.forbidden [(1,544),(2,258),(3,144)],.forbidden [(0,258),(2,640),(3,48)],.forbidden [(1,258),(2,640),(3,48)],.forbidden [(0,96),(1,257),(2,640)]]
private theorem FourOnePin25pass522 : chunk FourOnePin25.db FourOnePin25Pins 522 FourOnePin25t522 = true := by decide +kernel
theorem FourOnePin25Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 540 :=
  appendChunk h hs (FourOnePin25Prefix522 h hs) FourOnePin25pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
