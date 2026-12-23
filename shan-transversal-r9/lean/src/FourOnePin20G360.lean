import FourOnePin20G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin20t360 : Array Tag := #[.sameRow 3 257 288,.sameRow 3 257 320,.sameRow 3 258 260,.sameRow 3 258 320,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 260 320,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320,.sameRow 3 272 288,.sameRow 3 272 320,.sameRow 3 288 320,.sameRow 3 384 640,.sameRow 3 513 640,.sameRow 3 516 640,.sameRow 3 520 640]
private theorem FourOnePin20pass360 : chunk FourOnePin20.db FourOnePin20Pins 360 FourOnePin20t360 = true := by decide +kernel
theorem FourOnePin20Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 378 :=
  appendChunk h hs (FourOnePin20Prefix360 h hs) FourOnePin20pass360
private def FourOnePin20t378 : Array Tag := #[.sameRow 3 576 640,.sameRow 3 640 768,.sameBlock 0 1 40,.sameBlock 0 1 68,.sameBlock 0 1 96,.sameBlock 0 1 129,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 260,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 514,.twoTriples 0 1 37 14,.twoTriples 0 1 37 73]
private theorem FourOnePin20pass378 : chunk FourOnePin20.db FourOnePin20Pins 378 FourOnePin20t378 = true := by decide +kernel
theorem FourOnePin20Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 396 :=
  appendChunk h hs (FourOnePin20Prefix378 h hs) FourOnePin20pass378
private def FourOnePin20t396 : Array Tag := #[.twoTriples 0 1 73 14,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 68,.sameBlock 0 2 80,.sameBlock 0 2 129,.sameBlock 0 2 132,.sameBlock 0 2 136,.sameBlock 0 2 144,.sameBlock 0 2 192,.sameBlock 0 2 257,.sameBlock 0 2 272,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 2 514,.twoTriples 0 2 37 73,.twoTriples 0 2 73 19,.sameBlock 0 3 24]
private theorem FourOnePin20pass396 : chunk FourOnePin20.db FourOnePin20Pins 396 FourOnePin20t396 = true := by decide +kernel
theorem FourOnePin20Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 414 :=
  appendChunk h hs (FourOnePin20Prefix396 h hs) FourOnePin20pass396
private def FourOnePin20t414 : Array Tag := #[.sameBlock 0 3 40,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 257,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 320,.sameBlock 0 3 514,.twoTriples 0 3 37 14,.twoTriples 0 3 37 73,.twoTriples 0 3 73 14,.twoTriples 0 3 73 19,.sameBlock 1 2 66,.sameBlock 1 2 68,.sameBlock 1 2 130]
private theorem FourOnePin20pass414 : chunk FourOnePin20.db FourOnePin20Pins 414 FourOnePin20t414 = true := by decide +kernel
theorem FourOnePin20Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 432 :=
  appendChunk h hs (FourOnePin20Prefix414 h hs) FourOnePin20pass414
private def FourOnePin20t432 : Array Tag := #[.sameBlock 1 2 132,.sameBlock 1 2 136,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 528,.twoTriples 1 2 14 73,.twoTriples 1 2 37 19,.twoTriples 1 2 37 73,.twoTriples 1 2 73 19,.sameBlock 1 3 37,.sameBlock 1 3 40,.sameBlock 1 3 66,.sameBlock 1 3 68]
private theorem FourOnePin20pass432 : chunk FourOnePin20.db FourOnePin20Pins 432 FourOnePin20t432 = true := by decide +kernel
theorem FourOnePin20Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 450 :=
  appendChunk h hs (FourOnePin20Prefix432 h hs) FourOnePin20pass432
private def FourOnePin20t450 : Array Tag := #[.sameBlock 1 3 73,.sameBlock 1 3 96,.sameBlock 1 3 257,.sameBlock 1 3 258,.sameBlock 1 3 260,.sameBlock 1 3 264,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 528,.twoTriples 1 3 14 19,.twoTriples 1 3 37 19,.twoTriples 1 3 73 14,.twoTriples 1 3 73 19,.twoTriples 1 3 73 37,.sameBlock 2 3 24,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 80]
private theorem FourOnePin20pass450 : chunk FourOnePin20.db FourOnePin20Pins 450 FourOnePin20t450 = true := by decide +kernel
theorem FourOnePin20Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 468 :=
  appendChunk h hs (FourOnePin20Prefix450 h hs) FourOnePin20pass450
private def FourOnePin20t468 : Array Tag := #[.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260,.sameBlock 2 3 264,.sameBlock 2 3 272,.sameBlock 2 3 320,.sameBlock 2 3 544,.twoTriples 2 3 19 14,.twoTriples 2 3 19 73,.twoTriples 2 3 73 14,.twoTriples 2 3 73 19,.twoTriples 2 3 73 37,.forbidden [(0,48),(1,257),(3,640)],.forbidden [(0,48),(2,257),(3,640)],.forbidden [(0,68),(2,136),(3,288)],.forbidden [(0,288),(1,68),(2,136)],.forbidden [(1,68),(2,136),(3,288)],.forbidden [(0,136),(2,68),(3,288)]]
private theorem FourOnePin20pass468 : chunk FourOnePin20.db FourOnePin20Pins 468 FourOnePin20t468 = true := by decide +kernel
theorem FourOnePin20Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 486 :=
  appendChunk h hs (FourOnePin20Prefix468 h hs) FourOnePin20pass468
private def FourOnePin20t486 : Array Tag := #[.forbidden [(1,136),(2,68),(3,288)],.forbidden [(1,288),(2,136),(3,68)],.forbidden [(0,288),(2,20),(3,640)],.forbidden [(1,288),(2,20),(3,640)],.forbidden [(0,288),(2,14),(3,640)],.forbidden [(1,288),(2,14),(3,640)],.forbidden [(1,14),(2,257),(3,640)],.forbidden [(0,257),(2,14),(3,640)],.forbidden [(0,514),(1,260),(3,48)],.forbidden [(0,514),(2,260),(3,48)],.forbidden [(0,514),(1,136),(2,320)],.forbidden [(0,514),(1,136),(3,320)],.forbidden [(0,514),(1,320),(2,136)],.forbidden [(0,514),(2,136),(3,320)],.forbidden [(1,192),(2,257),(3,48)],.forbidden [(1,257),(2,192),(3,48)],.forbidden [(0,514),(1,160),(2,20)],.forbidden [(0,514),(1,160),(3,20)]]
private theorem FourOnePin20pass486 : chunk FourOnePin20.db FourOnePin20Pins 486 FourOnePin20t486 = true := by decide +kernel
theorem FourOnePin20Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 504 :=
  appendChunk h hs (FourOnePin20Prefix486 h hs) FourOnePin20pass486
private def FourOnePin20t504 : Array Tag := #[.forbidden [(0,96),(2,132),(3,264)],.forbidden [(0,264),(1,96),(2,132)],.forbidden [(1,96),(2,132),(3,264)],.forbidden [(0,132),(2,264),(3,96)],.forbidden [(1,264),(2,132),(3,96)],.forbidden [(0,136),(1,258),(3,80)],.forbidden [(0,514),(1,264),(2,144)],.forbidden [(0,514),(2,144),(3,264)],.forbidden [(0,514),(1,132),(3,288)],.forbidden [(0,514),(1,288),(2,132)],.forbidden [(0,514),(2,132),(3,288)],.forbidden [(0,96),(1,528),(2,257)],.forbidden [(0,96),(1,528),(3,257)],.forbidden [(0,257),(1,528),(3,96)],.forbidden [(1,528),(2,257),(3,96)],.forbidden [(0,514),(1,288),(2,144)],.forbidden [(0,514),(2,144),(3,288)],.forbidden [(0,136),(1,528),(2,258)]]
private theorem FourOnePin20pass504 : chunk FourOnePin20.db FourOnePin20Pins 504 FourOnePin20t504 = true := by decide +kernel
theorem FourOnePin20Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 522 :=
  appendChunk h hs (FourOnePin20Prefix504 h hs) FourOnePin20pass504
private def FourOnePin20t522 : Array Tag := #[.forbidden [(0,136),(1,528),(3,258)],.forbidden [(1,528),(2,136),(3,258)],.forbidden [(0,136),(1,260),(2,544)],.forbidden [(0,136),(2,544),(3,260)],.forbidden [(0,260),(1,136),(2,544)],.forbidden [(1,136),(2,544),(3,260)],.forbidden [(0,514),(1,132),(2,272)],.forbidden [(0,514),(1,132),(3,272)],.forbidden [(0,514),(2,132),(3,272)],.forbidden [(0,144),(1,257),(2,544)],.forbidden [(0,144),(2,544),(3,257)],.forbidden [(0,144),(1,258),(2,544)],.forbidden [(0,144),(2,544),(3,258)],.forbidden [(0,514),(1,320),(2,144)],.forbidden [(0,514),(2,144),(3,320)],.forbidden [(0,48),(1,258),(3,640)],.forbidden [(0,48),(2,258),(3,640)],.forbidden [(0,96),(1,257),(3,640)]]
private theorem FourOnePin20pass522 : chunk FourOnePin20.db FourOnePin20Pins 522 FourOnePin20t522 = true := by decide +kernel
theorem FourOnePin20Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 540 :=
  appendChunk h hs (FourOnePin20Prefix522 h hs) FourOnePin20pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
