import FourOnePin07G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin07t360 : Array Tag := #[.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 68,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 66]
private theorem FourOnePin07pass360 : chunk FourOnePin07.db FourOnePin07Pins 360 FourOnePin07t360 = true := by decide +kernel
theorem FourOnePin07Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 378 :=
  appendChunk h hs (FourOnePin07Prefix360 h hs) FourOnePin07pass360
private def FourOnePin07t378 : Array Tag := #[.sameBlock 0 2 68,.sameBlock 0 2 80,.sameBlock 0 2 130,.sameBlock 0 2 132,.sameBlock 0 2 136,.sameBlock 0 2 144,.sameBlock 0 2 192,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 320,.sameBlock 0 2 384,.twoTriples 0 2 14 19,.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 40,.sameBlock 0 3 48]
private theorem FourOnePin07pass378 : chunk FourOnePin07.db FourOnePin07Pins 378 FourOnePin07t378 = true := by decide +kernel
theorem FourOnePin07Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 396 :=
  appendChunk h hs (FourOnePin07Prefix378 h hs) FourOnePin07pass378
private def FourOnePin07t396 : Array Tag := #[.sameBlock 0 3 66,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 258,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 320,.twoTriples 0 3 14 19,.sameBlock 1 2 20,.sameBlock 1 2 24,.sameBlock 1 2 68,.sameBlock 1 2 80,.sameBlock 1 2 129,.sameBlock 1 2 132,.sameBlock 1 2 136]
private theorem FourOnePin07pass396 : chunk FourOnePin07.db FourOnePin07Pins 396 FourOnePin07t396 = true := by decide +kernel
theorem FourOnePin07Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 414 :=
  appendChunk h hs (FourOnePin07Prefix396 h hs) FourOnePin07pass396
private def FourOnePin07t414 : Array Tag := #[.sameBlock 1 2 144,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 272,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 514,.twoTriples 1 2 37 19,.twoTriples 1 2 37 73,.twoTriples 1 2 73 19,.sameBlock 1 3 20,.sameBlock 1 3 24,.sameBlock 1 3 40,.sameBlock 1 3 48,.sameBlock 1 3 68,.sameBlock 1 3 80]
private theorem FourOnePin07pass414 : chunk FourOnePin07.db FourOnePin07Pins 414 FourOnePin07t414 = true := by decide +kernel
theorem FourOnePin07Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 432 :=
  appendChunk h hs (FourOnePin07Prefix414 h hs) FourOnePin07pass414
private def FourOnePin07t432 : Array Tag := #[.sameBlock 1 3 96,.sameBlock 1 3 257,.sameBlock 1 3 260,.sameBlock 1 3 264,.sameBlock 1 3 272,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 514,.twoTriples 1 3 37 19,.twoTriples 1 3 73 19,.sameBlock 2 3 19,.sameBlock 2 3 20,.sameBlock 2 3 24,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 80,.sameBlock 2 3 257,.sameBlock 2 3 258]
private theorem FourOnePin07pass432 : chunk FourOnePin07.db FourOnePin07Pins 432 FourOnePin07t432 = true := by decide +kernel
theorem FourOnePin07Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 450 :=
  appendChunk h hs (FourOnePin07Prefix432 h hs) FourOnePin07pass432
private def FourOnePin07t450 : Array Tag := #[.sameBlock 2 3 260,.sameBlock 2 3 264,.sameBlock 2 3 272,.sameBlock 2 3 320,.sameBlock 2 3 544,.twoTriples 2 3 19 14,.twoTriples 2 3 73 19,.twoTriples 2 3 73 37,.forbidden [(0,48),(1,257),(3,640)],.forbidden [(0,48),(2,257),(3,640)],.forbidden [(1,48),(2,257),(3,640)],.forbidden [(0,132),(1,48),(2,258)],.forbidden [(1,48),(2,132),(3,258)],.forbidden [(0,68),(2,136),(3,288)],.forbidden [(1,68),(2,136),(3,288)],.forbidden [(0,136),(2,68),(3,288)],.forbidden [(1,136),(2,68),(3,288)],.forbidden [(0,288),(2,136),(3,68)]]
private theorem FourOnePin07pass450 : chunk FourOnePin07.db FourOnePin07Pins 450 FourOnePin07t450 = true := by decide +kernel
theorem FourOnePin07Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 468 :=
  appendChunk h hs (FourOnePin07Prefix450 h hs) FourOnePin07pass450
private def FourOnePin07t468 : Array Tag := #[.forbidden [(1,288),(2,136),(3,68)],.forbidden [(0,20),(1,288),(3,640)],.forbidden [(0,288),(1,20),(3,640)],.forbidden [(0,288),(2,20),(3,640)],.forbidden [(1,288),(2,20),(3,640)],.forbidden [(0,14),(1,288),(3,640)],.forbidden [(0,288),(2,14),(3,640)],.forbidden [(1,288),(2,14),(3,640)],.forbidden [(0,14),(2,257),(3,640)],.forbidden [(0,513),(1,384),(3,14)],.forbidden [(0,513),(2,384),(3,14)],.forbidden [(0,48),(1,514),(2,260)],.forbidden [(0,48),(1,514),(3,260)],.forbidden [(0,260),(1,514),(3,48)],.forbidden [(1,514),(2,260),(3,48)],.forbidden [(1,96),(2,14),(3,257)],.forbidden [(0,513),(1,48),(2,384)],.forbidden [(0,513),(1,384),(3,48)]]
private theorem FourOnePin07pass468 : chunk FourOnePin07.db FourOnePin07Pins 468 FourOnePin07t468 = true := by decide +kernel
theorem FourOnePin07Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 486 :=
  appendChunk h hs (FourOnePin07Prefix468 h hs) FourOnePin07pass468
private def FourOnePin07t486 : Array Tag := #[.forbidden [(0,513),(2,384),(3,48)],.forbidden [(0,513),(1,80),(2,14)],.forbidden [(0,513),(1,80),(3,14)],.forbidden [(0,136),(1,514),(2,320)],.forbidden [(0,136),(1,514),(3,320)],.forbidden [(0,320),(1,514),(2,136)],.forbidden [(1,514),(2,136),(3,320)],.forbidden [(0,513),(1,192),(2,14)],.forbidden [(0,513),(1,192),(3,14)],.forbidden [(0,48),(2,192),(3,257)],.forbidden [(0,192),(2,257),(3,48)],.forbidden [(0,160),(2,14),(3,257)],.forbidden [(1,160),(2,257),(3,14)],.forbidden [(0,160),(1,514),(2,20)],.forbidden [(0,160),(1,514),(3,20)],.forbidden [(0,513),(1,48),(2,192)],.forbidden [(0,513),(1,192),(3,48)],.forbidden [(0,513),(2,192),(3,48)]]
private theorem FourOnePin07pass486 : chunk FourOnePin07.db FourOnePin07Pins 486 FourOnePin07t486 = true := by decide +kernel
theorem FourOnePin07Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 504 :=
  appendChunk h hs (FourOnePin07Prefix486 h hs) FourOnePin07pass486
private def FourOnePin07t504 : Array Tag := #[.forbidden [(1,96),(2,132),(3,264)],.forbidden [(0,132),(2,264),(3,96)],.forbidden [(0,264),(2,132),(3,96)],.forbidden [(0,80),(1,136),(3,258)],.forbidden [(0,136),(1,80),(2,258)],.forbidden [(0,136),(1,80),(3,258)],.forbidden [(1,80),(2,136),(3,258)],.forbidden [(1,136),(2,80),(3,258)],.forbidden [(1,136),(2,258),(3,80)],.forbidden [(0,258),(2,136),(3,80)],.forbidden [(0,144),(1,514),(2,264)],.forbidden [(0,144),(1,514),(3,264)],.forbidden [(0,264),(1,514),(2,144)],.forbidden [(1,514),(2,144),(3,264)],.forbidden [(0,132),(1,514),(3,288)],.forbidden [(0,288),(1,514),(2,132)],.forbidden [(1,514),(2,132),(3,288)],.forbidden [(0,144),(1,514),(3,288)]]
private theorem FourOnePin07pass504 : chunk FourOnePin07.db FourOnePin07Pins 504 FourOnePin07t504 = true := by decide +kernel
theorem FourOnePin07Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 522 :=
  appendChunk h hs (FourOnePin07Prefix504 h hs) FourOnePin07pass504
private def FourOnePin07t522 : Array Tag := #[.forbidden [(0,288),(1,514),(2,144)],.forbidden [(1,514),(2,144),(3,288)],.forbidden [(0,513),(1,144),(3,288)],.forbidden [(0,513),(1,288),(2,144)],.forbidden [(0,513),(2,144),(3,288)],.forbidden [(0,136),(1,260),(2,544)],.forbidden [(0,136),(2,544),(3,260)],.forbidden [(0,260),(1,136),(2,544)],.forbidden [(1,136),(2,544),(3,260)],.forbidden [(0,513),(1,96),(3,272)],.forbidden [(0,513),(1,272),(3,96)],.forbidden [(0,513),(2,272),(3,96)],.forbidden [(0,132),(1,514),(2,272)],.forbidden [(0,132),(1,514),(3,272)],.forbidden [(0,272),(1,514),(2,132)],.forbidden [(1,514),(2,132),(3,272)],.forbidden [(0,144),(1,257),(2,544)],.forbidden [(0,144),(2,544),(3,257)]]
private theorem FourOnePin07pass522 : chunk FourOnePin07.db FourOnePin07Pins 522 FourOnePin07t522 = true := by decide +kernel
theorem FourOnePin07Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 540 :=
  appendChunk h hs (FourOnePin07Prefix522 h hs) FourOnePin07pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
