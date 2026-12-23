import FourOnePin09G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin09t360 : Array Tag := #[.sameBlock 0 1 68,.sameBlock 0 1 96,.sameBlock 0 1 130,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 258,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.twoTriples 0 1 14 73,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 68,.sameBlock 0 2 80,.sameBlock 0 2 130,.sameBlock 0 2 132]
private theorem FourOnePin09pass360 : chunk FourOnePin09.db FourOnePin09Pins 360 FourOnePin09t360 = true := by decide +kernel
theorem FourOnePin09Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 378 :=
  appendChunk h hs (FourOnePin09Prefix360 h hs) FourOnePin09pass360
private def FourOnePin09t378 : Array Tag := #[.sameBlock 0 2 136,.sameBlock 0 2 144,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 320,.sameBlock 0 2 384,.twoTriples 0 2 14 73,.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 130,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144,.sameBlock 0 3 258]
private theorem FourOnePin09pass378 : chunk FourOnePin09.db FourOnePin09Pins 378 FourOnePin09t378 = true := by decide +kernel
theorem FourOnePin09Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 396 :=
  appendChunk h hs (FourOnePin09Prefix378 h hs) FourOnePin09pass378
private def FourOnePin09t396 : Array Tag := #[.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 384,.sameBlock 1 2 66,.sameBlock 1 2 129,.sameBlock 1 2 130,.sameBlock 1 2 132,.sameBlock 1 2 136,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 528,.sameBlock 1 3 34,.sameBlock 1 3 40]
private theorem FourOnePin09pass396 : chunk FourOnePin09.db FourOnePin09Pins 396 FourOnePin09t396 = true := by decide +kernel
theorem FourOnePin09Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 414 :=
  appendChunk h hs (FourOnePin09Prefix396 h hs) FourOnePin09pass396
private def FourOnePin09t414 : Array Tag := #[.sameBlock 1 3 129,.sameBlock 1 3 130,.sameBlock 1 3 132,.sameBlock 1 3 136,.sameBlock 1 3 160,.sameBlock 1 3 257,.sameBlock 1 3 258,.sameBlock 1 3 260,.sameBlock 1 3 264,.sameBlock 1 3 288,.sameBlock 1 3 384,.sameBlock 1 3 528,.twoTriples 1 3 37 19,.sameBlock 2 3 20,.sameBlock 2 3 24,.sameBlock 2 3 129,.sameBlock 2 3 130,.sameBlock 2 3 132]
private theorem FourOnePin09pass414 : chunk FourOnePin09.db FourOnePin09Pins 414 FourOnePin09t414 = true := by decide +kernel
theorem FourOnePin09Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 432 :=
  appendChunk h hs (FourOnePin09Prefix414 h hs) FourOnePin09pass414
private def FourOnePin09t432 : Array Tag := #[.sameBlock 2 3 136,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260,.sameBlock 2 3 264,.sameBlock 2 3 272,.sameBlock 2 3 384,.sameBlock 2 3 544,.twoTriples 2 3 19 14,.twoTriples 2 3 19 37,.forbidden [(0,48),(1,132),(2,258)],.forbidden [(0,48),(1,258),(2,132)],.forbidden [(1,132),(2,258),(3,48)],.forbidden [(1,258),(2,132),(3,48)],.forbidden [(0,68),(2,136),(3,288)],.forbidden [(0,288),(1,68),(2,136)],.forbidden [(1,68),(2,136),(3,288)],.forbidden [(0,14),(1,288),(3,576)]]
private theorem FourOnePin09pass432 : chunk FourOnePin09.db FourOnePin09Pins 432 FourOnePin09t432 = true := by decide +kernel
theorem FourOnePin09Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 450 :=
  appendChunk h hs (FourOnePin09Prefix432 h hs) FourOnePin09pass432
private def FourOnePin09t450 : Array Tag := #[.forbidden [(0,288),(2,14),(3,576)],.forbidden [(1,288),(2,14),(3,576)],.forbidden [(0,288),(2,129),(3,576)],.forbidden [(1,288),(2,129),(3,576)],.forbidden [(0,24),(1,258),(3,576)],.forbidden [(0,24),(2,258),(3,576)],.forbidden [(0,258),(2,24),(3,576)],.forbidden [(1,258),(2,24),(3,576)],.forbidden [(0,40),(1,132),(3,576)],.forbidden [(0,40),(2,132),(3,576)],.forbidden [(0,132),(1,40),(3,576)],.forbidden [(1,40),(2,132),(3,576)],.forbidden [(0,513),(1,14),(3,384)],.forbidden [(0,513),(1,384),(2,14)],.forbidden [(0,513),(2,14),(3,384)],.forbidden [(0,513),(1,384),(3,14)],.forbidden [(0,513),(2,384),(3,14)],.forbidden [(0,14),(1,384),(3,576)]]
private theorem FourOnePin09pass450 : chunk FourOnePin09.db FourOnePin09Pins 450 FourOnePin09t450 = true := by decide +kernel
theorem FourOnePin09Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 468 :=
  appendChunk h hs (FourOnePin09Prefix450 h hs) FourOnePin09pass450
private def FourOnePin09t468 : Array Tag := #[.forbidden [(0,14),(2,384),(3,576)],.forbidden [(0,384),(1,14),(3,576)],.forbidden [(1,14),(2,384),(3,576)],.forbidden [(0,384),(2,14),(3,576)],.forbidden [(0,24),(1,384),(3,576)],.forbidden [(0,24),(2,384),(3,576)],.forbidden [(0,384),(2,24),(3,576)],.forbidden [(1,384),(2,24),(3,576)],.forbidden [(0,513),(1,384),(3,48)],.forbidden [(0,513),(2,384),(3,48)],.forbidden [(0,40),(1,260),(3,576)],.forbidden [(0,40),(2,260),(3,576)],.forbidden [(0,260),(1,40),(3,576)],.forbidden [(1,40),(2,260),(3,576)],.forbidden [(0,48),(1,384),(3,576)],.forbidden [(0,48),(2,384),(3,576)],.forbidden [(0,14),(1,160),(3,576)],.forbidden [(0,160),(1,14),(3,576)]]
private theorem FourOnePin09pass468 : chunk FourOnePin09.db FourOnePin09Pins 468 FourOnePin09t468 = true := by decide +kernel
theorem FourOnePin09Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 486 :=
  appendChunk h hs (FourOnePin09Prefix468 h hs) FourOnePin09pass468
private def FourOnePin09t486 : Array Tag := #[.forbidden [(0,160),(2,14),(3,576)],.forbidden [(0,513),(1,14),(2,192)],.forbidden [(0,513),(1,192),(3,14)],.forbidden [(0,513),(2,192),(3,14)],.forbidden [(0,192),(1,257),(3,48)],.forbidden [(0,192),(2,257),(3,48)],.forbidden [(0,160),(1,260),(3,576)],.forbidden [(0,160),(2,260),(3,576)],.forbidden [(0,260),(1,160),(3,576)],.forbidden [(1,160),(2,260),(3,576)],.forbidden [(0,513),(1,192),(3,48)],.forbidden [(0,513),(2,192),(3,48)],.forbidden [(0,96),(2,264),(3,132)],.forbidden [(0,264),(1,96),(2,132)],.forbidden [(1,96),(2,132),(3,264)],.forbidden [(0,264),(1,96),(3,132)],.forbidden [(1,96),(2,264),(3,132)],.forbidden [(0,80),(1,136),(3,258)]]
private theorem FourOnePin09pass486 : chunk FourOnePin09.db FourOnePin09Pins 486 FourOnePin09t486 = true := by decide +kernel
theorem FourOnePin09Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 504 :=
  appendChunk h hs (FourOnePin09Prefix486 h hs) FourOnePin09pass486
private def FourOnePin09t504 : Array Tag := #[.forbidden [(1,136),(2,80),(3,258)],.forbidden [(1,258),(2,80),(3,136)],.forbidden [(0,96),(1,528),(2,257)],.forbidden [(0,96),(1,528),(3,257)],.forbidden [(0,513),(1,288),(2,144)],.forbidden [(0,513),(2,144),(3,288)],.forbidden [(0,513),(1,288),(3,144)],.forbidden [(0,136),(1,528),(2,258)],.forbidden [(0,136),(1,528),(3,258)],.forbidden [(0,258),(1,528),(2,136)],.forbidden [(1,528),(2,136),(3,258)],.forbidden [(0,258),(1,528),(3,136)],.forbidden [(1,528),(2,258),(3,136)],.forbidden [(0,136),(1,260),(2,544)],.forbidden [(0,136),(2,544),(3,260)],.forbidden [(0,260),(1,136),(2,544)],.forbidden [(1,136),(2,544),(3,260)],.forbidden [(0,260),(2,544),(3,136)]]
private theorem FourOnePin09pass504 : chunk FourOnePin09.db FourOnePin09Pins 504 FourOnePin09t504 = true := by decide +kernel
theorem FourOnePin09Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 522 :=
  appendChunk h hs (FourOnePin09Prefix504 h hs) FourOnePin09pass504
private def FourOnePin09t522 : Array Tag := #[.forbidden [(1,260),(2,544),(3,136)],.forbidden [(0,513),(1,96),(2,272)],.forbidden [(0,513),(1,96),(3,272)],.forbidden [(0,144),(1,257),(2,544)],.forbidden [(0,144),(2,544),(3,257)],.forbidden [(1,257),(2,544),(3,144)],.forbidden [(0,144),(1,258),(2,544)],.forbidden [(0,144),(2,544),(3,258)],.forbidden [(0,258),(2,544),(3,144)],.forbidden [(1,258),(2,544),(3,144)],.forbidden [(0,513),(1,320),(2,144)],.forbidden [(0,513),(1,320),(3,144)],.forbidden [(0,513),(2,320),(3,144)],.forbidden [(0,513),(1,320),(3,48)],.forbidden [(0,513),(2,320),(3,48)],.forbidden [(0,40),(1,68),(2,384)],.forbidden [(0,40),(2,68),(3,384)],.forbidden [(1,40),(2,68),(3,384)]]
private theorem FourOnePin09pass522 : chunk FourOnePin09.db FourOnePin09Pins 522 FourOnePin09t522 = true := by decide +kernel
theorem FourOnePin09Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 540 :=
  appendChunk h hs (FourOnePin09Prefix522 h hs) FourOnePin09pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
