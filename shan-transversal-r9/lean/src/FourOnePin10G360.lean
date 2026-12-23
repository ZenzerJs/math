import FourOnePin10G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin10t360 : Array Tag := #[.sameBlock 0 1 68,.sameBlock 0 1 96,.sameBlock 0 1 130,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 258,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.twoTriples 0 1 14 73,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 66,.sameBlock 0 2 68]
private theorem FourOnePin10pass360 : chunk FourOnePin10.db FourOnePin10Pins 360 FourOnePin10t360 = true := by decide +kernel
theorem FourOnePin10Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 378 :=
  appendChunk h hs (FourOnePin10Prefix360 h hs) FourOnePin10pass360
private def FourOnePin10t378 : Array Tag := #[.sameBlock 0 2 80,.sameBlock 0 2 130,.sameBlock 0 2 132,.sameBlock 0 2 136,.sameBlock 0 2 144,.sameBlock 0 2 192,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 320,.sameBlock 0 2 384,.twoTriples 0 2 14 73,.sameBlock 0 3 24,.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 66,.sameBlock 0 3 68]
private theorem FourOnePin10pass378 : chunk FourOnePin10.db FourOnePin10Pins 378 FourOnePin10t378 = true := by decide +kernel
theorem FourOnePin10Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 396 :=
  appendChunk h hs (FourOnePin10Prefix378 h hs) FourOnePin10pass378
private def FourOnePin10t396 : Array Tag := #[.sameBlock 0 3 80,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 320,.sameBlock 1 2 66,.sameBlock 1 2 68,.sameBlock 1 2 129,.sameBlock 1 2 130,.sameBlock 1 2 132,.sameBlock 1 2 136,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 320]
private theorem FourOnePin10pass396 : chunk FourOnePin10.db FourOnePin10Pins 396 FourOnePin10t396 = true := by decide +kernel
theorem FourOnePin10Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 414 :=
  appendChunk h hs (FourOnePin10Prefix396 h hs) FourOnePin10pass396
private def FourOnePin10t414 : Array Tag := #[.sameBlock 1 2 384,.sameBlock 1 2 528,.twoTriples 1 2 14 73,.twoTriples 1 2 37 19,.twoTriples 1 2 37 73,.twoTriples 1 2 73 19,.sameBlock 1 3 40,.sameBlock 1 3 66,.sameBlock 1 3 68,.sameBlock 1 3 73,.sameBlock 1 3 96,.sameBlock 1 3 257,.sameBlock 1 3 258,.sameBlock 1 3 260,.sameBlock 1 3 264,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 528]
private theorem FourOnePin10pass414 : chunk FourOnePin10.db FourOnePin10Pins 414 FourOnePin10t414 = true := by decide +kernel
theorem FourOnePin10Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 432 :=
  appendChunk h hs (FourOnePin10Prefix414 h hs) FourOnePin10pass414
private def FourOnePin10t432 : Array Tag := #[.twoTriples 1 3 73 14,.twoTriples 1 3 73 19,.twoTriples 1 3 73 37,.sameBlock 2 3 24,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 80,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260,.sameBlock 2 3 264,.sameBlock 2 3 272,.sameBlock 2 3 320,.sameBlock 2 3 544,.twoTriples 2 3 14 19,.twoTriples 2 3 14 73,.twoTriples 2 3 19 14,.twoTriples 2 3 73 14]
private theorem FourOnePin10pass432 : chunk FourOnePin10.db FourOnePin10Pins 432 FourOnePin10t432 = true := by decide +kernel
theorem FourOnePin10Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 450 :=
  appendChunk h hs (FourOnePin10Prefix432 h hs) FourOnePin10pass432
private def FourOnePin10t450 : Array Tag := #[.twoTriples 2 3 73 19,.twoTriples 2 3 73 37,.forbidden [(0,48),(2,257),(3,640)],.forbidden [(0,68),(2,136),(3,288)],.forbidden [(0,136),(2,68),(3,288)],.forbidden [(1,136),(2,68),(3,288)],.forbidden [(0,288),(2,136),(3,68)],.forbidden [(1,288),(2,136),(3,68)],.forbidden [(0,20),(1,288),(3,640)],.forbidden [(0,288),(2,20),(3,640)],.forbidden [(1,288),(2,20),(3,640)],.forbidden [(0,14),(1,288),(3,640)],.forbidden [(0,288),(1,14),(3,640)],.forbidden [(0,288),(2,14),(3,640)],.forbidden [(1,288),(2,14),(3,640)],.forbidden [(0,14),(1,257),(3,640)],.forbidden [(0,14),(2,257),(3,640)],.forbidden [(1,14),(2,257),(3,640)]]
private theorem FourOnePin10pass450 : chunk FourOnePin10.db FourOnePin10Pins 450 FourOnePin10t450 = true := by decide +kernel
theorem FourOnePin10Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 468 :=
  appendChunk h hs (FourOnePin10Prefix450 h hs) FourOnePin10pass450
private def FourOnePin10t468 : Array Tag := #[.forbidden [(1,257),(2,14),(3,640)],.forbidden [(0,513),(1,14),(2,384)],.forbidden [(0,513),(1,384),(2,14)],.forbidden [(0,513),(1,384),(3,14)],.forbidden [(0,513),(2,384),(3,14)],.forbidden [(0,513),(1,384),(3,48)],.forbidden [(0,513),(2,384),(3,48)],.forbidden [(0,513),(1,14),(3,80)],.forbidden [(0,513),(2,14),(3,80)],.forbidden [(0,513),(2,80),(3,14)],.forbidden [(0,513),(1,14),(2,192)],.forbidden [(0,513),(1,192),(3,14)],.forbidden [(0,513),(2,192),(3,14)],.forbidden [(0,513),(1,192),(3,48)],.forbidden [(0,513),(2,192),(3,48)],.forbidden [(0,96),(1,264),(2,132)],.forbidden [(0,132),(1,96),(2,264)],.forbidden [(0,132),(2,264),(3,96)]]
private theorem FourOnePin10pass468 : chunk FourOnePin10.db FourOnePin10Pins 468 FourOnePin10t468 = true := by decide +kernel
theorem FourOnePin10Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 486 :=
  appendChunk h hs (FourOnePin10Prefix468 h hs) FourOnePin10pass468
private def FourOnePin10t486 : Array Tag := #[.forbidden [(1,264),(2,132),(3,96)],.forbidden [(0,80),(1,136),(3,258)],.forbidden [(1,136),(2,80),(3,258)],.forbidden [(0,136),(1,258),(3,80)],.forbidden [(0,258),(1,136),(3,80)],.forbidden [(1,258),(2,136),(3,80)],.forbidden [(0,96),(1,528),(2,257)],.forbidden [(0,96),(1,528),(3,257)],.forbidden [(1,528),(2,257),(3,96)],.forbidden [(0,513),(1,288),(2,144)],.forbidden [(0,513),(2,144),(3,288)],.forbidden [(0,136),(1,528),(2,258)],.forbidden [(0,136),(1,528),(3,258)],.forbidden [(0,258),(1,528),(2,136)],.forbidden [(1,528),(2,136),(3,258)],.forbidden [(0,136),(1,260),(2,544)],.forbidden [(0,136),(2,544),(3,260)],.forbidden [(0,260),(1,136),(2,544)]]
private theorem FourOnePin10pass486 : chunk FourOnePin10.db FourOnePin10Pins 486 FourOnePin10t486 = true := by decide +kernel
theorem FourOnePin10Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 504 :=
  appendChunk h hs (FourOnePin10Prefix486 h hs) FourOnePin10pass486
private def FourOnePin10t504 : Array Tag := #[.forbidden [(1,136),(2,544),(3,260)],.forbidden [(0,513),(1,96),(2,272)],.forbidden [(0,513),(1,96),(3,272)],.forbidden [(0,513),(2,272),(3,96)],.forbidden [(0,144),(1,257),(2,544)],.forbidden [(0,144),(2,544),(3,257)],.forbidden [(0,144),(1,258),(2,544)],.forbidden [(0,144),(2,544),(3,258)],.forbidden [(0,48),(1,258),(3,640)],.forbidden [(0,48),(2,258),(3,640)],.forbidden [(0,513),(1,320),(2,144)],.forbidden [(0,513),(2,144),(3,320)],.forbidden [(0,96),(1,257),(3,640)],.forbidden [(0,96),(2,257),(3,640)],.forbidden [(1,96),(2,257),(3,640)],.forbidden [(0,48),(2,260),(3,640)],.forbidden [(0,513),(1,320),(3,48)],.forbidden [(0,513),(2,320),(3,48)]]
private theorem FourOnePin10pass504 : chunk FourOnePin10.db FourOnePin10Pins 504 FourOnePin10t504 = true := by decide +kernel
theorem FourOnePin10Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 522 :=
  appendChunk h hs (FourOnePin10Prefix504 h hs) FourOnePin10pass504
private def FourOnePin10t522 : Array Tag := #[.forbidden [(0,40),(2,384),(3,68)],.forbidden [(1,40),(2,384),(3,68)],.forbidden [(0,68),(2,384),(3,40)],.forbidden [(1,68),(2,384),(3,40)],.forbidden [(1,384),(2,68),(3,40)],.forbidden [(0,14),(1,320),(2,544)],.forbidden [(0,320),(1,14),(2,544)],.forbidden [(0,20),(1,384),(2,544)],.forbidden [(0,384),(2,544),(3,20)],.forbidden [(1,384),(2,544),(3,20)],.forbidden [(0,14),(2,272),(3,640)],.forbidden [(0,272),(1,14),(3,640)],.forbidden [(1,14),(2,272),(3,640)],.forbidden [(0,272),(2,14),(3,640)],.forbidden [(0,14),(1,384),(2,544)],.forbidden [(0,384),(1,14),(2,544)],.forbidden [(0,34),(2,272),(3,640)],.forbidden [(0,272),(1,34),(3,640)]]
private theorem FourOnePin10pass522 : chunk FourOnePin10.db FourOnePin10Pins 522 FourOnePin10t522 = true := by decide +kernel
theorem FourOnePin10Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 540 :=
  appendChunk h hs (FourOnePin10Prefix522 h hs) FourOnePin10pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
