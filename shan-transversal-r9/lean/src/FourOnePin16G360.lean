import FourOnePin16G180

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin16t360 : Array Tag := #[.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 96,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 514,.twoTriples 0 1 37 19,.twoTriples 0 1 37 73,.twoTriples 0 1 73 19,.sameBlock 0 2 37]
private theorem FourOnePin16pass360 : chunk FourOnePin16.db FourOnePin16Pins 360 FourOnePin16t360 = true := by decide +kernel
theorem FourOnePin16Prefix378 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 378 :=
  appendChunk h hs (FourOnePin16Prefix360 h hs) FourOnePin16pass360
private def FourOnePin16t378 : Array Tag := #[.sameBlock 0 2 40,.sameBlock 0 2 96,.sameBlock 0 2 129,.sameBlock 0 2 132,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 257,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 2 514,.twoTriples 0 2 37 73,.twoTriples 0 2 73 37,.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 37]
private theorem FourOnePin16pass378 : chunk FourOnePin16.db FourOnePin16Pins 378 FourOnePin16t378 = true := by decide +kernel
theorem FourOnePin16Prefix396 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 396 :=
  appendChunk h hs (FourOnePin16Prefix378 h hs) FourOnePin16pass378
private def FourOnePin16t396 : Array Tag := #[.sameBlock 0 3 40,.sameBlock 0 3 48,.sameBlock 0 3 68,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 257,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 320,.sameBlock 0 3 514,.twoTriples 0 3 37 14,.twoTriples 0 3 37 19,.twoTriples 0 3 37 73,.twoTriples 0 3 73 19,.twoTriples 0 3 73 37,.sameBlock 1 2 34]
private theorem FourOnePin16pass396 : chunk FourOnePin16.db FourOnePin16Pins 396 FourOnePin16t396 = true := by decide +kernel
theorem FourOnePin16Prefix414 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 414 :=
  appendChunk h hs (FourOnePin16Prefix396 h hs) FourOnePin16pass396
private def FourOnePin16t414 : Array Tag := #[.sameBlock 1 2 40,.sameBlock 1 2 66,.sameBlock 1 2 96,.sameBlock 1 2 129,.sameBlock 1 2 130,.sameBlock 1 2 160,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 264,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 516,.twoTriples 1 2 19 14,.twoTriples 1 2 19 37,.twoTriples 1 2 19 73,.twoTriples 1 2 73 37]
private theorem FourOnePin16pass414 : chunk FourOnePin16.db FourOnePin16Pins 414 FourOnePin16t414 = true := by decide +kernel
theorem FourOnePin16Prefix432 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 432 :=
  appendChunk h hs (FourOnePin16Prefix414 h hs) FourOnePin16pass414
private def FourOnePin16t432 : Array Tag := #[.sameBlock 1 3 34,.sameBlock 1 3 40,.sameBlock 1 3 48,.sameBlock 1 3 66,.sameBlock 1 3 73,.sameBlock 1 3 80,.sameBlock 1 3 96,.sameBlock 1 3 257,.sameBlock 1 3 258,.sameBlock 1 3 264,.sameBlock 1 3 272,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 516,.twoTriples 1 3 19 73,.twoTriples 1 3 73 19,.twoTriples 1 3 73 37,.sameBlock 2 3 34]
private theorem FourOnePin16pass432 : chunk FourOnePin16.db FourOnePin16Pins 432 FourOnePin16t432 = true := by decide +kernel
theorem FourOnePin16Prefix450 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 450 :=
  appendChunk h hs (FourOnePin16Prefix432 h hs) FourOnePin16pass432
private def FourOnePin16t450 : Array Tag := #[.sameBlock 2 3 37,.sameBlock 2 3 40,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 73,.sameBlock 2 3 96,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260,.sameBlock 2 3 264,.sameBlock 2 3 288,.sameBlock 2 3 320,.sameBlock 2 3 528,.twoTriples 2 3 14 19,.twoTriples 2 3 37 73,.twoTriples 2 3 73 19,.forbidden [(0,48),(1,257),(3,640)],.forbidden [(0,48),(2,257),(3,640)]]
private theorem FourOnePin16pass450 : chunk FourOnePin16.db FourOnePin16Pins 450 FourOnePin16t450 = true := by decide +kernel
theorem FourOnePin16Prefix468 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 468 :=
  appendChunk h hs (FourOnePin16Prefix450 h hs) FourOnePin16pass450
private def FourOnePin16t468 : Array Tag := #[.forbidden [(0,257),(1,48),(3,640)],.forbidden [(1,48),(2,257),(3,640)],.forbidden [(1,48),(2,132),(3,258)],.forbidden [(0,132),(1,258),(3,48)],.forbidden [(0,68),(1,136),(3,288)],.forbidden [(1,136),(2,68),(3,288)],.forbidden [(0,136),(1,288),(3,68)],.forbidden [(0,136),(2,288),(3,68)],.forbidden [(0,288),(1,136),(3,68)],.forbidden [(1,136),(2,288),(3,68)],.forbidden [(1,288),(2,136),(3,68)],.forbidden [(0,20),(2,288),(3,640)],.forbidden [(0,288),(2,14),(3,640)],.forbidden [(1,288),(2,14),(3,640)],.forbidden [(1,257),(2,14),(3,640)],.forbidden [(0,514),(1,48),(2,260)],.forbidden [(0,514),(1,48),(3,260)],.forbidden [(0,514),(2,260),(3,48)]]
private theorem FourOnePin16pass468 : chunk FourOnePin16.db FourOnePin16Pins 468 FourOnePin16t468 = true := by decide +kernel
theorem FourOnePin16Prefix486 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 486 :=
  appendChunk h hs (FourOnePin16Prefix468 h hs) FourOnePin16pass468
private def FourOnePin16t486 : Array Tag := #[.forbidden [(0,514),(1,136),(2,320)],.forbidden [(0,514),(1,136),(3,320)],.forbidden [(0,514),(1,320),(2,136)],.forbidden [(0,514),(2,136),(3,320)],.forbidden [(0,48),(2,192),(3,257)],.forbidden [(0,257),(2,192),(3,48)],.forbidden [(0,514),(2,160),(3,20)],.forbidden [(0,144),(1,516),(2,258)],.forbidden [(0,144),(1,516),(3,258)],.forbidden [(0,132),(1,96),(2,264)],.forbidden [(0,132),(1,96),(3,264)],.forbidden [(1,96),(2,132),(3,264)],.forbidden [(0,132),(1,264),(3,96)],.forbidden [(1,264),(2,132),(3,96)],.forbidden [(0,48),(1,516),(2,258)],.forbidden [(0,48),(1,516),(3,258)],.forbidden [(1,516),(2,258),(3,48)],.forbidden [(0,96),(1,516),(2,136)]]
private theorem FourOnePin16pass486 : chunk FourOnePin16.db FourOnePin16Pins 486 FourOnePin16t486 = true := by decide +kernel
theorem FourOnePin16Prefix504 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 504 :=
  appendChunk h hs (FourOnePin16Prefix486 h hs) FourOnePin16pass486
private def FourOnePin16t504 : Array Tag := #[.forbidden [(0,136),(1,516),(2,96)],.forbidden [(0,136),(1,516),(3,96)],.forbidden [(1,516),(2,136),(3,96)],.forbidden [(0,136),(2,258),(3,80)],.forbidden [(0,514),(1,144),(2,264)],.forbidden [(0,514),(1,144),(3,264)],.forbidden [(0,514),(1,288),(2,132)],.forbidden [(0,514),(2,132),(3,288)],.forbidden [(0,96),(1,257),(2,528)],.forbidden [(0,96),(2,528),(3,257)],.forbidden [(0,257),(1,96),(2,528)],.forbidden [(1,96),(2,528),(3,257)],.forbidden [(0,257),(2,528),(3,96)],.forbidden [(1,257),(2,528),(3,96)],.forbidden [(0,514),(1,144),(2,288)],.forbidden [(0,514),(1,144),(3,288)],.forbidden [(0,136),(1,258),(2,528)],.forbidden [(0,136),(2,528),(3,258)]]
private theorem FourOnePin16pass504 : chunk FourOnePin16.db FourOnePin16Pins 504 FourOnePin16t504 = true := by decide +kernel
theorem FourOnePin16Prefix522 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 522 :=
  appendChunk h hs (FourOnePin16Prefix504 h hs) FourOnePin16pass504
private def FourOnePin16t522 : Array Tag := #[.forbidden [(1,136),(2,528),(3,258)],.forbidden [(0,514),(1,272),(2,132)],.forbidden [(0,514),(2,132),(3,272)],.forbidden [(0,514),(1,144),(2,320)],.forbidden [(0,514),(1,144),(3,320)],.forbidden [(0,48),(1,258),(3,640)],.forbidden [(1,48),(2,258),(3,640)],.forbidden [(0,96),(2,257),(3,640)],.forbidden [(1,96),(2,257),(3,640)],.forbidden [(0,257),(2,96),(3,640)],.forbidden [(1,257),(2,96),(3,640)],.forbidden [(0,48),(2,260),(3,640)],.forbidden [(0,260),(1,48),(3,640)],.forbidden [(0,40),(1,384),(3,68)],.forbidden [(0,68),(1,40),(2,384)],.forbidden [(0,384),(1,40),(3,68)],.forbidden [(1,40),(2,384),(3,68)],.forbidden [(1,384),(2,40),(3,68)]]
private theorem FourOnePin16pass522 : chunk FourOnePin16.db FourOnePin16Pins 522 FourOnePin16t522 = true := by decide +kernel
theorem FourOnePin16Prefix540 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 540 :=
  appendChunk h hs (FourOnePin16Prefix522 h hs) FourOnePin16pass522
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
