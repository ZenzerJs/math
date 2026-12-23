import FourOnePin06G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin06t180 : Array Tag := #[.sameRow 3 130 258,.sameRow 3 130 384,.sameRow 3 132 384,.sameRow 3 136 144,.sameRow 3 136 264,.sameRow 3 136 384,.sameRow 3 144 272,.sameRow 3 160 288,.sameRow 3 160 384,.sameRow 3 192 576,.sameRow 3 258 384,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 260 384,.sameRow 3 264 272,.sameRow 3 264 384,.sameRow 3 288 384]
private theorem FourOnePin06pass180 : chunk FourOnePin06.db FourOnePin06Pins 180 FourOnePin06t180 = true := by decide +kernel
theorem FourOnePin06Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 198 :=
  appendChunk h hs (FourOnePin06Prefix180 h hs) FourOnePin06pass180
private def FourOnePin06t198 : Array Tag := #[.sameRow 3 320 576,.sameRow 3 516 576,.sameRow 3 520 576,.sameRow 3 528 576,.sameRow 3 576 640,.sameRow 3 576 768,.sameBlock 0 1 20,.sameBlock 0 1 24,.sameBlock 0 1 48,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 136,.sameBlock 0 1 260,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 2 20,.sameBlock 0 2 24,.sameBlock 0 2 66]
private theorem FourOnePin06pass198 : chunk FourOnePin06.db FourOnePin06Pins 198 FourOnePin06t198 = true := by decide +kernel
theorem FourOnePin06Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 216 :=
  appendChunk h hs (FourOnePin06Prefix198 h hs) FourOnePin06pass198
private def FourOnePin06t216 : Array Tag := #[.sameBlock 0 2 68,.sameBlock 0 2 80,.sameBlock 0 2 130,.sameBlock 0 2 132,.sameBlock 0 2 192,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 34,.sameBlock 0 3 48,.sameBlock 0 3 130,.sameBlock 0 3 258,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 288]
private theorem FourOnePin06pass216 : chunk FourOnePin06.db FourOnePin06Pins 216 FourOnePin06t216 = true := by decide +kernel
theorem FourOnePin06Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 234 :=
  appendChunk h hs (FourOnePin06Prefix216 h hs) FourOnePin06pass216
private def FourOnePin06t234 : Array Tag := #[.sameBlock 0 3 384,.sameBlock 1 2 20,.sameBlock 1 2 24,.sameBlock 1 2 80,.sameBlock 1 2 129,.sameBlock 1 2 132,.sameBlock 1 2 136,.sameBlock 1 2 144,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 272,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 514,.twoTriples 1 2 37 19,.sameBlock 1 3 24]
private theorem FourOnePin06pass234 : chunk FourOnePin06.db FourOnePin06Pins 234 FourOnePin06t234 = true := by decide +kernel
theorem FourOnePin06Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 252 :=
  appendChunk h hs (FourOnePin06Prefix234 h hs) FourOnePin06pass234
private def FourOnePin06t252 : Array Tag := #[.sameBlock 1 3 48,.sameBlock 1 3 129,.sameBlock 1 3 136,.sameBlock 1 3 144,.sameBlock 1 3 160,.sameBlock 1 3 257,.sameBlock 1 3 260,.sameBlock 1 3 264,.sameBlock 1 3 272,.sameBlock 1 3 384,.sameBlock 1 3 514,.sameBlock 2 3 19,.sameBlock 2 3 20,.sameBlock 2 3 24,.sameBlock 2 3 129,.sameBlock 2 3 130,.sameBlock 2 3 132,.sameBlock 2 3 136]
private theorem FourOnePin06pass252 : chunk FourOnePin06.db FourOnePin06Pins 252 FourOnePin06t252 = true := by decide +kernel
theorem FourOnePin06Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 270 :=
  appendChunk h hs (FourOnePin06Prefix252 h hs) FourOnePin06pass252
private def FourOnePin06t270 : Array Tag := #[.sameBlock 2 3 144,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 264,.sameBlock 2 3 272,.sameBlock 2 3 384,.sameBlock 2 3 544,.twoTriples 2 3 19 14,.twoTriples 2 3 19 37,.forbidden [(0,258),(1,48),(2,132)],.forbidden [(1,48),(2,258),(3,132)],.forbidden [(0,14),(1,288),(3,576)],.forbidden [(0,288),(1,129),(3,576)],.forbidden [(0,288),(2,129),(3,576)],.forbidden [(1,288),(2,129),(3,576)],.forbidden [(0,24),(2,258),(3,576)],.forbidden [(0,258),(1,24),(3,576)],.forbidden [(1,24),(2,258),(3,576)]]
private theorem FourOnePin06pass270 : chunk FourOnePin06.db FourOnePin06Pins 270 FourOnePin06t270 = true := by decide +kernel
theorem FourOnePin06Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 288 :=
  appendChunk h hs (FourOnePin06Prefix270 h hs) FourOnePin06pass270
private def FourOnePin06t288 : Array Tag := #[.forbidden [(0,258),(2,24),(3,576)],.forbidden [(0,40),(1,132),(3,576)],.forbidden [(0,40),(2,132),(3,576)],.forbidden [(1,40),(2,132),(3,576)],.forbidden [(0,513),(2,14),(3,384)],.forbidden [(0,513),(2,384),(3,14)],.forbidden [(0,14),(2,384),(3,576)],.forbidden [(0,384),(2,14),(3,576)],.forbidden [(0,48),(1,514),(2,260)],.forbidden [(0,48),(1,514),(3,260)],.forbidden [(0,260),(1,514),(3,48)],.forbidden [(1,514),(2,260),(3,48)],.forbidden [(0,24),(1,384),(3,576)],.forbidden [(0,24),(2,384),(3,576)],.forbidden [(0,384),(1,24),(3,576)],.forbidden [(1,24),(2,384),(3,576)],.forbidden [(0,384),(2,24),(3,576)],.forbidden [(0,513),(1,48),(3,384)]]
private theorem FourOnePin06pass288 : chunk FourOnePin06.db FourOnePin06Pins 288 FourOnePin06t288 = true := by decide +kernel
theorem FourOnePin06Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 306 :=
  appendChunk h hs (FourOnePin06Prefix288 h hs) FourOnePin06pass288
private def FourOnePin06t306 : Array Tag := #[.forbidden [(0,513),(1,384),(3,48)],.forbidden [(0,513),(2,384),(3,48)],.forbidden [(0,40),(1,260),(3,576)],.forbidden [(0,40),(2,260),(3,576)],.forbidden [(0,48),(1,384),(3,576)],.forbidden [(0,48),(2,384),(3,576)],.forbidden [(0,384),(1,48),(3,576)],.forbidden [(1,48),(2,384),(3,576)],.forbidden [(0,320),(1,514),(2,136)],.forbidden [(0,320),(1,514),(3,136)],.forbidden [(1,514),(2,320),(3,136)],.forbidden [(0,513),(2,192),(3,14)],.forbidden [(0,48),(2,192),(3,257)],.forbidden [(0,160),(1,260),(3,576)],.forbidden [(0,260),(1,160),(3,576)],.forbidden [(1,160),(2,260),(3,576)],.forbidden [(0,20),(1,514),(3,160)],.forbidden [(0,160),(1,514),(2,20)]]
private theorem FourOnePin06pass306 : chunk FourOnePin06.db FourOnePin06Pins 306 FourOnePin06t306 = true := by decide +kernel
theorem FourOnePin06Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 324 :=
  appendChunk h hs (FourOnePin06Prefix306 h hs) FourOnePin06pass306
private def FourOnePin06t324 : Array Tag := #[.forbidden [(1,514),(2,20),(3,160)],.forbidden [(0,513),(1,48),(2,192)],.forbidden [(0,513),(1,192),(3,48)],.forbidden [(0,513),(2,192),(3,48)],.forbidden [(0,136),(1,80),(3,258)],.forbidden [(0,258),(1,80),(3,136)],.forbidden [(0,144),(1,514),(2,264)],.forbidden [(0,144),(1,514),(3,264)],.forbidden [(0,264),(1,514),(2,144)],.forbidden [(1,514),(2,144),(3,264)],.forbidden [(0,264),(1,514),(3,144)],.forbidden [(1,514),(2,264),(3,144)],.forbidden [(0,132),(1,514),(3,288)],.forbidden [(0,288),(1,514),(2,132)],.forbidden [(1,514),(2,132),(3,288)],.forbidden [(0,288),(1,514),(3,132)],.forbidden [(0,144),(1,514),(3,288)],.forbidden [(0,288),(1,514),(2,144)]]
private theorem FourOnePin06pass324 : chunk FourOnePin06.db FourOnePin06Pins 324 FourOnePin06t324 = true := by decide +kernel
theorem FourOnePin06Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 342 :=
  appendChunk h hs (FourOnePin06Prefix324 h hs) FourOnePin06pass324
private def FourOnePin06t342 : Array Tag := #[.forbidden [(1,514),(2,144),(3,288)],.forbidden [(0,288),(1,514),(3,144)],.forbidden [(0,513),(1,144),(3,288)],.forbidden [(0,513),(1,288),(2,144)],.forbidden [(0,513),(1,288),(3,144)],.forbidden [(0,136),(1,260),(2,544)],.forbidden [(0,136),(2,544),(3,260)],.forbidden [(0,260),(1,136),(2,544)],.forbidden [(1,136),(2,544),(3,260)],.forbidden [(0,260),(2,544),(3,136)],.forbidden [(1,260),(2,544),(3,136)],.forbidden [(0,513),(1,96),(2,272)],.forbidden [(0,513),(1,96),(3,272)],.forbidden [(0,132),(1,514),(2,272)],.forbidden [(0,132),(1,514),(3,272)],.forbidden [(0,272),(1,514),(2,132)],.forbidden [(1,514),(2,132),(3,272)],.forbidden [(0,272),(1,514),(3,132)]]
private theorem FourOnePin06pass342 : chunk FourOnePin06.db FourOnePin06Pins 342 FourOnePin06t342 = true := by decide +kernel
theorem FourOnePin06Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin06Pins,chosen rs p) : Prefix (actual rs) FourOnePin06.db 360 :=
  appendChunk h hs (FourOnePin06Prefix342 h hs) FourOnePin06pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
