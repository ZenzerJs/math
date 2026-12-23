import FourOnePin15G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin15t180 : Array Tag := #[.sameRow 3 132 160,.sameRow 3 132 260,.sameRow 3 136 264,.sameRow 3 136 384,.sameRow 3 144 160,.sameRow 3 144 272,.sameRow 3 192 576,.sameRow 3 257 288,.sameRow 3 257 384,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 264 384,.sameRow 3 320 576,.sameRow 3 513 576,.sameRow 3 520 576,.sameRow 3 544 576,.sameRow 3 576 640,.sameRow 3 576 768]
private theorem FourOnePin15pass180 : chunk FourOnePin15.db FourOnePin15Pins 180 FourOnePin15t180 = true := by decide +kernel
theorem FourOnePin15Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 198 :=
  appendChunk h hs (FourOnePin15Prefix180 h hs) FourOnePin15pass180
private def FourOnePin15t198 : Array Tag := #[.sameBlock 0 1 40,.sameBlock 0 1 96,.sameBlock 0 1 129,.sameBlock 0 1 136,.sameBlock 0 1 257,.sameBlock 0 1 264,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 514,.sameBlock 0 2 40,.sameBlock 0 2 129,.sameBlock 0 2 136,.sameBlock 0 2 192,.sameBlock 0 2 257,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 320,.sameBlock 0 2 384]
private theorem FourOnePin15pass198 : chunk FourOnePin15.db FourOnePin15Pins 198 FourOnePin15t198 = true := by decide +kernel
theorem FourOnePin15Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 216 :=
  appendChunk h hs (FourOnePin15Prefix198 h hs) FourOnePin15pass198
private def FourOnePin15t216 : Array Tag := #[.sameBlock 0 2 514,.twoTriples 0 2 73 37,.sameBlock 0 3 40,.sameBlock 0 3 129,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144,.sameBlock 0 3 257,.sameBlock 0 3 260,.sameBlock 0 3 384,.sameBlock 0 3 514,.sameBlock 1 2 34,.sameBlock 1 2 96,.sameBlock 1 2 129,.sameBlock 1 2 130,.sameBlock 1 2 136,.sameBlock 1 2 160,.sameBlock 1 2 192]
private theorem FourOnePin15pass216 : chunk FourOnePin15.db FourOnePin15Pins 216 FourOnePin15t216 = true := by decide +kernel
theorem FourOnePin15Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 234 :=
  appendChunk h hs (FourOnePin15Prefix216 h hs) FourOnePin15pass216
private def FourOnePin15t234 : Array Tag := #[.sameBlock 1 2 257,.sameBlock 1 2 264,.sameBlock 1 2 288,.sameBlock 1 2 384,.sameBlock 1 2 516,.twoTriples 1 2 73 37,.sameBlock 1 3 34,.sameBlock 1 3 40,.sameBlock 1 3 129,.sameBlock 1 3 130,.sameBlock 1 3 136,.sameBlock 1 3 160,.sameBlock 1 3 257,.sameBlock 1 3 258,.sameBlock 1 3 264,.sameBlock 1 3 288,.sameBlock 1 3 384,.sameBlock 1 3 516]
private theorem FourOnePin15pass234 : chunk FourOnePin15.db FourOnePin15Pins 234 FourOnePin15t234 = true := by decide +kernel
theorem FourOnePin15Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 252 :=
  appendChunk h hs (FourOnePin15Prefix234 h hs) FourOnePin15pass234
private def FourOnePin15t252 : Array Tag := #[.sameBlock 2 3 34,.sameBlock 2 3 40,.sameBlock 2 3 129,.sameBlock 2 3 130,.sameBlock 2 3 132,.sameBlock 2 3 136,.sameBlock 2 3 160,.sameBlock 2 3 257,.sameBlock 2 3 264,.sameBlock 2 3 288,.sameBlock 2 3 384,.sameBlock 2 3 528,.forbidden [(0,48),(1,258),(2,132)],.forbidden [(0,68),(1,136),(3,288)],.forbidden [(1,136),(2,68),(3,288)],.forbidden [(0,129),(1,288),(3,576)],.forbidden [(0,129),(2,288),(3,576)],.forbidden [(0,288),(1,129),(3,576)]]
private theorem FourOnePin15pass252 : chunk FourOnePin15.db FourOnePin15Pins 252 FourOnePin15t252 = true := by decide +kernel
theorem FourOnePin15Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 270 :=
  appendChunk h hs (FourOnePin15Prefix252 h hs) FourOnePin15pass252
private def FourOnePin15t270 : Array Tag := #[.forbidden [(1,129),(2,288),(3,576)],.forbidden [(0,288),(2,129),(3,576)],.forbidden [(1,288),(2,129),(3,576)],.forbidden [(0,40),(2,132),(3,576)],.forbidden [(0,132),(1,40),(3,576)],.forbidden [(1,40),(2,132),(3,576)],.forbidden [(0,132),(2,40),(3,576)],.forbidden [(0,384),(2,14),(3,576)],.forbidden [(0,514),(1,48),(2,260)],.forbidden [(0,514),(1,48),(3,260)],.forbidden [(0,514),(2,260),(3,48)],.forbidden [(0,384),(1,24),(3,576)],.forbidden [(0,40),(2,260),(3,576)],.forbidden [(0,260),(1,40),(3,576)],.forbidden [(1,40),(2,260),(3,576)],.forbidden [(0,260),(2,40),(3,576)],.forbidden [(0,48),(1,384),(3,576)],.forbidden [(0,48),(2,384),(3,576)]]
private theorem FourOnePin15pass270 : chunk FourOnePin15.db FourOnePin15Pins 270 FourOnePin15t270 = true := by decide +kernel
theorem FourOnePin15Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 288 :=
  appendChunk h hs (FourOnePin15Prefix270 h hs) FourOnePin15pass270
private def FourOnePin15t288 : Array Tag := #[.forbidden [(0,384),(1,48),(3,576)],.forbidden [(1,48),(2,384),(3,576)],.forbidden [(0,514),(1,136),(2,320)],.forbidden [(0,514),(1,320),(2,136)],.forbidden [(0,514),(1,320),(3,136)],.forbidden [(0,514),(2,320),(3,136)],.forbidden [(0,160),(2,14),(3,576)],.forbidden [(1,160),(2,14),(3,576)],.forbidden [(0,192),(2,257),(3,48)],.forbidden [(0,257),(1,192),(3,48)],.forbidden [(1,192),(2,257),(3,48)],.forbidden [(0,257),(2,192),(3,48)],.forbidden [(0,160),(2,260),(3,576)],.forbidden [(0,260),(1,160),(3,576)],.forbidden [(1,160),(2,260),(3,576)],.forbidden [(0,260),(2,160),(3,576)],.forbidden [(0,514),(2,160),(3,20)],.forbidden [(0,144),(1,516),(3,258)]]
private theorem FourOnePin15pass288 : chunk FourOnePin15.db FourOnePin15Pins 288 FourOnePin15t288 = true := by decide +kernel
theorem FourOnePin15Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 306 :=
  appendChunk h hs (FourOnePin15Prefix288 h hs) FourOnePin15pass288
private def FourOnePin15t306 : Array Tag := #[.forbidden [(1,516),(2,258),(3,144)],.forbidden [(0,264),(1,96),(2,132)],.forbidden [(0,264),(1,96),(3,132)],.forbidden [(1,264),(2,96),(3,132)],.forbidden [(1,516),(2,258),(3,48)],.forbidden [(0,96),(1,516),(2,136)],.forbidden [(0,96),(1,516),(3,136)],.forbidden [(0,136),(1,516),(2,96)],.forbidden [(1,516),(2,96),(3,136)],.forbidden [(0,514),(1,144),(2,264)],.forbidden [(0,514),(1,264),(3,144)],.forbidden [(0,514),(2,264),(3,144)],.forbidden [(0,514),(1,288),(2,132)],.forbidden [(0,514),(2,132),(3,288)],.forbidden [(0,514),(1,288),(3,132)],.forbidden [(0,514),(2,288),(3,132)],.forbidden [(0,257),(1,96),(2,528)],.forbidden [(1,96),(2,528),(3,257)]]
private theorem FourOnePin15pass306 : chunk FourOnePin15.db FourOnePin15Pins 306 FourOnePin15t306 = true := by decide +kernel
theorem FourOnePin15Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 324 :=
  appendChunk h hs (FourOnePin15Prefix306 h hs) FourOnePin15pass306
private def FourOnePin15t324 : Array Tag := #[.forbidden [(0,514),(1,144),(2,288)],.forbidden [(0,514),(1,288),(3,144)],.forbidden [(0,514),(2,288),(3,144)],.forbidden [(0,136),(1,258),(2,528)],.forbidden [(0,136),(2,528),(3,258)],.forbidden [(1,136),(2,528),(3,258)],.forbidden [(1,258),(2,528),(3,136)],.forbidden [(0,514),(1,272),(2,132)],.forbidden [(0,514),(2,132),(3,272)],.forbidden [(0,514),(1,272),(3,132)],.forbidden [(0,514),(1,144),(2,320)],.forbidden [(0,514),(1,320),(3,144)],.forbidden [(0,514),(2,320),(3,144)],.forbidden [(0,272),(2,14),(3,576)],.forbidden [(1,48),(2,320),(3,129)],.forbidden [(0,320),(1,129),(3,48)],.forbidden [(1,129),(2,320),(3,48)],.forbidden [(1,320),(2,129),(3,48)]]
private theorem FourOnePin15pass324 : chunk FourOnePin15.db FourOnePin15Pins 324 FourOnePin15t324 = true := by decide +kernel
theorem FourOnePin15Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 342 :=
  appendChunk h hs (FourOnePin15Prefix324 h hs) FourOnePin15pass324
private def FourOnePin15t342 : Array Tag := #[.forbidden [(1,129),(2,14),(3,576)],.forbidden [(0,48),(2,129),(3,576)],.forbidden [(0,129),(1,48),(3,576)],.forbidden [(0,192),(1,288),(2,528)],.forbidden [(0,192),(2,528),(3,288)],.forbidden [(0,288),(1,192),(2,528)],.forbidden [(1,192),(2,528),(3,288)],.forbidden [(0,384),(2,528),(3,14)],.forbidden [(0,192),(1,516),(2,288)],.forbidden [(0,192),(1,516),(3,288)],.forbidden [(0,288),(1,516),(2,192)],.forbidden [(1,516),(2,192),(3,288)],.forbidden [(0,48),(1,516),(3,384)],.forbidden [(0,384),(1,516),(3,48)],.forbidden [(1,516),(2,384),(3,48)],.forbidden [(0,40),(1,516),(2,192)],.forbidden [(0,192),(1,516),(2,40)],.forbidden [(0,192),(1,516),(3,40)]]
private theorem FourOnePin15pass342 : chunk FourOnePin15.db FourOnePin15Pins 342 FourOnePin15t342 = true := by decide +kernel
theorem FourOnePin15Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin15Pins,chosen rs p) : Prefix (actual rs) FourOnePin15.db 360 :=
  appendChunk h hs (FourOnePin15Prefix342 h hs) FourOnePin15pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
