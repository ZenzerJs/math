import FourPaschPin04G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin04t180 : Array Tag := #[.sameRow 3 33 129,.sameRow 3 33 257,.sameRow 3 42 130,.sameRow 3 42 258,.sameRow 3 42 264,.sameRow 3 42 288,.sameRow 3 52 272,.sameRow 3 52 288,.sameRow 3 65 576,.sameRow 3 68 576,.sameRow 3 72 576,.sameRow 3 96 576,.sameRow 3 129 257,.sameRow 3 130 258,.sameRow 3 136 160,.sameRow 3 136 264,.sameRow 3 144 272,.sameRow 3 192 576]
private theorem FourPaschPin04pass180 : chunk FourPaschPin04.db FourPaschPin04Pins 180 FourPaschPin04t180 = true := by decide +kernel
theorem FourPaschPin04Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 198 :=
  appendChunk h hs (FourPaschPin04Prefix180 h hs) FourPaschPin04pass180
private def FourPaschPin04t198 : Array Tag := #[.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 264 272,.sameRow 3 320 576,.sameRow 3 516 576,.sameRow 3 520 576,.sameRow 3 544 576,.sameRow 3 576 640,.sameRow 3 576 768,.sameBlock 0 1 12,.sameBlock 0 1 80,.sameBlock 0 1 132,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288]
private theorem FourPaschPin04pass198 : chunk FourPaschPin04.db FourPaschPin04Pins 198 FourPaschPin04t198 = true := by decide +kernel
theorem FourPaschPin04Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 216 :=
  appendChunk h hs (FourPaschPin04Prefix198 h hs) FourPaschPin04pass198
private def FourPaschPin04t216 : Array Tag := #[.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 513,.sameBlock 0 2 12,.sameBlock 0 2 66,.sameBlock 0 2 130,.sameBlock 0 2 132,.sameBlock 0 2 136,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 2 513,.sameBlock 0 3 12]
private theorem FourPaschPin04pass216 : chunk FourPaschPin04.db FourPaschPin04Pins 216 FourPaschPin04t216 = true := by decide +kernel
theorem FourPaschPin04Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 234 :=
  appendChunk h hs (FourPaschPin04Prefix216 h hs) FourPaschPin04pass216
private def FourPaschPin04t234 : Array Tag := #[.sameBlock 0 3 130,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144,.sameBlock 0 3 160,.sameBlock 0 3 258,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 384,.sameBlock 0 3 513,.sameBlock 1 2 12,.sameBlock 1 2 33,.sameBlock 1 2 65,.sameBlock 1 2 96,.sameBlock 1 2 160,.sameBlock 1 2 192]
private theorem FourPaschPin04pass234 : chunk FourPaschPin04.db FourPaschPin04Pins 234 FourPaschPin04t234 = true := by decide +kernel
theorem FourPaschPin04Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 252 :=
  appendChunk h hs (FourPaschPin04Prefix234 h hs) FourPaschPin04pass234
private def FourPaschPin04t252 : Array Tag := #[.sameBlock 1 2 257,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 3 12,.sameBlock 1 3 33,.sameBlock 1 3 129,.sameBlock 1 3 144,.sameBlock 1 3 160,.sameBlock 1 3 257,.sameBlock 1 3 264,.sameBlock 1 3 272,.sameBlock 1 3 288,.sameBlock 2 3 12,.sameBlock 2 3 33,.sameBlock 2 3 129]
private theorem FourPaschPin04pass252 : chunk FourPaschPin04.db FourPaschPin04Pins 252 FourPaschPin04t252 = true := by decide +kernel
theorem FourPaschPin04Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 270 :=
  appendChunk h hs (FourPaschPin04Prefix252 h hs) FourPaschPin04pass252
private def FourPaschPin04t270 : Array Tag := #[.sameBlock 2 3 130,.sameBlock 2 3 132,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260,.sameBlock 2 3 264,.sameBlock 2 3 288,.forbidden [(0,320),(2,528),(3,7)],.forbidden [(0,288),(2,528),(3,7)],.forbidden [(1,288),(2,528),(3,7)],.forbidden [(0,72),(1,288),(2,528)],.forbidden [(0,288),(1,72),(2,528)],.forbidden [(0,320),(1,129),(2,528)],.forbidden [(0,320),(2,528),(3,129)],.forbidden [(1,320),(2,528),(3,129)],.forbidden [(0,272),(2,72),(3,160)],.forbidden [(1,272),(2,72),(3,160)],.forbidden [(0,513),(1,320),(3,144)]]
private theorem FourPaschPin04pass270 : chunk FourPaschPin04.db FourPaschPin04Pins 270 FourPaschPin04t270 = true := by decide +kernel
theorem FourPaschPin04Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 288 :=
  appendChunk h hs (FourPaschPin04Prefix270 h hs) FourPaschPin04pass270
private def FourPaschPin04t288 : Array Tag := #[.forbidden [(0,513),(2,320),(3,144)],.forbidden [(0,144),(2,65),(3,260)],.forbidden [(0,260),(2,65),(3,144)],.forbidden [(0,513),(1,72),(2,130)],.forbidden [(0,513),(2,72),(3,130)],.forbidden [(0,513),(1,320),(2,130)],.forbidden [(0,513),(1,320),(3,130)],.forbidden [(0,513),(2,320),(3,130)],.forbidden [(0,72),(1,514),(3,257)],.forbidden [(1,514),(2,72),(3,257)],.forbidden [(0,144),(1,260),(3,576)],.forbidden [(0,144),(2,260),(3,576)],.forbidden [(0,260),(1,144),(3,576)],.forbidden [(0,272),(2,7),(3,576)],.forbidden [(1,272),(2,7),(3,576)],.forbidden [(0,144),(1,264),(3,576)],.forbidden [(0,144),(2,264),(3,576)],.forbidden [(0,264),(1,129),(3,576)]]
private theorem FourPaschPin04pass288 : chunk FourPaschPin04.db FourPaschPin04Pins 288 FourPaschPin04t288 = true := by decide +kernel
theorem FourPaschPin04Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 306 :=
  appendChunk h hs (FourPaschPin04Prefix288 h hs) FourPaschPin04pass288
private def FourPaschPin04t306 : Array Tag := #[.forbidden [(1,129),(2,264),(3,576)],.forbidden [(0,264),(2,129),(3,576)],.forbidden [(1,264),(2,129),(3,576)],.forbidden [(0,144),(1,288),(3,576)],.forbidden [(0,144),(2,288),(3,576)],.forbidden [(0,288),(1,144),(3,576)],.forbidden [(1,144),(2,288),(3,576)],.forbidden [(0,288),(2,7),(3,576)],.forbidden [(1,288),(2,7),(3,576)],.forbidden [(0,80),(2,384),(3,7)],.forbidden [(0,384),(2,528),(3,7)],.forbidden [(1,384),(2,528),(3,7)],.forbidden [(0,160),(2,7),(3,576)],.forbidden [(0,160),(2,528),(3,7)],.forbidden [(0,144),(1,257),(3,576)],.forbidden [(0,144),(2,257),(3,576)],.forbidden [(1,144),(2,257),(3,576)],.forbidden [(0,160),(1,72),(2,528)]]
private theorem FourPaschPin04pass306 : chunk FourPaschPin04.db FourPaschPin04Pins 306 FourPaschPin04t306 = true := by decide +kernel
theorem FourPaschPin04Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 324 :=
  appendChunk h hs (FourPaschPin04Prefix306 h hs) FourPaschPin04pass306
private def FourPaschPin04t324 : Array Tag := #[.forbidden [(0,132),(1,257),(3,576)],.forbidden [(0,132),(2,257),(3,576)],.forbidden [(1,132),(2,257),(3,576)],.forbidden [(1,257),(2,132),(3,576)],.forbidden [(0,160),(2,258),(3,576)],.forbidden [(0,258),(1,160),(3,576)],.forbidden [(1,160),(2,258),(3,576)],.forbidden [(0,258),(2,160),(3,576)],.forbidden [(0,72),(1,384),(2,528)],.forbidden [(0,384),(1,72),(2,528)],.forbidden [(0,72),(1,129),(3,258)],.forbidden [(0,72),(1,514),(2,384)],.forbidden [(0,72),(1,514),(3,384)],.forbidden [(0,384),(1,514),(2,72)],.forbidden [(0,96),(1,514),(2,384)],.forbidden [(0,96),(1,514),(3,384)],.forbidden [(0,384),(1,514),(2,96)],.forbidden [(1,514),(2,96),(3,384)]]
private theorem FourPaschPin04pass324 : chunk FourPaschPin04.db FourPaschPin04Pins 324 FourPaschPin04t324 = true := by decide +kernel
theorem FourPaschPin04Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 342 :=
  appendChunk h hs (FourPaschPin04Prefix324 h hs) FourPaschPin04pass324
private def FourPaschPin04t342 : Array Tag := #[.forbidden [(0,258),(1,129),(3,576)],.forbidden [(1,129),(2,258),(3,576)],.forbidden [(0,258),(2,129),(3,576)],.forbidden [(0,72),(2,257),(3,130)],.forbidden [(0,80),(2,132),(3,257)],.forbidden [(0,96),(1,514),(2,132)],.forbidden [(0,96),(1,514),(3,132)],.forbidden [(0,132),(1,514),(2,96)],.forbidden [(1,514),(2,96),(3,132)],.forbidden [(0,72),(1,514),(2,129)],.forbidden [(1,514),(2,72),(3,129)],.forbidden [(0,513),(2,130),(3,264)],.forbidden [(0,513),(1,264),(3,130)],.forbidden [(0,513),(2,264),(3,130)],.forbidden [(0,260),(1,514),(2,96)],.forbidden [(1,514),(2,96),(3,260)],.forbidden [(0,136),(1,65),(3,258)],.forbidden [(0,258),(2,65),(3,136)]]
private theorem FourPaschPin04pass342 : chunk FourPaschPin04.db FourPaschPin04Pins 342 FourPaschPin04t342 = true := by decide +kernel
theorem FourPaschPin04Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin04Pins,chosen rs p) : Prefix (actual rs) FourPaschPin04.db 360 :=
  appendChunk h hs (FourPaschPin04Prefix342 h hs) FourPaschPin04pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
