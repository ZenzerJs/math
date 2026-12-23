import FourOnePin12G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin12t180 : Array Tag := #[.sameRow 3 48 528,.sameRow 3 66 258,.sameRow 3 68 96,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 68 260,.sameRow 3 68 320,.sameRow 3 73 129,.sameRow 3 73 136,.sameRow 3 73 192,.sameRow 3 73 257,.sameRow 3 73 264,.sameRow 3 73 320,.sameRow 3 80 528,.sameRow 3 96 192,.sameRow 3 96 288,.sameRow 3 96 320,.sameRow 3 129 192]
private theorem FourOnePin12pass180 : chunk FourOnePin12.db FourOnePin12Pins 180 FourOnePin12t180 = true := by decide +kernel
theorem FourOnePin12Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 198 :=
  appendChunk h hs (FourOnePin12Prefix180 h hs) FourOnePin12pass180
private def FourOnePin12t198 : Array Tag := #[.sameRow 3 129 257,.sameRow 3 130 132,.sameRow 3 132 260,.sameRow 3 136 264,.sameRow 3 144 528,.sameRow 3 160 192,.sameRow 3 160 288,.sameRow 3 192 320,.sameRow 3 257 288,.sameRow 3 257 320,.sameRow 3 260 288,.sameRow 3 272 528,.sameRow 3 288 320,.sameRow 3 513 528,.sameRow 3 528 544,.sameRow 3 528 576,.sameRow 3 528 640,.sameRow 3 528 768]
private theorem FourOnePin12pass198 : chunk FourOnePin12.db FourOnePin12Pins 198 FourOnePin12t198 = true := by decide +kernel
theorem FourOnePin12Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 216 :=
  appendChunk h hs (FourOnePin12Prefix198 h hs) FourOnePin12pass198
private def FourOnePin12t216 : Array Tag := #[.sameBlock 0 1 80,.sameBlock 0 1 129,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 264,.sameBlock 0 1 288,.sameBlock 0 1 384,.sameBlock 0 1 514,.sameBlock 0 2 48,.sameBlock 0 2 80,.sameBlock 0 2 96,.sameBlock 0 2 129,.sameBlock 0 2 132,.sameBlock 0 2 144,.sameBlock 0 2 192]
private theorem FourOnePin12pass216 : chunk FourOnePin12.db FourOnePin12Pins 216 FourOnePin12t216 = true := by decide +kernel
theorem FourOnePin12Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 234 :=
  appendChunk h hs (FourOnePin12Prefix216 h hs) FourOnePin12pass216
private def FourOnePin12t234 : Array Tag := #[.sameBlock 0 2 257,.sameBlock 0 2 260,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 2 514,.sameBlock 0 3 68,.sameBlock 0 3 73,.sameBlock 0 3 96,.sameBlock 0 3 129,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 160,.sameBlock 0 3 192,.sameBlock 0 3 257,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 288,.sameBlock 0 3 320]
private theorem FourOnePin12pass234 : chunk FourOnePin12.db FourOnePin12Pins 234 FourOnePin12t234 = true := by decide +kernel
theorem FourOnePin12Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 252 :=
  appendChunk h hs (FourOnePin12Prefix234 h hs) FourOnePin12pass234
private def FourOnePin12t252 : Array Tag := #[.sameBlock 0 3 384,.sameBlock 0 3 514,.twoTriples 0 3 37 14,.twoTriples 0 3 37 73,.sameBlock 1 2 48,.sameBlock 1 2 96,.sameBlock 1 2 129,.sameBlock 1 2 130,.sameBlock 1 2 160,.sameBlock 1 2 257,.sameBlock 1 2 258,.sameBlock 1 2 272,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 516,.sameBlock 1 3 66,.sameBlock 1 3 129,.sameBlock 1 3 130]
private theorem FourOnePin12pass252 : chunk FourOnePin12.db FourOnePin12Pins 252 FourOnePin12t252 = true := by decide +kernel
theorem FourOnePin12Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 270 :=
  appendChunk h hs (FourOnePin12Prefix252 h hs) FourOnePin12pass252
private def FourOnePin12t270 : Array Tag := #[.sameBlock 1 3 136,.sameBlock 1 3 192,.sameBlock 1 3 257,.sameBlock 1 3 258,.sameBlock 1 3 264,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 384,.sameBlock 1 3 516,.sameBlock 2 3 34,.sameBlock 2 3 66,.sameBlock 2 3 68,.sameBlock 2 3 129,.sameBlock 2 3 130,.sameBlock 2 3 192,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260]
private theorem FourOnePin12pass270 : chunk FourOnePin12.db FourOnePin12Pins 270 FourOnePin12t270 = true := by decide +kernel
theorem FourOnePin12Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 288 :=
  appendChunk h hs (FourOnePin12Prefix270 h hs) FourOnePin12pass270
private def FourOnePin12t288 : Array Tag := #[.sameBlock 2 3 288,.sameBlock 2 3 320,.sameBlock 2 3 384,.twoTriples 2 3 37 73,.forbidden [(0,288),(1,136),(2,68)],.forbidden [(1,136),(2,68),(3,288)],.forbidden [(0,288),(1,136),(3,68)],.forbidden [(0,514),(1,48),(2,260)],.forbidden [(0,514),(1,48),(3,260)],.forbidden [(0,514),(2,48),(3,260)],.forbidden [(1,80),(2,257),(3,14)],.forbidden [(0,514),(1,136),(2,320)],.forbidden [(0,514),(1,136),(3,320)],.forbidden [(0,514),(1,320),(3,136)],.forbidden [(0,514),(2,320),(3,136)],.forbidden [(0,48),(1,192),(3,257)],.forbidden [(0,48),(2,257),(3,192)],.forbidden [(0,192),(1,48),(3,257)]]
private theorem FourOnePin12pass288 : chunk FourOnePin12.db FourOnePin12Pins 288 FourOnePin12t288 = true := by decide +kernel
theorem FourOnePin12Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 306 :=
  appendChunk h hs (FourOnePin12Prefix288 h hs) FourOnePin12pass288
private def FourOnePin12t306 : Array Tag := #[.forbidden [(0,257),(1,48),(3,192)],.forbidden [(1,48),(2,257),(3,192)],.forbidden [(0,192),(2,48),(3,257)],.forbidden [(1,257),(2,48),(3,192)],.forbidden [(0,514),(2,20),(3,160)],.forbidden [(0,144),(1,516),(2,258)],.forbidden [(0,144),(1,516),(3,258)],.forbidden [(1,516),(2,144),(3,258)],.forbidden [(1,264),(2,96),(3,132)],.forbidden [(0,80),(1,258),(2,520)],.forbidden [(0,80),(2,520),(3,258)],.forbidden [(1,80),(2,520),(3,258)],.forbidden [(0,48),(1,516),(2,258)],.forbidden [(0,48),(1,516),(3,258)],.forbidden [(1,516),(2,48),(3,258)],.forbidden [(0,96),(1,516),(3,136)],.forbidden [(0,136),(1,516),(2,96)],.forbidden [(0,136),(1,516),(3,96)]]
private theorem FourOnePin12pass306 : chunk FourOnePin12.db FourOnePin12Pins 306 FourOnePin12t306 = true := by decide +kernel
theorem FourOnePin12Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 324 :=
  appendChunk h hs (FourOnePin12Prefix306 h hs) FourOnePin12pass306
private def FourOnePin12t324 : Array Tag := #[.forbidden [(0,80),(2,258),(3,136)],.forbidden [(0,514),(1,144),(3,264)],.forbidden [(0,514),(1,264),(2,144)],.forbidden [(0,514),(2,144),(3,264)],.forbidden [(0,514),(1,288),(2,132)],.forbidden [(0,514),(2,132),(3,288)],.forbidden [(0,514),(1,288),(3,132)],.forbidden [(0,514),(2,288),(3,132)],.forbidden [(0,132),(1,288),(2,520)],.forbidden [(0,132),(2,520),(3,288)],.forbidden [(0,288),(2,520),(3,132)],.forbidden [(0,96),(1,257),(3,528)],.forbidden [(0,96),(2,257),(3,528)],.forbidden [(0,257),(1,96),(3,528)],.forbidden [(1,96),(2,257),(3,528)],.forbidden [(0,257),(2,96),(3,528)],.forbidden [(1,257),(2,96),(3,528)],.forbidden [(0,514),(1,144),(2,288)]]
private theorem FourOnePin12pass324 : chunk FourOnePin12.db FourOnePin12Pins 324 FourOnePin12t324 = true := by decide +kernel
theorem FourOnePin12Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 342 :=
  appendChunk h hs (FourOnePin12Prefix324 h hs) FourOnePin12pass324
private def FourOnePin12t342 : Array Tag := #[.forbidden [(0,514),(1,144),(3,288)],.forbidden [(0,514),(1,288),(2,144)],.forbidden [(0,514),(2,144),(3,288)],.forbidden [(0,68),(1,288),(2,520)],.forbidden [(0,68),(2,520),(3,288)],.forbidden [(0,288),(2,520),(3,68)],.forbidden [(1,288),(2,520),(3,68)],.forbidden [(0,136),(1,258),(3,528)],.forbidden [(0,136),(2,258),(3,528)],.forbidden [(1,136),(2,258),(3,528)],.forbidden [(0,514),(1,272),(2,132)],.forbidden [(0,514),(1,272),(3,132)],.forbidden [(0,514),(2,272),(3,132)],.forbidden [(0,514),(1,144),(2,320)],.forbidden [(0,514),(1,144),(3,320)],.forbidden [(0,514),(1,320),(2,144)],.forbidden [(0,514),(2,144),(3,320)],.forbidden [(0,132),(1,320),(2,520)]]
private theorem FourOnePin12pass342 : chunk FourOnePin12.db FourOnePin12Pins 342 FourOnePin12t342 = true := by decide +kernel
theorem FourOnePin12Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin12Pins,chosen rs p) : Prefix (actual rs) FourOnePin12.db 360 :=
  appendChunk h hs (FourOnePin12Prefix342 h hs) FourOnePin12pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
