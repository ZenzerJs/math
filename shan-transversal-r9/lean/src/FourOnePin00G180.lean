import FourOnePin00G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin00t180 : Array Tag := #[.sameRow 3 19 130,.sameRow 3 19 257,.sameRow 3 19 258,.sameRow 3 20 37,.sameRow 3 20 48,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 132,.sameRow 3 20 144,.sameRow 3 20 260,.sameRow 3 20 272,.sameRow 3 24 520,.sameRow 3 34 66,.sameRow 3 34 130,.sameRow 3 34 258,.sameRow 3 37 129,.sameRow 3 37 132,.sameRow 3 37 257]
private theorem FourOnePin00pass180 : chunk FourOnePin00.db FourOnePin00Pins 180 FourOnePin00t180 = true := by decide +kernel
theorem FourOnePin00Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 198 :=
  appendChunk h hs (FourOnePin00Prefix180 h hs) FourOnePin00pass180
private def FourOnePin00t198 : Array Tag := #[.sameRow 3 37 260,.sameRow 3 37 288,.sameRow 3 40 520,.sameRow 3 48 80,.sameRow 3 48 96,.sameRow 3 48 144,.sameRow 3 48 160,.sameRow 3 48 272,.sameRow 3 48 288,.sameRow 3 66 130,.sameRow 3 66 258,.sameRow 3 68 132,.sameRow 3 68 260,.sameRow 3 73 520,.sameRow 3 80 96,.sameRow 3 80 192,.sameRow 3 80 272,.sameRow 3 80 320]
private theorem FourOnePin00pass198 : chunk FourOnePin00.db FourOnePin00Pins 198 FourOnePin00t198 = true := by decide +kernel
theorem FourOnePin00Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 216 :=
  appendChunk h hs (FourOnePin00Prefix198 h hs) FourOnePin00pass198
private def FourOnePin00t216 : Array Tag := #[.sameRow 3 96 192,.sameRow 3 96 320,.sameRow 3 129 160,.sameRow 3 129 192,.sameRow 3 129 257,.sameRow 3 130 258,.sameRow 3 132 260,.sameRow 3 136 520,.sameRow 3 144 160,.sameRow 3 144 384,.sameRow 3 160 384,.sameRow 3 260 288,.sameRow 3 260 320,.sameRow 3 264 520,.sameRow 3 272 288,.sameRow 3 272 320,.sameRow 3 272 384,.sameRow 3 288 384]
private theorem FourOnePin00pass216 : chunk FourOnePin00.db FourOnePin00Pins 216 FourOnePin00t216 = true := by decide +kernel
theorem FourOnePin00Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 234 :=
  appendChunk h hs (FourOnePin00Prefix216 h hs) FourOnePin00pass216
private def FourOnePin00t234 : Array Tag := #[.sameRow 3 520 528,.sameRow 3 520 544,.sameRow 3 520 576,.sameRow 3 520 640,.sameRow 3 520 768,.sameBlock 0 1 20,.sameBlock 0 1 24,.sameBlock 0 1 68,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288]
private theorem FourOnePin00pass234 : chunk FourOnePin00.db FourOnePin00Pins 234 FourOnePin00t234 = true := by decide +kernel
theorem FourOnePin00Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 252 :=
  appendChunk h hs (FourOnePin00Prefix234 h hs) FourOnePin00pass234
private def FourOnePin00t252 : Array Tag := #[.sameBlock 0 1 320,.sameBlock 0 2 24,.sameBlock 0 2 34,.sameBlock 0 2 130,.sameBlock 0 2 136,.sameBlock 0 2 144,.sameBlock 0 2 192,.sameBlock 0 2 258,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 3 20,.sameBlock 0 3 34,.sameBlock 0 3 48,.sameBlock 0 3 66,.sameBlock 0 3 80,.sameBlock 0 3 130]
private theorem FourOnePin00pass252 : chunk FourOnePin00.db FourOnePin00Pins 252 FourOnePin00t252 = true := by decide +kernel
theorem FourOnePin00Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 270 :=
  appendChunk h hs (FourOnePin00Prefix252 h hs) FourOnePin00pass252
private def FourOnePin00t270 : Array Tag := #[.sameBlock 0 3 132,.sameBlock 0 3 144,.sameBlock 0 3 192,.sameBlock 0 3 258,.sameBlock 0 3 260,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 320,.sameBlock 0 3 384,.sameBlock 1 2 24,.sameBlock 1 2 40,.sameBlock 1 2 80,.sameBlock 1 2 129,.sameBlock 1 2 136,.sameBlock 1 2 144,.sameBlock 1 2 160,.sameBlock 1 2 192,.sameBlock 1 2 257]
private theorem FourOnePin00pass270 : chunk FourOnePin00.db FourOnePin00Pins 270 FourOnePin00t270 = true := by decide +kernel
theorem FourOnePin00Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 288 :=
  appendChunk h hs (FourOnePin00Prefix270 h hs) FourOnePin00pass270
private def FourOnePin00t288 : Array Tag := #[.sameBlock 1 2 264,.twoTriples 1 2 37 19,.twoTriples 1 2 37 73,.twoTriples 1 2 73 19,.sameBlock 1 3 20,.sameBlock 1 3 48,.sameBlock 1 3 68,.sameBlock 1 3 96,.sameBlock 1 3 129,.sameBlock 1 3 132,.sameBlock 1 3 160,.sameBlock 1 3 192,.sameBlock 1 3 257,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 384,.twoTriples 1 3 37 19,.sameBlock 2 3 34]
private theorem FourOnePin00pass288 : chunk FourOnePin00.db FourOnePin00Pins 288 FourOnePin00t288 = true := by decide +kernel
theorem FourOnePin00Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 306 :=
  appendChunk h hs (FourOnePin00Prefix288 h hs) FourOnePin00pass288
private def FourOnePin00t306 : Array Tag := #[.sameBlock 2 3 48,.sameBlock 2 3 66,.sameBlock 2 3 80,.sameBlock 2 3 129,.sameBlock 2 3 130,.sameBlock 2 3 144,.sameBlock 2 3 192,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 272,.sameBlock 2 3 384,.twoTriples 2 3 19 37,.forbidden [(0,48),(1,132),(2,258)],.forbidden [(0,132),(1,48),(2,258)],.forbidden [(0,258),(1,132),(2,48)],.forbidden [(0,68),(2,136),(3,288)],.forbidden [(0,136),(2,288),(3,68)],.forbidden [(1,136),(2,288),(3,68)]]
private theorem FourOnePin00pass306 : chunk FourOnePin00.db FourOnePin00Pins 306 FourOnePin00t306 = true := by decide +kernel
theorem FourOnePin00Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 324 :=
  appendChunk h hs (FourOnePin00Prefix306 h hs) FourOnePin00pass306
private def FourOnePin00t324 : Array Tag := #[.forbidden [(0,288),(2,136),(3,68)],.forbidden [(0,48),(1,514),(3,260)],.forbidden [(0,260),(1,514),(2,48)],.forbidden [(1,514),(2,48),(3,260)],.forbidden [(0,260),(1,514),(3,48)],.forbidden [(0,513),(1,48),(2,384)],.forbidden [(0,513),(1,48),(3,384)],.forbidden [(0,513),(1,384),(2,48)],.forbidden [(0,513),(2,48),(3,384)],.forbidden [(0,513),(1,384),(3,48)],.forbidden [(0,513),(2,384),(3,48)],.forbidden [(0,136),(1,514),(2,320)],.forbidden [(0,136),(1,514),(3,320)],.forbidden [(0,320),(1,514),(2,136)],.forbidden [(1,514),(2,136),(3,320)],.forbidden [(0,48),(1,192),(2,257)],.forbidden [(0,48),(2,192),(3,257)],.forbidden [(0,192),(1,48),(2,257)]]
private theorem FourOnePin00pass324 : chunk FourOnePin00.db FourOnePin00Pins 324 FourOnePin00t324 = true := by decide +kernel
theorem FourOnePin00Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 342 :=
  appendChunk h hs (FourOnePin00Prefix324 h hs) FourOnePin00pass324
private def FourOnePin00t342 : Array Tag := #[.forbidden [(0,192),(1,257),(2,48)],.forbidden [(0,20),(1,514),(3,160)],.forbidden [(0,160),(1,514),(3,20)],.forbidden [(1,514),(2,160),(3,20)],.forbidden [(0,513),(1,48),(2,192)],.forbidden [(0,513),(1,48),(3,192)],.forbidden [(0,513),(1,192),(2,48)],.forbidden [(0,513),(2,48),(3,192)],.forbidden [(0,513),(1,192),(3,48)],.forbidden [(0,513),(2,192),(3,48)],.forbidden [(0,144),(2,516),(3,258)],.forbidden [(0,258),(1,144),(2,516)],.forbidden [(1,144),(2,516),(3,258)],.forbidden [(0,258),(2,516),(3,144)],.forbidden [(0,264),(2,96),(3,132)],.forbidden [(1,264),(2,96),(3,132)],.forbidden [(0,80),(2,258),(3,520)],.forbidden [(0,258),(1,80),(3,520)]]
private theorem FourOnePin00pass342 : chunk FourOnePin00.db FourOnePin00Pins 342 FourOnePin00t342 = true := by decide +kernel
theorem FourOnePin00Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 360 :=
  appendChunk h hs (FourOnePin00Prefix342 h hs) FourOnePin00pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
