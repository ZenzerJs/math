import FourOnePin01G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin01t180 : Array Tag := #[.sameRow 2 34 258,.sameRow 2 37 516,.sameRow 2 40 96,.sameRow 2 40 136,.sameRow 2 40 160,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 80,.sameRow 2 48 272,.sameRow 2 66 258,.sameRow 2 68 516,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 80 272,.sameRow 2 96 160,.sameRow 2 96 192,.sameRow 2 96 288,.sameRow 2 96 320]
private theorem FourOnePin01pass180 : chunk FourOnePin01.db FourOnePin01Pins 180 FourOnePin01t180 = true := by decide +kernel
theorem FourOnePin01Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 198 :=
  appendChunk h hs (FourOnePin01Prefix180 h hs) FourOnePin01pass180
private def FourOnePin01t198 : Array Tag := #[.sameRow 2 129 257,.sameRow 2 132 516,.sameRow 2 136 160,.sameRow 2 136 192,.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 192,.sameRow 2 160 192,.sameRow 2 260 516,.sameRow 2 264 288,.sameRow 2 264 320,.sameRow 2 272 320,.sameRow 2 288 320,.sameRow 2 516 520,.sameRow 2 516 528,.sameRow 2 516 544,.sameRow 2 516 576,.sameRow 2 516 640]
private theorem FourOnePin01pass198 : chunk FourOnePin01.db FourOnePin01Pins 198 FourOnePin01t198 = true := by decide +kernel
theorem FourOnePin01Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 216 :=
  appendChunk h hs (FourOnePin01Prefix198 h hs) FourOnePin01pass198
private def FourOnePin01t216 : Array Tag := #[.sameRow 2 516 768,.sameRow 3 14 66,.sameRow 3 19 528,.sameRow 3 24 528,.sameRow 3 34 66,.sameRow 3 34 96,.sameRow 3 34 258,.sameRow 3 37 68,.sameRow 3 37 129,.sameRow 3 37 132,.sameRow 3 37 160,.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 37 288,.sameRow 3 40 96,.sameRow 3 40 136,.sameRow 3 40 264,.sameRow 3 48 528]
private theorem FourOnePin01pass216 : chunk FourOnePin01.db FourOnePin01Pins 216 FourOnePin01t216 = true := by decide +kernel
theorem FourOnePin01Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 234 :=
  appendChunk h hs (FourOnePin01Prefix216 h hs) FourOnePin01pass216
private def FourOnePin01t234 : Array Tag := #[.sameRow 3 66 96,.sameRow 3 66 130,.sameRow 3 66 258,.sameRow 3 68 260,.sameRow 3 73 96,.sameRow 3 73 257,.sameRow 3 80 528,.sameRow 3 96 320,.sameRow 3 129 257,.sameRow 3 130 384,.sameRow 3 136 160,.sameRow 3 136 264,.sameRow 3 136 384,.sameRow 3 144 528,.sameRow 3 160 192,.sameRow 3 160 288,.sameRow 3 160 384,.sameRow 3 192 384]
private theorem FourOnePin01pass234 : chunk FourOnePin01.db FourOnePin01Pins 234 FourOnePin01t234 = true := by decide +kernel
theorem FourOnePin01Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 252 :=
  appendChunk h hs (FourOnePin01Prefix234 h hs) FourOnePin01pass234
private def FourOnePin01t252 : Array Tag := #[.sameRow 3 257 260,.sameRow 3 257 320,.sameRow 3 258 264,.sameRow 3 258 384,.sameRow 3 264 288,.sameRow 3 264 384,.sameRow 3 272 528,.sameRow 3 288 320,.sameRow 3 288 384,.sameRow 3 320 384,.sameRow 3 520 528,.sameRow 3 528 544,.sameRow 3 528 576,.sameRow 3 528 640,.sameRow 3 528 768,.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 68]
private theorem FourOnePin01pass252 : chunk FourOnePin01.db FourOnePin01Pins 252 FourOnePin01t252 = true := by decide +kernel
theorem FourOnePin01Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 270 :=
  appendChunk h hs (FourOnePin01Prefix252 h hs) FourOnePin01pass252
private def FourOnePin01t270 : Array Tag := #[.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 384,.sameBlock 0 2 34,.sameBlock 0 2 40,.sameBlock 0 2 48,.sameBlock 0 2 96,.sameBlock 0 2 130,.sameBlock 0 2 136,.sameBlock 0 2 160,.sameBlock 0 2 192]
private theorem FourOnePin01pass270 : chunk FourOnePin01.db FourOnePin01Pins 270 FourOnePin01t270 = true := by decide +kernel
theorem FourOnePin01Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 288 :=
  appendChunk h hs (FourOnePin01Prefix270 h hs) FourOnePin01pass270
private def FourOnePin01t288 : Array Tag := #[.sameBlock 0 2 258,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 3 40,.sameBlock 0 3 66,.sameBlock 0 3 96,.sameBlock 0 3 130,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 160,.sameBlock 0 3 192,.sameBlock 0 3 258,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 288]
private theorem FourOnePin01pass288 : chunk FourOnePin01.db FourOnePin01Pins 288 FourOnePin01t288 = true := by decide +kernel
theorem FourOnePin01Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 306 :=
  appendChunk h hs (FourOnePin01Prefix288 h hs) FourOnePin01pass288
private def FourOnePin01t306 : Array Tag := #[.sameBlock 0 3 384,.sameBlock 1 2 40,.sameBlock 1 2 96,.sameBlock 1 2 129,.sameBlock 1 2 136,.sameBlock 1 2 144,.sameBlock 1 2 160,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 264,.sameBlock 1 2 272,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 514,.twoTriples 1 2 37 19,.twoTriples 1 2 37 73,.sameBlock 1 3 37]
private theorem FourOnePin01pass306 : chunk FourOnePin01.db FourOnePin01Pins 306 FourOnePin01t306 = true := by decide +kernel
theorem FourOnePin01Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 324 :=
  appendChunk h hs (FourOnePin01Prefix306 h hs) FourOnePin01pass306
private def FourOnePin01t324 : Array Tag := #[.sameBlock 1 3 40,.sameBlock 1 3 68,.sameBlock 1 3 96,.sameBlock 1 3 129,.sameBlock 1 3 132,.sameBlock 1 3 136,.sameBlock 1 3 160,.sameBlock 1 3 192,.sameBlock 1 3 257,.sameBlock 1 3 260,.sameBlock 1 3 264,.sameBlock 1 3 288,.sameBlock 1 3 320,.sameBlock 1 3 384,.sameBlock 1 3 514,.twoTriples 1 3 73 37,.sameBlock 2 3 34,.sameBlock 2 3 96]
private theorem FourOnePin01pass324 : chunk FourOnePin01.db FourOnePin01Pins 324 FourOnePin01t324 = true := by decide +kernel
theorem FourOnePin01Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 342 :=
  appendChunk h hs (FourOnePin01Prefix324 h hs) FourOnePin01pass324
private def FourOnePin01t342 : Array Tag := #[.sameBlock 2 3 129,.sameBlock 2 3 160,.sameBlock 2 3 192,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 264,.sameBlock 2 3 288,.sameBlock 2 3 320,.sameBlock 2 3 384,.twoTriples 2 3 19 14,.twoTriples 2 3 19 37,.twoTriples 2 3 73 37,.forbidden [(0,132),(1,48),(3,258)],.forbidden [(1,48),(2,258),(3,132)],.forbidden [(0,68),(2,288),(3,136)],.forbidden [(0,288),(1,68),(2,136)],.forbidden [(1,68),(2,288),(3,136)],.forbidden [(1,136),(2,288),(3,68)]]
private theorem FourOnePin01pass342 : chunk FourOnePin01.db FourOnePin01Pins 342 FourOnePin01t342 = true := by decide +kernel
theorem FourOnePin01Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin01Pins,chosen rs p) : Prefix (actual rs) FourOnePin01.db 360 :=
  appendChunk h hs (FourOnePin01Prefix342 h hs) FourOnePin01pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
