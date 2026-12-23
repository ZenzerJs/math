import FourOnePin07G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin07t180 : Array Tag := #[.sameRow 1 132 136,.sameRow 1 132 144,.sameRow 1 132 160,.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 144,.sameRow 1 136 160,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 192,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 257 384]
private theorem FourOnePin07pass180 : chunk FourOnePin07.db FourOnePin07Pins 180 FourOnePin07t180 = true := by decide +kernel
theorem FourOnePin07Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 198 :=
  appendChunk h hs (FourOnePin07Prefix180 h hs) FourOnePin07pass180
private def FourOnePin07t198 : Array Tag := #[.sameRow 1 258 514,.sameRow 1 260 272,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 272,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576]
private theorem FourOnePin07pass198 : chunk FourOnePin07.db FourOnePin07Pins 198 FourOnePin07t198 = true := by decide +kernel
theorem FourOnePin07Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 216 :=
  appendChunk h hs (FourOnePin07Prefix198 h hs) FourOnePin07pass198
private def FourOnePin07t216 : Array Tag := #[.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 14 24,.sameRow 2 14 68,.sameRow 2 14 136,.sameRow 2 14 264,.sameRow 2 19 24,.sameRow 2 19 73,.sameRow 2 19 129,.sameRow 2 19 130,.sameRow 2 19 144,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 20 24,.sameRow 2 20 68,.sameRow 2 20 80,.sameRow 2 20 132,.sameRow 2 20 260]
private theorem FourOnePin07pass216 : chunk FourOnePin07.db FourOnePin07Pins 216 FourOnePin07t216 = true := by decide +kernel
theorem FourOnePin07Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 234 :=
  appendChunk h hs (FourOnePin07Prefix216 h hs) FourOnePin07pass216
private def FourOnePin07t234 : Array Tag := #[.sameRow 2 20 272,.sameRow 2 24 80,.sameRow 2 24 136,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 544,.sameRow 2 37 544,.sameRow 2 40 544,.sameRow 2 48 544,.sameRow 2 66 68,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 68 80,.sameRow 2 68 132,.sameRow 2 68 192,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 80]
private theorem FourOnePin07pass234 : chunk FourOnePin07.db FourOnePin07Pins 234 FourOnePin07t234 = true := by decide +kernel
theorem FourOnePin07Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 252 :=
  appendChunk h hs (FourOnePin07Prefix234 h hs) FourOnePin07pass234
private def FourOnePin07t252 : Array Tag := #[.sameRow 2 73 129,.sameRow 2 73 136,.sameRow 2 73 192,.sameRow 2 73 257,.sameRow 2 73 320,.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 544,.sameRow 2 129 257,.sameRow 2 130 258,.sameRow 2 132 136,.sameRow 2 132 144,.sameRow 2 136 144,.sameRow 2 136 192,.sameRow 2 136 264,.sameRow 2 144 192,.sameRow 2 160 544,.sameRow 2 192 384]
private theorem FourOnePin07pass252 : chunk FourOnePin07.db FourOnePin07Pins 252 FourOnePin07t252 = true := by decide +kernel
theorem FourOnePin07Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 270 :=
  appendChunk h hs (FourOnePin07Prefix252 h hs) FourOnePin07pass252
private def FourOnePin07t270 : Array Tag := #[.sameRow 2 257 260,.sameRow 2 257 264,.sameRow 2 257 272,.sameRow 2 257 320,.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 320,.sameRow 2 264 272,.sameRow 2 264 320,.sameRow 2 264 384,.sameRow 2 272 320,.sameRow 2 272 384,.sameRow 2 288 544,.sameRow 2 320 384,.sameRow 2 516 544,.sameRow 2 520 544,.sameRow 2 528 544,.sameRow 2 544 576]
private theorem FourOnePin07pass270 : chunk FourOnePin07.db FourOnePin07Pins 270 FourOnePin07t270 = true := by decide +kernel
theorem FourOnePin07Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 288 :=
  appendChunk h hs (FourOnePin07Prefix270 h hs) FourOnePin07pass270
private def FourOnePin07t288 : Array Tag := #[.sameRow 2 544 640,.sameRow 2 544 768,.sameRow 3 14 24,.sameRow 3 14 66,.sameRow 3 14 258,.sameRow 3 14 264,.sameRow 3 19 37,.sameRow 3 19 66,.sameRow 3 19 73,.sameRow 3 19 80,.sameRow 3 19 257,.sameRow 3 19 258,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 260,.sameRow 3 20 272,.sameRow 3 24 73,.sameRow 3 24 80]
private theorem FourOnePin07pass288 : chunk FourOnePin07.db FourOnePin07Pins 288 FourOnePin07t288 = true := by decide +kernel
theorem FourOnePin07Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 306 :=
  appendChunk h hs (FourOnePin07Prefix288 h hs) FourOnePin07pass288
private def FourOnePin07t306 : Array Tag := #[.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 66,.sameRow 3 34 288,.sameRow 3 37 40,.sameRow 3 37 48,.sameRow 3 37 96,.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 37 288,.sameRow 3 40 96,.sameRow 3 40 264,.sameRow 3 40 288,.sameRow 3 48 96,.sameRow 3 48 272,.sameRow 3 48 288,.sameRow 3 66 258,.sameRow 3 66 320]
private theorem FourOnePin07pass306 : chunk FourOnePin07.db FourOnePin07Pins 306 FourOnePin07t306 = true := by decide +kernel
theorem FourOnePin07Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 324 :=
  appendChunk h hs (FourOnePin07Prefix306 h hs) FourOnePin07pass306
private def FourOnePin07t324 : Array Tag := #[.sameRow 3 68 80,.sameRow 3 68 260,.sameRow 3 68 320,.sameRow 3 73 80,.sameRow 3 73 257,.sameRow 3 73 264,.sameRow 3 73 320,.sameRow 3 80 272,.sameRow 3 80 320,.sameRow 3 96 288,.sameRow 3 96 320,.sameRow 3 130 640,.sameRow 3 132 640,.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 257 258]
private theorem FourOnePin07pass324 : chunk FourOnePin07.db FourOnePin07Pins 324 FourOnePin07t324 = true := by decide +kernel
theorem FourOnePin07Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 342 :=
  appendChunk h hs (FourOnePin07Prefix324 h hs) FourOnePin07pass324
private def FourOnePin07t342 : Array Tag := #[.sameRow 3 258 320,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 260 320,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320,.sameRow 3 272 320,.sameRow 3 288 320,.sameRow 3 384 640,.sameRow 3 516 640,.sameRow 3 520 640,.sameRow 3 528 640,.sameRow 3 576 640,.sameRow 3 640 768,.sameBlock 0 1 20,.sameBlock 0 1 24]
private theorem FourOnePin07pass342 : chunk FourOnePin07.db FourOnePin07Pins 342 FourOnePin07t342 = true := by decide +kernel
theorem FourOnePin07Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin07Pins,chosen rs p) : Prefix (actual rs) FourOnePin07.db 360 :=
  appendChunk h hs (FourOnePin07Prefix342 h hs) FourOnePin07pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
