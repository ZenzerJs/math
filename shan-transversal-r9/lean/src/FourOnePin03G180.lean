import FourOnePin03G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin03t180 : Array Tag := #[.sameRow 1 160 192,.sameRow 1 160 384,.sameRow 1 192 384,.sameRow 1 258 514,.sameRow 1 260 384,.sameRow 1 264 272,.sameRow 1 264 288,.sameRow 1 264 320,.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 528,.sameRow 1 514 544]
private theorem FourOnePin03pass180 : chunk FourOnePin03.db FourOnePin03Pins 180 FourOnePin03t180 = true := by decide +kernel
theorem FourOnePin03Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 198 :=
  appendChunk h hs (FourOnePin03Prefix180 h hs) FourOnePin03pass180
private def FourOnePin03t198 : Array Tag := #[.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 14 516,.sameRow 2 19 34,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 129,.sameRow 2 19 130,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 20 516,.sameRow 2 24 40,.sameRow 2 24 48,.sameRow 2 24 73,.sameRow 2 24 80,.sameRow 2 24 136,.sameRow 2 24 264]
private theorem FourOnePin03pass198 : chunk FourOnePin03.db FourOnePin03Pins 198 FourOnePin03t198 = true := by decide +kernel
theorem FourOnePin03Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 216 :=
  appendChunk h hs (FourOnePin03Prefix198 h hs) FourOnePin03pass198
private def FourOnePin03t216 : Array Tag := #[.sameRow 2 24 272,.sameRow 2 34 66,.sameRow 2 34 130,.sameRow 2 34 258,.sameRow 2 37 516,.sameRow 2 40 48,.sameRow 2 40 73,.sameRow 2 40 96,.sameRow 2 40 136,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 80,.sameRow 2 48 96,.sameRow 2 48 272,.sameRow 2 48 288,.sameRow 2 66 96,.sameRow 2 66 130,.sameRow 2 66 258]
private theorem FourOnePin03pass216 : chunk FourOnePin03.db FourOnePin03Pins 216 FourOnePin03t216 = true := by decide +kernel
theorem FourOnePin03Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 234 :=
  appendChunk h hs (FourOnePin03Prefix216 h hs) FourOnePin03pass216
private def FourOnePin03t234 : Array Tag := #[.sameRow 2 68 516,.sameRow 2 73 80,.sameRow 2 73 96,.sameRow 2 73 129,.sameRow 2 73 192,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 73 320,.sameRow 2 80 96,.sameRow 2 80 144,.sameRow 2 80 192,.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 160,.sameRow 2 96 192,.sameRow 2 96 288,.sameRow 2 96 320,.sameRow 2 129 257]
private theorem FourOnePin03pass234 : chunk FourOnePin03.db FourOnePin03Pins 234 FourOnePin03t234 = true := by decide +kernel
theorem FourOnePin03Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 252 :=
  appendChunk h hs (FourOnePin03Prefix234 h hs) FourOnePin03pass234
private def FourOnePin03t252 : Array Tag := #[.sameRow 2 130 258,.sameRow 2 132 516,.sameRow 2 136 144,.sameRow 2 136 264,.sameRow 2 144 160,.sameRow 2 144 192,.sameRow 2 144 272,.sameRow 2 144 384,.sameRow 2 160 192,.sameRow 2 160 288,.sameRow 2 160 384,.sameRow 2 192 320,.sameRow 2 192 384,.sameRow 2 257 320,.sameRow 2 257 384,.sameRow 2 258 320,.sameRow 2 260 516,.sameRow 2 264 272]
private theorem FourOnePin03pass252 : chunk FourOnePin03.db FourOnePin03Pins 252 FourOnePin03t252 = true := by decide +kernel
theorem FourOnePin03Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 270 :=
  appendChunk h hs (FourOnePin03Prefix252 h hs) FourOnePin03pass252
private def FourOnePin03t270 : Array Tag := #[.sameRow 2 264 288,.sameRow 2 264 320,.sameRow 2 264 384,.sameRow 2 272 288,.sameRow 2 272 320,.sameRow 2 272 384,.sameRow 2 288 320,.sameRow 2 288 384,.sameRow 2 320 384,.sameRow 2 516 520,.sameRow 2 516 528,.sameRow 2 516 544,.sameRow 2 516 576,.sameRow 2 516 640,.sameRow 2 516 768,.sameRow 3 14 20,.sameRow 3 14 24,.sameRow 3 14 258]
private theorem FourOnePin03pass270 : chunk FourOnePin03.db FourOnePin03Pins 270 FourOnePin03t270 = true := by decide +kernel
theorem FourOnePin03Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 288 :=
  appendChunk h hs (FourOnePin03Prefix270 h hs) FourOnePin03pass270
private def FourOnePin03t288 : Array Tag := #[.sameRow 3 14 260,.sameRow 3 19 24,.sameRow 3 19 34,.sameRow 3 19 37,.sameRow 3 19 257,.sameRow 3 19 258,.sameRow 3 20 37,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 260,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 73,.sameRow 3 24 80,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 66,.sameRow 3 34 258]
private theorem FourOnePin03pass288 : chunk FourOnePin03.db FourOnePin03Pins 288 FourOnePin03t288 = true := by decide +kernel
theorem FourOnePin03Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 306 :=
  appendChunk h hs (FourOnePin03Prefix288 h hs) FourOnePin03pass288
private def FourOnePin03t306 : Array Tag := #[.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 40 48,.sameRow 3 40 73,.sameRow 3 40 96,.sameRow 3 40 264,.sameRow 3 40 288,.sameRow 3 48 80,.sameRow 3 48 96,.sameRow 3 66 96,.sameRow 3 66 258,.sameRow 3 68 320,.sameRow 3 73 320,.sameRow 3 80 96,.sameRow 3 80 320,.sameRow 3 96 320,.sameRow 3 130 640,.sameRow 3 132 640]
private theorem FourOnePin03pass306 : chunk FourOnePin03.db FourOnePin03Pins 306 FourOnePin03t306 = true := by decide +kernel
theorem FourOnePin03Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 324 :=
  appendChunk h hs (FourOnePin03Prefix306 h hs) FourOnePin03pass306
private def FourOnePin03t324 : Array Tag := #[.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 258 264,.sameRow 3 260 320,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320,.sameRow 3 272 288,.sameRow 3 272 320,.sameRow 3 288 320,.sameRow 3 384 640,.sameRow 3 520 640,.sameRow 3 528 640,.sameRow 3 544 640,.sameRow 3 576 640,.sameRow 3 640 768]
private theorem FourOnePin03pass324 : chunk FourOnePin03.db FourOnePin03Pins 324 FourOnePin03t324 = true := by decide +kernel
theorem FourOnePin03Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 342 :=
  appendChunk h hs (FourOnePin03Prefix324 h hs) FourOnePin03pass324
private def FourOnePin03t342 : Array Tag := #[.sameBlock 0 1 20,.sameBlock 0 1 24,.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 68,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384]
private theorem FourOnePin03pass342 : chunk FourOnePin03.db FourOnePin03Pins 342 FourOnePin03t342 = true := by decide +kernel
theorem FourOnePin03Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 360 :=
  appendChunk h hs (FourOnePin03Prefix342 h hs) FourOnePin03pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
