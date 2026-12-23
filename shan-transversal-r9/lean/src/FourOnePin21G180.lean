import FourOnePin21G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin21t180 : Array Tag := #[.sameRow 1 66 320,.sameRow 1 68 73,.sameRow 1 68 96,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 260,.sameRow 1 73 129,.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 80 528,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 129 132,.sameRow 1 129 160,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 160]
private theorem FourOnePin21pass180 : chunk FourOnePin21.db FourOnePin21Pins 180 FourOnePin21t180 = true := by decide +kernel
theorem FourOnePin21Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 198 :=
  appendChunk h hs (FourOnePin21Prefix180 h hs) FourOnePin21pass180
private def FourOnePin21t198 : Array Tag := #[.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 136,.sameRow 1 132 160,.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 160,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 528,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 257 320]
private theorem FourOnePin21pass198 : chunk FourOnePin21.db FourOnePin21Pins 198 FourOnePin21t198 = true := by decide +kernel
theorem FourOnePin21Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 216 :=
  appendChunk h hs (FourOnePin21Prefix198 h hs) FourOnePin21pass198
private def FourOnePin21t216 : Array Tag := #[.sameRow 1 260 288,.sameRow 1 260 384,.sameRow 1 264 288,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 528,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 513 528,.sameRow 1 516 528,.sameRow 1 520 528,.sameRow 1 528 544,.sameRow 1 528 576,.sameRow 1 528 640,.sameRow 1 528 768,.sameRow 2 14 19,.sameRow 2 14 264,.sameRow 2 19 20]
private theorem FourOnePin21pass216 : chunk FourOnePin21.db FourOnePin21Pins 216 FourOnePin21t216 = true := by decide +kernel
theorem FourOnePin21Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 234 :=
  appendChunk h hs (FourOnePin21Prefix216 h hs) FourOnePin21pass216
private def FourOnePin21t234 : Array Tag := #[.sameRow 2 19 34,.sameRow 2 19 37,.sameRow 2 19 48,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 257,.sameRow 2 20 24,.sameRow 2 20 37,.sameRow 2 20 48,.sameRow 2 20 68,.sameRow 2 20 80,.sameRow 2 20 260,.sameRow 2 20 272,.sameRow 2 24 40,.sameRow 2 24 48,.sameRow 2 24 80,.sameRow 2 24 264,.sameRow 2 24 272]
private theorem FourOnePin21pass234 : chunk FourOnePin21.db FourOnePin21Pins 234 FourOnePin21t234 = true := by decide +kernel
theorem FourOnePin21Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 252 :=
  appendChunk h hs (FourOnePin21Prefix234 h hs) FourOnePin21pass234
private def FourOnePin21t252 : Array Tag := #[.sameRow 2 34 40,.sameRow 2 34 66,.sameRow 2 34 258,.sameRow 2 37 40,.sameRow 2 37 48,.sameRow 2 37 68,.sameRow 2 37 73,.sameRow 2 37 96,.sameRow 2 37 257,.sameRow 2 37 260,.sameRow 2 37 288,.sameRow 2 40 48,.sameRow 2 40 73,.sameRow 2 40 96,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 80,.sameRow 2 48 272]
private theorem FourOnePin21pass252 : chunk FourOnePin21.db FourOnePin21Pins 252 FourOnePin21t252 = true := by decide +kernel
theorem FourOnePin21Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 270 :=
  appendChunk h hs (FourOnePin21Prefix252 h hs) FourOnePin21pass252
private def FourOnePin21t270 : Array Tag := #[.sameRow 2 48 288,.sameRow 2 66 258,.sameRow 2 68 80,.sameRow 2 68 96,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 96,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 73 320,.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 288,.sameRow 2 96 320,.sameRow 2 129 640,.sameRow 2 130 640,.sameRow 2 132 640,.sameRow 2 136 640]
private theorem FourOnePin21pass270 : chunk FourOnePin21.db FourOnePin21Pins 270 FourOnePin21t270 = true := by decide +kernel
theorem FourOnePin21Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 288 :=
  appendChunk h hs (FourOnePin21Prefix270 h hs) FourOnePin21pass270
private def FourOnePin21t288 : Array Tag := #[.sameRow 2 144 640,.sameRow 2 160 640,.sameRow 2 192 640,.sameRow 2 257 264,.sameRow 2 257 272,.sameRow 2 258 264,.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 288,.sameRow 2 260 320,.sameRow 2 264 272,.sameRow 2 264 288,.sameRow 2 264 320,.sameRow 2 272 288,.sameRow 2 288 320,.sameRow 2 384 640,.sameRow 2 513 640,.sameRow 2 516 640]
private theorem FourOnePin21pass288 : chunk FourOnePin21.db FourOnePin21Pins 288 FourOnePin21t288 = true := by decide +kernel
theorem FourOnePin21Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 306 :=
  appendChunk h hs (FourOnePin21Prefix288 h hs) FourOnePin21pass288
private def FourOnePin21t306 : Array Tag := #[.sameRow 2 520 640,.sameRow 2 544 640,.sameRow 2 576 640,.sameRow 2 640 768,.sameRow 3 14 34,.sameRow 3 14 37,.sameRow 3 14 40,.sameRow 3 14 66,.sameRow 3 14 68,.sameRow 3 14 136,.sameRow 3 19 20,.sameRow 3 19 34,.sameRow 3 19 37,.sameRow 3 19 48,.sameRow 3 19 66,.sameRow 3 19 73,.sameRow 3 19 129,.sameRow 3 19 144]
private theorem FourOnePin21pass306 : chunk FourOnePin21.db FourOnePin21Pins 306 FourOnePin21t306 = true := by decide +kernel
theorem FourOnePin21Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 324 :=
  appendChunk h hs (FourOnePin21Prefix306 h hs) FourOnePin21pass306
private def FourOnePin21t324 : Array Tag := #[.sameRow 3 20 24,.sameRow 3 20 37,.sameRow 3 20 48,.sameRow 3 20 68,.sameRow 3 20 132,.sameRow 3 20 144,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 73,.sameRow 3 24 136,.sameRow 3 24 144,.sameRow 3 34 37,.sameRow 3 34 40,.sameRow 3 34 48,.sameRow 3 34 66,.sameRow 3 34 130,.sameRow 3 34 160,.sameRow 3 37 40]
private theorem FourOnePin21pass324 : chunk FourOnePin21.db FourOnePin21Pins 324 FourOnePin21t324 = true := by decide +kernel
theorem FourOnePin21Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 342 :=
  appendChunk h hs (FourOnePin21Prefix324 h hs) FourOnePin21pass324
private def FourOnePin21t342 : Array Tag := #[.sameRow 3 37 48,.sameRow 3 37 68,.sameRow 3 37 73,.sameRow 3 37 96,.sameRow 3 37 129,.sameRow 3 37 132,.sameRow 3 40 48,.sameRow 3 40 73,.sameRow 3 40 96,.sameRow 3 40 136,.sameRow 3 40 160,.sameRow 3 48 80,.sameRow 3 48 96,.sameRow 3 48 144,.sameRow 3 66 68,.sameRow 3 66 80,.sameRow 3 66 130,.sameRow 3 66 192]
private theorem FourOnePin21pass342 : chunk FourOnePin21.db FourOnePin21Pins 342 FourOnePin21t342 = true := by decide +kernel
theorem FourOnePin21Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin21Pins,chosen rs p) : Prefix (actual rs) FourOnePin21.db 360 :=
  appendChunk h hs (FourOnePin21Prefix342 h hs) FourOnePin21pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
