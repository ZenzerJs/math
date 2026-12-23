import FourOnePin20G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin20t180 : Array Tag := #[.sameRow 1 257 264,.sameRow 1 257 320,.sameRow 1 257 384,.sameRow 1 258 260,.sameRow 1 258 264,.sameRow 1 260 264,.sameRow 1 260 288,.sameRow 1 260 384,.sameRow 1 264 384,.sameRow 1 272 528,.sameRow 1 320 384,.sameRow 1 513 528,.sameRow 1 516 528,.sameRow 1 520 528,.sameRow 1 528 544,.sameRow 1 528 576,.sameRow 1 528 640,.sameRow 1 528 768]
private theorem FourOnePin20pass180 : chunk FourOnePin20.db FourOnePin20Pins 180 FourOnePin20t180 = true := by decide +kernel
theorem FourOnePin20Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 198 :=
  appendChunk h hs (FourOnePin20Prefix180 h hs) FourOnePin20pass180
private def FourOnePin20t198 : Array Tag := #[.sameRow 2 14 66,.sameRow 2 14 68,.sameRow 2 14 73,.sameRow 2 14 130,.sameRow 2 14 258,.sameRow 2 14 260,.sameRow 2 19 20,.sameRow 2 19 24,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 80,.sameRow 2 19 129,.sameRow 2 19 130,.sameRow 2 19 144,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 19 272,.sameRow 2 20 68]
private theorem FourOnePin20pass198 : chunk FourOnePin20.db FourOnePin20Pins 198 FourOnePin20t198 = true := by decide +kernel
theorem FourOnePin20Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 216 :=
  appendChunk h hs (FourOnePin20Prefix198 h hs) FourOnePin20pass198
private def FourOnePin20t216 : Array Tag := #[.sameRow 2 20 80,.sameRow 2 20 144,.sameRow 2 20 260,.sameRow 2 24 80,.sameRow 2 24 144,.sameRow 2 24 272,.sameRow 2 34 544,.sameRow 2 37 544,.sameRow 2 40 544,.sameRow 2 48 544,.sameRow 2 66 68,.sameRow 2 66 73,.sameRow 2 66 130,.sameRow 2 66 192,.sameRow 2 66 258,.sameRow 2 66 320,.sameRow 2 68 73,.sameRow 2 68 80]
private theorem FourOnePin20pass216 : chunk FourOnePin20.db FourOnePin20Pins 216 FourOnePin20t216 = true := by decide +kernel
theorem FourOnePin20Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 234 :=
  appendChunk h hs (FourOnePin20Prefix216 h hs) FourOnePin20pass216
private def FourOnePin20t234 : Array Tag := #[.sameRow 2 68 132,.sameRow 2 68 192,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 80,.sameRow 2 73 192,.sameRow 2 73 264,.sameRow 2 80 144,.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 544,.sameRow 2 129 136,.sameRow 2 129 192,.sameRow 2 129 257,.sameRow 2 129 384,.sameRow 2 130 132,.sameRow 2 130 258,.sameRow 2 130 384]
private theorem FourOnePin20pass234 : chunk FourOnePin20.db FourOnePin20Pins 234 FourOnePin20t234 = true := by decide +kernel
theorem FourOnePin20Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 252 :=
  appendChunk h hs (FourOnePin20Prefix234 h hs) FourOnePin20pass234
private def FourOnePin20t252 : Array Tag := #[.sameRow 2 132 136,.sameRow 2 132 144,.sameRow 2 132 192,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 192,.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 192,.sameRow 2 144 272,.sameRow 2 144 384,.sameRow 2 160 544,.sameRow 2 192 320,.sameRow 2 192 384,.sameRow 2 257 272,.sameRow 2 257 320,.sameRow 2 257 384,.sameRow 2 258 320]
private theorem FourOnePin20pass252 : chunk FourOnePin20.db FourOnePin20Pins 252 FourOnePin20t252 = true := by decide +kernel
theorem FourOnePin20Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 270 :=
  appendChunk h hs (FourOnePin20Prefix252 h hs) FourOnePin20pass252
private def FourOnePin20t270 : Array Tag := #[.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 320,.sameRow 2 260 384,.sameRow 2 264 272,.sameRow 2 264 320,.sameRow 2 264 384,.sameRow 2 272 320,.sameRow 2 272 384,.sameRow 2 288 544,.sameRow 2 320 384,.sameRow 2 513 544,.sameRow 2 516 544,.sameRow 2 520 544,.sameRow 2 544 576,.sameRow 2 544 640,.sameRow 2 544 768,.sameRow 3 14 19]
private theorem FourOnePin20pass270 : chunk FourOnePin20.db FourOnePin20Pins 270 FourOnePin20t270 = true := by decide +kernel
theorem FourOnePin20Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 288 :=
  appendChunk h hs (FourOnePin20Prefix270 h hs) FourOnePin20pass270
private def FourOnePin20t288 : Array Tag := #[.sameRow 3 14 34,.sameRow 3 14 37,.sameRow 3 14 66,.sameRow 3 14 68,.sameRow 3 14 258,.sameRow 3 14 260,.sameRow 3 14 264,.sameRow 3 19 24,.sameRow 3 19 66,.sameRow 3 19 73,.sameRow 3 19 80,.sameRow 3 19 257,.sameRow 3 19 258,.sameRow 3 20 24,.sameRow 3 20 37,.sameRow 3 20 48,.sameRow 3 20 68,.sameRow 3 20 260]
private theorem FourOnePin20pass288 : chunk FourOnePin20.db FourOnePin20Pins 288 FourOnePin20t288 = true := by decide +kernel
theorem FourOnePin20Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 306 :=
  appendChunk h hs (FourOnePin20Prefix288 h hs) FourOnePin20pass288
private def FourOnePin20t306 : Array Tag := #[.sameRow 3 20 272,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 73,.sameRow 3 24 80,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 40,.sameRow 3 34 66,.sameRow 3 34 258,.sameRow 3 34 288,.sameRow 3 37 48,.sameRow 3 37 96,.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 37 288,.sameRow 3 40 48,.sameRow 3 40 73]
private theorem FourOnePin20pass306 : chunk FourOnePin20.db FourOnePin20Pins 306 FourOnePin20t306 = true := by decide +kernel
theorem FourOnePin20Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 324 :=
  appendChunk h hs (FourOnePin20Prefix306 h hs) FourOnePin20pass306
private def FourOnePin20t324 : Array Tag := #[.sameRow 3 40 96,.sameRow 3 40 264,.sameRow 3 40 288,.sameRow 3 48 272,.sameRow 3 48 288,.sameRow 3 66 68,.sameRow 3 66 73,.sameRow 3 66 80,.sameRow 3 66 96,.sameRow 3 66 258,.sameRow 3 66 320,.sameRow 3 68 73,.sameRow 3 68 80,.sameRow 3 68 96,.sameRow 3 68 260,.sameRow 3 68 320,.sameRow 3 73 80,.sameRow 3 73 96]
private theorem FourOnePin20pass324 : chunk FourOnePin20.db FourOnePin20Pins 324 FourOnePin20t324 = true := by decide +kernel
theorem FourOnePin20Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 342 :=
  appendChunk h hs (FourOnePin20Prefix324 h hs) FourOnePin20pass324
private def FourOnePin20t342 : Array Tag := #[.sameRow 3 73 257,.sameRow 3 73 264,.sameRow 3 73 320,.sameRow 3 80 96,.sameRow 3 80 272,.sameRow 3 80 320,.sameRow 3 96 288,.sameRow 3 96 320,.sameRow 3 129 640,.sameRow 3 130 640,.sameRow 3 132 640,.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 257 260,.sameRow 3 257 264,.sameRow 3 257 272]
private theorem FourOnePin20pass342 : chunk FourOnePin20.db FourOnePin20Pins 342 FourOnePin20t342 = true := by decide +kernel
theorem FourOnePin20Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin20Pins,chosen rs p) : Prefix (actual rs) FourOnePin20.db 360 :=
  appendChunk h hs (FourOnePin20Prefix342 h hs) FourOnePin20pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
