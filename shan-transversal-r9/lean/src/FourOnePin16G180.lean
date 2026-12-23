import FourOnePin16G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin16t180 : Array Tag := #[.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 160,.sameRow 1 144 192,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 257 264,.sameRow 1 257 288,.sameRow 1 257 384,.sameRow 1 258 320,.sameRow 1 258 384,.sameRow 1 260 516,.sameRow 1 264 272]
private theorem FourOnePin16pass180 : chunk FourOnePin16.db FourOnePin16Pins 180 FourOnePin16t180 = true := by decide +kernel
theorem FourOnePin16Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 198 :=
  appendChunk h hs (FourOnePin16Prefix180 h hs) FourOnePin16pass180
private def FourOnePin16t198 : Array Tag := #[.sameRow 1 264 288,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 513 516,.sameRow 1 516 520,.sameRow 1 516 528,.sameRow 1 516 544,.sameRow 1 516 576,.sameRow 1 516 640,.sameRow 1 516 768,.sameRow 2 14 40,.sameRow 2 14 66,.sameRow 2 14 130]
private theorem FourOnePin16pass198 : chunk FourOnePin16.db FourOnePin16Pins 198 FourOnePin16t198 = true := by decide +kernel
theorem FourOnePin16Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 216 :=
  appendChunk h hs (FourOnePin16Prefix198 h hs) FourOnePin16pass198
private def FourOnePin16t216 : Array Tag := #[.sameRow 2 14 132,.sameRow 2 14 258,.sameRow 2 14 260,.sameRow 2 19 528,.sameRow 2 20 528,.sameRow 2 24 528,.sameRow 2 34 40,.sameRow 2 34 66,.sameRow 2 34 130,.sameRow 2 34 258,.sameRow 2 34 288,.sameRow 2 37 40,.sameRow 2 37 68,.sameRow 2 37 73,.sameRow 2 37 129,.sameRow 2 37 132,.sameRow 2 37 257,.sameRow 2 37 288]
private theorem FourOnePin16pass216 : chunk FourOnePin16.db FourOnePin16Pins 216 FourOnePin16t216 = true := by decide +kernel
theorem FourOnePin16Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 234 :=
  appendChunk h hs (FourOnePin16Prefix216 h hs) FourOnePin16pass216
private def FourOnePin16t234 : Array Tag := #[.sameRow 2 40 73,.sameRow 2 40 96,.sameRow 2 40 136,.sameRow 2 40 160,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 528,.sameRow 2 66 96,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 66 320,.sameRow 2 73 96,.sameRow 2 73 129,.sameRow 2 73 136,.sameRow 2 73 192,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 73 320]
private theorem FourOnePin16pass234 : chunk FourOnePin16.db FourOnePin16Pins 234 FourOnePin16t234 = true := by decide +kernel
theorem FourOnePin16Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 252 :=
  appendChunk h hs (FourOnePin16Prefix234 h hs) FourOnePin16pass234
private def FourOnePin16t252 : Array Tag := #[.sameRow 2 80 528,.sameRow 2 96 160,.sameRow 2 96 288,.sameRow 2 129 160,.sameRow 2 129 257,.sameRow 2 129 384,.sameRow 2 130 258,.sameRow 2 130 384,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 160,.sameRow 2 136 192,.sameRow 2 144 528,.sameRow 2 160 192,.sameRow 2 160 288,.sameRow 2 160 384,.sameRow 2 192 320,.sameRow 2 192 384]
private theorem FourOnePin16pass252 : chunk FourOnePin16.db FourOnePin16Pins 252 FourOnePin16t252 = true := by decide +kernel
theorem FourOnePin16Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 270 :=
  appendChunk h hs (FourOnePin16Prefix252 h hs) FourOnePin16pass252
private def FourOnePin16t270 : Array Tag := #[.sameRow 2 257 288,.sameRow 2 257 320,.sameRow 2 257 384,.sameRow 2 258 384,.sameRow 2 260 320,.sameRow 2 260 384,.sameRow 2 264 288,.sameRow 2 264 320,.sameRow 2 264 384,.sameRow 2 272 528,.sameRow 2 288 320,.sameRow 2 288 384,.sameRow 2 320 384,.sameRow 2 513 528,.sameRow 2 520 528,.sameRow 2 528 544,.sameRow 2 528 576,.sameRow 2 528 640]
private theorem FourOnePin16pass270 : chunk FourOnePin16.db FourOnePin16Pins 270 FourOnePin16t270 = true := by decide +kernel
theorem FourOnePin16Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 288 :=
  appendChunk h hs (FourOnePin16Prefix270 h hs) FourOnePin16pass270
private def FourOnePin16t288 : Array Tag := #[.sameRow 2 528 768,.sameRow 3 14 68,.sameRow 3 19 34,.sameRow 3 19 37,.sameRow 3 19 80,.sameRow 3 19 257,.sameRow 3 20 37,.sameRow 3 20 48,.sameRow 3 20 68,.sameRow 3 20 260,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 80,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 96,.sameRow 3 34 258,.sameRow 3 37 68]
private theorem FourOnePin16pass288 : chunk FourOnePin16.db FourOnePin16Pins 288 FourOnePin16t288 = true := by decide +kernel
theorem FourOnePin16Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 306 :=
  appendChunk h hs (FourOnePin16Prefix288 h hs) FourOnePin16pass288
private def FourOnePin16t306 : Array Tag := #[.sameRow 3 37 96,.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 40 48,.sameRow 3 40 96,.sameRow 3 40 264,.sameRow 3 40 288,.sameRow 3 48 80,.sameRow 3 48 96,.sameRow 3 48 272,.sameRow 3 48 288,.sameRow 3 66 68,.sameRow 3 66 96,.sameRow 3 66 258,.sameRow 3 68 73,.sameRow 3 68 80,.sameRow 3 68 96,.sameRow 3 68 260]
private theorem FourOnePin16pass306 : chunk FourOnePin16.db FourOnePin16Pins 306 FourOnePin16t306 = true := by decide +kernel
theorem FourOnePin16Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 324 :=
  appendChunk h hs (FourOnePin16Prefix306 h hs) FourOnePin16pass306
private def FourOnePin16t324 : Array Tag := #[.sameRow 3 73 80,.sameRow 3 73 96,.sameRow 3 73 257,.sameRow 3 73 320,.sameRow 3 80 96,.sameRow 3 80 272,.sameRow 3 80 320,.sameRow 3 96 288,.sameRow 3 96 320,.sameRow 3 129 640,.sameRow 3 130 640,.sameRow 3 132 640,.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 257 264,.sameRow 3 257 272]
private theorem FourOnePin16pass324 : chunk FourOnePin16.db FourOnePin16Pins 324 FourOnePin16t324 = true := by decide +kernel
theorem FourOnePin16Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 342 :=
  appendChunk h hs (FourOnePin16Prefix324 h hs) FourOnePin16pass324
private def FourOnePin16t342 : Array Tag := #[.sameRow 3 257 288,.sameRow 3 257 320,.sameRow 3 258 264,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320,.sameRow 3 272 288,.sameRow 3 272 320,.sameRow 3 288 320,.sameRow 3 384 640,.sameRow 3 513 640,.sameRow 3 520 640,.sameRow 3 544 640,.sameRow 3 576 640,.sameRow 3 640 768,.sameBlock 0 1 24]
private theorem FourOnePin16pass342 : chunk FourOnePin16.db FourOnePin16Pins 342 FourOnePin16t342 = true := by decide +kernel
theorem FourOnePin16Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin16Pins,chosen rs p) : Prefix (actual rs) FourOnePin16.db 360 :=
  appendChunk h hs (FourOnePin16Prefix342 h hs) FourOnePin16pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
