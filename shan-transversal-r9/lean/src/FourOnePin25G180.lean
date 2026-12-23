import FourOnePin25G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin25t180 : Array Tag := #[.sameRow 1 129 130,.sameRow 1 129 136,.sameRow 1 129 192,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 144,.sameRow 1 130 192,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 192,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 544]
private theorem FourOnePin25pass180 : chunk FourOnePin25.db FourOnePin25Pins 180 FourOnePin25t180 = true := by decide +kernel
theorem FourOnePin25Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 198 :=
  appendChunk h hs (FourOnePin25Prefix180 h hs) FourOnePin25pass180
private def FourOnePin25t198 : Array Tag := #[.sameRow 1 192 384,.sameRow 1 257 258,.sameRow 1 257 260,.sameRow 1 257 264,.sameRow 1 257 320,.sameRow 1 257 384,.sameRow 1 258 260,.sameRow 1 258 384,.sameRow 1 260 272,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 320,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 544,.sameRow 1 320 384,.sameRow 1 513 544,.sameRow 1 514 544]
private theorem FourOnePin25pass198 : chunk FourOnePin25.db FourOnePin25Pins 198 FourOnePin25t198 = true := by decide +kernel
theorem FourOnePin25Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 216 :=
  appendChunk h hs (FourOnePin25Prefix198 h hs) FourOnePin25pass198
private def FourOnePin25t216 : Array Tag := #[.sameRow 1 516 544,.sameRow 1 520 544,.sameRow 1 544 576,.sameRow 1 544 640,.sameRow 1 544 768,.sameRow 2 14 66,.sameRow 2 14 68,.sameRow 2 14 73,.sameRow 2 14 258,.sameRow 2 14 260,.sameRow 2 14 264,.sameRow 2 19 20,.sameRow 2 19 24,.sameRow 2 19 34,.sameRow 2 19 48,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 257]
private theorem FourOnePin25pass216 : chunk FourOnePin25.db FourOnePin25Pins 216 FourOnePin25t216 = true := by decide +kernel
theorem FourOnePin25Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 234 :=
  appendChunk h hs (FourOnePin25Prefix216 h hs) FourOnePin25pass216
private def FourOnePin25t234 : Array Tag := #[.sameRow 2 19 258,.sameRow 2 19 272,.sameRow 2 20 24,.sameRow 2 20 260,.sameRow 2 24 40,.sameRow 2 24 48,.sameRow 2 24 73,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 48,.sameRow 2 34 66,.sameRow 2 34 96,.sameRow 2 34 258,.sameRow 2 34 288,.sameRow 2 37 40,.sameRow 2 37 96,.sameRow 2 37 260,.sameRow 2 37 288]
private theorem FourOnePin25pass234 : chunk FourOnePin25.db FourOnePin25Pins 234 FourOnePin25t234 = true := by decide +kernel
theorem FourOnePin25Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 252 :=
  appendChunk h hs (FourOnePin25Prefix234 h hs) FourOnePin25pass234
private def FourOnePin25t252 : Array Tag := #[.sameRow 2 40 48,.sameRow 2 40 73,.sameRow 2 40 96,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 96,.sameRow 2 48 288,.sameRow 2 66 68,.sameRow 2 66 73,.sameRow 2 66 96,.sameRow 2 66 258,.sameRow 2 66 320,.sameRow 2 68 80,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 73 320]
private theorem FourOnePin25pass252 : chunk FourOnePin25.db FourOnePin25Pins 252 FourOnePin25t252 = true := by decide +kernel
theorem FourOnePin25Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 270 :=
  appendChunk h hs (FourOnePin25Prefix252 h hs) FourOnePin25pass252
private def FourOnePin25t270 : Array Tag := #[.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 288,.sameRow 2 96 320,.sameRow 2 129 640,.sameRow 2 130 640,.sameRow 2 132 640,.sameRow 2 136 640,.sameRow 2 144 640,.sameRow 2 160 640,.sameRow 2 192 640,.sameRow 2 257 260,.sameRow 2 257 264,.sameRow 2 257 272,.sameRow 2 257 320,.sameRow 2 258 260,.sameRow 2 258 264,.sameRow 2 258 272]
private theorem FourOnePin25pass270 : chunk FourOnePin25.db FourOnePin25Pins 270 FourOnePin25t270 = true := by decide +kernel
theorem FourOnePin25Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 288 :=
  appendChunk h hs (FourOnePin25Prefix270 h hs) FourOnePin25pass270
private def FourOnePin25t288 : Array Tag := #[.sameRow 2 258 288,.sameRow 2 258 320,.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 288,.sameRow 2 260 320,.sameRow 2 264 272,.sameRow 2 264 288,.sameRow 2 264 320,.sameRow 2 272 288,.sameRow 2 288 320,.sameRow 2 384 640,.sameRow 2 513 640,.sameRow 2 514 640,.sameRow 2 516 640,.sameRow 2 520 640,.sameRow 2 576 640,.sameRow 2 640 768]
private theorem FourOnePin25pass288 : chunk FourOnePin25.db FourOnePin25Pins 288 FourOnePin25t288 = true := by decide +kernel
theorem FourOnePin25Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 306 :=
  appendChunk h hs (FourOnePin25Prefix288 h hs) FourOnePin25pass288
private def FourOnePin25t306 : Array Tag := #[.sameRow 3 14 66,.sameRow 3 14 68,.sameRow 3 14 130,.sameRow 3 19 24,.sameRow 3 19 66,.sameRow 3 19 73,.sameRow 3 19 129,.sameRow 3 19 130,.sameRow 3 20 48,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 132,.sameRow 3 20 144,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 80,.sameRow 3 24 136,.sameRow 3 24 144]
private theorem FourOnePin25pass306 : chunk FourOnePin25.db FourOnePin25Pins 306 FourOnePin25t306 = true := by decide +kernel
theorem FourOnePin25Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 324 :=
  appendChunk h hs (FourOnePin25Prefix306 h hs) FourOnePin25pass306
private def FourOnePin25t324 : Array Tag := #[.sameRow 3 34 37,.sameRow 3 34 66,.sameRow 3 34 130,.sameRow 3 34 160,.sameRow 3 37 40,.sameRow 3 37 68,.sameRow 3 37 96,.sameRow 3 37 129,.sameRow 3 37 132,.sameRow 3 37 160,.sameRow 3 40 48,.sameRow 3 40 96,.sameRow 3 40 136,.sameRow 3 40 160,.sameRow 3 48 96,.sameRow 3 66 68,.sameRow 3 66 73,.sameRow 3 66 80]
private theorem FourOnePin25pass324 : chunk FourOnePin25.db FourOnePin25Pins 324 FourOnePin25t324 = true := by decide +kernel
theorem FourOnePin25Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 342 :=
  appendChunk h hs (FourOnePin25Prefix324 h hs) FourOnePin25pass324
private def FourOnePin25t342 : Array Tag := #[.sameRow 3 66 96,.sameRow 3 66 130,.sameRow 3 66 192,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 73 129,.sameRow 3 73 136,.sameRow 3 73 192,.sameRow 3 80 144,.sameRow 3 96 160,.sameRow 3 96 192,.sameRow 3 129 130,.sameRow 3 129 132,.sameRow 3 129 136,.sameRow 3 129 144,.sameRow 3 129 160,.sameRow 3 129 192,.sameRow 3 130 132]
private theorem FourOnePin25pass342 : chunk FourOnePin25.db FourOnePin25Pins 342 FourOnePin25t342 = true := by decide +kernel
theorem FourOnePin25Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin25Pins,chosen rs p) : Prefix (actual rs) FourOnePin25.db 360 :=
  appendChunk h hs (FourOnePin25Prefix342 h hs) FourOnePin25pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
