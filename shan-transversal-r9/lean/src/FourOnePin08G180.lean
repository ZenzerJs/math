import FourOnePin08G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin08t180 : Array Tag := #[.sameRow 1 40 288,.sameRow 1 48 80,.sameRow 1 48 96,.sameRow 1 48 144,.sameRow 1 48 160,.sameRow 1 48 272,.sameRow 1 48 288,.sameRow 1 66 514,.sameRow 1 68 73,.sameRow 1 68 80,.sameRow 1 68 96,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 260,.sameRow 1 68 320,.sameRow 1 73 96,.sameRow 1 73 129,.sameRow 1 73 136]
private theorem FourOnePin08pass180 : chunk FourOnePin08.db FourOnePin08Pins 180 FourOnePin08t180 = true := by decide +kernel
theorem FourOnePin08Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 198 :=
  appendChunk h hs (FourOnePin08Prefix180 h hs) FourOnePin08pass180
private def FourOnePin08t198 : Array Tag := #[.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320,.sameRow 1 80 96,.sameRow 1 80 144,.sameRow 1 80 192,.sameRow 1 80 272,.sameRow 1 80 320,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320,.sameRow 1 129 257,.sameRow 1 130 514,.sameRow 1 132 136,.sameRow 1 132 144,.sameRow 1 132 160]
private theorem FourOnePin08pass198 : chunk FourOnePin08.db FourOnePin08Pins 198 FourOnePin08t198 = true := by decide +kernel
theorem FourOnePin08Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 216 :=
  appendChunk h hs (FourOnePin08Prefix198 h hs) FourOnePin08pass198
private def FourOnePin08t216 : Array Tag := #[.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 144,.sameRow 1 136 160,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 144 160,.sameRow 1 144 192,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 258 514,.sameRow 1 260 264]
private theorem FourOnePin08pass216 : chunk FourOnePin08.db FourOnePin08Pins 216 FourOnePin08t216 = true := by decide +kernel
theorem FourOnePin08Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 234 :=
  appendChunk h hs (FourOnePin08Prefix216 h hs) FourOnePin08pass216
private def FourOnePin08t234 : Array Tag := #[.sameRow 1 260 272,.sameRow 1 260 288,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 272,.sameRow 1 264 288,.sameRow 1 264 384,.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576]
private theorem FourOnePin08pass234 : chunk FourOnePin08.db FourOnePin08Pins 234 FourOnePin08t234 = true := by decide +kernel
theorem FourOnePin08Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 252 :=
  appendChunk h hs (FourOnePin08Prefix234 h hs) FourOnePin08pass234
private def FourOnePin08t252 : Array Tag := #[.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 14 19,.sameRow 2 14 20,.sameRow 2 14 24,.sameRow 2 14 34,.sameRow 2 14 37,.sameRow 2 14 66,.sameRow 2 14 68,.sameRow 2 19 20,.sameRow 2 19 24,.sameRow 2 19 34,.sameRow 2 19 37,.sameRow 2 19 48,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 80,.sameRow 2 19 257]
private theorem FourOnePin08pass252 : chunk FourOnePin08.db FourOnePin08Pins 252 FourOnePin08t252 = true := by decide +kernel
theorem FourOnePin08Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 270 :=
  appendChunk h hs (FourOnePin08Prefix252 h hs) FourOnePin08pass252
private def FourOnePin08t270 : Array Tag := #[.sameRow 2 19 258,.sameRow 2 19 272,.sameRow 2 20 24,.sameRow 2 20 37,.sameRow 2 20 48,.sameRow 2 20 68,.sameRow 2 20 80,.sameRow 2 20 260,.sameRow 2 20 272,.sameRow 2 24 40,.sameRow 2 24 48,.sameRow 2 24 73,.sameRow 2 24 80,.sameRow 2 24 264,.sameRow 2 34 40,.sameRow 2 34 66,.sameRow 2 34 96,.sameRow 2 34 258]
private theorem FourOnePin08pass270 : chunk FourOnePin08.db FourOnePin08Pins 270 FourOnePin08t270 = true := by decide +kernel
theorem FourOnePin08Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 288 :=
  appendChunk h hs (FourOnePin08Prefix270 h hs) FourOnePin08pass270
private def FourOnePin08t288 : Array Tag := #[.sameRow 2 37 40,.sameRow 2 37 48,.sameRow 2 37 68,.sameRow 2 37 73,.sameRow 2 37 96,.sameRow 2 37 257,.sameRow 2 37 260,.sameRow 2 40 48,.sameRow 2 40 73,.sameRow 2 40 96,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 80,.sameRow 2 48 96,.sameRow 2 48 288,.sameRow 2 66 96,.sameRow 2 66 258,.sameRow 2 68 73]
private theorem FourOnePin08pass288 : chunk FourOnePin08.db FourOnePin08Pins 288 FourOnePin08t288 = true := by decide +kernel
theorem FourOnePin08Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 306 :=
  appendChunk h hs (FourOnePin08Prefix288 h hs) FourOnePin08pass288
private def FourOnePin08t306 : Array Tag := #[.sameRow 2 68 80,.sameRow 2 68 96,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 80,.sameRow 2 73 96,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 73 320,.sameRow 2 80 96,.sameRow 2 80 320,.sameRow 2 96 288,.sameRow 2 96 320,.sameRow 2 130 640,.sameRow 2 132 640,.sameRow 2 136 640,.sameRow 2 144 640,.sameRow 2 160 640]
private theorem FourOnePin08pass306 : chunk FourOnePin08.db FourOnePin08Pins 306 FourOnePin08t306 = true := by decide +kernel
theorem FourOnePin08Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 324 :=
  appendChunk h hs (FourOnePin08Prefix306 h hs) FourOnePin08pass306
private def FourOnePin08t324 : Array Tag := #[.sameRow 2 192 640,.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 288,.sameRow 2 260 320,.sameRow 2 264 272,.sameRow 2 264 288,.sameRow 2 264 320,.sameRow 2 272 288,.sameRow 2 272 320,.sameRow 2 288 320,.sameRow 2 384 640,.sameRow 2 516 640,.sameRow 2 520 640,.sameRow 2 528 640,.sameRow 2 544 640,.sameRow 2 576 640,.sameRow 2 640 768]
private theorem FourOnePin08pass324 : chunk FourOnePin08.db FourOnePin08Pins 324 FourOnePin08t324 = true := by decide +kernel
theorem FourOnePin08Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 342 :=
  appendChunk h hs (FourOnePin08Prefix324 h hs) FourOnePin08pass324
private def FourOnePin08t342 : Array Tag := #[.sameRow 3 14 19,.sameRow 3 14 20,.sameRow 3 14 24,.sameRow 3 14 34,.sameRow 3 14 37,.sameRow 3 14 40,.sameRow 3 14 66,.sameRow 3 14 68,.sameRow 3 14 73,.sameRow 3 14 130,.sameRow 3 14 136,.sameRow 3 19 20,.sameRow 3 19 34,.sameRow 3 19 37,.sameRow 3 19 48,.sameRow 3 19 66,.sameRow 3 19 129,.sameRow 3 19 130]
private theorem FourOnePin08pass342 : chunk FourOnePin08.db FourOnePin08Pins 342 FourOnePin08t342 = true := by decide +kernel
theorem FourOnePin08Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 360 :=
  appendChunk h hs (FourOnePin08Prefix342 h hs) FourOnePin08pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
