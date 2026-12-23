import FourOnePin13G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin13t180 : Array Tag := #[.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 160,.sameRow 1 144 192,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 257 272,.sameRow 1 258 288,.sameRow 1 258 320,.sameRow 1 258 384,.sameRow 1 260 516,.sameRow 1 264 272]
private theorem FourOnePin13pass180 : chunk FourOnePin13.db FourOnePin13Pins 180 FourOnePin13t180 = true := by decide +kernel
theorem FourOnePin13Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 198 :=
  appendChunk h hs (FourOnePin13Prefix180 h hs) FourOnePin13pass180
private def FourOnePin13t198 : Array Tag := #[.sameRow 1 264 288,.sameRow 1 264 320,.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 513 516,.sameRow 1 516 520,.sameRow 1 516 528,.sameRow 1 516 544,.sameRow 1 516 576,.sameRow 1 516 640,.sameRow 1 516 768,.sameRow 2 14 520,.sameRow 2 19 34,.sameRow 2 19 37]
private theorem FourOnePin13pass198 : chunk FourOnePin13.db FourOnePin13Pins 198 FourOnePin13t198 = true := by decide +kernel
theorem FourOnePin13Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 216 :=
  appendChunk h hs (FourOnePin13Prefix198 h hs) FourOnePin13pass198
private def FourOnePin13t216 : Array Tag := #[.sameRow 2 19 48,.sameRow 2 19 66,.sameRow 2 19 129,.sameRow 2 19 130,.sameRow 2 19 144,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 20 37,.sameRow 2 20 48,.sameRow 2 20 68,.sameRow 2 20 80,.sameRow 2 20 132,.sameRow 2 20 144,.sameRow 2 20 260,.sameRow 2 20 272,.sameRow 2 24 520,.sameRow 2 34 37,.sameRow 2 34 48]
private theorem FourOnePin13pass216 : chunk FourOnePin13.db FourOnePin13Pins 216 FourOnePin13t216 = true := by decide +kernel
theorem FourOnePin13Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 234 :=
  appendChunk h hs (FourOnePin13Prefix216 h hs) FourOnePin13pass216
private def FourOnePin13t234 : Array Tag := #[.sameRow 2 34 66,.sameRow 2 34 96,.sameRow 2 34 130,.sameRow 2 34 160,.sameRow 2 34 258,.sameRow 2 34 288,.sameRow 2 37 68,.sameRow 2 37 96,.sameRow 2 37 129,.sameRow 2 37 132,.sameRow 2 37 257,.sameRow 2 37 260,.sameRow 2 37 288,.sameRow 2 40 520,.sameRow 2 48 80,.sameRow 2 48 96,.sameRow 2 48 144,.sameRow 2 48 160]
private theorem FourOnePin13pass234 : chunk FourOnePin13.db FourOnePin13Pins 234 FourOnePin13t234 = true := by decide +kernel
theorem FourOnePin13Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 252 :=
  appendChunk h hs (FourOnePin13Prefix234 h hs) FourOnePin13pass234
private def FourOnePin13t252 : Array Tag := #[.sameRow 2 48 272,.sameRow 2 48 288,.sameRow 2 66 68,.sameRow 2 66 96,.sameRow 2 66 130,.sameRow 2 66 192,.sameRow 2 66 258,.sameRow 2 66 320,.sameRow 2 68 80,.sameRow 2 68 96,.sameRow 2 68 132,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 520,.sameRow 2 80 96,.sameRow 2 80 144,.sameRow 2 80 192,.sameRow 2 80 272]
private theorem FourOnePin13pass252 : chunk FourOnePin13.db FourOnePin13Pins 252 FourOnePin13t252 = true := by decide +kernel
theorem FourOnePin13Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 270 :=
  appendChunk h hs (FourOnePin13Prefix252 h hs) FourOnePin13pass252
private def FourOnePin13t270 : Array Tag := #[.sameRow 2 80 320,.sameRow 2 96 160,.sameRow 2 96 192,.sameRow 2 96 288,.sameRow 2 96 320,.sameRow 2 129 160,.sameRow 2 129 192,.sameRow 2 129 257,.sameRow 2 130 144,.sameRow 2 130 160,.sameRow 2 130 258,.sameRow 2 132 144,.sameRow 2 132 160,.sameRow 2 132 192,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 520,.sameRow 2 144 160]
private theorem FourOnePin13pass270 : chunk FourOnePin13.db FourOnePin13Pins 270 FourOnePin13t270 = true := by decide +kernel
theorem FourOnePin13Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 288 :=
  appendChunk h hs (FourOnePin13Prefix270 h hs) FourOnePin13pass270
private def FourOnePin13t288 : Array Tag := #[.sameRow 2 144 192,.sameRow 2 144 272,.sameRow 2 144 384,.sameRow 2 160 192,.sameRow 2 160 288,.sameRow 2 160 384,.sameRow 2 192 320,.sameRow 2 192 384,.sameRow 2 257 258,.sameRow 2 257 272,.sameRow 2 257 288,.sameRow 2 257 320,.sameRow 2 257 384,.sameRow 2 258 272,.sameRow 2 258 288,.sameRow 2 258 320,.sameRow 2 260 272,.sameRow 2 260 288]
private theorem FourOnePin13pass288 : chunk FourOnePin13.db FourOnePin13Pins 288 FourOnePin13t288 = true := by decide +kernel
theorem FourOnePin13Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 306 :=
  appendChunk h hs (FourOnePin13Prefix288 h hs) FourOnePin13pass288
private def FourOnePin13t306 : Array Tag := #[.sameRow 2 260 320,.sameRow 2 260 384,.sameRow 2 264 520,.sameRow 2 272 288,.sameRow 2 272 320,.sameRow 2 272 384,.sameRow 2 288 320,.sameRow 2 288 384,.sameRow 2 320 384,.sameRow 2 513 520,.sameRow 2 520 528,.sameRow 2 520 544,.sameRow 2 520 576,.sameRow 2 520 640,.sameRow 2 520 768,.sameRow 3 14 24,.sameRow 3 14 34,.sameRow 3 14 40]
private theorem FourOnePin13pass306 : chunk FourOnePin13.db FourOnePin13Pins 306 FourOnePin13t306 = true := by decide +kernel
theorem FourOnePin13Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 324 :=
  appendChunk h hs (FourOnePin13Prefix306 h hs) FourOnePin13pass306
private def FourOnePin13t324 : Array Tag := #[.sameRow 3 14 258,.sameRow 3 14 260,.sameRow 3 14 264,.sameRow 3 19 24,.sameRow 3 19 34,.sameRow 3 19 80,.sameRow 3 19 257,.sameRow 3 20 48,.sameRow 3 20 80,.sameRow 3 20 260,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 73,.sameRow 3 24 80,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 48,.sameRow 3 34 66]
private theorem FourOnePin13pass324 : chunk FourOnePin13.db FourOnePin13Pins 324 FourOnePin13t324 = true := by decide +kernel
theorem FourOnePin13Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 342 :=
  appendChunk h hs (FourOnePin13Prefix324 h hs) FourOnePin13pass324
private def FourOnePin13t342 : Array Tag := #[.sameRow 3 34 96,.sameRow 3 34 258,.sameRow 3 37 48,.sameRow 3 37 68,.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 40 48,.sameRow 3 40 73,.sameRow 3 40 96,.sameRow 3 40 264,.sameRow 3 48 80,.sameRow 3 48 96,.sameRow 3 48 272,.sameRow 3 48 288,.sameRow 3 66 68,.sameRow 3 66 80,.sameRow 3 66 96,.sameRow 3 66 258]
private theorem FourOnePin13pass342 : chunk FourOnePin13.db FourOnePin13Pins 342 FourOnePin13t342 = true := by decide +kernel
theorem FourOnePin13Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 360 :=
  appendChunk h hs (FourOnePin13Prefix342 h hs) FourOnePin13pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
