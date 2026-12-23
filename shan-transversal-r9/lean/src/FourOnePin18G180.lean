import FourOnePin18G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin18t180 : Array Tag := #[.sameRow 1 68 516,.sameRow 1 73 80,.sameRow 1 73 96,.sameRow 1 73 129,.sameRow 1 73 136,.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320,.sameRow 1 80 96,.sameRow 1 80 144,.sameRow 1 80 192,.sameRow 1 80 272,.sameRow 1 80 320,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320]
private theorem FourOnePin18pass180 : chunk FourOnePin18.db FourOnePin18Pins 180 FourOnePin18t180 = true := by decide +kernel
theorem FourOnePin18Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 198 :=
  appendChunk h hs (FourOnePin18Prefix180 h hs) FourOnePin18pass180
private def FourOnePin18t198 : Array Tag := #[.sameRow 1 129 136,.sameRow 1 129 144,.sameRow 1 129 192,.sameRow 1 129 257,.sameRow 1 130 136,.sameRow 1 130 144,.sameRow 1 130 160,.sameRow 1 130 192,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 516,.sameRow 1 136 144,.sameRow 1 136 160,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 160,.sameRow 1 144 192]
private theorem FourOnePin18pass198 : chunk FourOnePin18.db FourOnePin18Pins 198 FourOnePin18t198 = true := by decide +kernel
theorem FourOnePin18Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 216 :=
  appendChunk h hs (FourOnePin18Prefix198 h hs) FourOnePin18pass198
private def FourOnePin18t216 : Array Tag := #[.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 192,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 257 264,.sameRow 1 257 272,.sameRow 1 257 288,.sameRow 1 257 320,.sameRow 1 257 384,.sameRow 1 258 272,.sameRow 1 258 288,.sameRow 1 258 384,.sameRow 1 260 516,.sameRow 1 264 272,.sameRow 1 264 288]
private theorem FourOnePin18pass216 : chunk FourOnePin18.db FourOnePin18Pins 216 FourOnePin18t216 = true := by decide +kernel
theorem FourOnePin18Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 234 :=
  appendChunk h hs (FourOnePin18Prefix216 h hs) FourOnePin18pass216
private def FourOnePin18t234 : Array Tag := #[.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 288,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 513 516,.sameRow 1 516 520,.sameRow 1 516 528,.sameRow 1 516 544,.sameRow 1 516 576,.sameRow 1 516 640,.sameRow 1 516 768,.sameRow 2 14 19,.sameRow 2 14 20,.sameRow 2 14 34]
private theorem FourOnePin18pass234 : chunk FourOnePin18.db FourOnePin18Pins 234 FourOnePin18t234 = true := by decide +kernel
theorem FourOnePin18Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 252 :=
  appendChunk h hs (FourOnePin18Prefix234 h hs) FourOnePin18pass234
private def FourOnePin18t252 : Array Tag := #[.sameRow 2 14 37,.sameRow 2 14 66,.sameRow 2 14 68,.sameRow 2 19 20,.sameRow 2 19 34,.sameRow 2 19 37,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 20 24,.sameRow 2 20 37,.sameRow 2 20 48,.sameRow 2 20 68,.sameRow 2 20 80,.sameRow 2 20 260,.sameRow 2 20 272,.sameRow 2 24 40]
private theorem FourOnePin18pass252 : chunk FourOnePin18.db FourOnePin18Pins 252 FourOnePin18t252 = true := by decide +kernel
theorem FourOnePin18Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 270 :=
  appendChunk h hs (FourOnePin18Prefix252 h hs) FourOnePin18pass252
private def FourOnePin18t270 : Array Tag := #[.sameRow 2 24 48,.sameRow 2 24 73,.sameRow 2 24 80,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 37,.sameRow 2 34 40,.sameRow 2 34 48,.sameRow 2 34 66,.sameRow 2 34 96,.sameRow 2 34 258,.sameRow 2 34 288,.sameRow 2 37 68,.sameRow 2 37 73,.sameRow 2 37 257,.sameRow 2 37 260,.sameRow 2 37 288,.sameRow 2 40 48]
private theorem FourOnePin18pass270 : chunk FourOnePin18.db FourOnePin18Pins 270 FourOnePin18t270 = true := by decide +kernel
theorem FourOnePin18Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 288 :=
  appendChunk h hs (FourOnePin18Prefix270 h hs) FourOnePin18pass270
private def FourOnePin18t288 : Array Tag := #[.sameRow 2 40 73,.sameRow 2 40 96,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 80,.sameRow 2 48 96,.sameRow 2 48 272,.sameRow 2 48 288,.sameRow 2 66 68,.sameRow 2 66 80,.sameRow 2 66 96,.sameRow 2 66 258,.sameRow 2 68 260,.sameRow 2 73 80,.sameRow 2 73 96,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 80 96]
private theorem FourOnePin18pass288 : chunk FourOnePin18.db FourOnePin18Pins 288 FourOnePin18t288 = true := by decide +kernel
theorem FourOnePin18Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 306 :=
  appendChunk h hs (FourOnePin18Prefix288 h hs) FourOnePin18pass288
private def FourOnePin18t306 : Array Tag := #[.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 288,.sameRow 2 96 320,.sameRow 2 129 640,.sameRow 2 130 640,.sameRow 2 132 640,.sameRow 2 136 640,.sameRow 2 144 640,.sameRow 2 160 640,.sameRow 2 192 640,.sameRow 2 257 272,.sameRow 2 257 288,.sameRow 2 264 272,.sameRow 2 264 288,.sameRow 2 264 320,.sameRow 2 272 288,.sameRow 2 272 320]
private theorem FourOnePin18pass306 : chunk FourOnePin18.db FourOnePin18Pins 306 FourOnePin18t306 = true := by decide +kernel
theorem FourOnePin18Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 324 :=
  appendChunk h hs (FourOnePin18Prefix306 h hs) FourOnePin18pass306
private def FourOnePin18t324 : Array Tag := #[.sameRow 2 288 320,.sameRow 2 384 640,.sameRow 2 513 640,.sameRow 2 520 640,.sameRow 2 528 640,.sameRow 2 544 640,.sameRow 2 576 640,.sameRow 2 640 768,.sameRow 3 14 19,.sameRow 3 14 20,.sameRow 3 14 34,.sameRow 3 14 37,.sameRow 3 14 40,.sameRow 3 14 66,.sameRow 3 14 68,.sameRow 3 14 130,.sameRow 3 14 132,.sameRow 3 19 20]
private theorem FourOnePin18pass324 : chunk FourOnePin18.db FourOnePin18Pins 324 FourOnePin18t324 = true := by decide +kernel
theorem FourOnePin18Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 342 :=
  appendChunk h hs (FourOnePin18Prefix324 h hs) FourOnePin18pass324
private def FourOnePin18t342 : Array Tag := #[.sameRow 3 19 24,.sameRow 3 19 34,.sameRow 3 19 37,.sameRow 3 19 48,.sameRow 3 19 66,.sameRow 3 19 73,.sameRow 3 19 129,.sameRow 3 19 130,.sameRow 3 19 144,.sameRow 3 20 37,.sameRow 3 20 48,.sameRow 3 20 68,.sameRow 3 20 132,.sameRow 3 20 144,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 73,.sameRow 3 24 80]
private theorem FourOnePin18pass342 : chunk FourOnePin18.db FourOnePin18Pins 342 FourOnePin18t342 = true := by decide +kernel
theorem FourOnePin18Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin18Pins,chosen rs p) : Prefix (actual rs) FourOnePin18.db 360 :=
  appendChunk h hs (FourOnePin18Prefix342 h hs) FourOnePin18pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
