import FourOnePin23G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin23t180 : Array Tag := #[.sameRow 1 66 320,.sameRow 1 68 80,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 260,.sameRow 1 68 320,.sameRow 1 73 129,.sameRow 1 73 136,.sameRow 1 73 192,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320,.sameRow 1 80 144,.sameRow 1 80 192,.sameRow 1 80 272,.sameRow 1 80 320,.sameRow 1 96 544,.sameRow 1 129 130]
private theorem FourOnePin23pass180 : chunk FourOnePin23.db FourOnePin23Pins 180 FourOnePin23t180 = true := by decide +kernel
theorem FourOnePin23Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 198 :=
  appendChunk h hs (FourOnePin23Prefix180 h hs) FourOnePin23pass180
private def FourOnePin23t198 : Array Tag := #[.sameRow 1 129 136,.sameRow 1 129 144,.sameRow 1 129 192,.sameRow 1 129 257,.sameRow 1 129 384,.sameRow 1 130 132,.sameRow 1 130 136,.sameRow 1 130 192,.sameRow 1 130 258,.sameRow 1 132 144,.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 144,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 192]
private theorem FourOnePin23pass198 : chunk FourOnePin23.db FourOnePin23Pins 198 FourOnePin23t198 = true := by decide +kernel
theorem FourOnePin23Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 216 :=
  appendChunk h hs (FourOnePin23Prefix198 h hs) FourOnePin23pass198
private def FourOnePin23t216 : Array Tag := #[.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 544,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 257 258,.sameRow 1 257 260,.sameRow 1 257 264,.sameRow 1 257 320,.sameRow 1 257 384,.sameRow 1 258 260,.sameRow 1 258 264,.sameRow 1 258 320,.sameRow 1 260 264,.sameRow 1 260 272,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 272]
private theorem FourOnePin23pass216 : chunk FourOnePin23.db FourOnePin23Pins 216 FourOnePin23t216 = true := by decide +kernel
theorem FourOnePin23Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 234 :=
  appendChunk h hs (FourOnePin23Prefix216 h hs) FourOnePin23pass216
private def FourOnePin23t234 : Array Tag := #[.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 544,.sameRow 1 320 384,.sameRow 1 513 544,.sameRow 1 516 544,.sameRow 1 520 544,.sameRow 1 528 544,.sameRow 1 544 576,.sameRow 1 544 640,.sameRow 1 544 768,.sameRow 2 14 19,.sameRow 2 14 34,.sameRow 2 14 37,.sameRow 2 14 68,.sameRow 2 14 73]
private theorem FourOnePin23pass234 : chunk FourOnePin23.db FourOnePin23Pins 234 FourOnePin23t234 = true := by decide +kernel
theorem FourOnePin23Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 252 :=
  appendChunk h hs (FourOnePin23Prefix234 h hs) FourOnePin23pass234
private def FourOnePin23t252 : Array Tag := #[.sameRow 2 14 260,.sameRow 2 14 264,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 19 272,.sameRow 2 20 37,.sameRow 2 20 48,.sameRow 2 20 68,.sameRow 2 20 80,.sameRow 2 20 260,.sameRow 2 20 272,.sameRow 2 24 40,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 66,.sameRow 2 34 258]
private theorem FourOnePin23pass252 : chunk FourOnePin23.db FourOnePin23Pins 252 FourOnePin23t252 = true := by decide +kernel
theorem FourOnePin23Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 270 :=
  appendChunk h hs (FourOnePin23Prefix252 h hs) FourOnePin23pass252
private def FourOnePin23t270 : Array Tag := #[.sameRow 2 34 288,.sameRow 2 37 48,.sameRow 2 37 68,.sameRow 2 37 257,.sameRow 2 40 48,.sameRow 2 40 96,.sameRow 2 40 264,.sameRow 2 40 288,.sameRow 2 48 96,.sameRow 2 48 288,.sameRow 2 66 258,.sameRow 2 68 80,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 80,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 80 272]
private theorem FourOnePin23pass270 : chunk FourOnePin23.db FourOnePin23Pins 270 FourOnePin23t270 = true := by decide +kernel
theorem FourOnePin23Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 288 :=
  appendChunk h hs (FourOnePin23Prefix270 h hs) FourOnePin23pass270
private def FourOnePin23t288 : Array Tag := #[.sameRow 2 80 320,.sameRow 2 96 288,.sameRow 2 129 640,.sameRow 2 130 640,.sameRow 2 132 640,.sameRow 2 136 640,.sameRow 2 144 640,.sameRow 2 160 640,.sameRow 2 192 640,.sameRow 2 257 272,.sameRow 2 257 288,.sameRow 2 258 288,.sameRow 2 258 320,.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 288,.sameRow 2 264 272,.sameRow 2 264 288]
private theorem FourOnePin23pass288 : chunk FourOnePin23.db FourOnePin23Pins 288 FourOnePin23t288 = true := by decide +kernel
theorem FourOnePin23Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 306 :=
  appendChunk h hs (FourOnePin23Prefix288 h hs) FourOnePin23pass288
private def FourOnePin23t306 : Array Tag := #[.sameRow 2 264 320,.sameRow 2 288 320,.sameRow 2 384 640,.sameRow 2 513 640,.sameRow 2 516 640,.sameRow 2 520 640,.sameRow 2 528 640,.sameRow 2 576 640,.sameRow 2 640 768,.sameRow 3 14 19,.sameRow 3 14 40,.sameRow 3 14 66,.sameRow 3 14 68,.sameRow 3 14 73,.sameRow 3 14 130,.sameRow 3 14 132,.sameRow 3 14 136,.sameRow 3 19 20]
private theorem FourOnePin23pass306 : chunk FourOnePin23.db FourOnePin23Pins 306 FourOnePin23t306 = true := by decide +kernel
theorem FourOnePin23Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 324 :=
  appendChunk h hs (FourOnePin23Prefix306 h hs) FourOnePin23pass306
private def FourOnePin23t324 : Array Tag := #[.sameRow 3 19 24,.sameRow 3 19 66,.sameRow 3 19 80,.sameRow 3 19 129,.sameRow 3 19 130,.sameRow 3 19 144,.sameRow 3 20 24,.sameRow 3 20 37,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 132,.sameRow 3 20 144,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 73,.sameRow 3 24 80,.sameRow 3 24 136,.sameRow 3 24 144]
private theorem FourOnePin23pass324 : chunk FourOnePin23.db FourOnePin23Pins 324 FourOnePin23t324 = true := by decide +kernel
theorem FourOnePin23Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 342 :=
  appendChunk h hs (FourOnePin23Prefix324 h hs) FourOnePin23pass324
private def FourOnePin23t342 : Array Tag := #[.sameRow 3 34 37,.sameRow 3 34 130,.sameRow 3 34 160,.sameRow 3 37 40,.sameRow 3 37 68,.sameRow 3 37 73,.sameRow 3 37 96,.sameRow 3 37 129,.sameRow 3 37 160,.sameRow 3 40 48,.sameRow 3 40 73,.sameRow 3 40 96,.sameRow 3 40 136,.sameRow 3 40 160,.sameRow 3 48 96,.sameRow 3 48 160,.sameRow 3 66 68,.sameRow 3 66 73]
private theorem FourOnePin23pass342 : chunk FourOnePin23.db FourOnePin23Pins 342 FourOnePin23t342 = true := by decide +kernel
theorem FourOnePin23Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin23Pins,chosen rs p) : Prefix (actual rs) FourOnePin23.db 360 :=
  appendChunk h hs (FourOnePin23Prefix342 h hs) FourOnePin23pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
