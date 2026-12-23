import FourOnePin09G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin09t180 : Array Tag := #[.sameRow 1 192 384,.sameRow 1 257 258,.sameRow 1 257 288,.sameRow 1 258 260,.sameRow 1 258 264,.sameRow 1 258 288,.sameRow 1 258 320,.sameRow 1 258 384,.sameRow 1 260 264,.sameRow 1 260 288,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 288,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 528,.sameRow 1 288 320,.sameRow 1 320 384]
private theorem FourOnePin09pass180 : chunk FourOnePin09.db FourOnePin09Pins 180 FourOnePin09t180 = true := by decide +kernel
theorem FourOnePin09Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 198 :=
  appendChunk h hs (FourOnePin09Prefix180 h hs) FourOnePin09pass180
private def FourOnePin09t198 : Array Tag := #[.sameRow 1 514 528,.sameRow 1 516 528,.sameRow 1 520 528,.sameRow 1 528 544,.sameRow 1 528 576,.sameRow 1 528 640,.sameRow 1 528 768,.sameRow 2 14 130,.sameRow 2 14 136,.sameRow 2 14 264,.sameRow 2 19 24,.sameRow 2 19 129,.sameRow 2 19 130,.sameRow 2 19 257,.sameRow 2 19 272,.sameRow 2 20 24,.sameRow 2 20 68,.sameRow 2 20 80]
private theorem FourOnePin09pass198 : chunk FourOnePin09.db FourOnePin09Pins 198 FourOnePin09t198 = true := by decide +kernel
theorem FourOnePin09Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 216 :=
  appendChunk h hs (FourOnePin09Prefix198 h hs) FourOnePin09pass198
private def FourOnePin09t216 : Array Tag := #[.sameRow 2 20 132,.sameRow 2 20 144,.sameRow 2 20 272,.sameRow 2 24 136,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 544,.sameRow 2 37 544,.sameRow 2 40 544,.sameRow 2 48 544,.sameRow 2 66 68,.sameRow 2 66 130,.sameRow 2 68 80,.sameRow 2 68 132,.sameRow 2 68 192,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 129]
private theorem FourOnePin09pass216 : chunk FourOnePin09.db FourOnePin09Pins 216 FourOnePin09t216 = true := by decide +kernel
theorem FourOnePin09Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 234 :=
  appendChunk h hs (FourOnePin09Prefix216 h hs) FourOnePin09pass216
private def FourOnePin09t234 : Array Tag := #[.sameRow 2 73 136,.sameRow 2 73 264,.sameRow 2 80 144,.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 544,.sameRow 2 129 257,.sameRow 2 130 132,.sameRow 2 130 136,.sameRow 2 130 144,.sameRow 2 130 192,.sameRow 2 130 258,.sameRow 2 130 384,.sameRow 2 132 136,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 144,.sameRow 2 136 192]
private theorem FourOnePin09pass234 : chunk FourOnePin09.db FourOnePin09Pins 234 FourOnePin09t234 = true := by decide +kernel
theorem FourOnePin09Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 252 :=
  appendChunk h hs (FourOnePin09Prefix234 h hs) FourOnePin09pass234
private def FourOnePin09t252 : Array Tag := #[.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 272,.sameRow 2 160 544,.sameRow 2 192 320,.sameRow 2 192 384,.sameRow 2 258 260,.sameRow 2 258 264,.sameRow 2 258 272,.sameRow 2 258 320,.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 320,.sameRow 2 264 272,.sameRow 2 264 320,.sameRow 2 264 384,.sameRow 2 272 320,.sameRow 2 272 384]
private theorem FourOnePin09pass252 : chunk FourOnePin09.db FourOnePin09Pins 252 FourOnePin09t252 = true := by decide +kernel
theorem FourOnePin09Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 270 :=
  appendChunk h hs (FourOnePin09Prefix252 h hs) FourOnePin09pass252
private def FourOnePin09t270 : Array Tag := #[.sameRow 2 288 544,.sameRow 2 514 544,.sameRow 2 516 544,.sameRow 2 520 544,.sameRow 2 544 576,.sameRow 2 544 640,.sameRow 2 544 768,.sameRow 3 14 34,.sameRow 3 14 132,.sameRow 3 14 258,.sameRow 3 14 260,.sameRow 3 14 264,.sameRow 3 19 20,.sameRow 3 19 24,.sameRow 3 19 48,.sameRow 3 19 129,.sameRow 3 19 257,.sameRow 3 19 258]
private theorem FourOnePin09pass270 : chunk FourOnePin09.db FourOnePin09Pins 270 FourOnePin09t270 = true := by decide +kernel
theorem FourOnePin09Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 288 :=
  appendChunk h hs (FourOnePin09Prefix270 h hs) FourOnePin09pass270
private def FourOnePin09t288 : Array Tag := #[.sameRow 3 19 272,.sameRow 3 20 132,.sameRow 3 20 260,.sameRow 3 20 272,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 144,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 37,.sameRow 3 34 48,.sameRow 3 34 130,.sameRow 3 34 160,.sameRow 3 34 258,.sameRow 3 34 288,.sameRow 3 37 129,.sameRow 3 37 132,.sameRow 3 37 160]
private theorem FourOnePin09pass288 : chunk FourOnePin09.db FourOnePin09Pins 288 FourOnePin09t288 = true := by decide +kernel
theorem FourOnePin09Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 306 :=
  appendChunk h hs (FourOnePin09Prefix288 h hs) FourOnePin09pass288
private def FourOnePin09t306 : Array Tag := #[.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 37 288,.sameRow 3 40 48,.sameRow 3 40 136,.sameRow 3 40 160,.sameRow 3 40 264,.sameRow 3 40 288,.sameRow 3 48 144,.sameRow 3 48 272,.sameRow 3 48 288,.sameRow 3 66 576,.sameRow 3 68 576,.sameRow 3 73 576,.sameRow 3 80 576,.sameRow 3 96 576,.sameRow 3 129 257,.sameRow 3 130 132]
private theorem FourOnePin09pass306 : chunk FourOnePin09.db FourOnePin09Pins 306 FourOnePin09t306 = true := by decide +kernel
theorem FourOnePin09Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 324 :=
  appendChunk h hs (FourOnePin09Prefix306 h hs) FourOnePin09pass306
private def FourOnePin09t324 : Array Tag := #[.sameRow 3 130 144,.sameRow 3 130 160,.sameRow 3 130 384,.sameRow 3 132 136,.sameRow 3 132 144,.sameRow 3 132 160,.sameRow 3 132 260,.sameRow 3 132 384,.sameRow 3 136 264,.sameRow 3 136 384,.sameRow 3 144 272,.sameRow 3 144 384,.sameRow 3 160 288,.sameRow 3 160 384,.sameRow 3 192 576,.sameRow 3 258 260,.sameRow 3 258 264,.sameRow 3 258 272]
private theorem FourOnePin09pass324 : chunk FourOnePin09.db FourOnePin09Pins 324 FourOnePin09t324 = true := by decide +kernel
theorem FourOnePin09Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 342 :=
  appendChunk h hs (FourOnePin09Prefix324 h hs) FourOnePin09pass324
private def FourOnePin09t342 : Array Tag := #[.sameRow 3 258 288,.sameRow 3 258 384,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 260 384,.sameRow 3 264 384,.sameRow 3 272 288,.sameRow 3 272 384,.sameRow 3 288 384,.sameRow 3 320 576,.sameRow 3 514 576,.sameRow 3 516 576,.sameRow 3 520 576,.sameRow 3 576 640,.sameRow 3 576 768,.sameBlock 0 1 34,.sameBlock 0 1 66]
private theorem FourOnePin09pass342 : chunk FourOnePin09.db FourOnePin09Pins 342 FourOnePin09t342 = true := by decide +kernel
theorem FourOnePin09Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin09Pins,chosen rs p) : Prefix (actual rs) FourOnePin09.db 360 :=
  appendChunk h hs (FourOnePin09Prefix342 h hs) FourOnePin09pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
