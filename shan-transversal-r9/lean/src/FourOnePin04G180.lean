import FourOnePin04G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin04t180 : Array Tag := #[.sameRow 2 19 528,.sameRow 2 20 528,.sameRow 2 24 528,.sameRow 2 34 40,.sameRow 2 34 66,.sameRow 2 34 130,.sameRow 2 34 160,.sameRow 2 34 258,.sameRow 2 37 40,.sameRow 2 37 129,.sameRow 2 37 160,.sameRow 2 37 257,.sameRow 2 37 260,.sameRow 2 37 288,.sameRow 2 40 96,.sameRow 2 40 160,.sameRow 2 40 288,.sameRow 2 48 528]
private theorem FourOnePin04pass180 : chunk FourOnePin04.db FourOnePin04Pins 180 FourOnePin04t180 = true := by decide +kernel
theorem FourOnePin04Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 198 :=
  appendChunk h hs (FourOnePin04Prefix180 h hs) FourOnePin04pass180
private def FourOnePin04t198 : Array Tag := #[.sameRow 2 66 68,.sameRow 2 66 130,.sameRow 2 66 192,.sameRow 2 66 258,.sameRow 2 66 320,.sameRow 2 68 132,.sameRow 2 68 260,.sameRow 2 73 136,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 80 528,.sameRow 2 96 160,.sameRow 2 96 192,.sameRow 2 96 288,.sameRow 2 129 257,.sameRow 2 130 132,.sameRow 2 130 258,.sameRow 2 130 384]
private theorem FourOnePin04pass198 : chunk FourOnePin04.db FourOnePin04Pins 198 FourOnePin04t198 = true := by decide +kernel
theorem FourOnePin04Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 216 :=
  appendChunk h hs (FourOnePin04Prefix198 h hs) FourOnePin04pass198
private def FourOnePin04t216 : Array Tag := #[.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 160,.sameRow 2 136 192,.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 528,.sameRow 2 160 192,.sameRow 2 160 288,.sameRow 2 192 320,.sameRow 2 192 384,.sameRow 2 257 258,.sameRow 2 257 260,.sameRow 2 257 264,.sameRow 2 257 288,.sameRow 2 257 320,.sameRow 2 257 384,.sameRow 2 258 384]
private theorem FourOnePin04pass216 : chunk FourOnePin04.db FourOnePin04Pins 216 FourOnePin04t216 = true := by decide +kernel
theorem FourOnePin04Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 234 :=
  appendChunk h hs (FourOnePin04Prefix216 h hs) FourOnePin04pass216
private def FourOnePin04t234 : Array Tag := #[.sameRow 2 260 384,.sameRow 2 264 288,.sameRow 2 264 320,.sameRow 2 264 384,.sameRow 2 272 528,.sameRow 2 320 384,.sameRow 2 516 528,.sameRow 2 520 528,.sameRow 2 528 544,.sameRow 2 528 576,.sameRow 2 528 640,.sameRow 2 528 768,.sameRow 3 14 19,.sameRow 3 14 66,.sameRow 3 14 68,.sameRow 3 14 73,.sameRow 3 14 132,.sameRow 3 14 264]
private theorem FourOnePin04pass234 : chunk FourOnePin04.db FourOnePin04Pins 234 FourOnePin04t234 = true := by decide +kernel
theorem FourOnePin04Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 252 :=
  appendChunk h hs (FourOnePin04Prefix234 h hs) FourOnePin04pass234
private def FourOnePin04t252 : Array Tag := #[.sameRow 3 19 66,.sameRow 3 19 73,.sameRow 3 19 80,.sameRow 3 19 129,.sameRow 3 19 130,.sameRow 3 19 257,.sameRow 3 19 258,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 132,.sameRow 3 20 144,.sameRow 3 20 260,.sameRow 3 20 272,.sameRow 3 24 73,.sameRow 3 24 80,.sameRow 3 24 136,.sameRow 3 24 144,.sameRow 3 24 264]
private theorem FourOnePin04pass252 : chunk FourOnePin04.db FourOnePin04Pins 252 FourOnePin04t252 = true := by decide +kernel
theorem FourOnePin04Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 270 :=
  appendChunk h hs (FourOnePin04Prefix252 h hs) FourOnePin04pass252
private def FourOnePin04t270 : Array Tag := #[.sameRow 3 24 272,.sameRow 3 34 544,.sameRow 3 37 544,.sameRow 3 40 544,.sameRow 3 48 544,.sameRow 3 66 80,.sameRow 3 66 130,.sameRow 3 66 258,.sameRow 3 68 80,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 68 260,.sameRow 3 68 320,.sameRow 3 73 80,.sameRow 3 73 136,.sameRow 3 73 264,.sameRow 3 73 320,.sameRow 3 80 144]
private theorem FourOnePin04pass270 : chunk FourOnePin04.db FourOnePin04Pins 270 FourOnePin04t270 = true := by decide +kernel
theorem FourOnePin04Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 288 :=
  appendChunk h hs (FourOnePin04Prefix270 h hs) FourOnePin04pass270
private def FourOnePin04t288 : Array Tag := #[.sameRow 3 80 192,.sameRow 3 80 272,.sameRow 3 80 320,.sameRow 3 96 544,.sameRow 3 129 257,.sameRow 3 130 258,.sameRow 3 130 384,.sameRow 3 132 136,.sameRow 3 132 144,.sameRow 3 132 192,.sameRow 3 132 260,.sameRow 3 132 384,.sameRow 3 136 144,.sameRow 3 136 192,.sameRow 3 136 264,.sameRow 3 136 384,.sameRow 3 144 192,.sameRow 3 144 272]
private theorem FourOnePin04pass288 : chunk FourOnePin04.db FourOnePin04Pins 288 FourOnePin04t288 = true := by decide +kernel
theorem FourOnePin04Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 306 :=
  appendChunk h hs (FourOnePin04Prefix288 h hs) FourOnePin04pass288
private def FourOnePin04t306 : Array Tag := #[.sameRow 3 144 384,.sameRow 3 160 544,.sameRow 3 192 320,.sameRow 3 192 384,.sameRow 3 258 264,.sameRow 3 258 384,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 320,.sameRow 3 260 384,.sameRow 3 264 272,.sameRow 3 264 320,.sameRow 3 264 384,.sameRow 3 272 320,.sameRow 3 272 384,.sameRow 3 288 544,.sameRow 3 320 384,.sameRow 3 516 544]
private theorem FourOnePin04pass306 : chunk FourOnePin04.db FourOnePin04Pins 306 FourOnePin04t306 = true := by decide +kernel
theorem FourOnePin04Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 324 :=
  appendChunk h hs (FourOnePin04Prefix306 h hs) FourOnePin04pass306
private def FourOnePin04t324 : Array Tag := #[.sameRow 3 520 544,.sameRow 3 544 576,.sameRow 3 544 640,.sameRow 3 544 768,.sameBlock 0 1 20,.sameBlock 0 1 24,.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 68,.sameBlock 0 1 80,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 272,.sameBlock 0 1 288]
private theorem FourOnePin04pass324 : chunk FourOnePin04.db FourOnePin04Pins 324 FourOnePin04t324 = true := by decide +kernel
theorem FourOnePin04Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 342 :=
  appendChunk h hs (FourOnePin04Prefix324 h hs) FourOnePin04pass324
private def FourOnePin04t342 : Array Tag := #[.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 2 40,.sameBlock 0 2 66,.sameBlock 0 2 68,.sameBlock 0 2 96,.sameBlock 0 2 130,.sameBlock 0 2 132,.sameBlock 0 2 136,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 3 20]
private theorem FourOnePin04pass342 : chunk FourOnePin04.db FourOnePin04Pins 342 FourOnePin04t342 = true := by decide +kernel
theorem FourOnePin04Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin04Pins,chosen rs p) : Prefix (actual rs) FourOnePin04.db 360 :=
  appendChunk h hs (FourOnePin04Prefix342 h hs) FourOnePin04pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
