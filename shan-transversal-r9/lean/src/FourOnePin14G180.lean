import FourOnePin14G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin14t180 : Array Tag := #[.sameRow 1 272 384,.sameRow 1 288 320,.sameRow 1 288 384,.sameRow 1 320 384,.sameRow 1 513 516,.sameRow 1 516 520,.sameRow 1 516 528,.sameRow 1 516 544,.sameRow 1 516 576,.sameRow 1 516 640,.sameRow 1 516 768,.sameRow 2 14 136,.sameRow 2 14 258,.sameRow 2 14 264,.sameRow 2 19 528,.sameRow 2 20 528,.sameRow 2 24 528,.sameRow 2 34 66]
private theorem FourOnePin14pass180 : chunk FourOnePin14.db FourOnePin14Pins 180 FourOnePin14t180 = true := by decide +kernel
theorem FourOnePin14Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 198 :=
  appendChunk h hs (FourOnePin14Prefix180 h hs) FourOnePin14pass180
private def FourOnePin14t198 : Array Tag := #[.sameRow 2 34 96,.sameRow 2 34 130,.sameRow 2 34 258,.sameRow 2 37 68,.sameRow 2 37 96,.sameRow 2 37 132,.sameRow 2 40 96,.sameRow 2 40 136,.sameRow 2 40 160,.sameRow 2 40 288,.sameRow 2 48 528,.sameRow 2 66 96,.sameRow 2 66 130,.sameRow 2 66 192,.sameRow 2 66 258,.sameRow 2 66 320,.sameRow 2 68 132,.sameRow 2 73 96]
private theorem FourOnePin14pass198 : chunk FourOnePin14.db FourOnePin14Pins 198 FourOnePin14t198 = true := by decide +kernel
theorem FourOnePin14Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 216 :=
  appendChunk h hs (FourOnePin14Prefix198 h hs) FourOnePin14pass198
private def FourOnePin14t216 : Array Tag := #[.sameRow 2 73 129,.sameRow 2 73 136,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 73 320,.sameRow 2 80 528,.sameRow 2 96 160,.sameRow 2 96 192,.sameRow 2 96 288,.sameRow 2 129 132,.sameRow 2 129 136,.sameRow 2 129 160,.sameRow 2 129 192,.sameRow 2 129 257,.sameRow 2 129 384,.sameRow 2 130 192,.sameRow 2 130 258,.sameRow 2 130 384]
private theorem FourOnePin14pass216 : chunk FourOnePin14.db FourOnePin14Pins 216 FourOnePin14t216 = true := by decide +kernel
theorem FourOnePin14Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 234 :=
  appendChunk h hs (FourOnePin14Prefix216 h hs) FourOnePin14pass216
private def FourOnePin14t234 : Array Tag := #[.sameRow 2 132 136,.sameRow 2 132 160,.sameRow 2 136 160,.sameRow 2 136 192,.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 528,.sameRow 2 160 192,.sameRow 2 160 288,.sameRow 2 192 384,.sameRow 2 257 258,.sameRow 2 257 264,.sameRow 2 257 384,.sameRow 2 258 264,.sameRow 2 258 384,.sameRow 2 260 264,.sameRow 2 260 288,.sameRow 2 264 288]
private theorem FourOnePin14pass234 : chunk FourOnePin14.db FourOnePin14Pins 234 FourOnePin14t234 = true := by decide +kernel
theorem FourOnePin14Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 252 :=
  appendChunk h hs (FourOnePin14Prefix234 h hs) FourOnePin14pass234
private def FourOnePin14t252 : Array Tag := #[.sameRow 2 264 320,.sameRow 2 264 384,.sameRow 2 272 528,.sameRow 2 288 320,.sameRow 2 288 384,.sameRow 2 320 384,.sameRow 2 513 528,.sameRow 2 520 528,.sameRow 2 528 544,.sameRow 2 528 576,.sameRow 2 528 640,.sameRow 2 528 768,.sameRow 3 14 24,.sameRow 3 14 258,.sameRow 3 19 80,.sameRow 3 19 257,.sameRow 3 20 132,.sameRow 3 20 260]
private theorem FourOnePin14pass252 : chunk FourOnePin14.db FourOnePin14Pins 252 FourOnePin14t252 = true := by decide +kernel
theorem FourOnePin14Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 270 :=
  appendChunk h hs (FourOnePin14Prefix252 h hs) FourOnePin14pass252
private def FourOnePin14t270 : Array Tag := #[.sameRow 3 24 80,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 544,.sameRow 3 37 544,.sameRow 3 40 544,.sameRow 3 48 544,.sameRow 3 66 130,.sameRow 3 68 132,.sameRow 3 68 260,.sameRow 3 68 320,.sameRow 3 73 80,.sameRow 3 73 320,.sameRow 3 80 144,.sameRow 3 80 272,.sameRow 3 80 320,.sameRow 3 96 544,.sameRow 3 129 257]
private theorem FourOnePin14pass270 : chunk FourOnePin14.db FourOnePin14Pins 270 FourOnePin14t270 = true := by decide +kernel
theorem FourOnePin14Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 288 :=
  appendChunk h hs (FourOnePin14Prefix270 h hs) FourOnePin14pass270
private def FourOnePin14t288 : Array Tag := #[.sameRow 3 129 384,.sameRow 3 130 144,.sameRow 3 132 260,.sameRow 3 132 384,.sameRow 3 136 144,.sameRow 3 136 264,.sameRow 3 136 384,.sameRow 3 144 272,.sameRow 3 144 384,.sameRow 3 160 544,.sameRow 3 192 384,.sameRow 3 257 258,.sameRow 3 257 272,.sameRow 3 257 384,.sameRow 3 258 260,.sameRow 3 258 264,.sameRow 3 258 320,.sameRow 3 260 320]
private theorem FourOnePin14pass288 : chunk FourOnePin14.db FourOnePin14Pins 288 FourOnePin14t288 = true := by decide +kernel
theorem FourOnePin14Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 306 :=
  appendChunk h hs (FourOnePin14Prefix288 h hs) FourOnePin14pass288
private def FourOnePin14t306 : Array Tag := #[.sameRow 3 260 384,.sameRow 3 264 384,.sameRow 3 272 320,.sameRow 3 272 384,.sameRow 3 288 544,.sameRow 3 320 384,.sameRow 3 513 544,.sameRow 3 520 544,.sameRow 3 544 576,.sameRow 3 544 640,.sameRow 3 544 768,.sameBlock 0 1 24,.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 80,.sameBlock 0 1 129,.sameBlock 0 1 136,.sameBlock 0 1 144]
private theorem FourOnePin14pass306 : chunk FourOnePin14.db FourOnePin14Pins 306 FourOnePin14t306 = true := by decide +kernel
theorem FourOnePin14Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 324 :=
  appendChunk h hs (FourOnePin14Prefix306 h hs) FourOnePin14pass306
private def FourOnePin14t324 : Array Tag := #[.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 257,.sameBlock 0 1 264,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 1 514,.sameBlock 0 2 68,.sameBlock 0 2 129,.sameBlock 0 2 132,.sameBlock 0 2 136,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 257,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 288]
private theorem FourOnePin14pass324 : chunk FourOnePin14.db FourOnePin14Pins 324 FourOnePin14t324 = true := by decide +kernel
theorem FourOnePin14Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 342 :=
  appendChunk h hs (FourOnePin14Prefix324 h hs) FourOnePin14pass324
private def FourOnePin14t342 : Array Tag := #[.sameBlock 0 2 320,.sameBlock 0 2 384,.sameBlock 0 2 514,.twoTriples 0 2 73 37,.sameBlock 0 3 24,.sameBlock 0 3 80,.sameBlock 0 3 129,.sameBlock 0 3 132,.sameBlock 0 3 144,.sameBlock 0 3 192,.sameBlock 0 3 257,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 320,.sameBlock 0 3 384,.sameBlock 0 3 514,.sameBlock 1 2 34]
private theorem FourOnePin14pass342 : chunk FourOnePin14.db FourOnePin14Pins 342 FourOnePin14t342 = true := by decide +kernel
theorem FourOnePin14Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin14Pins,chosen rs p) : Prefix (actual rs) FourOnePin14.db 360 :=
  appendChunk h hs (FourOnePin14Prefix342 h hs) FourOnePin14pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
