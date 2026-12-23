import FourOnePin10G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin10t180 : Array Tag := #[.sameRow 1 136 384,.sameRow 1 144 528,.sameRow 1 160 288,.sameRow 1 160 384,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 258 260,.sameRow 1 258 264,.sameRow 1 258 288,.sameRow 1 258 320,.sameRow 1 258 384,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 528,.sameRow 1 288 320,.sameRow 1 288 384]
private theorem FourOnePin10pass180 : chunk FourOnePin10.db FourOnePin10Pins 180 FourOnePin10t180 = true := by decide +kernel
theorem FourOnePin10Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 198 :=
  appendChunk h hs (FourOnePin10Prefix180 h hs) FourOnePin10pass180
private def FourOnePin10t198 : Array Tag := #[.sameRow 1 320 384,.sameRow 1 514 528,.sameRow 1 516 528,.sameRow 1 520 528,.sameRow 1 528 544,.sameRow 1 528 576,.sameRow 1 528 640,.sameRow 1 528 768,.sameRow 2 14 66,.sameRow 2 14 68,.sameRow 2 14 73,.sameRow 2 19 24,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 80,.sameRow 2 19 257,.sameRow 2 19 272,.sameRow 2 20 68]
private theorem FourOnePin10pass198 : chunk FourOnePin10.db FourOnePin10Pins 198 FourOnePin10t198 = true := by decide +kernel
theorem FourOnePin10Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 216 :=
  appendChunk h hs (FourOnePin10Prefix198 h hs) FourOnePin10pass198
private def FourOnePin10t216 : Array Tag := #[.sameRow 2 20 80,.sameRow 2 20 132,.sameRow 2 20 144,.sameRow 2 20 260,.sameRow 2 20 272,.sameRow 2 24 80,.sameRow 2 24 136,.sameRow 2 24 144,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 544,.sameRow 2 37 544,.sameRow 2 40 544,.sameRow 2 48 544,.sameRow 2 66 73,.sameRow 2 66 80,.sameRow 2 66 130,.sameRow 2 66 192]
private theorem FourOnePin10pass216 : chunk FourOnePin10.db FourOnePin10Pins 216 FourOnePin10t216 = true := by decide +kernel
theorem FourOnePin10Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 234 :=
  appendChunk h hs (FourOnePin10Prefix216 h hs) FourOnePin10pass216
private def FourOnePin10t234 : Array Tag := #[.sameRow 2 66 258,.sameRow 2 66 320,.sameRow 2 68 80,.sameRow 2 68 132,.sameRow 2 68 192,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 73 192,.sameRow 2 73 257,.sameRow 2 73 264,.sameRow 2 73 320,.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 544,.sameRow 2 129 257,.sameRow 2 130 132,.sameRow 2 130 136,.sameRow 2 130 144]
private theorem FourOnePin10pass234 : chunk FourOnePin10.db FourOnePin10Pins 234 FourOnePin10t234 = true := by decide +kernel
theorem FourOnePin10Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 252 :=
  appendChunk h hs (FourOnePin10Prefix234 h hs) FourOnePin10pass234
private def FourOnePin10t252 : Array Tag := #[.sameRow 2 130 192,.sameRow 2 130 258,.sameRow 2 132 136,.sameRow 2 132 144,.sameRow 2 132 192,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 144,.sameRow 2 136 192,.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 272,.sameRow 2 160 544,.sameRow 2 192 320,.sameRow 2 192 384,.sameRow 2 258 260,.sameRow 2 258 264,.sameRow 2 258 320]
private theorem FourOnePin10pass252 : chunk FourOnePin10.db FourOnePin10Pins 252 FourOnePin10t252 = true := by decide +kernel
theorem FourOnePin10Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 270 :=
  appendChunk h hs (FourOnePin10Prefix252 h hs) FourOnePin10pass252
private def FourOnePin10t270 : Array Tag := #[.sameRow 2 260 272,.sameRow 2 260 320,.sameRow 2 260 384,.sameRow 2 264 320,.sameRow 2 272 320,.sameRow 2 272 384,.sameRow 2 288 544,.sameRow 2 320 384,.sameRow 2 514 544,.sameRow 2 516 544,.sameRow 2 520 544,.sameRow 2 544 576,.sameRow 2 544 640,.sameRow 2 544 768,.sameRow 3 14 258,.sameRow 3 14 260,.sameRow 3 14 264,.sameRow 3 19 20]
private theorem FourOnePin10pass270 : chunk FourOnePin10.db FourOnePin10Pins 270 FourOnePin10t270 = true := by decide +kernel
theorem FourOnePin10Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 288 :=
  appendChunk h hs (FourOnePin10Prefix270 h hs) FourOnePin10pass270
private def FourOnePin10t288 : Array Tag := #[.sameRow 3 19 24,.sameRow 3 19 257,.sameRow 3 20 24,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 260,.sameRow 3 20 272,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 80,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 37,.sameRow 3 34 40,.sameRow 3 34 66,.sameRow 3 34 96,.sameRow 3 34 258,.sameRow 3 34 288]
private theorem FourOnePin10pass288 : chunk FourOnePin10.db FourOnePin10Pins 288 FourOnePin10t288 = true := by decide +kernel
theorem FourOnePin10Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 306 :=
  appendChunk h hs (FourOnePin10Prefix288 h hs) FourOnePin10pass288
private def FourOnePin10t306 : Array Tag := #[.sameRow 3 37 40,.sameRow 3 37 96,.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 37 288,.sameRow 3 40 48,.sameRow 3 40 96,.sameRow 3 40 264,.sameRow 3 40 288,.sameRow 3 48 96,.sameRow 3 66 68,.sameRow 3 66 73,.sameRow 3 66 96,.sameRow 3 66 258,.sameRow 3 66 320,.sameRow 3 68 73,.sameRow 3 68 80,.sameRow 3 68 260]
private theorem FourOnePin10pass306 : chunk FourOnePin10.db FourOnePin10Pins 306 FourOnePin10t306 = true := by decide +kernel
theorem FourOnePin10Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 324 :=
  appendChunk h hs (FourOnePin10Prefix306 h hs) FourOnePin10pass306
private def FourOnePin10t324 : Array Tag := #[.sameRow 3 68 320,.sameRow 3 73 264,.sameRow 3 73 320,.sameRow 3 80 96,.sameRow 3 80 272,.sameRow 3 80 320,.sameRow 3 96 288,.sameRow 3 96 320,.sameRow 3 130 640,.sameRow 3 132 640,.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 258 260,.sameRow 3 258 264,.sameRow 3 258 288,.sameRow 3 258 320]
private theorem FourOnePin10pass324 : chunk FourOnePin10.db FourOnePin10Pins 324 FourOnePin10t324 = true := by decide +kernel
theorem FourOnePin10Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 342 :=
  appendChunk h hs (FourOnePin10Prefix324 h hs) FourOnePin10pass324
private def FourOnePin10t342 : Array Tag := #[.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 260 320,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320,.sameRow 3 272 320,.sameRow 3 288 320,.sameRow 3 384 640,.sameRow 3 514 640,.sameRow 3 516 640,.sameRow 3 520 640,.sameRow 3 576 640,.sameRow 3 640 768,.sameBlock 0 1 34,.sameBlock 0 1 40,.sameBlock 0 1 66]
private theorem FourOnePin10pass342 : chunk FourOnePin10.db FourOnePin10Pins 342 FourOnePin10t342 = true := by decide +kernel
theorem FourOnePin10Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 360 :=
  appendChunk h hs (FourOnePin10Prefix342 h hs) FourOnePin10pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
