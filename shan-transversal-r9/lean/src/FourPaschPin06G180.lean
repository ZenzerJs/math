import FourPaschPin06G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin06t180 : Array Tag := #[.sameRow 1 130 384,.sameRow 1 132 136,.sameRow 1 132 144,.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 144,.sameRow 1 136 192,.sameRow 1 136 264,.sameRow 1 136 384,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 544,.sameRow 1 192 320,.sameRow 1 192 384,.sameRow 1 257 320,.sameRow 1 258 260,.sameRow 1 258 264]
private theorem FourPaschPin06pass180 : chunk FourPaschPin06.db FourPaschPin06Pins 180 FourPaschPin06t180 = true := by decide +kernel
theorem FourPaschPin06Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 198 :=
  appendChunk h hs (FourPaschPin06Prefix180 h hs) FourPaschPin06pass180
private def FourPaschPin06t198 : Array Tag := #[.sameRow 1 258 320,.sameRow 1 258 384,.sameRow 1 260 264,.sameRow 1 260 272,.sameRow 1 260 320,.sameRow 1 260 384,.sameRow 1 264 320,.sameRow 1 264 384,.sameRow 1 272 320,.sameRow 1 272 384,.sameRow 1 288 544,.sameRow 1 320 384,.sameRow 1 514 544,.sameRow 1 516 544,.sameRow 1 520 544,.sameRow 1 528 544,.sameRow 1 544 576,.sameRow 1 544 640]
private theorem FourPaschPin06pass198 : chunk FourPaschPin06.db FourPaschPin06Pins 198 FourPaschPin06t198 = true := by decide +kernel
theorem FourPaschPin06Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 216 :=
  appendChunk h hs (FourPaschPin06Prefix198 h hs) FourPaschPin06pass198
private def FourPaschPin06t216 : Array Tag := #[.sameRow 1 544 768,.sameRow 2 7 12,.sameRow 2 7 257,.sameRow 2 7 258,.sameRow 2 7 260,.sameRow 2 12 25,.sameRow 2 12 42,.sameRow 2 12 132,.sameRow 2 12 136,.sameRow 2 12 260,.sameRow 2 12 264,.sameRow 2 18 258,.sameRow 2 18 272,.sameRow 2 25 42,.sameRow 2 25 129,.sameRow 2 25 144,.sameRow 2 25 257,.sameRow 2 33 129]
private theorem FourPaschPin06pass216 : chunk FourPaschPin06.db FourPaschPin06Pins 216 FourPaschPin06t216 = true := by decide +kernel
theorem FourPaschPin06Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 234 :=
  appendChunk h hs (FourPaschPin06Prefix216 h hs) FourPaschPin06pass216
private def FourPaschPin06t234 : Array Tag := #[.sameRow 2 33 160,.sameRow 2 42 52,.sameRow 2 42 258,.sameRow 2 42 264,.sameRow 2 52 160,.sameRow 2 52 260,.sameRow 2 52 272,.sameRow 2 65 576,.sameRow 2 66 576,.sameRow 2 68 576,.sameRow 2 72 576,.sameRow 2 80 576,.sameRow 2 96 576,.sameRow 2 129 257,.sameRow 2 130 132,.sameRow 2 130 136,.sameRow 2 130 144,.sameRow 2 130 258]
private theorem FourPaschPin06pass234 : chunk FourPaschPin06.db FourPaschPin06Pins 234 FourPaschPin06t234 = true := by decide +kernel
theorem FourPaschPin06Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 252 :=
  appendChunk h hs (FourPaschPin06Prefix234 h hs) FourPaschPin06pass234
private def FourPaschPin06t252 : Array Tag := #[.sameRow 2 130 384,.sameRow 2 132 160,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 144 272,.sameRow 2 144 384,.sameRow 2 160 288,.sameRow 2 192 576,.sameRow 2 257 258,.sameRow 2 257 260,.sameRow 2 257 264,.sameRow 2 257 272,.sameRow 2 257 384,.sameRow 2 258 260,.sameRow 2 258 264,.sameRow 2 258 272,.sameRow 2 258 288,.sameRow 2 258 384]
private theorem FourPaschPin06pass252 : chunk FourPaschPin06.db FourPaschPin06Pins 252 FourPaschPin06t252 = true := by decide +kernel
theorem FourPaschPin06Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 270 :=
  appendChunk h hs (FourPaschPin06Prefix252 h hs) FourPaschPin06pass252
private def FourPaschPin06t270 : Array Tag := #[.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 384,.sameRow 2 272 384,.sameRow 2 320 576,.sameRow 2 514 576,.sameRow 2 516 576,.sameRow 2 520 576,.sameRow 2 528 576,.sameRow 2 576 640,.sameRow 2 576 768,.sameRow 3 7 18,.sameRow 3 7 25,.sameRow 3 7 52,.sameRow 3 7 68,.sameRow 3 7 257,.sameRow 3 7 258,.sameRow 3 7 260]
private theorem FourPaschPin06pass270 : chunk FourPaschPin06.db FourPaschPin06Pins 270 FourPaschPin06t270 = true := by decide +kernel
theorem FourPaschPin06Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 288 :=
  appendChunk h hs (FourPaschPin06Prefix270 h hs) FourPaschPin06pass270
private def FourPaschPin06t288 : Array Tag := #[.sameRow 3 12 25,.sameRow 3 12 42,.sameRow 3 12 52,.sameRow 3 12 68,.sameRow 3 12 72,.sameRow 3 12 260,.sameRow 3 12 264,.sameRow 3 18 25,.sameRow 3 18 42,.sameRow 3 18 52,.sameRow 3 18 66,.sameRow 3 18 80,.sameRow 3 18 258,.sameRow 3 18 272,.sameRow 3 25 65,.sameRow 3 25 80,.sameRow 3 25 257,.sameRow 3 25 264]
private theorem FourPaschPin06pass288 : chunk FourPaschPin06.db FourPaschPin06Pins 288 FourPaschPin06t288 = true := by decide +kernel
theorem FourPaschPin06Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 306 :=
  appendChunk h hs (FourPaschPin06Prefix288 h hs) FourPaschPin06pass288
private def FourPaschPin06t306 : Array Tag := #[.sameRow 3 25 272,.sameRow 3 33 65,.sameRow 3 42 52,.sameRow 3 42 258,.sameRow 3 42 264,.sameRow 3 42 288,.sameRow 3 52 68,.sameRow 3 52 80,.sameRow 3 52 96,.sameRow 3 52 260,.sameRow 3 52 272,.sameRow 3 52 288,.sameRow 3 65 257,.sameRow 3 66 68,.sameRow 3 66 258,.sameRow 3 66 320,.sameRow 3 68 260,.sameRow 3 68 320]
private theorem FourPaschPin06pass306 : chunk FourPaschPin06.db FourPaschPin06Pins 306 FourPaschPin06t306 = true := by decide +kernel
theorem FourPaschPin06Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 324 :=
  appendChunk h hs (FourPaschPin06Prefix306 h hs) FourPaschPin06pass306
private def FourPaschPin06t324 : Array Tag := #[.sameRow 3 72 264,.sameRow 3 72 320,.sameRow 3 80 272,.sameRow 3 96 288,.sameRow 3 129 640,.sameRow 3 130 640,.sameRow 3 132 640,.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 257 258,.sameRow 3 257 288,.sameRow 3 258 260,.sameRow 3 258 264,.sameRow 3 258 272,.sameRow 3 258 288,.sameRow 3 258 320]
private theorem FourPaschPin06pass324 : chunk FourPaschPin06.db FourPaschPin06Pins 324 FourPaschPin06t324 = true := by decide +kernel
theorem FourPaschPin06Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 342 :=
  appendChunk h hs (FourPaschPin06Prefix324 h hs) FourPaschPin06pass324
private def FourPaschPin06t342 : Array Tag := #[.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 320,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320,.sameRow 3 384 640,.sameRow 3 514 640,.sameRow 3 516 640,.sameRow 3 520 640,.sameRow 3 528 640,.sameRow 3 640 768,.sameBlock 0 1 12,.sameBlock 0 1 18,.sameBlock 0 1 66,.sameBlock 0 1 68,.sameBlock 0 1 72,.sameBlock 0 1 80]
private theorem FourPaschPin06pass342 : chunk FourPaschPin06.db FourPaschPin06Pins 342 FourPaschPin06t342 = true := by decide +kernel
theorem FourPaschPin06Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 360 :=
  appendChunk h hs (FourPaschPin06Prefix342 h hs) FourPaschPin06pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
