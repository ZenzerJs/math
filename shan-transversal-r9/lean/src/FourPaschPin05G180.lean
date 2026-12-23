import FourPaschPin05G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin05t180 : Array Tag := #[.sameRow 2 33 257,.sameRow 2 42 52,.sameRow 2 42 264,.sameRow 2 42 288,.sameRow 2 52 160,.sameRow 2 52 260,.sameRow 2 52 288,.sameRow 2 68 576,.sameRow 2 72 576,.sameRow 2 80 576,.sameRow 2 96 576,.sameRow 2 129 130,.sameRow 2 129 132,.sameRow 2 129 136,.sameRow 2 129 144,.sameRow 2 129 160,.sameRow 2 129 257,.sameRow 2 130 258]
private theorem FourPaschPin05pass180 : chunk FourPaschPin05.db FourPaschPin05Pins 180 FourPaschPin05t180 = true := by decide +kernel
theorem FourPaschPin05Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 198 :=
  appendChunk h hs (FourPaschPin05Prefix180 h hs) FourPaschPin05pass180
private def FourPaschPin05t198 : Array Tag := #[.sameRow 2 132 136,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 272,.sameRow 2 160 288,.sameRow 2 192 576,.sameRow 2 260 264,.sameRow 2 260 272,.sameRow 2 260 288,.sameRow 2 260 384,.sameRow 2 264 272,.sameRow 2 264 288,.sameRow 2 264 384,.sameRow 2 320 576,.sameRow 2 516 576,.sameRow 2 520 576]
private theorem FourPaschPin05pass198 : chunk FourPaschPin05.db FourPaschPin05Pins 198 FourPaschPin05t198 = true := by decide +kernel
theorem FourPaschPin05Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 216 :=
  appendChunk h hs (FourPaschPin05Prefix198 h hs) FourPaschPin05pass198
private def FourPaschPin05t216 : Array Tag := #[.sameRow 2 528 576,.sameRow 2 544 576,.sameRow 2 576 640,.sameRow 2 576 768,.sameRow 3 7 257,.sameRow 3 7 258,.sameRow 3 12 25,.sameRow 3 12 42,.sameRow 3 12 52,.sameRow 3 12 68,.sameRow 3 12 72,.sameRow 3 12 260,.sameRow 3 12 264,.sameRow 3 18 66,.sameRow 3 25 52,.sameRow 3 25 257,.sameRow 3 25 264,.sameRow 3 25 272]
private theorem FourPaschPin05pass216 : chunk FourPaschPin05.db FourPaschPin05Pins 216 FourPaschPin05t216 = true := by decide +kernel
theorem FourPaschPin05Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 234 :=
  appendChunk h hs (FourPaschPin05Prefix216 h hs) FourPaschPin05pass216
private def FourPaschPin05t234 : Array Tag := #[.sameRow 3 33 65,.sameRow 3 33 257,.sameRow 3 42 52,.sameRow 3 42 258,.sameRow 3 42 264,.sameRow 3 42 288,.sameRow 3 52 260,.sameRow 3 65 96,.sameRow 3 65 257,.sameRow 3 66 80,.sameRow 3 66 258,.sameRow 3 68 96,.sameRow 3 68 320,.sameRow 3 72 264,.sameRow 3 72 320,.sameRow 3 80 272,.sameRow 3 96 288,.sameRow 3 132 640]
private theorem FourPaschPin05pass234 : chunk FourPaschPin05.db FourPaschPin05Pins 234 FourPaschPin05t234 = true := by decide +kernel
theorem FourPaschPin05Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 252 :=
  appendChunk h hs (FourPaschPin05Prefix234 h hs) FourPaschPin05pass234
private def FourPaschPin05t252 : Array Tag := #[.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640,.sameRow 3 192 640,.sameRow 3 258 260,.sameRow 3 258 264,.sameRow 3 258 272,.sameRow 3 258 288,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 260 320,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320,.sameRow 3 384 640,.sameRow 3 516 640,.sameRow 3 520 640]
private theorem FourPaschPin05pass252 : chunk FourPaschPin05.db FourPaschPin05Pins 252 FourPaschPin05t252 = true := by decide +kernel
theorem FourPaschPin05Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 270 :=
  appendChunk h hs (FourPaschPin05Prefix252 h hs) FourPaschPin05pass252
private def FourPaschPin05t270 : Array Tag := #[.sameRow 3 528 640,.sameRow 3 544 640,.sameRow 3 640 768,.sameBlock 0 1 12,.sameBlock 0 1 68,.sameBlock 0 1 72,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.twoTriples 0 1 42 52]
private theorem FourPaschPin05pass270 : chunk FourPaschPin05.db FourPaschPin05Pins 270 FourPaschPin05t270 = true := by decide +kernel
theorem FourPaschPin05Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 288 :=
  appendChunk h hs (FourPaschPin05Prefix270 h hs) FourPaschPin05pass270
private def FourPaschPin05t288 : Array Tag := #[.twoTriples 0 1 52 25,.sameBlock 0 2 12,.sameBlock 0 2 18,.sameBlock 0 2 130,.sameBlock 0 2 132,.sameBlock 0 2 136,.sameBlock 0 2 144,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 384,.twoTriples 0 2 42 7,.twoTriples 0 2 52 25,.twoTriples 0 2 52 42,.sameBlock 0 3 12,.sameBlock 0 3 18]
private theorem FourPaschPin05pass288 : chunk FourPaschPin05.db FourPaschPin05Pins 288 FourPaschPin05t288 = true := by decide +kernel
theorem FourPaschPin05Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 306 :=
  appendChunk h hs (FourPaschPin05Prefix288 h hs) FourPaschPin05pass288
private def FourPaschPin05t306 : Array Tag := #[.sameBlock 0 3 66,.sameBlock 0 3 68,.sameBlock 0 3 72,.sameBlock 0 3 80,.sameBlock 0 3 96,.sameBlock 0 3 258,.sameBlock 0 3 260,.sameBlock 0 3 264,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 320,.sameBlock 1 2 12,.sameBlock 1 2 33,.sameBlock 1 2 129,.sameBlock 1 2 132,.sameBlock 1 2 136,.sameBlock 1 2 144,.sameBlock 1 2 160]
private theorem FourPaschPin05pass306 : chunk FourPaschPin05.db FourPaschPin05Pins 306 FourPaschPin05t306 = true := by decide +kernel
theorem FourPaschPin05Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 324 :=
  appendChunk h hs (FourPaschPin05Prefix306 h hs) FourPaschPin05pass306
private def FourPaschPin05t324 : Array Tag := #[.sameBlock 1 2 257,.sameBlock 1 2 260,.sameBlock 1 2 264,.sameBlock 1 2 272,.sameBlock 1 2 288,.sameBlock 1 2 384,.twoTriples 1 2 25 7,.twoTriples 1 2 25 52,.twoTriples 1 2 52 25,.twoTriples 1 2 52 42,.sameBlock 1 3 12,.sameBlock 1 3 33,.sameBlock 1 3 65,.sameBlock 1 3 68,.sameBlock 1 3 72,.sameBlock 1 3 80,.sameBlock 1 3 96,.sameBlock 1 3 257]
private theorem FourPaschPin05pass324 : chunk FourPaschPin05.db FourPaschPin05Pins 324 FourPaschPin05t324 = true := by decide +kernel
theorem FourPaschPin05Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 342 :=
  appendChunk h hs (FourPaschPin05Prefix324 h hs) FourPaschPin05pass324
private def FourPaschPin05t342 : Array Tag := #[.sameBlock 1 3 260,.sameBlock 1 3 264,.sameBlock 1 3 272,.sameBlock 1 3 288,.sameBlock 1 3 320,.twoTriples 1 3 25 7,.twoTriples 1 3 52 25,.twoTriples 1 3 52 42,.sameBlock 2 3 12,.sameBlock 2 3 257,.sameBlock 2 3 258,.sameBlock 2 3 260,.sameBlock 2 3 264,.sameBlock 2 3 272,.sameBlock 2 3 288,.sameBlock 2 3 576,.twoTriples 2 3 25 52,.twoTriples 2 3 42 52]
private theorem FourPaschPin05pass342 : chunk FourPaschPin05.db FourPaschPin05Pins 342 FourPaschPin05t342 = true := by decide +kernel
theorem FourPaschPin05Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin05Pins,chosen rs p) : Prefix (actual rs) FourPaschPin05.db 360 :=
  appendChunk h hs (FourPaschPin05Prefix342 h hs) FourPaschPin05pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
