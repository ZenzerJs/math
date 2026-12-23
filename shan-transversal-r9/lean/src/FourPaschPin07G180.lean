import FourPaschPin07G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin07t180 : Array Tag := #[.sameRow 1 260 384,.sameRow 1 264 384,.sameRow 1 272 384,.sameRow 1 320 576,.sameRow 1 514 576,.sameRow 1 516 576,.sameRow 1 520 576,.sameRow 1 528 576,.sameRow 1 544 576,.sameRow 1 576 640,.sameRow 1 576 768,.sameRow 2 7 25,.sameRow 2 7 52,.sameRow 2 7 65,.sameRow 2 7 66,.sameRow 2 7 68,.sameRow 2 7 257,.sameRow 2 7 258]
private theorem FourPaschPin07pass180 : chunk FourPaschPin07.db FourPaschPin07Pins 180 FourPaschPin07t180 = true := by decide +kernel
theorem FourPaschPin07Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 198 :=
  appendChunk h hs (FourPaschPin07Prefix180 h hs) FourPaschPin07pass180
private def FourPaschPin07t198 : Array Tag := #[.sameRow 2 7 260,.sameRow 2 12 25,.sameRow 2 12 264,.sameRow 2 18 52,.sameRow 2 18 66,.sameRow 2 18 258,.sameRow 2 25 65,.sameRow 2 25 257,.sameRow 2 25 272,.sameRow 2 33 65,.sameRow 2 33 257,.sameRow 2 42 96,.sameRow 2 42 258,.sameRow 2 42 264,.sameRow 2 42 288,.sameRow 2 52 68,.sameRow 2 52 80,.sameRow 2 52 96]
private theorem FourPaschPin07pass198 : chunk FourPaschPin07.db FourPaschPin07Pins 198 FourPaschPin07t198 = true := by decide +kernel
theorem FourPaschPin07Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 216 :=
  appendChunk h hs (FourPaschPin07Prefix198 h hs) FourPaschPin07pass198
private def FourPaschPin07t216 : Array Tag := #[.sameRow 2 52 272,.sameRow 2 52 288,.sameRow 2 65 257,.sameRow 2 66 68,.sameRow 2 66 96,.sameRow 2 66 258,.sameRow 2 66 320,.sameRow 2 68 96,.sameRow 2 68 260,.sameRow 2 68 320,.sameRow 2 72 264,.sameRow 2 72 320,.sameRow 2 80 96,.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 288,.sameRow 2 96 320,.sameRow 2 130 640]
private theorem FourPaschPin07pass216 : chunk FourPaschPin07.db FourPaschPin07Pins 216 FourPaschPin07t216 = true := by decide +kernel
theorem FourPaschPin07Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 234 :=
  appendChunk h hs (FourPaschPin07Prefix216 h hs) FourPaschPin07pass216
private def FourPaschPin07t234 : Array Tag := #[.sameRow 2 132 640,.sameRow 2 136 640,.sameRow 2 144 640,.sameRow 2 160 640,.sameRow 2 192 640,.sameRow 2 257 288,.sameRow 2 258 260,.sameRow 2 258 288,.sameRow 2 258 320,.sameRow 2 260 272,.sameRow 2 260 320,.sameRow 2 264 320,.sameRow 2 272 320,.sameRow 2 288 320,.sameRow 2 384 640,.sameRow 2 514 640,.sameRow 2 516 640,.sameRow 2 520 640]
private theorem FourPaschPin07pass234 : chunk FourPaschPin07.db FourPaschPin07Pins 234 FourPaschPin07t234 = true := by decide +kernel
theorem FourPaschPin07Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 252 :=
  appendChunk h hs (FourPaschPin07Prefix234 h hs) FourPaschPin07pass234
private def FourPaschPin07t252 : Array Tag := #[.sameRow 2 528 640,.sameRow 2 544 640,.sameRow 2 640 768,.sameRow 3 7 33,.sameRow 3 7 65,.sameRow 3 7 66,.sameRow 3 7 68,.sameRow 3 7 129,.sameRow 3 7 130,.sameRow 3 7 132,.sameRow 3 12 72,.sameRow 3 12 136,.sameRow 3 18 25,.sameRow 3 18 66,.sameRow 3 18 130,.sameRow 3 18 144,.sameRow 3 25 33,.sameRow 3 25 65]
private theorem FourPaschPin07pass252 : chunk FourPaschPin07.db FourPaschPin07Pins 252 FourPaschPin07t252 = true := by decide +kernel
theorem FourPaschPin07Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 270 :=
  appendChunk h hs (FourPaschPin07Prefix252 h hs) FourPaschPin07pass252
private def FourPaschPin07t270 : Array Tag := #[.sameRow 3 25 136,.sameRow 3 33 65,.sameRow 3 33 129,.sameRow 3 42 66,.sameRow 3 42 96,.sameRow 3 42 130,.sameRow 3 42 136,.sameRow 3 42 160,.sameRow 3 52 68,.sameRow 3 52 80,.sameRow 3 52 96,.sameRow 3 52 144,.sameRow 3 65 129,.sameRow 3 66 68,.sameRow 3 66 80,.sameRow 3 66 96,.sameRow 3 66 130,.sameRow 3 66 192]
private theorem FourPaschPin07pass270 : chunk FourPaschPin07.db FourPaschPin07Pins 270 FourPaschPin07t270 = true := by decide +kernel
theorem FourPaschPin07Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 288 :=
  appendChunk h hs (FourPaschPin07Prefix270 h hs) FourPaschPin07pass270
private def FourPaschPin07t288 : Array Tag := #[.sameRow 3 68 80,.sameRow 3 68 132,.sameRow 3 68 192,.sameRow 3 72 136,.sameRow 3 72 192,.sameRow 3 80 144,.sameRow 3 80 192,.sameRow 3 96 160,.sameRow 3 96 192,.sameRow 3 129 132,.sameRow 3 129 160,.sameRow 3 130 132,.sameRow 3 130 144,.sameRow 3 130 160,.sameRow 3 130 192,.sameRow 3 132 144,.sameRow 3 132 160,.sameRow 3 132 192]
private theorem FourPaschPin07pass288 : chunk FourPaschPin07.db FourPaschPin07Pins 288 FourPaschPin07t288 = true := by decide +kernel
theorem FourPaschPin07Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 306 :=
  appendChunk h hs (FourPaschPin07Prefix288 h hs) FourPaschPin07pass288
private def FourPaschPin07t306 : Array Tag := #[.sameRow 3 136 144,.sameRow 3 136 192,.sameRow 3 144 192,.sameRow 3 160 192,.sameRow 3 258 768,.sameRow 3 260 768,.sameRow 3 264 768,.sameRow 3 272 768,.sameRow 3 288 768,.sameRow 3 320 768,.sameRow 3 384 768,.sameRow 3 514 768,.sameRow 3 516 768,.sameRow 3 520 768,.sameRow 3 528 768,.sameRow 3 544 768,.sameBlock 0 1 12,.sameBlock 0 1 18]
private theorem FourPaschPin07pass306 : chunk FourPaschPin07.db FourPaschPin07Pins 306 FourPaschPin07t306 = true := by decide +kernel
theorem FourPaschPin07Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 324 :=
  appendChunk h hs (FourPaschPin07Prefix306 h hs) FourPaschPin07pass306
private def FourPaschPin07t324 : Array Tag := #[.sameBlock 0 1 130,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 258,.sameBlock 0 1 260,.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 384,.twoTriples 0 1 42 7,.twoTriples 0 1 42 52,.twoTriples 0 1 52 7,.twoTriples 0 1 52 25,.twoTriples 0 1 52 42,.sameBlock 0 2 12,.sameBlock 0 2 18]
private theorem FourPaschPin07pass324 : chunk FourPaschPin07.db FourPaschPin07Pins 324 FourPaschPin07t324 = true := by decide +kernel
theorem FourPaschPin07Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 342 :=
  appendChunk h hs (FourPaschPin07Prefix324 h hs) FourPaschPin07pass324
private def FourPaschPin07t342 : Array Tag := #[.sameBlock 0 2 66,.sameBlock 0 2 68,.sameBlock 0 2 72,.sameBlock 0 2 80,.sameBlock 0 2 96,.sameBlock 0 2 258,.sameBlock 0 2 260,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.twoTriples 0 2 42 52,.twoTriples 0 2 52 7,.twoTriples 0 2 52 25,.twoTriples 0 2 52 42,.sameBlock 0 3 12,.sameBlock 0 3 18,.sameBlock 0 3 66]
private theorem FourPaschPin07pass342 : chunk FourPaschPin07.db FourPaschPin07Pins 342 FourPaschPin07t342 = true := by decide +kernel
theorem FourPaschPin07Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin07Pins,chosen rs p) : Prefix (actual rs) FourPaschPin07.db 360 :=
  appendChunk h hs (FourPaschPin07Prefix342 h hs) FourPaschPin07pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
