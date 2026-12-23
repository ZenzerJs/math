import FourPaschPin03Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin03t0 : Array Tag := #[.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 6 [0],.covering 6 [1],.covering 6 [2],.covering 6 [3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1]]
private theorem FourPaschPin03pass0 : chunk FourPaschPin03.db FourPaschPin03Pins 0 FourPaschPin03t0 = true := by decide +kernel
theorem FourPaschPin03Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourPaschPin03pass0
private def FourPaschPin03t18 : Array Tag := #[.covering 8 [2],.covering 8 [3],.sameRow 0 7 513,.sameRow 0 12 72,.sameRow 0 25 513,.sameRow 0 42 66,.sameRow 0 42 96,.sameRow 0 42 258,.sameRow 0 42 288,.sameRow 0 52 80,.sameRow 0 52 96,.sameRow 0 52 144,.sameRow 0 52 272,.sameRow 0 65 513,.sameRow 0 66 68,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 68 72]
private theorem FourPaschPin03pass18 : chunk FourPaschPin03.db FourPaschPin03Pins 18 FourPaschPin03t18 = true := by decide +kernel
theorem FourPaschPin03Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 36 :=
  appendChunk h hs (FourPaschPin03Prefix18 h hs) FourPaschPin03pass18
private def FourPaschPin03t36 : Array Tag := #[.sameRow 0 68 80,.sameRow 0 68 96,.sameRow 0 68 260,.sameRow 0 72 136,.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 96 288,.sameRow 0 129 513,.sameRow 0 130 258,.sameRow 0 144 272,.sameRow 0 160 288,.sameRow 0 257 513,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 576,.sameRow 0 513 640]
private theorem FourPaschPin03pass36 : chunk FourPaschPin03.db FourPaschPin03Pins 36 FourPaschPin03t36 = true := by decide +kernel
theorem FourPaschPin03Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 54 :=
  appendChunk h hs (FourPaschPin03Prefix36 h hs) FourPaschPin03pass36
private def FourPaschPin03t54 : Array Tag := #[.sameRow 0 513 768,.sameRow 1 7 514,.sameRow 1 12 72,.sameRow 1 25 129,.sameRow 1 25 144,.sameRow 1 25 257,.sameRow 1 42 514,.sameRow 1 52 160,.sameRow 1 52 288,.sameRow 1 65 129,.sameRow 1 65 257,.sameRow 1 66 514,.sameRow 1 72 264,.sameRow 1 80 144,.sameRow 1 80 272,.sameRow 1 96 160,.sameRow 1 96 288,.sameRow 1 129 257]
private theorem FourPaschPin03pass54 : chunk FourPaschPin03.db FourPaschPin03Pins 54 FourPaschPin03t54 = true := by decide +kernel
theorem FourPaschPin03Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 72 :=
  appendChunk h hs (FourPaschPin03Prefix54 h hs) FourPaschPin03pass54
private def FourPaschPin03t72 : Array Tag := #[.sameRow 1 130 514,.sameRow 1 144 272,.sameRow 1 160 288,.sameRow 1 258 514,.sameRow 1 260 272,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 7 65,.sameRow 2 7 66,.sameRow 2 7 129,.sameRow 2 7 130,.sameRow 2 7 257,.sameRow 2 7 258,.sameRow 2 25 528,.sameRow 2 42 96]
private theorem FourPaschPin03pass72 : chunk FourPaschPin03.db FourPaschPin03Pins 72 FourPaschPin03t72 = true := by decide +kernel
theorem FourPaschPin03Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 90 :=
  appendChunk h hs (FourPaschPin03Prefix72 h hs) FourPaschPin03pass72
private def FourPaschPin03t90 : Array Tag := #[.sameRow 2 42 258,.sameRow 2 52 528,.sameRow 2 65 129,.sameRow 2 65 257,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 68 132,.sameRow 2 68 260,.sameRow 2 80 528,.sameRow 2 96 160,.sameRow 2 96 288,.sameRow 2 129 257,.sameRow 2 130 258,.sameRow 2 132 260,.sameRow 2 136 264,.sameRow 2 144 528,.sameRow 2 160 288,.sameRow 2 272 528]
private theorem FourPaschPin03pass90 : chunk FourPaschPin03.db FourPaschPin03Pins 90 FourPaschPin03t90 = true := by decide +kernel
theorem FourPaschPin03Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 108 :=
  appendChunk h hs (FourPaschPin03Prefix90 h hs) FourPaschPin03pass90
private def FourPaschPin03t108 : Array Tag := #[.sameRow 2 516 528,.sameRow 2 520 528,.sameRow 2 528 576,.sameRow 2 528 640,.sameRow 2 528 768,.sameRow 3 7 65,.sameRow 3 7 129,.sameRow 3 7 130,.sameRow 3 7 257,.sameRow 3 7 258,.sameRow 3 12 264,.sameRow 3 25 65,.sameRow 3 25 144,.sameRow 3 25 257,.sameRow 3 25 272,.sameRow 3 42 544,.sameRow 3 52 544,.sameRow 3 65 129]
private theorem FourPaschPin03pass108 : chunk FourPaschPin03.db FourPaschPin03Pins 108 FourPaschPin03t108 = true := by decide +kernel
theorem FourPaschPin03Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 126 :=
  appendChunk h hs (FourPaschPin03Prefix108 h hs) FourPaschPin03pass108
private def FourPaschPin03t126 : Array Tag := #[.sameRow 3 65 257,.sameRow 3 66 130,.sameRow 3 66 192,.sameRow 3 66 258,.sameRow 3 68 132,.sameRow 3 68 260,.sameRow 3 72 136,.sameRow 3 72 264,.sameRow 3 80 144,.sameRow 3 80 272,.sameRow 3 96 544,.sameRow 3 129 132,.sameRow 3 129 136,.sameRow 3 129 257,.sameRow 3 130 258,.sameRow 3 132 260,.sameRow 3 136 264,.sameRow 3 144 272]
private theorem FourPaschPin03pass126 : chunk FourPaschPin03.db FourPaschPin03Pins 126 FourPaschPin03t126 = true := by decide +kernel
theorem FourPaschPin03Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 144 :=
  appendChunk h hs (FourPaschPin03Prefix126 h hs) FourPaschPin03pass126
private def FourPaschPin03t144 : Array Tag := #[.sameRow 3 160 544,.sameRow 3 288 544,.sameRow 3 516 544,.sameRow 3 520 544,.sameRow 3 544 576,.sameRow 3 544 640,.sameRow 3 544 768,.sameBlock 0 1 12,.sameBlock 0 1 72,.sameBlock 0 1 80,.sameBlock 0 1 96,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260,.sameBlock 0 1 264]
private theorem FourPaschPin03pass144 : chunk FourPaschPin03.db FourPaschPin03Pins 144 FourPaschPin03t144 = true := by decide +kernel
theorem FourPaschPin03Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 162 :=
  appendChunk h hs (FourPaschPin03Prefix144 h hs) FourPaschPin03pass144
private def FourPaschPin03t162 : Array Tag := #[.sameBlock 0 1 272,.sameBlock 0 1 288,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 2 66,.sameBlock 0 2 96,.sameBlock 0 2 130,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 258,.sameBlock 0 2 288,.sameBlock 0 2 384,.sameBlock 0 3 12,.sameBlock 0 3 66,.sameBlock 0 3 68,.sameBlock 0 3 72,.sameBlock 0 3 80,.sameBlock 0 3 130]
private theorem FourPaschPin03pass162 : chunk FourPaschPin03.db FourPaschPin03Pins 162 FourPaschPin03t162 = true := by decide +kernel
theorem FourPaschPin03Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin03Pins,chosen rs p) : Prefix (actual rs) FourPaschPin03.db 180 :=
  appendChunk h hs (FourPaschPin03Prefix162 h hs) FourPaschPin03pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
