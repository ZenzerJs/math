import FourPaschPin01Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin01t0 : Array Tag := #[.covering 2 [0, 1, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1, 2],.covering 4 [0, 1, 3],.covering 4 [1, 2, 3],.covering 5 [0, 1, 2],.covering 5 [0, 1, 3],.covering 5 [0, 2, 3],.covering 6 [0],.covering 6 [1],.covering 6 [2],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 7 [3]]
private theorem FourPaschPin01pass0 : chunk FourPaschPin01.db FourPaschPin01Pins 0 FourPaschPin01t0 = true := by decide +kernel
theorem FourPaschPin01Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourPaschPin01pass0
private def FourPaschPin01t18 : Array Tag := #[.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 7 513,.sameRow 0 12 68,.sameRow 0 12 72,.sameRow 0 12 132,.sameRow 0 18 66,.sameRow 0 18 258,.sameRow 0 25 513,.sameRow 0 33 513,.sameRow 0 42 66,.sameRow 0 42 96,.sameRow 0 42 258,.sameRow 0 42 288,.sameRow 0 65 513,.sameRow 0 66 68]
private theorem FourPaschPin01pass18 : chunk FourPaschPin01.db FourPaschPin01Pins 18 FourPaschPin01t18 = true := by decide +kernel
theorem FourPaschPin01Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 36 :=
  appendChunk h hs (FourPaschPin01Prefix18 h hs) FourPaschPin01pass18
private def FourPaschPin01t36 : Array Tag := #[.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 68 72,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 72 136,.sameRow 0 72 264,.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 96 160,.sameRow 0 96 288,.sameRow 0 129 513,.sameRow 0 130 258,.sameRow 0 132 260,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 272]
private theorem FourPaschPin01pass36 : chunk FourPaschPin01.db FourPaschPin01Pins 36 FourPaschPin01t36 = true := by decide +kernel
theorem FourPaschPin01Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 54 :=
  appendChunk h hs (FourPaschPin01Prefix36 h hs) FourPaschPin01pass36
private def FourPaschPin01t54 : Array Tag := #[.sameRow 0 144 384,.sameRow 0 160 288,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 264 288,.sameRow 0 264 384,.sameRow 0 272 384,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 7 514,.sameRow 1 12 68,.sameRow 1 12 260,.sameRow 1 18 514]
private theorem FourPaschPin01pass54 : chunk FourPaschPin01.db FourPaschPin01Pins 54 FourPaschPin01t54 = true := by decide +kernel
theorem FourPaschPin01Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 72 :=
  appendChunk h hs (FourPaschPin01Prefix54 h hs) FourPaschPin01pass54
private def FourPaschPin01t72 : Array Tag := #[.sameRow 1 25 129,.sameRow 1 33 65,.sameRow 1 33 129,.sameRow 1 42 514,.sameRow 1 52 96,.sameRow 1 52 144,.sameRow 1 65 129,.sameRow 1 65 257,.sameRow 1 66 514,.sameRow 1 68 72,.sameRow 1 68 96,.sameRow 1 68 132,.sameRow 1 68 260,.sameRow 1 72 136,.sameRow 1 72 264,.sameRow 1 80 272,.sameRow 1 96 160,.sameRow 1 96 288]
private theorem FourPaschPin01pass72 : chunk FourPaschPin01.db FourPaschPin01Pins 72 FourPaschPin01t72 = true := by decide +kernel
theorem FourPaschPin01Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 90 :=
  appendChunk h hs (FourPaschPin01Prefix72 h hs) FourPaschPin01pass72
private def FourPaschPin01t90 : Array Tag := #[.sameRow 1 129 257,.sameRow 1 130 514,.sameRow 1 132 260,.sameRow 1 136 264,.sameRow 1 144 272,.sameRow 1 144 384,.sameRow 1 160 288,.sameRow 1 258 514,.sameRow 1 272 384,.sameRow 1 514 516,.sameRow 1 514 520,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 12 516,.sameRow 2 18 66]
private theorem FourPaschPin01pass90 : chunk FourPaschPin01.db FourPaschPin01Pins 90 FourPaschPin01t90 = true := by decide +kernel
theorem FourPaschPin01Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 108 :=
  appendChunk h hs (FourPaschPin01Prefix90 h hs) FourPaschPin01pass90
private def FourPaschPin01t108 : Array Tag := #[.sameRow 2 18 130,.sameRow 2 25 65,.sameRow 2 25 72,.sameRow 2 25 80,.sameRow 2 25 129,.sameRow 2 25 144,.sameRow 2 33 65,.sameRow 2 42 66,.sameRow 2 42 72,.sameRow 2 42 96,.sameRow 2 52 516,.sameRow 2 65 129,.sameRow 2 65 257,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 68 516,.sameRow 2 72 80,.sameRow 2 72 96]
private theorem FourPaschPin01pass108 : chunk FourPaschPin01.db FourPaschPin01Pins 108 FourPaschPin01t108 = true := by decide +kernel
theorem FourPaschPin01Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 126 :=
  appendChunk h hs (FourPaschPin01Prefix108 h hs) FourPaschPin01pass108
private def FourPaschPin01t126 : Array Tag := #[.sameRow 2 72 136,.sameRow 2 72 264,.sameRow 2 80 96,.sameRow 2 80 144,.sameRow 2 80 272,.sameRow 2 96 160,.sameRow 2 96 288,.sameRow 2 129 257,.sameRow 2 130 258,.sameRow 2 132 516,.sameRow 2 136 144,.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 272,.sameRow 2 144 384,.sameRow 2 160 288,.sameRow 2 160 384,.sameRow 2 260 516]
private theorem FourPaschPin01pass126 : chunk FourPaschPin01.db FourPaschPin01Pins 126 FourPaschPin01t126 = true := by decide +kernel
theorem FourPaschPin01Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 144 :=
  appendChunk h hs (FourPaschPin01Prefix126 h hs) FourPaschPin01pass126
private def FourPaschPin01t144 : Array Tag := #[.sameRow 2 264 272,.sameRow 2 264 384,.sameRow 2 272 384,.sameRow 2 288 384,.sameRow 2 516 520,.sameRow 2 516 528,.sameRow 2 516 544,.sameRow 2 516 576,.sameRow 2 516 640,.sameRow 2 516 768,.sameRow 3 12 132,.sameRow 3 12 260,.sameRow 3 25 257,.sameRow 3 33 257,.sameRow 3 42 130,.sameRow 3 42 160,.sameRow 3 68 576,.sameRow 3 72 576]
private theorem FourPaschPin01pass144 : chunk FourPaschPin01.db FourPaschPin01Pins 144 FourPaschPin01t144 = true := by decide +kernel
theorem FourPaschPin01Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 162 :=
  appendChunk h hs (FourPaschPin01Prefix144 h hs) FourPaschPin01pass144
private def FourPaschPin01t162 : Array Tag := #[.sameRow 3 80 576,.sameRow 3 96 576,.sameRow 3 129 144,.sameRow 3 129 257,.sameRow 3 130 258,.sameRow 3 132 260,.sameRow 3 136 264,.sameRow 3 144 272,.sameRow 3 160 288,.sameRow 3 192 576,.sameRow 3 257 272,.sameRow 3 260 272,.sameRow 3 320 576,.sameRow 3 520 576,.sameRow 3 528 576,.sameRow 3 544 576,.sameRow 3 576 640,.sameRow 3 576 768]
private theorem FourPaschPin01pass162 : chunk FourPaschPin01.db FourPaschPin01Pins 162 FourPaschPin01t162 = true := by decide +kernel
theorem FourPaschPin01Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin01Pins,chosen rs p) : Prefix (actual rs) FourPaschPin01.db 180 :=
  appendChunk h hs (FourPaschPin01Prefix162 h hs) FourPaschPin01pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
