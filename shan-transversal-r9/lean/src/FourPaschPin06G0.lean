import FourPaschPin06Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
private def FourPaschPin06t0 : Array Tag := #[.covering 0 [1, 2, 3],.covering 1 [0, 1, 2],.covering 1 [0, 1, 3],.covering 1 [0, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1, 2],.covering 4 [0, 1, 3],.covering 4 [0, 2, 3],.covering 4 [1, 2, 3],.covering 5 [0, 2, 3]]
private theorem FourPaschPin06pass0 : chunk FourPaschPin06.db FourPaschPin06Pins 0 FourPaschPin06t0 = true := by decide +kernel
theorem FourPaschPin06Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourPaschPin06pass0
private def FourPaschPin06t18 : Array Tag := #[.covering 6 [0],.covering 6 [1],.covering 6 [3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 7 513,.sameRow 0 12 68,.sameRow 0 12 72,.sameRow 0 12 132,.sameRow 0 12 136,.sameRow 0 18 66,.sameRow 0 18 80,.sameRow 0 18 130]
private theorem FourPaschPin06pass18 : chunk FourPaschPin06.db FourPaschPin06Pins 18 FourPaschPin06t18 = true := by decide +kernel
theorem FourPaschPin06Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 36 :=
  appendChunk h hs (FourPaschPin06Prefix18 h hs) FourPaschPin06pass18
private def FourPaschPin06t36 : Array Tag := #[.sameRow 0 18 144,.sameRow 0 18 272,.sameRow 0 25 513,.sameRow 0 33 513,.sameRow 0 42 66,.sameRow 0 42 96,.sameRow 0 42 130,.sameRow 0 42 160,.sameRow 0 52 96,.sameRow 0 52 144,.sameRow 0 52 160,.sameRow 0 65 513,.sameRow 0 66 68,.sameRow 0 66 72,.sameRow 0 66 80,.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 192]
private theorem FourPaschPin06pass36 : chunk FourPaschPin06.db FourPaschPin06Pins 36 FourPaschPin06t36 = true := by decide +kernel
theorem FourPaschPin06Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 54 :=
  appendChunk h hs (FourPaschPin06Prefix36 h hs) FourPaschPin06pass36
private def FourPaschPin06t54 : Array Tag := #[.sameRow 0 66 258,.sameRow 0 66 320,.sameRow 0 68 72,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 72 96,.sameRow 0 72 136,.sameRow 0 72 192,.sameRow 0 72 264,.sameRow 0 72 320,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 80 320]
private theorem FourPaschPin06pass54 : chunk FourPaschPin06.db FourPaschPin06Pins 54 FourPaschPin06t54 = true := by decide +kernel
theorem FourPaschPin06Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 72 :=
  appendChunk h hs (FourPaschPin06Prefix54 h hs) FourPaschPin06pass54
private def FourPaschPin06t72 : Array Tag := #[.sameRow 0 96 160,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 132,.sameRow 0 130 144,.sameRow 0 130 160,.sameRow 0 130 192,.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 136,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 264,.sameRow 0 136 384]
private theorem FourPaschPin06pass72 : chunk FourPaschPin06.db FourPaschPin06Pins 72 FourPaschPin06t72 = true := by decide +kernel
theorem FourPaschPin06Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 90 :=
  appendChunk h hs (FourPaschPin06Prefix72 h hs) FourPaschPin06pass72
private def FourPaschPin06t90 : Array Tag := #[.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 288,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 260,.sameRow 0 258 264,.sameRow 0 258 272,.sameRow 0 258 320,.sameRow 0 258 384,.sameRow 0 260 272,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 320]
private theorem FourPaschPin06pass90 : chunk FourPaschPin06.db FourPaschPin06Pins 90 FourPaschPin06t90 = true := by decide +kernel
theorem FourPaschPin06Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 108 :=
  appendChunk h hs (FourPaschPin06Prefix90 h hs) FourPaschPin06pass90
private def FourPaschPin06t108 : Array Tag := #[.sameRow 0 264 384,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 7 12,.sameRow 1 7 18,.sameRow 1 7 65,.sameRow 1 7 66,.sameRow 1 7 68]
private theorem FourPaschPin06pass108 : chunk FourPaschPin06.db FourPaschPin06Pins 108 FourPaschPin06t108 = true := by decide +kernel
theorem FourPaschPin06Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 126 :=
  appendChunk h hs (FourPaschPin06Prefix108 h hs) FourPaschPin06pass108
private def FourPaschPin06t126 : Array Tag := #[.sameRow 1 7 129,.sameRow 1 7 130,.sameRow 1 7 132,.sameRow 1 7 258,.sameRow 1 12 25,.sameRow 1 12 68,.sameRow 1 12 72,.sameRow 1 12 132,.sameRow 1 12 136,.sameRow 1 18 25,.sameRow 1 18 66,.sameRow 1 18 80,.sameRow 1 18 130,.sameRow 1 18 144,.sameRow 1 18 272,.sameRow 1 25 65,.sameRow 1 25 72,.sameRow 1 25 80]
private theorem FourPaschPin06pass126 : chunk FourPaschPin06.db FourPaschPin06Pins 126 FourPaschPin06t126 = true := by decide +kernel
theorem FourPaschPin06Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 144 :=
  appendChunk h hs (FourPaschPin06Prefix126 h hs) FourPaschPin06pass126
private def FourPaschPin06t144 : Array Tag := #[.sameRow 1 25 129,.sameRow 1 25 144,.sameRow 1 33 544,.sameRow 1 42 544,.sameRow 1 52 544,.sameRow 1 65 129,.sameRow 1 66 68,.sameRow 1 66 72,.sameRow 1 66 80,.sameRow 1 66 130,.sameRow 1 66 192,.sameRow 1 66 258,.sameRow 1 66 320,.sameRow 1 68 72,.sameRow 1 68 80,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 260]
private theorem FourPaschPin06pass144 : chunk FourPaschPin06.db FourPaschPin06Pins 144 FourPaschPin06t144 = true := by decide +kernel
theorem FourPaschPin06Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 162 :=
  appendChunk h hs (FourPaschPin06Prefix144 h hs) FourPaschPin06pass144
private def FourPaschPin06t162 : Array Tag := #[.sameRow 1 68 320,.sameRow 1 72 80,.sameRow 1 72 136,.sameRow 1 72 192,.sameRow 1 72 264,.sameRow 1 72 320,.sameRow 1 80 144,.sameRow 1 80 192,.sameRow 1 80 272,.sameRow 1 80 320,.sameRow 1 96 544,.sameRow 1 129 136,.sameRow 1 129 192,.sameRow 1 129 257,.sameRow 1 130 132,.sameRow 1 130 136,.sameRow 1 130 144,.sameRow 1 130 258]
private theorem FourPaschPin06pass162 : chunk FourPaschPin06.db FourPaschPin06Pins 162 FourPaschPin06t162 = true := by decide +kernel
theorem FourPaschPin06Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourPaschPin06Pins,chosen rs p) : Prefix (actual rs) FourPaschPin06.db 180 :=
  appendChunk h hs (FourPaschPin06Prefix162 h hs) FourPaschPin06pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourPasch
