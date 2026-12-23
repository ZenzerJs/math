import FourOnePin10Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin10t0 : Array Tag := #[.covering 1 [0, 1, 2],.covering 1 [0, 1, 3],.covering 1 [0, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 3],.covering 5 [1, 3]]
private theorem FourOnePin10pass0 : chunk FourOnePin10.db FourOnePin10Pins 0 FourOnePin10t0 = true := by decide +kernel
theorem FourOnePin10Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin10pass0
private def FourOnePin10t18 : Array Tag := #[.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 66,.sameRow 0 14 68,.sameRow 0 14 130,.sameRow 0 14 132,.sameRow 0 14 136]
private theorem FourOnePin10pass18 : chunk FourOnePin10.db FourOnePin10Pins 18 FourOnePin10t18 = true := by decide +kernel
theorem FourOnePin10Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 36 :=
  appendChunk h hs (FourOnePin10Prefix18 h hs) FourOnePin10pass18
private def FourOnePin10t36 : Array Tag := #[.sameRow 0 14 258,.sameRow 0 14 260,.sameRow 0 14 264,.sameRow 0 19 513,.sameRow 0 20 24,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 144,.sameRow 0 24 48,.sameRow 0 24 80,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 66,.sameRow 0 34 96,.sameRow 0 34 130]
private theorem FourOnePin10pass36 : chunk FourOnePin10.db FourOnePin10Pins 36 FourOnePin10t36 = true := by decide +kernel
theorem FourOnePin10Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 54 :=
  appendChunk h hs (FourOnePin10Prefix36 h hs) FourOnePin10pass36
private def FourOnePin10t54 : Array Tag := #[.sameRow 0 34 160,.sameRow 0 34 258,.sameRow 0 34 288,.sameRow 0 37 513,.sameRow 0 40 48,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 144,.sameRow 0 66 68,.sameRow 0 66 80,.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 192,.sameRow 0 66 258,.sameRow 0 66 320]
private theorem FourOnePin10pass54 : chunk FourOnePin10.db FourOnePin10Pins 54 FourOnePin10t54 = true := by decide +kernel
theorem FourOnePin10Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 72 :=
  appendChunk h hs (FourOnePin10Prefix54 h hs) FourOnePin10pass54
private def FourOnePin10t72 : Array Tag := #[.sameRow 0 68 80,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 73 513,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 272,.sameRow 0 80 320,.sameRow 0 96 160,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 132,.sameRow 0 130 136,.sameRow 0 130 160]
private theorem FourOnePin10pass72 : chunk FourOnePin10.db FourOnePin10Pins 72 FourOnePin10t72 = true := by decide +kernel
theorem FourOnePin10Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 90 :=
  appendChunk h hs (FourOnePin10Prefix72 h hs) FourOnePin10pass72
private def FourOnePin10t90 : Array Tag := #[.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 136,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 264,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 260,.sameRow 0 258 264,.sameRow 0 258 272,.sameRow 0 258 288]
private theorem FourOnePin10pass90 : chunk FourOnePin10.db FourOnePin10Pins 90 FourOnePin10t90 = true := by decide +kernel
theorem FourOnePin10Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 108 :=
  appendChunk h hs (FourOnePin10Prefix90 h hs) FourOnePin10pass90
private def FourOnePin10t108 : Array Tag := #[.sameRow 0 258 320,.sameRow 0 258 384,.sameRow 0 260 264,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528]
private theorem FourOnePin10pass108 : chunk FourOnePin10.db FourOnePin10Pins 108 FourOnePin10t108 = true := by decide +kernel
theorem FourOnePin10Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 126 :=
  appendChunk h hs (FourOnePin10Prefix108 h hs) FourOnePin10pass108
private def FourOnePin10t126 : Array Tag := #[.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 40,.sameRow 1 14 68,.sameRow 1 14 136,.sameRow 1 14 258,.sameRow 1 19 528,.sameRow 1 20 528,.sameRow 1 24 528,.sameRow 1 34 40,.sameRow 1 34 66,.sameRow 1 34 96,.sameRow 1 34 258,.sameRow 1 34 288,.sameRow 1 40 73,.sameRow 1 40 96]
private theorem FourOnePin10pass126 : chunk FourOnePin10.db FourOnePin10Pins 126 FourOnePin10t126 = true := by decide +kernel
theorem FourOnePin10Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 144 :=
  appendChunk h hs (FourOnePin10Prefix126 h hs) FourOnePin10pass126
private def FourOnePin10t144 : Array Tag := #[.sameRow 1 40 136,.sameRow 1 40 160,.sameRow 1 40 288,.sameRow 1 48 528,.sameRow 1 66 68,.sameRow 1 66 130,.sameRow 1 66 192,.sameRow 1 66 258,.sameRow 1 66 320,.sameRow 1 68 73,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 260,.sameRow 1 68 320,.sameRow 1 73 136,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320]
private theorem FourOnePin10pass144 : chunk FourOnePin10.db FourOnePin10Pins 144 FourOnePin10t144 = true := by decide +kernel
theorem FourOnePin10Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 162 :=
  appendChunk h hs (FourOnePin10Prefix144 h hs) FourOnePin10pass144
private def FourOnePin10t162 : Array Tag := #[.sameRow 1 80 528,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320,.sameRow 1 129 257,.sameRow 1 130 132,.sameRow 1 130 136,.sameRow 1 130 192,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 136,.sameRow 1 132 160,.sameRow 1 132 192,.sameRow 1 132 260,.sameRow 1 132 384,.sameRow 1 136 160,.sameRow 1 136 192,.sameRow 1 136 264]
private theorem FourOnePin10pass162 : chunk FourOnePin10.db FourOnePin10Pins 162 FourOnePin10t162 = true := by decide +kernel
theorem FourOnePin10Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin10Pins,chosen rs p) : Prefix (actual rs) FourOnePin10.db 180 :=
  appendChunk h hs (FourOnePin10Prefix162 h hs) FourOnePin10pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
