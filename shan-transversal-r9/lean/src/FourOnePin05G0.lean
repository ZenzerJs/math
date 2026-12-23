import FourOnePin05Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin05t0 : Array Tag := #[.covering 1 [0, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 3],.covering 4 [1, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3]]
private theorem FourOnePin05pass0 : chunk FourOnePin05.db FourOnePin05Pins 0 FourOnePin05t0 = true := by decide +kernel
theorem FourOnePin05Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin05pass0
private def FourOnePin05t18 : Array Tag := #[.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 20,.sameRow 0 14 24,.sameRow 0 14 34,.sameRow 0 14 40,.sameRow 0 14 66]
private theorem FourOnePin05pass18 : chunk FourOnePin05.db FourOnePin05Pins 18 FourOnePin05t18 = true := by decide +kernel
theorem FourOnePin05Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 36 :=
  appendChunk h hs (FourOnePin05Prefix18 h hs) FourOnePin05pass18
private def FourOnePin05t36 : Array Tag := #[.sameRow 0 14 68,.sameRow 0 14 258,.sameRow 0 14 260,.sameRow 0 19 513,.sameRow 0 20 24,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 144,.sameRow 0 20 260,.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 80,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 66]
private theorem FourOnePin05pass36 : chunk FourOnePin05.db FourOnePin05Pins 36 FourOnePin05t36 = true := by decide +kernel
theorem FourOnePin05Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 54 :=
  appendChunk h hs (FourOnePin05Prefix36 h hs) FourOnePin05pass36
private def FourOnePin05t54 : Array Tag := #[.sameRow 0 34 96,.sameRow 0 34 130,.sameRow 0 34 258,.sameRow 0 34 288,.sameRow 0 37 513,.sameRow 0 40 48,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 96,.sameRow 0 48 144,.sameRow 0 48 160,.sameRow 0 48 272,.sameRow 0 48 288,.sameRow 0 66 96]
private theorem FourOnePin05pass54 : chunk FourOnePin05.db FourOnePin05Pins 54 FourOnePin05t54 = true := by decide +kernel
theorem FourOnePin05Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 72 :=
  appendChunk h hs (FourOnePin05Prefix54 h hs) FourOnePin05pass54
private def FourOnePin05t72 : Array Tag := #[.sameRow 0 66 130,.sameRow 0 66 192,.sameRow 0 66 258,.sameRow 0 68 80,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 73 513,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 80 320,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288]
private theorem FourOnePin05pass72 : chunk FourOnePin05.db FourOnePin05Pins 72 FourOnePin05t72 = true := by decide +kernel
theorem FourOnePin05Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 90 :=
  appendChunk h hs (FourOnePin05Prefix72 h hs) FourOnePin05pass72
private def FourOnePin05t90 : Array Tag := #[.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 192,.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 136,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 272]
private theorem FourOnePin05pass90 : chunk FourOnePin05.db FourOnePin05Pins 90 FourOnePin05t90 = true := by decide +kernel
theorem FourOnePin05Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 108 :=
  appendChunk h hs (FourOnePin05Prefix90 h hs) FourOnePin05pass90
private def FourOnePin05t108 : Array Tag := #[.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 260,.sameRow 0 258 320,.sameRow 0 258 384,.sameRow 0 260 264,.sameRow 0 260 272,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 288,.sameRow 0 264 320]
private theorem FourOnePin05pass108 : chunk FourOnePin05.db FourOnePin05Pins 108 FourOnePin05t108 = true := by decide +kernel
theorem FourOnePin05Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 126 :=
  appendChunk h hs (FourOnePin05Prefix108 h hs) FourOnePin05pass108
private def FourOnePin05t126 : Array Tag := #[.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 514,.sameRow 1 19 514,.sameRow 1 20 24]
private theorem FourOnePin05pass126 : chunk FourOnePin05.db FourOnePin05Pins 126 FourOnePin05t126 = true := by decide +kernel
theorem FourOnePin05Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 144 :=
  appendChunk h hs (FourOnePin05Prefix126 h hs) FourOnePin05pass126
private def FourOnePin05t144 : Array Tag := #[.sameRow 1 20 37,.sameRow 1 20 68,.sameRow 1 20 80,.sameRow 1 20 132,.sameRow 1 24 40,.sameRow 1 24 48,.sameRow 1 24 80,.sameRow 1 24 136,.sameRow 1 24 144,.sameRow 1 24 264,.sameRow 1 24 272,.sameRow 1 34 514,.sameRow 1 37 40,.sameRow 1 37 68,.sameRow 1 37 73,.sameRow 1 37 96,.sameRow 1 37 129,.sameRow 1 37 132]
private theorem FourOnePin05pass144 : chunk FourOnePin05.db FourOnePin05Pins 144 FourOnePin05t144 = true := by decide +kernel
theorem FourOnePin05Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 162 :=
  appendChunk h hs (FourOnePin05Prefix144 h hs) FourOnePin05pass144
private def FourOnePin05t162 : Array Tag := #[.sameRow 1 37 257,.sameRow 1 37 288,.sameRow 1 40 48,.sameRow 1 40 73,.sameRow 1 40 96,.sameRow 1 40 136,.sameRow 1 40 160,.sameRow 1 40 264,.sameRow 1 40 288,.sameRow 1 48 80,.sameRow 1 48 96,.sameRow 1 48 272,.sameRow 1 66 514,.sameRow 1 68 73,.sameRow 1 68 80,.sameRow 1 68 96,.sameRow 1 68 132,.sameRow 1 68 192]
private theorem FourOnePin05pass162 : chunk FourOnePin05.db FourOnePin05Pins 162 FourOnePin05t162 = true := by decide +kernel
theorem FourOnePin05Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin05Pins,chosen rs p) : Prefix (actual rs) FourOnePin05.db 180 :=
  appendChunk h hs (FourOnePin05Prefix162 h hs) FourOnePin05pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
