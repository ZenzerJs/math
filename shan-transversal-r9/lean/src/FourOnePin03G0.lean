import FourOnePin03Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin03t0 : Array Tag := #[.covering 1 [0, 2, 3],.covering 2 [0, 1, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3]]
private theorem FourOnePin03pass0 : chunk FourOnePin03.db FourOnePin03Pins 0 FourOnePin03t0 = true := by decide +kernel
theorem FourOnePin03Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin03pass0
private def FourOnePin03t18 : Array Tag := #[.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 34,.sameRow 0 14 66,.sameRow 0 14 68,.sameRow 0 14 130,.sameRow 0 14 132]
private theorem FourOnePin03pass18 : chunk FourOnePin03.db FourOnePin03Pins 18 FourOnePin03t18 = true := by decide +kernel
theorem FourOnePin03Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 36 :=
  appendChunk h hs (FourOnePin03Prefix18 h hs) FourOnePin03pass18
private def FourOnePin03t36 : Array Tag := #[.sameRow 0 14 258,.sameRow 0 14 260,.sameRow 0 19 513,.sameRow 0 20 48,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 144,.sameRow 0 20 260,.sameRow 0 20 272,.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 80,.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 66]
private theorem FourOnePin03pass36 : chunk FourOnePin03.db FourOnePin03Pins 36 FourOnePin03t36 = true := by decide +kernel
theorem FourOnePin03Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 54 :=
  appendChunk h hs (FourOnePin03Prefix36 h hs) FourOnePin03pass36
private def FourOnePin03t54 : Array Tag := #[.sameRow 0 34 130,.sameRow 0 34 160,.sameRow 0 34 258,.sameRow 0 37 513,.sameRow 0 40 48,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 96,.sameRow 0 48 144,.sameRow 0 48 160,.sameRow 0 48 272,.sameRow 0 48 288,.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 192]
private theorem FourOnePin03pass54 : chunk FourOnePin03.db FourOnePin03Pins 54 FourOnePin03t54 = true := by decide +kernel
theorem FourOnePin03Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 72 :=
  appendChunk h hs (FourOnePin03Prefix54 h hs) FourOnePin03pass54
private def FourOnePin03t72 : Array Tag := #[.sameRow 0 66 258,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 260,.sameRow 0 73 513,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 80 320,.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 132,.sameRow 0 130 144,.sameRow 0 130 160]
private theorem FourOnePin03pass72 : chunk FourOnePin03.db FourOnePin03Pins 72 FourOnePin03t72 = true := by decide +kernel
theorem FourOnePin03Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 90 :=
  appendChunk h hs (FourOnePin03Prefix72 h hs) FourOnePin03pass72
private def FourOnePin03t90 : Array Tag := #[.sameRow 0 130 258,.sameRow 0 130 384,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 320]
private theorem FourOnePin03pass90 : chunk FourOnePin03.db FourOnePin03Pins 90 FourOnePin03t90 = true := by decide +kernel
theorem FourOnePin03Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 108 :=
  appendChunk h hs (FourOnePin03Prefix90 h hs) FourOnePin03pass90
private def FourOnePin03t108 : Array Tag := #[.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 264,.sameRow 0 258 272,.sameRow 0 258 288,.sameRow 0 258 320,.sameRow 0 258 384,.sameRow 0 260 272,.sameRow 0 264 272,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384]
private theorem FourOnePin03pass108 : chunk FourOnePin03.db FourOnePin03Pins 108 FourOnePin03t108 = true := by decide +kernel
theorem FourOnePin03Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 126 :=
  appendChunk h hs (FourOnePin03Prefix108 h hs) FourOnePin03pass108
private def FourOnePin03t126 : Array Tag := #[.sameRow 0 513 514,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 514,.sameRow 1 19 514,.sameRow 1 20 37,.sameRow 1 20 68,.sameRow 1 20 80,.sameRow 1 20 132,.sameRow 1 20 260,.sameRow 1 24 40,.sameRow 1 24 48,.sameRow 1 24 73]
private theorem FourOnePin03pass126 : chunk FourOnePin03.db FourOnePin03Pins 126 FourOnePin03t126 = true := by decide +kernel
theorem FourOnePin03Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 144 :=
  appendChunk h hs (FourOnePin03Prefix126 h hs) FourOnePin03pass126
private def FourOnePin03t144 : Array Tag := #[.sameRow 1 24 80,.sameRow 1 24 264,.sameRow 1 24 272,.sameRow 1 34 514,.sameRow 1 37 68,.sameRow 1 37 132,.sameRow 1 37 257,.sameRow 1 37 260,.sameRow 1 40 73,.sameRow 1 40 96,.sameRow 1 40 136,.sameRow 1 40 264,.sameRow 1 40 288,.sameRow 1 48 80,.sameRow 1 48 96,.sameRow 1 48 288,.sameRow 1 66 514,.sameRow 1 68 80]
private theorem FourOnePin03pass144 : chunk FourOnePin03.db FourOnePin03Pins 144 FourOnePin03t144 = true := by decide +kernel
theorem FourOnePin03Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 162 :=
  appendChunk h hs (FourOnePin03Prefix144 h hs) FourOnePin03pass144
private def FourOnePin03t162 : Array Tag := #[.sameRow 1 68 260,.sameRow 1 73 96,.sameRow 1 73 129,.sameRow 1 73 136,.sameRow 1 80 96,.sameRow 1 80 272,.sameRow 1 80 320,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 320,.sameRow 1 129 257,.sameRow 1 130 514,.sameRow 1 132 260,.sameRow 1 136 160,.sameRow 1 136 192,.sameRow 1 144 160,.sameRow 1 144 192,.sameRow 1 144 272]
private theorem FourOnePin03pass162 : chunk FourOnePin03.db FourOnePin03Pins 162 FourOnePin03t162 = true := by decide +kernel
theorem FourOnePin03Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin03Pins,chosen rs p) : Prefix (actual rs) FourOnePin03.db 180 :=
  appendChunk h hs (FourOnePin03Prefix162 h hs) FourOnePin03pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
