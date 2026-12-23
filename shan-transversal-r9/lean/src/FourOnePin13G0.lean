import FourOnePin13Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin13t0 : Array Tag := #[.covering 0 [0, 1, 2, 3],.covering 1 [1, 2, 3],.covering 2 [0, 2, 3],.covering 3 [0, 1, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2]]
private theorem FourOnePin13pass0 : chunk FourOnePin13.db FourOnePin13Pins 0 FourOnePin13t0 = true := by decide +kernel
theorem FourOnePin13Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin13pass0
private def FourOnePin13t18 : Array Tag := #[.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [2],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 14 514,.sameRow 0 19 514,.sameRow 0 20 37,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 260]
private theorem FourOnePin13pass18 : chunk FourOnePin13.db FourOnePin13Pins 18 FourOnePin13t18 = true := by decide +kernel
theorem FourOnePin13Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 36 :=
  appendChunk h hs (FourOnePin13Prefix18 h hs) FourOnePin13pass18
private def FourOnePin13t36 : Array Tag := #[.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 514,.sameRow 0 37 96,.sameRow 0 37 129,.sameRow 0 37 132,.sameRow 0 37 160,.sameRow 0 37 288,.sameRow 0 40 48,.sameRow 0 40 73,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80]
private theorem FourOnePin13pass36 : chunk FourOnePin13.db FourOnePin13Pins 36 FourOnePin13t36 = true := by decide +kernel
theorem FourOnePin13Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 54 :=
  appendChunk h hs (FourOnePin13Prefix36 h hs) FourOnePin13pass36
private def FourOnePin13t54 : Array Tag := #[.sameRow 0 48 96,.sameRow 0 48 144,.sameRow 0 48 160,.sameRow 0 48 272,.sameRow 0 48 288,.sameRow 0 66 514,.sameRow 0 68 73,.sameRow 0 68 80,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 73 96,.sameRow 0 73 129,.sameRow 0 73 192,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 192]
private theorem FourOnePin13pass54 : chunk FourOnePin13.db FourOnePin13Pins 54 FourOnePin13t54 = true := by decide +kernel
theorem FourOnePin13Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 72 :=
  appendChunk h hs (FourOnePin13Prefix54 h hs) FourOnePin13pass54
private def FourOnePin13t72 : Array Tag := #[.sameRow 0 80 272,.sameRow 0 80 320,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 129 257,.sameRow 0 129 384,.sameRow 0 130 514,.sameRow 0 132 160,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 288]
private theorem FourOnePin13pass72 : chunk FourOnePin13.db FourOnePin13Pins 72 FourOnePin13t72 = true := by decide +kernel
theorem FourOnePin13Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 90 :=
  appendChunk h hs (FourOnePin13Prefix72 h hs) FourOnePin13pass72
private def FourOnePin13t90 : Array Tag := #[.sameRow 0 160 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 320,.sameRow 0 257 384,.sameRow 0 258 514,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 272 288,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384]
private theorem FourOnePin13pass90 : chunk FourOnePin13.db FourOnePin13Pins 90 FourOnePin13t90 = true := by decide +kernel
theorem FourOnePin13Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 108 :=
  appendChunk h hs (FourOnePin13Prefix90 h hs) FourOnePin13pass90
private def FourOnePin13t108 : Array Tag := #[.sameRow 0 513 514,.sameRow 0 514 516,.sameRow 0 514 520,.sameRow 0 514 528,.sameRow 0 514 544,.sameRow 0 514 576,.sameRow 0 514 640,.sameRow 0 514 768,.sameRow 1 14 516,.sameRow 1 19 66,.sameRow 1 19 73,.sameRow 1 19 80,.sameRow 1 19 129,.sameRow 1 19 130,.sameRow 1 19 144,.sameRow 1 19 257,.sameRow 1 19 258,.sameRow 1 19 272]
private theorem FourOnePin13pass108 : chunk FourOnePin13.db FourOnePin13Pins 108 FourOnePin13t108 = true := by decide +kernel
theorem FourOnePin13Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 126 :=
  appendChunk h hs (FourOnePin13Prefix108 h hs) FourOnePin13pass108
private def FourOnePin13t126 : Array Tag := #[.sameRow 1 20 516,.sameRow 1 24 40,.sameRow 1 24 48,.sameRow 1 24 80,.sameRow 1 24 136,.sameRow 1 24 144,.sameRow 1 24 272,.sameRow 1 34 48,.sameRow 1 34 66,.sameRow 1 34 96,.sameRow 1 34 130,.sameRow 1 34 160,.sameRow 1 34 258,.sameRow 1 37 516,.sameRow 1 40 48,.sameRow 1 40 73,.sameRow 1 40 136,.sameRow 1 40 264]
private theorem FourOnePin13pass126 : chunk FourOnePin13.db FourOnePin13Pins 126 FourOnePin13t126 = true := by decide +kernel
theorem FourOnePin13Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 144 :=
  appendChunk h hs (FourOnePin13Prefix126 h hs) FourOnePin13pass126
private def FourOnePin13t144 : Array Tag := #[.sameRow 1 40 288,.sameRow 1 48 80,.sameRow 1 48 96,.sameRow 1 48 144,.sameRow 1 48 160,.sameRow 1 48 272,.sameRow 1 48 288,.sameRow 1 66 80,.sameRow 1 66 130,.sameRow 1 66 192,.sameRow 1 66 258,.sameRow 1 66 320,.sameRow 1 68 516,.sameRow 1 73 80,.sameRow 1 73 129,.sameRow 1 73 257,.sameRow 1 73 264,.sameRow 1 73 320]
private theorem FourOnePin13pass144 : chunk FourOnePin13.db FourOnePin13Pins 144 FourOnePin13t144 = true := by decide +kernel
theorem FourOnePin13Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 162 :=
  appendChunk h hs (FourOnePin13Prefix144 h hs) FourOnePin13pass144
private def FourOnePin13t162 : Array Tag := #[.sameRow 1 80 96,.sameRow 1 80 144,.sameRow 1 80 192,.sameRow 1 80 272,.sameRow 1 80 320,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320,.sameRow 1 129 144,.sameRow 1 129 192,.sameRow 1 129 257,.sameRow 1 130 144,.sameRow 1 130 192,.sameRow 1 130 258,.sameRow 1 130 384,.sameRow 1 132 516,.sameRow 1 136 144]
private theorem FourOnePin13pass162 : chunk FourOnePin13.db FourOnePin13Pins 162 FourOnePin13t162 = true := by decide +kernel
theorem FourOnePin13Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin13Pins,chosen rs p) : Prefix (actual rs) FourOnePin13.db 180 :=
  appendChunk h hs (FourOnePin13Prefix162 h hs) FourOnePin13pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
