import FourOnePin08Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin08t0 : Array Tag := #[.covering 1 [0, 2, 3],.covering 2 [0, 1, 2],.covering 2 [0, 1, 3],.covering 2 [0, 2, 3],.covering 2 [1, 2, 3],.covering 3 [0, 1, 2],.covering 3 [0, 1, 3],.covering 3 [0, 2, 3],.covering 3 [1, 2, 3],.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 2],.covering 5 [0, 3]]
private theorem FourOnePin08pass0 : chunk FourOnePin08.db FourOnePin08Pins 0 FourOnePin08t0 = true := by decide +kernel
theorem FourOnePin08Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin08pass0
private def FourOnePin08t18 : Array Tag := #[.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0],.covering 7 [1],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.sameRow 0 14 20,.sameRow 0 14 34,.sameRow 0 14 40]
private theorem FourOnePin08pass18 : chunk FourOnePin08.db FourOnePin08Pins 18 FourOnePin08t18 = true := by decide +kernel
theorem FourOnePin08Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 36 :=
  appendChunk h hs (FourOnePin08Prefix18 h hs) FourOnePin08pass18
private def FourOnePin08t36 : Array Tag := #[.sameRow 0 14 130,.sameRow 0 14 132,.sameRow 0 14 136,.sameRow 0 14 258,.sameRow 0 14 260,.sameRow 0 14 264,.sameRow 0 19 513,.sameRow 0 20 24,.sameRow 0 20 48,.sameRow 0 20 68,.sameRow 0 20 80,.sameRow 0 20 132,.sameRow 0 20 144,.sameRow 0 20 260,.sameRow 0 20 272,.sameRow 0 24 40,.sameRow 0 24 48,.sameRow 0 24 80]
private theorem FourOnePin08pass36 : chunk FourOnePin08.db FourOnePin08Pins 36 FourOnePin08t36 = true := by decide +kernel
theorem FourOnePin08Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 54 :=
  appendChunk h hs (FourOnePin08Prefix36 h hs) FourOnePin08pass36
private def FourOnePin08t54 : Array Tag := #[.sameRow 0 24 136,.sameRow 0 24 144,.sameRow 0 24 264,.sameRow 0 24 272,.sameRow 0 34 66,.sameRow 0 34 130,.sameRow 0 34 258,.sameRow 0 34 288,.sameRow 0 37 513,.sameRow 0 40 48,.sameRow 0 40 96,.sameRow 0 40 136,.sameRow 0 40 160,.sameRow 0 40 264,.sameRow 0 40 288,.sameRow 0 48 80,.sameRow 0 48 96,.sameRow 0 48 144]
private theorem FourOnePin08pass54 : chunk FourOnePin08.db FourOnePin08Pins 54 FourOnePin08t54 = true := by decide +kernel
theorem FourOnePin08Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 72 :=
  appendChunk h hs (FourOnePin08Prefix54 h hs) FourOnePin08pass54
private def FourOnePin08t72 : Array Tag := #[.sameRow 0 48 160,.sameRow 0 48 272,.sameRow 0 48 288,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 66 320,.sameRow 0 68 80,.sameRow 0 68 96,.sameRow 0 68 132,.sameRow 0 68 192,.sameRow 0 68 260,.sameRow 0 68 320,.sameRow 0 73 513,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 272,.sameRow 0 80 320]
private theorem FourOnePin08pass72 : chunk FourOnePin08.db FourOnePin08Pins 72 FourOnePin08t72 = true := by decide +kernel
theorem FourOnePin08Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 90 :=
  appendChunk h hs (FourOnePin08Prefix72 h hs) FourOnePin08pass72
private def FourOnePin08t90 : Array Tag := #[.sameRow 0 96 160,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 513,.sameRow 0 130 144,.sameRow 0 130 258,.sameRow 0 132 136,.sameRow 0 132 144,.sameRow 0 132 160,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 132 384,.sameRow 0 136 144,.sameRow 0 136 160,.sameRow 0 136 192,.sameRow 0 136 264,.sameRow 0 136 384]
private theorem FourOnePin08pass90 : chunk FourOnePin08.db FourOnePin08Pins 90 FourOnePin08t90 = true := by decide +kernel
theorem FourOnePin08Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 108 :=
  appendChunk h hs (FourOnePin08Prefix90 h hs) FourOnePin08pass90
private def FourOnePin08t108 : Array Tag := #[.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 192,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 320,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 260,.sameRow 0 258 264,.sameRow 0 258 272,.sameRow 0 258 288,.sameRow 0 258 320,.sameRow 0 258 384,.sameRow 0 260 264,.sameRow 0 260 272]
private theorem FourOnePin08pass108 : chunk FourOnePin08.db FourOnePin08Pins 108 FourOnePin08t108 = true := by decide +kernel
theorem FourOnePin08Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 126 :=
  appendChunk h hs (FourOnePin08Prefix108 h hs) FourOnePin08pass108
private def FourOnePin08t126 : Array Tag := #[.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 264 272,.sameRow 0 264 288,.sameRow 0 264 320,.sameRow 0 264 384,.sameRow 0 272 288,.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 288 384,.sameRow 0 320 384,.sameRow 0 513 514,.sameRow 0 513 516,.sameRow 0 513 520,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576]
private theorem FourOnePin08pass126 : chunk FourOnePin08.db FourOnePin08Pins 126 FourOnePin08t126 = true := by decide +kernel
theorem FourOnePin08Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 144 :=
  appendChunk h hs (FourOnePin08Prefix126 h hs) FourOnePin08pass126
private def FourOnePin08t144 : Array Tag := #[.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 14 514,.sameRow 1 19 514,.sameRow 1 20 24,.sameRow 1 20 37,.sameRow 1 20 48,.sameRow 1 20 68,.sameRow 1 20 80,.sameRow 1 20 132,.sameRow 1 20 144,.sameRow 1 20 260,.sameRow 1 20 272,.sameRow 1 24 40,.sameRow 1 24 48,.sameRow 1 24 136,.sameRow 1 24 144,.sameRow 1 24 264]
private theorem FourOnePin08pass144 : chunk FourOnePin08.db FourOnePin08Pins 144 FourOnePin08t144 = true := by decide +kernel
theorem FourOnePin08Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 162 :=
  appendChunk h hs (FourOnePin08Prefix144 h hs) FourOnePin08pass144
private def FourOnePin08t162 : Array Tag := #[.sameRow 1 24 272,.sameRow 1 34 514,.sameRow 1 37 40,.sameRow 1 37 68,.sameRow 1 37 73,.sameRow 1 37 96,.sameRow 1 37 129,.sameRow 1 37 132,.sameRow 1 37 160,.sameRow 1 37 257,.sameRow 1 37 260,.sameRow 1 37 288,.sameRow 1 40 48,.sameRow 1 40 73,.sameRow 1 40 96,.sameRow 1 40 136,.sameRow 1 40 160,.sameRow 1 40 264]
private theorem FourOnePin08pass162 : chunk FourOnePin08.db FourOnePin08Pins 162 FourOnePin08t162 = true := by decide +kernel
theorem FourOnePin08Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin08Pins,chosen rs p) : Prefix (actual rs) FourOnePin08.db 180 :=
  appendChunk h hs (FourOnePin08Prefix162 h hs) FourOnePin08pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
