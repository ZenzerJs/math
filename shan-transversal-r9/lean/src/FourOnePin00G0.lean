import FourOnePin00Base

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin00t0 : Array Tag := #[.covering 4 [0, 1],.covering 4 [0, 2],.covering 4 [0, 3],.covering 4 [1, 2],.covering 4 [1, 3],.covering 4 [2, 3],.covering 5 [0, 1],.covering 5 [0, 3],.covering 5 [1, 2],.covering 5 [1, 3],.covering 5 [2, 3],.covering 6 [0, 1],.covering 6 [0, 2],.covering 6 [0, 3],.covering 6 [1, 2],.covering 6 [1, 3],.covering 6 [2, 3],.covering 7 [0]]
private theorem FourOnePin00pass0 : chunk FourOnePin00.db FourOnePin00Pins 0 FourOnePin00t0 = true := by decide +kernel
theorem FourOnePin00Prefix18 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 18 :=
  appendChunk h hs (fun _ h0 => (Nat.not_lt_zero _ h0).elim) FourOnePin00pass0
private def FourOnePin00t18 : Array Tag := #[.covering 7 [1],.covering 7 [2],.covering 7 [3],.covering 8 [0],.covering 8 [1],.covering 8 [2],.covering 8 [3],.sameRow 0 19 513,.sameRow 0 20 132,.sameRow 0 20 260,.sameRow 0 24 40,.sameRow 0 24 264,.sameRow 0 34 66,.sameRow 0 34 130,.sameRow 0 34 258,.sameRow 0 37 513,.sameRow 0 40 136,.sameRow 0 40 264]
private theorem FourOnePin00pass18 : chunk FourOnePin00.db FourOnePin00Pins 18 FourOnePin00t18 = true := by decide +kernel
theorem FourOnePin00Prefix36 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 36 :=
  appendChunk h hs (FourOnePin00Prefix18 h hs) FourOnePin00pass18
private def FourOnePin00t36 : Array Tag := #[.sameRow 0 48 96,.sameRow 0 48 144,.sameRow 0 48 160,.sameRow 0 48 272,.sameRow 0 66 96,.sameRow 0 66 130,.sameRow 0 66 258,.sameRow 0 68 132,.sameRow 0 68 260,.sameRow 0 73 513,.sameRow 0 80 96,.sameRow 0 80 144,.sameRow 0 80 192,.sameRow 0 80 320,.sameRow 0 96 192,.sameRow 0 96 288,.sameRow 0 96 320,.sameRow 0 129 513]
private theorem FourOnePin00pass36 : chunk FourOnePin00.db FourOnePin00Pins 36 FourOnePin00t36 = true := by decide +kernel
theorem FourOnePin00Prefix54 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 54 :=
  appendChunk h hs (FourOnePin00Prefix36 h hs) FourOnePin00pass36
private def FourOnePin00t54 : Array Tag := #[.sameRow 0 130 258,.sameRow 0 132 192,.sameRow 0 132 260,.sameRow 0 136 264,.sameRow 0 144 160,.sameRow 0 144 192,.sameRow 0 144 272,.sameRow 0 144 384,.sameRow 0 160 288,.sameRow 0 160 384,.sameRow 0 192 384,.sameRow 0 257 513,.sameRow 0 258 384,.sameRow 0 260 272,.sameRow 0 260 288,.sameRow 0 260 320,.sameRow 0 260 384,.sameRow 0 272 288]
private theorem FourOnePin00pass54 : chunk FourOnePin00.db FourOnePin00Pins 54 FourOnePin00t54 = true := by decide +kernel
theorem FourOnePin00Prefix72 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 72 :=
  appendChunk h hs (FourOnePin00Prefix54 h hs) FourOnePin00pass54
private def FourOnePin00t72 : Array Tag := #[.sameRow 0 272 320,.sameRow 0 272 384,.sameRow 0 288 320,.sameRow 0 320 384,.sameRow 0 513 528,.sameRow 0 513 544,.sameRow 0 513 576,.sameRow 0 513 640,.sameRow 0 513 768,.sameRow 1 19 514,.sameRow 1 20 37,.sameRow 1 20 260,.sameRow 1 24 40,.sameRow 1 24 264,.sameRow 1 34 514,.sameRow 1 37 68,.sameRow 1 37 73,.sameRow 1 37 129]
private theorem FourOnePin00pass72 : chunk FourOnePin00.db FourOnePin00Pins 72 FourOnePin00t72 = true := by decide +kernel
theorem FourOnePin00Prefix90 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 90 :=
  appendChunk h hs (FourOnePin00Prefix72 h hs) FourOnePin00pass72
private def FourOnePin00t90 : Array Tag := #[.sameRow 1 37 257,.sameRow 1 37 260,.sameRow 1 40 73,.sameRow 1 40 136,.sameRow 1 66 514,.sameRow 1 68 96,.sameRow 1 68 132,.sameRow 1 68 192,.sameRow 1 68 260,.sameRow 1 73 129,.sameRow 1 80 96,.sameRow 1 96 160,.sameRow 1 96 192,.sameRow 1 96 288,.sameRow 1 96 320,.sameRow 1 129 144,.sameRow 1 129 192,.sameRow 1 129 257]
private theorem FourOnePin00pass90 : chunk FourOnePin00.db FourOnePin00Pins 90 FourOnePin00t90 = true := by decide +kernel
theorem FourOnePin00Prefix108 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 108 :=
  appendChunk h hs (FourOnePin00Prefix90 h hs) FourOnePin00pass90
private def FourOnePin00t108 : Array Tag := #[.sameRow 1 129 384,.sameRow 1 130 514,.sameRow 1 132 260,.sameRow 1 136 264,.sameRow 1 160 192,.sameRow 1 258 514,.sameRow 1 272 320,.sameRow 1 288 320,.sameRow 1 320 384,.sameRow 1 514 528,.sameRow 1 514 544,.sameRow 1 514 576,.sameRow 1 514 640,.sameRow 1 514 768,.sameRow 2 19 34,.sameRow 2 19 66,.sameRow 2 19 73,.sameRow 2 19 129]
private theorem FourOnePin00pass108 : chunk FourOnePin00.db FourOnePin00Pins 108 FourOnePin00t108 = true := by decide +kernel
theorem FourOnePin00Prefix126 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 126 :=
  appendChunk h hs (FourOnePin00Prefix108 h hs) FourOnePin00pass108
private def FourOnePin00t126 : Array Tag := #[.sameRow 2 19 130,.sameRow 2 19 257,.sameRow 2 19 258,.sameRow 2 20 516,.sameRow 2 24 40,.sameRow 2 24 73,.sameRow 2 24 80,.sameRow 2 24 136,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 66,.sameRow 2 34 130,.sameRow 2 34 258,.sameRow 2 37 516,.sameRow 2 40 136,.sameRow 2 40 264,.sameRow 2 48 80,.sameRow 2 48 96]
private theorem FourOnePin00pass126 : chunk FourOnePin00.db FourOnePin00Pins 126 FourOnePin00t126 = true := by decide +kernel
theorem FourOnePin00Prefix144 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 144 :=
  appendChunk h hs (FourOnePin00Prefix126 h hs) FourOnePin00pass126
private def FourOnePin00t144 : Array Tag := #[.sameRow 2 48 160,.sameRow 2 66 130,.sameRow 2 66 258,.sameRow 2 68 516,.sameRow 2 73 129,.sameRow 2 73 136,.sameRow 2 80 96,.sameRow 2 80 144,.sameRow 2 80 192,.sameRow 2 80 272,.sameRow 2 80 320,.sameRow 2 96 160,.sameRow 2 96 288,.sameRow 2 96 320,.sameRow 2 129 257,.sameRow 2 130 258,.sameRow 2 132 516,.sameRow 2 136 144]
private theorem FourOnePin00pass144 : chunk FourOnePin00.db FourOnePin00Pins 144 FourOnePin00t144 = true := by decide +kernel
theorem FourOnePin00Prefix162 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 162 :=
  appendChunk h hs (FourOnePin00Prefix144 h hs) FourOnePin00pass144
private def FourOnePin00t162 : Array Tag := #[.sameRow 2 136 264,.sameRow 2 144 192,.sameRow 2 144 272,.sameRow 2 144 384,.sameRow 2 192 320,.sameRow 2 192 384,.sameRow 2 260 516,.sameRow 2 272 320,.sameRow 2 272 384,.sameRow 2 320 384,.sameRow 2 516 528,.sameRow 2 516 544,.sameRow 2 516 576,.sameRow 2 516 640,.sameRow 2 516 768,.sameRow 3 19 34,.sameRow 3 19 37,.sameRow 3 19 129]
private theorem FourOnePin00pass162 : chunk FourOnePin00.db FourOnePin00Pins 162 FourOnePin00t162 = true := by decide +kernel
theorem FourOnePin00Prefix180 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin00Pins,chosen rs p) : Prefix (actual rs) FourOnePin00.db 180 :=
  appendChunk h hs (FourOnePin00Prefix162 h hs) FourOnePin00pass162
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
