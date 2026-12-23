import FourOnePin24G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin24t180 : Array Tag := #[.sameRow 1 513 544,.sameRow 1 514 544,.sameRow 1 516 544,.sameRow 1 520 544,.sameRow 1 544 576,.sameRow 1 544 640,.sameRow 1 544 768,.sameRow 2 14 19,.sameRow 2 14 24,.sameRow 2 14 34,.sameRow 2 14 130,.sameRow 2 19 20,.sameRow 2 19 24,.sameRow 2 19 129,.sameRow 2 19 130,.sameRow 2 19 144,.sameRow 2 19 272,.sameRow 2 20 24]
private theorem FourOnePin24pass180 : chunk FourOnePin24.db FourOnePin24Pins 180 FourOnePin24t180 = true := by decide +kernel
theorem FourOnePin24Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 198 :=
  appendChunk h hs (FourOnePin24Prefix180 h hs) FourOnePin24pass180
private def FourOnePin24t198 : Array Tag := #[.sameRow 2 20 37,.sameRow 2 20 48,.sameRow 2 20 132,.sameRow 2 20 144,.sameRow 2 20 260,.sameRow 2 20 272,.sameRow 2 24 40,.sameRow 2 24 48,.sameRow 2 24 136,.sameRow 2 24 144,.sameRow 2 24 264,.sameRow 2 24 272,.sameRow 2 34 37,.sameRow 2 34 40,.sameRow 2 34 48,.sameRow 2 34 130,.sameRow 2 34 160,.sameRow 2 34 258]
private theorem FourOnePin24pass198 : chunk FourOnePin24.db FourOnePin24Pins 198 FourOnePin24t198 = true := by decide +kernel
theorem FourOnePin24Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 216 :=
  appendChunk h hs (FourOnePin24Prefix198 h hs) FourOnePin24pass198
private def FourOnePin24t216 : Array Tag := #[.sameRow 2 34 288,.sameRow 2 37 129,.sameRow 2 37 132,.sameRow 2 37 160,.sameRow 2 40 48,.sameRow 2 40 288,.sameRow 2 48 272,.sameRow 2 48 288,.sameRow 2 66 576,.sameRow 2 68 576,.sameRow 2 73 576,.sameRow 2 80 576,.sameRow 2 96 576,.sameRow 2 129 132,.sameRow 2 129 136,.sameRow 2 129 160,.sameRow 2 129 257,.sameRow 2 129 384]
private theorem FourOnePin24pass216 : chunk FourOnePin24.db FourOnePin24Pins 216 FourOnePin24t216 = true := by decide +kernel
theorem FourOnePin24Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 234 :=
  appendChunk h hs (FourOnePin24Prefix216 h hs) FourOnePin24pass216
private def FourOnePin24t234 : Array Tag := #[.sameRow 2 130 132,.sameRow 2 130 136,.sameRow 2 130 160,.sameRow 2 130 258,.sameRow 2 130 384,.sameRow 2 132 136,.sameRow 2 132 144,.sameRow 2 132 260,.sameRow 2 132 384,.sameRow 2 136 264,.sameRow 2 136 384,.sameRow 2 144 272,.sameRow 2 144 384,.sameRow 2 192 576,.sameRow 2 257 258,.sameRow 2 257 260,.sameRow 2 257 264,.sameRow 2 257 272]
private theorem FourOnePin24pass234 : chunk FourOnePin24.db FourOnePin24Pins 234 FourOnePin24t234 = true := by decide +kernel
theorem FourOnePin24Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 252 :=
  appendChunk h hs (FourOnePin24Prefix234 h hs) FourOnePin24pass234
private def FourOnePin24t252 : Array Tag := #[.sameRow 2 257 384,.sameRow 2 258 260,.sameRow 2 258 264,.sameRow 2 258 272,.sameRow 2 258 288,.sameRow 2 258 384,.sameRow 2 260 272,.sameRow 2 260 288,.sameRow 2 260 384,.sameRow 2 264 272,.sameRow 2 264 384,.sameRow 2 272 288,.sameRow 2 272 384,.sameRow 2 288 384,.sameRow 2 320 576,.sameRow 2 513 576,.sameRow 2 514 576,.sameRow 2 516 576]
private theorem FourOnePin24pass252 : chunk FourOnePin24.db FourOnePin24Pins 252 FourOnePin24t252 = true := by decide +kernel
theorem FourOnePin24Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 270 :=
  appendChunk h hs (FourOnePin24Prefix252 h hs) FourOnePin24pass252
private def FourOnePin24t270 : Array Tag := #[.sameRow 2 520 576,.sameRow 2 576 640,.sameRow 2 576 768,.sameRow 3 14 20,.sameRow 3 14 258,.sameRow 3 14 260,.sameRow 3 14 264,.sameRow 3 19 20,.sameRow 3 19 37,.sameRow 3 19 48,.sameRow 3 19 257,.sameRow 3 19 258,.sameRow 3 19 272,.sameRow 3 20 68,.sameRow 3 20 80,.sameRow 3 20 260,.sameRow 3 20 272,.sameRow 3 24 40]
private theorem FourOnePin24pass270 : chunk FourOnePin24.db FourOnePin24Pins 270 FourOnePin24t270 = true := by decide +kernel
theorem FourOnePin24Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 288 :=
  appendChunk h hs (FourOnePin24Prefix270 h hs) FourOnePin24pass270
private def FourOnePin24t288 : Array Tag := #[.sameRow 3 24 48,.sameRow 3 24 264,.sameRow 3 24 272,.sameRow 3 34 48,.sameRow 3 34 66,.sameRow 3 34 96,.sameRow 3 34 258,.sameRow 3 34 288,.sameRow 3 37 48,.sameRow 3 37 73,.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 37 288,.sameRow 3 40 48,.sameRow 3 40 264,.sameRow 3 40 288,.sameRow 3 48 272,.sameRow 3 48 288]
private theorem FourOnePin24pass288 : chunk FourOnePin24.db FourOnePin24Pins 288 FourOnePin24t288 = true := by decide +kernel
theorem FourOnePin24Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 306 :=
  appendChunk h hs (FourOnePin24Prefix288 h hs) FourOnePin24pass288
private def FourOnePin24t306 : Array Tag := #[.sameRow 3 66 96,.sameRow 3 66 258,.sameRow 3 66 320,.sameRow 3 68 80,.sameRow 3 68 260,.sameRow 3 68 320,.sameRow 3 73 257,.sameRow 3 73 264,.sameRow 3 73 320,.sameRow 3 80 320,.sameRow 3 96 288,.sameRow 3 96 320,.sameRow 3 129 640,.sameRow 3 130 640,.sameRow 3 132 640,.sameRow 3 136 640,.sameRow 3 144 640,.sameRow 3 160 640]
private theorem FourOnePin24pass306 : chunk FourOnePin24.db FourOnePin24Pins 306 FourOnePin24t306 = true := by decide +kernel
theorem FourOnePin24Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 324 :=
  appendChunk h hs (FourOnePin24Prefix306 h hs) FourOnePin24pass306
private def FourOnePin24t324 : Array Tag := #[.sameRow 3 192 640,.sameRow 3 257 258,.sameRow 3 257 260,.sameRow 3 257 264,.sameRow 3 257 272,.sameRow 3 257 288,.sameRow 3 257 320,.sameRow 3 258 260,.sameRow 3 258 264,.sameRow 3 258 288,.sameRow 3 258 320,.sameRow 3 260 264,.sameRow 3 260 272,.sameRow 3 260 288,.sameRow 3 260 320,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 320]
private theorem FourOnePin24pass324 : chunk FourOnePin24.db FourOnePin24Pins 324 FourOnePin24t324 = true := by decide +kernel
theorem FourOnePin24Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 342 :=
  appendChunk h hs (FourOnePin24Prefix324 h hs) FourOnePin24pass324
private def FourOnePin24t342 : Array Tag := #[.sameRow 3 272 288,.sameRow 3 272 320,.sameRow 3 288 320,.sameRow 3 384 640,.sameRow 3 513 640,.sameRow 3 514 640,.sameRow 3 516 640,.sameRow 3 520 640,.sameRow 3 640 768,.sameBlock 0 1 66,.sameBlock 0 1 68,.sameBlock 0 1 129,.sameBlock 0 1 130,.sameBlock 0 1 132,.sameBlock 0 1 136,.sameBlock 0 1 192,.sameBlock 0 1 258,.sameBlock 0 1 260]
private theorem FourOnePin24pass342 : chunk FourOnePin24.db FourOnePin24Pins 342 FourOnePin24t342 = true := by decide +kernel
theorem FourOnePin24Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin24Pins,chosen rs p) : Prefix (actual rs) FourOnePin24.db 360 :=
  appendChunk h hs (FourOnePin24Prefix342 h hs) FourOnePin24pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
