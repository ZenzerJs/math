import FourOnePin02G0

set_option maxRecDepth 16000
set_option maxHeartbeats 0
open OML.MaskRUP
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
private def FourOnePin02t180 : Array Tag := #[.sameRow 2 73 80,.sameRow 2 73 129,.sameRow 2 73 192,.sameRow 2 80 96,.sameRow 2 80 192,.sameRow 2 80 320,.sameRow 2 96 192,.sameRow 2 96 320,.sameRow 2 129 130,.sameRow 2 129 192,.sameRow 2 129 257,.sameRow 2 130 136,.sameRow 2 130 144,.sameRow 2 130 160,.sameRow 2 130 258,.sameRow 2 130 384,.sameRow 2 132 516,.sameRow 2 136 144]
private theorem FourOnePin02pass180 : chunk FourOnePin02.db FourOnePin02Pins 180 FourOnePin02t180 = true := by decide +kernel
theorem FourOnePin02Prefix198 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 198 :=
  appendChunk h hs (FourOnePin02Prefix180 h hs) FourOnePin02pass180
private def FourOnePin02t198 : Array Tag := #[.sameRow 2 136 192,.sameRow 2 144 160,.sameRow 2 144 192,.sameRow 2 160 288,.sameRow 2 160 384,.sameRow 2 192 320,.sameRow 2 192 384,.sameRow 2 260 516,.sameRow 2 264 272,.sameRow 2 264 384,.sameRow 2 272 384,.sameRow 2 288 384,.sameRow 2 516 520,.sameRow 2 516 528,.sameRow 2 516 544,.sameRow 2 516 576,.sameRow 2 516 640,.sameRow 2 516 768]
private theorem FourOnePin02pass198 : chunk FourOnePin02.db FourOnePin02Pins 198 FourOnePin02t198 = true := by decide +kernel
theorem FourOnePin02Prefix216 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 216 :=
  appendChunk h hs (FourOnePin02Prefix198 h hs) FourOnePin02pass198
private def FourOnePin02t216 : Array Tag := #[.sameRow 3 14 34,.sameRow 3 14 258,.sameRow 3 19 34,.sameRow 3 19 37,.sameRow 3 19 129,.sameRow 3 19 130,.sameRow 3 19 257,.sameRow 3 19 258,.sameRow 3 20 37,.sameRow 3 20 132,.sameRow 3 20 260,.sameRow 3 24 40,.sameRow 3 24 48,.sameRow 3 24 136,.sameRow 3 24 144,.sameRow 3 24 264,.sameRow 3 34 130,.sameRow 3 34 258]
private theorem FourOnePin02pass216 : chunk FourOnePin02.db FourOnePin02Pins 216 FourOnePin02t216 = true := by decide +kernel
theorem FourOnePin02Prefix234 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 234 :=
  appendChunk h hs (FourOnePin02Prefix216 h hs) FourOnePin02pass216
private def FourOnePin02t234 : Array Tag := #[.sameRow 3 37 129,.sameRow 3 37 132,.sameRow 3 37 257,.sameRow 3 37 260,.sameRow 3 40 48,.sameRow 3 40 136,.sameRow 3 40 264,.sameRow 3 48 144,.sameRow 3 48 272,.sameRow 3 48 288,.sameRow 3 66 576,.sameRow 3 68 576,.sameRow 3 73 576,.sameRow 3 80 576,.sameRow 3 96 576,.sameRow 3 129 257,.sameRow 3 130 258,.sameRow 3 132 160]
private theorem FourOnePin02pass234 : chunk FourOnePin02.db FourOnePin02Pins 234 FourOnePin02t234 = true := by decide +kernel
theorem FourOnePin02Prefix252 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 252 :=
  appendChunk h hs (FourOnePin02Prefix234 h hs) FourOnePin02pass234
private def FourOnePin02t252 : Array Tag := #[.sameRow 3 132 260,.sameRow 3 136 144,.sameRow 3 136 160,.sameRow 3 136 264,.sameRow 3 136 384,.sameRow 3 144 160,.sameRow 3 144 384,.sameRow 3 160 384,.sameRow 3 192 576,.sameRow 3 257 264,.sameRow 3 258 264,.sameRow 3 258 272,.sameRow 3 258 288,.sameRow 3 260 272,.sameRow 3 264 272,.sameRow 3 264 288,.sameRow 3 264 384,.sameRow 3 272 288]
private theorem FourOnePin02pass252 : chunk FourOnePin02.db FourOnePin02Pins 252 FourOnePin02t252 = true := by decide +kernel
theorem FourOnePin02Prefix270 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 270 :=
  appendChunk h hs (FourOnePin02Prefix252 h hs) FourOnePin02pass252
private def FourOnePin02t270 : Array Tag := #[.sameRow 3 272 384,.sameRow 3 288 384,.sameRow 3 320 576,.sameRow 3 520 576,.sameRow 3 528 576,.sameRow 3 544 576,.sameRow 3 576 640,.sameRow 3 576 768,.sameBlock 0 1 20,.sameBlock 0 1 24,.sameBlock 0 1 40,.sameBlock 0 1 48,.sameBlock 0 1 80,.sameBlock 0 1 132,.sameBlock 0 1 144,.sameBlock 0 1 160,.sameBlock 0 1 192,.sameBlock 0 1 260]
private theorem FourOnePin02pass270 : chunk FourOnePin02.db FourOnePin02Pins 270 FourOnePin02t270 = true := by decide +kernel
theorem FourOnePin02Prefix288 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 288 :=
  appendChunk h hs (FourOnePin02Prefix270 h hs) FourOnePin02pass270
private def FourOnePin02t288 : Array Tag := #[.sameBlock 0 1 264,.sameBlock 0 1 272,.sameBlock 0 1 320,.sameBlock 0 1 384,.sameBlock 0 2 34,.sameBlock 0 2 40,.sameBlock 0 2 80,.sameBlock 0 2 96,.sameBlock 0 2 130,.sameBlock 0 2 160,.sameBlock 0 2 192,.sameBlock 0 2 258,.sameBlock 0 2 264,.sameBlock 0 2 272,.sameBlock 0 2 288,.sameBlock 0 2 320,.sameBlock 0 2 384,.twoTriples 0 2 14 19]
private theorem FourOnePin02pass288 : chunk FourOnePin02.db FourOnePin02Pins 288 FourOnePin02t288 = true := by decide +kernel
theorem FourOnePin02Prefix306 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 306 :=
  appendChunk h hs (FourOnePin02Prefix288 h hs) FourOnePin02pass288
private def FourOnePin02t306 : Array Tag := #[.sameBlock 0 3 20,.sameBlock 0 3 24,.sameBlock 0 3 34,.sameBlock 0 3 40,.sameBlock 0 3 130,.sameBlock 0 3 132,.sameBlock 0 3 136,.sameBlock 0 3 144,.sameBlock 0 3 160,.sameBlock 0 3 258,.sameBlock 0 3 260,.sameBlock 0 3 272,.sameBlock 0 3 288,.sameBlock 0 3 384,.twoTriples 0 3 14 19,.sameBlock 1 2 48,.sameBlock 1 2 80,.sameBlock 1 2 96]
private theorem FourOnePin02pass306 : chunk FourOnePin02.db FourOnePin02Pins 306 FourOnePin02t306 = true := by decide +kernel
theorem FourOnePin02Prefix324 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 324 :=
  appendChunk h hs (FourOnePin02Prefix306 h hs) FourOnePin02pass306
private def FourOnePin02t324 : Array Tag := #[.sameBlock 1 2 129,.sameBlock 1 2 136,.sameBlock 1 2 144,.sameBlock 1 2 160,.sameBlock 1 2 192,.sameBlock 1 2 257,.sameBlock 1 2 264,.sameBlock 1 2 272,.sameBlock 1 2 288,.sameBlock 1 2 320,.sameBlock 1 2 384,.sameBlock 1 2 514,.twoTriples 1 2 73 19,.sameBlock 1 3 20,.sameBlock 1 3 24,.sameBlock 1 3 48,.sameBlock 1 3 129,.sameBlock 1 3 132]
private theorem FourOnePin02pass324 : chunk FourOnePin02.db FourOnePin02Pins 324 FourOnePin02t324 = true := by decide +kernel
theorem FourOnePin02Prefix342 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 342 :=
  appendChunk h hs (FourOnePin02Prefix324 h hs) FourOnePin02pass324
private def FourOnePin02t342 : Array Tag := #[.sameBlock 1 3 136,.sameBlock 1 3 144,.sameBlock 1 3 160,.sameBlock 1 3 257,.sameBlock 1 3 260,.sameBlock 1 3 272,.sameBlock 1 3 288,.sameBlock 1 3 384,.sameBlock 1 3 514,.twoTriples 1 3 37 14,.twoTriples 1 3 37 19,.twoTriples 1 3 73 37,.sameBlock 2 3 19,.sameBlock 2 3 24,.sameBlock 2 3 34,.sameBlock 2 3 40,.sameBlock 2 3 48,.sameBlock 2 3 129]
private theorem FourOnePin02pass342 : chunk FourOnePin02.db FourOnePin02Pins 342 FourOnePin02t342 = true := by decide +kernel
theorem FourOnePin02Prefix360 {rs : List (List Nat)} (h : AnchorSpec canon rs) (hs : ∀ p∈FourOnePin02Pins,chosen rs p) : Prefix (actual rs) FourOnePin02.db 360 :=
  appendChunk h hs (FourOnePin02Prefix342 h hs) FourOnePin02pass342
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
