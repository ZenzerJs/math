import FourOnePin00Physical
import FourOnePin01Physical
import FourOnePin02Physical
import FourOnePin03Physical
import FourOnePin04Physical
import FourOnePin05Physical
import FourOnePin06Physical
import FourOnePin07Physical
import FourOnePin08Physical
import FourOnePin09Physical
import FourOnePin10Physical
import FourOnePin11Physical
import FourOnePin12Physical
import FourOnePin13Physical
import FourOnePin14Physical
import FourOnePin15Physical
import FourOnePin16Physical
import FourOnePin17Physical
import FourOnePin18Physical
import FourOnePin19Physical
import FourOnePin20Physical
import FourOnePin21Physical
import FourOnePin22Physical
import FourOnePin23Physical
import FourOnePin24Physical
import FourOnePin25Physical
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
def partnerRosters : List (List Nat) := [[513, 514, 516, 520], [513, 514, 516, 528], [513, 514, 516, 576], [513, 514, 516, 640], [513, 514, 528, 544], [513, 514, 528, 640], [513, 514, 544, 576], [513, 514, 544, 640], [513, 514, 640, 768], [513, 528, 544, 576], [513, 528, 544, 640], [513, 528, 640, 768], [514, 516, 520, 528], [514, 516, 520, 640], [514, 516, 528, 544], [514, 516, 528, 576], [514, 516, 528, 640], [514, 516, 576, 640], [514, 516, 640, 768], [514, 528, 544, 576], [514, 528, 544, 640], [514, 528, 640, 768], [514, 544, 576, 640], [514, 544, 640, 768], [528, 544, 576, 640], [528, 544, 640, 768]]
def chosenList (rs : List (List Nat)) (M : List Nat) : Prop :=
  ∀ i, i < M.length → chosen rs (i,M[i]?.getD 0)

theorem pinned_26 {rs : List (List Nat)} (h : AnchorSpec canon rs)
    {M : List Nat} (hm : M∈partnerRosters) (hp : chosenList rs M) : False := by
  simp only [partnerRosters,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply FourOnePin00Excluded h
    intro p hmem
    simp only [FourOnePin00Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin01Excluded h
    intro p hmem
    simp only [FourOnePin01Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin02Excluded h
    intro p hmem
    simp only [FourOnePin02Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin03Excluded h
    intro p hmem
    simp only [FourOnePin03Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin04Excluded h
    intro p hmem
    simp only [FourOnePin04Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin05Excluded h
    intro p hmem
    simp only [FourOnePin05Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin06Excluded h
    intro p hmem
    simp only [FourOnePin06Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin07Excluded h
    intro p hmem
    simp only [FourOnePin07Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin08Excluded h
    intro p hmem
    simp only [FourOnePin08Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin09Excluded h
    intro p hmem
    simp only [FourOnePin09Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin10Excluded h
    intro p hmem
    simp only [FourOnePin10Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin11Excluded h
    intro p hmem
    simp only [FourOnePin11Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin12Excluded h
    intro p hmem
    simp only [FourOnePin12Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin13Excluded h
    intro p hmem
    simp only [FourOnePin13Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin14Excluded h
    intro p hmem
    simp only [FourOnePin14Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin15Excluded h
    intro p hmem
    simp only [FourOnePin15Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin16Excluded h
    intro p hmem
    simp only [FourOnePin16Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin17Excluded h
    intro p hmem
    simp only [FourOnePin17Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin18Excluded h
    intro p hmem
    simp only [FourOnePin18Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin19Excluded h
    intro p hmem
    simp only [FourOnePin19Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin20Excluded h
    intro p hmem
    simp only [FourOnePin20Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin21Excluded h
    intro p hmem
    simp only [FourOnePin21Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin22Excluded h
    intro p hmem
    simp only [FourOnePin22Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin23Excluded h
    intro p hmem
    simp only [FourOnePin23Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin24Excluded h
    intro p hmem
    simp only [FourOnePin24Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
  · apply FourOnePin25Excluded h
    intro p hmem
    simp only [FourOnePin25Pins,List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl|rfl|rfl
    all_goals exact hp _ (by decide)
#print axioms pinned_26
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause.FourOne
