import B51Four456ActualAnchor
import FourFiveNumericRows
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix

theorem five_overlap_bit_count (n a b : Nat) :
    overlap n a b=(List.range n).countP (fun i=>a.testBit i && b.testBit i) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [overlap,List.range_succ_eq_map,List.countP_cons,List.countP_map,ih,Nat.testBit_zero,Nat.testBit_zero]
    have eq : ((fun i=>a.testBit i && b.testBit i) ∘ Nat.succ) =
        (fun i=>(a/2).testBit i && (b/2).testBit i) := by
      funext i
      simp only [Function.comp_apply,Nat.testBit_succ]
    rw [eq]
    by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> simp [ha,hb,Nat.add_comm]

theorem five_rowSpec {rows : List (List Nat)} (h : AnchorSpec FourFiveNum.canon rows)
    {R : List Nat} (hR : R∈rows) : FourFiveNum.RowSpec R := by
  refine ⟨h.blocksUnique R hR,?_,?_,?_⟩
  · intro b hb
    obtain ⟨hB,hh⟩ := h.admissible R hR b hb
    refine ⟨hB,?_⟩
    rcases hh with ⟨h2,ht⟩|⟨ht,_⟩
    · left
      refine ⟨?_,?_⟩
      · rw [five_overlap_bit_count] at h2
        simpa [FourFiveNum.bitsCovered,FourFiveNum.low] using h2
      · intro t ht'
        simpa only [FourFiveNum.overlap,FourFiveNum.low,← five_overlap_bit_count] using ht t ht'
    · exact Or.inr ht
  · intro a ha b hb hn i hi hit
    have hc := h.matching R hR a ha b hb hn
    rw [five_overlap_bit_count] at hc
    have hz := List.countP_eq_zero.mp hc i (List.mem_range.mpr hi)
    simpa [hit] using hz
  · intro i hi hz
    exact List.any_eq_true.mp (h.noOutsideSingles i hi hz R hR)

theorem five_row_roster {rows : List (List Nat)} (h : AnchorSpec FourFiveNum.canon rows)
    {R : List Nat} (hR : R∈rows) : ∃ S∈FourFiveNum.roster,S.Perm R :=
  FourFiveNum.roster_complete (five_rowSpec h hR)
#print axioms five_row_roster
end ShanRankNineArithmetic.B51Geometry.FourSix
