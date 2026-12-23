import Four4444CommonX3
import Four4444CommonX5
import Four4444CommonX6
import Four4444CommonX9
import Four4444CommonX10
import Four4444CommonX12
import Four4444CommonX17
import Four4444CommonX18
import Four4444CommonX20
import Four4444CommonX24
import Four4444CommonX33
import Four4444CommonX34
import Four4444CommonX36
import Four4444CommonX40
import Four4444CommonX48
import Four4444CommonX65
import Four4444CommonX66
import Four4444CommonX68
import Four4444CommonX72
import Four4444CommonX80
import Four4444CommonX96
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
namespace OML.Four4444.Common
theorem filtered : (codes.filter (fun c=>decide (0≤c) && cap model ([] ++ [c]))) = codes := by decide +kernel
theorem all_rows : generate model codes 4 0 []=raw := by
  rw [generate]
  simp only [List.reverse_nil]
  rw [filtered]
  change generate model codes 3 3 [3] ++ (generate model codes 3 5 [5] ++ (generate model codes 3 6 [6] ++ (generate model codes 3 9 [9] ++ (generate model codes 3 10 [10] ++ (generate model codes 3 12 [12] ++ (generate model codes 3 17 [17] ++ (generate model codes 3 18 [18] ++ (generate model codes 3 20 [20] ++ (generate model codes 3 24 [24] ++ (generate model codes 3 33 [33] ++ (generate model codes 3 34 [34] ++ (generate model codes 3 36 [36] ++ (generate model codes 3 40 [40] ++ (generate model codes 3 48 [48] ++ (generate model codes 3 65 [65] ++ (generate model codes 3 66 [66] ++ (generate model codes 3 68 [68] ++ (generate model codes 3 72 [72] ++ (generate model codes 3 80 [80] ++ (generate model codes 3 96 [96] ++ ([]))))))))))))))))))))) = raw
  simp only [gen3,gen5,gen6,gen9,gen10,gen12,gen17,gen18,gen20,gen24,gen33,gen34,gen36,gen40,gen48,gen65,gen66,gen68,gen72,gen80,gen96,raw,List.append_nil,List.append_assoc]
theorem normalized {W : List Nat} (h4 : W.length=4) (hp : W⊆countCodes 7 2) (hc : cap model W=true) :
    sort W∈raw ∧ ∃ p, renames 7 model p=true ∧ images p (sort W)∈reps := by
  rw [←codes_eq] at hp
  have h := canonical_roster h4 hp hc
  rw [all_rows] at h
  refine ⟨h,?_⟩
  simp only [raw,List.mem_append,or_assoc] at h
  rcases h with h3|h5|h6|h9|h10|h12|h17|h18|h20|h24|h33|h34|h36|h40|h48|h65|h66|h68|h72|h80|h96
  · exact cover3 _ h3
  · exact cover5 _ h5
  · exact cover6 _ h6
  · exact cover9 _ h9
  · exact cover10 _ h10
  · exact cover12 _ h12
  · exact cover17 _ h17
  · exact cover18 _ h18
  · exact cover20 _ h20
  · exact cover24 _ h24
  · exact cover33 _ h33
  · exact cover34 _ h34
  · exact cover36 _ h36
  · exact cover40 _ h40
  · exact cover48 _ h48
  · exact cover65 _ h65
  · exact cover66 _ h66
  · exact cover68 _ h68
  · exact cover72 _ h72
  · exact cover80 _ h80
  · exact cover96 _ h96
#print axioms normalized
end OML.Four4444.Common
