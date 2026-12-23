import F2435Rep12C36
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2304,4608,8704,9216] H) (sub : seed ⊆ H) : False := s12_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep12
