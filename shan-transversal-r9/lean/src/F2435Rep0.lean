import F2435Rep0C23
namespace ShanDenseSearch.Fano2435.Rep0
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2304,2560,4608,6144] H) (sub : seed ⊆ H) : False := s0_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep0
