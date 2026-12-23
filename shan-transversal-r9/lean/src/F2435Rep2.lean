import F2435Rep2C23
namespace ShanDenseSearch.Fano2435.Rep2
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2304,2560,4608,8704] H) (sub : seed ⊆ H) : False := s2_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep2
