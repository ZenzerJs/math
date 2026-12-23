import F2435Rep14C39
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2304,4608,9216,10240] H) (sub : seed ⊆ H) : False := s14_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep14
