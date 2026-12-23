import F2435Rep6C22
namespace ShanDenseSearch.Fano2435.Rep6
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2304,2560,8448,9216] H) (sub : seed ⊆ H) : False := s6_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep6
