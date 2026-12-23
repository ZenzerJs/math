import F2435Rep20C23
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2560,4608,9216,10240] H) (sub : seed ⊆ H) : False := s20_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep20
