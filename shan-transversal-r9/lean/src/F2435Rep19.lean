import F2435Rep19C19
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2560,4608,8704,10240] H) (sub : seed ⊆ H) : False := s19_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep19
