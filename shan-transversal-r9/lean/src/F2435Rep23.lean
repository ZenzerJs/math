import F2435Rep23C10
namespace ShanDenseSearch.Fano2435.Rep23
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2560,8704,9216,10240] H) (sub : seed ⊆ H) : False := s23_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep23
