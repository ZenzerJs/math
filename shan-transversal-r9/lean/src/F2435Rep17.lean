import F2435Rep17C19
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem excluded {H : List Nat} (coh : Coherent 4 H) (hits : Hits [1536,2560,4608,6144,8704] H) (sub : seed ⊆ H) : False := s17_0 coh hits sub
#print axioms excluded
end ShanDenseSearch.Fano2435.Rep17
