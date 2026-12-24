import ThirdJumpGeneralActual
namespace ThirdJump
open ComponentEnvelope CrossSupply CrossCounts Capacity19 Capacity32 UniversalFourList UniversalCross UniversalCap GeneralForest GeneralForest.Tree ActiveSignature ThirdCollisionBase

theorem zero_deficit_incidence {N K : Nat} (hk : 1≤K) (f : LayerMap N) (hc : covers f) (hr : ∀ c,rank (f c)≤K-1) (m : Fin 13→Fin N) (hQ : sn cs (fun c=>K-size (f c) (m c))=0) :
    (∀ c,bs (mainI f m) c=K) ∧ ∀ v w,v≠w→1≤co (mainI f m) v w := by
  classical
  have hsize (c : Fin 13) : size (f c) (m c)≤K := size_bound (f c) K (hr c) hk _
  have hfull (c : Fin 13) : size (f c) (m c)=K := by
    have hh : K-size (f c) (m c)≤sn cs (fun c=>K-size (f c) (m c)) := member_le_sum _ _ (List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩)
    have := hsize c
    omega
  refine ⟨fun c=>by rw [main_bs,hfull],?_⟩
  intro v w hne
  obtain ⟨lab,hv',hw'⟩ := ActiveSignature.pair_sig f hc v w hne
  have h1 := (ActiveSignature.sig_mem f v lab.1 lab.2).mp hv'
  have h2 := (ActiveSignature.sig_mem f w lab.1 lab.2).mp hw'
  have hmain : lab.2=m lab.1 := by
    apply Classical.byContradiction
    intro hn
    have hsize' : 1<size (f lab.1) lab.2 := by simpa [h1.1] using h1.2
    have hother := other_size_cap (f lab.1) (m lab.1) lab.2 hn
    have hcap := hr lab.1
    have hF := hfull lab.1
    omega
  have hp := main_co_positive f m v w lab.1 (h1.1.symm.trans hmain) (h2.1.symm.trans hmain)
  unfold positive at hp
  split at hp <;> omega
#print axioms zero_deficit_incidence
end ThirdJump
