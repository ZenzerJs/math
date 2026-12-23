import Fano2423AllAPairs

namespace ShanDenseSemantics
open ShanDenseSearch
def fano2423FPool : List Mask := [1537,1538,1540,1544,1552,1568,1600,2305,2306,2308,2312,2320,2336,2368,2561,2562,2564,2568,2576,2592,2624,4609,4610,4612,4616,4624,4640,4672,6145,6146,6148,6152,6160,6176,6208,8449,8450,8452,8456,8464,8480,8512,8705,8706,8708,8712,8720,8736,8768,9217,9218,9220,9224,9232,9248,9280,10241,10242,10244,10248,10256,10272,10304]
def fano2423FPrefix (E : List Mask) : List Mask := fano2423FPool.filter E.contains
def fano2423ADomains := fano2423APairs.map (fun p => FLabels.map (fun v => p ||| (1 <<< v)))
private def seed0 := aSeed 2 ++ fanoSeed
private def slots0 := slotFamily seed0 ALabels FLabels
private theorem pool_order : fano2423FPool.Pairwise (· < ·) := by decide +kernel
private theorem pool_nodup : fano2423FPool.Nodup := by decide +kernel
private theorem pool_tag : slots0.all (fun s => s.2.all (fun t =>
    (fano2423FPool.contains t) == hasTwoOn FLabels t)) = true := by decide +kernel

theorem fano2423_prefix_source {H E : List Mask} (h : FanoSemanticRow 24 2 3 H E) :
    let F := fano2423FPrefix E
    F.length = 3 ∧ F.Pairwise (· < ·) ∧ F.Sublist fano2423FPool ∧
    (F ++ (aSeed 2 ++ fanoSeed)).Nodup ∧ (F ++ (aSeed 2 ++ fanoSeed)) ⊆ H ∧
    Coherent 4 H ∧ (∀ (d : Nat) opts, fano2423ADomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) := by
  dsimp only
  have hbase : (seed0 ++ E).Nodup := h.perm.symm.nodup h.nodup
  obtain ⟨hsN,heN,hsE⟩ := List.nodup_append.mp hbase
  have he : E ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_right _ ht)
  have hs : seed0 ⊆ H := fun t ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)
  have sep : ∀ t ∈ E, t ∉ seed0 := fun t htE htS => hsE _ htS _ htE rfl
  have hm (t : Mask) (ht : t ∈ E) : fano2423FPool.contains t = hasTwoOn FLabels t := by
    have htH := he ht
    obtain ⟨s,hS,hts⟩ := mixed_slot_coverage AFLabels_cover hs h.linear htH (h.triples t htH) (sep t ht)
        (h.pureA t htH) (h.pureF t htH)
    have yes := List.all_eq_true.mp (List.all_eq_true.mp pool_tag s hS) t hts
    simpa using yes
  have hp : (fano2423FPrefix E).Perm (E.filter (hasTwoOn FLabels)) := by
    apply (List.perm_ext_iff_of_nodup (pool_nodup.filter _) (heN.filter _)).mpr
    intro t
    simp only [List.mem_filter,List.contains_iff_mem]
    constructor
    · rintro ⟨ht,he'⟩
      exact ⟨he',(hm t he').symm.trans (List.contains_iff_mem.mpr ht)⟩
    · rintro ⟨he',ht⟩
      exact ⟨List.contains_iff_mem.mp ((hm t he').trans ht),he'⟩
  have hfsub : fano2423FPrefix E ⊆ E := fun t ht => (List.mem_filter.mp (hp.mem_iff.mp ht)).1
  have hlen : (fano2423FPrefix E).length = 3 := by
    rw [hp.length_eq, ← List.countP_eq_length_filter]
    simpa using h.countF
  refine ⟨hlen,pool_order.sublist (List.filter_sublist),List.filter_sublist,?_,?_,
    coherent_of_semantics h.triples h.linear h.noFour h.residue,?_⟩
  · exact List.nodup_append.mpr ⟨pool_nodup.filter _,hsN,fun t ht s hs' eq => sep t (hfsub ht) (eq ▸ hs')⟩
  · intro t ht
    rcases List.mem_append.mp ht with a|b
    · exact he (hfsub a)
    · exact hs b
  · intro d opts hd
    have hmem := List.mem_of_getElem? hd
    obtain ⟨p,pIn,rfl⟩ := List.mem_map.mp hmem
    obtain ⟨v,hv,hE⟩ := fano2423_all_A_pairs_hit h pIn
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,he hE⟩

#print axioms fano2423_prefix_source
end ShanDenseSemantics
