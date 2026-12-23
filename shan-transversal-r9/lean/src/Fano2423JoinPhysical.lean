import Fano2423Join
import Fano2423OrderedPrefix
import Fano2423MRVAll

namespace ShanDenseSearch.Fano2423Orbit
theorem fano2423_excluded_of_orbitCover (cover : OrbitCover)
    {H E : List Mask} (h : ShanDenseSemantics.FanoSemanticRow 24 2 3 H E) : False := by
  obtain ⟨p,q,r,F,hroot,hprefix,_,hsub⟩ := fano2423_ordered_prefix h
  rw [← orbitRoots_complete] at hroot
  exact excluded_from_certificates reps_certified cover h hroot hprefix (fun t ht => hsub (List.mem_append_left _ ht))
#print axioms fano2423_excluded_of_orbitCover
end ShanDenseSearch.Fano2423Orbit
