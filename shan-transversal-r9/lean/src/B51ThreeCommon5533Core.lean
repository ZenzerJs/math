import B51ThreeLoose5533Physical
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace B51ThreeCommon
open B51Zero B51ThreeLoose ShanRankNineArithmetic.B51Geometry

def commonShortCover (C : List Nat) := !(C.any (hit 0)) && [7,8,9].all (fun i=>C.any (hit i))
def commonAllowedEdges := pairs.filter commonAllowed

def commonShort : List (List Nat) := (commonAllowedEdges.flatMap fun p =>
  (commonAllowedEdges.filter (fun q=>decide (p≤q) && sep p q)).flatMap fun q =>
  ((commonAllowedEdges.filter (fun r=>decide (q≤r) && sep p r && sep q r)).map (fun r=>[p,q,r]))).filter commonShortCover

theorem common_short_catalog_complete {E : List Nat}
    (hL : E.length=3) (hPairs : E⊆pairs) (hAllowed : E.all commonAllowed=true)
    (hSep : E.Pairwise (fun d e=>sep d e=true)) (hCover : commonShortCover E=true) :
    ∃ C∈commonShort, C.Perm E := by
  let C := E.mergeSort (fun p q=>decide (p≤q))
  have hp : C.Perm E := List.mergeSort_perm _ _
  have hSort : C.Pairwise (fun p q=>decide (p≤q)) :=
    List.pairwise_mergeSort (le:=fun p q : Nat=>decide (p≤q))
      (fun _ _ _ h h'=>decide_eq_true (Nat.le_trans (decide_eq_true_eq.mp h) (decide_eq_true_eq.mp h')))
      (fun p q=>Bool.or_eq_true_iff.mpr ((Nat.le_total p q).imp decide_eq_true decide_eq_true)) E
  have hS : C.Pairwise (fun p q=>sep p q=true) := hp.symm.pairwise hSep (fun h=>by simpa [sep,Nat.and_comm] using h)
  have hOut : commonShortCover C=true := by
    have hcov := Bool.and_eq_true_iff.mp hCover
    have h0 : C.any (hit 0)=false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨p,hm,hit⟩ := List.any_eq_true.mp hh
      have hout := List.any_eq_true.mpr ⟨p,hp.subset hm,hit⟩
      have h := hcov.1
      rw [hout] at h
      contradiction
    refine Bool.and_eq_true_iff.mpr ⟨by simp [h0],List.all_eq_true.mpr (fun i hi=>?_)⟩
    obtain ⟨p,hep,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov.2 i hi)
    exact List.any_eq_true.mpr ⟨p,hp.symm.subset hep,hh⟩
  have hE (e : Nat) (he : e∈C) : e∈commonAllowedEdges :=
    List.mem_filter.mpr ⟨hPairs (hp.subset he),List.all_eq_true.mp hAllowed e (hp.subset he)⟩
  obtain ⟨p,q,r,heq⟩ := list_of_length_three C (hp.length_eq.trans hL)
  refine ⟨C,List.mem_filter.mpr ⟨?_,hOut⟩,hp⟩
  have hpm := hE p (by simp [heq])
  have hqm := hE q (by simp [heq])
  have hrm := hE r (by simp [heq])
  rw [heq] at hSort hS ⊢
  have hpq := (List.pairwise_cons.mp hSort).1 q (by simp)
  have hqr := (List.pairwise_cons.mp (List.pairwise_cons.mp hSort).2).1 r (by simp)
  have hsPQ := (List.pairwise_cons.mp hS).1 q (by simp)
  have hsPR := (List.pairwise_cons.mp hS).1 r (by simp)
  have hsQR := (List.pairwise_cons.mp (List.pairwise_cons.mp hS).2).1 r (by simp)
  exact List.mem_flatMap.mpr ⟨p,hpm,List.mem_flatMap.mpr
    ⟨q,List.mem_filter.mpr ⟨hqm,Bool.and_eq_true_iff.mpr ⟨hpq,hsPQ⟩⟩,
     List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hrm,Bool.and_eq_true_iff.mpr
       ⟨Bool.and_eq_true_iff.mpr ⟨hqr,hsPR⟩,hsQR⟩⟩,rfl⟩⟩⟩

def common5533Reps : List (List Nat) := [[10,132,768],[10,160,768],[130,260,520],[130,264,544]]
abbrev CommonShortOrbitRow := List Nat × List Nat × List Nat
def commonShortOrbitOK (r : CommonShortOrbitRow) : Bool :=
  permOK r.2.2 && decide ((commonTriples.map (commonMoveTripleMask r.2.2)).Perm commonTriples) &&
  common5533Reps.contains r.2.1 && sameSet (r.1.map (remask r.2.2)) r.2.1
def commonShortIso_0 : List CommonShortOrbitRow := [([10,132,768],[10,132,768],[0,1,2,3,4,5,6,7,8,9]),([10,144,768],[10,132,768],[0,3,4,1,2,5,6,7,8,9]),([10,160,768],[10,160,768],[0,1,2,3,4,5,6,7,8,9]),([10,192,768],[10,160,768],[0,1,2,3,4,6,5,7,8,9]),([10,260,640],[10,132,768],[0,1,2,3,4,5,6,8,7,9]),([10,272,640],[10,132,768],[0,3,4,1,2,5,6,8,7,9]),([10,288,640],[10,160,768],[0,1,2,3,4,5,6,8,7,9]),([10,320,640],[10,160,768],[0,1,2,3,4,6,5,8,7,9]),([10,384,516],[10,132,768],[0,1,2,3,4,5,6,8,9,7]),([10,384,528],[10,132,768],[0,3,4,1,2,5,6,8,9,7]),([10,384,544],[10,160,768],[0,1,2,3,4,5,6,8,9,7]),([10,384,576],[10,160,768],[0,1,2,3,4,6,5,8,9,7])]
theorem commonShortIso_0_pass : commonShortIso_0.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_12 : List CommonShortOrbitRow := [([12,130,768],[10,132,768],[0,2,1,3,4,5,6,7,8,9]),([12,144,768],[10,132,768],[0,4,3,1,2,5,6,7,8,9]),([12,160,768],[10,160,768],[0,2,1,3,4,5,6,7,8,9]),([12,192,768],[10,160,768],[0,2,1,3,4,6,5,7,8,9]),([12,258,640],[10,132,768],[0,2,1,3,4,5,6,8,7,9]),([12,272,640],[10,132,768],[0,4,3,1,2,5,6,8,7,9]),([12,288,640],[10,160,768],[0,2,1,3,4,5,6,8,7,9]),([12,320,640],[10,160,768],[0,2,1,3,4,6,5,8,7,9]),([12,384,514],[10,132,768],[0,2,1,3,4,5,6,8,9,7]),([12,384,528],[10,132,768],[0,4,3,1,2,5,6,8,9,7]),([12,384,544],[10,160,768],[0,2,1,3,4,5,6,8,9,7]),([12,384,576],[10,160,768],[0,2,1,3,4,6,5,8,9,7])]
theorem commonShortIso_12_pass : commonShortIso_12.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_24 : List CommonShortOrbitRow := [([18,132,768],[10,132,768],[0,1,2,4,3,5,6,7,8,9]),([18,136,768],[10,132,768],[0,3,4,2,1,5,6,7,8,9]),([18,160,768],[10,160,768],[0,1,2,4,3,5,6,7,8,9]),([18,192,768],[10,160,768],[0,1,2,4,3,6,5,7,8,9]),([18,260,640],[10,132,768],[0,1,2,4,3,5,6,8,7,9]),([18,264,640],[10,132,768],[0,3,4,2,1,5,6,8,7,9]),([18,288,640],[10,160,768],[0,1,2,4,3,5,6,8,7,9]),([18,320,640],[10,160,768],[0,1,2,4,3,6,5,8,7,9]),([18,384,516],[10,132,768],[0,1,2,4,3,5,6,8,9,7]),([18,384,520],[10,132,768],[0,3,4,2,1,5,6,8,9,7]),([18,384,544],[10,160,768],[0,1,2,4,3,5,6,8,9,7]),([18,384,576],[10,160,768],[0,1,2,4,3,6,5,8,9,7])]
theorem commonShortIso_24_pass : commonShortIso_24.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_36 : List CommonShortOrbitRow := [([20,130,768],[10,132,768],[0,2,1,4,3,5,6,7,8,9]),([20,136,768],[10,132,768],[0,4,3,2,1,5,6,7,8,9]),([20,160,768],[10,160,768],[0,2,1,4,3,5,6,7,8,9]),([20,192,768],[10,160,768],[0,2,1,4,3,6,5,7,8,9]),([20,258,640],[10,132,768],[0,2,1,4,3,5,6,8,7,9]),([20,264,640],[10,132,768],[0,4,3,2,1,5,6,8,7,9]),([20,288,640],[10,160,768],[0,2,1,4,3,5,6,8,7,9]),([20,320,640],[10,160,768],[0,2,1,4,3,6,5,8,7,9]),([20,384,514],[10,132,768],[0,2,1,4,3,5,6,8,9,7]),([20,384,520],[10,132,768],[0,4,3,2,1,5,6,8,9,7]),([20,384,544],[10,160,768],[0,2,1,4,3,5,6,8,9,7]),([20,384,576],[10,160,768],[0,2,1,4,3,6,5,8,9,7])]
theorem commonShortIso_36_pass : commonShortIso_36.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_48 : List CommonShortOrbitRow := [([34,132,768],[10,132,768],[0,1,2,5,6,3,4,7,8,9]),([34,136,768],[10,160,768],[0,1,2,5,6,3,4,7,8,9]),([34,144,768],[10,160,768],[0,1,2,6,5,3,4,7,8,9]),([34,192,768],[10,132,768],[0,3,4,5,6,1,2,7,8,9]),([34,260,640],[10,132,768],[0,1,2,5,6,3,4,8,7,9]),([34,264,640],[10,160,768],[0,1,2,5,6,3,4,8,7,9]),([34,272,640],[10,160,768],[0,1,2,6,5,3,4,8,7,9]),([34,320,640],[10,132,768],[0,3,4,5,6,1,2,8,7,9]),([34,384,516],[10,132,768],[0,1,2,5,6,3,4,8,9,7]),([34,384,520],[10,160,768],[0,1,2,5,6,3,4,8,9,7]),([34,384,528],[10,160,768],[0,1,2,6,5,3,4,8,9,7]),([34,384,576],[10,132,768],[0,3,4,5,6,1,2,8,9,7])]
theorem commonShortIso_48_pass : commonShortIso_48.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_60 : List CommonShortOrbitRow := [([36,130,768],[10,132,768],[0,2,1,5,6,3,4,7,8,9]),([36,136,768],[10,160,768],[0,2,1,5,6,3,4,7,8,9]),([36,144,768],[10,160,768],[0,2,1,6,5,3,4,7,8,9]),([36,192,768],[10,132,768],[0,4,3,5,6,1,2,7,8,9]),([36,258,640],[10,132,768],[0,2,1,5,6,3,4,8,7,9]),([36,264,640],[10,160,768],[0,2,1,5,6,3,4,8,7,9]),([36,272,640],[10,160,768],[0,2,1,6,5,3,4,8,7,9]),([36,320,640],[10,132,768],[0,4,3,5,6,1,2,8,7,9]),([36,384,514],[10,132,768],[0,2,1,5,6,3,4,8,9,7]),([36,384,520],[10,160,768],[0,2,1,5,6,3,4,8,9,7]),([36,384,528],[10,160,768],[0,2,1,6,5,3,4,8,9,7]),([36,384,576],[10,132,768],[0,4,3,5,6,1,2,8,9,7])]
theorem commonShortIso_60_pass : commonShortIso_60.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_72 : List CommonShortOrbitRow := [([40,130,768],[10,160,768],[0,5,6,1,2,3,4,7,8,9]),([40,132,768],[10,160,768],[0,6,5,1,2,3,4,7,8,9]),([40,144,768],[10,132,768],[0,5,6,1,2,3,4,7,8,9]),([40,192,768],[10,132,768],[0,5,6,3,4,1,2,7,8,9]),([40,258,640],[10,160,768],[0,5,6,1,2,3,4,8,7,9]),([40,260,640],[10,160,768],[0,6,5,1,2,3,4,8,7,9]),([40,272,640],[10,132,768],[0,5,6,1,2,3,4,8,7,9]),([40,320,640],[10,132,768],[0,5,6,3,4,1,2,8,7,9]),([40,384,514],[10,160,768],[0,5,6,1,2,3,4,8,9,7]),([40,384,516],[10,160,768],[0,6,5,1,2,3,4,8,9,7]),([40,384,528],[10,132,768],[0,5,6,1,2,3,4,8,9,7]),([40,384,576],[10,132,768],[0,5,6,3,4,1,2,8,9,7])]
theorem commonShortIso_72_pass : commonShortIso_72.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_84 : List CommonShortOrbitRow := [([48,130,768],[10,160,768],[0,5,6,2,1,3,4,7,8,9]),([48,132,768],[10,160,768],[0,6,5,2,1,3,4,7,8,9]),([48,136,768],[10,132,768],[0,5,6,2,1,3,4,7,8,9]),([48,192,768],[10,132,768],[0,5,6,4,3,1,2,7,8,9]),([48,258,640],[10,160,768],[0,5,6,2,1,3,4,8,7,9]),([48,260,640],[10,160,768],[0,6,5,2,1,3,4,8,7,9]),([48,264,640],[10,132,768],[0,5,6,2,1,3,4,8,7,9]),([48,320,640],[10,132,768],[0,5,6,4,3,1,2,8,7,9]),([48,384,514],[10,160,768],[0,5,6,2,1,3,4,8,9,7]),([48,384,516],[10,160,768],[0,6,5,2,1,3,4,8,9,7]),([48,384,520],[10,132,768],[0,5,6,2,1,3,4,8,9,7]),([48,384,576],[10,132,768],[0,5,6,4,3,1,2,8,9,7])]
theorem commonShortIso_84_pass : commonShortIso_84.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_96 : List CommonShortOrbitRow := [([66,132,768],[10,132,768],[0,1,2,5,6,4,3,7,8,9]),([66,136,768],[10,160,768],[0,1,2,5,6,4,3,7,8,9]),([66,144,768],[10,160,768],[0,1,2,6,5,4,3,7,8,9]),([66,160,768],[10,132,768],[0,3,4,5,6,2,1,7,8,9]),([66,260,640],[10,132,768],[0,1,2,5,6,4,3,8,7,9]),([66,264,640],[10,160,768],[0,1,2,5,6,4,3,8,7,9]),([66,272,640],[10,160,768],[0,1,2,6,5,4,3,8,7,9]),([66,288,640],[10,132,768],[0,3,4,5,6,2,1,8,7,9]),([66,384,516],[10,132,768],[0,1,2,5,6,4,3,8,9,7]),([66,384,520],[10,160,768],[0,1,2,5,6,4,3,8,9,7]),([66,384,528],[10,160,768],[0,1,2,6,5,4,3,8,9,7]),([66,384,544],[10,132,768],[0,3,4,5,6,2,1,8,9,7])]
theorem commonShortIso_96_pass : commonShortIso_96.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_108 : List CommonShortOrbitRow := [([68,130,768],[10,132,768],[0,2,1,5,6,4,3,7,8,9]),([68,136,768],[10,160,768],[0,2,1,5,6,4,3,7,8,9]),([68,144,768],[10,160,768],[0,2,1,6,5,4,3,7,8,9]),([68,160,768],[10,132,768],[0,4,3,5,6,2,1,7,8,9]),([68,258,640],[10,132,768],[0,2,1,5,6,4,3,8,7,9]),([68,264,640],[10,160,768],[0,2,1,5,6,4,3,8,7,9]),([68,272,640],[10,160,768],[0,2,1,6,5,4,3,8,7,9]),([68,288,640],[10,132,768],[0,4,3,5,6,2,1,8,7,9]),([68,384,514],[10,132,768],[0,2,1,5,6,4,3,8,9,7]),([68,384,520],[10,160,768],[0,2,1,5,6,4,3,8,9,7]),([68,384,528],[10,160,768],[0,2,1,6,5,4,3,8,9,7]),([68,384,544],[10,132,768],[0,4,3,5,6,2,1,8,9,7])]
theorem commonShortIso_108_pass : commonShortIso_108.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_120 : List CommonShortOrbitRow := [([72,130,768],[10,160,768],[0,5,6,1,2,4,3,7,8,9]),([72,132,768],[10,160,768],[0,6,5,1,2,4,3,7,8,9]),([72,144,768],[10,132,768],[0,5,6,1,2,4,3,7,8,9]),([72,160,768],[10,132,768],[0,5,6,3,4,2,1,7,8,9]),([72,258,640],[10,160,768],[0,5,6,1,2,4,3,8,7,9]),([72,260,640],[10,160,768],[0,6,5,1,2,4,3,8,7,9]),([72,272,640],[10,132,768],[0,5,6,1,2,4,3,8,7,9]),([72,288,640],[10,132,768],[0,5,6,3,4,2,1,8,7,9]),([72,384,514],[10,160,768],[0,5,6,1,2,4,3,8,9,7]),([72,384,516],[10,160,768],[0,6,5,1,2,4,3,8,9,7]),([72,384,528],[10,132,768],[0,5,6,1,2,4,3,8,9,7]),([72,384,544],[10,132,768],[0,5,6,3,4,2,1,8,9,7])]
theorem commonShortIso_120_pass : commonShortIso_120.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_132 : List CommonShortOrbitRow := [([80,130,768],[10,160,768],[0,5,6,2,1,4,3,7,8,9]),([80,132,768],[10,160,768],[0,6,5,2,1,4,3,7,8,9]),([80,136,768],[10,132,768],[0,5,6,2,1,4,3,7,8,9]),([80,160,768],[10,132,768],[0,5,6,4,3,2,1,7,8,9]),([80,258,640],[10,160,768],[0,5,6,2,1,4,3,8,7,9]),([80,260,640],[10,160,768],[0,6,5,2,1,4,3,8,7,9]),([80,264,640],[10,132,768],[0,5,6,2,1,4,3,8,7,9]),([80,288,640],[10,132,768],[0,5,6,4,3,2,1,8,7,9]),([80,384,514],[10,160,768],[0,5,6,2,1,4,3,8,9,7]),([80,384,516],[10,160,768],[0,6,5,2,1,4,3,8,9,7]),([80,384,520],[10,132,768],[0,5,6,2,1,4,3,8,9,7]),([80,384,544],[10,132,768],[0,5,6,4,3,2,1,8,9,7])]
theorem commonShortIso_132_pass : commonShortIso_132.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_144 : List CommonShortOrbitRow := [([130,260,520],[130,260,520],[0,1,2,3,4,5,6,7,8,9]),([130,260,528],[130,260,520],[0,1,2,4,3,5,6,7,8,9]),([130,260,544],[130,260,520],[0,1,2,5,6,3,4,7,8,9]),([130,260,576],[130,260,520],[0,1,2,5,6,4,3,7,8,9]),([130,264,516],[130,260,520],[0,1,2,3,4,5,6,7,9,8]),([130,264,528],[130,260,520],[0,3,4,1,2,5,6,9,7,8]),([130,264,544],[130,264,544],[0,1,2,3,4,5,6,7,8,9]),([130,264,576],[130,264,544],[0,1,2,3,4,6,5,7,8,9]),([130,272,516],[130,260,520],[0,1,2,4,3,5,6,7,9,8]),([130,272,520],[130,260,520],[0,3,4,2,1,5,6,9,7,8]),([130,272,544],[130,264,544],[0,1,2,4,3,5,6,7,8,9]),([130,272,576],[130,264,544],[0,1,2,4,3,6,5,7,8,9])]
theorem commonShortIso_144_pass : commonShortIso_144.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_156 : List CommonShortOrbitRow := [([130,288,516],[130,260,520],[0,1,2,5,6,3,4,7,9,8]),([130,288,520],[130,264,544],[0,1,2,3,4,5,6,7,9,8]),([130,288,528],[130,264,544],[0,1,2,4,3,5,6,7,9,8]),([130,288,576],[130,260,520],[0,3,4,5,6,1,2,9,7,8]),([130,320,516],[130,260,520],[0,1,2,5,6,4,3,7,9,8]),([130,320,520],[130,264,544],[0,1,2,3,4,6,5,7,9,8]),([130,320,528],[130,264,544],[0,1,2,4,3,6,5,7,9,8]),([130,320,544],[130,260,520],[0,3,4,5,6,2,1,9,7,8]),([132,258,520],[130,260,520],[0,2,1,3,4,5,6,7,8,9]),([132,258,528],[130,260,520],[0,2,1,4,3,5,6,7,8,9]),([132,258,544],[130,260,520],[0,2,1,5,6,3,4,7,8,9]),([132,258,576],[130,260,520],[0,2,1,5,6,4,3,7,8,9])]
theorem commonShortIso_156_pass : commonShortIso_156.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_168 : List CommonShortOrbitRow := [([132,264,514],[130,260,520],[0,2,1,3,4,5,6,7,9,8]),([132,264,528],[130,260,520],[0,4,3,1,2,5,6,9,7,8]),([132,264,544],[130,264,544],[0,2,1,3,4,5,6,7,8,9]),([132,264,576],[130,264,544],[0,2,1,3,4,6,5,7,8,9]),([132,272,514],[130,260,520],[0,2,1,4,3,5,6,7,9,8]),([132,272,520],[130,260,520],[0,4,3,2,1,5,6,9,7,8]),([132,272,544],[130,264,544],[0,2,1,4,3,5,6,7,8,9]),([132,272,576],[130,264,544],[0,2,1,4,3,6,5,7,8,9]),([132,288,514],[130,260,520],[0,2,1,5,6,3,4,7,9,8]),([132,288,520],[130,264,544],[0,2,1,3,4,5,6,7,9,8]),([132,288,528],[130,264,544],[0,2,1,4,3,5,6,7,9,8]),([132,288,576],[130,260,520],[0,4,3,5,6,1,2,9,7,8])]
theorem commonShortIso_168_pass : commonShortIso_168.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_180 : List CommonShortOrbitRow := [([132,320,514],[130,260,520],[0,2,1,5,6,4,3,7,9,8]),([132,320,520],[130,264,544],[0,2,1,3,4,6,5,7,9,8]),([132,320,528],[130,264,544],[0,2,1,4,3,6,5,7,9,8]),([132,320,544],[130,260,520],[0,4,3,5,6,2,1,9,7,8]),([136,258,516],[130,260,520],[0,1,2,3,4,5,6,9,7,8]),([136,258,528],[130,260,520],[0,3,4,1,2,5,6,7,9,8]),([136,258,544],[130,264,544],[0,1,2,3,4,5,6,8,7,9]),([136,258,576],[130,264,544],[0,1,2,3,4,6,5,8,7,9]),([136,260,514],[130,260,520],[0,2,1,3,4,5,6,9,7,8]),([136,260,528],[130,260,520],[0,4,3,1,2,5,6,7,9,8]),([136,260,544],[130,264,544],[0,2,1,3,4,5,6,8,7,9]),([136,260,576],[130,264,544],[0,2,1,3,4,6,5,8,7,9])]
theorem commonShortIso_180_pass : commonShortIso_180.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_192 : List CommonShortOrbitRow := [([136,272,514],[130,260,520],[0,3,4,1,2,5,6,7,8,9]),([136,272,516],[130,260,520],[0,4,3,1,2,5,6,7,8,9]),([136,272,544],[130,260,520],[0,5,6,1,2,3,4,7,8,9]),([136,272,576],[130,260,520],[0,5,6,1,2,4,3,7,8,9]),([136,288,514],[130,264,544],[0,1,2,3,4,5,6,8,9,7]),([136,288,516],[130,264,544],[0,2,1,3,4,5,6,8,9,7]),([136,288,528],[130,260,520],[0,5,6,1,2,3,4,7,9,8]),([136,288,576],[130,260,520],[0,5,6,3,4,1,2,9,7,8]),([136,320,514],[130,264,544],[0,1,2,3,4,6,5,8,9,7]),([136,320,516],[130,264,544],[0,2,1,3,4,6,5,8,9,7]),([136,320,528],[130,260,520],[0,5,6,1,2,4,3,7,9,8]),([136,320,544],[130,260,520],[0,5,6,3,4,2,1,9,7,8])]
theorem commonShortIso_192_pass : commonShortIso_192.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_204 : List CommonShortOrbitRow := [([144,258,516],[130,260,520],[0,1,2,4,3,5,6,9,7,8]),([144,258,520],[130,260,520],[0,3,4,2,1,5,6,7,9,8]),([144,258,544],[130,264,544],[0,1,2,4,3,5,6,8,7,9]),([144,258,576],[130,264,544],[0,1,2,4,3,6,5,8,7,9]),([144,260,514],[130,260,520],[0,2,1,4,3,5,6,9,7,8]),([144,260,520],[130,260,520],[0,4,3,2,1,5,6,7,9,8]),([144,260,544],[130,264,544],[0,2,1,4,3,5,6,8,7,9]),([144,260,576],[130,264,544],[0,2,1,4,3,6,5,8,7,9]),([144,264,514],[130,260,520],[0,3,4,2,1,5,6,7,8,9]),([144,264,516],[130,260,520],[0,4,3,2,1,5,6,7,8,9]),([144,264,544],[130,260,520],[0,5,6,2,1,3,4,7,8,9]),([144,264,576],[130,260,520],[0,5,6,2,1,4,3,7,8,9])]
theorem commonShortIso_204_pass : commonShortIso_204.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_216 : List CommonShortOrbitRow := [([144,288,514],[130,264,544],[0,1,2,4,3,5,6,8,9,7]),([144,288,516],[130,264,544],[0,2,1,4,3,5,6,8,9,7]),([144,288,520],[130,260,520],[0,5,6,2,1,3,4,7,9,8]),([144,288,576],[130,260,520],[0,5,6,4,3,1,2,9,7,8]),([144,320,514],[130,264,544],[0,1,2,4,3,6,5,8,9,7]),([144,320,516],[130,264,544],[0,2,1,4,3,6,5,8,9,7]),([144,320,520],[130,260,520],[0,5,6,2,1,4,3,7,9,8]),([144,320,544],[130,260,520],[0,5,6,4,3,2,1,9,7,8]),([160,258,516],[130,260,520],[0,1,2,5,6,3,4,9,7,8]),([160,258,520],[130,264,544],[0,1,2,3,4,5,6,9,7,8]),([160,258,528],[130,264,544],[0,1,2,4,3,5,6,9,7,8]),([160,258,576],[130,260,520],[0,3,4,5,6,1,2,7,9,8])]
theorem commonShortIso_216_pass : commonShortIso_216.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_228 : List CommonShortOrbitRow := [([160,260,514],[130,260,520],[0,2,1,5,6,3,4,9,7,8]),([160,260,520],[130,264,544],[0,2,1,3,4,5,6,9,7,8]),([160,260,528],[130,264,544],[0,2,1,4,3,5,6,9,7,8]),([160,260,576],[130,260,520],[0,4,3,5,6,1,2,7,9,8]),([160,264,514],[130,264,544],[0,1,2,3,4,5,6,9,8,7]),([160,264,516],[130,264,544],[0,2,1,3,4,5,6,9,8,7]),([160,264,528],[130,260,520],[0,5,6,1,2,3,4,9,7,8]),([160,264,576],[130,260,520],[0,5,6,3,4,1,2,7,9,8]),([160,272,514],[130,264,544],[0,1,2,4,3,5,6,9,8,7]),([160,272,516],[130,264,544],[0,2,1,4,3,5,6,9,8,7]),([160,272,520],[130,260,520],[0,5,6,2,1,3,4,9,7,8]),([160,272,576],[130,260,520],[0,5,6,4,3,1,2,7,9,8])]
theorem commonShortIso_228_pass : commonShortIso_228.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_240 : List CommonShortOrbitRow := [([160,320,514],[130,260,520],[0,3,4,5,6,1,2,7,8,9]),([160,320,516],[130,260,520],[0,4,3,5,6,1,2,7,8,9]),([160,320,520],[130,260,520],[0,5,6,3,4,1,2,7,8,9]),([160,320,528],[130,260,520],[0,5,6,4,3,1,2,7,8,9]),([192,258,516],[130,260,520],[0,1,2,5,6,4,3,9,7,8]),([192,258,520],[130,264,544],[0,1,2,3,4,6,5,9,7,8]),([192,258,528],[130,264,544],[0,1,2,4,3,6,5,9,7,8]),([192,258,544],[130,260,520],[0,3,4,5,6,2,1,7,9,8]),([192,260,514],[130,260,520],[0,2,1,5,6,4,3,9,7,8]),([192,260,520],[130,264,544],[0,2,1,3,4,6,5,9,7,8]),([192,260,528],[130,264,544],[0,2,1,4,3,6,5,9,7,8]),([192,260,544],[130,260,520],[0,4,3,5,6,2,1,7,9,8])]
theorem commonShortIso_240_pass : commonShortIso_240.all commonShortOrbitOK=true := by decide +kernel
def commonShortIso_252 : List CommonShortOrbitRow := [([192,264,514],[130,264,544],[0,1,2,3,4,6,5,9,8,7]),([192,264,516],[130,264,544],[0,2,1,3,4,6,5,9,8,7]),([192,264,528],[130,260,520],[0,5,6,1,2,4,3,9,7,8]),([192,264,544],[130,260,520],[0,5,6,3,4,2,1,7,9,8]),([192,272,514],[130,264,544],[0,1,2,4,3,6,5,9,8,7]),([192,272,516],[130,264,544],[0,2,1,4,3,6,5,9,8,7]),([192,272,520],[130,260,520],[0,5,6,2,1,4,3,9,7,8]),([192,272,544],[130,260,520],[0,5,6,4,3,2,1,7,9,8]),([192,288,514],[130,260,520],[0,3,4,5,6,2,1,7,8,9]),([192,288,516],[130,260,520],[0,4,3,5,6,2,1,7,8,9]),([192,288,520],[130,260,520],[0,5,6,3,4,2,1,7,8,9]),([192,288,528],[130,260,520],[0,5,6,4,3,2,1,7,8,9])]
theorem commonShortIso_252_pass : commonShortIso_252.all commonShortOrbitOK=true := by decide +kernel
def commonShortOrbitRows : List CommonShortOrbitRow := commonShortIso_0 ++ commonShortIso_12 ++ commonShortIso_24 ++ commonShortIso_36 ++ commonShortIso_48 ++ commonShortIso_60 ++ commonShortIso_72 ++ commonShortIso_84 ++ commonShortIso_96 ++ commonShortIso_108 ++ commonShortIso_120 ++ commonShortIso_132 ++ commonShortIso_144 ++ commonShortIso_156 ++ commonShortIso_168 ++ commonShortIso_180 ++ commonShortIso_192 ++ commonShortIso_204 ++ commonShortIso_216 ++ commonShortIso_228 ++ commonShortIso_240 ++ commonShortIso_252
theorem commonShortOrbitRows_eq : commonShortOrbitRows.map Prod.fst=commonShort := by decide +kernel
theorem commonShortOrbitRows_ok : commonShortOrbitRows.all commonShortOrbitOK=true := by
  simp only [commonShortOrbitRows,List.all_append,Bool.and_self,commonShortIso_0_pass,commonShortIso_12_pass,commonShortIso_24_pass,commonShortIso_36_pass,commonShortIso_48_pass,commonShortIso_60_pass,commonShortIso_72_pass,commonShortIso_84_pass,commonShortIso_96_pass,commonShortIso_108_pass,commonShortIso_120_pass,commonShortIso_132_pass,commonShortIso_144_pass,commonShortIso_156_pass,commonShortIso_168_pass,commonShortIso_180_pass,commonShortIso_192_pass,commonShortIso_204_pass,commonShortIso_216_pass,commonShortIso_228_pass,commonShortIso_240_pass,commonShortIso_252_pass]
theorem common_short_normalize {C : List Nat} (hC : C∈commonShort) :
    ∃ R P, R∈common5533Reps ∧ permOK P=true ∧
      (commonTriples.map (commonMoveTripleMask P)).Perm commonTriples ∧
      sameSet (C.map (remask P)) R=true := by
  rw [←commonShortOrbitRows_eq,List.mem_map] at hC
  obtain ⟨⟨C,R,P⟩,hh,rfl⟩ := hC
  have h := List.all_eq_true.mp commonShortOrbitRows_ok _ hh
  simp only [commonShortOrbitOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  exact ⟨R,P,h.1.2,h.1.1.1,h.1.1.2,h.2⟩

def outsideLeafCover (C D : List Nat) : Bool :=
  [1,2,3,4,5,6].all (fun i=>C.any (hit i) || D.any (hit i))
def common5533Partners (C : List Nat) : List (List Nat) :=
  commonShort.filter (fun D=>looseApart C D && outsideLeafCover C D)
def common5533Full (C D : List Nat) : List (List Nat) :=
  (commonFull []).filter (fun A=>looseApart C A && looseApart D A && !commonRainbowThree C D A)

def shortWitnessOK (C D : List Nat) (Pool : List Nat) (r : List Nat × List Nat) : Bool :=
  r.2.all (fun p=>commonRainbowThree C r.1 [p] || commonRainbowThree D r.1 [p]) &&
    Pool.all (fun k=>(linkBits (r.1++r.2) &&& k)!=0)

theorem shortWitness_sound {C D A B F : List Nat} {Pool : List Nat}
    (hPool : Pool=(common5533Full C D).map linkBits) (hB : B∈common5533Full C D)
    (hW : shortWitnessOK C D Pool (A,F)=true) (hAB : looseApart A B=true)
    (hCAB : commonRainbowThree C A B=false) (hDAB : commonRainbowThree D A B=false) : False := by
  obtain ⟨hW,hAll⟩ := Bool.and_eq_true_iff.mp hW
  have hm : linkBits B∈Pool := hPool.symm ▸ List.mem_map.mpr ⟨B,hB,rfl⟩
  obtain ⟨p,hp,hpb⟩ := packed_intersection (List.all_eq_true.mp hAll _ hm)
  rcases List.mem_append.mp hp with hpa|hpf
  · have hh := List.all_eq_true.mp hAB p hpa
    exact (by simpa using hh : p∉B) hpb
  · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hW p hpf) with hh|hh
    · exact Bool.noConfusion (hCAB.symm.trans (common_rainbow_singleton_mono hpb hh))
    · exact Bool.noConfusion (hDAB.symm.trans (common_rainbow_singleton_mono hpb hh))

abbrev ShortPartnerRow := List Nat × List (List Nat × List Nat)
def shortPartnerOK (C : List Nat) (r : ShortPartnerRow) : Bool :=
   (r.2.map Prod.fst == common5533Full C r.1) &&
   r.2.all (shortWitnessOK C r.1 (r.2.map (fun p=>linkBits p.1)))

theorem shortPartnerRows_sound {C D A B : List Nat} {T : List ShortPartnerRow}
    (hT : T.map Prod.fst=common5533Partners C) (hCert : T.all (shortPartnerOK C)=true)
    (hD : D∈common5533Partners C) (hA : A∈common5533Full C D) (hB : B∈common5533Full C D)
    (hAB : looseApart A B=true) (hCAB : commonRainbowThree C A B=false)
    (hDAB : commonRainbowThree D A B=false) : False := by
  rw [←hT,List.mem_map] at hD
  obtain ⟨⟨D,R⟩,hR,rfl⟩ := hD
  have h := List.all_eq_true.mp hCert _ hR
  obtain ⟨hEq,hRows⟩ := Bool.and_eq_true_iff.mp h
  have hEq' : R.map Prod.fst=common5533Full C D := beq_iff_eq.mp hEq
  rw [←hEq',List.mem_map] at hA
  obtain ⟨⟨A,W⟩,hAW,rfl⟩ := hA
  have hW := List.all_eq_true.mp hRows _ hAW
  have hPool : (R.map (fun p=>linkBits p.1))=(common5533Full C D).map linkBits := by
    rw [←hEq',List.map_map]
    rfl
  exact shortWitness_sound hPool hB hW hAB hCAB hDAB

#print axioms common_short_catalog_complete
#print axioms common_short_normalize
end B51ThreeCommon
