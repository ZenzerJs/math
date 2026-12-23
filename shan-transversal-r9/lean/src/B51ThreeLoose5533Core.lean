import B51ThreeLoose5444Reuse
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

namespace B51ThreeLoose
open B51Zero ShanRankNineArithmetic.B51Geometry

def looseShortCover (C : List Nat) := [6,7,8,9].all (fun i=>C.any (hit i))
def looseAllowedEdges := pairs.filter looseAllowed

def looseShort : List (List Nat) := (looseAllowedEdges.flatMap fun p =>
  (looseAllowedEdges.filter (fun q=>decide (p≤q) && sep p q)).flatMap fun q =>
  ((looseAllowedEdges.filter (fun r=>decide (q≤r) && sep p r && sep q r)).map (fun r=>[p,q,r]))).filter looseShortCover

theorem loose_short_catalog_complete {E : List Nat}
    (hL : E.length=3) (hPairs : E⊆pairs) (hAllowed : E.all looseAllowed=true)
    (hSep : E.Pairwise (fun d e=>sep d e=true)) (hCover : looseShortCover E=true) :
    ∃ C∈looseShort, C.Perm E := by
  let C := E.mergeSort (fun p q=>decide (p≤q))
  have hp : C.Perm E := List.mergeSort_perm _ _
  have hSort : C.Pairwise (fun p q=>decide (p≤q)) :=
    List.pairwise_mergeSort (le:=fun p q : Nat=>decide (p≤q))
      (fun _ _ _ h h'=>decide_eq_true (Nat.le_trans (decide_eq_true_eq.mp h) (decide_eq_true_eq.mp h')))
      (fun p q=>Bool.or_eq_true_iff.mpr ((Nat.le_total p q).imp decide_eq_true decide_eq_true)) E
  have hS : C.Pairwise (fun p q=>sep p q=true) := hp.symm.pairwise hSep (fun h=>by simpa [sep,Nat.and_comm] using h)
  have hOut : looseShortCover C=true := by
    refine List.all_eq_true.mpr (fun i hi=>?_)
    obtain ⟨p,hep,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCover i hi)
    exact List.any_eq_true.mpr ⟨p,hp.symm.subset hep,hh⟩
  have hE (e : Nat) (he : e∈C) : e∈looseAllowedEdges :=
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

def loose5533Reps : List (List Nat) := [[12,192,768],[20,192,768],[65,130,768],[65,132,768],[65,160,768],[68,144,768]]
abbrev ShortOrbitRow := List Nat × List Nat × List Nat
def shortOrbitOK (r : ShortOrbitRow) : Bool :=
  permOK r.2.2 && decide ((looseTriples.map (commonMoveTripleMask r.2.2)).Perm looseTriples) &&
  loose5533Reps.contains r.2.1 && sameSet (r.1.map (remask r.2.2)) r.2.1

def shortOrbit_0 : List ShortOrbitRow := [([12,192,768],[12,192,768],[0,1,2,3,4,5,6,7,8,9]),([12,320,640],[12,192,768],[0,1,2,3,4,5,6,8,7,9]),([12,384,576],[12,192,768],[0,1,2,3,4,5,6,8,9,7]),([18,192,768],[12,192,768],[0,3,4,1,2,5,6,7,8,9]),([18,320,640],[12,192,768],[0,3,4,1,2,5,6,8,7,9]),([18,384,576],[12,192,768],[0,3,4,1,2,5,6,8,9,7]),([20,192,768],[20,192,768],[0,1,2,3,4,5,6,7,8,9]),([20,320,640],[20,192,768],[0,1,2,3,4,5,6,8,7,9]),([20,384,576],[20,192,768],[0,1,2,3,4,5,6,8,9,7]),([33,192,768],[12,192,768],[3,0,4,1,5,2,6,7,8,9]),([33,320,640],[12,192,768],[3,0,4,1,5,2,6,8,7,9]),([33,384,576],[12,192,768],[3,0,4,1,5,2,6,8,9,7])]
theorem shortOrbit_0_pass : shortOrbit_0.all shortOrbitOK=true := by decide +kernel
def shortOrbit_12 : List ShortOrbitRow := [([36,192,768],[20,192,768],[1,0,2,3,5,4,6,7,8,9]),([36,320,640],[20,192,768],[1,0,2,3,5,4,6,8,7,9]),([36,384,576],[20,192,768],[1,0,2,3,5,4,6,8,9,7]),([48,192,768],[20,192,768],[1,3,5,0,2,4,6,7,8,9]),([48,320,640],[20,192,768],[1,3,5,0,2,4,6,8,7,9]),([48,384,576],[20,192,768],[1,3,5,0,2,4,6,8,9,7]),([65,130,768],[65,130,768],[0,1,2,3,4,5,6,7,8,9]),([65,132,768],[65,132,768],[0,1,2,3,4,5,6,7,8,9]),([65,136,768],[65,130,768],[0,3,4,1,2,5,6,7,8,9]),([65,144,768],[65,132,768],[0,3,4,1,2,5,6,7,8,9]),([65,160,768],[65,160,768],[0,1,2,3,4,5,6,7,8,9]),([65,258,640],[65,130,768],[0,1,2,3,4,5,6,8,7,9])]
theorem shortOrbit_12_pass : shortOrbit_12.all shortOrbitOK=true := by decide +kernel
def shortOrbit_24 : List ShortOrbitRow := [([65,260,640],[65,132,768],[0,1,2,3,4,5,6,8,7,9]),([65,264,640],[65,130,768],[0,3,4,1,2,5,6,8,7,9]),([65,272,640],[65,132,768],[0,3,4,1,2,5,6,8,7,9]),([65,288,640],[65,160,768],[0,1,2,3,4,5,6,8,7,9]),([65,384,514],[65,130,768],[0,1,2,3,4,5,6,8,9,7]),([65,384,516],[65,132,768],[0,1,2,3,4,5,6,8,9,7]),([65,384,520],[65,130,768],[0,3,4,1,2,5,6,8,9,7]),([65,384,528],[65,132,768],[0,3,4,1,2,5,6,8,9,7]),([65,384,544],[65,160,768],[0,1,2,3,4,5,6,8,9,7]),([66,129,768],[65,130,768],[0,1,2,3,4,5,7,6,8,9]),([66,132,768],[65,132,768],[1,0,2,3,5,4,6,7,8,9]),([66,136,768],[65,130,768],[3,0,4,1,5,2,6,7,8,9])]
theorem shortOrbit_24_pass : shortOrbit_24.all shortOrbitOK=true := by decide +kernel
def shortOrbit_36 : List ShortOrbitRow := [([66,144,768],[65,160,768],[1,0,2,3,5,4,6,7,8,9]),([66,160,768],[65,132,768],[3,0,4,1,5,2,6,7,8,9]),([66,257,640],[65,130,768],[0,1,2,3,4,5,7,8,6,9]),([66,260,640],[65,132,768],[1,0,2,3,5,4,6,8,7,9]),([66,264,640],[65,130,768],[3,0,4,1,5,2,6,8,7,9]),([66,272,640],[65,160,768],[1,0,2,3,5,4,6,8,7,9]),([66,288,640],[65,132,768],[3,0,4,1,5,2,6,8,7,9]),([66,384,513],[65,130,768],[0,1,2,3,4,5,7,8,9,6]),([66,384,516],[65,132,768],[1,0,2,3,5,4,6,8,9,7]),([66,384,520],[65,130,768],[3,0,4,1,5,2,6,8,9,7]),([66,384,528],[65,160,768],[1,0,2,3,5,4,6,8,9,7]),([66,384,544],[65,132,768],[3,0,4,1,5,2,6,8,9,7])]
theorem shortOrbit_36_pass : shortOrbit_36.all shortOrbitOK=true := by decide +kernel
def shortOrbit_48 : List ShortOrbitRow := [([68,129,768],[65,132,768],[0,1,2,3,4,5,7,6,8,9]),([68,130,768],[65,132,768],[1,0,2,3,5,4,7,6,8,9]),([68,136,768],[65,160,768],[1,3,5,0,2,4,7,6,8,9]),([68,144,768],[68,144,768],[0,1,2,3,4,5,6,7,8,9]),([68,160,768],[68,144,768],[1,0,2,3,5,4,6,7,8,9]),([68,257,640],[65,132,768],[0,1,2,3,4,5,7,8,6,9]),([68,258,640],[65,132,768],[1,0,2,3,5,4,7,8,6,9]),([68,264,640],[65,160,768],[1,3,5,0,2,4,7,8,6,9]),([68,272,640],[68,144,768],[0,1,2,3,4,5,6,8,7,9]),([68,288,640],[68,144,768],[1,0,2,3,5,4,6,8,7,9]),([68,384,513],[65,132,768],[0,1,2,3,4,5,7,8,9,6]),([68,384,514],[65,132,768],[1,0,2,3,5,4,7,8,9,6])]
theorem shortOrbit_48_pass : shortOrbit_48.all shortOrbitOK=true := by decide +kernel
def shortOrbit_60 : List ShortOrbitRow := [([68,384,520],[65,160,768],[1,3,5,0,2,4,7,8,9,6]),([68,384,528],[68,144,768],[0,1,2,3,4,5,6,8,9,7]),([68,384,544],[68,144,768],[1,0,2,3,5,4,6,8,9,7]),([72,129,768],[65,130,768],[0,3,4,1,2,5,7,6,8,9]),([72,130,768],[65,130,768],[3,0,4,1,5,2,7,6,8,9]),([72,132,768],[65,160,768],[1,3,5,0,2,4,6,7,8,9]),([72,144,768],[65,132,768],[1,3,5,0,2,4,6,7,8,9]),([72,160,768],[65,132,768],[3,1,5,0,4,2,6,7,8,9]),([72,257,640],[65,130,768],[0,3,4,1,2,5,7,8,6,9]),([72,258,640],[65,130,768],[3,0,4,1,5,2,7,8,6,9]),([72,260,640],[65,160,768],[1,3,5,0,2,4,6,8,7,9]),([72,272,640],[65,132,768],[1,3,5,0,2,4,6,8,7,9])]
theorem shortOrbit_60_pass : shortOrbit_60.all shortOrbitOK=true := by decide +kernel
def shortOrbit_72 : List ShortOrbitRow := [([72,288,640],[65,132,768],[3,1,5,0,4,2,6,8,7,9]),([72,384,513],[65,130,768],[0,3,4,1,2,5,7,8,9,6]),([72,384,514],[65,130,768],[3,0,4,1,5,2,7,8,9,6]),([72,384,516],[65,160,768],[1,3,5,0,2,4,6,8,9,7]),([72,384,528],[65,132,768],[1,3,5,0,2,4,6,8,9,7]),([72,384,544],[65,132,768],[3,1,5,0,4,2,6,8,9,7]),([80,129,768],[65,132,768],[0,3,4,1,2,5,7,6,8,9]),([80,130,768],[65,160,768],[1,0,2,3,5,4,7,6,8,9]),([80,132,768],[68,144,768],[0,1,2,3,4,5,7,6,8,9]),([80,136,768],[65,132,768],[1,3,5,0,2,4,7,6,8,9]),([80,160,768],[68,144,768],[1,3,5,0,2,4,6,7,8,9]),([80,257,640],[65,132,768],[0,3,4,1,2,5,7,8,6,9])]
theorem shortOrbit_72_pass : shortOrbit_72.all shortOrbitOK=true := by decide +kernel
def shortOrbit_84 : List ShortOrbitRow := [([80,258,640],[65,160,768],[1,0,2,3,5,4,7,8,6,9]),([80,260,640],[68,144,768],[0,1,2,3,4,5,7,8,6,9]),([80,264,640],[65,132,768],[1,3,5,0,2,4,7,8,6,9]),([80,288,640],[68,144,768],[1,3,5,0,2,4,6,8,7,9]),([80,384,513],[65,132,768],[0,3,4,1,2,5,7,8,9,6]),([80,384,514],[65,160,768],[1,0,2,3,5,4,7,8,9,6]),([80,384,516],[68,144,768],[0,1,2,3,4,5,7,8,9,6]),([80,384,520],[65,132,768],[1,3,5,0,2,4,7,8,9,6]),([80,384,544],[68,144,768],[1,3,5,0,2,4,6,8,9,7]),([96,129,768],[65,160,768],[0,1,2,3,4,5,7,6,8,9]),([96,130,768],[65,132,768],[3,0,4,1,5,2,7,6,8,9]),([96,132,768],[68,144,768],[1,0,2,3,5,4,7,6,8,9])]
theorem shortOrbit_84_pass : shortOrbit_84.all shortOrbitOK=true := by decide +kernel
def shortOrbit_96 : List ShortOrbitRow := [([96,136,768],[65,132,768],[3,1,5,0,4,2,7,6,8,9]),([96,144,768],[68,144,768],[1,3,5,0,2,4,7,6,8,9]),([96,257,640],[65,160,768],[0,1,2,3,4,5,7,8,6,9]),([96,258,640],[65,132,768],[3,0,4,1,5,2,7,8,6,9]),([96,260,640],[68,144,768],[1,0,2,3,5,4,7,8,6,9]),([96,264,640],[65,132,768],[3,1,5,0,4,2,7,8,6,9]),([96,272,640],[68,144,768],[1,3,5,0,2,4,7,8,6,9]),([96,384,513],[65,160,768],[0,1,2,3,4,5,7,8,9,6]),([96,384,514],[65,132,768],[3,0,4,1,5,2,7,8,9,6]),([96,384,516],[68,144,768],[1,0,2,3,5,4,7,8,9,6]),([96,384,520],[65,132,768],[3,1,5,0,4,2,7,8,9,6]),([96,384,528],[68,144,768],[1,3,5,0,2,4,7,8,9,6])]
theorem shortOrbit_96_pass : shortOrbit_96.all shortOrbitOK=true := by decide +kernel
def shortOrbit_108 : List ShortOrbitRow := [([129,258,576],[65,130,768],[0,1,2,3,4,5,8,6,7,9]),([129,260,576],[65,132,768],[0,1,2,3,4,5,8,6,7,9]),([129,264,576],[65,130,768],[0,3,4,1,2,5,8,6,7,9]),([129,272,576],[65,132,768],[0,3,4,1,2,5,8,6,7,9]),([129,288,576],[65,160,768],[0,1,2,3,4,5,8,6,7,9]),([129,320,514],[65,130,768],[0,1,2,3,4,5,8,6,9,7]),([129,320,516],[65,132,768],[0,1,2,3,4,5,8,6,9,7]),([129,320,520],[65,130,768],[0,3,4,1,2,5,8,6,9,7]),([129,320,528],[65,132,768],[0,3,4,1,2,5,8,6,9,7]),([129,320,544],[65,160,768],[0,1,2,3,4,5,8,6,9,7]),([130,257,576],[65,130,768],[0,1,2,3,4,5,8,7,6,9]),([130,260,576],[65,132,768],[1,0,2,3,5,4,8,6,7,9])]
theorem shortOrbit_108_pass : shortOrbit_108.all shortOrbitOK=true := by decide +kernel
def shortOrbit_120 : List ShortOrbitRow := [([130,264,576],[65,130,768],[3,0,4,1,5,2,8,6,7,9]),([130,272,576],[65,160,768],[1,0,2,3,5,4,8,6,7,9]),([130,288,576],[65,132,768],[3,0,4,1,5,2,8,6,7,9]),([130,320,513],[65,130,768],[0,1,2,3,4,5,8,7,9,6]),([130,320,516],[65,132,768],[1,0,2,3,5,4,8,6,9,7]),([130,320,520],[65,130,768],[3,0,4,1,5,2,8,6,9,7]),([130,320,528],[65,160,768],[1,0,2,3,5,4,8,6,9,7]),([130,320,544],[65,132,768],[3,0,4,1,5,2,8,6,9,7]),([132,257,576],[65,132,768],[0,1,2,3,4,5,8,7,6,9]),([132,258,576],[65,132,768],[1,0,2,3,5,4,8,7,6,9]),([132,264,576],[65,160,768],[1,3,5,0,2,4,8,7,6,9]),([132,272,576],[68,144,768],[0,1,2,3,4,5,8,6,7,9])]
theorem shortOrbit_120_pass : shortOrbit_120.all shortOrbitOK=true := by decide +kernel
def shortOrbit_132 : List ShortOrbitRow := [([132,288,576],[68,144,768],[1,0,2,3,5,4,8,6,7,9]),([132,320,513],[65,132,768],[0,1,2,3,4,5,8,7,9,6]),([132,320,514],[65,132,768],[1,0,2,3,5,4,8,7,9,6]),([132,320,520],[65,160,768],[1,3,5,0,2,4,8,7,9,6]),([132,320,528],[68,144,768],[0,1,2,3,4,5,8,6,9,7]),([132,320,544],[68,144,768],[1,0,2,3,5,4,8,6,9,7]),([136,257,576],[65,130,768],[0,3,4,1,2,5,8,7,6,9]),([136,258,576],[65,130,768],[3,0,4,1,5,2,8,7,6,9]),([136,260,576],[65,160,768],[1,3,5,0,2,4,8,6,7,9]),([136,272,576],[65,132,768],[1,3,5,0,2,4,8,6,7,9]),([136,288,576],[65,132,768],[3,1,5,0,4,2,8,6,7,9]),([136,320,513],[65,130,768],[0,3,4,1,2,5,8,7,9,6])]
theorem shortOrbit_132_pass : shortOrbit_132.all shortOrbitOK=true := by decide +kernel
def shortOrbit_144 : List ShortOrbitRow := [([136,320,514],[65,130,768],[3,0,4,1,5,2,8,7,9,6]),([136,320,516],[65,160,768],[1,3,5,0,2,4,8,6,9,7]),([136,320,528],[65,132,768],[1,3,5,0,2,4,8,6,9,7]),([136,320,544],[65,132,768],[3,1,5,0,4,2,8,6,9,7]),([144,257,576],[65,132,768],[0,3,4,1,2,5,8,7,6,9]),([144,258,576],[65,160,768],[1,0,2,3,5,4,8,7,6,9]),([144,260,576],[68,144,768],[0,1,2,3,4,5,8,7,6,9]),([144,264,576],[65,132,768],[1,3,5,0,2,4,8,7,6,9]),([144,288,576],[68,144,768],[1,3,5,0,2,4,8,6,7,9]),([144,320,513],[65,132,768],[0,3,4,1,2,5,8,7,9,6]),([144,320,514],[65,160,768],[1,0,2,3,5,4,8,7,9,6]),([144,320,516],[68,144,768],[0,1,2,3,4,5,8,7,9,6])]
theorem shortOrbit_144_pass : shortOrbit_144.all shortOrbitOK=true := by decide +kernel
def shortOrbit_156 : List ShortOrbitRow := [([144,320,520],[65,132,768],[1,3,5,0,2,4,8,7,9,6]),([144,320,544],[68,144,768],[1,3,5,0,2,4,8,6,9,7]),([160,257,576],[65,160,768],[0,1,2,3,4,5,8,7,6,9]),([160,258,576],[65,132,768],[3,0,4,1,5,2,8,7,6,9]),([160,260,576],[68,144,768],[1,0,2,3,5,4,8,7,6,9]),([160,264,576],[65,132,768],[3,1,5,0,4,2,8,7,6,9]),([160,272,576],[68,144,768],[1,3,5,0,2,4,8,7,6,9]),([160,320,513],[65,160,768],[0,1,2,3,4,5,8,7,9,6]),([160,320,514],[65,132,768],[3,0,4,1,5,2,8,7,9,6]),([160,320,516],[68,144,768],[1,0,2,3,5,4,8,7,9,6]),([160,320,520],[65,132,768],[3,1,5,0,4,2,8,7,9,6]),([160,320,528],[68,144,768],[1,3,5,0,2,4,8,7,9,6])]
theorem shortOrbit_156_pass : shortOrbit_156.all shortOrbitOK=true := by decide +kernel
def shortOrbit_168 : List ShortOrbitRow := [([192,257,514],[65,130,768],[0,1,2,3,4,5,8,9,6,7]),([192,257,516],[65,132,768],[0,1,2,3,4,5,8,9,6,7]),([192,257,520],[65,130,768],[0,3,4,1,2,5,8,9,6,7]),([192,257,528],[65,132,768],[0,3,4,1,2,5,8,9,6,7]),([192,257,544],[65,160,768],[0,1,2,3,4,5,8,9,6,7]),([192,258,513],[65,130,768],[0,1,2,3,4,5,8,9,7,6]),([192,258,516],[65,132,768],[1,0,2,3,5,4,8,9,6,7]),([192,258,520],[65,130,768],[3,0,4,1,5,2,8,9,6,7]),([192,258,528],[65,160,768],[1,0,2,3,5,4,8,9,6,7]),([192,258,544],[65,132,768],[3,0,4,1,5,2,8,9,6,7]),([192,260,513],[65,132,768],[0,1,2,3,4,5,8,9,7,6]),([192,260,514],[65,132,768],[1,0,2,3,5,4,8,9,7,6])]
theorem shortOrbit_168_pass : shortOrbit_168.all shortOrbitOK=true := by decide +kernel
def shortOrbit_180 : List ShortOrbitRow := [([192,260,520],[65,160,768],[1,3,5,0,2,4,8,9,7,6]),([192,260,528],[68,144,768],[0,1,2,3,4,5,8,9,6,7]),([192,260,544],[68,144,768],[1,0,2,3,5,4,8,9,6,7]),([192,264,513],[65,130,768],[0,3,4,1,2,5,8,9,7,6]),([192,264,514],[65,130,768],[3,0,4,1,5,2,8,9,7,6]),([192,264,516],[65,160,768],[1,3,5,0,2,4,8,9,6,7]),([192,264,528],[65,132,768],[1,3,5,0,2,4,8,9,6,7]),([192,264,544],[65,132,768],[3,1,5,0,4,2,8,9,6,7]),([192,272,513],[65,132,768],[0,3,4,1,2,5,8,9,7,6]),([192,272,514],[65,160,768],[1,0,2,3,5,4,8,9,7,6]),([192,272,516],[68,144,768],[0,1,2,3,4,5,8,9,7,6]),([192,272,520],[65,132,768],[1,3,5,0,2,4,8,9,7,6])]
theorem shortOrbit_180_pass : shortOrbit_180.all shortOrbitOK=true := by decide +kernel
def shortOrbit_192 : List ShortOrbitRow := [([192,272,544],[68,144,768],[1,3,5,0,2,4,8,9,6,7]),([192,288,513],[65,160,768],[0,1,2,3,4,5,8,9,7,6]),([192,288,514],[65,132,768],[3,0,4,1,5,2,8,9,7,6]),([192,288,516],[68,144,768],[1,0,2,3,5,4,8,9,7,6]),([192,288,520],[65,132,768],[3,1,5,0,4,2,8,9,7,6]),([192,288,528],[68,144,768],[1,3,5,0,2,4,8,9,7,6])]
theorem shortOrbit_192_pass : shortOrbit_192.all shortOrbitOK=true := by decide +kernel
def shortOrbitRows : List ShortOrbitRow := shortOrbit_0 ++ shortOrbit_12 ++ shortOrbit_24 ++ shortOrbit_36 ++ shortOrbit_48 ++ shortOrbit_60 ++ shortOrbit_72 ++ shortOrbit_84 ++ shortOrbit_96 ++ shortOrbit_108 ++ shortOrbit_120 ++ shortOrbit_132 ++ shortOrbit_144 ++ shortOrbit_156 ++ shortOrbit_168 ++ shortOrbit_180 ++ shortOrbit_192
theorem shortOrbitRows_eq : shortOrbitRows.map Prod.fst=looseShort := by decide +kernel
theorem shortOrbitRows_ok : shortOrbitRows.all shortOrbitOK=true := by
  simp only [shortOrbitRows,List.all_append,Bool.and_self,shortOrbit_0_pass,shortOrbit_12_pass,shortOrbit_24_pass,shortOrbit_36_pass,shortOrbit_48_pass,shortOrbit_60_pass,shortOrbit_72_pass,shortOrbit_84_pass,shortOrbit_96_pass,shortOrbit_108_pass,shortOrbit_120_pass,shortOrbit_132_pass,shortOrbit_144_pass,shortOrbit_156_pass,shortOrbit_168_pass,shortOrbit_180_pass,shortOrbit_192_pass]

theorem loose_short_normalize {C : List Nat} (hC : C∈looseShort) :
    ∃ R P, R∈loose5533Reps ∧ permOK P=true ∧
      (looseTriples.map (commonMoveTripleMask P)).Perm looseTriples ∧
      sameSet (C.map (remask P)) R=true := by
  rw [←shortOrbitRows_eq,List.mem_map] at hC
  obtain ⟨⟨C,R,P⟩,hh,rfl⟩ := hC
  have h := List.all_eq_true.mp shortOrbitRows_ok _ hh
  simp only [shortOrbitOK,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
  exact ⟨R,P,h.1.2,h.1.1.1,h.1.1.2,h.2⟩

def outsideLeafCover (C D : List Nat) : Bool :=
  [2,4,5].all (fun i=>C.any (hit i) || D.any (hit i))
def loose5533Partners (C : List Nat) : List (List Nat) :=
  looseShort.filter (fun D=>looseApart C D && outsideLeafCover C D)
def loose5533Full (C D : List Nat) : List (List Nat) :=
  looseFull.filter (fun A=>looseApart C A && looseApart D A && !looseRainbowThree C D A)

def shortWitnessOK (C D : List Nat) (Pool : List Nat) (r : List Nat × List Nat) : Bool :=
  r.2.all (fun p=>looseRainbowThree C r.1 [p] || looseRainbowThree D r.1 [p]) &&
    Pool.all (fun k=>(linkBits (r.1++r.2) &&& k)!=0)

theorem shortWitness_sound {C D A B F : List Nat} {Pool : List Nat}
    (hPool : Pool=(loose5533Full C D).map linkBits) (hB : B∈loose5533Full C D)
    (hW : shortWitnessOK C D Pool (A,F)=true) (hAB : looseApart A B=true)
    (hCAB : looseRainbowThree C A B=false) (hDAB : looseRainbowThree D A B=false) : False := by
  obtain ⟨hW,hAll⟩ := Bool.and_eq_true_iff.mp hW
  have hm : linkBits B∈Pool := hPool.symm ▸ List.mem_map.mpr ⟨B,hB,rfl⟩
  obtain ⟨p,hp,hpb⟩ := packed_intersection (List.all_eq_true.mp hAll _ hm)
  rcases List.mem_append.mp hp with hpa|hpf
  · have hh := List.all_eq_true.mp hAB p hpa
    exact (by simpa using hh : p∉B) hpb
  · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hW p hpf) with hh|hh
    · exact Bool.noConfusion (hCAB.symm.trans (loose_rainbow_singleton_mono hpb hh))
    · exact Bool.noConfusion (hDAB.symm.trans (loose_rainbow_singleton_mono hpb hh))

abbrev ShortPartnerRow := List Nat × List (List Nat × List Nat)
def shortPartnerOK (C : List Nat) (r : ShortPartnerRow) : Bool :=
   (r.2.map Prod.fst == loose5533Full C r.1) &&
   r.2.all (shortWitnessOK C r.1 (r.2.map (fun p=>linkBits p.1)))

theorem shortPartnerRows_sound {C D A B : List Nat} {T : List ShortPartnerRow}
    (hT : T.map Prod.fst=loose5533Partners C) (hCert : T.all (shortPartnerOK C)=true)
    (hD : D∈loose5533Partners C) (hA : A∈loose5533Full C D) (hB : B∈loose5533Full C D)
    (hAB : looseApart A B=true) (hCAB : looseRainbowThree C A B=false)
    (hDAB : looseRainbowThree D A B=false) : False := by
  rw [←hT,List.mem_map] at hD
  obtain ⟨⟨D,R⟩,hR,rfl⟩ := hD
  have h := List.all_eq_true.mp hCert _ hR
  obtain ⟨hEq,hRows⟩ := Bool.and_eq_true_iff.mp h
  have hEq' : R.map Prod.fst=loose5533Full C D := beq_iff_eq.mp hEq
  rw [←hEq',List.mem_map] at hA
  obtain ⟨⟨A,W⟩,hAW,rfl⟩ := hA
  have hW := List.all_eq_true.mp hRows _ hAW
  have hPool : (R.map (fun p=>linkBits p.1))=(loose5533Full C D).map linkBits := by
    rw [←hEq',List.map_map]
    rfl
  exact shortWitness_sound hPool hB hW hAB hCAB hDAB

#print axioms loose_short_catalog_complete
#print axioms loose_short_normalize
end B51ThreeLoose
