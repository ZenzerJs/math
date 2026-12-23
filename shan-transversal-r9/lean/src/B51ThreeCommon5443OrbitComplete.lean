import B51ThreeCommon5443OrbitRows0
import B51ThreeCommon5443OrbitRows5
import B51ThreeCommon5443OrbitRows10
import B51ThreeCommon5443OrbitRows15
import B51ThreeCommon5443OrbitRows20
import B51ThreeCommon5443OrbitRows25
import B51ThreeCommon5443OrbitRows30
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose

theorem common5443Scans_checked : common5443Codes4.all common5443Scan=true := by
  simp only [common5443Codes4,List.all_cons,List.all_nil,c5443MaskScan15,c5443MaskScan23,c5443MaskScan27,c5443MaskScan29,c5443MaskScan30,c5443MaskScan39,c5443MaskScan43,c5443MaskScan45,c5443MaskScan46,c5443MaskScan51,c5443MaskScan53,c5443MaskScan54,c5443MaskScan57,c5443MaskScan58,c5443MaskScan60,c5443MaskScan71,c5443MaskScan75,c5443MaskScan77,c5443MaskScan78,c5443MaskScan83,c5443MaskScan85,c5443MaskScan86,c5443MaskScan89,c5443MaskScan90,c5443MaskScan92,c5443MaskScan99,c5443MaskScan101,c5443MaskScan102,c5443MaskScan105,c5443MaskScan106,c5443MaskScan108,c5443MaskScan113,c5443MaskScan114,c5443MaskScan116,c5443MaskScan120,Bool.and_self]

theorem common5443_masks_exhaustive {s f g : Nat}
    (hs : s∈common5443Codes4) (hf : f∈common5443Codes2) (hg : g∈common5443Codes2)
    (hCap : common5443Admitted s f g=true) : [s,f,g]∈common5443Orbits := by
  have h1 := List.all_eq_true.mp common5443Scans_checked s hs
  have h2 := List.all_eq_true.mp h1 f hf
  have h3 := List.all_eq_true.mp h2 g hg
  apply List.contains_iff_mem.mp
  simpa [hCap] using h3

#print axioms common5443_masks_exhaustive
end B51ThreeCommon
