import FQOrbitPencilE11

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e120 : Entry := ⟨[520,576,640,768],[514,516,520,544],g63⟩
private theorem k120 : e120.ok pool reps=true := by decide +kernel
def e121 : Entry := ⟨[528,544,576,640],[514,516,520,544],g64⟩
private theorem k121 : e121.ok pool reps=true := by decide +kernel
def e122 : Entry := ⟨[528,544,576,768],[514,516,520,544],g65⟩
private theorem k122 : e122.ok pool reps=true := by decide +kernel
def e123 : Entry := ⟨[528,544,640,768],[514,516,520,544],g66⟩
private theorem k123 : e123.ok pool reps=true := by decide +kernel
def e124 : Entry := ⟨[528,576,640,768],[514,516,520,544],g67⟩
private theorem k124 : e124.ok pool reps=true := by decide +kernel
def e125 : Entry := ⟨[544,576,640,768],[514,516,520,528],g46⟩
private theorem k125 : e125.ok pool reps=true := by decide +kernel
def t12 : List Entry := [e120,e121,e122,e123,e124,e125]
theorem A12 : ∀ e∈t12,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g63ok,List.forall_mem_cons.mpr ⟨g64ok,List.forall_mem_cons.mpr ⟨g65ok,List.forall_mem_cons.mpr ⟨g66ok,List.forall_mem_cons.mpr ⟨g67ok,List.forall_mem_cons.mpr ⟨g46ok,by simp⟩⟩⟩⟩⟩⟩
theorem K12 : ∀ e∈t12,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k120,List.forall_mem_cons.mpr ⟨k121,List.forall_mem_cons.mpr ⟨k122,List.forall_mem_cons.mpr ⟨k123,List.forall_mem_cons.mpr ⟨k124,List.forall_mem_cons.mpr ⟨k125,by simp⟩⟩⟩⟩⟩⟩
end FQOrbitPencil
