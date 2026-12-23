import FQOrbitPaschE7

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPasch
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e80 : Entry := ⟨[514,520,640,768],[513,514,576,640],g42⟩
private theorem k80 : e80.ok pool reps=true := by decide +kernel
def e81 : Entry := ⟨[514,528,544,576],[513,514,528,576],g43⟩
private theorem k81 : e81.ok pool reps=true := by decide +kernel
def e82 : Entry := ⟨[514,528,544,640],[513,514,528,576],g44⟩
private theorem k82 : e82.ok pool reps=true := by decide +kernel
def e83 : Entry := ⟨[514,528,544,768],[513,514,528,576],g45⟩
private theorem k83 : e83.ok pool reps=true := by decide +kernel
def e84 : Entry := ⟨[514,528,576,640],[513,544,576,640],g7⟩
private theorem k84 : e84.ok pool reps=true := by decide +kernel
def e85 : Entry := ⟨[514,528,576,768],[513,544,576,640],g9⟩
private theorem k85 : e85.ok pool reps=true := by decide +kernel
def e86 : Entry := ⟨[514,528,640,768],[513,544,576,640],g36⟩
private theorem k86 : e86.ok pool reps=true := by decide +kernel
def e87 : Entry := ⟨[514,544,576,640],[513,514,576,640],g30⟩
private theorem k87 : e87.ok pool reps=true := by decide +kernel
def e88 : Entry := ⟨[514,544,576,768],[513,514,576,640],g45⟩
private theorem k88 : e88.ok pool reps=true := by decide +kernel
def e89 : Entry := ⟨[514,544,640,768],[513,514,576,640],g46⟩
private theorem k89 : e89.ok pool reps=true := by decide +kernel
def t8 : List Entry := [e80,e81,e82,e83,e84,e85,e86,e87,e88,e89]
theorem A8 : ∀ e∈t8,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g42ok,List.forall_mem_cons.mpr ⟨g43ok,List.forall_mem_cons.mpr ⟨g44ok,List.forall_mem_cons.mpr ⟨g45ok,List.forall_mem_cons.mpr ⟨g7ok,List.forall_mem_cons.mpr ⟨g9ok,List.forall_mem_cons.mpr ⟨g36ok,List.forall_mem_cons.mpr ⟨g30ok,List.forall_mem_cons.mpr ⟨g45ok,List.forall_mem_cons.mpr ⟨g46ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K8 : ∀ e∈t8,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k80,List.forall_mem_cons.mpr ⟨k81,List.forall_mem_cons.mpr ⟨k82,List.forall_mem_cons.mpr ⟨k83,List.forall_mem_cons.mpr ⟨k84,List.forall_mem_cons.mpr ⟨k85,List.forall_mem_cons.mpr ⟨k86,List.forall_mem_cons.mpr ⟨k87,List.forall_mem_cons.mpr ⟨k88,List.forall_mem_cons.mpr ⟨k89,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPasch
