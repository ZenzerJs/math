import FQOrbitPencilE5

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e60 : Entry := ⟨[514,516,520,768],[514,516,520,544],g5⟩
private theorem k60 : e60.ok pool reps=true := by decide +kernel
def e61 : Entry := ⟨[514,516,528,544],[514,516,520,544],g1⟩
private theorem k61 : e61.ok pool reps=true := by decide +kernel
def e62 : Entry := ⟨[514,516,528,576],[514,516,520,544],g7⟩
private theorem k62 : e62.ok pool reps=true := by decide +kernel
def e63 : Entry := ⟨[514,516,528,640],[514,516,520,544],g8⟩
private theorem k63 : e63.ok pool reps=true := by decide +kernel
def e64 : Entry := ⟨[514,516,528,768],[514,516,520,544],g9⟩
private theorem k64 : e64.ok pool reps=true := by decide +kernel
def e65 : Entry := ⟨[514,516,544,576],[514,516,520,528],g2⟩
private theorem k65 : e65.ok pool reps=true := by decide +kernel
def e66 : Entry := ⟨[514,516,544,640],[514,516,520,544],g11⟩
private theorem k66 : e66.ok pool reps=true := by decide +kernel
def e67 : Entry := ⟨[514,516,544,768],[514,516,520,544],g12⟩
private theorem k67 : e67.ok pool reps=true := by decide +kernel
def e68 : Entry := ⟨[514,516,576,640],[514,516,520,544],g13⟩
private theorem k68 : e68.ok pool reps=true := by decide +kernel
def e69 : Entry := ⟨[514,516,576,768],[514,516,520,544],g14⟩
private theorem k69 : e69.ok pool reps=true := by decide +kernel
def t6 : List Entry := [e60,e61,e62,e63,e64,e65,e66,e67,e68,e69]
theorem A6 : ∀ e∈t6,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g5ok,List.forall_mem_cons.mpr ⟨g1ok,List.forall_mem_cons.mpr ⟨g7ok,List.forall_mem_cons.mpr ⟨g8ok,List.forall_mem_cons.mpr ⟨g9ok,List.forall_mem_cons.mpr ⟨g2ok,List.forall_mem_cons.mpr ⟨g11ok,List.forall_mem_cons.mpr ⟨g12ok,List.forall_mem_cons.mpr ⟨g13ok,List.forall_mem_cons.mpr ⟨g14ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K6 : ∀ e∈t6,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k60,List.forall_mem_cons.mpr ⟨k61,List.forall_mem_cons.mpr ⟨k62,List.forall_mem_cons.mpr ⟨k63,List.forall_mem_cons.mpr ⟨k64,List.forall_mem_cons.mpr ⟨k65,List.forall_mem_cons.mpr ⟨k66,List.forall_mem_cons.mpr ⟨k67,List.forall_mem_cons.mpr ⟨k68,List.forall_mem_cons.mpr ⟨k69,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPencil
