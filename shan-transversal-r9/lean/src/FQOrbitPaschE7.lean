import FQOrbitPaschE6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPasch
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e70 : Entry := ⟨[514,516,640,768],[513,514,576,640],g36⟩
private theorem k70 : e70.ok pool reps=true := by decide +kernel
def e71 : Entry := ⟨[514,520,528,544],[513,514,516,520],g37⟩
private theorem k71 : e71.ok pool reps=true := by decide +kernel
def e72 : Entry := ⟨[514,520,528,576],[513,514,528,576],g19⟩
private theorem k72 : e72.ok pool reps=true := by decide +kernel
def e73 : Entry := ⟨[514,520,528,640],[513,514,528,576],g38⟩
private theorem k73 : e73.ok pool reps=true := by decide +kernel
def e74 : Entry := ⟨[514,520,528,768],[513,514,528,576],g39⟩
private theorem k74 : e74.ok pool reps=true := by decide +kernel
def e75 : Entry := ⟨[514,520,544,576],[513,514,516,576],g6⟩
private theorem k75 : e75.ok pool reps=true := by decide +kernel
def e76 : Entry := ⟨[514,520,544,640],[513,514,516,576],g40⟩
private theorem k76 : e76.ok pool reps=true := by decide +kernel
def e77 : Entry := ⟨[514,520,544,768],[513,514,516,576],g41⟩
private theorem k77 : e77.ok pool reps=true := by decide +kernel
def e78 : Entry := ⟨[514,520,576,640],[513,514,576,640],g6⟩
private theorem k78 : e78.ok pool reps=true := by decide +kernel
def e79 : Entry := ⟨[514,520,576,768],[513,514,576,640],g41⟩
private theorem k79 : e79.ok pool reps=true := by decide +kernel
def t7 : List Entry := [e70,e71,e72,e73,e74,e75,e76,e77,e78,e79]
theorem A7 : ∀ e∈t7,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g36ok,List.forall_mem_cons.mpr ⟨g37ok,List.forall_mem_cons.mpr ⟨g19ok,List.forall_mem_cons.mpr ⟨g38ok,List.forall_mem_cons.mpr ⟨g39ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g40ok,List.forall_mem_cons.mpr ⟨g41ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g41ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K7 : ∀ e∈t7,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k70,List.forall_mem_cons.mpr ⟨k71,List.forall_mem_cons.mpr ⟨k72,List.forall_mem_cons.mpr ⟨k73,List.forall_mem_cons.mpr ⟨k74,List.forall_mem_cons.mpr ⟨k75,List.forall_mem_cons.mpr ⟨k76,List.forall_mem_cons.mpr ⟨k77,List.forall_mem_cons.mpr ⟨k78,List.forall_mem_cons.mpr ⟨k79,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPasch
