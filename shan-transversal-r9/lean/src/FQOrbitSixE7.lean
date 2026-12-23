import FQOrbitSixE6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitSix
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e70 : Entry := ⟨[514,516,640,768],[513,514,640,768],g2⟩
private theorem k70 : e70.ok pool reps=true := by decide +kernel
def e71 : Entry := ⟨[514,520,528,544],[513,514,528,544],g5⟩
private theorem k71 : e71.ok pool reps=true := by decide +kernel
def e72 : Entry := ⟨[514,520,528,576],[513,514,544,576],g5⟩
private theorem k72 : e72.ok pool reps=true := by decide +kernel
def e73 : Entry := ⟨[514,520,528,640],[513,514,544,640],g5⟩
private theorem k73 : e73.ok pool reps=true := by decide +kernel
def e74 : Entry := ⟨[514,520,528,768],[513,514,544,640],g20⟩
private theorem k74 : e74.ok pool reps=true := by decide +kernel
def e75 : Entry := ⟨[514,520,544,576],[513,514,528,544],g16⟩
private theorem k75 : e75.ok pool reps=true := by decide +kernel
def e76 : Entry := ⟨[514,520,544,640],[513,514,528,640],g5⟩
private theorem k76 : e76.ok pool reps=true := by decide +kernel
def e77 : Entry := ⟨[514,520,544,768],[513,514,528,640],g20⟩
private theorem k77 : e77.ok pool reps=true := by decide +kernel
def e78 : Entry := ⟨[514,520,576,640],[513,514,544,640],g16⟩
private theorem k78 : e78.ok pool reps=true := by decide +kernel
def e79 : Entry := ⟨[514,520,576,768],[513,514,544,640],g21⟩
private theorem k79 : e79.ok pool reps=true := by decide +kernel
def t7 : List Entry := [e70,e71,e72,e73,e74,e75,e76,e77,e78,e79]
theorem A7 : ∀ e∈t7,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g2ok,List.forall_mem_cons.mpr ⟨g5ok,List.forall_mem_cons.mpr ⟨g5ok,List.forall_mem_cons.mpr ⟨g5ok,List.forall_mem_cons.mpr ⟨g20ok,List.forall_mem_cons.mpr ⟨g16ok,List.forall_mem_cons.mpr ⟨g5ok,List.forall_mem_cons.mpr ⟨g20ok,List.forall_mem_cons.mpr ⟨g16ok,List.forall_mem_cons.mpr ⟨g21ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K7 : ∀ e∈t7,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k70,List.forall_mem_cons.mpr ⟨k71,List.forall_mem_cons.mpr ⟨k72,List.forall_mem_cons.mpr ⟨k73,List.forall_mem_cons.mpr ⟨k74,List.forall_mem_cons.mpr ⟨k75,List.forall_mem_cons.mpr ⟨k76,List.forall_mem_cons.mpr ⟨k77,List.forall_mem_cons.mpr ⟨k78,List.forall_mem_cons.mpr ⟨k79,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitSix
