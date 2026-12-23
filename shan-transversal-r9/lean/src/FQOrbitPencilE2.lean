import FQOrbitPencilE1

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e20 : Entry := ⟨[513,514,640,768],[513,514,516,520],g15⟩
private theorem k20 : e20.ok pool reps=true := by decide +kernel
def e21 : Entry := ⟨[513,516,520,528],[513,514,516,520],g16⟩
private theorem k21 : e21.ok pool reps=true := by decide +kernel
def e22 : Entry := ⟨[513,516,520,544],[513,514,520,544],g16⟩
private theorem k22 : e22.ok pool reps=true := by decide +kernel
def e23 : Entry := ⟨[513,516,520,576],[513,514,520,544],g17⟩
private theorem k23 : e23.ok pool reps=true := by decide +kernel
def e24 : Entry := ⟨[513,516,520,640],[513,514,520,544],g18⟩
private theorem k24 : e24.ok pool reps=true := by decide +kernel
def e25 : Entry := ⟨[513,516,520,768],[513,514,520,544],g19⟩
private theorem k25 : e25.ok pool reps=true := by decide +kernel
def e26 : Entry := ⟨[513,516,528,544],[513,514,520,544],g20⟩
private theorem k26 : e26.ok pool reps=true := by decide +kernel
def e27 : Entry := ⟨[513,516,528,576],[513,514,520,544],g21⟩
private theorem k27 : e27.ok pool reps=true := by decide +kernel
def e28 : Entry := ⟨[513,516,528,640],[513,514,520,544],g22⟩
private theorem k28 : e28.ok pool reps=true := by decide +kernel
def e29 : Entry := ⟨[513,516,528,768],[513,514,520,544],g23⟩
private theorem k29 : e29.ok pool reps=true := by decide +kernel
def t2 : List Entry := [e20,e21,e22,e23,e24,e25,e26,e27,e28,e29]
theorem A2 : ∀ e∈t2,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g15ok,List.forall_mem_cons.mpr ⟨g16ok,List.forall_mem_cons.mpr ⟨g16ok,List.forall_mem_cons.mpr ⟨g17ok,List.forall_mem_cons.mpr ⟨g18ok,List.forall_mem_cons.mpr ⟨g19ok,List.forall_mem_cons.mpr ⟨g20ok,List.forall_mem_cons.mpr ⟨g21ok,List.forall_mem_cons.mpr ⟨g22ok,List.forall_mem_cons.mpr ⟨g23ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K2 : ∀ e∈t2,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k20,List.forall_mem_cons.mpr ⟨k21,List.forall_mem_cons.mpr ⟨k22,List.forall_mem_cons.mpr ⟨k23,List.forall_mem_cons.mpr ⟨k24,List.forall_mem_cons.mpr ⟨k25,List.forall_mem_cons.mpr ⟨k26,List.forall_mem_cons.mpr ⟨k27,List.forall_mem_cons.mpr ⟨k28,List.forall_mem_cons.mpr ⟨k29,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPencil
