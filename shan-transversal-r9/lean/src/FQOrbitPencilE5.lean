import FQOrbitPencilE4

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e50 : Entry := ⟨[513,528,576,768],[513,514,520,544],g44⟩
private theorem k50 : e50.ok pool reps=true := by decide +kernel
def e51 : Entry := ⟨[513,528,640,768],[513,514,516,520],g45⟩
private theorem k51 : e51.ok pool reps=true := by decide +kernel
def e52 : Entry := ⟨[513,544,576,640],[513,514,516,520],g46⟩
private theorem k52 : e52.ok pool reps=true := by decide +kernel
def e53 : Entry := ⟨[513,544,576,768],[513,514,516,520],g47⟩
private theorem k53 : e53.ok pool reps=true := by decide +kernel
def e54 : Entry := ⟨[513,544,640,768],[513,514,516,520],g48⟩
private theorem k54 : e54.ok pool reps=true := by decide +kernel
def e55 : Entry := ⟨[513,576,640,768],[513,514,516,520],g49⟩
private theorem k55 : e55.ok pool reps=true := by decide +kernel
def e56 : Entry := ⟨[514,516,520,528],[514,516,520,528],g0⟩
private theorem k56 : e56.ok pool reps=true := by decide +kernel
def e57 : Entry := ⟨[514,516,520,544],[514,516,520,544],g0⟩
private theorem k57 : e57.ok pool reps=true := by decide +kernel
def e58 : Entry := ⟨[514,516,520,576],[514,516,520,544],g3⟩
private theorem k58 : e58.ok pool reps=true := by decide +kernel
def e59 : Entry := ⟨[514,516,520,640],[514,516,520,544],g4⟩
private theorem k59 : e59.ok pool reps=true := by decide +kernel
def t5 : List Entry := [e50,e51,e52,e53,e54,e55,e56,e57,e58,e59]
theorem A5 : ∀ e∈t5,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g44ok,List.forall_mem_cons.mpr ⟨g45ok,List.forall_mem_cons.mpr ⟨g46ok,List.forall_mem_cons.mpr ⟨g47ok,List.forall_mem_cons.mpr ⟨g48ok,List.forall_mem_cons.mpr ⟨g49ok,List.forall_mem_cons.mpr ⟨g0ok,List.forall_mem_cons.mpr ⟨g0ok,List.forall_mem_cons.mpr ⟨g3ok,List.forall_mem_cons.mpr ⟨g4ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K5 : ∀ e∈t5,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k50,List.forall_mem_cons.mpr ⟨k51,List.forall_mem_cons.mpr ⟨k52,List.forall_mem_cons.mpr ⟨k53,List.forall_mem_cons.mpr ⟨k54,List.forall_mem_cons.mpr ⟨k55,List.forall_mem_cons.mpr ⟨k56,List.forall_mem_cons.mpr ⟨k57,List.forall_mem_cons.mpr ⟨k58,List.forall_mem_cons.mpr ⟨k59,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPencil
