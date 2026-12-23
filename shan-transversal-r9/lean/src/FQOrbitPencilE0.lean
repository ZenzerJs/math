import FQOrbitPencilG6

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e0 : Entry := ⟨[513,514,516,520],[513,514,516,520],g0⟩
private theorem k0 : e0.ok pool reps=true := by decide +kernel
def e1 : Entry := ⟨[513,514,516,528],[513,514,516,520],g1⟩
private theorem k1 : e1.ok pool reps=true := by decide +kernel
def e2 : Entry := ⟨[513,514,516,544],[513,514,516,520],g2⟩
private theorem k2 : e2.ok pool reps=true := by decide +kernel
def e3 : Entry := ⟨[513,514,516,576],[513,514,516,520],g3⟩
private theorem k3 : e3.ok pool reps=true := by decide +kernel
def e4 : Entry := ⟨[513,514,516,640],[513,514,516,520],g4⟩
private theorem k4 : e4.ok pool reps=true := by decide +kernel
def e5 : Entry := ⟨[513,514,516,768],[513,514,516,520],g5⟩
private theorem k5 : e5.ok pool reps=true := by decide +kernel
def e6 : Entry := ⟨[513,514,520,528],[513,514,516,520],g6⟩
private theorem k6 : e6.ok pool reps=true := by decide +kernel
def e7 : Entry := ⟨[513,514,520,544],[513,514,520,544],g0⟩
private theorem k7 : e7.ok pool reps=true := by decide +kernel
def e8 : Entry := ⟨[513,514,520,576],[513,514,520,544],g3⟩
private theorem k8 : e8.ok pool reps=true := by decide +kernel
def e9 : Entry := ⟨[513,514,520,640],[513,514,520,544],g4⟩
private theorem k9 : e9.ok pool reps=true := by decide +kernel
def t0 : List Entry := [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]
theorem A0 : ∀ e∈t0,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g0ok,List.forall_mem_cons.mpr ⟨g1ok,List.forall_mem_cons.mpr ⟨g2ok,List.forall_mem_cons.mpr ⟨g3ok,List.forall_mem_cons.mpr ⟨g4ok,List.forall_mem_cons.mpr ⟨g5ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g0ok,List.forall_mem_cons.mpr ⟨g3ok,List.forall_mem_cons.mpr ⟨g4ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K0 : ∀ e∈t0,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k0,List.forall_mem_cons.mpr ⟨k1,List.forall_mem_cons.mpr ⟨k2,List.forall_mem_cons.mpr ⟨k3,List.forall_mem_cons.mpr ⟨k4,List.forall_mem_cons.mpr ⟨k5,List.forall_mem_cons.mpr ⟨k6,List.forall_mem_cons.mpr ⟨k7,List.forall_mem_cons.mpr ⟨k8,List.forall_mem_cons.mpr ⟨k9,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPencil
