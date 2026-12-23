import FQOrbitPencilE0

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPencil
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e10 : Entry := ⟨[513,514,520,768],[513,514,520,544],g5⟩
private theorem k10 : e10.ok pool reps=true := by decide +kernel
def e11 : Entry := ⟨[513,514,528,544],[513,514,520,544],g1⟩
private theorem k11 : e11.ok pool reps=true := by decide +kernel
def e12 : Entry := ⟨[513,514,528,576],[513,514,520,544],g7⟩
private theorem k12 : e12.ok pool reps=true := by decide +kernel
def e13 : Entry := ⟨[513,514,528,640],[513,514,520,544],g8⟩
private theorem k13 : e13.ok pool reps=true := by decide +kernel
def e14 : Entry := ⟨[513,514,528,768],[513,514,520,544],g9⟩
private theorem k14 : e14.ok pool reps=true := by decide +kernel
def e15 : Entry := ⟨[513,514,544,576],[513,514,516,520],g10⟩
private theorem k15 : e15.ok pool reps=true := by decide +kernel
def e16 : Entry := ⟨[513,514,544,640],[513,514,520,544],g11⟩
private theorem k16 : e16.ok pool reps=true := by decide +kernel
def e17 : Entry := ⟨[513,514,544,768],[513,514,520,544],g12⟩
private theorem k17 : e17.ok pool reps=true := by decide +kernel
def e18 : Entry := ⟨[513,514,576,640],[513,514,520,544],g13⟩
private theorem k18 : e18.ok pool reps=true := by decide +kernel
def e19 : Entry := ⟨[513,514,576,768],[513,514,520,544],g14⟩
private theorem k19 : e19.ok pool reps=true := by decide +kernel
def t1 : List Entry := [e10,e11,e12,e13,e14,e15,e16,e17,e18,e19]
theorem A1 : ∀ e∈t1,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g5ok,List.forall_mem_cons.mpr ⟨g1ok,List.forall_mem_cons.mpr ⟨g7ok,List.forall_mem_cons.mpr ⟨g8ok,List.forall_mem_cons.mpr ⟨g9ok,List.forall_mem_cons.mpr ⟨g10ok,List.forall_mem_cons.mpr ⟨g11ok,List.forall_mem_cons.mpr ⟨g12ok,List.forall_mem_cons.mpr ⟨g13ok,List.forall_mem_cons.mpr ⟨g14ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K1 : ∀ e∈t1,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k10,List.forall_mem_cons.mpr ⟨k11,List.forall_mem_cons.mpr ⟨k12,List.forall_mem_cons.mpr ⟨k13,List.forall_mem_cons.mpr ⟨k14,List.forall_mem_cons.mpr ⟨k15,List.forall_mem_cons.mpr ⟨k16,List.forall_mem_cons.mpr ⟨k17,List.forall_mem_cons.mpr ⟨k18,List.forall_mem_cons.mpr ⟨k19,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPencil
