import FQOrbitSixE2

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitSix
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e30 : Entry := ⟨[513,516,544,576],[513,514,528,544],g9⟩
private theorem k30 : e30.ok pool reps=true := by decide +kernel
def e31 : Entry := ⟨[513,516,544,640],[513,514,528,640],g1⟩
private theorem k31 : e31.ok pool reps=true := by decide +kernel
def e32 : Entry := ⟨[513,516,544,768],[513,514,528,640],g12⟩
private theorem k32 : e32.ok pool reps=true := by decide +kernel
def e33 : Entry := ⟨[513,516,576,640],[513,514,544,640],g9⟩
private theorem k33 : e33.ok pool reps=true := by decide +kernel
def e34 : Entry := ⟨[513,516,576,768],[513,514,544,640],g11⟩
private theorem k34 : e34.ok pool reps=true := by decide +kernel
def e35 : Entry := ⟨[513,516,640,768],[513,514,640,768],g1⟩
private theorem k35 : e35.ok pool reps=true := by decide +kernel
def e36 : Entry := ⟨[513,520,528,544],[513,514,544,576],g6⟩
private theorem k36 : e36.ok pool reps=true := by decide +kernel
def e37 : Entry := ⟨[513,520,528,576],[513,514,528,544],g6⟩
private theorem k37 : e37.ok pool reps=true := by decide +kernel
def e38 : Entry := ⟨[513,520,528,640],[513,514,544,640],g6⟩
private theorem k38 : e38.ok pool reps=true := by decide +kernel
def e39 : Entry := ⟨[513,520,528,768],[513,514,544,640],g13⟩
private theorem k39 : e39.ok pool reps=true := by decide +kernel
def t3 : List Entry := [e30,e31,e32,e33,e34,e35,e36,e37,e38,e39]
theorem A3 : ∀ e∈t3,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g9ok,List.forall_mem_cons.mpr ⟨g1ok,List.forall_mem_cons.mpr ⟨g12ok,List.forall_mem_cons.mpr ⟨g9ok,List.forall_mem_cons.mpr ⟨g11ok,List.forall_mem_cons.mpr ⟨g1ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g6ok,List.forall_mem_cons.mpr ⟨g13ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K3 : ∀ e∈t3,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k30,List.forall_mem_cons.mpr ⟨k31,List.forall_mem_cons.mpr ⟨k32,List.forall_mem_cons.mpr ⟨k33,List.forall_mem_cons.mpr ⟨k34,List.forall_mem_cons.mpr ⟨k35,List.forall_mem_cons.mpr ⟨k36,List.forall_mem_cons.mpr ⟨k37,List.forall_mem_cons.mpr ⟨k38,List.forall_mem_cons.mpr ⟨k39,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitSix
