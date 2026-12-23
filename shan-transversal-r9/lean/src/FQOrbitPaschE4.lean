import FQOrbitPaschE3

set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace FQOrbitPasch
open ShanRankNineArithmetic.B51Geometry.FourSix ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
def e40 : Entry := ⟨[513,520,544,576],[513,514,528,576],g22⟩
private theorem k40 : e40.ok pool reps=true := by decide +kernel
def e41 : Entry := ⟨[513,520,544,640],[513,514,528,576],g23⟩
private theorem k41 : e41.ok pool reps=true := by decide +kernel
def e42 : Entry := ⟨[513,520,544,768],[513,514,528,576],g24⟩
private theorem k42 : e42.ok pool reps=true := by decide +kernel
def e43 : Entry := ⟨[513,520,576,640],[513,514,576,640],g5⟩
private theorem k43 : e43.ok pool reps=true := by decide +kernel
def e44 : Entry := ⟨[513,520,576,768],[513,514,576,640],g21⟩
private theorem k44 : e44.ok pool reps=true := by decide +kernel
def e45 : Entry := ⟨[513,520,640,768],[513,514,576,640],g25⟩
private theorem k45 : e45.ok pool reps=true := by decide +kernel
def e46 : Entry := ⟨[513,528,544,576],[513,514,528,576],g26⟩
private theorem k46 : e46.ok pool reps=true := by decide +kernel
def e47 : Entry := ⟨[513,528,544,640],[513,514,528,576],g27⟩
private theorem k47 : e47.ok pool reps=true := by decide +kernel
def e48 : Entry := ⟨[513,528,544,768],[513,514,528,576],g28⟩
private theorem k48 : e48.ok pool reps=true := by decide +kernel
def e49 : Entry := ⟨[513,528,576,640],[513,514,576,640],g11⟩
private theorem k49 : e49.ok pool reps=true := by decide +kernel
def t4 : List Entry := [e40,e41,e42,e43,e44,e45,e46,e47,e48,e49]
theorem A4 : ∀ e∈t4,(fun e:Entry=>e.act.ok canon pool 9) e=true := List.forall_mem_cons.mpr ⟨g22ok,List.forall_mem_cons.mpr ⟨g23ok,List.forall_mem_cons.mpr ⟨g24ok,List.forall_mem_cons.mpr ⟨g5ok,List.forall_mem_cons.mpr ⟨g21ok,List.forall_mem_cons.mpr ⟨g25ok,List.forall_mem_cons.mpr ⟨g26ok,List.forall_mem_cons.mpr ⟨g27ok,List.forall_mem_cons.mpr ⟨g28ok,List.forall_mem_cons.mpr ⟨g11ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem K4 : ∀ e∈t4,(fun e:Entry=>e.ok pool reps) e=true := List.forall_mem_cons.mpr ⟨k40,List.forall_mem_cons.mpr ⟨k41,List.forall_mem_cons.mpr ⟨k42,List.forall_mem_cons.mpr ⟨k43,List.forall_mem_cons.mpr ⟨k44,List.forall_mem_cons.mpr ⟨k45,List.forall_mem_cons.mpr ⟨k46,List.forall_mem_cons.mpr ⟨k47,List.forall_mem_cons.mpr ⟨k48,List.forall_mem_cons.mpr ⟨k49,by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end FQOrbitPasch
