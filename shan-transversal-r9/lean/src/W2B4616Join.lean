import W2BLeaf0
import W2BLeaf1
import W2BLeaf2
import W2BLeaf3
import W2BLeaf4
import W2BLeaf5
import W2BLeaf6
import W2BLeaf7
import W2BLeaf8
import W2BLeaf9
namespace ShanDenseSemantics.PaschW2B4616
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree PaschDegreeCut
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def endq : WTree := .shortage 0
theorem endqok : check [193] 16 endq pre [8225,4129,545,289,8209,4113,529,273,8201,265] = true := by decide +kernel
def r9 : WTree := .split 8225 t9x endq
theorem r9ok : check [193] 16 r9 pre [4129,545,289,8209,4113,529,273,8201,265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t9xok⟩,endqok⟩
def r8 : WTree := .split 4129 t8x r9
theorem r8ok : check [193] 16 r8 pre [545,289,8209,4113,529,273,8201,265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t8xok⟩,r9ok⟩
def r7 : WTree := .split 545 t7x r8
theorem r7ok : check [193] 16 r7 pre [289,8209,4113,529,273,8201,265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t7xok⟩,r8ok⟩
def r6 : WTree := .split 289 t6x r7
theorem r6ok : check [193] 16 r6 pre [8209,4113,529,273,8201,265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t6xok⟩,r7ok⟩
def r5 : WTree := .split 8209 t5x r6
theorem r5ok : check [193] 16 r5 pre [4113,529,273,8201,265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t5xok⟩,r6ok⟩
def r4 : WTree := .split 4113 t4x r5
theorem r4ok : check [193] 16 r4 pre [529,273,8201,265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t4xok⟩,r5ok⟩
def r3 : WTree := .split 529 t3x r4
theorem r3ok : check [193] 16 r3 pre [273,8201,265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t3xok⟩,r4ok⟩
def r2 : WTree := .split 273 t2x r3
theorem r2ok : check [193] 16 r2 pre [8201,265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t2xok⟩,r3ok⟩
def r1 : WTree := .split 8201 t1x r2
theorem r1ok : check [193] 16 r1 pre [265] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t1xok⟩,r2ok⟩
def r0 : WTree := .split 265 t0x r1
theorem r0ok : check [193] 16 r0 pre [] = true := Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide +kernel,t0xok⟩,r1ok⟩
theorem exclude16 {m v : Nat} {H E : List Mask}
    (h : BBPhysical m 3 2 v H [193] E) (hv : 16 ≤ v)
    (he : (E.filter (hasTwoOn paschF)).Perm [3073,4616]) : False :=
  with_exactF h hv he (by decide +kernel) r0ok
#print axioms exclude16
end ShanDenseSemantics.PaschW2B4616
