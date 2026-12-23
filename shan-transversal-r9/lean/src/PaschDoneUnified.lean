import BBDense14Witness
import PJ24U3W0_ShanDensePasch24U3W0Top
import PJ24U4W0_ShanDensePaschProfile24U4W0Verified62
import PJ24U4W1_ShanDensePaschProfile24U4W1Verified62
import PJ24U4W2_ShanDensePasch24U4W2Top
import PJ24U4W3_ShanDensePasch24U4W3Top
import PJ24U5W2_ShanDensePaschProfile24U5W2Verified62
import PJ24U5W3_ShanDensePaschProfile24U5W3Verified62
import PJ25U3W0_ShanDensePasch25U3W0Verified62
import PJ25U3W1_ShanDensePasch25U3W1Top
import PJ25U3W3_ShanDensePasch25U3W3ProfileTop
import PJ25U4W1_ShanDensePaschProfile25U4W1Verified62
import PJ25U4W2_ShanDensePasch25U4W2Top
import PJ25U4W3_ShanDensePasch25U4W3Top
import PJ25U5W3_ShanDensePaschProfile25U5W3Verified62
namespace ShanDenseSemantics.PaschRowsRestJoin
open ShanDenseSearch
theorem done_all : BBRows bbDone := by
  intro m u w v hm H D E h
  simp only [bbDone,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact PJ24U3W0.PaschCompletion.profile24_u3_w0 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ24U4W0.PaschCompletion.profile24_u4_w0 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ24U4W1.PaschCompletion.profile24_u4_w1 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ24U4W2.PaschCompletion.profile24_u4_w2 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ24U4W3.PaschCompletion.profile24_u4_w3 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ24U5W2.PaschCompletion.profile24_u5_w2 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ24U5W3.PaschCompletion.profile24_u5_w3 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ25U3W0.PaschCompletion.profile25_u3_w0 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ25U3W1.PaschCompletion.profile25_u3_w1 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ25U3W3.PaschCompletion.profile25_u3_w3 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ25U4W1.PaschCompletion.profile25_u4_w1 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ25U4W2.PaschCompletion.profile25_u4_w2 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ25U4W3.PaschCompletion.profile25_u4_w3 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
  · exact PJ25U5W3.PaschCompletion.profile25_u5_w3 ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩ h.dSub (by have := h.pureCount; omega) h.countF h.countA
#print axioms done_all
end ShanDenseSemantics.PaschRowsRestJoin
