import PaschV16Conditional
import PaschV16Physical
import PaschU2OutsideCounts
import PaschU2Cap16

namespace ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
open ShanDenseSearch

theorem bb_u2_v16_excluded_of_certificate
    (cf : v16Certificate) {m w : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w 16 H D E) : False := by
  have hd := h.pureCount
  obtain rfl : D = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
  have hc := coherent_of_semantics h.triples h.linear h.noFour h.residue
  have contact (Z : List (Bool × Mask)) (hFit : Fits (paschSlots []) Z)
      (hP : (Z.map Prod.snd).Perm E) : 8 ≤ pCount Z false inLeft + pCount Z false inRight := by
    obtain ⟨hL,hR,_,_,_⟩ := Outside.outsideCounts hFit
      ((hP.append_left _).trans h.perm) h.nodup h.deg hc
    omega
  obtain ⟨left,right,cross,hL,hLn,hR,hRn,hC,hCn,hN,hM⟩ :=
    bb_u2_v16_four_four_eight_of_contact h contact
  have hs : (paschPartialSeed [] ++ left).Sublist (paschPartialSeed [] ++ left ++ right ++ cross) := by
    simp only [List.append_assoc]
    exact (List.sublist_append_left left (right ++ cross)).append_left (paschPartialSeed [])
  obtain ⟨f,r,hr,ha⟩ := OML.PaschLeftTransport.roles_coverage_verified hc hL hLn
    (hN.sublist hs) (fun t ht => hM t (hs.subset ht))
  exact exclude_v16_of_action h.triples h.linear h.noFour h.residue hr ha hR hRn hC hCn hN hM cf

theorem bb_u2_A_cap15_of_certificate
    (cf : v16Certificate) {m w v : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w v H D E) : v ≤ 15 := by
  have h16 := bb_u2_A_cap16 h
  by_cases hh : v ≤ 15
  · exact hh
  · have hv : v = 16 := by omega
    subst v
    exact False.elim (bb_u2_v16_excluded_of_certificate cf h)

def bbRestAfterU2Cap15 : List BBProfile :=
  bbRest.filter (fun p => decide (¬ (p.2.1 = 2 ∧ 15 < p.2.2.2)))

theorem bbRestAfterU2Cap15_exact :
    bbRestAfterU2Cap15 = [(24,2,3,15),
      (24,3,1,16),(24,3,2,15),(24,3,3,14),(25,3,2,16)] := by decide +kernel

theorem bb_rest12_of_five_of_certificate (cf : v16Certificate)
    (five : BBRows bbRestAfterU2Cap15) : BBRows bbRest := by
  intro m u w v hm H D E h
  by_cases hu : u = 2 ∧ 15 < v
  · obtain ⟨rfl,hv⟩ := hu
    have hb := bb_u2_A_cap15_of_certificate cf h
    omega
  · have hz : (m,u,w,v) ∈ bbRestAfterU2Cap15 := List.mem_filter.mpr ⟨hm,decide_eq_true hu⟩
    exact five _ _ _ _ hz _ _ _ h

#print axioms bb_u2_v16_excluded_of_certificate
#print axioms bb_rest12_of_five_of_certificate
end ShanDenseSemantics.Pasch25U2W0Audit.Next.V16
