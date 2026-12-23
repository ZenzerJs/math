import Fano2525Seven
import NF2Q9C14
import NF2Q65C17
import NF4Q9C35
import NF4Q65C39
import NF11Q9C10
import NF11Q65C17
import NF12Q9C26
import NF12Q65C35
import NF16Q9C23
import NF16Q65C27
import NF19Q9C20
import NF19Q65C24
import NF22Q9C13
import NF22Q65C14
namespace ShanDenseSearch.FanoOneMissing.Seven
open ShanDenseSemantics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
private theorem verified_for_fano2525 : Roster14 := by
  intro R hR c hc H coh hits sub
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hc with rfl|rfl
    · exact Fano2424.NF2Q9.excluded coh hits sub
    · exact Fano2424.NF2Q65.excluded coh hits sub
  · rcases hc with rfl|rfl
    · exact Fano2424.NF4Q9.excluded coh hits sub
    · exact Fano2424.NF4Q65.excluded coh hits sub
  · rcases hc with rfl|rfl
    · exact Fano2424.NF11Q9.excluded coh hits sub
    · exact Fano2424.NF11Q65.excluded coh hits sub
  · rcases hc with rfl|rfl
    · exact Fano2424.NF12Q9.excluded coh hits sub
    · exact Fano2424.NF12Q65.excluded coh hits sub
  · rcases hc with rfl|rfl
    · exact Fano2424.NF16Q9.excluded coh hits sub
    · exact Fano2424.NF16Q65.excluded coh hits sub
  · rcases hc with rfl|rfl
    · exact Fano2424.NF19Q9.excluded coh hits sub
    · exact Fano2424.NF19Q65.excluded coh hits sub
  · rcases hc with rfl|rfl
    · exact Fano2424.NF22Q9.excluded coh hits sub
    · exact Fano2424.NF22Q65.excluded coh hits sub
theorem fano2525_excluded {H E : List Mask} (h : FanoSemanticRow 25 2 5 H E) : False :=
  row2525_of_14 verified_for_fano2525 h
#print fano2525_excluded
#print axioms fano2525_excluded
end ShanDenseSearch.FanoOneMissing.Seven
