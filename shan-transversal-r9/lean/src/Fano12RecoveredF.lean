import Fano12RecoveredBase
import RecoveredF12Table0
import RecoveredF12Table10
import RecoveredF12Table20
import RecoveredF12Table30
import RecoveredF12Table40
import RecoveredF12Table50
import RecoveredF12Table60
import RecoveredF12Table70
import RecoveredF12Table80
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
theorem Fmoves : fMaps.toList.all (fun p=>moveOK p && fixOK aAxes p)=true := by
  have hh := fCheck
  unfold check at hh
  exact ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp hh).1)).1)).1)
theorem Fwit : (List.zipWith (witness fMaps FR fAxes) (choose 6 fAxes) FW).all id=true := by
  rw [zip12,List.all_map]
  change (F12tbl0 ++ F12tbl10 ++ F12tbl20 ++ F12tbl30 ++ F12tbl40 ++ F12tbl50 ++ F12tbl60 ++ F12tbl70 ++ F12tbl80).all _=true
  simp only [List.all_append,Function.comp_def,id_eq,F12wit0,F12wit10,F12wit20,F12wit30,F12wit40,F12wit50,F12wit60,F12wit70,F12wit80,Bool.and_self]

theorem Fcheck : check fMaps FR fAxes aAxes 6 FW=true := by
  unfold check
  dsimp only
  rw [Fmoves,Fwit]
  decide +kernel

end ShanDenseSearch.Fano12
