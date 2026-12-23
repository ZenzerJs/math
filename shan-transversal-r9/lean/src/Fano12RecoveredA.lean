import Fano12RecoveredBase
import RecoveredA12Map0
import RecoveredA12Map4
import RecoveredA12Map8
import RecoveredA12Map12
import RecoveredA12Map16
import RecoveredA12Table0
import RecoveredA12Table10
import RecoveredA12Table20
import RecoveredA12Table30
import RecoveredA12Table40
import RecoveredA12Table50
import RecoveredA12Table60
import RecoveredA12Table70
import RecoveredA12Table80
import RecoveredA12Table90
import RecoveredA12Table100
import RecoveredA12Table110
import RecoveredA12Table120
import RecoveredA12Table130
import RecoveredA12Table140
import RecoveredA12Table150
import RecoveredA12Table160
import RecoveredA12Table170
import RecoveredA12Table180
import RecoveredA12Table190
import RecoveredA12Table200
import RecoveredA12Table210
import RecoveredA12Table220
import RecoveredA12Table230
import RecoveredA12Table240
import RecoveredA12Table250
import RecoveredA12Table260
import RecoveredA12Table270
import RecoveredA12Table280
import RecoveredA12Table290
import RecoveredA12Table300
import RecoveredA12Table310
import RecoveredA12Table320
import RecoveredA12Table330
import RecoveredA12Table340
import RecoveredA12Table350
import RecoveredA12Table360
import RecoveredA12Table370
import RecoveredA12Table380
import RecoveredA12Table390
import RecoveredA12Table400
import RecoveredA12Table410
import RecoveredA12Table420
import RecoveredA12Table430
import RecoveredA12Table440
import RecoveredA12Table450
namespace ShanDenseSearch.Fano12
open ShanDenseSemantics Fano13
open Fano2423Orbit (seed)
set_option maxHeartbeats 0
set_option maxRecDepth 25000
theorem Amoves : AM.toList.all (fun p=>moveOK p && fixOK fAxes p)=true := by
  change (aMaps.toList ++ a12mv0 ++ a12mv4 ++ a12mv8 ++ a12mv12 ++ a12mv16).all _=true
  simp only [List.all_append,moves_pass,a12map0,a12map4,a12map8,a12map12,a12map16,Bool.and_self]
theorem Awit : (List.zipWith (witness AM AR aAxes) (choose 12 aAxes) AW).all id=true := by
  rw [zip12,List.all_map]
  change (A12tbl0 ++ A12tbl10 ++ A12tbl20 ++ A12tbl30 ++ A12tbl40 ++ A12tbl50 ++ A12tbl60 ++ A12tbl70 ++ A12tbl80 ++ A12tbl90 ++ A12tbl100 ++ A12tbl110 ++ A12tbl120 ++ A12tbl130 ++ A12tbl140 ++ A12tbl150 ++ A12tbl160 ++ A12tbl170 ++ A12tbl180 ++ A12tbl190 ++ A12tbl200 ++ A12tbl210 ++ A12tbl220 ++ A12tbl230 ++ A12tbl240 ++ A12tbl250 ++ A12tbl260 ++ A12tbl270 ++ A12tbl280 ++ A12tbl290 ++ A12tbl300 ++ A12tbl310 ++ A12tbl320 ++ A12tbl330 ++ A12tbl340 ++ A12tbl350 ++ A12tbl360 ++ A12tbl370 ++ A12tbl380 ++ A12tbl390 ++ A12tbl400 ++ A12tbl410 ++ A12tbl420 ++ A12tbl430 ++ A12tbl440 ++ A12tbl450).all _=true
  simp only [List.all_append,Function.comp_def,id_eq,A12wit0,A12wit10,A12wit20,A12wit30,A12wit40,A12wit50,A12wit60,A12wit70,A12wit80,A12wit90,A12wit100,A12wit110,A12wit120,A12wit130,A12wit140,A12wit150,A12wit160,A12wit170,A12wit180,A12wit190,A12wit200,A12wit210,A12wit220,A12wit230,A12wit240,A12wit250,A12wit260,A12wit270,A12wit280,A12wit290,A12wit300,A12wit310,A12wit320,A12wit330,A12wit340,A12wit350,A12wit360,A12wit370,A12wit380,A12wit390,A12wit400,A12wit410,A12wit420,A12wit430,A12wit440,A12wit450,Bool.and_self]

theorem Acheck : check AM AR aAxes fAxes 12 AW=true := by
  unfold check
  dsimp only
  rw [Amoves,Awit]
  decide +kernel

end ShanDenseSearch.Fano12
