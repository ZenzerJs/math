import M2523CoverBlock0
import M2523CoverBlock1
import M2523CoverBlock2
import M2523CoverBlock3
import M2523CoverBlock4
import M2523CoverBlock5
import M2523CoverBlock6
import M2523CoverBlock7
import M2523CoverBlock8
import M2523CoverBlock9
import M2523CoverBlock10
import M2523CoverBlock11
import M2523CoverBlock12
import M2523CoverBlock13
import M2523CoverBlock14
import M2523CoverBlock15
import M2523CoverBlock16
import M2523CoverBlock17
import M2523CoverBlock18
import M2523CoverBlock19
import M2523CoverBlock20
import M2523CoverBlock21
import M2523CoverBlock22
import M2523CoverBlock23
import M2523CoverBlock24
import M2523CoverBlock25
import M2523CoverBlock26
import M2523CoverBlock27
import M2523CoverBlock28
import M2523CoverBlock29
import M2523CoverBlock30
import M2523CoverBlock31
import M2523CoverBlock32
import M2523CoverBlock33
import M2523CoverBlock34
import M2523CoverBlock35
import M2523CoverBlock36
import M2523CoverBlock37
import M2523CoverBlock38
import M2523CoverBlock39
import M2523CoverBlock40
import M2523CoverBlock41
import M2523CoverBlock42
import M2523CoverBlock43
import M2523CoverBlock44
import M2523CoverBlock45
import M2523CoverBlock46
import M2523CoverBlock47
import M2523CoverBlock48
import M2523CoverBlock49
import M2523CoverBlock50
import M2523CoverBlock51
import M2523CoverBlock52
import M2523CoverBlock53
import M2523CoverBlock54
import M2523CoverBlock55
import M2523CoverBlock56
import M2523CoverBlock57
import M2523CoverBlock58
import M2523CoverBlock59
import M2523CoverBlock60
import M2523CoverBlock61
import M2523CoverBlock62
import M2523CoverBlock63
import M2523CoverBlock64
import M2523CoverBlock65
import M2523CoverBlock66
import M2523CoverBlock67
import M2523CoverBlock68
import M2523CoverBlock69
import M2523CoverBlock70
import M2523CoverBlock71
import M2523CoverBlock72
import M2523CoverBlock73
import M2523CoverBlock74
import M2523CoverBlock75
import M2523CoverBlock76
import M2523CoverBlock77
import M2523CoverBlock78
import M2523CoverBlock79
import M2523CoverBlock80
import M2523CoverBlock81
import M2523CoverBlock82
import M2523CoverBlock83
import M2523CoverBlock84
import M2523CoverBlock85
import M2523CoverBlock86
import M2523CoverBlock87
import M2523CoverBlock88
import M2523CoverBlock89
import M2523CoverBlock90
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
open M2425Census (PrefixCut run frontier frontier_run)
def blocks : List (List (Nat × Nat × List Mask)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40,block41,block42,block43,block44,block45,block46,block47,block48,block49,block50,block51,block52,block53,block54,block55,block56,block57,block58,block59,block60,block61,block62,block63,block64,block65,block66,block67,block68,block69,block70,block71,block72,block73,block74,block75,block76,block77,block78,block79,block80,block81,block82,block83,block84,block85,block86,block87,block88,block89,block90]
def start : PrefixCut := ⟨prefixSlotsFor 5 2,3,[]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 48000 in
theorem pin : frontier 4 start = blocks.flatten.map mkRecord := by decide +kernel
theorem full_cover : PrefixOrbitCover 5 2 3 reps := by
  intro W hW
  change W ∈ run start at hW
  rw [← frontier_run 4 start,pin] at hW
  obtain ⟨c,hc,hWc⟩ := List.mem_flatMap.mp hW
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  obtain ⟨B,hB,hqB⟩ := List.mem_flatten.mp hq
  have hw : W ∈ B.flatMap (fun r => run (mkRecord r)) := List.mem_flatMap.mpr ⟨q,hqB,hWc⟩
  simp only [blocks,List.mem_cons,List.mem_nil_iff,or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coverB0 hw
  · exact coverB1 hw
  · exact coverB2 hw
  · exact coverB3 hw
  · exact coverB4 hw
  · exact coverB5 hw
  · exact coverB6 hw
  · exact coverB7 hw
  · exact coverB8 hw
  · exact coverB9 hw
  · exact coverB10 hw
  · exact coverB11 hw
  · exact coverB12 hw
  · exact coverB13 hw
  · exact coverB14 hw
  · exact coverB15 hw
  · exact coverB16 hw
  · exact coverB17 hw
  · exact coverB18 hw
  · exact coverB19 hw
  · exact coverB20 hw
  · exact coverB21 hw
  · exact coverB22 hw
  · exact coverB23 hw
  · exact coverB24 hw
  · exact coverB25 hw
  · exact coverB26 hw
  · exact coverB27 hw
  · exact coverB28 hw
  · exact coverB29 hw
  · exact coverB30 hw
  · exact coverB31 hw
  · exact coverB32 hw
  · exact coverB33 hw
  · exact coverB34 hw
  · exact coverB35 hw
  · exact coverB36 hw
  · exact coverB37 hw
  · exact coverB38 hw
  · exact coverB39 hw
  · exact coverB40 hw
  · exact coverB41 hw
  · exact coverB42 hw
  · exact coverB43 hw
  · exact coverB44 hw
  · exact coverB45 hw
  · exact coverB46 hw
  · exact coverB47 hw
  · exact coverB48 hw
  · exact coverB49 hw
  · exact coverB50 hw
  · exact coverB51 hw
  · exact coverB52 hw
  · exact coverB53 hw
  · exact coverB54 hw
  · exact coverB55 hw
  · exact coverB56 hw
  · exact coverB57 hw
  · exact coverB58 hw
  · exact coverB59 hw
  · exact coverB60 hw
  · exact coverB61 hw
  · exact coverB62 hw
  · exact coverB63 hw
  · exact coverB64 hw
  · exact coverB65 hw
  · exact coverB66 hw
  · exact coverB67 hw
  · exact coverB68 hw
  · exact coverB69 hw
  · exact coverB70 hw
  · exact coverB71 hw
  · exact coverB72 hw
  · exact coverB73 hw
  · exact coverB74 hw
  · exact coverB75 hw
  · exact coverB76 hw
  · exact coverB77 hw
  · exact coverB78 hw
  · exact coverB79 hw
  · exact coverB80 hw
  · exact coverB81 hw
  · exact coverB82 hw
  · exact coverB83 hw
  · exact coverB84 hw
  · exact coverB85 hw
  · exact coverB86 hw
  · exact coverB87 hw
  · exact coverB88 hw
  · exact coverB89 hw
  · exact coverB90 hw
#print axioms full_cover
end ShanDenseSemantics.FanoMinus.M2523
