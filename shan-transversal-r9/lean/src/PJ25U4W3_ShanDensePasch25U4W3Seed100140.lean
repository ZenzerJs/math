import PJ25U4W3_ShanDensePasch25U4W3Seed100140Numbers

namespace ShanDenseSemantics.PJ25U4W3
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)

def p25U4W3_100140Reps : List (List Mask) := [[3073,4609,8449],[3073,4609,8450],[3073,4609,8452],[3073,4609,8456],[3073,4609,8464],[3073,4610,8452],[3073,4610,8456],[3073,4610,8464],[3073,4612,8452],[3073,4612,8456],[3073,4612,8464],[3073,4616,8456],[3073,4616,8464],[3073,4616,8480],[3073,4624,8464],[3076,4612,8452],[3076,4612,8456],[3076,4612,8464],[3076,4616,8456],[3076,4616,8464],[3076,4616,8480],[3076,4624,8464],[3080,4616,8456],[3080,4616,8464],[3080,4616,8480],[3080,4624,8464],[3080,4624,8480],[3088,4624,8464]]
def p25U4W3_100140Witness : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (4,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (6,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (7,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (6,[0,1,2,5,4,3,7,6,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (8,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (9,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (10,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (9,[0,1,2,5,4,3,7,6,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (9,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (11,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (13,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (4,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (10,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (14,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (3,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (6,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (9,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (13,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[0,1,2,5,4,3,7,6,10,9,8,13,12,11]),
  (11,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (7,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (1,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (0,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (4,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[1,0,2,5,4,3,7,6,9,10,8,13,11,12]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (8,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (9,[1,0,2,3,4,5,6,7,10,9,8,13,12,11]),
  (10,[1,0,2,3,4,5,6,7,10,9,8,13,12,11]),
  (9,[1,0,2,5,4,3,7,6,10,9,8,13,12,11]),
  (6,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (3,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (9,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (11,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[1,0,2,3,4,5,6,7,10,9,8,13,12,11]),
  (13,[1,0,2,3,4,5,6,7,10,9,8,13,12,11]),
  (7,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (4,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (10,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (14,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[1,0,2,5,4,3,7,6,10,8,9,12,13,11]),
  (6,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (3,[1,0,2,5,4,3,7,6,9,8,10,11,13,12]),
  (9,[1,0,2,5,4,3,7,6,10,8,9,12,13,11]),
  (13,[1,0,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[1,0,2,5,4,3,7,6,10,9,8,13,12,11]),
  (11,[1,0,2,5,4,3,7,6,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (8,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (9,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (10,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (9,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (9,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (10,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (9,[1,0,2,5,4,3,7,6,9,10,8,13,11,12]),
  (8,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (15,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (16,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (17,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (16,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (9,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (9,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (16,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (18,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (19,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (20,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (10,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (10,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (17,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (19,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (21,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (19,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (9,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (9,[1,0,2,5,4,3,7,6,9,8,10,11,13,12]),
  (16,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (20,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (19,[0,1,2,5,4,3,7,6,10,9,8,13,12,11]),
  (18,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (9,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (11,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (13,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (3,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (11,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (13,[1,0,2,3,4,5,6,7,9,10,8,13,11,12]),
  (9,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (16,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (18,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (19,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (20,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (11,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (11,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (18,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (22,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (23,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (24,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (12,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (12,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (19,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (23,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (25,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (26,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (13,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (13,[1,0,2,3,4,5,6,7,9,8,10,11,13,12]),
  (20,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (24,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (26,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (24,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (10,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (14,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (7,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (10,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (14,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[1,0,2,5,4,3,7,6,8,10,9,12,11,13]),
  (10,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (10,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (17,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (19,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (21,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (19,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (12,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (12,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (19,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (23,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (25,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (26,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (14,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (14,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (21,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (25,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (27,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (25,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (12,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (12,[1,0,2,5,4,3,7,6,8,9,10,11,12,13]),
  (19,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (26,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (25,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (23,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (3,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (6,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (9,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (13,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (11,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (6,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (3,[1,0,2,5,4,3,7,6,8,9,10,11,12,13]),
  (9,[1,0,2,5,4,3,7,6,8,10,9,12,11,13]),
  (13,[1,0,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[1,0,2,5,4,3,7,6,9,10,8,13,11,12]),
  (11,[1,0,2,5,4,3,7,6,8,10,9,12,11,13]),
  (9,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (9,[1,0,2,5,4,3,7,6,8,9,10,11,12,13]),
  (16,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (20,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (19,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (18,[0,1,2,5,4,3,7,6,8,10,9,12,11,13]),
  (13,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (13,[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),
  (20,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (24,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (26,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (24,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (12,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (12,[1,0,2,5,4,3,7,6,9,8,10,11,13,12]),
  (19,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (26,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (25,[0,1,2,5,4,3,7,6,10,8,9,12,13,11]),
  (23,[0,1,2,5,4,3,7,6,9,8,10,11,13,12]),
  (11,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (11,[1,0,2,5,4,3,7,6,8,9,10,11,12,13]),
  (18,[0,1,2,5,4,3,7,6,8,9,10,11,12,13]),
  (24,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (23,[0,1,2,5,4,3,7,6,9,10,8,13,11,12]),
  (22,[0,1,2,5,4,3,7,6,8,9,10,11,12,13])
]
def p25U4W3_100140Bits : List Bool :=
  (p25F3Prefixes [100,140]).zipWith (p25F3SymCheck [100,140] p25U4W3_100140Reps) p25U4W3_100140Witness
theorem p25U4W3_100140PrefixCount : (p25F3Prefixes [100,140]).length = 216 := by decide +kernel
theorem p25U4W3_100140Len : (p25F3Prefixes [100,140]).length = p25U4W3_100140Witness.length := by decide +kernel
private theorem p25U4W3_100140Bound : p25U4W3_100140Bits.length ≤ 35*7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_100140Chunk0 : ((p25U4W3_100140Bits.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_100140Chunk1 : ((p25U4W3_100140Bits.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_100140Chunk2 : ((p25U4W3_100140Bits.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_100140Chunk3 : ((p25U4W3_100140Bits.drop (35*3)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_100140Chunk4 : ((p25U4W3_100140Bits.drop (35*4)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_100140Chunk5 : ((p25U4W3_100140Bits.drop (35*5)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_100140Chunk6 : ((p25U4W3_100140Bits.drop (35*6)).take 35).all id = true := by decide +kernel
theorem p25U4W3_100140Checked : p25U4W3_100140Bits.all id = true := by
  apply all_from_35_chunks p25U4W3_100140Bits 7 p25U4W3_100140Bound
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U4W3_100140Chunk0
  · exact p25U4W3_100140Chunk1
  · exact p25U4W3_100140Chunk2
  · exact p25U4W3_100140Chunk3
  · exact p25U4W3_100140Chunk4
  · exact p25U4W3_100140Chunk5
  · exact p25U4W3_100140Chunk6

private def p25U4W3_100140Hard : List (List Mask) := [[3076,4612,8456],[3076,4616,8480]]
private def p25U4W3_100140Ban (X : List Mask) : List Mask :=
  if X=[3076,4612,8456] then [385,641,1153,2177,4225,8321,386,642,1154,2178,4226,8322] else [273,529,1041,2065,4113,8209,274,530,1042,2066,4114,8210]
private def p25U4W3_100140AReps (X : List Mask) : List Mask :=
  if X=[3076,4612,8456] then [385,641] else [273,1041]

private def p25U4W3_100140Stock (X : List Mask) : List Slot :=
  (slotFamily (p24U5Old [100,140] X) paschA paschF).map
    (fun (k,o) => (k,o.filter (admissible 4 (p24U5Old [100,140] X))))

private theorem p25U4W3_100140TwoSlotCap {X : List Mask} (hQ : X ∈ p25U4W3_100140Hard) :
    sCount ((p25U4W3_100140Stock X).map (fun (k,o) => (k,o.filter fun t => !(p25U4W3_100140Ban X).contains t)))
      false (fun _ => true) = 13 := by
  simp only [p25U4W3_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl <;> decide +kernel

/-- The two displayed slots cannot both be omitted: that leaves only thirteen actual A choices. -/
private theorem p25U4W3_100140TwoSlots {H E X : List Mask} (h : PaschCompletion H [100,140] E)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hX : X ⊆ E) (hx : X.Nodup) (hQ : X ∈ p25U4W3_100140Hard)
    (hX0 : X.countP (fun t => hasTwoOn paschF t == false) = 0) :
    ∃ a ∈ E, a ∈ p25U4W3_100140Ban X := by
  obtain ⟨hn,htr,hlin,hno,hcap,hdeg,hp,hA,hF⟩ := h
  let Y := E.filter (fun t => !X.contains t)
  have hPE : (X ++ Y).Perm E := p24U5_prefix_perm ((List.nodup_append.mp (hp.symm.nodup hn)).2.1) hx hX
  have hP : (p24U5Old [100,140] X ++ Y).Perm H := by
    simpa only [p24U5Old,List.append_assoc] using (hPE.append_left (paschPartialSeed [100,140])).trans hp
  have hN := hP.symm.nodup hn
  obtain ⟨_,hYN,hse⟩ := List.nodup_append.mp hN
  have hCover : ∀ i < 14, i ∈ paschA ∨ i ∈ paschF := by
    intro i hi
    by_cases h : i < 8
    · exact .inl (mem_paschA.mpr h)
    · exact .inr (mem_paschF.mpr ⟨by omega,hi⟩)
  have hSep : ∀ i ∈ paschA, i ∉ paschF := fun i h1 h2 =>
    Nat.not_le_of_lt (mem_paschA.mp h1) (mem_paschF.mp h2).1
  obtain ⟨Z,hFit,hPerm,hCounts⟩ := mixedFits_partition hCover
    (fun i h => Nat.lt_trans (mem_paschA.mp h) (by decide))
    (fun i h => (mem_paschF.mp h).2) hSep hYN
    (fun t ht => hP.mem_iff.mp (List.mem_append_right _ ht))
    (fun t ht => hP.mem_iff.mp (List.mem_append_left _ ht))
    (fun t ht hS => hse t hS t ht rfl) htr hlin
    (fun t ht pp => List.mem_append_left _ (hA t ht pp))
    (fun t ht pp => List.mem_append_left _ (hF t ht pp))
  have hPH := (hPerm.append_left (p24U5Old [100,140] X)).trans hP

  have hadm (z : Bool × Mask) (hz : z ∈ Z) :
      admissible 4 (p24U5Old [100,140] X) z.2 = true :=
    extension_admissible_of_full (coherent_of_semantics htr hlin hno hcap)
      (fun _ ht => hPH.mem_iff.mp ht) (hPH.symm.nodup hn)
      (List.mem_map.mpr ⟨z,hz,rfl⟩)
  have hFits : Fits (p25U4W3_100140Stock X) Z :=
    hFit.filters (admissible 4 (p24U5Old [100,140] X)) hadm
  have hCt := hPE.countP_eq (fun t => hasTwoOn paschF t == false)
  rw [List.countP_append,hX0,hv] at hCt
  have hY14 : Y.countP (fun t => hasTwoOn paschF t == false) = 14 := by omega
  by_cases hs : ∃ a ∈ E, a ∈ p25U4W3_100140Ban X
  · exact hs
  · exfalso
    have hClean : ∀ z ∈ Z, (!(p25U4W3_100140Ban X).contains z.2) = true := by
      intro z hz
      have hYz := hPerm.mem_iff.mp (List.mem_map.mpr ⟨z,hz,rfl⟩)
      have hEz := (List.mem_filter.mp hYz).1
      have hnB : z.2 ∉ p25U4W3_100140Ban X := fun ht => hs ⟨z.2,hEz,ht⟩
      simpa using hnB
    have hCount := fits_count (hFits.filters (fun t => !(p25U4W3_100140Ban X).contains t) hClean)
      false (fun _ => true)
    rw [p25U4W3_100140TwoSlotCap hQ,hCounts false,hY14] at hCount
    omega



private theorem p25U4W3_100140Pack {X : List Mask} {z t : Mask} (g : List Label)
    (hn : g.Nodup) (hl : g.length = 14)
    (hSeed : ((paschPartialSeed [100,140]).map (renameMask (rowPerm g))).isPerm (paschPartialSeed [100,140]) = true)
    (hX : (X.map (renameMask (rowPerm g))).isPerm X = true)
    (hSide : (List.finRange 14).all (fun p => decide ((rowPerm g p).val < 8 ↔ p.val < 8)) = true)
    (ha : renameMask (rowPerm g) z = t) :
    ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,140]).map (renameMask f)).Perm (paschPartialSeed [100,140]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f z = t := by
  obtain ⟨hi,hs⟩ := rowPerm_bijection hl hn
  exact ⟨rowPerm g,hi,hs,List.isPerm_iff.mp hSeed,List.isPerm_iff.mp hX,fun p =>
    of_decide_eq_true (List.all_eq_true.mp hSide p (List.mem_finRange p)),ha⟩

private theorem p25U4W3_100140ColorCover {X : List Mask} {a : Mask}
    (hQ : X ∈ p25U4W3_100140Hard) (ha : a ∈ p25U4W3_100140Ban X) :
    ∃ t ∈ p25U4W3_100140AReps X, ∃ f : Label → Label, Function.Injective f ∧ Function.Surjective f ∧
      ((paschPartialSeed [100,140]).map (renameMask f)).Perm (paschPartialSeed [100,140]) ∧
      (X.map (renameMask f)).Perm X ∧
      (∀ p : Label, (f p).val < 8 ↔ p.val < 8) ∧ renameMask f a = t := by
  simp only [p25U4W3_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl
  · change a ∈ ([385,641,1153,2177,4225,8321,386,642,1154,2178,4226,8322] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨385,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨641,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨641,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨641,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨641,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨385,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨385,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨641,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨641,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,8,10,9,12,11,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨641,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,8,11,12,9,10,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨641,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨385,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · change a ∈ ([273,529,1041,2065,4113,8209,274,530,1042,2066,4114,8210] : List Mask) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨273,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,5,4,3,7,6,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1041,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1041,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,5,4,3,7,6,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [0,1,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,5,4,3,7,6,9,8,10,11,13,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1041,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,8,9,10,11,12,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨1041,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,8,12,11,10,9,13] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,5,4,3,7,6,9,13,11,10,8,12] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · refine ⟨273,by decide +kernel,?_⟩
      exact p25U4W3_100140Pack [1,0,2,3,4,5,6,7,13,9,11,10,12,8] (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem p25U4W3_100140Finish {H E R : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hN : R.Nodup) (hSub : R ⊆ E) (hT : R.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hBad : quickRun 4 (p24U5Old [100,140] R) (slotFamily (p24U5Old [100,140] R) paschA paschF)
      0 (14 - R.countP (fun t => hasTwoOn paschF t == false)) = false) : False := by
  have hr := (h.p24U5_prefix hN hSub).1
  rw [hw,hv,hT] at hr
  exact Bool.noConfusion (hr.symm.trans hBad)

private theorem p25U4W3_100140FinishPair {H E X : List Mask} {a : Mask}
    (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hSub : (X ++ [a]) ⊆ E) (hQ : X ∈ p25U4W3_100140Hard)
    (hA : a ∈ p25U4W3_100140AReps X) : False := by
  simp only [p25U4W3_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl
  · change a ∈ ([385,641] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p25U4W3_100140Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W3_100140_rescue_3076_4612_8456_385
    · exact p25U4W3_100140Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W3_100140_rescue_3076_4612_8456_641
  · change a ∈ ([273,1041] : List Mask) at hA
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl|rfl
    · exact p25U4W3_100140Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W3_100140_rescue_3076_4616_8480_273
    · exact p25U4W3_100140Finish h hw hv (by decide +kernel) hSub (by decide +kernel)
        p25U4W3_100140_rescue_3076_4616_8480_1041

private theorem p25U4W3_100140KillHard {H E X : List Mask} (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14)
    (hX : X ⊆ E) (hQ : X ∈ p25U4W3_100140Hard) : False := by
  have hx : X.Nodup := by
    simp only [p25U4W3_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl <;> decide +kernel
  have h0 : X.countP (fun t => hasTwoOn paschF t == false) = 0 := by
    simp only [p25U4W3_100140Hard,List.mem_cons,List.not_mem_nil,or_false] at hQ
    rcases hQ with rfl|rfl <;> decide +kernel
  obtain ⟨a,ha,hBan⟩ := p25U4W3_100140TwoSlots h hv hX hx hQ h0
  obtain ⟨m,hm,f,hi,hs,hSeed,hMap,side,hFA⟩ := p25U4W3_100140ColorCover hQ hBan
  let E' := E.map (renameMask f)
  have hNew : PaschCompletion (H.map (renameMask f)) [100,140] E' :=
    h.renameSeed hi hs hSeed side
  have hc (b : Bool) : E'.countP (fun t => hasTwoOn paschF t == b) =
      E.countP (fun t => hasTwoOn paschF t == b) := by
    simp only [E',List.countP_map,Function.comp_def,paschRename_hasTwo hi hs side]
  have hSub : (X ++ [m]) ⊆ E' := by
    intro t ht
    rcases List.mem_append.mp ht with hIn | hLast
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (hMap.mem_iff.mpr hIn)
      exact List.mem_map.mpr ⟨z,hX hz,rfl⟩
    · have ht' : t = m := List.mem_singleton.mp hLast
      subst t
      exact List.mem_map.mpr ⟨a,ha,hFA⟩
  exact p25U4W3_100140FinishPair hNew ((hc true).trans hw) ((hc false).trans hv) hSub hQ hm

/-- Actual (25,4,3,14) exclusion for the fixed seed [100,140]. -/
theorem PaschCompletion.no25U4W3Seed100140 {H E : List Mask}
    (h : PaschCompletion H [100,140] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14) : False := by
  obtain ⟨R,hR,H',E',hN,hS,hw',hv'⟩ :=
    h.p25F3_CanonicalActual hw hv p25U4W3_100140Len p25U4W3_100140Checked
  simp only [p25U4W3_100140Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  have hBad {Q : List Mask} (hs : Q ⊆ E') (hn : Q.Nodup)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (hCap : p24U5ACap [100,140] Q < 14) : False := by
    have ht := (hN.p24U5_prefix hn hs).2
    rw [hv',hA,Nat.sub_zero] at ht
    exact (Nat.not_le_of_lt hCap) ht
  have finish {Q : List Mask} (hSub : Q ⊆ E') (hNodup : Q.Nodup)
      (hF : Q.countP (fun t => hasTwoOn paschF t == true) = 3)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (bad : quickRun 4 (p24U5Old [100,140] Q) (slotFamily (p24U5Old [100,140] Q) paschA paschF) 0 14 = false) : False := by
    have hr := (hN.p24U5_prefix hNodup hSub).1
    rw [hw',hv',hF,hA] at hr
    exact Bool.noConfusion (hr.symm.trans bad)
  have incoherent {Q : List Mask} (hSub : Q ⊆ E') (hNodup : Q.Nodup)
      (bad : seedOK 4 (p24U5Old [100,140] Q) = false) : False := by
    have hp := hN.2.2.2.2.2.2.1
    obtain ⟨hn,_,hsep⟩ := List.nodup_append.mp (hp.symm.nodup hN.1)
    have hnQ : (p24U5Old [100,140] Q).Nodup :=
      List.nodup_append.mpr ⟨hn,hNodup,fun a ha b hb => hsep a ha b (hSub hb)⟩
    have hAll : ∀ t ∈ p24U5Old [100,140] Q, t ∈ H' := by
      intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact hp.mem_iff.mp (List.mem_append_left _ ht)
      · exact hp.mem_iff.mp (List.mem_append_right _ (hSub ht))
    have coh := coherent_of_semantics hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1
    have ht := seedOK_of_coherent coh hAll hnQ
    exact Bool.noConfusion (ht.symm.trans bad)
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4609_8450
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4609_8452
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4609_8456
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4609_8464
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4612_8452
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4612_8456
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4612_8464
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4616_8456
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4616_8480
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3073_4624_8464
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3076_4612_8452
  · exact p25U4W3_100140KillHard hN hw' hv' hS (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3076_4612_8464
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3076_4616_8456
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3076_4616_8464
  · exact p25U4W3_100140KillHard hN hw' hv' hS (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3076_4624_8464
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3080_4616_8464
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3080_4616_8480
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_100140_suffix_3080_4624_8464
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms p25U4W3_100140PrefixCount
#print axioms p25U4W3_100140Checked
#print axioms PaschCompletion.no25U4W3Seed100140
end ShanDenseSemantics.PJ25U4W3
