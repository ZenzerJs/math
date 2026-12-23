import PJ25U4W3_ShanDensePasch25U4W3Core

namespace ShanDenseSemantics.PJ25U4W3
open ShanDenseSearch
open FanoMinus (prefixGrow prefixGrow_covered rowPerm rowPerm_bijection zipAll_extract all_from_35_chunks)

def p25U4W3_7382Reps : List (List Mask) := [[3073,4609,8449],[3073,4609,8450],[3073,4609,8452],[3073,4609,8456],[3073,4609,8464],[3073,4609,8480],[3073,4610,8452],[3073,4610,8456],[3073,4610,8480],[3073,4612,8452],[3073,4612,8456],[3073,4612,8464],[3073,4612,8480],[3073,4640,8480],[3076,4612,8452],[3076,4612,8480]]
def p25U4W3_7382Witness : List (Nat × List Label) := [
  (0,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (2,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (3,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (4,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (5,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (1,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (7,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (7,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (8,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (2,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (9,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (10,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (11,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (12,[0,1,2,3,4,5,6,7,10,9,8,13,12,11]),
  (3,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (7,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (10,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (3,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (7,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (10,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (4,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (7,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (11,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (7,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (4,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (11,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (5,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (8,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (12,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (10,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (11,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (13,[0,1,2,3,4,5,6,7,10,8,9,12,13,11]),
  (1,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (1,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (6,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (7,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (7,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (8,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (1,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (0,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (4,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (3,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (5,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (2,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (9,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (11,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (10,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (12,[1,0,2,4,3,5,6,7,10,9,8,13,12,11]),
  (7,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (4,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (11,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (4,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (7,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (11,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (7,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (3,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (10,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (7,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (3,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (10,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (8,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (5,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (12,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (11,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (10,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (13,[1,0,2,4,3,5,6,7,10,8,9,12,13,11]),
  (2,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (6,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (9,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (10,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (11,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (12,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (6,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (2,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (9,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (11,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (10,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (12,[1,0,2,4,3,5,6,7,9,10,8,13,11,12]),
  (9,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (9,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (14,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (13,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (13,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (15,[0,1,2,3,4,5,6,7,9,10,8,13,11,12]),
  (10,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (11,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (13,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (5,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (8,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (12,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (11,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (10,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (13,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (8,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (5,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (12,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (12,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (12,[1,0,2,4,3,5,6,7,9,8,10,11,13,12]),
  (15,[0,1,2,3,4,5,6,7,9,8,10,11,13,12]),
  (12,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (12,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (15,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (3,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (10,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (3,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (7,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (10,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (7,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (4,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (11,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (4,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (7,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (11,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (10,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (11,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (13,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (5,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (8,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (12,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (3,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (4,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (5,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (0,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (2,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (7,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (7,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (8,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (1,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (1,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (6,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (10,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (11,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (12,[3,4,5,0,1,2,6,7,10,9,8,13,12,11]),
  (2,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (6,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (9,[3,4,5,0,1,2,6,7,10,8,9,12,13,11]),
  (4,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (7,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (11,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (7,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (4,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (11,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (7,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (3,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (10,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (7,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (3,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (10,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (11,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (10,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (13,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (8,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (5,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (12,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (7,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (7,[4,3,5,1,0,2,6,7,10,9,8,13,12,11]),
  (8,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (1,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (1,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (6,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (4,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (3,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (5,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (1,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (0,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (2,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (11,[4,3,5,1,0,2,6,7,10,9,8,13,12,11]),
  (10,[4,3,5,1,0,2,6,7,10,9,8,13,12,11]),
  (12,[4,3,5,1,0,2,6,7,10,9,8,13,12,11]),
  (6,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (2,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (9,[4,3,5,1,0,2,6,7,10,8,9,12,13,11]),
  (5,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (8,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (12,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (10,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (11,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (13,[0,1,2,3,4,5,6,7,8,10,9,12,11,13]),
  (8,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (5,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (12,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (11,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (10,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (13,[1,0,2,4,3,5,6,7,8,10,9,12,11,13]),
  (12,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (12,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (15,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (12,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (12,[4,3,5,1,0,2,6,7,9,8,10,11,13,12]),
  (15,[3,4,5,0,1,2,6,7,9,8,10,11,13,12]),
  (10,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (11,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (12,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (2,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (6,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (9,[3,4,5,0,1,2,6,7,8,10,9,12,11,13]),
  (11,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (10,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (12,[4,3,5,1,0,2,6,7,9,10,8,13,11,12]),
  (6,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (2,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (9,[4,3,5,1,0,2,6,7,8,10,9,12,11,13]),
  (13,[0,1,2,3,4,5,6,7,8,9,10,11,12,13]),
  (13,[1,0,2,4,3,5,6,7,8,9,10,11,12,13]),
  (15,[3,4,5,0,1,2,6,7,9,10,8,13,11,12]),
  (9,[3,4,5,0,1,2,6,7,8,9,10,11,12,13]),
  (9,[4,3,5,1,0,2,6,7,8,9,10,11,12,13]),
  (14,[3,4,5,0,1,2,6,7,8,9,10,11,12,13])
]
def p25U4W3_7382Bits : List Bool :=
  (p25F3Prefixes [73,82]).zipWith (p25F3SymCheck [73,82] p25U4W3_7382Reps) p25U4W3_7382Witness
theorem p25U4W3_7382PrefixCount : (p25F3Prefixes [73,82]).length = 216 := by decide +kernel
theorem p25U4W3_7382Len : (p25F3Prefixes [73,82]).length = p25U4W3_7382Witness.length := by decide +kernel
private theorem p25U4W3_7382Bound : p25U4W3_7382Bits.length ≤ 35*7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_7382Chunk0 : ((p25U4W3_7382Bits.drop (35*0)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_7382Chunk1 : ((p25U4W3_7382Bits.drop (35*1)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_7382Chunk2 : ((p25U4W3_7382Bits.drop (35*2)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_7382Chunk3 : ((p25U4W3_7382Bits.drop (35*3)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_7382Chunk4 : ((p25U4W3_7382Bits.drop (35*4)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_7382Chunk5 : ((p25U4W3_7382Bits.drop (35*5)).take 35).all id = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem p25U4W3_7382Chunk6 : ((p25U4W3_7382Bits.drop (35*6)).take 35).all id = true := by decide +kernel
theorem p25U4W3_7382Checked : p25U4W3_7382Bits.all id = true := by
  apply all_from_35_chunks p25U4W3_7382Bits 7 p25U4W3_7382Bound
  intro j hj
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p25U4W3_7382Chunk0
  · exact p25U4W3_7382Chunk1
  · exact p25U4W3_7382Chunk2
  · exact p25U4W3_7382Chunk3
  · exact p25U4W3_7382Chunk4
  · exact p25U4W3_7382Chunk5
  · exact p25U4W3_7382Chunk6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4609_8450 :
    let old := p24U5Old [73,82] [3073,4609,8450]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4609_8450

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4609_8452 :
    let old := p24U5Old [73,82] [3073,4609,8452]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4609_8452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4609_8456 :
    let old := p24U5Old [73,82] [3073,4609,8456]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4609_8456

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4609_8464 :
    let old := p24U5Old [73,82] [3073,4609,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4609_8464

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4609_8480 :
    let old := p24U5Old [73,82] [3073,4609,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4609_8480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4610_8456 :
    let old := p24U5Old [73,82] [3073,4610,8456]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4610_8456

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4610_8480 :
    let old := p24U5Old [73,82] [3073,4610,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4610_8480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4612_8452 :
    let old := p24U5Old [73,82] [3073,4612,8452]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4612_8452

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4612_8464 :
    let old := p24U5Old [73,82] [3073,4612,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4612_8464

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3073_4640_8480 :
    let old := p24U5Old [73,82] [3073,4640,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3073_4640_8480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem p25U4W3_7382_suffix_3076_4612_8480 :
    let old := p24U5Old [73,82] [3076,4612,8480]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel
#print axioms p25U4W3_7382_suffix_3076_4612_8480
/-- Actual (25,4,3,14) exclusion for the fixed seed [73,82]. -/
theorem PaschCompletion.no25U4W3Seed7382 {H E : List Mask}
    (h : PaschCompletion H [73,82] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 14) : False := by
  obtain ⟨R,hR,H',E',hN,hS,hw',hv'⟩ :=
    h.p25F3_CanonicalActual hw hv p25U4W3_7382Len p25U4W3_7382Checked
  simp only [p25U4W3_7382Reps,List.mem_cons,List.not_mem_nil,or_false] at hR
  have hBad {Q : List Mask} (hs : Q ⊆ E') (hn : Q.Nodup)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (hCap : p24U5ACap [73,82] Q < 14) : False := by
    have ht := (hN.p24U5_prefix hn hs).2
    rw [hv',hA,Nat.sub_zero] at ht
    exact (Nat.not_le_of_lt hCap) ht
  have finish {Q : List Mask} (hSub : Q ⊆ E') (hNodup : Q.Nodup)
      (hF : Q.countP (fun t => hasTwoOn paschF t == true) = 3)
      (hA : Q.countP (fun t => hasTwoOn paschF t == false) = 0)
      (bad : quickRun 4 (p24U5Old [73,82] Q) (slotFamily (p24U5Old [73,82] Q) paschA paschF) 0 14 = false) : False := by
    have hr := (hN.p24U5_prefix hNodup hSub).1
    rw [hw',hv',hF,hA] at hr
    exact Bool.noConfusion (hr.symm.trans bad)
  have incoherent {Q : List Mask} (hSub : Q ⊆ E') (hNodup : Q.Nodup)
      (bad : seedOK 4 (p24U5Old [73,82] Q) = false) : False := by
    have hp := hN.2.2.2.2.2.2.1
    obtain ⟨hn,_,hsep⟩ := List.nodup_append.mp (hp.symm.nodup hN.1)
    have hnQ : (p24U5Old [73,82] Q).Nodup :=
      List.nodup_append.mpr ⟨hn,hNodup,fun a ha b hb => hsep a ha b (hSub hb)⟩
    have hAll : ∀ t ∈ p24U5Old [73,82] Q, t ∈ H' := by
      intro t ht
      rcases List.mem_append.mp ht with ht|ht
      · exact hp.mem_iff.mp (List.mem_append_left _ ht)
      · exact hp.mem_iff.mp (List.mem_append_right _ (hSub ht))
    have coh := coherent_of_semantics hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1
    have ht := seedOK_of_coherent coh hAll hnQ
    exact Bool.noConfusion (ht.symm.trans bad)
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4609_8450
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4609_8452
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4609_8456
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4609_8464
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4609_8480
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4610_8456
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4610_8480
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4612_8452
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4612_8464
  · exact incoherent hS (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3073_4640_8480
  · exact hBad hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact finish hS (by decide +kernel) (by decide +kernel) (by decide +kernel)
      p25U4W3_7382_suffix_3076_4612_8480

#print axioms p25U4W3_7382PrefixCount
#print axioms p25U4W3_7382Checked
#print axioms PaschCompletion.no25U4W3Seed7382
end ShanDenseSemantics.PJ25U4W3
