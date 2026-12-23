import W2V15B274L0
import W2V15B274L1
import W2V15B274L2
namespace ShanDenseSemantics.Pasch4616Cap15
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def x274_1 : WTree := .split 644 x274_2 x274_3
theorem x274_1ok : check [193] 15 x274_1 (578::(274::pre)) [] = true := check_join (by decide +kernel) x274_2ok x274_3ok

def x274_9 : WTree := .split 4228 x274_10 x274_11
theorem x274_9ok : check [193] 15 x274_9 (4162::(274::pre)) [2114,1090,578] = true := check_join (by decide +kernel) x274_10ok x274_11ok

def x274_18 : WTree := .split 8201 x274_19 x274_20
theorem x274_18ok : check [193] 15 x274_18 (274::pre) [265,292,8258,4162,2114,1090,578] = true := check_join (by decide +kernel) x274_19ok x274_20ok

def x274_16 : WTree := .split 265 x274_17 x274_18
theorem x274_16ok : check [193] 15 x274_16 (274::pre) [292,8258,4162,2114,1090,578] = true := check_join (by decide +kernel) x274_17ok x274_18ok

def x274_14 : WTree := .split 292 x274_15 x274_16
theorem x274_14ok : check [193] 15 x274_14 (274::pre) [8258,4162,2114,1090,578] = true := check_join (by decide +kernel) x274_15ok x274_16ok

def x274_12 : WTree := .split 8258 x274_13 x274_14
theorem x274_12ok : check [193] 15 x274_12 (274::pre) [4162,2114,1090,578] = true := check_join (by decide +kernel) x274_13ok x274_14ok

def x274_8 : WTree := .split 4162 x274_9 x274_12
theorem x274_8ok : check [193] 15 x274_8 (274::pre) [2114,1090,578] = true := check_join (by decide +kernel) x274_9ok x274_12ok

def x274_6 : WTree := .split 2114 x274_7 x274_8
theorem x274_6ok : check [193] 15 x274_6 (274::pre) [1090,578] = true := check_join (by decide +kernel) x274_7ok x274_8ok

def x274_4 : WTree := .split 1090 x274_5 x274_6
theorem x274_4ok : check [193] 15 x274_4 (274::pre) [578] = true := check_join (by decide +kernel) x274_5ok x274_6ok

def x274_0 : WTree := .split 578 x274_1 x274_4
theorem x274_0ok : check [193] 15 x274_0 (274::pre) [] = true := check_join (by decide +kernel) x274_1ok x274_4ok
end ShanDenseSemantics.Pasch4616Cap15
