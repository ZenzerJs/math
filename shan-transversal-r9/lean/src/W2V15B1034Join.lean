import W2V15B1034L0
import W2V15B1034L1
import W2V15B1034L2
import W2V15B1034L3
namespace ShanDenseSemantics.Pasch4616Cap15
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def x1034_5 : WTree := .split 4228 x1034_6 x1034_7
theorem x1034_5ok : check [193] 15 x1034_5 (4162::(642::(580::(1034::pre)))) [324] = true := check_join (by decide +kernel) x1034_6ok x1034_7ok

def x1034_4 : WTree := .split 4162 x1034_5 x1034_8
theorem x1034_4ok : check [193] 15 x1034_4 (642::(580::(1034::pre))) [324] = true := check_join (by decide +kernel) x1034_5ok x1034_8ok

def x1034_3 : WTree := .split 642 x1034_4 x1034_9
theorem x1034_3ok : check [193] 15 x1034_3 (580::(1034::pre)) [324] = true := check_join (by decide +kernel) x1034_4ok x1034_9ok

def x1034_17 : WTree := .split 644 x1034_18 x1034_19
theorem x1034_17ok : check [193] 15 x1034_17 (578::(4226::(4164::(1034::pre)))) [2116,1092,580,324] = true := check_join (by decide +kernel) x1034_18ok x1034_19ok

def x1034_16 : WTree := .split 578 x1034_17 x1034_20
theorem x1034_16ok : check [193] 15 x1034_16 (4226::(4164::(1034::pre))) [2116,1092,580,324] = true := check_join (by decide +kernel) x1034_17ok x1034_20ok

def x1034_15 : WTree := .split 4226 x1034_16 x1034_21
theorem x1034_15ok : check [193] 15 x1034_15 (4164::(1034::pre)) [2116,1092,580,324] = true := check_join (by decide +kernel) x1034_16ok x1034_21ok

def x1034_32 : WTree := .split 2068 x1034_33 x1034_34
theorem x1034_32ok : check [193] 15 x1034_32 (1034::pre) [1044,8264,2120,328,8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1034_33ok x1034_34ok

def x1034_30 : WTree := .split 1044 x1034_31 x1034_32
theorem x1034_30ok : check [193] 15 x1034_30 (1034::pre) [8264,2120,328,8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1034_31ok x1034_32ok

def x1034_28 : WTree := .split 8264 x1034_29 x1034_30
theorem x1034_28ok : check [193] 15 x1034_28 (1034::pre) [2120,328,8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1034_29ok x1034_30ok

def x1034_26 : WTree := .split 2120 x1034_27 x1034_28
theorem x1034_26ok : check [193] 15 x1034_26 (1034::pre) [328,8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1034_27ok x1034_28ok

def x1034_24 : WTree := .split 328 x1034_25 x1034_26
theorem x1034_24ok : check [193] 15 x1034_24 (1034::pre) [8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1034_25ok x1034_26ok

def x1034_22 : WTree := .split 8260 x1034_23 x1034_24
theorem x1034_22ok : check [193] 15 x1034_22 (1034::pre) [4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1034_23ok x1034_24ok

def x1034_14 : WTree := .split 4164 x1034_15 x1034_22
theorem x1034_14ok : check [193] 15 x1034_14 (1034::pre) [2116,1092,580,324] = true := check_join (by decide +kernel) x1034_15ok x1034_22ok

def x1034_12 : WTree := .split 2116 x1034_13 x1034_14
theorem x1034_12ok : check [193] 15 x1034_12 (1034::pre) [1092,580,324] = true := check_join (by decide +kernel) x1034_13ok x1034_14ok

def x1034_10 : WTree := .split 1092 x1034_11 x1034_12
theorem x1034_10ok : check [193] 15 x1034_10 (1034::pre) [580,324] = true := check_join (by decide +kernel) x1034_11ok x1034_12ok

def x1034_2 : WTree := .split 580 x1034_3 x1034_10
theorem x1034_2ok : check [193] 15 x1034_2 (1034::pre) [324] = true := check_join (by decide +kernel) x1034_3ok x1034_10ok

def x1034_0 : WTree := .split 324 x1034_1 x1034_2
theorem x1034_0ok : check [193] 15 x1034_0 (1034::pre) [] = true := check_join (by decide +kernel) x1034_1ok x1034_2ok
end ShanDenseSemantics.Pasch4616Cap15
