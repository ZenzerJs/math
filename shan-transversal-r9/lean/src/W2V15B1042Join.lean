import W2V15B1042L0
import W2V15B1042L1
import W2V15B1042L2
import W2V15B1042L3
namespace ShanDenseSemantics.Pasch4616Cap15
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def x1042_5 : WTree := .split 4228 x1042_6 x1042_7
theorem x1042_5ok : check [193] 15 x1042_5 (4162::(642::(580::(1042::pre)))) [324] = true := check_join (by decide +kernel) x1042_6ok x1042_7ok

def x1042_4 : WTree := .split 4162 x1042_5 x1042_8
theorem x1042_4ok : check [193] 15 x1042_4 (642::(580::(1042::pre))) [324] = true := check_join (by decide +kernel) x1042_5ok x1042_8ok

def x1042_3 : WTree := .split 642 x1042_4 x1042_9
theorem x1042_3ok : check [193] 15 x1042_3 (580::(1042::pre)) [324] = true := check_join (by decide +kernel) x1042_4ok x1042_9ok

def x1042_17 : WTree := .split 644 x1042_18 x1042_19
theorem x1042_17ok : check [193] 15 x1042_17 (578::(4226::(4164::(1042::pre)))) [2116,1092,580,324] = true := check_join (by decide +kernel) x1042_18ok x1042_19ok

def x1042_16 : WTree := .split 578 x1042_17 x1042_20
theorem x1042_16ok : check [193] 15 x1042_16 (4226::(4164::(1042::pre))) [2116,1092,580,324] = true := check_join (by decide +kernel) x1042_17ok x1042_20ok

def x1042_15 : WTree := .split 4226 x1042_16 x1042_21
theorem x1042_15ok : check [193] 15 x1042_15 (4164::(1042::pre)) [2116,1092,580,324] = true := check_join (by decide +kernel) x1042_16ok x1042_21ok

def x1042_28 : WTree := .split 8201 x1042_29 x1042_30
theorem x1042_28ok : check [193] 15 x1042_28 (1042::pre) [265,1060,8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1042_29ok x1042_30ok

def x1042_26 : WTree := .split 265 x1042_27 x1042_28
theorem x1042_26ok : check [193] 15 x1042_26 (1042::pre) [1060,8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1042_27ok x1042_28ok

def x1042_24 : WTree := .split 1060 x1042_25 x1042_26
theorem x1042_24ok : check [193] 15 x1042_24 (1042::pre) [8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1042_25ok x1042_26ok

def x1042_22 : WTree := .split 8260 x1042_23 x1042_24
theorem x1042_22ok : check [193] 15 x1042_22 (1042::pre) [4164,2116,1092,580,324] = true := check_join (by decide +kernel) x1042_23ok x1042_24ok

def x1042_14 : WTree := .split 4164 x1042_15 x1042_22
theorem x1042_14ok : check [193] 15 x1042_14 (1042::pre) [2116,1092,580,324] = true := check_join (by decide +kernel) x1042_15ok x1042_22ok

def x1042_12 : WTree := .split 2116 x1042_13 x1042_14
theorem x1042_12ok : check [193] 15 x1042_12 (1042::pre) [1092,580,324] = true := check_join (by decide +kernel) x1042_13ok x1042_14ok

def x1042_10 : WTree := .split 1092 x1042_11 x1042_12
theorem x1042_10ok : check [193] 15 x1042_10 (1042::pre) [580,324] = true := check_join (by decide +kernel) x1042_11ok x1042_12ok

def x1042_2 : WTree := .split 580 x1042_3 x1042_10
theorem x1042_2ok : check [193] 15 x1042_2 (1042::pre) [324] = true := check_join (by decide +kernel) x1042_3ok x1042_10ok

def x1042_0 : WTree := .split 324 x1042_1 x1042_2
theorem x1042_0ok : check [193] 15 x1042_0 (1042::pre) [] = true := check_join (by decide +kernel) x1042_1ok x1042_2ok
end ShanDenseSemantics.Pasch4616Cap15
