import W2V15B530L0
import W2V15B530L1
namespace ShanDenseSemantics.Pasch4616Cap15
open ShanDenseSearch PaschSplitCut PaschGenericDegreeTree
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def x530_14 : WTree := .split 8201 x530_15 x530_16
theorem x530_14ok : check [193] 15 x530_14 (530::pre) [265,8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x530_15ok x530_16ok

def x530_12 : WTree := .split 265 x530_13 x530_14
theorem x530_12ok : check [193] 15 x530_12 (530::pre) [8260,4164,2116,1092,580,324] = true := check_join (by decide +kernel) x530_13ok x530_14ok

def x530_10 : WTree := .split 8260 x530_11 x530_12
theorem x530_10ok : check [193] 15 x530_10 (530::pre) [4164,2116,1092,580,324] = true := check_join (by decide +kernel) x530_11ok x530_12ok

def x530_8 : WTree := .split 4164 x530_9 x530_10
theorem x530_8ok : check [193] 15 x530_8 (530::pre) [2116,1092,580,324] = true := check_join (by decide +kernel) x530_9ok x530_10ok

def x530_6 : WTree := .split 2116 x530_7 x530_8
theorem x530_6ok : check [193] 15 x530_6 (530::pre) [1092,580,324] = true := check_join (by decide +kernel) x530_7ok x530_8ok

def x530_4 : WTree := .split 1092 x530_5 x530_6
theorem x530_4ok : check [193] 15 x530_4 (530::pre) [580,324] = true := check_join (by decide +kernel) x530_5ok x530_6ok

def x530_2 : WTree := .split 580 x530_3 x530_4
theorem x530_2ok : check [193] 15 x530_2 (530::pre) [324] = true := check_join (by decide +kernel) x530_3ok x530_4ok

def x530_0 : WTree := .split 324 x530_1 x530_2
theorem x530_0ok : check [193] 15 x530_0 (530::pre) [] = true := check_join (by decide +kernel) x530_1ok x530_2ok
end ShanDenseSemantics.Pasch4616Cap15
