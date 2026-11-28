module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box03.Bounds

/-! # Gram checks for row 13231 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_3_gram25_run : box13231_3_gram1_right.bind (run row13231Orientation.signs 0 0x0) = box13231_3_gram1_right :=
  run_from_zero row13231Orientation.signs 0 box13231_3_gram1_right

private def box13231_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram1_right 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box13231_3_gram25_left : Option (Grid 12) := box13231_3_gram25_leftRows.map Grid.ofRows
private theorem box13231_3_gram25_left_eq : splitChild? row13231Orientation.signs box13231_3_gram1_right 0 0 3 4 (63937605559042) false = box13231_3_gram25_left := by decide +kernel

private def box13231_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram1_right 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box13231_3_gram25_right : Option (Grid 12) := box13231_3_gram25_rightRows.map Grid.ofRows
private theorem box13231_3_gram25_right_eq : splitChild? row13231Orientation.signs box13231_3_gram1_right 0 0 3 4 (63937605559042) true = box13231_3_gram25_right := by decide +kernel

private def box13231_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram25_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_3_gram26_run0 : Option (Grid 12) := box13231_3_gram26_run0Rows.map Grid.ofRows
private theorem box13231_3_gram26_run0_eq : (box13231_3_gram25_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_3_gram26_run0 := by decide +kernel

private theorem box13231_3_gram26_run : box13231_3_gram25_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_3_gram26_run0 :=
  box13231_3_gram26_run0_eq

private def box13231_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram26_run0 0 0 4 7 (-60336350429822) false).map Grid.toRows)
private def box13231_3_gram26_left : Option (Grid 12) := box13231_3_gram26_leftRows.map Grid.ofRows
private theorem box13231_3_gram26_left_eq : splitChild? row13231Orientation.signs box13231_3_gram26_run0 0 0 4 7 (-60336350429822) false = box13231_3_gram26_left := by decide +kernel

private def box13231_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram26_run0 0 0 4 7 (-60336350429822) true).map Grid.toRows)
private def box13231_3_gram26_right : Option (Grid 12) := box13231_3_gram26_rightRows.map Grid.ofRows
private theorem box13231_3_gram26_right_eq : splitChild? row13231Orientation.signs box13231_3_gram26_run0 0 0 4 7 (-60336350429822) true = box13231_3_gram26_right := by decide +kernel

private def box13231_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram26_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74))).map Grid.toRows)
private def box13231_3_gram27_run0 : Option (Grid 12) := box13231_3_gram27_run0Rows.map Grid.ofRows
private theorem box13231_3_gram27_run0_eq : (box13231_3_gram26_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74)) = box13231_3_gram27_run0 := by decide +kernel

private theorem box13231_3_gram27_run : box13231_3_gram26_left.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74) = box13231_3_gram27_run0 :=
  box13231_3_gram27_run0_eq

private def box13231_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram27_run0 0 0 3 4 (40382935357842) false).map Grid.toRows)
private def box13231_3_gram27_left : Option (Grid 12) := box13231_3_gram27_leftRows.map Grid.ofRows
private theorem box13231_3_gram27_left_eq : splitChild? row13231Orientation.signs box13231_3_gram27_run0 0 0 3 4 (40382935357842) false = box13231_3_gram27_left := by decide +kernel

private def box13231_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram27_run0 0 0 3 4 (40382935357842) true).map Grid.toRows)
private def box13231_3_gram27_right : Option (Grid 12) := box13231_3_gram27_rightRows.map Grid.ofRows
private theorem box13231_3_gram27_right_eq : splitChild? row13231Orientation.signs box13231_3_gram27_run0 0 0 3 4 (40382935357842) true = box13231_3_gram27_right := by decide +kernel

private def box13231_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram27_left.bind (run row13231Orientation.signs 20 0x8453b94351437043a0b49374512093845384b054705454b3847384537543b143b043504390414031))).map Grid.toRows)
private def box13231_3_gram28_run0 : Option (Grid 12) := box13231_3_gram28_run0Rows.map Grid.ofRows
private theorem box13231_3_gram28_run0_eq : (box13231_3_gram27_left.bind (run row13231Orientation.signs 20 0x8453b94351437043a0b49374512093845384b054705454b3847384537543b143b043504390414031)) = box13231_3_gram28_run0 := by decide +kernel

private theorem box13231_3_gram28_run : box13231_3_gram27_left.bind (run row13231Orientation.signs 20 0x8453b94351437043a0b49374512093845384b054705454b3847384537543b143b043504390414031) = box13231_3_gram28_run0 :=
  box13231_3_gram28_run0_eq

private def box13231_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram28_run0 0 0 4 7 (-82090393066412) false).map Grid.toRows)
private def box13231_3_gram28_left : Option (Grid 12) := box13231_3_gram28_leftRows.map Grid.ofRows
private theorem box13231_3_gram28_left_eq : splitChild? row13231Orientation.signs box13231_3_gram28_run0 0 0 4 7 (-82090393066412) false = box13231_3_gram28_left := by decide +kernel

private def box13231_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram28_run0 0 0 4 7 (-82090393066412) true).map Grid.toRows)
private def box13231_3_gram28_right : Option (Grid 12) := box13231_3_gram28_rightRows.map Grid.ofRows
private theorem box13231_3_gram28_right_eq : splitChild? row13231Orientation.signs box13231_3_gram28_run0 0 0 4 7 (-82090393066412) true = box13231_3_gram28_right := by decide +kernel

private def box13231_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram28_left.bind (run row13231Orientation.signs 21 0xa5b7b3a75384a35454b37543b3a7b6a45384a35454b3a5b7b3a7649792a6a394ba74a974b17451747543))).map Grid.toRows)
private def box13231_3_gram29_run0 : Option (Grid 12) := box13231_3_gram29_run0Rows.map Grid.ofRows
private theorem box13231_3_gram29_run0_eq : (box13231_3_gram28_left.bind (run row13231Orientation.signs 21 0xa5b7b3a75384a35454b37543b3a7b6a45384a35454b3a5b7b3a7649792a6a394ba74a974b17451747543)) = box13231_3_gram29_run0 := by decide +kernel

private theorem box13231_3_gram29_run : box13231_3_gram28_left.bind (run row13231Orientation.signs 21 0xa5b7b3a75384a35454b37543b3a7b6a45384a35454b3a5b7b3a7649792a6a394ba74a974b17451747543) = box13231_3_gram29_run0 :=
  box13231_3_gram29_run0_eq

private def box13231_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram29_run0 0 0 3 4 (28605600257242) false).map Grid.toRows)
private def box13231_3_gram29_left : Option (Grid 12) := box13231_3_gram29_leftRows.map Grid.ofRows
private theorem box13231_3_gram29_left_eq : splitChild? row13231Orientation.signs box13231_3_gram29_run0 0 0 3 4 (28605600257242) false = box13231_3_gram29_left := by decide +kernel

private def box13231_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram29_run0 0 0 3 4 (28605600257242) true).map Grid.toRows)
private def box13231_3_gram29_right : Option (Grid 12) := box13231_3_gram29_rightRows.map Grid.ofRows
private theorem box13231_3_gram29_right_eq : splitChild? row13231Orientation.signs box13231_3_gram29_run0 0 0 3 4 (28605600257242) true = box13231_3_gram29_right := by decide +kernel

private def box13231_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram29_left.bind (run row13231Orientation.signs 32 0x20a6a296a0969285a974825460a39743954390436052a071425063b965a463949384a354a15454b38453b943504340714251215064a85198a5b7b3a793845384a35454b38473845395437543914381437143704350434031))).map Grid.toRows)
private def box13231_3_gram30_run0 : Option (Grid 12) := box13231_3_gram30_run0Rows.map Grid.ofRows
private theorem box13231_3_gram30_run0_eq : (box13231_3_gram29_left.bind (run row13231Orientation.signs 32 0x20a6a296a0969285a974825460a39743954390436052a071425063b965a463949384a354a15454b38453b943504340714251215064a85198a5b7b3a793845384a35454b38473845395437543914381437143704350434031)) = box13231_3_gram30_run0 := by decide +kernel

private def box13231_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram30_run0.bind (run row13231Orientation.signs 12 0x20a6a296a0969285a974825460a39743954390436052a071))).map Grid.toRows)
private def box13231_3_gram30_run32 : Option (Grid 12) := box13231_3_gram30_run32Rows.map Grid.ofRows
private theorem box13231_3_gram30_run32_eq : (box13231_3_gram30_run0.bind (run row13231Orientation.signs 12 0x20a6a296a0969285a974825460a39743954390436052a071)) = box13231_3_gram30_run32 := by decide +kernel

private theorem box13231_3_gram30_run : box13231_3_gram29_left.bind (run row13231Orientation.signs 44 0x20a6a296a0969285a974825460a39743954390436052a071425063b965a463949384a354a15454b38453b943504340714251215064a85198a5b7b3a793845384a35454b38473845395437543914381437143704350434031) = box13231_3_gram30_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0x20a6a296a0969285a974825460a39743954390436052a071425063b965a463949384a354a15454b38453b943504340714251215064a85198a5b7b3a793845384a35454b38473845395437543914381437143704350434031 box13231_3_gram30_run0_eq (box13231_3_gram30_run32_eq)

def box13231_3_gram30 : Tree 12 := .close 44 0x20a6a296a0969285a974825460a39743954390436052a071425063b965a463949384a354a15454b38453b943504340714251215064a85198a5b7b3a793845384a35454b38473845395437543914381437143704350434031
private theorem box13231_3_gram30_checked : box13231_3_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram30_run (by decide +kernel)

private def box13231_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram29_right.bind (run row13231Orientation.signs 32 0x20b9b29892a690a6a096829595a4825454b392b360a3b853b943b8439543b04390436052a071a2514251b250215063b9a5b7b3a7a1b4639493845384a074a354a05454b3718384738453b9437543b14381435143b043704350434031))).map Grid.toRows)
private def box13231_3_gram31_run0 : Option (Grid 12) := box13231_3_gram31_run0Rows.map Grid.ofRows
private theorem box13231_3_gram31_run0_eq : (box13231_3_gram29_right.bind (run row13231Orientation.signs 32 0x20b9b29892a690a6a096829595a4825454b392b360a3b853b943b8439543b04390436052a071a2514251b250215063b9a5b7b3a7a1b4639493845384a074a354a05454b3718384738453b9437543b14381435143b043704350434031)) = box13231_3_gram31_run0 := by decide +kernel

private def box13231_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram31_run0.bind (run row13231Orientation.signs 14 0x20b9b29892a690a6a096829595a4825454b392b360a3b853b943b843))).map Grid.toRows)
private def box13231_3_gram31_run32 : Option (Grid 12) := box13231_3_gram31_run32Rows.map Grid.ofRows
private theorem box13231_3_gram31_run32_eq : (box13231_3_gram31_run0.bind (run row13231Orientation.signs 14 0x20b9b29892a690a6a096829595a4825454b392b360a3b853b943b843)) = box13231_3_gram31_run32 := by decide +kernel

private theorem box13231_3_gram31_run : box13231_3_gram29_right.bind (run row13231Orientation.signs 46 0x20b9b29892a690a6a096829595a4825454b392b360a3b853b943b8439543b04390436052a071a2514251b250215063b9a5b7b3a7a1b4639493845384a074a354a05454b3718384738453b9437543b14381435143b043704350434031) = box13231_3_gram31_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x20b9b29892a690a6a096829595a4825454b392b360a3b853b943b8439543b04390436052a071a2514251b250215063b9a5b7b3a7a1b4639493845384a074a354a05454b3718384738453b9437543b14381435143b043704350434031 box13231_3_gram31_run0_eq (box13231_3_gram31_run32_eq)

def box13231_3_gram31 : Tree 12 := .close 46 0x20b9b29892a690a6a096829595a4825454b392b360a3b853b943b8439543b04390436052a071a2514251b250215063b9a5b7b3a7a1b4639493845384a074a354a05454b3718384738453b9437543b14381435143b043704350434031
private theorem box13231_3_gram31_checked : box13231_3_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram31_run (by decide +kernel)

def box13231_3_gram29 : Tree 12 := .split 21 0xa5b7b3a75384a35454b37543b3a7b6a45384a35454b3a5b7b3a7649792a6a394ba74a974b17451747543 3 4 (28605600257242) box13231_3_gram30 box13231_3_gram31
private theorem box13231_3_gram29_checked : box13231_3_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram29_run box13231_3_gram29_left_eq box13231_3_gram29_right_eq box13231_3_gram30_checked box13231_3_gram31_checked

private def box13231_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram28_right.bind (run row13231Orientation.signs 32 0x953292717251325172909170215051203210219792a690a672b5a97453749174a074b29374837183518384538153b9439743954375439143814350436052a071907140712150b39792a6a1b45384a97493745374b174917451745483847397437143704350434071))).map Grid.toRows)
private def box13231_3_gram32_run0 : Option (Grid 12) := box13231_3_gram32_run0Rows.map Grid.ofRows
private theorem box13231_3_gram32_run0_eq : (box13231_3_gram28_right.bind (run row13231Orientation.signs 32 0x953292717251325172909170215051203210219792a690a672b5a97453749174a074b29374837183518384538153b9439743954375439143814350436052a071907140712150b39792a6a1b45384a97493745374b174917451745483847397437143704350434071)) = box13231_3_gram32_run0 := by decide +kernel

private def box13231_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram32_run0.bind (run row13231Orientation.signs 20 0x953292717251325172909170215051203210219792a690a672b5a97453749174a074b29374837183))).map Grid.toRows)
private def box13231_3_gram32_run32 : Option (Grid 12) := box13231_3_gram32_run32Rows.map Grid.ofRows
private theorem box13231_3_gram32_run32_eq : (box13231_3_gram32_run0.bind (run row13231Orientation.signs 20 0x953292717251325172909170215051203210219792a690a672b5a97453749174a074b29374837183)) = box13231_3_gram32_run32 := by decide +kernel

private theorem box13231_3_gram32_run : box13231_3_gram28_right.bind (run row13231Orientation.signs 52 0x953292717251325172909170215051203210219792a690a672b5a97453749174a074b29374837183518384538153b9439743954375439143814350436052a071907140712150b39792a6a1b45384a97493745374b174917451745483847397437143704350434071) = box13231_3_gram32_run32 :=
  run_from_eq row13231Orientation.signs 32 20 0x953292717251325172909170215051203210219792a690a672b5a97453749174a074b29374837183518384538153b9439743954375439143814350436052a071907140712150b39792a6a1b45384a97493745374b174917451745483847397437143704350434071 box13231_3_gram32_run0_eq (box13231_3_gram32_run32_eq)

def box13231_3_gram32 : Tree 12 := .close 52 0x953292717251325172909170215051203210219792a690a672b5a97453749174a074b29374837183518384538153b9439743954375439143814350436052a071907140712150b39792a6a1b45384a97493745374b174917451745483847397437143704350434071
private theorem box13231_3_gram32_checked : box13231_3_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram32_run (by decide +kernel)

def box13231_3_gram28 : Tree 12 := .split 20 0x8453b94351437043a0b49374512093845384b054705454b3847384537543b143b043504390414031 4 7 (-82090393066412) box13231_3_gram29 box13231_3_gram32
private theorem box13231_3_gram28_checked : box13231_3_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram28_run box13231_3_gram28_left_eq box13231_3_gram28_right_eq box13231_3_gram29_checked box13231_3_gram32_checked

private def box13231_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram27_right.bind (run row13231Orientation.signs 8 0xa3545140a5b775435043b04190414031))).map Grid.toRows)
private def box13231_3_gram33_run0 : Option (Grid 12) := box13231_3_gram33_run0Rows.map Grid.ofRows
private theorem box13231_3_gram33_run0_eq : (box13231_3_gram27_right.bind (run row13231Orientation.signs 8 0xa3545140a5b775435043b04190414031)) = box13231_3_gram33_run0 := by decide +kernel

private theorem box13231_3_gram33_run : box13231_3_gram27_right.bind (run row13231Orientation.signs 8 0xa3545140a5b775435043b04190414031) = box13231_3_gram33_run0 :=
  box13231_3_gram33_run0_eq

private def box13231_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram33_run0 0 0 4 7 (-82090393066412) false).map Grid.toRows)
private def box13231_3_gram33_left : Option (Grid 12) := box13231_3_gram33_leftRows.map Grid.ofRows
private theorem box13231_3_gram33_left_eq : splitChild? row13231Orientation.signs box13231_3_gram33_run0 0 0 4 7 (-82090393066412) false = box13231_3_gram33_left := by decide +kernel

private def box13231_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram33_run0 0 0 4 7 (-82090393066412) true).map Grid.toRows)
private def box13231_3_gram33_right : Option (Grid 12) := box13231_3_gram33_rightRows.map Grid.ofRows
private theorem box13231_3_gram33_right_eq : splitChild? row13231Orientation.signs box13231_3_gram33_run0 0 0 4 7 (-82090393066412) true = box13231_3_gram33_right := by decide +kernel

private def box13231_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram33_left.bind (run row13231Orientation.signs 15 0x54b360525043b3a7a0b4a35454b3a5b7b3a792a6b9a4ba74a974a374b174))).map Grid.toRows)
private def box13231_3_gram34_run0 : Option (Grid 12) := box13231_3_gram34_run0Rows.map Grid.ofRows
private theorem box13231_3_gram34_run0_eq : (box13231_3_gram33_left.bind (run row13231Orientation.signs 15 0x54b360525043b3a7a0b4a35454b3a5b7b3a792a6b9a4ba74a974a374b174)) = box13231_3_gram34_run0 := by decide +kernel

private theorem box13231_3_gram34_run : box13231_3_gram33_left.bind (run row13231Orientation.signs 15 0x54b360525043b3a7a0b4a35454b3a5b7b3a792a6b9a4ba74a974a374b174) = box13231_3_gram34_run0 :=
  box13231_3_gram34_run0_eq

private def box13231_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram34_run0 0 0 3 4 (52160270458442) false).map Grid.toRows)
private def box13231_3_gram34_left : Option (Grid 12) := box13231_3_gram34_leftRows.map Grid.ofRows
private theorem box13231_3_gram34_left_eq : splitChild? row13231Orientation.signs box13231_3_gram34_run0 0 0 3 4 (52160270458442) false = box13231_3_gram34_left := by decide +kernel

private def box13231_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram34_run0 0 0 3 4 (52160270458442) true).map Grid.toRows)
private def box13231_3_gram34_right : Option (Grid 12) := box13231_3_gram34_rightRows.map Grid.ofRows
private theorem box13231_3_gram34_right_eq : splitChild? row13231Orientation.signs box13231_3_gram34_run0 0 0 3 4 (52160270458442) true = box13231_3_gram34_right := by decide +kernel

private def box13231_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram34_left.bind (run row13231Orientation.signs 18 0xa296a25192b0b2502150a5b790a6a1b4a0b4a07490747543b1435143b043704350434031))).map Grid.toRows)
private def box13231_3_gram35_run0 : Option (Grid 12) := box13231_3_gram35_run0Rows.map Grid.ofRows
private theorem box13231_3_gram35_run0_eq : (box13231_3_gram34_left.bind (run row13231Orientation.signs 18 0xa296a25192b0b2502150a5b790a6a1b4a0b4a07490747543b1435143b043704350434031)) = box13231_3_gram35_run0 := by decide +kernel

private theorem box13231_3_gram35_run : box13231_3_gram34_left.bind (run row13231Orientation.signs 18 0xa296a25192b0b2502150a5b790a6a1b4a0b4a07490747543b1435143b043704350434031) = box13231_3_gram35_run0 :=
  box13231_3_gram35_run0_eq

def box13231_3_gram35 : Tree 12 := .close 18 0xa296a25192b0b2502150a5b790a6a1b4a0b4a07490747543b1435143b043704350434031
private theorem box13231_3_gram35_checked : box13231_3_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram35_run (by decide +kernel)

private def box13231_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram34_right.bind (run row13231Orientation.signs 16 0x92a692b3b253a25132b0b2502150b3a7a1b49384a35484735143b04350434031))).map Grid.toRows)
private def box13231_3_gram36_run0 : Option (Grid 12) := box13231_3_gram36_run0Rows.map Grid.ofRows
private theorem box13231_3_gram36_run0_eq : (box13231_3_gram34_right.bind (run row13231Orientation.signs 16 0x92a692b3b253a25132b0b2502150b3a7a1b49384a35484735143b04350434031)) = box13231_3_gram36_run0 := by decide +kernel

private theorem box13231_3_gram36_run : box13231_3_gram34_right.bind (run row13231Orientation.signs 16 0x92a692b3b253a25132b0b2502150b3a7a1b49384a35484735143b04350434031) = box13231_3_gram36_run0 :=
  box13231_3_gram36_run0_eq

def box13231_3_gram36 : Tree 12 := .close 16 0x92a692b3b253a25132b0b2502150b3a7a1b49384a35484735143b04350434031
private theorem box13231_3_gram36_checked : box13231_3_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram36_run (by decide +kernel)

def box13231_3_gram34 : Tree 12 := .split 15 0x54b360525043b3a7a0b4a35454b3a5b7b3a792a6b9a4ba74a974a374b174 3 4 (52160270458442) box13231_3_gram35 box13231_3_gram36
private theorem box13231_3_gram34_checked : box13231_3_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram34_run box13231_3_gram34_left_eq box13231_3_gram34_right_eq box13231_3_gram35_checked box13231_3_gram36_checked

private def box13231_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram33_right.bind (run row13231Orientation.signs 32 0x312032b9219792a6a28572859174b25482544250a5b77543504342512150519895a4538454b37183814351435043a5b7538454b38453b94375439143b3a7a394937454b3b3a79384ba74a974a3748473))).map Grid.toRows)
private def box13231_3_gram37_run0 : Option (Grid 12) := box13231_3_gram37_run0Rows.map Grid.ofRows
private theorem box13231_3_gram37_run0_eq : (box13231_3_gram33_right.bind (run row13231Orientation.signs 32 0x312032b9219792a6a28572859174b25482544250a5b77543504342512150519895a4538454b37183814351435043a5b7538454b38453b94375439143b3a7a394937454b3b3a79384ba74a974a3748473)) = box13231_3_gram37_run0 := by decide +kernel

private def box13231_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram37_run0.bind (run row13231Orientation.signs 8 0x312032b9219792a6a28572859174b254))).map Grid.toRows)
private def box13231_3_gram37_run32 : Option (Grid 12) := box13231_3_gram37_run32Rows.map Grid.ofRows
private theorem box13231_3_gram37_run32_eq : (box13231_3_gram37_run0.bind (run row13231Orientation.signs 8 0x312032b9219792a6a28572859174b254)) = box13231_3_gram37_run32 := by decide +kernel

private theorem box13231_3_gram37_run : box13231_3_gram33_right.bind (run row13231Orientation.signs 40 0x312032b9219792a6a28572859174b25482544250a5b77543504342512150519895a4538454b37183814351435043a5b7538454b38453b94375439143b3a7a394937454b3b3a79384ba74a974a3748473) = box13231_3_gram37_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x312032b9219792a6a28572859174b25482544250a5b77543504342512150519895a4538454b37183814351435043a5b7538454b38453b94375439143b3a7a394937454b3b3a79384ba74a974a3748473 box13231_3_gram37_run0_eq (box13231_3_gram37_run32_eq)

def box13231_3_gram37 : Tree 12 := .close 40 0x312032b9219792a6a28572859174b25482544250a5b77543504342512150519895a4538454b37183814351435043a5b7538454b38453b94375439143b3a7a394937454b3b3a79384ba74a974a3748473
private theorem box13231_3_gram37_checked : box13231_3_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram37_run (by decide +kernel)

def box13231_3_gram33 : Tree 12 := .split 8 0xa3545140a5b775435043b04190414031 4 7 (-82090393066412) box13231_3_gram34 box13231_3_gram37
private theorem box13231_3_gram33_checked : box13231_3_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box13231_3_gram33_run box13231_3_gram33_left_eq box13231_3_gram33_right_eq box13231_3_gram34_checked box13231_3_gram37_checked

def box13231_3_gram27 : Tree 12 := .split 3 0xa9b7b1a7ba74 3 4 (40382935357842) box13231_3_gram28 box13231_3_gram33
private theorem box13231_3_gram27_checked : box13231_3_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram27_run box13231_3_gram27_left_eq box13231_3_gram27_right_eq box13231_3_gram28_checked box13231_3_gram33_checked

private def box13231_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram26_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_3_gram38_run0 : Option (Grid 12) := box13231_3_gram38_run0Rows.map Grid.ofRows
private theorem box13231_3_gram38_run0_eq : (box13231_3_gram26_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_3_gram38_run0 := by decide +kernel

private theorem box13231_3_gram38_run : box13231_3_gram26_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_3_gram38_run0 :=
  box13231_3_gram38_run0_eq

def box13231_3_gram38 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_3_gram38_checked : box13231_3_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram38_run (by decide +kernel)

def box13231_3_gram26 : Tree 12 := .split 1 0x54b3 4 7 (-60336350429822) box13231_3_gram27 box13231_3_gram38
private theorem box13231_3_gram26_checked : box13231_3_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram26_run box13231_3_gram26_left_eq box13231_3_gram26_right_eq box13231_3_gram27_checked box13231_3_gram38_checked

private theorem box13231_3_gram39_run : box13231_3_gram25_right.bind (run row13231Orientation.signs 0 0x0) = box13231_3_gram25_right :=
  run_from_zero row13231Orientation.signs 0 box13231_3_gram25_right

private def box13231_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram25_right 0 0 4 7 (-60336350429822) false).map Grid.toRows)
private def box13231_3_gram39_left : Option (Grid 12) := box13231_3_gram39_leftRows.map Grid.ofRows
private theorem box13231_3_gram39_left_eq : splitChild? row13231Orientation.signs box13231_3_gram25_right 0 0 4 7 (-60336350429822) false = box13231_3_gram39_left := by decide +kernel

private def box13231_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram25_right 0 0 4 7 (-60336350429822) true).map Grid.toRows)
private def box13231_3_gram39_right : Option (Grid 12) := box13231_3_gram39_rightRows.map Grid.ofRows
private theorem box13231_3_gram39_right_eq : splitChild? row13231Orientation.signs box13231_3_gram25_right 0 0 4 7 (-60336350429822) true = box13231_3_gram39_right := by decide +kernel

private def box13231_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_3_gram40_run0 : Option (Grid 12) := box13231_3_gram40_run0Rows.map Grid.ofRows
private theorem box13231_3_gram40_run0_eq : (box13231_3_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74)) = box13231_3_gram40_run0 := by decide +kernel

private theorem box13231_3_gram40_run : box13231_3_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74) = box13231_3_gram40_run0 :=
  box13231_3_gram40_run0_eq

private def box13231_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram40_run0 0 0 3 4 (87492275760242) false).map Grid.toRows)
private def box13231_3_gram40_left : Option (Grid 12) := box13231_3_gram40_leftRows.map Grid.ofRows
private theorem box13231_3_gram40_left_eq : splitChild? row13231Orientation.signs box13231_3_gram40_run0 0 0 3 4 (87492275760242) false = box13231_3_gram40_left := by decide +kernel

private def box13231_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram40_run0 0 0 3 4 (87492275760242) true).map Grid.toRows)
private def box13231_3_gram40_right : Option (Grid 12) := box13231_3_gram40_rightRows.map Grid.ofRows
private theorem box13231_3_gram40_right_eq : splitChild? row13231Orientation.signs box13231_3_gram40_run0 0 0 3 4 (87492275760242) true = box13231_3_gram40_right := by decide +kernel

private def box13231_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031))).map Grid.toRows)
private def box13231_3_gram41_run0 : Option (Grid 12) := box13231_3_gram41_run0Rows.map Grid.ofRows
private theorem box13231_3_gram41_run0_eq : (box13231_3_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031)) = box13231_3_gram41_run0 := by decide +kernel

private theorem box13231_3_gram41_run : box13231_3_gram40_left.bind (run row13231Orientation.signs 6 0x72304210b043704390414031) = box13231_3_gram41_run0 :=
  box13231_3_gram41_run0_eq

private def box13231_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram41_run0 0 0 4 7 (-82090393066412) false).map Grid.toRows)
private def box13231_3_gram41_left : Option (Grid 12) := box13231_3_gram41_leftRows.map Grid.ofRows
private theorem box13231_3_gram41_left_eq : splitChild? row13231Orientation.signs box13231_3_gram41_run0 0 0 4 7 (-82090393066412) false = box13231_3_gram41_left := by decide +kernel

private def box13231_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram41_run0 0 0 4 7 (-82090393066412) true).map Grid.toRows)
private def box13231_3_gram41_right : Option (Grid 12) := box13231_3_gram41_rightRows.map Grid.ofRows
private theorem box13231_3_gram41_right_eq : splitChild? row13231Orientation.signs box13231_3_gram41_run0 0 0 4 7 (-82090393066412) true = box13231_3_gram41_right := by decide +kernel

private def box13231_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram41_left.bind (run row13231Orientation.signs 6 0x649792a6a296a3b4ba74a974))).map Grid.toRows)
private def box13231_3_gram42_run0 : Option (Grid 12) := box13231_3_gram42_run0Rows.map Grid.ofRows
private theorem box13231_3_gram42_run0_eq : (box13231_3_gram41_left.bind (run row13231Orientation.signs 6 0x649792a6a296a3b4ba74a974)) = box13231_3_gram42_run0 := by decide +kernel

private theorem box13231_3_gram42_run : box13231_3_gram41_left.bind (run row13231Orientation.signs 6 0x649792a6a296a3b4ba74a974) = box13231_3_gram42_run0 :=
  box13231_3_gram42_run0_eq

private def box13231_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram42_run0 0 0 3 4 (75714940659642) false).map Grid.toRows)
private def box13231_3_gram42_left : Option (Grid 12) := box13231_3_gram42_leftRows.map Grid.ofRows
private theorem box13231_3_gram42_left_eq : splitChild? row13231Orientation.signs box13231_3_gram42_run0 0 0 3 4 (75714940659642) false = box13231_3_gram42_left := by decide +kernel

private def box13231_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram42_run0 0 0 3 4 (75714940659642) true).map Grid.toRows)
private def box13231_3_gram42_right : Option (Grid 12) := box13231_3_gram42_rightRows.map Grid.ofRows
private theorem box13231_3_gram42_right_eq : splitChild? row13231Orientation.signs box13231_3_gram42_run0 0 0 3 4 (75714940659642) true = box13231_3_gram42_right := by decide +kernel

private def box13231_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram42_left.bind (run row13231Orientation.signs 21 0xa29692a4a2b342b3b253324042a6a296a3b4927172a072304210b3a7a0b4a3749174b074714370434031))).map Grid.toRows)
private def box13231_3_gram43_run0 : Option (Grid 12) := box13231_3_gram43_run0Rows.map Grid.ofRows
private theorem box13231_3_gram43_run0_eq : (box13231_3_gram42_left.bind (run row13231Orientation.signs 21 0xa29692a4a2b342b3b253324042a6a296a3b4927172a072304210b3a7a0b4a3749174b074714370434031)) = box13231_3_gram43_run0 := by decide +kernel

private theorem box13231_3_gram43_run : box13231_3_gram42_left.bind (run row13231Orientation.signs 21 0xa29692a4a2b342b3b253324042a6a296a3b4927172a072304210b3a7a0b4a3749174b074714370434031) = box13231_3_gram43_run0 :=
  box13231_3_gram43_run0_eq

def box13231_3_gram43 : Tree 12 := .close 21 0xa29692a4a2b342b3b253324042a6a296a3b4927172a072304210b3a7a0b4a3749174b074714370434031
private theorem box13231_3_gram43_checked : box13231_3_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram43_run (by decide +kernel)

private def box13231_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram42_right.bind (run row13231Orientation.signs 32 0x2094927442b3b2539052504272a1927172403240213092a642a6a29695b354b342535043927172a032a0a23072304210b3a7a0b49384a37493749174b074907454b384737143b04370434031))).map Grid.toRows)
private def box13231_3_gram44_run0 : Option (Grid 12) := box13231_3_gram44_run0Rows.map Grid.ofRows
private theorem box13231_3_gram44_run0_eq : (box13231_3_gram42_right.bind (run row13231Orientation.signs 32 0x2094927442b3b2539052504272a1927172403240213092a642a6a29695b354b342535043927172a032a0a23072304210b3a7a0b49384a37493749174b074907454b384737143b04370434031)) = box13231_3_gram44_run0 := by decide +kernel

private def box13231_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram44_run0.bind (run row13231Orientation.signs 6 0x2094927442b3b25390525042))).map Grid.toRows)
private def box13231_3_gram44_run32 : Option (Grid 12) := box13231_3_gram44_run32Rows.map Grid.ofRows
private theorem box13231_3_gram44_run32_eq : (box13231_3_gram44_run0.bind (run row13231Orientation.signs 6 0x2094927442b3b25390525042)) = box13231_3_gram44_run32 := by decide +kernel

private theorem box13231_3_gram44_run : box13231_3_gram42_right.bind (run row13231Orientation.signs 38 0x2094927442b3b2539052504272a1927172403240213092a642a6a29695b354b342535043927172a032a0a23072304210b3a7a0b49384a37493749174b074907454b384737143b04370434031) = box13231_3_gram44_run32 :=
  run_from_eq row13231Orientation.signs 32 6 0x2094927442b3b2539052504272a1927172403240213092a642a6a29695b354b342535043927172a032a0a23072304210b3a7a0b49384a37493749174b074907454b384737143b04370434031 box13231_3_gram44_run0_eq (box13231_3_gram44_run32_eq)

def box13231_3_gram44 : Tree 12 := .close 38 0x2094927442b3b2539052504272a1927172403240213092a642a6a29695b354b342535043927172a032a0a23072304210b3a7a0b49384a37493749174b074907454b384737143b04370434031
private theorem box13231_3_gram44_checked : box13231_3_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram44_run (by decide +kernel)

def box13231_3_gram42 : Tree 12 := .split 6 0x649792a6a296a3b4ba74a974 3 4 (75714940659642) box13231_3_gram43 box13231_3_gram44
private theorem box13231_3_gram42_checked : box13231_3_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram42_run box13231_3_gram42_left_eq box13231_3_gram42_right_eq box13231_3_gram43_checked box13231_3_gram44_checked

private def box13231_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram41_right.bind (run row13231Orientation.signs 30 0x32baa29692a442b3b253324042a6a2964253927172a03240b3a742a6a296a37454b3927172a092a6a296a3b4a0b4ba74a974b3749174b07471437043))).map Grid.toRows)
private def box13231_3_gram45_run0 : Option (Grid 12) := box13231_3_gram45_run0Rows.map Grid.ofRows
private theorem box13231_3_gram45_run0_eq : (box13231_3_gram41_right.bind (run row13231Orientation.signs 30 0x32baa29692a442b3b253324042a6a2964253927172a03240b3a742a6a296a37454b3927172a092a6a296a3b4a0b4ba74a974b3749174b07471437043)) = box13231_3_gram45_run0 := by decide +kernel

private theorem box13231_3_gram45_run : box13231_3_gram41_right.bind (run row13231Orientation.signs 30 0x32baa29692a442b3b253324042a6a2964253927172a03240b3a742a6a296a37454b3927172a092a6a296a3b4a0b4ba74a974b3749174b07471437043) = box13231_3_gram45_run0 :=
  box13231_3_gram45_run0_eq

def box13231_3_gram45 : Tree 12 := .close 30 0x32baa29692a442b3b253324042a6a2964253927172a03240b3a742a6a296a37454b3927172a092a6a296a3b4a0b4ba74a974b3749174b07471437043
private theorem box13231_3_gram45_checked : box13231_3_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram45_run (by decide +kernel)

def box13231_3_gram41 : Tree 12 := .split 6 0x72304210b043704390414031 4 7 (-82090393066412) box13231_3_gram42 box13231_3_gram45
private theorem box13231_3_gram41_checked : box13231_3_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram40_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram41_run box13231_3_gram41_left_eq box13231_3_gram41_right_eq box13231_3_gram42_checked box13231_3_gram45_checked

private def box13231_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram40_right.bind (run row13231Orientation.signs 15 0x40314310708380434031431050b38473b043403143104031431090414031))).map Grid.toRows)
private def box13231_3_gram46_run0 : Option (Grid 12) := box13231_3_gram46_run0Rows.map Grid.ofRows
private theorem box13231_3_gram46_run0_eq : (box13231_3_gram40_right.bind (run row13231Orientation.signs 15 0x40314310708380434031431050b38473b043403143104031431090414031)) = box13231_3_gram46_run0 := by decide +kernel

private theorem box13231_3_gram46_run : box13231_3_gram40_right.bind (run row13231Orientation.signs 15 0x40314310708380434031431050b38473b043403143104031431090414031) = box13231_3_gram46_run0 :=
  box13231_3_gram46_run0_eq

private def box13231_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram46_run0 0 0 4 7 (-82090393066412) false).map Grid.toRows)
private def box13231_3_gram46_left : Option (Grid 12) := box13231_3_gram46_leftRows.map Grid.ofRows
private theorem box13231_3_gram46_left_eq : splitChild? row13231Orientation.signs box13231_3_gram46_run0 0 0 4 7 (-82090393066412) false = box13231_3_gram46_left := by decide +kernel

private def box13231_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram46_run0 0 0 4 7 (-82090393066412) true).map Grid.toRows)
private def box13231_3_gram46_right : Option (Grid 12) := box13231_3_gram46_rightRows.map Grid.ofRows
private theorem box13231_3_gram46_right_eq : splitChild? row13231Orientation.signs box13231_3_gram46_run0 0 0 4 7 (-82090393066412) true = box13231_3_gram46_right := by decide +kernel

private def box13231_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram46_left.bind (run row13231Orientation.signs 32 0x209492b342b3b253b35290529271b2907240213072104210321072b9219792a6b28582a072a0b840a2307230a296a0b4b9a4ba74a974a3749174b074907484737043504340314310))).map Grid.toRows)
private def box13231_3_gram47_run0 : Option (Grid 12) := box13231_3_gram47_run0Rows.map Grid.ofRows
private theorem box13231_3_gram47_run0_eq : (box13231_3_gram46_left.bind (run row13231Orientation.signs 32 0x209492b342b3b253b35290529271b2907240213072104210321072b9219792a6b28582a072a0b840a2307230a296a0b4b9a4ba74a974a3749174b074907484737043504340314310)) = box13231_3_gram47_run0 := by decide +kernel

private def box13231_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram47_run0.bind (run row13231Orientation.signs 4 0x209492b342b3b253))).map Grid.toRows)
private def box13231_3_gram47_run32 : Option (Grid 12) := box13231_3_gram47_run32Rows.map Grid.ofRows
private theorem box13231_3_gram47_run32_eq : (box13231_3_gram47_run0.bind (run row13231Orientation.signs 4 0x209492b342b3b253)) = box13231_3_gram47_run32 := by decide +kernel

private theorem box13231_3_gram47_run : box13231_3_gram46_left.bind (run row13231Orientation.signs 36 0x209492b342b3b253b35290529271b2907240213072104210321072b9219792a6b28582a072a0b840a2307230a296a0b4b9a4ba74a974a3749174b074907484737043504340314310) = box13231_3_gram47_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x209492b342b3b253b35290529271b2907240213072104210321072b9219792a6b28582a072a0b840a2307230a296a0b4b9a4ba74a974a3749174b074907484737043504340314310 box13231_3_gram47_run0_eq (box13231_3_gram47_run32_eq)

def box13231_3_gram47 : Tree 12 := .close 36 0x209492b342b3b253b35290529271b2907240213072104210321072b9219792a6b28582a072a0b840a2307230a296a0b4b9a4ba74a974a3749174b074907484737043504340314310
private theorem box13231_3_gram47_checked : box13231_3_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram46_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram47_run (by decide +kernel)

private def box13231_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram46_right.bind (run row13231Orientation.signs 16 0x3120219792a672a0a2307230a296a0b4a3949384a9749174b074847371437043))).map Grid.toRows)
private def box13231_3_gram48_run0 : Option (Grid 12) := box13231_3_gram48_run0Rows.map Grid.ofRows
private theorem box13231_3_gram48_run0_eq : (box13231_3_gram46_right.bind (run row13231Orientation.signs 16 0x3120219792a672a0a2307230a296a0b4a3949384a9749174b074847371437043)) = box13231_3_gram48_run0 := by decide +kernel

private theorem box13231_3_gram48_run : box13231_3_gram46_right.bind (run row13231Orientation.signs 16 0x3120219792a672a0a2307230a296a0b4a3949384a9749174b074847371437043) = box13231_3_gram48_run0 :=
  box13231_3_gram48_run0_eq

def box13231_3_gram48 : Tree 12 := .close 16 0x3120219792a672a0a2307230a296a0b4a3949384a9749174b074847371437043
private theorem box13231_3_gram48_checked : box13231_3_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram48_run (by decide +kernel)

def box13231_3_gram46 : Tree 12 := .split 15 0x40314310708380434031431050b38473b043403143104031431090414031 4 7 (-82090393066412) box13231_3_gram47 box13231_3_gram48
private theorem box13231_3_gram46_checked : box13231_3_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box13231_3_gram46_run box13231_3_gram46_left_eq box13231_3_gram46_right_eq box13231_3_gram47_checked box13231_3_gram48_checked

def box13231_3_gram40 : Tree 12 := .split 4 0xb041a9b7b1a7ba74 3 4 (87492275760242) box13231_3_gram41 box13231_3_gram46
private theorem box13231_3_gram40_checked : box13231_3_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram40_run box13231_3_gram40_left_eq box13231_3_gram40_right_eq box13231_3_gram41_checked box13231_3_gram46_checked

private def box13231_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_3_gram49_run0 : Option (Grid 12) := box13231_3_gram49_run0Rows.map Grid.ofRows
private theorem box13231_3_gram49_run0_eq : (box13231_3_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_3_gram49_run0 := by decide +kernel

private theorem box13231_3_gram49_run : box13231_3_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_3_gram49_run0 :=
  box13231_3_gram49_run0_eq

def box13231_3_gram49 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_3_gram49_checked : box13231_3_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram49_run (by decide +kernel)

def box13231_3_gram39 : Tree 12 := .split 0 0x0 4 7 (-60336350429822) box13231_3_gram40 box13231_3_gram49
private theorem box13231_3_gram39_checked : box13231_3_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box13231_3_gram39_run box13231_3_gram39_left_eq box13231_3_gram39_right_eq box13231_3_gram40_checked box13231_3_gram49_checked

def box13231_3_gram25 : Tree 12 := .split 0 0x0 3 4 (63937605559042) box13231_3_gram26 box13231_3_gram39
theorem box13231_3_gram25_checked : box13231_3_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_3_gram25_run box13231_3_gram25_left_eq box13231_3_gram25_right_eq box13231_3_gram26_checked box13231_3_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
