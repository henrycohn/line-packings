module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27788_6_start : Option (Grid 12) := box27788_6_startRows.map Grid.ofRows
private theorem box27788_6_start_eq : (some (angleStart row27788Pattern row27788Cuts (206004498580110, 206373934487043))) = box27788_6_start := by decide +kernel

private def box27788_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130))).map Grid.toRows)
private def box27788_6_gram0_run0 : Option (Grid 12) := box27788_6_gram0_run0Rows.map Grid.ofRows
private theorem box27788_6_gram0_run0_eq : (box27788_6_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130)) = box27788_6_gram0_run0 := by decide +kernel

private theorem box27788_6_gram0_run : box27788_6_start.bind (run row27788Orientation.signs 5 0x21303210b18343902130) = box27788_6_gram0_run0 :=
  box27788_6_gram0_run0_eq

private def box27788_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram0_run0 0 0 4 8 (-108021615603144) false).map Grid.toRows)
private def box27788_6_gram0_left : Option (Grid 12) := box27788_6_gram0_leftRows.map Grid.ofRows
private theorem box27788_6_gram0_left_eq : splitChild? row27788Orientation.signs box27788_6_gram0_run0 0 0 4 8 (-108021615603144) false = box27788_6_gram0_left := by decide +kernel

private def box27788_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram0_run0 0 0 4 8 (-108021615603144) true).map Grid.toRows)
private def box27788_6_gram0_right : Option (Grid 12) := box27788_6_gram0_rightRows.map Grid.ofRows
private theorem box27788_6_gram0_right_eq : splitChild? row27788Orientation.signs box27788_6_gram0_run0 0 0 4 8 (-108021615603144) true = box27788_6_gram0_right := by decide +kernel

private def box27788_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381))).map Grid.toRows)
private def box27788_6_gram1_run0 : Option (Grid 12) := box27788_6_gram1_run0Rows.map Grid.ofRows
private theorem box27788_6_gram1_run0_eq : (box27788_6_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381)) = box27788_6_gram1_run0 := by decide +kernel

private theorem box27788_6_gram1_run : box27788_6_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381) = box27788_6_gram1_run0 :=
  box27788_6_gram1_run0_eq

private def box27788_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram1_run0 0 0 3 4 (92932066976288) false).map Grid.toRows)
private def box27788_6_gram1_left : Option (Grid 12) := box27788_6_gram1_leftRows.map Grid.ofRows
private theorem box27788_6_gram1_left_eq : splitChild? row27788Orientation.signs box27788_6_gram1_run0 0 0 3 4 (92932066976288) false = box27788_6_gram1_left := by decide +kernel

private def box27788_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram1_run0 0 0 3 4 (92932066976288) true).map Grid.toRows)
private def box27788_6_gram1_right : Option (Grid 12) := box27788_6_gram1_rightRows.map Grid.ofRows
private theorem box27788_6_gram1_right_eq : splitChild? row27788Orientation.signs box27788_6_gram1_run0 0 0 3 4 (92932066976288) true = box27788_6_gram1_right := by decide +kernel

private def box27788_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram1_left.bind (run row27788Orientation.signs 32 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b28182718230213092b721949742b2818271924032408230213092b721949742b281827140314390924032408230213092b7219498749742b2818271903140314390924032408230213092b7219491439742b281827190314031439032408230213092b791439742b281903140314390924032402130b19492439143403143903240923140313240))).map Grid.toRows)
private def box27788_6_gram2_run0 : Option (Grid 12) := box27788_6_gram2_run0Rows.map Grid.ofRows
private theorem box27788_6_gram2_run0_eq : (box27788_6_gram1_left.bind (run row27788Orientation.signs 32 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b28182718230213092b721949742b2818271924032408230213092b721949742b281827140314390924032408230213092b7219498749742b2818271903140314390924032408230213092b7219491439742b281827190314031439032408230213092b791439742b281903140314390924032402130b19492439143403143903240923140313240)) = box27788_6_gram2_run0 := by decide +kernel

private def box27788_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram2_run0.bind (run row27788Orientation.signs 32 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b28182718230213092b721949742b2818271924032408230213092b721949742b281827140314390924032408230213092b7219498749742b2818271903140314390924032408230))).map Grid.toRows)
private def box27788_6_gram2_run32 : Option (Grid 12) := box27788_6_gram2_run32Rows.map Grid.ofRows
private theorem box27788_6_gram2_run32_eq : (box27788_6_gram2_run0.bind (run row27788Orientation.signs 32 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b28182718230213092b721949742b2818271924032408230213092b721949742b281827140314390924032408230213092b7219498749742b2818271903140314390924032408230)) = box27788_6_gram2_run32 := by decide +kernel

private def box27788_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram2_run32.bind (run row27788Orientation.signs 19 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b281827182302130))).map Grid.toRows)
private def box27788_6_gram2_run64 : Option (Grid 12) := box27788_6_gram2_run64Rows.map Grid.ofRows
private theorem box27788_6_gram2_run64_eq : (box27788_6_gram2_run32.bind (run row27788Orientation.signs 19 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b281827182302130)) = box27788_6_gram2_run64 := by decide +kernel

private theorem box27788_6_gram2_run : box27788_6_gram1_left.bind (run row27788Orientation.signs 83 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b28182718230213092b721949742b2818271924032408230213092b721949742b281827140314390924032408230213092b7219498749742b2818271903140314390924032408230213092b7219491439742b281827190314031439032408230213092b791439742b281903140314390924032402130b19492439143403143903240923140313240) = box27788_6_gram2_run64 :=
  run_from_eq row27788Orientation.signs 32 51 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b28182718230213092b721949742b2818271924032408230213092b721949742b281827140314390924032408230213092b7219498749742b2818271903140314390924032408230213092b7219491439742b281827190314031439032408230213092b791439742b281903140314390924032402130b19492439143403143903240923140313240 box27788_6_gram2_run0_eq (run_from_eq row27788Orientation.signs 32 19 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b28182718230213092b721949742b2818271924032408230213092b721949742b281827140314390924032408230213092b7219498749742b2818271903140314390924032408230 box27788_6_gram2_run32_eq (box27788_6_gram2_run64_eq))

private def box27788_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram2_run64 0 0 4 8 (-145610800981466) false).map Grid.toRows)
private def box27788_6_gram2_left : Option (Grid 12) := box27788_6_gram2_leftRows.map Grid.ofRows
private theorem box27788_6_gram2_left_eq : splitChild? row27788Orientation.signs box27788_6_gram2_run64 0 0 4 8 (-145610800981466) false = box27788_6_gram2_left := by decide +kernel

private def box27788_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram2_run64 0 0 4 8 (-145610800981466) true).map Grid.toRows)
private def box27788_6_gram2_right : Option (Grid 12) := box27788_6_gram2_rightRows.map Grid.ofRows
private theorem box27788_6_gram2_right_eq : splitChild? row27788Orientation.signs box27788_6_gram2_run64 0 0 4 8 (-145610800981466) true = box27788_6_gram2_right := by decide +kernel

private def box27788_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram2_left.bind (run row27788Orientation.signs 3 0x40b9b498b072))).map Grid.toRows)
private def box27788_6_gram3_run0 : Option (Grid 12) := box27788_6_gram3_run0Rows.map Grid.ofRows
private theorem box27788_6_gram3_run0_eq : (box27788_6_gram2_left.bind (run row27788Orientation.signs 3 0x40b9b498b072)) = box27788_6_gram3_run0 := by decide +kernel

private theorem box27788_6_gram3_run : box27788_6_gram2_left.bind (run row27788Orientation.signs 3 0x40b9b498b072) = box27788_6_gram3_run0 :=
  box27788_6_gram3_run0_eq

def box27788_6_gram3 : Tree 12 := .close 3 0x40b9b498b072
private theorem box27788_6_gram3_checked : box27788_6_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_6_gram3_run (by decide +kernel)

private def box27788_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram2_right.bind (run row27788Orientation.signs 9 0x40b9b07270424290b42092b7b0949784b420))).map Grid.toRows)
private def box27788_6_gram4_run0 : Option (Grid 12) := box27788_6_gram4_run0Rows.map Grid.ofRows
private theorem box27788_6_gram4_run0_eq : (box27788_6_gram2_right.bind (run row27788Orientation.signs 9 0x40b9b07270424290b42092b7b0949784b420)) = box27788_6_gram4_run0 := by decide +kernel

private theorem box27788_6_gram4_run : box27788_6_gram2_right.bind (run row27788Orientation.signs 9 0x40b9b07270424290b42092b7b0949784b420) = box27788_6_gram4_run0 :=
  box27788_6_gram4_run0_eq

def box27788_6_gram4 : Tree 12 := .close 9 0x40b9b07270424290b42092b7b0949784b420
private theorem box27788_6_gram4_checked : box27788_6_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27788_6_gram4_run (by decide +kernel)

def box27788_6_gram2 : Tree 12 := .split 83 0xb294b094b4987094974298b092b7b0948093b0729742b29492b7b2947094b28182718230213092b721949742b2818271924032408230213092b721949742b281827140314390924032408230213092b7219498749742b2818271903140314390924032408230213092b7219491439742b281827190314031439032408230213092b791439742b281903140314390924032402130b19492439143403143903240923140313240 4 8 (-145610800981466) box27788_6_gram3 box27788_6_gram4
private theorem box27788_6_gram2_checked : box27788_6_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_6_gram2_run box27788_6_gram2_left_eq box27788_6_gram2_right_eq box27788_6_gram3_checked box27788_6_gram4_checked

private def box27788_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram1_right.bind (run row27788Orientation.signs 32 0x943232414321429092b7b2949742b281827142319240213097a892b7a78421439742b28142319240324084302130b194b1739843914380437342923140313240))).map Grid.toRows)
private def box27788_6_gram5_run0 : Option (Grid 12) := box27788_6_gram5_run0Rows.map Grid.ofRows
private theorem box27788_6_gram5_run0_eq : (box27788_6_gram1_right.bind (run row27788Orientation.signs 32 0x943232414321429092b7b2949742b281827142319240213097a892b7a78421439742b28142319240324084302130b194b1739843914380437342923140313240)) = box27788_6_gram5_run0 := by decide +kernel

private theorem box27788_6_gram5_run : box27788_6_gram1_right.bind (run row27788Orientation.signs 32 0x943232414321429092b7b2949742b281827142319240213097a892b7a78421439742b28142319240324084302130b194b1739843914380437342923140313240) = box27788_6_gram5_run0 :=
  box27788_6_gram5_run0_eq

def box27788_6_gram5 : Tree 12 := .close 32 0x943232414321429092b7b2949742b281827142319240213097a892b7a78421439742b28142319240324084302130b194b1739843914380437342923140313240
private theorem box27788_6_gram5_checked : box27788_6_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_6_gram5_run (by decide +kernel)

def box27788_6_gram1 : Tree 12 := .split 6 0x923021303240b49891434381 3 4 (92932066976288) box27788_6_gram2 box27788_6_gram5
private theorem box27788_6_gram1_checked : box27788_6_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_6_gram1_run box27788_6_gram1_left_eq box27788_6_gram1_right_eq box27788_6_gram2_checked box27788_6_gram5_checked

private def box27788_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram0_right.bind (run row27788Orientation.signs 3 0xba74b487a784))).map Grid.toRows)
private def box27788_6_gram6_run0 : Option (Grid 12) := box27788_6_gram6_run0Rows.map Grid.ofRows
private theorem box27788_6_gram6_run0_eq : (box27788_6_gram0_right.bind (run row27788Orientation.signs 3 0xba74b487a784)) = box27788_6_gram6_run0 := by decide +kernel

private theorem box27788_6_gram6_run : box27788_6_gram0_right.bind (run row27788Orientation.signs 3 0xba74b487a784) = box27788_6_gram6_run0 :=
  box27788_6_gram6_run0_eq

private def box27788_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram6_run0 0 0 3 4 (125662517885304) false).map Grid.toRows)
private def box27788_6_gram6_left : Option (Grid 12) := box27788_6_gram6_leftRows.map Grid.ofRows
private theorem box27788_6_gram6_left_eq : splitChild? row27788Orientation.signs box27788_6_gram6_run0 0 0 3 4 (125662517885304) false = box27788_6_gram6_left := by decide +kernel

private def box27788_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram6_run0 0 0 3 4 (125662517885304) true).map Grid.toRows)
private def box27788_6_gram6_right : Option (Grid 12) := box27788_6_gram6_rightRows.map Grid.ofRows
private theorem box27788_6_gram6_right_eq : splitChild? row27788Orientation.signs box27788_6_gram6_run0 0 0 3 4 (125662517885304) true = box27788_6_gram6_right := by decide +kernel

private def box27788_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram6_left.bind (run row27788Orientation.signs 8 0x97429240923192302130b19491433240))).map Grid.toRows)
private def box27788_6_gram7_run0 : Option (Grid 12) := box27788_6_gram7_run0Rows.map Grid.ofRows
private theorem box27788_6_gram7_run0_eq : (box27788_6_gram6_left.bind (run row27788Orientation.signs 8 0x97429240923192302130b19491433240)) = box27788_6_gram7_run0 := by decide +kernel

private theorem box27788_6_gram7_run : box27788_6_gram6_left.bind (run row27788Orientation.signs 8 0x97429240923192302130b19491433240) = box27788_6_gram7_run0 :=
  box27788_6_gram7_run0_eq

private def box27788_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram7_run0 0 0 4 8 (-66271221443009) false).map Grid.toRows)
private def box27788_6_gram7_left : Option (Grid 12) := box27788_6_gram7_leftRows.map Grid.ofRows
private theorem box27788_6_gram7_left_eq : splitChild? row27788Orientation.signs box27788_6_gram7_run0 0 0 4 8 (-66271221443009) false = box27788_6_gram7_left := by decide +kernel

private def box27788_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram7_run0 0 0 4 8 (-66271221443009) true).map Grid.toRows)
private def box27788_6_gram7_right : Option (Grid 12) := box27788_6_gram7_rightRows.map Grid.ofRows
private theorem box27788_6_gram7_right_eq : splitChild? row27788Orientation.signs box27788_6_gram7_run0 0 0 4 8 (-66271221443009) true = box27788_6_gram7_right := by decide +kernel

private def box27788_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram7_left.bind (run row27788Orientation.signs 7 0x92b7974292b7974292b7b2818274))).map Grid.toRows)
private def box27788_6_gram8_run0 : Option (Grid 12) := box27788_6_gram8_run0Rows.map Grid.ofRows
private theorem box27788_6_gram8_run0_eq : (box27788_6_gram7_left.bind (run row27788Orientation.signs 7 0x92b7974292b7974292b7b2818274)) = box27788_6_gram8_run0 := by decide +kernel

private theorem box27788_6_gram8_run : box27788_6_gram7_left.bind (run row27788Orientation.signs 7 0x92b7974292b7974292b7b2818274) = box27788_6_gram8_run0 :=
  box27788_6_gram8_run0_eq

private def box27788_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram8_run0 0 0 3 4 (85459902114121) false).map Grid.toRows)
private def box27788_6_gram8_left : Option (Grid 12) := box27788_6_gram8_leftRows.map Grid.ofRows
private theorem box27788_6_gram8_left_eq : splitChild? row27788Orientation.signs box27788_6_gram8_run0 0 0 3 4 (85459902114121) false = box27788_6_gram8_left := by decide +kernel

private def box27788_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram8_run0 0 0 3 4 (85459902114121) true).map Grid.toRows)
private def box27788_6_gram8_right : Option (Grid 12) := box27788_6_gram8_rightRows.map Grid.ofRows
private theorem box27788_6_gram8_right_eq : splitChild? row27788Orientation.signs box27788_6_gram8_run0 0 0 3 4 (85459902114121) true = box27788_6_gram8_right := by decide +kernel

private def box27788_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram8_left.bind (run row27788Orientation.signs 19 0x40b9b072b420b294b09470949043b0729742b281b071403143909240b1947094824391434031))).map Grid.toRows)
private def box27788_6_gram9_run0 : Option (Grid 12) := box27788_6_gram9_run0Rows.map Grid.ofRows
private theorem box27788_6_gram9_run0_eq : (box27788_6_gram8_left.bind (run row27788Orientation.signs 19 0x40b9b072b420b294b09470949043b0729742b281b071403143909240b1947094824391434031)) = box27788_6_gram9_run0 := by decide +kernel

private theorem box27788_6_gram9_run : box27788_6_gram8_left.bind (run row27788Orientation.signs 19 0x40b9b072b420b294b09470949043b0729742b281b071403143909240b1947094824391434031) = box27788_6_gram9_run0 :=
  box27788_6_gram9_run0_eq

def box27788_6_gram9 : Tree 12 := .close 19 0x40b9b072b420b294b09470949043b0729742b281b071403143909240b1947094824391434031
private theorem box27788_6_gram9_checked : box27788_6_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27788_6_gram9_run (by decide +kernel)

private def box27788_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram8_right.bind (run row27788Orientation.signs 26 0xb493b492b372734242312130b42042b992b7b294b094b0729742b281b071924032402130b394b1947094b1739143734240313240))).map Grid.toRows)
private def box27788_6_gram10_run0 : Option (Grid 12) := box27788_6_gram10_run0Rows.map Grid.ofRows
private theorem box27788_6_gram10_run0_eq : (box27788_6_gram8_right.bind (run row27788Orientation.signs 26 0xb493b492b372734242312130b42042b992b7b294b094b0729742b281b071924032402130b394b1947094b1739143734240313240)) = box27788_6_gram10_run0 := by decide +kernel

private theorem box27788_6_gram10_run : box27788_6_gram8_right.bind (run row27788Orientation.signs 26 0xb493b492b372734242312130b42042b992b7b294b094b0729742b281b071924032402130b394b1947094b1739143734240313240) = box27788_6_gram10_run0 :=
  box27788_6_gram10_run0_eq

def box27788_6_gram10 : Tree 12 := .close 26 0xb493b492b372734242312130b42042b992b7b294b094b0729742b281b071924032402130b394b1947094b1739143734240313240
private theorem box27788_6_gram10_checked : box27788_6_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27788_6_gram10_run (by decide +kernel)

def box27788_6_gram8 : Tree 12 := .split 7 0x92b7974292b7974292b7b2818274 3 4 (85459902114121) box27788_6_gram9 box27788_6_gram10
private theorem box27788_6_gram8_checked : box27788_6_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27788_6_gram8_run box27788_6_gram8_left_eq box27788_6_gram8_right_eq box27788_6_gram9_checked box27788_6_gram10_checked

private def box27788_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram7_right.bind (run row27788Orientation.signs 16 0x82718241823142902130321092bab2a992b784a7ba87a287a784b28421848274))).map Grid.toRows)
private def box27788_6_gram11_run0 : Option (Grid 12) := box27788_6_gram11_run0Rows.map Grid.ofRows
private theorem box27788_6_gram11_run0_eq : (box27788_6_gram7_right.bind (run row27788Orientation.signs 16 0x82718241823142902130321092bab2a992b784a7ba87a287a784b28421848274)) = box27788_6_gram11_run0 := by decide +kernel

private theorem box27788_6_gram11_run : box27788_6_gram7_right.bind (run row27788Orientation.signs 16 0x82718241823142902130321092bab2a992b784a7ba87a287a784b28421848274) = box27788_6_gram11_run0 :=
  box27788_6_gram11_run0_eq

def box27788_6_gram11 : Tree 12 := .close 16 0x82718241823142902130321092bab2a992b784a7ba87a287a784b28421848274
private theorem box27788_6_gram11_checked : box27788_6_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27788_6_gram11_run (by decide +kernel)

def box27788_6_gram7 : Tree 12 := .split 8 0x97429240923192302130b19491433240 4 8 (-66271221443009) box27788_6_gram8 box27788_6_gram11
private theorem box27788_6_gram7_checked : box27788_6_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27788_6_gram7_run box27788_6_gram7_left_eq box27788_6_gram7_right_eq box27788_6_gram8_checked box27788_6_gram11_checked

private theorem box27788_6_gram12_run : box27788_6_gram6_right.bind (run row27788Orientation.signs 0 0x0) = box27788_6_gram6_right :=
  run_from_zero row27788Orientation.signs 0 box27788_6_gram6_right

private def box27788_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram6_right 0 0 4 8 (-66271221443009) false).map Grid.toRows)
private def box27788_6_gram12_left : Option (Grid 12) := box27788_6_gram12_leftRows.map Grid.ofRows
private theorem box27788_6_gram12_left_eq : splitChild? row27788Orientation.signs box27788_6_gram6_right 0 0 4 8 (-66271221443009) false = box27788_6_gram12_left := by decide +kernel

private def box27788_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram6_right 0 0 4 8 (-66271221443009) true).map Grid.toRows)
private def box27788_6_gram12_right : Option (Grid 12) := box27788_6_gram12_rightRows.map Grid.ofRows
private theorem box27788_6_gram12_right_eq : splitChild? row27788Orientation.signs box27788_6_gram6_right 0 0 4 8 (-66271221443009) true = box27788_6_gram12_right := by decide +kernel

private def box27788_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram12_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381))).map Grid.toRows)
private def box27788_6_gram13_run0 : Option (Grid 12) := box27788_6_gram13_run0Rows.map Grid.ofRows
private theorem box27788_6_gram13_run0_eq : (box27788_6_gram12_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381)) = box27788_6_gram13_run0 := by decide +kernel

private theorem box27788_6_gram13_run : box27788_6_gram12_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381) = box27788_6_gram13_run0 :=
  box27788_6_gram13_run0_eq

private def box27788_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram13_run0 0 0 3 4 (150664826691900) false).map Grid.toRows)
private def box27788_6_gram13_left : Option (Grid 12) := box27788_6_gram13_leftRows.map Grid.ofRows
private theorem box27788_6_gram13_left_eq : splitChild? row27788Orientation.signs box27788_6_gram13_run0 0 0 3 4 (150664826691900) false = box27788_6_gram13_left := by decide +kernel

private def box27788_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_6_gram13_run0 0 0 3 4 (150664826691900) true).map Grid.toRows)
private def box27788_6_gram13_right : Option (Grid 12) := box27788_6_gram13_rightRows.map Grid.ofRows
private theorem box27788_6_gram13_right_eq : splitChild? row27788Orientation.signs box27788_6_gram13_run0 0 0 3 4 (150664826691900) true = box27788_6_gram13_right := by decide +kernel

private def box27788_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram13_left.bind (run row27788Orientation.signs 12 0xb07270427032b281324142312130b194b094914340313240))).map Grid.toRows)
private def box27788_6_gram14_run0 : Option (Grid 12) := box27788_6_gram14_run0Rows.map Grid.ofRows
private theorem box27788_6_gram14_run0_eq : (box27788_6_gram13_left.bind (run row27788Orientation.signs 12 0xb07270427032b281324142312130b194b094914340313240)) = box27788_6_gram14_run0 := by decide +kernel

private theorem box27788_6_gram14_run : box27788_6_gram13_left.bind (run row27788Orientation.signs 12 0xb07270427032b281324142312130b194b094914340313240) = box27788_6_gram14_run0 :=
  box27788_6_gram14_run0_eq

def box27788_6_gram14 : Tree 12 := .close 12 0xb07270427032b281324142312130b194b094914340313240
private theorem box27788_6_gram14_checked : box27788_6_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27788_6_gram14_run (by decide +kernel)

private def box27788_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram13_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_6_gram15_run0 : Option (Grid 12) := box27788_6_gram15_run0Rows.map Grid.ofRows
private theorem box27788_6_gram15_run0_eq : (box27788_6_gram13_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_6_gram15_run0 := by decide +kernel

private theorem box27788_6_gram15_run : box27788_6_gram13_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_6_gram15_run0 :=
  box27788_6_gram15_run0_eq

def box27788_6_gram15 : Tree 12 := .close 1 0x8043
private theorem box27788_6_gram15_checked : box27788_6_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27788_6_gram15_run (by decide +kernel)

def box27788_6_gram13 : Tree 12 := .split 5 0xb08380434031b3944381 3 4 (150664826691900) box27788_6_gram14 box27788_6_gram15
private theorem box27788_6_gram13_checked : box27788_6_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27788_6_gram13_run box27788_6_gram13_left_eq box27788_6_gram13_right_eq box27788_6_gram14_checked box27788_6_gram15_checked

private def box27788_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_6_gram12_right.bind (run row27788Orientation.signs 16 0x807270427032824132414231403143212130321043b984a7b487a78421848274))).map Grid.toRows)
private def box27788_6_gram16_run0 : Option (Grid 12) := box27788_6_gram16_run0Rows.map Grid.ofRows
private theorem box27788_6_gram16_run0_eq : (box27788_6_gram12_right.bind (run row27788Orientation.signs 16 0x807270427032824132414231403143212130321043b984a7b487a78421848274)) = box27788_6_gram16_run0 := by decide +kernel

private theorem box27788_6_gram16_run : box27788_6_gram12_right.bind (run row27788Orientation.signs 16 0x807270427032824132414231403143212130321043b984a7b487a78421848274) = box27788_6_gram16_run0 :=
  box27788_6_gram16_run0_eq

def box27788_6_gram16 : Tree 12 := .close 16 0x807270427032824132414231403143212130321043b984a7b487a78421848274
private theorem box27788_6_gram16_checked : box27788_6_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27788_6_gram16_run (by decide +kernel)

def box27788_6_gram12 : Tree 12 := .split 0 0x0 4 8 (-66271221443009) box27788_6_gram13 box27788_6_gram16
private theorem box27788_6_gram12_checked : box27788_6_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27788_6_gram12_run box27788_6_gram12_left_eq box27788_6_gram12_right_eq box27788_6_gram13_checked box27788_6_gram16_checked

def box27788_6_gram6 : Tree 12 := .split 3 0xba74b487a784 3 4 (125662517885304) box27788_6_gram7 box27788_6_gram12
private theorem box27788_6_gram6_checked : box27788_6_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_6_gram6_run box27788_6_gram6_left_eq box27788_6_gram6_right_eq box27788_6_gram7_checked box27788_6_gram12_checked

def box27788_6_gram0 : Tree 12 := .split 5 0x21303210b18343902130 4 8 (-108021615603144) box27788_6_gram1 box27788_6_gram6
private theorem box27788_6_gram0_checked : box27788_6_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_6_start = true :=
  Tree.checkToFrom_split_eq box27788_6_gram0_run box27788_6_gram0_left_eq box27788_6_gram0_right_eq box27788_6_gram1_checked box27788_6_gram6_checked

def box27788_6 : CoherenceTree 12 := .box box27788_6_gram0

theorem box27788_6_checked : box27788_6.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27788_6_gram0)
    box27788_6_start_eq box27788_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
