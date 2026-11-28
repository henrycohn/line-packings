module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27788_8_start : Option (Grid 12) := box27788_8_startRows.map Grid.ofRows
private theorem box27788_8_start_eq : (some (angleStart row27788Pattern row27788Cuts (206743370393976, 207112806300908))) = box27788_8_start := by decide +kernel

private def box27788_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_start.bind (run row27788Orientation.signs 3 0x321043902130))).map Grid.toRows)
private def box27788_8_gram0_run0 : Option (Grid 12) := box27788_8_gram0_run0Rows.map Grid.ofRows
private theorem box27788_8_gram0_run0_eq : (box27788_8_start.bind (run row27788Orientation.signs 3 0x321043902130)) = box27788_8_gram0_run0 := by decide +kernel

private theorem box27788_8_gram0_run : box27788_8_start.bind (run row27788Orientation.signs 3 0x321043902130) = box27788_8_gram0_run0 :=
  box27788_8_gram0_run0_eq

private def box27788_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram0_run0 0 0 4 8 (-108295427485409) false).map Grid.toRows)
private def box27788_8_gram0_left : Option (Grid 12) := box27788_8_gram0_leftRows.map Grid.ofRows
private theorem box27788_8_gram0_left_eq : splitChild? row27788Orientation.signs box27788_8_gram0_run0 0 0 4 8 (-108295427485409) false = box27788_8_gram0_left := by decide +kernel

private def box27788_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram0_run0 0 0 4 8 (-108295427485409) true).map Grid.toRows)
private def box27788_8_gram0_right : Option (Grid 12) := box27788_8_gram0_rightRows.map Grid.ofRows
private theorem box27788_8_gram0_right_eq : splitChild? row27788Orientation.signs box27788_8_gram0_run0 0 0 4 8 (-108295427485409) true = box27788_8_gram0_right := by decide +kernel

private def box27788_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381))).map Grid.toRows)
private def box27788_8_gram1_run0 : Option (Grid 12) := box27788_8_gram1_run0Rows.map Grid.ofRows
private theorem box27788_8_gram1_run0_eq : (box27788_8_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381)) = box27788_8_gram1_run0 := by decide +kernel

private theorem box27788_8_gram1_run : box27788_8_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381) = box27788_8_gram1_run0 :=
  box27788_8_gram1_run0_eq

private def box27788_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram1_run0 0 0 3 4 (93254541478728) false).map Grid.toRows)
private def box27788_8_gram1_left : Option (Grid 12) := box27788_8_gram1_leftRows.map Grid.ofRows
private theorem box27788_8_gram1_left_eq : splitChild? row27788Orientation.signs box27788_8_gram1_run0 0 0 3 4 (93254541478728) false = box27788_8_gram1_left := by decide +kernel

private def box27788_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram1_run0 0 0 3 4 (93254541478728) true).map Grid.toRows)
private def box27788_8_gram1_right : Option (Grid 12) := box27788_8_gram1_rightRows.map Grid.ofRows
private theorem box27788_8_gram1_right_eq : splitChild? row27788Orientation.signs box27788_8_gram1_run0 0 0 3 4 (93254541478728) true = box27788_8_gram1_right := by decide +kernel

private def box27788_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram1_left.bind (run row27788Orientation.signs 23 0x809398439742b281403143909240213092b790439742b28140314390924032402130b19492439143923140313240))).map Grid.toRows)
private def box27788_8_gram2_run0 : Option (Grid 12) := box27788_8_gram2_run0Rows.map Grid.ofRows
private theorem box27788_8_gram2_run0_eq : (box27788_8_gram1_left.bind (run row27788Orientation.signs 23 0x809398439742b281403143909240213092b790439742b28140314390924032402130b19492439143923140313240)) = box27788_8_gram2_run0 := by decide +kernel

private theorem box27788_8_gram2_run : box27788_8_gram1_left.bind (run row27788Orientation.signs 23 0x809398439742b281403143909240213092b790439742b28140314390924032402130b19492439143923140313240) = box27788_8_gram2_run0 :=
  box27788_8_gram2_run0_eq

private def box27788_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram2_run0 0 0 4 8 (-144922031348335) false).map Grid.toRows)
private def box27788_8_gram2_left : Option (Grid 12) := box27788_8_gram2_leftRows.map Grid.ofRows
private theorem box27788_8_gram2_left_eq : splitChild? row27788Orientation.signs box27788_8_gram2_run0 0 0 4 8 (-144922031348335) false = box27788_8_gram2_left := by decide +kernel

private def box27788_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram2_run0 0 0 4 8 (-144922031348335) true).map Grid.toRows)
private def box27788_8_gram2_right : Option (Grid 12) := box27788_8_gram2_rightRows.map Grid.ofRows
private theorem box27788_8_gram2_right_eq : splitChild? row27788Orientation.signs box27788_8_gram2_run0 0 0 4 8 (-144922031348335) true = box27788_8_gram2_right := by decide +kernel

private def box27788_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram2_left.bind (run row27788Orientation.signs 16 0x40b9b0727042b2818271903142b9b498b19892b7829470949784918498418430))).map Grid.toRows)
private def box27788_8_gram3_run0 : Option (Grid 12) := box27788_8_gram3_run0Rows.map Grid.ofRows
private theorem box27788_8_gram3_run0_eq : (box27788_8_gram2_left.bind (run row27788Orientation.signs 16 0x40b9b0727042b2818271903142b9b498b19892b7829470949784918498418430)) = box27788_8_gram3_run0 := by decide +kernel

private theorem box27788_8_gram3_run : box27788_8_gram2_left.bind (run row27788Orientation.signs 16 0x40b9b0727042b2818271903142b9b498b19892b7829470949784918498418430) = box27788_8_gram3_run0 :=
  box27788_8_gram3_run0_eq

def box27788_8_gram3 : Tree 12 := .close 16 0x40b9b0727042b2818271903142b9b498b19892b7829470949784918498418430
private theorem box27788_8_gram3_checked : box27788_8_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_8_gram3_run (by decide +kernel)

private def box27788_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram2_right.bind (run row27788Orientation.signs 7 0x92b79742b2818271b07192b77094))).map Grid.toRows)
private def box27788_8_gram4_run0 : Option (Grid 12) := box27788_8_gram4_run0Rows.map Grid.ofRows
private theorem box27788_8_gram4_run0_eq : (box27788_8_gram2_right.bind (run row27788Orientation.signs 7 0x92b79742b2818271b07192b77094)) = box27788_8_gram4_run0 := by decide +kernel

private theorem box27788_8_gram4_run : box27788_8_gram2_right.bind (run row27788Orientation.signs 7 0x92b79742b2818271b07192b77094) = box27788_8_gram4_run0 :=
  box27788_8_gram4_run0_eq

private def box27788_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram4_run0 0 0 3 4 (70858971244644) false).map Grid.toRows)
private def box27788_8_gram4_left : Option (Grid 12) := box27788_8_gram4_leftRows.map Grid.ofRows
private theorem box27788_8_gram4_left_eq : splitChild? row27788Orientation.signs box27788_8_gram4_run0 0 0 3 4 (70858971244644) false = box27788_8_gram4_left := by decide +kernel

private def box27788_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram4_run0 0 0 3 4 (70858971244644) true).map Grid.toRows)
private def box27788_8_gram4_right : Option (Grid 12) := box27788_8_gram4_rightRows.map Grid.ofRows
private theorem box27788_8_gram4_right_eq : splitChild? row27788Orientation.signs box27788_8_gram4_run0 0 0 3 4 (70858971244644) true = box27788_8_gram4_right := by decide +kernel

private def box27788_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram4_left.bind (run row27788Orientation.signs 12 0xb490b420b2949043b072b281823132402140b09470944093))).map Grid.toRows)
private def box27788_8_gram5_run0 : Option (Grid 12) := box27788_8_gram5_run0Rows.map Grid.ofRows
private theorem box27788_8_gram5_run0_eq : (box27788_8_gram4_left.bind (run row27788Orientation.signs 12 0xb490b420b2949043b072b281823132402140b09470944093)) = box27788_8_gram5_run0 := by decide +kernel

private theorem box27788_8_gram5_run : box27788_8_gram4_left.bind (run row27788Orientation.signs 12 0xb490b420b2949043b072b281823132402140b09470944093) = box27788_8_gram5_run0 :=
  box27788_8_gram5_run0_eq

def box27788_8_gram5 : Tree 12 := .close 12 0xb490b420b2949043b072b281823132402140b09470944093
private theorem box27788_8_gram5_checked : box27788_8_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_8_gram5_run (by decide +kernel)

private def box27788_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram4_right.bind (run row27788Orientation.signs 25 0xb094b493b372b07273424290b42092b7b2947094b0729742b28182718231924032402130b394b09470942143904340313240))).map Grid.toRows)
private def box27788_8_gram6_run0 : Option (Grid 12) := box27788_8_gram6_run0Rows.map Grid.ofRows
private theorem box27788_8_gram6_run0_eq : (box27788_8_gram4_right.bind (run row27788Orientation.signs 25 0xb094b493b372b07273424290b42092b7b2947094b0729742b28182718231924032402130b394b09470942143904340313240)) = box27788_8_gram6_run0 := by decide +kernel

private theorem box27788_8_gram6_run : box27788_8_gram4_right.bind (run row27788Orientation.signs 25 0xb094b493b372b07273424290b42092b7b2947094b0729742b28182718231924032402130b394b09470942143904340313240) = box27788_8_gram6_run0 :=
  box27788_8_gram6_run0_eq

def box27788_8_gram6 : Tree 12 := .close 25 0xb094b493b372b07273424290b42092b7b2947094b0729742b28182718231924032402130b394b09470942143904340313240
private theorem box27788_8_gram6_checked : box27788_8_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_8_gram6_run (by decide +kernel)

def box27788_8_gram4 : Tree 12 := .split 7 0x92b79742b2818271b07192b77094 3 4 (70858971244644) box27788_8_gram5 box27788_8_gram6
private theorem box27788_8_gram4_checked : box27788_8_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_8_gram4_run box27788_8_gram4_left_eq box27788_8_gram4_right_eq box27788_8_gram5_checked box27788_8_gram6_checked

def box27788_8_gram2 : Tree 12 := .split 23 0x809398439742b281403143909240213092b790439742b28140314390924032402130b19492439143923140313240 4 8 (-144922031348335) box27788_8_gram3 box27788_8_gram4
private theorem box27788_8_gram2_checked : box27788_8_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_8_gram2_run box27788_8_gram2_left_eq box27788_8_gram2_right_eq box27788_8_gram3_checked box27788_8_gram4_checked

private def box27788_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram1_right.bind (run row27788Orientation.signs 32 0xb284b274b49382434392b372734232414290b42092b7b294b07297427042b2814231213097a892b7b0947094a7849784b0839742b2819240324084302130b398b194b1739843914380437342923140313240))).map Grid.toRows)
private def box27788_8_gram7_run0 : Option (Grid 12) := box27788_8_gram7_run0Rows.map Grid.ofRows
private theorem box27788_8_gram7_run0_eq : (box27788_8_gram1_right.bind (run row27788Orientation.signs 32 0xb284b274b49382434392b372734232414290b42092b7b294b07297427042b2814231213097a892b7b0947094a7849784b0839742b2819240324084302130b398b194b1739843914380437342923140313240)) = box27788_8_gram7_run0 := by decide +kernel

private def box27788_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram7_run0.bind (run row27788Orientation.signs 9 0xb284b274b49382434392b372734232414290))).map Grid.toRows)
private def box27788_8_gram7_run32 : Option (Grid 12) := box27788_8_gram7_run32Rows.map Grid.ofRows
private theorem box27788_8_gram7_run32_eq : (box27788_8_gram7_run0.bind (run row27788Orientation.signs 9 0xb284b274b49382434392b372734232414290)) = box27788_8_gram7_run32 := by decide +kernel

private theorem box27788_8_gram7_run : box27788_8_gram1_right.bind (run row27788Orientation.signs 41 0xb284b274b49382434392b372734232414290b42092b7b294b07297427042b2814231213097a892b7b0947094a7849784b0839742b2819240324084302130b398b194b1739843914380437342923140313240) = box27788_8_gram7_run32 :=
  run_from_eq row27788Orientation.signs 32 9 0xb284b274b49382434392b372734232414290b42092b7b294b07297427042b2814231213097a892b7b0947094a7849784b0839742b2819240324084302130b398b194b1739843914380437342923140313240 box27788_8_gram7_run0_eq (box27788_8_gram7_run32_eq)

def box27788_8_gram7 : Tree 12 := .close 41 0xb284b274b49382434392b372734232414290b42092b7b294b07297427042b2814231213097a892b7b0947094a7849784b0839742b2819240324084302130b398b194b1739843914380437342923140313240
private theorem box27788_8_gram7_checked : box27788_8_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_8_gram7_run (by decide +kernel)

def box27788_8_gram1 : Tree 12 := .split 6 0x923021303240b49891434381 3 4 (93254541478728) box27788_8_gram2 box27788_8_gram7
private theorem box27788_8_gram1_checked : box27788_8_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_8_gram1_run box27788_8_gram1_left_eq box27788_8_gram1_right_eq box27788_8_gram2_checked box27788_8_gram7_checked

private def box27788_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_8_gram8_run0 : Option (Grid 12) := box27788_8_gram8_run0Rows.map Grid.ofRows
private theorem box27788_8_gram8_run0_eq : (box27788_8_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_8_gram8_run0 := by decide +kernel

private theorem box27788_8_gram8_run : box27788_8_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_8_gram8_run0 :=
  box27788_8_gram8_run0_eq

private def box27788_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram8_run0 0 0 3 4 (125577395076832) false).map Grid.toRows)
private def box27788_8_gram8_left : Option (Grid 12) := box27788_8_gram8_leftRows.map Grid.ofRows
private theorem box27788_8_gram8_left_eq : splitChild? row27788Orientation.signs box27788_8_gram8_run0 0 0 3 4 (125577395076832) false = box27788_8_gram8_left := by decide +kernel

private def box27788_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram8_run0 0 0 3 4 (125577395076832) true).map Grid.toRows)
private def box27788_8_gram8_right : Option (Grid 12) := box27788_8_gram8_rightRows.map Grid.ofRows
private theorem box27788_8_gram8_right_eq : splitChild? row27788Orientation.signs box27788_8_gram8_run0 0 0 3 4 (125577395076832) true = box27788_8_gram8_right := by decide +kernel

private def box27788_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram8_left.bind (run row27788Orientation.signs 6 0x924092319230213091433240))).map Grid.toRows)
private def box27788_8_gram9_run0 : Option (Grid 12) := box27788_8_gram9_run0Rows.map Grid.ofRows
private theorem box27788_8_gram9_run0_eq : (box27788_8_gram8_left.bind (run row27788Orientation.signs 6 0x924092319230213091433240)) = box27788_8_gram9_run0 := by decide +kernel

private theorem box27788_8_gram9_run : box27788_8_gram8_left.bind (run row27788Orientation.signs 6 0x924092319230213091433240) = box27788_8_gram9_run0 :=
  box27788_8_gram9_run0_eq

private def box27788_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram9_run0 0 0 4 8 (-67424833541666) false).map Grid.toRows)
private def box27788_8_gram9_left : Option (Grid 12) := box27788_8_gram9_leftRows.map Grid.ofRows
private theorem box27788_8_gram9_left_eq : splitChild? row27788Orientation.signs box27788_8_gram9_run0 0 0 4 8 (-67424833541666) false = box27788_8_gram9_left := by decide +kernel

private def box27788_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram9_run0 0 0 4 8 (-67424833541666) true).map Grid.toRows)
private def box27788_8_gram9_right : Option (Grid 12) := box27788_8_gram9_rightRows.map Grid.ofRows
private theorem box27788_8_gram9_right_eq : splitChild? row27788Orientation.signs box27788_8_gram9_run0 0 0 4 8 (-67424833541666) true = box27788_8_gram9_right := by decide +kernel

private def box27788_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram9_left.bind (run row27788Orientation.signs 10 0x92b7974292b7974292b7ba749742a784b2848274))).map Grid.toRows)
private def box27788_8_gram10_run0 : Option (Grid 12) := box27788_8_gram10_run0Rows.map Grid.ofRows
private theorem box27788_8_gram10_run0_eq : (box27788_8_gram9_left.bind (run row27788Orientation.signs 10 0x92b7974292b7974292b7ba749742a784b2848274)) = box27788_8_gram10_run0 := by decide +kernel

private theorem box27788_8_gram10_run : box27788_8_gram9_left.bind (run row27788Orientation.signs 10 0x92b7974292b7974292b7ba749742a784b2848274) = box27788_8_gram10_run0 :=
  box27788_8_gram10_run0_eq

private def box27788_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram10_run0 0 0 3 4 (86176201000343) false).map Grid.toRows)
private def box27788_8_gram10_left : Option (Grid 12) := box27788_8_gram10_leftRows.map Grid.ofRows
private theorem box27788_8_gram10_left_eq : splitChild? row27788Orientation.signs box27788_8_gram10_run0 0 0 3 4 (86176201000343) false = box27788_8_gram10_left := by decide +kernel

private def box27788_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram10_run0 0 0 3 4 (86176201000343) true).map Grid.toRows)
private def box27788_8_gram10_right : Option (Grid 12) := box27788_8_gram10_rightRows.map Grid.ofRows
private theorem box27788_8_gram10_right_eq : splitChild? row27788Orientation.signs box27788_8_gram10_run0 0 0 3 4 (86176201000343) true = box27788_8_gram10_right := by decide +kernel

private def box27788_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram10_left.bind (run row27788Orientation.signs 27 0x40b9b072b420b294b0947094b0729742403143909240b2a992b7a287709482439742b2814031439092402130b1949143904340313240))).map Grid.toRows)
private def box27788_8_gram11_run0 : Option (Grid 12) := box27788_8_gram11_run0Rows.map Grid.ofRows
private theorem box27788_8_gram11_run0_eq : (box27788_8_gram10_left.bind (run row27788Orientation.signs 27 0x40b9b072b420b294b0947094b0729742403143909240b2a992b7a287709482439742b2814031439092402130b1949143904340313240)) = box27788_8_gram11_run0 := by decide +kernel

private theorem box27788_8_gram11_run : box27788_8_gram10_left.bind (run row27788Orientation.signs 27 0x40b9b072b420b294b0947094b0729742403143909240b2a992b7a287709482439742b2814031439092402130b1949143904340313240) = box27788_8_gram11_run0 :=
  box27788_8_gram11_run0_eq

def box27788_8_gram11 : Tree 12 := .close 27 0x40b9b072b420b294b0947094b0729742403143909240b2a992b7a287709482439742b2814031439092402130b1949143904340313240
private theorem box27788_8_gram11_checked : box27788_8_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27788_8_gram11_run (by decide +kernel)

private def box27788_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram10_right.bind (run row27788Orientation.signs 28 0x40b9b072704242312130b420b2a992b7a287b0947094b2848273b07297427342b281b071924032402130b1947094b1739143734240313240))).map Grid.toRows)
private def box27788_8_gram12_run0 : Option (Grid 12) := box27788_8_gram12_run0Rows.map Grid.ofRows
private theorem box27788_8_gram12_run0_eq : (box27788_8_gram10_right.bind (run row27788Orientation.signs 28 0x40b9b072704242312130b420b2a992b7a287b0947094b2848273b07297427342b281b071924032402130b1947094b1739143734240313240)) = box27788_8_gram12_run0 := by decide +kernel

private theorem box27788_8_gram12_run : box27788_8_gram10_right.bind (run row27788Orientation.signs 28 0x40b9b072704242312130b420b2a992b7a287b0947094b2848273b07297427342b281b071924032402130b1947094b1739143734240313240) = box27788_8_gram12_run0 :=
  box27788_8_gram12_run0_eq

def box27788_8_gram12 : Tree 12 := .close 28 0x40b9b072704242312130b420b2a992b7a287b0947094b2848273b07297427342b281b071924032402130b1947094b1739143734240313240
private theorem box27788_8_gram12_checked : box27788_8_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27788_8_gram12_run (by decide +kernel)

def box27788_8_gram10 : Tree 12 := .split 10 0x92b7974292b7974292b7ba749742a784b2848274 3 4 (86176201000343) box27788_8_gram11 box27788_8_gram12
private theorem box27788_8_gram10_checked : box27788_8_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27788_8_gram10_run box27788_8_gram10_left_eq box27788_8_gram10_right_eq box27788_8_gram11_checked box27788_8_gram12_checked

private def box27788_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram9_right.bind (run row27788Orientation.signs 8 0x312021a4a18484a7a287a187a7848274))).map Grid.toRows)
private def box27788_8_gram13_run0 : Option (Grid 12) := box27788_8_gram13_run0Rows.map Grid.ofRows
private theorem box27788_8_gram13_run0_eq : (box27788_8_gram9_right.bind (run row27788Orientation.signs 8 0x312021a4a18484a7a287a187a7848274)) = box27788_8_gram13_run0 := by decide +kernel

private theorem box27788_8_gram13_run : box27788_8_gram9_right.bind (run row27788Orientation.signs 8 0x312021a4a18484a7a287a187a7848274) = box27788_8_gram13_run0 :=
  box27788_8_gram13_run0_eq

def box27788_8_gram13 : Tree 12 := .close 8 0x312021a4a18484a7a287a187a7848274
private theorem box27788_8_gram13_checked : box27788_8_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27788_8_gram13_run (by decide +kernel)

def box27788_8_gram9 : Tree 12 := .split 6 0x924092319230213091433240 4 8 (-67424833541666) box27788_8_gram10 box27788_8_gram13
private theorem box27788_8_gram9_checked : box27788_8_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27788_8_gram9_run box27788_8_gram9_left_eq box27788_8_gram9_right_eq box27788_8_gram10_checked box27788_8_gram13_checked

private theorem box27788_8_gram14_run : box27788_8_gram8_right.bind (run row27788Orientation.signs 0 0x0) = box27788_8_gram8_right :=
  run_from_zero row27788Orientation.signs 0 box27788_8_gram8_right

private def box27788_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram8_right 0 0 4 8 (-67424833541666) false).map Grid.toRows)
private def box27788_8_gram14_left : Option (Grid 12) := box27788_8_gram14_leftRows.map Grid.ofRows
private theorem box27788_8_gram14_left_eq : splitChild? row27788Orientation.signs box27788_8_gram8_right 0 0 4 8 (-67424833541666) false = box27788_8_gram14_left := by decide +kernel

private def box27788_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram8_right 0 0 4 8 (-67424833541666) true).map Grid.toRows)
private def box27788_8_gram14_right : Option (Grid 12) := box27788_8_gram14_rightRows.map Grid.ofRows
private theorem box27788_8_gram14_right_eq : splitChild? row27788Orientation.signs box27788_8_gram8_right 0 0 4 8 (-67424833541666) true = box27788_8_gram14_right := by decide +kernel

private def box27788_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381))).map Grid.toRows)
private def box27788_8_gram15_run0 : Option (Grid 12) := box27788_8_gram15_run0Rows.map Grid.ofRows
private theorem box27788_8_gram15_run0_eq : (box27788_8_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381)) = box27788_8_gram15_run0 := by decide +kernel

private theorem box27788_8_gram15_run : box27788_8_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381) = box27788_8_gram15_run0 :=
  box27788_8_gram15_run0_eq

private def box27788_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram15_run0 0 0 3 4 (149934276206869) false).map Grid.toRows)
private def box27788_8_gram15_left : Option (Grid 12) := box27788_8_gram15_leftRows.map Grid.ofRows
private theorem box27788_8_gram15_left_eq : splitChild? row27788Orientation.signs box27788_8_gram15_run0 0 0 3 4 (149934276206869) false = box27788_8_gram15_left := by decide +kernel

private def box27788_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_8_gram15_run0 0 0 3 4 (149934276206869) true).map Grid.toRows)
private def box27788_8_gram15_right : Option (Grid 12) := box27788_8_gram15_rightRows.map Grid.ofRows
private theorem box27788_8_gram15_right_eq : splitChild? row27788Orientation.signs box27788_8_gram15_run0 0 0 3 4 (149934276206869) true = box27788_8_gram15_right := by decide +kernel

private def box27788_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram15_left.bind (run row27788Orientation.signs 13 0xb07270427032b281324142312130b194b0949143904340313240))).map Grid.toRows)
private def box27788_8_gram16_run0 : Option (Grid 12) := box27788_8_gram16_run0Rows.map Grid.ofRows
private theorem box27788_8_gram16_run0_eq : (box27788_8_gram15_left.bind (run row27788Orientation.signs 13 0xb07270427032b281324142312130b194b0949143904340313240)) = box27788_8_gram16_run0 := by decide +kernel

private theorem box27788_8_gram16_run : box27788_8_gram15_left.bind (run row27788Orientation.signs 13 0xb07270427032b281324142312130b194b0949143904340313240) = box27788_8_gram16_run0 :=
  box27788_8_gram16_run0_eq

def box27788_8_gram16 : Tree 12 := .close 13 0xb07270427032b281324142312130b194b0949143904340313240
private theorem box27788_8_gram16_checked : box27788_8_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27788_8_gram16_run (by decide +kernel)

private def box27788_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram15_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_8_gram17_run0 : Option (Grid 12) := box27788_8_gram17_run0Rows.map Grid.ofRows
private theorem box27788_8_gram17_run0_eq : (box27788_8_gram15_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_8_gram17_run0 := by decide +kernel

private theorem box27788_8_gram17_run : box27788_8_gram15_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_8_gram17_run0 :=
  box27788_8_gram17_run0_eq

def box27788_8_gram17 : Tree 12 := .close 1 0x8043
private theorem box27788_8_gram17_checked : box27788_8_gram17.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27788_8_gram17_run (by decide +kernel)

def box27788_8_gram15 : Tree 12 := .split 5 0xb08380434031b3944381 3 4 (149934276206869) box27788_8_gram16 box27788_8_gram17
private theorem box27788_8_gram15_checked : box27788_8_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27788_8_gram15_run box27788_8_gram15_left_eq box27788_8_gram15_right_eq box27788_8_gram16_checked box27788_8_gram17_checked

private def box27788_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_8_gram14_right.bind (run row27788Orientation.signs 8 0x312021a4a18484a7a287a187a7848274))).map Grid.toRows)
private def box27788_8_gram18_run0 : Option (Grid 12) := box27788_8_gram18_run0Rows.map Grid.ofRows
private theorem box27788_8_gram18_run0_eq : (box27788_8_gram14_right.bind (run row27788Orientation.signs 8 0x312021a4a18484a7a287a187a7848274)) = box27788_8_gram18_run0 := by decide +kernel

private theorem box27788_8_gram18_run : box27788_8_gram14_right.bind (run row27788Orientation.signs 8 0x312021a4a18484a7a287a187a7848274) = box27788_8_gram18_run0 :=
  box27788_8_gram18_run0_eq

def box27788_8_gram18 : Tree 12 := .close 8 0x312021a4a18484a7a287a187a7848274
private theorem box27788_8_gram18_checked : box27788_8_gram18.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27788_8_gram18_run (by decide +kernel)

def box27788_8_gram14 : Tree 12 := .split 0 0x0 4 8 (-67424833541666) box27788_8_gram15 box27788_8_gram18
private theorem box27788_8_gram14_checked : box27788_8_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27788_8_gram14_run box27788_8_gram14_left_eq box27788_8_gram14_right_eq box27788_8_gram15_checked box27788_8_gram18_checked

def box27788_8_gram8 : Tree 12 := .split 1 0xb487 3 4 (125577395076832) box27788_8_gram9 box27788_8_gram14
private theorem box27788_8_gram8_checked : box27788_8_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_8_gram8_run box27788_8_gram8_left_eq box27788_8_gram8_right_eq box27788_8_gram9_checked box27788_8_gram14_checked

def box27788_8_gram0 : Tree 12 := .split 3 0x321043902130 4 8 (-108295427485409) box27788_8_gram1 box27788_8_gram8
private theorem box27788_8_gram0_checked : box27788_8_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_8_start = true :=
  Tree.checkToFrom_split_eq box27788_8_gram0_run box27788_8_gram0_left_eq box27788_8_gram0_right_eq box27788_8_gram1_checked box27788_8_gram8_checked

def box27788_8 : CoherenceTree 12 := .box box27788_8_gram0

theorem box27788_8_checked : box27788_8.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27788_8_gram0)
    box27788_8_start_eq box27788_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
