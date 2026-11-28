module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27788_9_start : Option (Grid 12) := box27788_9_startRows.map Grid.ofRows
private theorem box27788_9_start_eq : (some (angleStart row27788Pattern row27788Cuts (207112806300908, 207482242207841))) = box27788_9_start := by decide +kernel

private def box27788_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_start.bind (run row27788Orientation.signs 3 0x321043902130))).map Grid.toRows)
private def box27788_9_gram0_run0 : Option (Grid 12) := box27788_9_gram0_run0Rows.map Grid.ofRows
private theorem box27788_9_gram0_run0_eq : (box27788_9_start.bind (run row27788Orientation.signs 3 0x321043902130)) = box27788_9_gram0_run0 := by decide +kernel

private theorem box27788_9_gram0_run : box27788_9_start.bind (run row27788Orientation.signs 3 0x321043902130) = box27788_9_gram0_run0 :=
  box27788_9_gram0_run0_eq

private def box27788_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram0_run0 0 0 4 8 (-108422903140011) false).map Grid.toRows)
private def box27788_9_gram0_left : Option (Grid 12) := box27788_9_gram0_leftRows.map Grid.ofRows
private theorem box27788_9_gram0_left_eq : splitChild? row27788Orientation.signs box27788_9_gram0_run0 0 0 4 8 (-108422903140011) false = box27788_9_gram0_left := by decide +kernel

private def box27788_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram0_run0 0 0 4 8 (-108422903140011) true).map Grid.toRows)
private def box27788_9_gram0_right : Option (Grid 12) := box27788_9_gram0_rightRows.map Grid.ofRows
private theorem box27788_9_gram0_right_eq : splitChild? row27788Orientation.signs box27788_9_gram0_run0 0 0 4 8 (-108422903140011) true = box27788_9_gram0_right := by decide +kernel

private def box27788_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381))).map Grid.toRows)
private def box27788_9_gram1_run0 : Option (Grid 12) := box27788_9_gram1_run0Rows.map Grid.ofRows
private theorem box27788_9_gram1_run0_eq : (box27788_9_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381)) = box27788_9_gram1_run0 := by decide +kernel

private theorem box27788_9_gram1_run : box27788_9_gram0_left.bind (run row27788Orientation.signs 6 0x923021303240b49891434381) = box27788_9_gram1_run0 :=
  box27788_9_gram1_run0_eq

private def box27788_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram1_run0 0 0 3 4 (93414724180427) false).map Grid.toRows)
private def box27788_9_gram1_left : Option (Grid 12) := box27788_9_gram1_leftRows.map Grid.ofRows
private theorem box27788_9_gram1_left_eq : splitChild? row27788Orientation.signs box27788_9_gram1_run0 0 0 3 4 (93414724180427) false = box27788_9_gram1_left := by decide +kernel

private def box27788_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram1_run0 0 0 3 4 (93414724180427) true).map Grid.toRows)
private def box27788_9_gram1_right : Option (Grid 12) := box27788_9_gram1_rightRows.map Grid.ofRows
private theorem box27788_9_gram1_right_eq : splitChild? row27788Orientation.signs box27788_9_gram1_run0 0 0 3 4 (93414724180427) true = box27788_9_gram1_right := by decide +kernel

private def box27788_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram1_left.bind (run row27788Orientation.signs 24 0x9742b2814031439092408430213092b7b194914390439742b28140314390924032402130b19480939843923140313240))).map Grid.toRows)
private def box27788_9_gram2_run0 : Option (Grid 12) := box27788_9_gram2_run0Rows.map Grid.ofRows
private theorem box27788_9_gram2_run0_eq : (box27788_9_gram1_left.bind (run row27788Orientation.signs 24 0x9742b2814031439092408430213092b7b194914390439742b28140314390924032402130b19480939843923140313240)) = box27788_9_gram2_run0 := by decide +kernel

private theorem box27788_9_gram2_run : box27788_9_gram1_left.bind (run row27788Orientation.signs 24 0x9742b2814031439092408430213092b7b194914390439742b28140314390924032402130b19480939843923140313240) = box27788_9_gram2_run0 :=
  box27788_9_gram2_run0_eq

private def box27788_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram2_run0 0 0 4 8 (-144524394256626) false).map Grid.toRows)
private def box27788_9_gram2_left : Option (Grid 12) := box27788_9_gram2_leftRows.map Grid.ofRows
private theorem box27788_9_gram2_left_eq : splitChild? row27788Orientation.signs box27788_9_gram2_run0 0 0 4 8 (-144524394256626) false = box27788_9_gram2_left := by decide +kernel

private def box27788_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram2_run0 0 0 4 8 (-144524394256626) true).map Grid.toRows)
private def box27788_9_gram2_right : Option (Grid 12) := box27788_9_gram2_rightRows.map Grid.ofRows
private theorem box27788_9_gram2_right_eq : splitChild? row27788Orientation.signs box27788_9_gram2_run0 0 0 4 8 (-144524394256626) true = box27788_9_gram2_right := by decide +kernel

private def box27788_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram2_left.bind (run row27788Orientation.signs 22 0x421042b940b992b721b77194b07297427042b2819031924097a8b498b19892b782947094a784978491849841))).map Grid.toRows)
private def box27788_9_gram3_run0 : Option (Grid 12) := box27788_9_gram3_run0Rows.map Grid.ofRows
private theorem box27788_9_gram3_run0_eq : (box27788_9_gram2_left.bind (run row27788Orientation.signs 22 0x421042b940b992b721b77194b07297427042b2819031924097a8b498b19892b782947094a784978491849841)) = box27788_9_gram3_run0 := by decide +kernel

private theorem box27788_9_gram3_run : box27788_9_gram2_left.bind (run row27788Orientation.signs 22 0x421042b940b992b721b77194b07297427042b2819031924097a8b498b19892b782947094a784978491849841) = box27788_9_gram3_run0 :=
  box27788_9_gram3_run0_eq

def box27788_9_gram3 : Tree 12 := .close 22 0x421042b940b992b721b77194b07297427042b2819031924097a8b498b19892b782947094a784978491849841
private theorem box27788_9_gram3_checked : box27788_9_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27788_9_gram3_run (by decide +kernel)

private def box27788_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram2_right.bind (run row27788Orientation.signs 4 0x92b7b07170949784))).map Grid.toRows)
private def box27788_9_gram4_run0 : Option (Grid 12) := box27788_9_gram4_run0Rows.map Grid.ofRows
private theorem box27788_9_gram4_run0_eq : (box27788_9_gram2_right.bind (run row27788Orientation.signs 4 0x92b7b07170949784)) = box27788_9_gram4_run0 := by decide +kernel

private theorem box27788_9_gram4_run : box27788_9_gram2_right.bind (run row27788Orientation.signs 4 0x92b7b07170949784) = box27788_9_gram4_run0 :=
  box27788_9_gram4_run0_eq

private def box27788_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram4_run0 0 0 3 4 (71410705883334) false).map Grid.toRows)
private def box27788_9_gram4_left : Option (Grid 12) := box27788_9_gram4_leftRows.map Grid.ofRows
private theorem box27788_9_gram4_left_eq : splitChild? row27788Orientation.signs box27788_9_gram4_run0 0 0 3 4 (71410705883334) false = box27788_9_gram4_left := by decide +kernel

private def box27788_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram4_run0 0 0 3 4 (71410705883334) true).map Grid.toRows)
private def box27788_9_gram4_right : Option (Grid 12) := box27788_9_gram4_rightRows.map Grid.ofRows
private theorem box27788_9_gram4_right_eq : splitChild? row27788Orientation.signs box27788_9_gram4_run0 0 0 3 4 (71410705883334) true = box27788_9_gram4_right := by decide +kernel

private def box27788_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram4_left.bind (run row27788Orientation.signs 15 0xb490b420b2949043b072b28182718231439032402140b094709440939043))).map Grid.toRows)
private def box27788_9_gram5_run0 : Option (Grid 12) := box27788_9_gram5_run0Rows.map Grid.ofRows
private theorem box27788_9_gram5_run0_eq : (box27788_9_gram4_left.bind (run row27788Orientation.signs 15 0xb490b420b2949043b072b28182718231439032402140b094709440939043)) = box27788_9_gram5_run0 := by decide +kernel

private theorem box27788_9_gram5_run : box27788_9_gram4_left.bind (run row27788Orientation.signs 15 0xb490b420b2949043b072b28182718231439032402140b094709440939043) = box27788_9_gram5_run0 :=
  box27788_9_gram5_run0_eq

def box27788_9_gram5 : Tree 12 := .close 15 0xb490b420b2949043b072b28182718231439032402140b094709440939043
private theorem box27788_9_gram5_checked : box27788_9_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_9_gram5_run (by decide +kernel)

private def box27788_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram4_right.bind (run row27788Orientation.signs 21 0xb094b493b372b072734270424290b42092b7b2947094b0729742b2818271823192403240b09421434031))).map Grid.toRows)
private def box27788_9_gram6_run0 : Option (Grid 12) := box27788_9_gram6_run0Rows.map Grid.ofRows
private theorem box27788_9_gram6_run0_eq : (box27788_9_gram4_right.bind (run row27788Orientation.signs 21 0xb094b493b372b072734270424290b42092b7b2947094b0729742b2818271823192403240b09421434031)) = box27788_9_gram6_run0 := by decide +kernel

private theorem box27788_9_gram6_run : box27788_9_gram4_right.bind (run row27788Orientation.signs 21 0xb094b493b372b072734270424290b42092b7b2947094b0729742b2818271823192403240b09421434031) = box27788_9_gram6_run0 :=
  box27788_9_gram6_run0_eq

def box27788_9_gram6 : Tree 12 := .close 21 0xb094b493b372b072734270424290b42092b7b2947094b0729742b2818271823192403240b09421434031
private theorem box27788_9_gram6_checked : box27788_9_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27788_9_gram6_run (by decide +kernel)

def box27788_9_gram4 : Tree 12 := .split 4 0x92b7b07170949784 3 4 (71410705883334) box27788_9_gram5 box27788_9_gram6
private theorem box27788_9_gram4_checked : box27788_9_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27788_9_gram4_run box27788_9_gram4_left_eq box27788_9_gram4_right_eq box27788_9_gram5_checked box27788_9_gram6_checked

def box27788_9_gram2 : Tree 12 := .split 24 0x9742b2814031439092408430213092b7b194914390439742b28140314390924032402130b19480939843923140313240 4 8 (-144524394256626) box27788_9_gram3 box27788_9_gram4
private theorem box27788_9_gram2_checked : box27788_9_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27788_9_gram2_run box27788_9_gram2_left_eq box27788_9_gram2_right_eq box27788_9_gram3_checked box27788_9_gram4_checked

private def box27788_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram1_right.bind (run row27788Orientation.signs 32 0xb094b493b372b072734270423241403143214290b42092b7b2947094b0729742b28182714231213092b7b09470949784b083824321439742b28182719240324084302130b394b1949184b173804373429231403132408430))).map Grid.toRows)
private def box27788_9_gram7_run0 : Option (Grid 12) := box27788_9_gram7_run0Rows.map Grid.ofRows
private theorem box27788_9_gram7_run0_eq : (box27788_9_gram1_right.bind (run row27788Orientation.signs 32 0xb094b493b372b072734270423241403143214290b42092b7b2947094b0729742b28182714231213092b7b09470949784b083824321439742b28182719240324084302130b394b1949184b173804373429231403132408430)) = box27788_9_gram7_run0 := by decide +kernel

private def box27788_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram7_run0.bind (run row27788Orientation.signs 12 0xb094b493b372b072734270423241403143214290b42092b7))).map Grid.toRows)
private def box27788_9_gram7_run32 : Option (Grid 12) := box27788_9_gram7_run32Rows.map Grid.ofRows
private theorem box27788_9_gram7_run32_eq : (box27788_9_gram7_run0.bind (run row27788Orientation.signs 12 0xb094b493b372b072734270423241403143214290b42092b7)) = box27788_9_gram7_run32 := by decide +kernel

private theorem box27788_9_gram7_run : box27788_9_gram1_right.bind (run row27788Orientation.signs 44 0xb094b493b372b072734270423241403143214290b42092b7b2947094b0729742b28182714231213092b7b09470949784b083824321439742b28182719240324084302130b394b1949184b173804373429231403132408430) = box27788_9_gram7_run32 :=
  run_from_eq row27788Orientation.signs 32 12 0xb094b493b372b072734270423241403143214290b42092b7b2947094b0729742b28182714231213092b7b09470949784b083824321439742b28182719240324084302130b394b1949184b173804373429231403132408430 box27788_9_gram7_run0_eq (box27788_9_gram7_run32_eq)

def box27788_9_gram7 : Tree 12 := .close 44 0xb094b493b372b072734270423241403143214290b42092b7b2947094b0729742b28182714231213092b7b09470949784b083824321439742b28182719240324084302130b394b1949184b173804373429231403132408430
private theorem box27788_9_gram7_checked : box27788_9_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_9_gram7_run (by decide +kernel)

def box27788_9_gram1 : Tree 12 := .split 6 0x923021303240b49891434381 3 4 (93414724180427) box27788_9_gram2 box27788_9_gram7
private theorem box27788_9_gram1_checked : box27788_9_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_9_gram1_run box27788_9_gram1_left_eq box27788_9_gram1_right_eq box27788_9_gram2_checked box27788_9_gram7_checked

private def box27788_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_9_gram8_run0 : Option (Grid 12) := box27788_9_gram8_run0Rows.map Grid.ofRows
private theorem box27788_9_gram8_run0_eq : (box27788_9_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_9_gram8_run0 := by decide +kernel

private theorem box27788_9_gram8_run : box27788_9_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_9_gram8_run0 :=
  box27788_9_gram8_run0_eq

private def box27788_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram8_run0 0 0 3 4 (125527375996922) false).map Grid.toRows)
private def box27788_9_gram8_left : Option (Grid 12) := box27788_9_gram8_leftRows.map Grid.ofRows
private theorem box27788_9_gram8_left_eq : splitChild? row27788Orientation.signs box27788_9_gram8_run0 0 0 3 4 (125527375996922) false = box27788_9_gram8_left := by decide +kernel

private def box27788_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram8_run0 0 0 3 4 (125527375996922) true).map Grid.toRows)
private def box27788_9_gram8_right : Option (Grid 12) := box27788_9_gram8_rightRows.map Grid.ofRows
private theorem box27788_9_gram8_right_eq : splitChild? row27788Orientation.signs box27788_9_gram8_run0 0 0 3 4 (125527375996922) true = box27788_9_gram8_right := by decide +kernel

private def box27788_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram8_left.bind (run row27788Orientation.signs 6 0x924092319230213091433240))).map Grid.toRows)
private def box27788_9_gram9_run0 : Option (Grid 12) := box27788_9_gram9_run0Rows.map Grid.ofRows
private theorem box27788_9_gram9_run0_eq : (box27788_9_gram8_left.bind (run row27788Orientation.signs 6 0x924092319230213091433240)) = box27788_9_gram9_run0 := by decide +kernel

private theorem box27788_9_gram9_run : box27788_9_gram8_left.bind (run row27788Orientation.signs 6 0x924092319230213091433240) = box27788_9_gram9_run0 :=
  box27788_9_gram9_run0_eq

private def box27788_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram9_run0 0 0 4 8 (-67998899546054) false).map Grid.toRows)
private def box27788_9_gram9_left : Option (Grid 12) := box27788_9_gram9_leftRows.map Grid.ofRows
private theorem box27788_9_gram9_left_eq : splitChild? row27788Orientation.signs box27788_9_gram9_run0 0 0 4 8 (-67998899546054) false = box27788_9_gram9_left := by decide +kernel

private def box27788_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram9_run0 0 0 4 8 (-67998899546054) true).map Grid.toRows)
private def box27788_9_gram9_right : Option (Grid 12) := box27788_9_gram9_rightRows.map Grid.ofRows
private theorem box27788_9_gram9_right_eq : splitChild? row27788Orientation.signs box27788_9_gram9_run0 0 0 4 8 (-67998899546054) true = box27788_9_gram9_right := by decide +kernel

private def box27788_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram9_left.bind (run row27788Orientation.signs 9 0x92b7974292b7ba749742a7849784b2848274))).map Grid.toRows)
private def box27788_9_gram10_run0 : Option (Grid 12) := box27788_9_gram10_run0Rows.map Grid.ofRows
private theorem box27788_9_gram10_run0_eq : (box27788_9_gram9_left.bind (run row27788Orientation.signs 9 0x92b7974292b7ba749742a7849784b2848274)) = box27788_9_gram10_run0 := by decide +kernel

private theorem box27788_9_gram10_run : box27788_9_gram9_left.bind (run row27788Orientation.signs 9 0x92b7974292b7ba749742a7849784b2848274) = box27788_9_gram10_run0 :=
  box27788_9_gram10_run0_eq

private def box27788_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram10_run0 0 0 3 4 (86532592208136) false).map Grid.toRows)
private def box27788_9_gram10_left : Option (Grid 12) := box27788_9_gram10_leftRows.map Grid.ofRows
private theorem box27788_9_gram10_left_eq : splitChild? row27788Orientation.signs box27788_9_gram10_run0 0 0 3 4 (86532592208136) false = box27788_9_gram10_left := by decide +kernel

private def box27788_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram10_run0 0 0 3 4 (86532592208136) true).map Grid.toRows)
private def box27788_9_gram10_right : Option (Grid 12) := box27788_9_gram10_rightRows.map Grid.ofRows
private theorem box27788_9_gram10_right_eq : splitChild? row27788Orientation.signs box27788_9_gram10_run0 0 0 3 4 (86532592208136) true = box27788_9_gram10_right := by decide +kernel

private def box27788_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram10_left.bind (run row27788Orientation.signs 32 0x94b0b490b420b294b094b07240314390b42092b7b294b0947094b0729742403143909240b2a992b7a2877094824390439742b2814031439092402130b1949143904340313240))).map Grid.toRows)
private def box27788_9_gram11_run0 : Option (Grid 12) := box27788_9_gram11_run0Rows.map Grid.ofRows
private theorem box27788_9_gram11_run0_eq : (box27788_9_gram10_left.bind (run row27788Orientation.signs 32 0x94b0b490b420b294b094b07240314390b42092b7b294b0947094b0729742403143909240b2a992b7a2877094824390439742b2814031439092402130b1949143904340313240)) = box27788_9_gram11_run0 := by decide +kernel

private def box27788_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram11_run0.bind (run row27788Orientation.signs 3 0x94b0b490b420))).map Grid.toRows)
private def box27788_9_gram11_run32 : Option (Grid 12) := box27788_9_gram11_run32Rows.map Grid.ofRows
private theorem box27788_9_gram11_run32_eq : (box27788_9_gram11_run0.bind (run row27788Orientation.signs 3 0x94b0b490b420)) = box27788_9_gram11_run32 := by decide +kernel

private theorem box27788_9_gram11_run : box27788_9_gram10_left.bind (run row27788Orientation.signs 35 0x94b0b490b420b294b094b07240314390b42092b7b294b0947094b0729742403143909240b2a992b7a2877094824390439742b2814031439092402130b1949143904340313240) = box27788_9_gram11_run32 :=
  run_from_eq row27788Orientation.signs 32 3 0x94b0b490b420b294b094b07240314390b42092b7b294b0947094b0729742403143909240b2a992b7a2877094824390439742b2814031439092402130b1949143904340313240 box27788_9_gram11_run0_eq (box27788_9_gram11_run32_eq)

def box27788_9_gram11 : Tree 12 := .close 35 0x94b0b490b420b294b094b07240314390b42092b7b294b0947094b0729742403143909240b2a992b7a2877094824390439742b2814031439092402130b1949143904340313240
private theorem box27788_9_gram11_checked : box27788_9_gram11.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27788_9_gram11_run (by decide +kernel)

private def box27788_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram10_right.bind (run row27788Orientation.signs 13 0x94b0b490b420b294b094b072b2a992b7a2877094974292404031))).map Grid.toRows)
private def box27788_9_gram12_run0 : Option (Grid 12) := box27788_9_gram12_run0Rows.map Grid.ofRows
private theorem box27788_9_gram12_run0_eq : (box27788_9_gram10_right.bind (run row27788Orientation.signs 13 0x94b0b490b420b294b094b072b2a992b7a2877094974292404031)) = box27788_9_gram12_run0 := by decide +kernel

private theorem box27788_9_gram12_run : box27788_9_gram10_right.bind (run row27788Orientation.signs 13 0x94b0b490b420b294b094b072b2a992b7a2877094974292404031) = box27788_9_gram12_run0 :=
  box27788_9_gram12_run0_eq

def box27788_9_gram12 : Tree 12 := .close 13 0x94b0b490b420b294b094b072b2a992b7a2877094974292404031
private theorem box27788_9_gram12_checked : box27788_9_gram12.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27788_9_gram12_run (by decide +kernel)

def box27788_9_gram10 : Tree 12 := .split 9 0x92b7974292b7ba749742a7849784b2848274 3 4 (86532592208136) box27788_9_gram11 box27788_9_gram12
private theorem box27788_9_gram10_checked : box27788_9_gram10.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27788_9_gram10_run box27788_9_gram10_left_eq box27788_9_gram10_right_eq box27788_9_gram11_checked box27788_9_gram12_checked

private def box27788_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram9_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784))).map Grid.toRows)
private def box27788_9_gram13_run0 : Option (Grid 12) := box27788_9_gram13_run0Rows.map Grid.ofRows
private theorem box27788_9_gram13_run0_eq : (box27788_9_gram9_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784)) = box27788_9_gram13_run0 := by decide +kernel

private theorem box27788_9_gram13_run : box27788_9_gram9_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784) = box27788_9_gram13_run0 :=
  box27788_9_gram13_run0_eq

def box27788_9_gram13 : Tree 12 := .close 4 0xa487a78484a7a784
private theorem box27788_9_gram13_checked : box27788_9_gram13.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27788_9_gram13_run (by decide +kernel)

def box27788_9_gram9 : Tree 12 := .split 6 0x924092319230213091433240 4 8 (-67998899546054) box27788_9_gram10 box27788_9_gram13
private theorem box27788_9_gram9_checked : box27788_9_gram9.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box27788_9_gram9_run box27788_9_gram9_left_eq box27788_9_gram9_right_eq box27788_9_gram10_checked box27788_9_gram13_checked

private theorem box27788_9_gram14_run : box27788_9_gram8_right.bind (run row27788Orientation.signs 0 0x0) = box27788_9_gram8_right :=
  run_from_zero row27788Orientation.signs 0 box27788_9_gram8_right

private def box27788_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram8_right 0 0 4 8 (-67998899546054) false).map Grid.toRows)
private def box27788_9_gram14_left : Option (Grid 12) := box27788_9_gram14_leftRows.map Grid.ofRows
private theorem box27788_9_gram14_left_eq : splitChild? row27788Orientation.signs box27788_9_gram8_right 0 0 4 8 (-67998899546054) false = box27788_9_gram14_left := by decide +kernel

private def box27788_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram8_right 0 0 4 8 (-67998899546054) true).map Grid.toRows)
private def box27788_9_gram14_right : Option (Grid 12) := box27788_9_gram14_rightRows.map Grid.ofRows
private theorem box27788_9_gram14_right_eq : splitChild? row27788Orientation.signs box27788_9_gram8_right 0 0 4 8 (-67998899546054) true = box27788_9_gram14_right := by decide +kernel

private def box27788_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381))).map Grid.toRows)
private def box27788_9_gram15_run0 : Option (Grid 12) := box27788_9_gram15_run0Rows.map Grid.ofRows
private theorem box27788_9_gram15_run0_eq : (box27788_9_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381)) = box27788_9_gram15_run0 := by decide +kernel

private theorem box27788_9_gram15_run : box27788_9_gram14_left.bind (run row27788Orientation.signs 5 0xb08380434031b3944381) = box27788_9_gram15_run0 :=
  box27788_9_gram15_run0_eq

private def box27788_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram15_run0 0 0 3 4 (149558184239766) false).map Grid.toRows)
private def box27788_9_gram15_left : Option (Grid 12) := box27788_9_gram15_leftRows.map Grid.ofRows
private theorem box27788_9_gram15_left_eq : splitChild? row27788Orientation.signs box27788_9_gram15_run0 0 0 3 4 (149558184239766) false = box27788_9_gram15_left := by decide +kernel

private def box27788_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_9_gram15_run0 0 0 3 4 (149558184239766) true).map Grid.toRows)
private def box27788_9_gram15_right : Option (Grid 12) := box27788_9_gram15_rightRows.map Grid.ofRows
private theorem box27788_9_gram15_right_eq : splitChild? row27788Orientation.signs box27788_9_gram15_run0 0 0 3 4 (149558184239766) true = box27788_9_gram15_right := by decide +kernel

private def box27788_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram15_left.bind (run row27788Orientation.signs 14 0xb07270427032b281324142312130b194b09482749143904340313240))).map Grid.toRows)
private def box27788_9_gram16_run0 : Option (Grid 12) := box27788_9_gram16_run0Rows.map Grid.ofRows
private theorem box27788_9_gram16_run0_eq : (box27788_9_gram15_left.bind (run row27788Orientation.signs 14 0xb07270427032b281324142312130b194b09482749143904340313240)) = box27788_9_gram16_run0 := by decide +kernel

private theorem box27788_9_gram16_run : box27788_9_gram15_left.bind (run row27788Orientation.signs 14 0xb07270427032b281324142312130b194b09482749143904340313240) = box27788_9_gram16_run0 :=
  box27788_9_gram16_run0_eq

def box27788_9_gram16 : Tree 12 := .close 14 0xb07270427032b281324142312130b194b09482749143904340313240
private theorem box27788_9_gram16_checked : box27788_9_gram16.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27788_9_gram16_run (by decide +kernel)

private def box27788_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram15_right.bind (run row27788Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27788_9_gram17_run0 : Option (Grid 12) := box27788_9_gram17_run0Rows.map Grid.ofRows
private theorem box27788_9_gram17_run0_eq : (box27788_9_gram15_right.bind (run row27788Orientation.signs 1 0x8043)) = box27788_9_gram17_run0 := by decide +kernel

private theorem box27788_9_gram17_run : box27788_9_gram15_right.bind (run row27788Orientation.signs 1 0x8043) = box27788_9_gram17_run0 :=
  box27788_9_gram17_run0_eq

def box27788_9_gram17 : Tree 12 := .close 1 0x8043
private theorem box27788_9_gram17_checked : box27788_9_gram17.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box27788_9_gram17_run (by decide +kernel)

def box27788_9_gram15 : Tree 12 := .split 5 0xb08380434031b3944381 3 4 (149558184239766) box27788_9_gram16 box27788_9_gram17
private theorem box27788_9_gram15_checked : box27788_9_gram15.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box27788_9_gram15_run box27788_9_gram15_left_eq box27788_9_gram15_right_eq box27788_9_gram16_checked box27788_9_gram17_checked

private def box27788_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_9_gram14_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784))).map Grid.toRows)
private def box27788_9_gram18_run0 : Option (Grid 12) := box27788_9_gram18_run0Rows.map Grid.ofRows
private theorem box27788_9_gram18_run0_eq : (box27788_9_gram14_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784)) = box27788_9_gram18_run0 := by decide +kernel

private theorem box27788_9_gram18_run : box27788_9_gram14_right.bind (run row27788Orientation.signs 4 0xa487a78484a7a784) = box27788_9_gram18_run0 :=
  box27788_9_gram18_run0_eq

def box27788_9_gram18 : Tree 12 := .close 4 0xa487a78484a7a784
private theorem box27788_9_gram18_checked : box27788_9_gram18.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27788_9_gram18_run (by decide +kernel)

def box27788_9_gram14 : Tree 12 := .split 0 0x0 4 8 (-67998899546054) box27788_9_gram15 box27788_9_gram18
private theorem box27788_9_gram14_checked : box27788_9_gram14.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27788_9_gram14_run box27788_9_gram14_left_eq box27788_9_gram14_right_eq box27788_9_gram15_checked box27788_9_gram18_checked

def box27788_9_gram8 : Tree 12 := .split 1 0xb487 3 4 (125527375996922) box27788_9_gram9 box27788_9_gram14
private theorem box27788_9_gram8_checked : box27788_9_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_9_gram8_run box27788_9_gram8_left_eq box27788_9_gram8_right_eq box27788_9_gram9_checked box27788_9_gram14_checked

def box27788_9_gram0 : Tree 12 := .split 3 0x321043902130 4 8 (-108422903140011) box27788_9_gram1 box27788_9_gram8
private theorem box27788_9_gram0_checked : box27788_9_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_9_start = true :=
  Tree.checkToFrom_split_eq box27788_9_gram0_run box27788_9_gram0_left_eq box27788_9_gram0_right_eq box27788_9_gram1_checked box27788_9_gram8_checked

def box27788_9 : CoherenceTree 12 := .box box27788_9_gram0

theorem box27788_9_checked : box27788_9.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27788_9_gram0)
    box27788_9_start_eq box27788_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
